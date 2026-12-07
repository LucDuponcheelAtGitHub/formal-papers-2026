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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2606_29387.OpticalDistanceAndWKB
public import Papers.arxiv_2606_29387.ScreenedWalkOnSpheres
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.RadialPrimitive
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# Screened Walk-on-Spheres Integral Representation and Ball Born Sensitivity

Formalizes Eq. (14) (`main.tex:723-737`) of Alpay and Basaran
(`arXiv:2606.29387v1`) and connects it to the linearized Born Frechet derivative Eq. (16).

## Main declarations

- `toSphere_real_univ_fin_three`: total surface measure $4\pi$ of the 2-sphere
  $S^2 \subset \mathbb{R}^3$.
- `integrableOn_screenedBallGreen`: Lebesgue integrability of the 3D screened ball Green's
  kernel $y \mapsto G^c_R(\|y - x\|)$ on `ball x R`.
- `screenedPoisson_wos_integral_representation`: exact 3D spherical Walk-on-Spheres integral
  representation Eq. (14) for arbitrary $C^2$ functions on a ball neighborhood:
  $$\phi(\mathbf{x}) = \bar P(R)\,\mathbb{E}_{\partial B}[\phi] +
  \int_{B(\mathbf{x},R)} G^c_R(\|\mathbf{y}-\mathbf{x}\|)\,
  (-\!(\Delta-\kappa^2)\phi(\mathbf{y}))\,d\mathbf{y}.$$
- `screenedPoisson_wos_meanValue`: homogeneous screened-Poisson mean-value identity on spheres.
- `integral_screenedBallGreen_eq`: expected occupation / Green's mass identity
  $\int_{B(x, R)} G^c_R(\|y - x\|)\,dy = (1 - \bar P(R))/\kappa^2$.
- `hasDerivAt_ball_measurement_eq_bornSensitivity`: concrete 3D ball Born sensitivity Frechet
  derivative combining Eq. (14) and Eq. (16).

## Source correspondence

- `main.tex`, Section 5 (lines 719–737, Eq. (14)) and
  Section 8 (lines 1033–1040, Eq. (16)).

## Formalization Notes

- `screenedPoisson_wos_integral_representation` assumes $\phi \in C^2(U)$ on an open
  neighborhood $U \supseteq \overline{B(x, R)}$ and derives the radial sphere-average ODE via
  Green's second identity and the du Bois--Reymond lemma (`TauCeti`), without assuming
  extra boundary regularity on $\partial B(x, R)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29387

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Distributions RealInnerProductSpace

private lemma hasDerivAt_sinh_mul_sub' (κ R t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sinh (κ * (R - s))) (-κ * Real.cosh (κ * (R - t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ κ * (R - s)) (-κ) t := by
    simpa using ((hasDerivAt_id t).const_sub R).const_mul κ
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sinh (κ * (R - t))).comp (h := fun s : ℝ ↦ κ * (R - s)) t h1

private lemma hasDerivAt_cosh_mul_sub' (κ R t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cosh (κ * (R - s))) (-κ * Real.sinh (κ * (R - t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ κ * (R - s)) (-κ) t := by
    simpa using ((hasDerivAt_id t).const_sub R).const_mul κ
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cosh (κ * (R - t))).comp (h := fun s : ℝ ↦ κ * (R - s)) t h1

/-- The surface measure of the unit sphere $S^2 \subset \mathbb{R}^3$ is $4\pi$. -/
theorem toSphere_real_univ_fin_three :
    volume.toSphere.real (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
      4 * Real.pi := by
  have h1 := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (E := EuclideanSpace ℝ (Fin 3)) (μ := volume) (R := 1)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  have hint : ∫ s in Ioo (0 : ℝ) 1, s ^ 2 = 1 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    simp
    norm_num
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hfin, hint, hvol] at h1
  linarith

/-- The screened-Poisson ball Green's function $y \mapsto G^c_R(\|y - x\|)$ is Lebesgue integrable
on `ball x R` in $\mathbb{R}^3$. -/
theorem integrableOn_screenedBallGreen {κ R : ℝ} (_hκ : 0 < κ) (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ screenedBallGreen κ R ‖y - x‖)
      (ball x R) := by
  rw [TauCeti.integrableOn_fun_norm_sub_addHaar]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  rw [hfin]
  let gCont : ℝ → ℝ := fun r ↦
    (4 * Real.pi * Real.sinh (κ * R))⁻¹ * (r * Real.sinh (κ * (R - r)))
  have hgCont_on : ContinuousOn gCont (Icc 0 R) := by
    refine continuousOn_const.mul (continuousOn_id.mul ?_)
    exact (Real.continuous_sinh.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn
  have hg_int : IntegrableOn gCont (Ioo 0 R) :=
    (hgCont_on.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine hg_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  have hr0 : r ≠ 0 := hr.1.ne'
  simp only [smul_eq_mul, screenedBallGreen_def, gCont]
  field_simp

private lemma sphere_integral_laplacian_primitive
    {R : ℝ} (hR : 0 < R) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ⊆ U)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    let Φ : ℝ → ℝ := fun s ↦
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u (s • (θ : _)) ∂volume.toSphere
    let Ψ : ℝ → ℝ := fun s ↦
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Δ u (s • (θ : _)) ∂volume.toSphere
    ∀ s ∈ Ioo 0 R, HasDerivAt Φ ((∫ t in (0 : ℝ)..s, t ^ 2 * Ψ t) / s ^ 2) s := by
  intro Φ Ψ
  have hu_cb : ContinuousOn u (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    hu.continuousOn.mono hball
  have hΔu_on : ContinuousOn (Δ u) U := hu.continuousOn_laplacian hU
  have hΔu_cb : ContinuousOn (Δ u) (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    hΔu_on.mono hball
  have hΦ_cont : ContinuousOn Φ (Icc 0 R) := hu_cb.integral_toSphere_smul
  have hΨ_cont : ContinuousOn Ψ (Icc 0 R) := hΔu_cb.integral_toSphere_smul
  let Ψext : ℝ → ℝ := fun t ↦ Ψ (Set.projIcc 0 R hR.le t)
  have hΨext_cont : Continuous Ψext :=
    hΨ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ Subtype.coe_prop _
  have h_integrand_cont : Continuous fun t : ℝ ↦ t ^ 2 * Ψext t :=
    (continuous_pow 2).mul hΨext_cont
  let G : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, t ^ 2 * Ψext t
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (s ^ 2 * Ψext s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (h_integrand_cont.intervalIntegrable 0 s)
      (h_integrand_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      h_integrand_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
  let a : ℝ := R / 2
  have ha_mem : a ∈ Ioo 0 R := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  let g₀ : ℝ → ℝ := fun t ↦ G t / t ^ 2
  have hg₀_cont : ContinuousOn g₀ (Ioo 0 R) :=
    hG_cont.continuousOn.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 ht.1.ne'
  let H : ℝ → ℝ := fun s ↦ ∫ t in a..s, g₀ t
  have hH_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt H (g₀ s) s := by
    intro s hs
    have hsub : uIcc a s ⊆ Ioo 0 R := fun t ht ↦
      ⟨lt_of_lt_of_le (lt_min ha_mem.1 hs.1) ht.1, lt_of_le_of_lt ht.2 (max_lt ha_mem.2 hs.2)⟩
    have hint_g₀ : IntervalIntegrable g₀ volume a s :=
      (hg₀_cont.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint_g₀
      (hg₀_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hg₀_cont.continuousAt (isOpen_Ioo.mem_nhds hs))
  have hH_cont : ContinuousOn H (Ioo 0 R) :=
    fun s hs ↦ (hH_deriv s hs).continuousAt.continuousWithinAt
  have hconst_dist : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ s, deriv ψ s • (Φ s - H s) = 0 := by
    intro ψ hψ hψs
    obtain ⟨R', hR'0, hR'R, ρ, hρ, hρ0, _, hψρ⟩ :=
      TauCeti.exists_contDiff_eq_pow_mul_deriv 3 hR hψ hψs
    have hσ : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 R, isOpen_ball⟩
    have hχ_supp : tsupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ ρ (‖x‖ ^ 2)) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) R' := by
      refine (closure_mono fun x hx ↦ ?_).trans closure_ball_subset_closedBall
      rw [mem_ball_zero_iff]
      by_contra h
      exact hx (hρ0 _ (pow_le_pow_left₀ hR'0.le (not_lt.mp h) 2))
    have hχΩ : tsupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ ρ (‖x‖ ^ 2)) ⊆ Ω :=
      hχ_supp.trans (closedBall_subset_ball hR'R)
    let χ : 𝓓(Ω, ℝ) := ⟨fun x ↦ ρ (‖x‖ ^ 2), hρ.comp (contDiff_norm_sq ℝ),
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχ_supp, hχΩ⟩
    have hχ : (χ : EuclideanSpace ℝ (Fin 3) → ℝ) = fun x ↦ ρ (‖x‖ ^ 2) := rfl
    have hΔχ : Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) = fun x ↦
        4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) +
          2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) * deriv ρ (‖x‖ ^ 2) := by
      funext x
      rw [hχ, (hρ.of_le (by simp)).laplacian_comp_norm_sq]
    have huΩ : ContDiffOn ℝ 2 u Ω := hu.mono (ball_subset_closedBall.trans hball)
    have hgreen := huΩ.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) χ
    have hΔχ_cont : Continuous (Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
      ((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).continuous_laplacian
    have h_lhs_cont : Continuous fun x ↦ Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) x • u x :=
      (hΔχ_cont.continuousOn.smul huΩ.continuousOn).continuous_of_tsupport_subset Ω.isOpen
        ((tsupport_smul_subset_left _ _).trans
          ((TauCeti.tsupport_laplacian_subset _).trans χ.tsupport_subset))
    have h_lhs_supp : HasCompactSupport
        fun x ↦ Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) x • u x :=
      (HasCompactSupport.intro χ.hasCompactSupport fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun h ↦
          hx (TauCeti.tsupport_laplacian_subset _ h)).smul_right
    have h_lhs_polar : ∫ x, Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) x • u x =
        (2 : ℝ) • ∫ s, deriv ψ s • Φ s := by
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
        (h_lhs_cont.integrable_of_hasCompactSupport h_lhs_supp)]
      have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            Δ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (s • (θ : _)) •
              u (s • (θ : _)) ∂volume.toSphere =
          (2 * deriv ψ s) • Φ s := by
        intro s (hs : 0 < s)
        have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖ = s := fun θ ↦ by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.le]
        simp_rw [hΔχ, hnorm, smul_eq_mul]
        rw [MeasureTheory.integral_const_mul]
        dsimp only [Φ]
        have hpow_d := TauCeti.pow_mul_add_eq_two_mul_deriv (n := 3) (by norm_num)
          (hσ.differentiable (by simp) (s ^ 2)) hψρ hs
        have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
        rw [hfin]
        calc
          s ^ (3 - 1) * ((4 * s ^ 2 * deriv (deriv ρ) (s ^ 2) +
              2 * ↑3 * deriv ρ (s ^ 2)) *
              ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
                u (s • (θ : _)) ∂volume.toSphere)
            = (s ^ (3 - 1) * (4 * s ^ 2 * deriv (deriv ρ) (s ^ 2) +
                2 * ↑(3 : ℕ) * deriv ρ (s ^ 2))) *
                ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
                  u (s • (θ : _)) ∂volume.toSphere := by ring
          _ = (2 * deriv ψ s) *
                ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
                  u (s • (θ : _)) ∂volume.toSphere := by rw [hpow_d]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_]
      · simp_rw [smul_eq_mul, mul_assoc]
        rw [MeasureTheory.integral_const_mul]
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψs (tsupport_deriv_subset h)).1]
    have h_rhs_cont : Continuous fun x ↦ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) x • Δ u x :=
      ((χ.contDiff.continuous.continuousOn.smul (hΔu_on.mono (ball_subset_closedBall.trans
        hball))).continuous_of_tsupport_subset Ω.isOpen
        ((tsupport_smul_subset_left _ _).trans χ.tsupport_subset))
    have h_rhs_supp : HasCompactSupport
        fun x ↦ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) x • Δ u x :=
      χ.hasCompactSupport.smul_right
    have h_rhs_polar : ∫ x, (χ : EuclideanSpace ℝ (Fin 3) → ℝ) x • Δ u x =
        ∫ s in (0 : ℝ)..R', ρ (s ^ 2) * (s ^ 2 * Ψext s) := by
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
        (h_rhs_cont.integrable_of_hasCompactSupport h_rhs_supp)]
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
      rw [hfin]
      have hinner : ∀ s ∈ Ioi (0 : ℝ),
          s ^ 2 • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (s • (θ : _)) •
              Δ u (s • (θ : _)) ∂volume.toSphere =
          (if s < R' then ρ (s ^ 2) * (s ^ 2 * Ψext s) else 0) := by
        intro s (hs : 0 < s)
        have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖ = s := fun θ ↦ by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.le]
        simp_rw [hχ, hnorm, smul_eq_mul]
        rw [MeasureTheory.integral_const_mul]
        by_cases hsR' : s < R'
        · simp only [hsR', ↓reduceIte]
          have hs_mem : s ∈ Icc 0 R := ⟨hs.le, hsR'.le.trans hR'R.le⟩
          have hΨ_eq : Ψext s =
              ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
                Δ u (s • (θ : _)) ∂volume.toSphere := by
            dsimp only [Ψext]; rw [Set.projIcc_of_mem hR.le hs_mem]
          rw [← hΨ_eq]
          ring
        · simp only [hsR', ↓reduceIte]
          have hρ_zero : ρ (s ^ 2) = 0 := hρ0 _ (pow_le_pow_left₀ hR'0.le (not_lt.mp hsR') 2)
          simp [hρ_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner]
      have h_eq_ind : (fun s : ℝ ↦ if s < R' then ρ (s ^ 2) * (s ^ 2 * Ψext s) else 0) =
          (Iio R').indicator (fun s ↦ ρ (s ^ 2) * (s ^ 2 * Ψext s)) := by
        ext s; simp [Set.indicator_apply]
      rw [h_eq_ind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR'0.le]
    have h_ibp1 : ∫ s in (0 : ℝ)..R', ρ (s ^ 2) * (s ^ 2 * Ψext s) =
        -(2 * ∫ s in (0 : ℝ)..R', ψ s * g₀ s) := by
      have hu₁ : ∀ s ∈ uIcc (0 : ℝ) R',
          HasDerivAt (fun t ↦ ρ (t ^ 2)) (2 * s * deriv ρ (s ^ 2)) s := by
        intro s _
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        have h2 : HasDerivAt ρ (deriv ρ (s ^ 2)) (s ^ 2) :=
          (hρ.differentiable (by simp) (s ^ 2)).hasDerivAt
        have hcomp := HasDerivAt.comp (h := fun t : ℝ ↦ t ^ 2) s h2 h1
        simpa [Function.comp_def, mul_comm, mul_assoc] using hcomp
      have hv₁ : ∀ s ∈ uIcc (0 : ℝ) R', HasDerivAt G (s ^ 2 * Ψext s) s :=
        fun s _ ↦ hG_deriv s
      have hρc : Continuous fun s : ℝ ↦ 2 * s * deriv ρ (s ^ 2) :=
        (continuous_const.mul continuous_id).mul (hσ.continuous.comp (continuous_pow 2))
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu₁ hv₁
        (hρc.intervalIntegrable 0 R') (h_integrand_cont.intervalIntegrable 0 R')
      have hρ_end : ρ (R' ^ 2) * G R' - ρ (0 ^ 2) * G 0 = 0 := by
        rw [hρ0 (R' ^ 2) le_rfl, zero_mul, show G 0 = 0 from intervalIntegral.integral_same,
          mul_zero, sub_zero]
      rw [hρ_end] at hibp
      have h_eq_prod : ∫ s in (0 : ℝ)..R', (2 * s * deriv ρ (s ^ 2)) * G s =
          2 * ∫ s in (0 : ℝ)..R', ψ s * g₀ s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hR'0.le] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl
          simp [G, hψ0]
        · dsimp only [g₀]
          rw [hψρ s hs0]
          have hsne : s ≠ 0 := hs0.ne'
          field_simp
      linarith
    have hψ_supp_R' : ∀ s : ℝ, R' ≤ s → ψ s = 0 := by
      intro s hsR'
      have hs0 : 0 < s := lt_of_lt_of_le hR'0 hsR'
      rw [hψρ s hs0]
      have hderiv_zero : deriv ρ (s ^ 2) = 0 := by
        by_cases hgt : R' < s
        · have h_ev : ρ =ᶠ[𝓝 (s ^ 2)] 0 := by
            filter_upwards [eventually_gt_nhds (by nlinarith : R' ^ 2 < s ^ 2)] with t ht
            exact hρ0 t ht.le
          exact h_ev.deriv_eq.trans (by simp)
        · have heq : s = R' := le_antisymm (not_lt.mp hgt) hsR'
          rw [heq]
          have h_ev : deriv ρ =ᶠ[𝓝[>] (R' ^ 2)] 0 := by
            change ∀ᶠ t in 𝓝[>] (R' ^ 2), deriv ρ t = 0
            rw [eventually_nhdsWithin_iff]
            have hopen : IsOpen (Ioi (R' ^ 2)) := isOpen_Ioi
            filter_upwards with t (ht : R' ^ 2 < t)
            have h_ev0 : ρ =ᶠ[𝓝 t] 0 := by
              filter_upwards [hopen.mem_nhds ht] with u hu
              exact hρ0 u hu.le
            exact h_ev0.deriv_eq.trans (by simp)
          have hcont_dρ : Continuous (deriv ρ) := hσ.continuous
          have h_tend :
              Tendsto (deriv ρ) (𝓝[>] (R' ^ 2)) (𝓝 (deriv ρ (R' ^ 2))) :=
            hcont_dρ.continuousAt.mono_left nhdsWithin_le_nhds
          have h_tend0 : Tendsto (deriv ρ) (𝓝[>] (R' ^ 2)) (𝓝 0) :=
            tendsto_const_nhds.congr' h_ev.symm
          exact tendsto_nhds_unique h_tend h_tend0
      simp [hderiv_zero]
    have h_int_ψg : ∫ s in (0 : ℝ)..R', ψ s * g₀ s = ∫ s, deriv ψ s * (-H s) := by
      by_cases hne : (tsupport ψ).Nonempty
      · have hK : IsCompact (tsupport ψ) :=
          (isCompact_Icc (a := (0 : ℝ)) (b := R)).of_isClosed_subset (isClosed_tsupport ψ)
            (hψs.trans Ioo_subset_Icc_self)
        let c0 := sInf (tsupport ψ)
        let d0 := sSup (tsupport ψ)
        have hc0 : c0 ∈ tsupport ψ := (isClosed_tsupport ψ).csInf_mem hne hK.bddBelow
        have hd0 : d0 ∈ tsupport ψ := (isClosed_tsupport ψ).csSup_mem hne hK.bddAbove
        have hc0_mem := hψs hc0
        have hd0_mem := hψs hd0
        let c := c0 / 2
        let d := (d0 + R) / 2
        have hc_pos : 0 < c := by dsimp only [c]; linarith [hc0_mem.1]
        have hd_lt : d < R := by dsimp only [d]; linarith [hd0_mem.2]
        have hcd : c ≤ d := by
          have : c0 ≤ d0 := csInf_le hK.bddBelow hd0
          dsimp only [c, d]; linarith [hc0_mem.1, hd0_mem.2]
        have h_sub_Ioo : Icc c d ⊆ Ioo 0 R := fun t ht ↦
          ⟨lt_of_lt_of_le hc_pos ht.1, lt_of_le_of_lt ht.2 hd_lt⟩
        have h_out : ∀ s ∉ Ioo c d, ψ s = 0 := by
          intro s hs
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          apply hs
          have h1 : c0 ≤ s := csInf_le hK.bddBelow hmem
          have h2 : s ≤ d0 := le_csSup hK.bddAbove hmem
          dsimp only [c, d]
          exact ⟨by linarith [hc0_mem.1], by linarith [hd0_mem.2]⟩
        have h_deriv_out : ∀ s ∉ Ioo c d, deriv ψ s = 0 := fun s hs ↦
          image_eq_zero_of_notMem_tsupport fun hmem ↦ by
            have h1 := tsupport_deriv_subset hmem
            have h2 := hK.bddBelow
            have hc1 : c0 ≤ s := csInf_le h2 h1
            have hd1 : s ≤ d0 := le_csSup hK.bddAbove h1
            dsimp only [c, d] at hs
            exact hs ⟨by linarith [hc0_mem.1], by linarith [hd0_mem.2]⟩
        have hc_val : ψ c = 0 := h_out c (fun h ↦ lt_irrefl c h.1)
        have hd_val : ψ d = 0 := h_out d (fun h ↦ lt_irrefl d h.2)
        have hibp2 : (∫ s in c..d, deriv ψ s * H s) + (∫ s in c..d, ψ s * g₀ s) = 0 := by
          have h_dψ : ∀ s ∈ uIcc c d, HasDerivAt ψ (deriv ψ s) s := fun s _ ↦
            (hψ.differentiable (by simp) s).hasDerivAt
          have h_dH : ∀ s ∈ uIcc c d, HasDerivAt H (g₀ s) s := fun s hs ↦ by
            rw [uIcc_of_le hcd] at hs
            exact hH_deriv s (h_sub_Ioo hs)
          have h1 : IntervalIntegrable (deriv ψ) volume c d :=
            ((hψ.continuous_deriv (by simp)).intervalIntegrable c d)
          have h2 : IntervalIntegrable g₀ volume c d :=
            (hg₀_cont.mono ((uIcc_of_le hcd).symm ▸ h_sub_Ioo)).intervalIntegrable
          have heq := intervalIntegral.integral_mul_deriv_eq_deriv_mul h_dψ h_dH h1 h2
          rw [hc_val, hd_val, zero_mul, zero_mul, sub_zero, zero_sub] at heq
          rw [heq]
          exact add_neg_cancel (∫ s in c..d, deriv ψ s * H s)
        have h_lhs_full : ∫ s, deriv ψ s * (-H s) = -∫ s in c..d, deriv ψ s * H s := by
          have h_eq_ind : (fun s ↦ deriv ψ s * (-H s)) =
              (Ioc c d).indicator (fun s ↦ -(deriv ψ s * H s)) := by
            ext s
            by_cases hs : s ∈ Ioc c d
            · rw [indicator_of_mem hs]; ring
            · rw [indicator_of_notMem hs]
              have hnot : s ∉ Ioo c d := fun h ↦ hs ⟨h.1, h.2.le⟩
              simp [h_deriv_out s hnot]
          rw [h_eq_ind, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hcd,
            intervalIntegral.integral_neg]
        have h_rhs_full : ∫ s in (0 : ℝ)..R', ψ s * g₀ s = ∫ s in c..d, ψ s * g₀ s := by
          have h1 : ∫ s in (0 : ℝ)..R', ψ s * g₀ s = ∫ s in Ioo 0 R, ψ s * g₀ s := by
            rw [intervalIntegral.integral_of_le hR'0.le, integral_Ioc_eq_integral_Ioo]
            refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
              (measurableSet_Ioo (a := (0 : ℝ)) (b := R)).nullMeasurableSet
              (Ioo_subset_Ioo_right (α := ℝ) hR'R.le) (ae_of_all _ fun s hs ↦ ?_)).symm
            by_cases hlt : R' ≤ s
            · simp [hψ_supp_R' s hlt]
            · exfalso; exact hs.2 ⟨hs.1.1, not_le.mp hlt⟩
          have h2 : ∫ s in c..d, ψ s * g₀ s = ∫ s in Ioo 0 R, ψ s * g₀ s := by
            rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
            refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
              (measurableSet_Ioo (a := (0 : ℝ)) (b := R)).nullMeasurableSet
              (Ioo_subset_Ioo (α := ℝ) hc_pos.le hd_lt.le)
              (ae_of_all _ fun s hs ↦ ?_)).symm
            have hnot : s ∉ Ioo c d := hs.2
            simp [h_out s hnot]
          rw [h1, h2]
        rw [h_lhs_full, h_rhs_full]
        convert eq_neg_of_add_eq_zero_right hibp2
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hψ_zero : ψ = 0 := by
          ext s
          by_contra hs
          have hmem : s ∈ tsupport ψ := subset_tsupport ψ hs
          rw [hne] at hmem
          exact hmem
        simp [hψ_zero]
    rw [h_lhs_polar, h_rhs_polar, h_ibp1, h_int_ψg] at hgreen
    have h_eq : 2 * ∫ s, deriv ψ s * Φ s = 2 * ∫ s, deriv ψ s * H s := by
      have h_simp : 2 * ∫ s, deriv ψ s * Φ s = -(2 * ∫ s, -(deriv ψ s * H s)) := by
        simpa [smul_eq_mul, mul_neg] using hgreen
      rw [integral_neg] at h_simp
      linarith
    have h_diff : ∫ s, deriv ψ s * (Φ s - H s) = 0 := by
      have hts : tsupport (deriv ψ) ⊆ Ioo 0 R := tsupport_deriv_subset.trans hψs
      have hK_deriv : HasCompactSupport (deriv ψ) :=
        HasCompactSupport.intro
          ((isCompact_Icc (a := (0 : ℝ)) (b := R)).of_isClosed_subset (isClosed_tsupport _)
            (hts.trans Ioo_subset_Icc_self))
          fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
      have h_int1 : Integrable (fun s ↦ deriv ψ s * Φ s) := by
        have hcont_on : ContinuousOn (fun s ↦ deriv ψ s * Φ s) (Ioo 0 R) :=
          (hψ.continuous_deriv (by simp)).continuousOn.mul (hΦ_cont.mono Ioo_subset_Icc_self)
        have hcont : Continuous fun s ↦ deriv ψ s * Φ s :=
          hcont_on.continuous_of_tsupport_subset isOpen_Ioo (tsupport_mul_subset_left.trans hts)
        exact hcont.integrable_of_hasCompactSupport hK_deriv.mul_right
      have h_int2 : Integrable (fun s ↦ deriv ψ s * H s) := by
        have hcont_on : ContinuousOn (fun s ↦ deriv ψ s * H s) (Ioo 0 R) :=
          (hψ.continuous_deriv (by simp)).continuousOn.mul hH_cont
        have hcont : Continuous fun s ↦ deriv ψ s * H s :=
          hcont_on.continuous_of_tsupport_subset isOpen_Ioo (tsupport_mul_subset_left.trans hts)
        exact hcont.integrable_of_hasCompactSupport hK_deriv.mul_right
      simp_rw [mul_sub]
      rw [integral_sub h_int1 h_int2]
      linarith
    simpa [smul_eq_mul] using h_diff
  have hsub_cont : ContinuousOn (Φ - H) (Ioo 0 R) :=
    (hΦ_cont.mono Ioo_subset_Icc_self).sub hH_cont
  obtain ⟨C, hC⟩ :=
    hsub_cont.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hconst_dist
  intro s hs
  have hΦ_eq_ev : Φ =ᶠ[𝓝 s] fun t ↦ H t + C := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have hC_pt : Φ t - H t = C := hC ht
    linarith [hC_pt]
  have hd : HasDerivAt (fun t ↦ H t + C) (g₀ s) s := (hH_deriv s hs).add_const C
  have hG_eq : G s = ∫ t in (0 : ℝ)..s, t ^ 2 * Ψ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs.1.le] at ht
    have ht_mem : t ∈ Icc 0 R := ⟨ht.1, ht.2.trans hs.2.le⟩
    dsimp only [Ψext]
    rw [Set.projIcc_of_mem hR.le ht_mem]
  have hd' := hd.congr_of_eventuallyEq hΦ_eq_ev
  simpa [g₀, hG_eq] using hd'

/-- **Screened Walk-on-Spheres spherical integral representation** (Eq. (14),
`main.tex:723-737`): for any $\kappa > 0$, any ball $\overline{B(x, R)} \subset U$ inside an
open domain $U \subseteq \mathbb{R}^3$, and any $\phi \in C^2(U)$,
$$\phi(\mathbf{x}) = \bar P(R)\,\mathbb{E}_{\partial B(\mathbf{x}, R)}[\phi] +
\int_{B(\mathbf{x}, R)} G^c_R(\|\mathbf{y} - \mathbf{x}\|)\,
\big(-\!(\Delta - \kappa^2)\phi(\mathbf{y})\big)\,d\mathbf{y}.$$ -/
theorem screenedPoisson_wos_integral_representation
    {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hball : closedBall x R ⊆ U)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) :
    φ x = wosSurvivalWeight κ R *
        ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          φ (x + R • (θ : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere +
      ∫ y in ball x R,
        screenedBallGreen κ R ‖y - x‖ * (-(Δ φ y - κ ^ 2 * φ y)) := by
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ φ (x + y)
  let U' : Set (EuclideanSpace ℝ (Fin 3)) := (fun y ↦ x + y) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hball' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ⊆ U' := by
    intro y hy
    change x + y ∈ U
    apply hball
    simpa [mem_closedBall, dist_eq_norm] using hy
  have hu : ContDiffOn ℝ 2 u U' := by
    have htr : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ x + y) :=
      contDiff_const.add contDiff_id
    exact hφ.comp htr.contDiffOn fun y hy ↦ hy
  have hΔu_eq : ∀ y, Δ u y = Δ φ (x + y) := by
    intro y
    have heq : u = fun z ↦ φ (z + x) := by
      ext z; simp [u, add_comm]
    rw [heq, TauCeti.laplacian_comp_add_right, add_comm]
  have hu_cb : ContinuousOn u (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    hu.continuousOn.mono hball'
  have hΔu_on : ContinuousOn (Δ u) U' := hu.continuousOn_laplacian hU'
  have hΔu_cb : ContinuousOn (Δ u) (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    hΔu_on.mono hball'
  let Φ : ℝ → ℝ := fun s ↦
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u (s • (θ : _)) ∂volume.toSphere
  let Ψ : ℝ → ℝ := fun s ↦
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Δ u (s • (θ : _)) ∂volume.toSphere
  have hΦ_cont : ContinuousOn Φ (Icc 0 R) := hu_cb.integral_toSphere_smul
  have hΨ_cont : ContinuousOn Ψ (Icc 0 R) := hΔu_cb.integral_toSphere_smul
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ_cont
  let Ψext : ℝ → ℝ := fun t ↦ Ψ (Set.projIcc 0 R hR.le t)
  let Φext : ℝ → ℝ := fun t ↦ Φ (Set.projIcc 0 R hR.le t)
  have hΨext_cont : Continuous Ψext :=
    hΨ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.coe_prop _
  have hΦext_cont : Continuous Φext :=
    hΦ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.coe_prop _
  let G : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, t ^ 2 * Ψext t
  have h_t2Ψ_cont : Continuous fun t : ℝ ↦ t ^ 2 * Ψext t := (continuous_pow 2).mul hΨext_cont
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (s ^ 2 * Ψext s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (h_t2Ψ_cont.intervalIntegrable 0 s)
      (h_t2Ψ_cont.stronglyMeasurableAtFilter volume (𝓝 s)) h_t2Ψ_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
  have hΦ_deriv := sphere_integral_laplacian_primitive hR hU' hball' hu
  have hG_bound : ∀ s ∈ Icc (0 : ℝ) R, |G s| ≤ (M / 3) * s ^ 3 := by
    intro s hs
    calc |G s|
      _ ≤ ∫ t in (0 : ℝ)..s, |t ^ 2 * Ψext t| :=
          intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ t in (0 : ℝ)..s, t ^ 2 * M := by
          refine intervalIntegral.integral_mono_on hs.1
            ((h_t2Ψ_cont.abs).intervalIntegrable 0 s)
            (((continuous_pow 2).mul continuous_const).intervalIntegrable 0 s) fun t ht ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
          have htR : t ∈ Icc 0 R := ⟨ht.1, ht.2.trans hs.2⟩
          have hΨ_pt : Ψext t = Ψ t := by
            dsimp only [Ψext]; rw [Set.projIcc_of_mem hR.le htR]
          rw [hΨ_pt]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using hM t htR) (sq_nonneg t)
      _ = (M / 3) * s ^ 3 := by
          rw [intervalIntegral.integral_mul_const, integral_pow]
          ring
  set C := (4 * Real.pi * Real.sinh (κ * R))⁻¹
  let g : ℝ → ℝ := fun s ↦ screenedBallGreen κ R s
  let g₁ : ℝ → ℝ := fun s ↦ C * (-κ * s * Real.cosh (κ * (R - s)) - Real.sinh (κ * (R - s)))
  let W : ℝ → ℝ := fun s ↦ g s * G s - g₁ s * Φ s
  let h_cont : ℝ → ℝ := fun s ↦
    C * (s * Real.sinh (κ * (R - s))) * (Ψext s - κ ^ 2 * Φext s)
  have hh_cont : Continuous h_cont :=
    (continuous_const.mul (continuous_id.mul (Real.continuous_sinh.comp
      (continuous_const.mul (continuous_const.sub continuous_id))))).mul
      (hΨext_cont.sub (continuous_const.mul hΦext_cont))
  let I : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, h_cont t
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (h_cont s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 s)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hh_cont.continuousAt
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun s ↦ (hI_deriv s).continuousAt
  have hW_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt W (h_cont s) s := by
    intro s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have hg_d : HasDerivAt g (g₁ s / s ^ 2) s := by
      have hg_eq : g = fun t ↦ C * (Real.sinh (κ * (R - t)) / t) := by
        ext t; simp only [g, screenedBallGreen_def, C]; ring
      rw [hg_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ C * (Real.sinh (κ * (R - t)) / t))
          (C * ((-κ * Real.cosh (κ * (R - s)) * s -
            Real.sinh (κ * (R - s)) * 1) / s ^ 2)) s := by
        simpa using ((hasDerivAt_sinh_mul_sub' κ R s).fun_div (hasDerivAt_id s) hs0).const_mul C
      convert hd using 1
      dsimp only [g₁]
      ring
    have hg₁_d : HasDerivAt g₁ (κ ^ 2 * C * s * Real.sinh (κ * (R - s))) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -κ * t * Real.cosh (κ * (R - t)))
          ((-κ * Real.cosh (κ * (R - s))) + (-κ * s) * (-κ * Real.sinh (κ * (R - s)))) s := by
        simpa using ((hasDerivAt_id s).const_mul (-κ)).fun_mul (hasDerivAt_cosh_mul_sub' κ R s)
      have hd := (h1.sub (hasDerivAt_sinh_mul_sub' κ R s)).const_mul C
      convert hd using 1
      ring
    have hG_s : HasDerivAt G (s ^ 2 * Ψ s) s := by
      have hΨ_pt : Ψext s = Ψ s := by
        dsimp only [Ψext]; rw [Set.projIcc_of_mem hR.le (Ioo_subset_Icc_self hs)]
      simpa [hΨ_pt] using hG_deriv s
    have hΦ_s : HasDerivAt Φ (G s / s ^ 2) s := by
      have h_eq : G s = ∫ t in (0 : ℝ)..s, t ^ 2 * Ψ t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hs.1.le] at ht
        dsimp only [Ψext]
        rw [Set.projIcc_of_mem hR.le ⟨ht.1, ht.2.trans hs.2.le⟩]
      simpa [h_eq] using hΦ_deriv s hs
    have hW_d := (hg_d.mul hG_s).sub (hg₁_d.mul hΦ_s)
    convert hW_d using 1
    have hΨ_pt : Ψext s = Ψ s := by
      dsimp only [Ψext]; rw [Set.projIcc_of_mem hR.le (Ioo_subset_Icc_self hs)]
    have hΦ_pt : Φext s = Φ s := by
      dsimp only [Φext]; rw [Set.projIcc_of_mem hR.le (Ioo_subset_Icc_self hs)]
    dsimp only [h_cont, g, g₁]
    rw [hΨ_pt, hΦ_pt, screenedBallGreen_def]
    have hsinh_ne : Real.sinh (κ * R) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hR)).ne'
    dsimp only [C]
    field_simp
    ring
  have h_interval_eq : ∀ ε R₁, 0 < ε → ε < R₁ → R₁ < R →
      W R₁ - W ε = I R₁ - I ε := by
    intro ε R₁ hε hεR hR₁
    have hsub : ∀ s ∈ uIcc ε R₁, HasDerivAt (fun t ↦ W t - I t) 0 s := by
      intro s hs
      rw [uIcc_of_le hεR.le] at hs
      have hs_mem : s ∈ Ioo 0 R := ⟨lt_of_lt_of_le hε hs.1, lt_of_le_of_lt hs.2 hR₁⟩
      simpa using (hW_deriv s hs_mem).fun_sub (hI_deriv s)
    have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt hsub
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hzero
    linarith
  have hW_right : Tendsto W (𝓝[<] R)
      (𝓝 (wosSurvivalWeight κ R *
        ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          u (R • (θ : _)) ∂volume.toSphere)) := by
    have hg_cont_R : ContinuousAt (fun s : ℝ ↦ C * (Real.sinh (κ * (R - s)) / s)) R :=
      continuousAt_const.mul ((Real.continuous_sinh.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousAt.div continuousAt_id hR.ne')
    have hg_tend : Tendsto g (𝓝[<] R) (𝓝 0) := by
      have h0 : C * (Real.sinh (κ * (R - R)) / R) = 0 := by simp
      have heq : g = fun s : ℝ ↦ C * (Real.sinh (κ * (R - s)) / s) := by
        ext s; simp only [g, screenedBallGreen_def, C]; ring
      rw [heq, ← h0]
      exact hg_cont_R.continuousWithinAt
    have hG_tend : Tendsto G (𝓝[<] R) (𝓝 (G R)) := hG_cont.continuousAt.mono_left nhdsWithin_le_nhds
    have hg₁_cont : Continuous g₁ :=
      continuous_const.mul (((continuous_const.mul continuous_id).mul
        (Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id)))).sub
        (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    have hg₁_tend : Tendsto g₁ (𝓝[<] R) (𝓝 (-wosSurvivalWeight κ R / (4 * Real.pi))) := by
      have hval : g₁ R = -wosSurvivalWeight κ R / (4 * Real.pi) := by
        dsimp only [g₁, C]
        rw [wosSurvivalWeight_def, sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero]
        have hsinh_ne : Real.sinh (κ * R) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hR)).ne'
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      rw [← hval]
      exact hg₁_cont.continuousAt.mono_left nhdsWithin_le_nhds
    have hΦ_tend : Tendsto Φ (𝓝[<] R) (𝓝 (Φ R)) :=
      (hΦ_cont R ⟨hR.le, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nhdsWithin_le_nhds
          (by filter_upwards [Ioo_mem_nhdsLT hR] with t ht; exact Ioo_subset_Icc_self ht))
    have havg : Φ R = (4 * Real.pi) *
        ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u (R • (θ : _)) ∂volume.toSphere := by
      rw [average_eq, smul_eq_mul, ← toSphere_real_univ_fin_three, ← mul_assoc,
        mul_inv_cancel₀ (by rw [toSphere_real_univ_fin_three]; positivity), one_mul]
    have hlim :
        Tendsto W (𝓝[<] R) (𝓝 (0 * G R - (-wosSurvivalWeight κ R / (4 * Real.pi)) * Φ R)) :=
      (hg_tend.mul hG_tend).sub (hg₁_tend.mul hΦ_tend)
    convert hlim using 2
    rw [havg]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have h_with_left : ∀ ε, 0 < ε → ε < R →
      wosSurvivalWeight κ R *
          ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            u (R • (θ : _)) ∂volume.toSphere - W ε =
        I R - I ε := by
    intro ε hε hεR
    have h_ev : ∀ᶠ R₁ in 𝓝[<] R, W R₁ - W ε = I R₁ - I ε := by
      filter_upwards [Ioo_mem_nhdsLT hεR] with R₁ hR₁
      exact h_interval_eq ε R₁ hε hR₁.1 hR₁.2
    have h1 : Tendsto (fun R₁ ↦ W R₁ - W ε) (𝓝[<] R)
        (𝓝 (wosSurvivalWeight κ R *
          ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            u (R • (θ : _)) ∂volume.toSphere - W ε)) :=
      hW_right.sub tendsto_const_nhds
    have h2 : Tendsto (fun R₁ ↦ I R₁ - I ε) (𝓝[<] R) (𝓝 (I R - I ε)) :=
      (hI_cont.continuousAt.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    exact tendsto_nhds_unique (h1.congr' h_ev) h2
  have hW_left : Tendsto W (𝓝[>] 0) (𝓝 (u 0)) := by
    have hgG_tend : Tendsto (fun s ↦ g s * G s) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      have hsinh_bd : ∀ s ∈ Icc (0 : ℝ) R, |Real.sinh (κ * (R - s))| ≤ Real.sinh (κ * R) := by
        intro s hs
        have h1 : 0 ≤ κ * (R - s) := mul_nonneg hκ.le (sub_nonneg.mpr hs.2)
        have h2 : κ * (R - s) ≤ κ * R := mul_le_mul_of_nonneg_left (sub_le_self R hs.1) hκ.le
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr h1)]
        exact Real.sinh_le_sinh.mpr h2
      let A := (4 * Real.pi)⁻¹ * (|M| / 3 + 1) + 1
      have hA_pos : 0 < A := by positivity
      refine ⟨min R (Real.sqrt (δ / A)), lt_min hR (Real.sqrt_pos.mpr (div_pos hδ hA_pos)), ?_⟩
      intro s hs hdist
      have hs_pos : 0 < s := hs
      have hs_lt : s < min R (Real.sqrt (δ / A)) := by
        simpa [Real.dist_eq, abs_of_pos hs_pos] using hdist
      have hs_R : s < R := lt_of_lt_of_le hs_lt (min_le_left _ _)
      have hs_mem : s ∈ Icc (0 : ℝ) R := ⟨hs_pos.le, hs_R.le⟩
      have hGs := hG_bound s hs_mem
      have h_norm_eq : dist (g s * G s) 0 = |g s| * |G s| := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
      rw [h_norm_eq]
      have hgs_le : |g s| ≤ (4 * Real.pi)⁻¹ * s⁻¹ := by
        dsimp only [g]
        rw [screenedBallGreen_def, abs_div, abs_of_pos (mul_pos (mul_pos (mul_pos (by norm_num)
          Real.pi_pos) hs_pos) (Real.sinh_pos_iff.mpr (mul_pos hκ hR)))]
        calc
          |Real.sinh (κ * (R - s))| / (4 * Real.pi * s * Real.sinh (κ * R))
            ≤ Real.sinh (κ * R) / (4 * Real.pi * s * Real.sinh (κ * R)) :=
              div_le_div_of_nonneg_right (hsinh_bd s hs_mem) (by positivity)
          _ = (4 * Real.pi)⁻¹ * s⁻¹ := by
              have hsinh_ne : Real.sinh (κ * R) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hR)).ne'
              field_simp
      have hGs_le : |G s| ≤ (|M| / 3 + 1) * s ^ 3 := by
        have : M / 3 ≤ |M| / 3 + 1 := by linarith [le_abs_self M]
        exact hGs.trans (mul_le_mul_of_nonneg_right this (pow_nonneg hs_pos.le 3))
      have hs_sq_lt : s ^ 2 < δ / A := by
        have hlt_sq : s < Real.sqrt (δ / A) := lt_of_lt_of_le hs_lt (min_le_right _ _)
        calc
          s ^ 2 < (Real.sqrt (δ / A)) ^ 2 := by nlinarith [hs_pos]
          _ = δ / A := Real.sq_sqrt (div_pos hδ hA_pos).le
      calc
        |g s| * |G s| ≤ ((4 * Real.pi)⁻¹ * s⁻¹) * ((|M| / 3 + 1) * s ^ 3) :=
          mul_le_mul hgs_le hGs_le (abs_nonneg _) (by positivity)
        _ = (4 * Real.pi)⁻¹ * (|M| / 3 + 1) * s ^ 2 := by
            have hs0 : s ≠ 0 := hs_pos.ne'
            field_simp
        _ ≤ A * s ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (sq_nonneg s)
        _ < A * (δ / A) := mul_lt_mul_of_pos_left hs_sq_lt hA_pos
        _ = δ := mul_div_cancel₀ δ hA_pos.ne'
    have hg₁_cont : Continuous g₁ :=
      continuous_const.mul (((continuous_const.mul continuous_id).mul
        (Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id)))).sub
        (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    have hg₁_tend : Tendsto g₁ (𝓝[>] 0) (𝓝 (-(4 * Real.pi)⁻¹)) := by
      have hval : g₁ 0 = -(4 * Real.pi)⁻¹ := by
        dsimp only [g₁, C]
        have hsinh_ne : Real.sinh (κ * R) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hR)).ne'
        simp only [mul_zero, zero_mul, sub_zero, zero_sub]
        field_simp
      rw [← hval]
      exact hg₁_cont.continuousAt.mono_left nhdsWithin_le_nhds
    have hΦ_tend : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)) :=
      (hΦ_cont 0 ⟨le_rfl, hR.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nhdsWithin_le_nhds
          (by filter_upwards [Ioo_mem_nhdsGT hR] with t ht; exact Ioo_subset_Icc_self ht))
    have hΦ0 : Φ 0 = (4 * Real.pi) * u 0 := by
      dsimp only [Φ]
      simp_rw [zero_smul]
      rw [integral_const, smul_eq_mul, toSphere_real_univ_fin_three]
    have hlim : Tendsto W (𝓝[>] 0) (𝓝 (0 - (-(4 * Real.pi)⁻¹) * Φ 0)) :=
      hgG_tend.sub (hg₁_tend.mul hΦ_tend)
    convert hlim using 2
    rw [hΦ0]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have h_I_eq : wosSurvivalWeight κ R *
      ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u (R • (θ : _)) ∂volume.toSphere - u 0 = I R := by
    have h_ev : ∀ᶠ ε in 𝓝[>] 0,
        wosSurvivalWeight κ R *
          ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            u (R • (θ : _)) ∂volume.toSphere - W ε = I R - I ε := by
      filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
      exact h_with_left ε hε.1 hε.2
    have h1 : Tendsto (fun ε ↦ wosSurvivalWeight κ R *
        ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          u (R • (θ : _)) ∂volume.toSphere - W ε) (𝓝[>] 0)
        (𝓝 (wosSurvivalWeight κ R *
          ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            u (R • (θ : _)) ∂volume.toSphere - u 0)) :=
      tendsto_const_nhds.sub hW_left
    have h2 : Tendsto (fun ε ↦ I R - I ε) (𝓝[>] 0) (𝓝 (I R - I 0)) :=
      tendsto_const_nhds.sub (hI_cont.continuousAt.mono_left nhdsWithin_le_nhds)
    have hI0 : I 0 = 0 := intervalIntegral.integral_same
    simpa [hI0] using tendsto_nhds_unique (h1.congr' h_ev) h2
  have h_ball_int : ∫ y in ball x R, screenedBallGreen κ R ‖y - x‖ * (-(Δ φ y - κ ^ 2 * φ y)) =
      -I R := by
    have htr_ball : ∫ y in ball x R, screenedBallGreen κ R ‖y - x‖ * (-(Δ φ y - κ ^ 2 * φ y)) =
        ∫ y in ball 0 R, g ‖y‖ * (-(Δ u y - κ ^ 2 * u y)) := by
      rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add]
      refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      simp [g, u, hΔu_eq, add_comm]
    rw [htr_ball]
    have hint_neg : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
        g ‖y‖ * (-(Δ u y - κ ^ 2 * u y))) (ball 0 R) := by
      obtain ⟨N, hN⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
        |>.exists_bound_of_continuousOn (hΔu_cb.sub (continuousOn_const.mul hu_cb)).neg
      have hg_int := integrableOn_screenedBallGreen hκ hR (0 : EuclideanSpace ℝ (Fin 3))
      have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 3) ↦
          g ‖y‖ * (-(Δ u y - κ ^ 2 * u y))) (volume.restrict (ball 0 R)) := by
        have hgnn : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖)
            (volume.restrict (ball 0 R)) := by
          simpa using hg_int.aestronglyMeasurable
        exact hgnn.mul (((hΔu_cb.sub (continuousOn_const.mul hu_cb)).neg.mono
          ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      refine ((hg_int.norm.const_mul N).mono' hmeas ?_)
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hy_cb := ball_subset_closedBall hy
      have hby : ‖-(Δ u y - κ ^ 2 * u y)‖ ≤ N := hN y hy_cb
      calc ‖g ‖y‖ * (-(Δ u y - κ ^ 2 * u y))‖
        _ = ‖g ‖y‖‖ * ‖-(Δ u y - κ ^ 2 * u y)‖ := norm_mul _ _
        _ ≤ N * ‖g ‖y‖‖ := by
            rw [mul_comm N]
            exact mul_le_mul_of_nonneg_left hby (norm_nonneg _)
        _ = N * ‖screenedBallGreen κ R ‖y - 0‖‖ := by simp [g]
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_neg]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
    rw [hfin]
    have hinner : ∀ s ∈ Ioo 0 R, s ^ 2 •
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          g ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖ *
            (-(Δ u (s • (θ : EuclideanSpace ℝ (Fin 3))) -
              κ ^ 2 * u (s • (θ : EuclideanSpace ℝ (Fin 3))))) ∂volume.toSphere =
        -h_cont s := by
      intro s hs
      have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖ = s := fun θ ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
      simp_rw [hnorm, smul_eq_mul, mul_neg]
      have hmap : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          s • (θ : EuclideanSpace ℝ (Fin 3)) :=
        continuous_subtype_val.const_smul s
      have hθ_int1 : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          Δ u (s • (θ : EuclideanSpace ℝ (Fin 3)))) volume.toSphere := by
        have hc : ContinuousOn (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            Δ u (s • (θ : EuclideanSpace ℝ (Fin 3)))) univ :=
          hΔu_cb.comp hmap.continuousOn fun θ _ ↦ by
            rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
              Real.norm_of_nonneg hs.1.le]
            exact hs.2.le
        exact (continuousOn_univ.mp hc).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hθ_int2 : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          κ ^ 2 * u (s • (θ : EuclideanSpace ℝ (Fin 3)))) volume.toSphere := by
        have hc : ContinuousOn (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            u (s • (θ : EuclideanSpace ℝ (Fin 3)))) univ :=
          hu_cb.comp hmap.continuousOn fun θ _ ↦ by
            rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
              Real.norm_of_nonneg hs.1.le]
            exact hs.2.le
        exact (continuous_const.mul (continuousOn_univ.mp hc)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h_sub_int : (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          -(g s * (Δ u (s • (θ : EuclideanSpace ℝ (Fin 3))) -
            κ ^ 2 * u (s • (θ : EuclideanSpace ℝ (Fin 3))))) ∂volume.toSphere) =
          -(g s * (Ψ s - κ ^ 2 * Φ s)) := by
        rw [integral_neg, MeasureTheory.integral_const_mul, integral_sub hθ_int1 hθ_int2,
          MeasureTheory.integral_const_mul]
      rw [h_sub_int]
      have hΨ_pt : Ψext s = Ψ s := by
        dsimp only [Ψext]; rw [Set.projIcc_of_mem hR.le (Ioo_subset_Icc_self hs)]
      have hΦ_pt : Φext s = Φ s := by
        dsimp only [Φext]; rw [Set.projIcc_of_mem hR.le (Ioo_subset_Icc_self hs)]
      dsimp only [h_cont, g]
      rw [hΨ_pt, hΦ_pt, screenedBallGreen_def]
      have hs0 : s ≠ 0 := hs.1.ne'
      have hsinh_ne : Real.sinh (κ * R) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hR)).ne'
      dsimp only [C]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_neg]
  have havg_eq : ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      u (R • (θ : _)) ∂volume.toSphere =
      ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x + R • (θ : _)) ∂volume.toSphere := rfl
  have hu0 : u 0 = φ x := by simp [u]
  rw [havg_eq, hu0] at h_I_eq
  linarith

/-- Homogeneous Walk-on-Spheres mean-value identity: when $(\Delta - \kappa^2)\phi = 0$ on
$B(x, R)$, $\phi(x) = \bar P(R)\,\mathbb{E}_{\partial B(x, R)}[\phi]$ (Eq. (14)). -/
theorem screenedPoisson_wos_meanValue
    {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hball : closedBall x R ⊆ U)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (hpde : ∀ y ∈ ball x R, Δ φ y - κ ^ 2 * φ y = 0) :
    φ x = wosSurvivalWeight κ R *
      ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x + R • (θ : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere := by
  have hrep := screenedPoisson_wos_integral_representation hκ hR hU hball hφ
  have hzero : ∫ y in ball x R, screenedBallGreen κ R ‖y - x‖ * (-(Δ φ y - κ ^ 2 * φ y)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    simp [hpde y hy]
  linarith

/-- Total Green's mass / expected occupation time identity on a ball of radius $R$ ($\phi \equiv 1$
in Eq. (14)):
$\int_{B(x, R)} G^c_R(\|y - x\|)\,dy = \frac{1 - \bar P(R)}{\kappa^2}$. -/
theorem integral_screenedBallGreen_eq {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ y in ball x R, screenedBallGreen κ R ‖y - x‖ = (1 - wosSurvivalWeight κ R) / κ ^ 2 := by
  have hrep := screenedPoisson_wos_integral_representation hκ hR isOpen_univ
    (subset_univ (closedBall x R)) (contDiffOn_const (c := (1 : ℝ)))
  have hlap : ∀ y : EuclideanSpace ℝ (Fin 3),
      Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) y = 0 := fun y ↦ by simp
  have havg :
      ⨍ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (1 : ℝ) ∂volume.toSphere = 1 := by
    simp only [average_eq, integral_const, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by rw [toSphere_real_univ_fin_three]; positivity)
  have hint_rewr :
      ∫ y in ball x R,
          screenedBallGreen κ R ‖y - x‖ *
            (-(Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) y - κ ^ 2 * 1)) =
        κ ^ 2 * ∫ y in ball x R, screenedBallGreen κ R ‖y - x‖ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
    rw [hlap y]
    ring
  rw [havg, mul_one, hint_rewr] at hrep
  have hκ2 : κ ^ 2 ≠ 0 := (pow_pos hκ 2).ne'
  field_simp
  linarith

/-- **Concrete 3D ball Born sensitivity Frechet derivative** (combining Eq. (14) and
Eq. (16)): if a jointly $C^3$ family $\Phi_\varepsilon$ solves
$(\Delta - (c_0 + \varepsilon\delta c))\Phi_\varepsilon = -f$ on a neighborhood of
$\overline{B(\mathbf{x}_d, R)}$ and the variation
$\delta\phi = \partial_\varepsilon|_{\varepsilon=0} \Phi_\varepsilon$ vanishes on the sphere
$\partial B(\mathbf{x}_d, R)$, then the Screened Walk-on-Spheres representation
Eq. (14) yields the exact Frechet derivative
$$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} \Phi_\varepsilon(\mathbf{x}_d) =
-\int_{B(\mathbf{x}_d, R)} G^{c_0}_R(\|\mathbf{x} - \mathbf{x}_d\|)\,
\Phi_0(\mathbf{x})\,\delta c(\mathbf{x})\,d\mathbf{x}.$$ -/
theorem hasDerivAt_ball_measurement_eq_bornSensitivity
    {Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {dc f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {xd : EuclideanSpace ℝ (Fin 3)} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (hU : IsOpen U) (hball : closedBall xd R ⊆ U)
    (hΦ : ∀ x ∈ U, ContDiffAt ℝ 3 (Function.uncurry Φ) (0, x))
    (hpde : ∀ x ∈ ball xd R, ∀ᶠ ε in 𝓝 (0 : ℝ),
      Δ (Φ ε) x - (κ ^ 2 + ε * dc x) * Φ ε x = -f x)
    (hbdy : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      deriv (fun ε ↦ Φ ε (xd + R • (θ : EuclideanSpace ℝ (Fin 3)))) 0 = 0) :
    HasDerivAt (fun ε ↦ Φ ε xd)
      (bornSensitivity (fun x y ↦ screenedBallGreen κ R ‖y - x‖)
        (Φ 0) dc (ball xd R) xd) 0 := by
  let δφ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ deriv (fun ε ↦ Φ ε y) 0
  have hδφ_cd : ContDiffOn ℝ 2 δφ U := fun x hx ↦
    (hasDerivAt_laplacian_of_family (hΦ x hx)).1.contDiffWithinAt
  have hwos := screenedPoisson_wos_integral_representation hκ hR hU hball hδφ_cd
  have havg_zero : ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      δφ (xd + R • (θ : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere = 0 := by
    simp [δφ, hbdy]
  rw [havg_zero, mul_zero, zero_add] at hwos
  exact hasDerivAt_measurement_eq_bornSensitivity measurableSet_ball
    (fun x hx ↦ hΦ x (hball (ball_subset_closedBall hx)))
    (hΦ xd (hball (mem_closedBall_self hR.le))) hpde hwos

end Papers.arxiv_2606_29387

end
