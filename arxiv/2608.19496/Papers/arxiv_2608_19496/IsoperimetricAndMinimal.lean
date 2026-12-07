module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Grinfeld, "A Method for Preserving
   Geometric Meaning in the Calculus of Variations", arXiv:2608.19496v2,
   https://arxiv.org/abs/2608.19496. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19496.CurveTransport
public import PaperLib.Analysis.CalculusOfVariations.BoundaryVariation
public import PaperLib.Analysis.CalculusOfVariations.DomainVariation
public import PaperLib.Geometry.HypersurfaceRigidity.HeintzeKarcherAlmgren
public import PaperLib.Geometry.Riemannian.ClairautSurface.Revolution
public import PaperLib.Geometry.MinimalSurface.MinimalGraph
public import PaperLib.Geometry.MinimalSurface.CatenoidGraph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Isoperimetric Problem, Minimal Surfaces, and Coordinate Reductions

Formalizes the higher-dimensional integral transport laws, the isoperimetric problem, minimal
surface criteria, and coordinate reductions to Euler's and Lagrange's equations from Sections 1, 4,
and 5 of Pavel Grinfeld, *A Method for Preserving Geometric Meaning in the Calculus of Variations*
(`arXiv:2608.19496v2`):

- **Section 1 (Higher-dimensional domain and surface integral evolution, Section 4, eqs. (15),
  (18))**: $d$-dimensional Reynolds transport for time-dependent scalar fields
  (`hasDerivAt_domainIntegral_timeDependent`) and domain volume
  (`hasDerivAt_domainVolume_gaussGreen`), together with $d$-dimensional hypersurface patch integral
  (`hasDerivAt_hypersurfacePatchIntegral`) and area (`hasDerivAt_hypersurfacePatchArea`) evolution
  laws.
- **Section 2 (The isoperimetric problem, Section 5, eqs. (19)–(22))**:
  - Counterexample (`erratum_eq19_extraneous_integrand_counterexample`) showing that the printed
    extraneous integrand $F$ in eq. (19) falsifies eq. (20) whenever $F \not\equiv 1$.
  - Repaired isoperimetric Lagrangian (`isoperimetricLagrangian`) and its first variation
    (`hasDerivAt_isoperimetricLagrangian`).
  - Constant mean curvature equilibrium (`isoperimetric_constant_meanCurvature`), 2D circle
    characterization (`planarCurve_subset_sphere_of_const_curvature`,
    `closed_planarCurve_image_eq_sphere_of_const_meanCurvature`,
    `isoperimetric_2d_circle_characterization`), $n$-dimensional Alexandrov sphere characterization
    (`isoperimetric_nd_constant_meanCurvature_sphere`), and the unit disk/circle witness
    (`witness_isoperimetric_unitDisk`).
- **Section 3 (Minimal surface patch with fixed boundary, Section 5, eqs. (23), (2))**:
  fixed-endpoint length variation (`hasDerivAt_curveLength_fixedEndpoints`), vanishing mean
  curvature equilibrium (`minimalCurve_meanCurvature_eq_zero`), line-segment witness
  (`witness_minimalCurve_lineSegment`), and 2-surface minimal vector/graph equivalences
  (`minimalSurface_meanCurvatureVector_eq_zero_iff`, `minimalGraph_meanCurvature_eq_zero_iff`).
- **Section 4 (Euler's minimal surface of revolution ODE, Section 1, eq. (1) and Section 5)**:
  mean curvature formula (`meanCurvature_revolutionProfileSurface`), equivalence with
  $y_{xx} y - y_x^2 - 1 = 0$ (`euler_minimal_revolution_ode_iff_meanCurvature_zero`), and the
  catenary solution (`catenary_solves_euler_ode`,
  `meanCurvature_revolutionProfileSurface_catenary`).
- **Section 5 (Lagrange's minimal graph PDE and sign-error counterexample, Section 1, eq. (3) and
  Section 5)**: equivalence with
  $(1 + u_y^2) u_{xx} - 2 u_x u_y u_{xy} + (1 + u_x^2) u_{yy} = 0$
  (`lagrange_minimal_graph_pde_iff_meanCurvature_zero`), counterexample via the helicoid minimal
  graph $z(x, y) = \arctan(y / x)$ showing the printed $+2 z_x z_y z_{xy}$ sign in eq. (3) is
  false (`erratum_lagrange_eq3_plus_sign_counterexample`), and catenoid graph minimality
  (`catenoidGraph_minimalSurface`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real InnerProductSpace ContDiff Matrix Gradient

namespace Papers.arxiv_2608_19496

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Higher-Dimensional Domain & Surface Integral Evolution (Section 4) -/

/-- **$d$-dimensional Reynolds transport theorem for time-dependent scalar fields
(Section 4, eq. (15)).**
For a $C^1$ time-dependent scalar field $F(t, x)$ on a moving Gauss--Green domain
$T_t(\Omega) = (I + t V_0)(\Omega)$,
$$\left.\frac{d}{dt}\right|_{t=0} \int_{T_t(\Omega)} F(t, x)\,dx =
  \int_\Omega \frac{\partial F}{\partial t}(0, x)\,dx +
  \int_{\partial\Omega} F(0, x) \langle V_0(x), \nu(x) \rangle\,dS.$$ -/
theorem hasDerivAt_domainIntegral_timeDependent
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {B : MeasureTheory.GaussGreenBundle d}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB : MeasureTheory.IsGaussGreenBoundaryDomain Ω B)
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F))
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV₀ : ContDiff ℝ 1 V₀) :
    HasDerivAt (fun t : ℝ ↦ ∫ y in Calculus.identityPerturb V₀ t '' Ω, F t y)
      ((∫ x in Ω, deriv (fun t ↦ F t x) 0) +
        ∫ x in frontier Ω, F 0 x * ⟪V₀ x, B.outwardNormal x⟫_ℝ ∂B.boundaryMeasure) 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hY : ContDiff ℝ 1 (F 0) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hd0 := PaperLib.Calculus.hasDerivAt_setIntegral_identityPerturb_zero hΩ_meas hΩ_bdd hY hV₀
  rw [((MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hB).2.2.2.2.2.2.2
      (fun z ↦ F 0 z • V₀ z) (hY.fun_smul hV₀)).2.2,
    setIntegral_congr_fun isClosed_frontier.measurableSet
      (fun x _ ↦ real_inner_smul_left _ _ _)] at hd0
  have hF_cont : Continuous (Function.uncurry F) := hF.continuous
  have hF_diff : Differentiable ℝ (Function.uncurry F) := hF.differentiable one_ne_zero
  have hV_diff : Differentiable ℝ V₀ := hV₀.differentiable one_ne_zero
  let detFn : (E →L[ℝ] E) → ℝ := ContinuousLinearMap.det
  have hdet_cd : ContDiff ℝ ∞ detFn := ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := E) (r := ∞)
  let L : ℝ → E → (E →L[ℝ] E) := fun t x ↦ ContinuousLinearMap.id ℝ E + t • fderiv ℝ V₀ x
  let Φ : ℝ → E → ℝ := fun t x ↦
    detFn (L t x) * (F t (Calculus.identityPerturb V₀ t x) - F 0 (Calculus.identityPerturb V₀ t x))
  let Φ' : ℝ → E → ℝ := fun t x ↦
    fderiv ℝ detFn (L t x) (fderiv ℝ V₀ x) *
        (F t (Calculus.identityPerturb V₀ t x) - F 0 (Calculus.identityPerturb V₀ t x)) +
      detFn (L t x) *
        (fderiv ℝ (Function.uncurry F) (t, Calculus.identityPerturb V₀ t x) ((1 : ℝ), V₀ x) -
          fderiv ℝ (Function.uncurry F) (0, Calculus.identityPerturb V₀ t x) ((0 : ℝ), V₀ x))
  have hL_cont : Continuous (Function.uncurry L) := continuous_const.add
    (continuous_fst.smul ((hV₀.continuous_fderiv one_ne_zero).comp continuous_snd))
  have hpert_cont : Continuous (fun p : ℝ × E ↦ Calculus.identityPerturb V₀ p.1 p.2) :=
    continuous_snd.add (continuous_fst.smul (hV₀.continuous.comp continuous_snd))
  have hΦ_cont : ∀ t : ℝ, Continuous (Φ t) := fun t ↦
    have hp_t := Calculus.continuous_identityPerturb hV₀.continuous t
    (hdet_cd.continuous.comp (hL_cont.comp (continuous_const.prodMk continuous_id))).mul
      ((hF_cont.comp (continuous_const.prodMk hp_t)).sub
        (hF_cont.comp (continuous_const.prodMk hp_t)))
  have hDF_cont : Continuous (fderiv ℝ (Function.uncurry F)) := hF.continuous_fderiv one_ne_zero
  have hΦ'_cont : Continuous (Function.uncurry Φ') :=
    ((((hdet_cd.continuous_fderiv (by simp)).comp hL_cont).clm_apply
        ((hV₀.continuous_fderiv one_ne_zero).comp continuous_snd)).mul
      ((hF_cont.comp (continuous_fst.prodMk hpert_cont)).sub
        (hF_cont.comp (continuous_const.prodMk hpert_cont)))).add
    ((hdet_cd.continuous.comp hL_cont).mul
      (((hDF_cont.comp (continuous_fst.prodMk hpert_cont)).clm_apply
          (continuous_const.prodMk (hV₀.continuous.comp continuous_snd))).sub
        ((hDF_cont.comp (continuous_const.prodMk hpert_cont)).clm_apply
          (continuous_const.prodMk (hV₀.continuous.comp continuous_snd)))))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hΩ_bdd.isCompact_closure).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ closure Ω) hΦ'_cont.continuousOn
  have : IsFiniteMeasure ((volume : Measure E).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hΦ_deriv : ∀ x : E, ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s x) (Φ' t x) t := fun x t ↦ by
    have hL_d : HasDerivAt (fun s : ℝ ↦ L s x) (fderiv ℝ V₀ x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (fderiv ℝ V₀ x)).const_add
        (ContinuousLinearMap.id ℝ E)
    have hp_d : HasDerivAt (fun s : ℝ ↦ Calculus.identityPerturb V₀ s x) (V₀ x) t := by
      simp_rw [Calculus.identityPerturb_def]
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (V₀ x)).const_add x
    have hpair1 : HasDerivAt (fun s ↦ (s, Calculus.identityPerturb V₀ s x))
        ((1 : ℝ), V₀ x) t := (hasDerivAt_id t).prodMk hp_d
    have hpair0 : HasDerivAt (fun s ↦ ((0 : ℝ), Calculus.identityPerturb V₀ s x))
        ((0 : ℝ), V₀ x) t := (hasDerivAt_const t (0 : ℝ)).prodMk hp_d
    exact ((hdet_cd.differentiable (by simp) (L t x)).hasFDerivAt.comp_hasDerivAt t hL_d).mul
      (((hF_diff (t, Calculus.identityPerturb V₀ t x)).hasFDerivAt.comp_hasDerivAt t hpair1).sub
       ((hF_diff (0, Calculus.identityPerturb V₀ t x)).hasFDerivAt.comp_hasDerivAt t hpair0))
  have hΦ0_int : Integrable (Φ 0) ((volume : Measure E).restrict Ω) := by
    rw [show Φ 0 = 0 from funext fun x ↦ by simp [Φ]]; exact integrable_zero _ _ _
  obtain ⟨-, hdom⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E).restrict Ω) (F := Φ) (F' := Φ') (bound := fun _ ↦ max M 0)
    (s := Icc (-1 : ℝ) 1) (x₀ := 0) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t ↦ (hΦ_cont t).aestronglyMeasurable) hΦ0_int
    (hΦ'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hΩ_meas] with x hx t ht
        exact (hM (t, x) ⟨ht, subset_closure hx⟩).trans (le_max_left M 0))
    (integrable_const (max M 0)) (Eventually.of_forall fun x t _ ↦ hΦ_deriv x t)
  have hΦ'0_eq : ∀ x : E, Φ' 0 x = deriv (fun t ↦ F t x) 0 := fun x ↦ by
    have hlin : fderiv ℝ (Function.uncurry F) (0, x) ((1 : ℝ), V₀ x) -
        fderiv ℝ (Function.uncurry F) (0, x) ((0 : ℝ), V₀ x) =
        fderiv ℝ (Function.uncurry F) (0, x) ((1 : ℝ), (0 : E)) := by
      rw [← map_sub]; congr 1; apply Prod.ext <;> simp
    have hpair_t : HasDerivAt (fun t : ℝ ↦ (t, x)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    have hderiv_t := (hF_diff (0, x)).hasFDerivAt.comp_hasDerivAt 0 hpair_t
    change HasDerivAt (fun t ↦ F t x)
      (fderiv ℝ (Function.uncurry F) (0, x) ((1 : ℝ), (0 : E))) 0 at hderiv_t
    dsimp only [Φ']
    rw [Calculus.identityPerturb_zero, sub_self, mul_zero, zero_add,
      show detFn (L 0 x) = 1 by simp [L, detFn, ContinuousLinearMap.det], one_mul, hlin,
      hderiv_t.deriv]
  simp_rw [hΦ'0_eq] at hdom
  have hsum_deriv := hd0.fun_add hdom
  rw [add_comm] at hsum_deriv
  refine hsum_deriv.congr_of_eventuallyEq ?_
  filter_upwards [PaperLib.Calculus.eventually_identityPerturb_bounded_set hΩ_bdd hV₀] with t ht
  obtain ⟨hinj, hdet_pos, -, -, -⟩ := ht
  have hchg : ∀ g : E → ℝ, (∫ y in Calculus.identityPerturb V₀ t '' Ω, g y) =
      ∫ x in Ω, detFn (L t x) * g (Calculus.identityPerturb V₀ t x) := fun g ↦ by
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hΩ_meas
      (fun x _ ↦ (Calculus.hasFDerivAt_identityPerturb (hV_diff x).hasFDerivAt t).congr_fderiv
        (Calculus.fderiv_identityPerturb (hV_diff x) t).symm |>.hasFDerivWithinAt)
      (hinj.mono subset_closure) g]
    refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
    dsimp only [L, detFn]
    rw [abs_of_pos (hdet_pos x (subset_closure hx)), smul_eq_mul,
      Calculus.fderiv_identityPerturb (hV_diff x) t]
  have hint_0 : IntegrableOn (fun x ↦ detFn (L t x) * F 0 (Calculus.identityPerturb V₀ t x)) Ω :=
    (((hdet_cd.continuous.comp (hL_cont.comp (continuous_const.prodMk continuous_id))).mul
      (hF_cont.comp (continuous_const.prodMk
        (Calculus.continuous_identityPerturb hV₀.continuous t)))).continuousOn.integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hint_Φ : IntegrableOn (Φ t) Ω :=
    ((hΦ_cont t).continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  rw [hchg (F t), hchg (F 0), ← integral_add hint_0 hint_Φ]
  exact setIntegral_congr_fun hΩ_meas fun x _ ↦ by dsimp only [Φ]; ring

/-- **$d$-dimensional domain volume evolution law (Section 4, eq. (15), $F \equiv 1$).**
For a bounded measurable Gauss--Green domain $\Omega \subset \mathbb{R}^d$,
$$\left.\frac{d}{dt}\right|_{t=0} \mathrm{Vol}(T_t(\Omega)) =
  \int_{\partial\Omega} \langle V_0(x), \nu(x) \rangle\,dS.$$ -/
theorem hasDerivAt_domainVolume_gaussGreen
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {B : MeasureTheory.GaussGreenBundle d}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB : MeasureTheory.IsGaussGreenBoundaryDomain Ω B)
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV₀ : ContDiff ℝ 1 V₀) :
    HasDerivAt (fun t : ℝ ↦ volume.real (Calculus.identityPerturb V₀ t '' Ω))
      (∫ x in frontier Ω, ⟪V₀ x, B.outwardNormal x⟫_ℝ ∂B.boundaryMeasure) 0 := by
  have h := hasDerivAt_domainIntegral_timeDependent hΩ_meas hΩ_bdd hB
    (F := fun _ _ ↦ (1 : ℝ)) (contDiff_const (c := (1 : ℝ))) hV₀
  have hvol : ∀ S : Set (EuclideanSpace ℝ (Fin d)), (∫ _x in S, (1 : ℝ)) = volume.real S :=
    fun S ↦ by rw [setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hvol, deriv_const', integral_zero, zero_add, one_mul] at h
  exact h

/-- **$d$-dimensional hypersurface patch integral evolution law (Section 4, eq. (18)).**
Differentiating $\int_{T_t(\Phi(s))} \varphi\,d\mathcal{H}^{d-1}_{\mathrm{E}}$ at $t = 0$ yields
$\int_{\Phi(s)} (\langle \nabla\varphi, V_0 \rangle + \varphi\,\mathrm{div}_\Gamma V_0)\,
d\mathcal{H}^{d-1}_{\mathrm{E}}$. -/
theorem hasDerivAt_hypersurfacePatchIntegral
    {d : ℕ} (hd : 1 ≤ d)
    {s U : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hs_meas : MeasurableSet s)
    (hs_bdd : Bornology.IsBounded s) (hU_open : IsOpen U) (hsU : closure s ⊆ U)
    {Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)}
    (hΦ_cd : ContDiffOn ℝ 1 Φ U) (hΦ_inj : InjOn Φ (closure s))
    (hΦ_fderiv_inj : ∀ u ∈ closure s, Function.Injective (fderiv ℝ Φ u))
    {nField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : ∀ u ∈ s, ‖nField (Φ u)‖ = 1 ∧
      ∀ w : EuclideanSpace ℝ (Fin (d - 1)), ⟪fderiv ℝ Φ u w, nField (Φ u)⟫_ℝ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV₀ : ContDiff ℝ 1 V₀) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y in Calculus.identityPerturb V₀ t '' (Φ '' s), φ y ∂μHE[d - 1])
      (∫ x in Φ '' s, (⟪∇ φ x, V₀ x⟫_ℝ +
        φ x * PaperLib.Calculus.tangentialDivergence nField V₀ x) ∂μHE[d - 1]) 0 :=
  PaperLib.Calculus.hasDerivAt_hypersurfacePatchIntegral_identityPerturb_zero
    hd hs_meas hs_bdd hU_open hsU hΦ_cd hΦ_inj hΦ_fderiv_inj hn hφ hV₀

/-- **$d$-dimensional hypersurface patch area evolution law
(Section 4, eq. (18), $\varphi \equiv 1$).**
$$\left.\frac{d}{dt}\right|_{t=0} \mathcal{H}^{d-1}_{\mathrm{E}}(T_t(\Phi(s))) =
  \int_{\Phi(s)} \mathrm{div}_\Gamma V_0\,d\mathcal{H}^{d-1}_{\mathrm{E}}.$$ -/
theorem hasDerivAt_hypersurfacePatchArea
    {d : ℕ} (hd : 1 ≤ d)
    {s U : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hs_meas : MeasurableSet s)
    (hs_bdd : Bornology.IsBounded s) (hU_open : IsOpen U) (hsU : closure s ⊆ U)
    {Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)}
    (hΦ_cd : ContDiffOn ℝ 1 Φ U) (hΦ_inj : InjOn Φ (closure s))
    (hΦ_fderiv_inj : ∀ u ∈ closure s, Function.Injective (fderiv ℝ Φ u))
    {nField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : ∀ u ∈ s, ‖nField (Φ u)‖ = 1 ∧
      ∀ w : EuclideanSpace ℝ (Fin (d - 1)), ⟪fderiv ℝ Φ u w, nField (Φ u)⟫_ℝ = 0)
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV₀ : ContDiff ℝ 1 V₀) :
    HasDerivAt
      (fun t : ℝ ↦ (μHE[d - 1]).real (Calculus.identityPerturb V₀ t '' (Φ '' s)))
      (∫ x in Φ '' s, PaperLib.Calculus.tangentialDivergence nField V₀ x ∂μHE[d - 1]) 0 := by
  have h := hasDerivAt_hypersurfacePatchIntegral hd hs_meas hs_bdd hU_open hsU hΦ_cd hΦ_inj
    hΦ_fderiv_inj hn (φ := fun _ ↦ (1 : ℝ)) (contDiff_const (c := (1 : ℝ))) hV₀
  have harea : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
      (∫ _y in S, (1 : ℝ) ∂μHE[d - 1]) = (μHE[d - 1]).real S :=
    fun S ↦ by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin d),
      gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 :=
    fun x ↦ by simp [gradient]
  simp_rw [harea, hgrad0, inner_zero_left, zero_add, one_mul] at h
  exact h

/-! ### Section 2: The Isoperimetric Problem and Constant Mean Curvature (Section 5) -/

/-- Repaired isoperimetric Lagrangian
$L(\gamma) = \int_S dS + \lambda \left(\int_\Omega d\Omega - V_0\right)$
for a closed planar curve $\gamma$ on $[a, b]$ (Section 5, eq. (19) with $F \equiv 1$). -/
@[expose] noncomputable def isoperimetricLagrangian
    (lam V₀ : ℝ) (γ : ℝ → ℝ²) (a b : ℝ) : ℝ :=
  curveLength γ a b + lam * (enclosedSignedArea γ a b - V₀)

/-- Definitional unfolding of `isoperimetricLagrangian`. -/
@[simp]
theorem isoperimetricLagrangian_def (lam V₀ : ℝ) (γ : ℝ → ℝ²) (a b : ℝ) :
    isoperimetricLagrangian lam V₀ γ a b =
      curveLength γ a b + lam * (enclosedSignedArea γ a b - V₀) := rfl

private lemma continuousOn_curveMeanCurvature (σ : ℝ) {γ : ℝ → ℝ²} {s : Set ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ r ∈ s, deriv γ r ≠ 0) :
    ContinuousOn (curveMeanCurvature σ γ) s := by
  have hγ'_cd : ContDiff ℝ 1 (deriv γ) := hγ.deriv'
  have hγ'_cont : Continuous (deriv γ) := hγ'_cd.continuous
  have heq : curveMeanCurvature σ γ = fun r ↦
      σ * (EuclideanGeometry.planarCross (deriv γ r) (deriv (deriv γ) r) / ‖deriv γ r‖ ^ 3) :=
    funext fun r ↦ by simp [curveMeanCurvature_def, EuclideanGeometry.planarSignedCurvature_def]
  rw [heq]
  refine continuousOn_const.mul (ContinuousOn.div ?_ (hγ'_cont.continuousOn.norm.pow 3)
    fun r hr ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hreg r hr)))
  have heq_cross : (fun r ↦ EuclideanGeometry.planarCross (deriv γ r) (deriv (deriv γ) r)) =
      fun r ↦ ⟪EuclideanGeometry.rot90CLM (deriv γ r), deriv (deriv γ) r⟫_ℝ :=
    funext fun r ↦ by simp [EuclideanGeometry.planarCross_eq_inner_rot90]
  rw [heq_cross]
  exact (EuclideanGeometry.rot90CLM.continuous.comp hγ'_cont).continuousOn.inner
    (hγ'_cd.continuous_deriv le_rfl).continuousOn

private noncomputable def unitCircleCurve (s : ℝ) : ℝ² :=
  WithLp.toLp 2 ![Real.cos s, Real.sin s]

private lemma unitCircleCurve_eq_smul (s : ℝ) :
    unitCircleCurve s =
      Real.cos s • WithLp.toLp 2 ![(1 : ℝ), 0] + Real.sin s • WithLp.toLp 2 ![(0 : ℝ), 1] := by
  ext i; fin_cases i <;> simp [unitCircleCurve]

private lemma contDiff_unitCircleCurve : ContDiff ℝ ∞ unitCircleCurve := by
  rw [funext unitCircleCurve_eq_smul]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

private lemma deriv_unitCircleCurve (s : ℝ) :
    deriv unitCircleCurve s = WithLp.toLp 2 ![-Real.sin s, Real.cos s] := by
  have h1 := ((Real.hasDerivAt_cos s).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).fun_add
    ((Real.hasDerivAt_sin s).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1]))
  rw [← funext unitCircleCurve_eq_smul] at h1
  rw [h1.deriv]; ext i; fin_cases i <;> simp

private lemma norm_deriv_unitCircleCurve (s : ℝ) : ‖deriv unitCircleCurve s‖ = 1 := by
  rw [deriv_unitCircleCurve]
  refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  change (-Real.sin s) ^ 2 + Real.cos s ^ 2 = 1 ^ 2
  nlinarith [Real.cos_sq_add_sin_sq s]

private lemma deriv_unitCircleCurve_ne_zero (s : ℝ) : deriv unitCircleCurve s ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_deriv_unitCircleCurve]; exact one_ne_zero

private lemma curveMeanCurvature_unitCircleCurve (σ s : ℝ) :
    curveMeanCurvature σ unitCircleCurve s = σ := by
  rw [curveMeanCurvature_def]
  have h1 := EuclideanGeometry.planarSignedCurvature_circle (R := (1 : ℝ)) zero_lt_one s
  have heq : (fun t : ℝ ↦ WithLp.toLp 2 ![(1 : ℝ) * Real.cos t, (1 : ℝ) * Real.sin t]) =
      unitCircleCurve := by ext t i; fin_cases i <;> simp [unitCircleCurve]
  rw [heq] at h1; rw [h1, inv_one, mul_one]

private lemma unitCircleCurve_periodic :
    unitCircleCurve (2 * Real.pi) = unitCircleCurve 0 ∧
      deriv unitCircleCurve (2 * Real.pi) = deriv unitCircleCurve 0 := by
  refine ⟨by ext i; fin_cases i <;> simp [unitCircleCurve], ?_⟩
  rw [deriv_unitCircleCurve, deriv_unitCircleCurve]; ext i; fin_cases i <;> simp

/-- **Source erratum counterexample for eq. (19) (`BrachistochroneCMS.tex:314`).**
Equation (19) prints $L(t) = \int_S F\,dS + \lambda\left(\int_\Omega d\Omega - V_0\right)$ with
an extraneous scalar field $F$, whereas eq. (20) takes $F \equiv 1$. For the unit circle
$\gamma(s) = (\cos s, \sin s)$ on $[0, 2\pi]$ ($V_0 = \pi$), outward unit normal ($\sigma = -1$),
unit normal speed $C(s) = 1$, and constant field $F(x) = 2$, the time derivative at $t = 0$ of the
printed functional is $2\pi(2 + \lambda)$, which differs from the eq. (20) integral
$\int_S C(-B_\alpha^\alpha + \lambda)\,dS =
  2\pi(1 + \lambda)$ for every $\lambda \in \mathbb{R}$. -/
theorem erratum_eq19_extraneous_integrand_counterexample (lam : ℝ) :
    let γ : ℝ → ℝ² := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
    let C : ℝ → ℝ := fun _ ↦ 1
    let F : ℝ² → ℝ := fun _ ↦ 2
    let LPrinted : ℝ → ℝ := fun t ↦
      curveIntegral (normalVariation (-1) γ C t) (fun s ↦ F (normalVariation (-1) γ C t s))
        0 (2 * Real.pi) +
      lam * (enclosedSignedArea (normalVariation (-1) γ C t) 0 (2 * Real.pi) - Real.pi)
    HasDerivAt LPrinted (2 * Real.pi * (2 + lam)) 0 ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi),
        C s * (-curveMeanCurvature (-1) γ s + lam) * ‖deriv γ s‖) =
        2 * Real.pi * (1 + lam) ∧
      2 * Real.pi * (2 + lam) ≠
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          C s * (-curveMeanCurvature (-1) γ s + lam) * ‖deriv γ s‖ := by
  intro γ C F LPrinted
  have hγ_eq : γ = unitCircleCurve := rfl
  have hγ_cd : ContDiff ℝ 2 unitCircleCurve := contDiff_unitCircleCurve.of_le (by norm_num)
  have hreg : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi), deriv unitCircleCurve s ≠ 0 :=
    fun s _ ↦ deriv_unitCircleCurve_ne_zero s
  have hS := hasDerivAt_curveIntegral_normalVariation (σ := -1) hγ_cd
    (contDiff_const (c := (1 : ℝ))) isOpen_univ (fun _ _ ↦ mem_univ _)
    (contDiff_const (c := (2 : ℝ))).contDiffOn hreg
  have hS_val : (∫ s in (0 : ℝ)..(2 * Real.pi),
      C s * (normalDeriv F (curveUnitNormal (-1) unitCircleCurve s) (unitCircleCurve s) -
        F (unitCircleCurve s) * curveMeanCurvature (-1) unitCircleCurve s) *
        ‖deriv unitCircleCurve s‖) = 4 * Real.pi := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ by
      dsimp only [C, F]
      rw [show normalDeriv (fun _ : ℝ² ↦ (2 : ℝ)) (curveUnitNormal (-1) unitCircleCurve s)
        (unitCircleCurve s) = 0 by simp [normalDeriv_def],
        curveMeanCurvature_unitCircleCurve, norm_deriv_unitCircleCurve]
      ring : EqOn _ (fun _ ↦ (2 : ℝ)) (uIcc 0 (2 * Real.pi))),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hA := hasDerivAt_enclosedSignedArea_normalVariation hγ_cd (contDiff_const (c := (1 : ℝ)))
    hreg unitCircleCurve_periodic.1 unitCircleCurve_periodic.2 rfl
  have hA_val : (∫ s in (0 : ℝ)..(2 * Real.pi), C s * ‖deriv unitCircleCurve s‖) = 2 * Real.pi := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ by
      dsimp only [C]; rw [norm_deriv_unitCircleCurve, one_mul] :
      EqOn _ (fun _ ↦ (1 : ℝ)) (uIcc 0 (2 * Real.pi))),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hL : HasDerivAt LPrinted (2 * Real.pi * (2 + lam)) 0 := by
    rw [hS_val] at hS; rw [hA_val] at hA; dsimp only [LPrinted]; rw [hγ_eq]
    convert hS.fun_add ((hA.sub_const Real.pi).const_mul lam) using 1; ring
  have hrhs : (∫ s in (0 : ℝ)..(2 * Real.pi),
      C s * (-curveMeanCurvature (-1) γ s + lam) * ‖deriv γ s‖) = 2 * Real.pi * (1 + lam) := by
    rw [hγ_eq, intervalIntegral.integral_congr (fun s _ ↦ by
      dsimp only [C]; rw [curveMeanCurvature_unitCircleCurve, norm_deriv_unitCircleCurve]; ring :
      EqOn _ (fun _ ↦ (1 + lam)) (uIcc 0 (2 * Real.pi))),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  refine ⟨hL, hrhs, ?_⟩
  rw [hrhs]; nlinarith [Real.pi_pos]

/-- **First variation of the repaired 2D isoperimetric Lagrangian (Section 5, eq. (20)).**
For a periodic regular $C^2$ planar curve $\gamma$ on $[a, b]$ and periodic $C^1$ normal speed $C$
relative to the outward normal ($\sigma = -1$),
$$\left.\frac{d}{dt}\right|_{t=0} L(\gamma_t) =
  \int_a^b C(s)\,(-B_\alpha^\alpha(s) + \lambda)\,\|\gamma'(s)\|\,ds.$$ -/
theorem hasDerivAt_isoperimetricLagrangian (lam V₀ : ℝ)
    {γ : ℝ → ℝ²} {C : ℝ → ℝ} {a b : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hC : ContDiff ℝ 1 C)
    (hreg : ∀ s ∈ uIcc a b, deriv γ s ≠ 0)
    (hγ_per : γ b = γ a) (hγ'_per : deriv γ b = deriv γ a) (hC_per : C b = C a) :
    HasDerivAt (fun t ↦ isoperimetricLagrangian lam V₀ (normalVariation (-1) γ C t) a b)
      (∫ s in a..b, C s * (-curveMeanCurvature (-1) γ s + lam) * ‖deriv γ s‖) 0 := by
  have hS := hasDerivAt_curveIntegral_normalVariation (σ := -1) hγ hC isOpen_univ
    (fun _ _ ↦ mem_univ _) (contDiff_const (c := (1 : ℝ))).contDiffOn hreg
  rw [show (fun t ↦ curveIntegral (normalVariation (-1) γ C t) (fun _ ↦ (1 : ℝ)) a b) =
      fun t ↦ curveLength (normalVariation (-1) γ C t) a b from
      funext fun t ↦ by rw [curveIntegral_def, curveLength_def]; simp] at hS
  have hL := hS.fun_add
    (((hasDerivAt_enclosedSignedArea_normalVariation hγ hC hreg hγ_per hγ'_per hC_per).sub_const
      V₀).const_mul lam)
  rw [show (fun t ↦ curveLength (normalVariation (-1) γ C t) a b +
      lam * (enclosedSignedArea (normalVariation (-1) γ C t) a b - V₀)) =
      fun t ↦ isoperimetricLagrangian lam V₀ (normalVariation (-1) γ C t) a b from
      funext fun t ↦ (isoperimetricLagrangian_def lam V₀ _ a b).symm] at hL
  have hγ'_cont : Continuous (deriv γ) := (hγ.deriv' : ContDiff ℝ 1 (deriv γ)).continuous
  have heq1 : EqOn (fun s ↦
      C s * (normalDeriv (fun _ : ℝ² ↦ (1 : ℝ)) (curveUnitNormal (-1) γ s) (γ s) -
        (1 : ℝ) * curveMeanCurvature (-1) γ s) * ‖deriv γ s‖)
      (fun s ↦ C s * (-curveMeanCurvature (-1) γ s) * ‖deriv γ s‖) (uIcc a b) := fun s _ ↦ by
    simp [normalDeriv_def]
  have h1_int : IntervalIntegrable (fun s ↦
      C s * (normalDeriv (fun _ : ℝ² ↦ (1 : ℝ)) (curveUnitNormal (-1) γ s) (γ s) -
        (1 : ℝ) * curveMeanCurvature (-1) γ s) * ‖deriv γ s‖) volume a b :=
    (((hC.continuous.continuousOn.mul (continuousOn_curveMeanCurvature (-1) hγ hreg).neg).mul
      hγ'_cont.continuousOn.norm).intervalIntegrable).congr (heq1.symm.mono uIoc_subset_uIcc)
  have h2_int : IntervalIntegrable (fun s ↦ lam * (C s * ‖deriv γ s‖)) volume a b :=
    (continuousOn_const.mul
      (hC.continuous.continuousOn.mul hγ'_cont.continuousOn.norm)).intervalIntegrable
  have hint_eq : (∫ s in a..b,
      C s * (normalDeriv (fun _ : ℝ² ↦ (1 : ℝ)) (curveUnitNormal (-1) γ s) (γ s) -
        (1 : ℝ) * curveMeanCurvature (-1) γ s) * ‖deriv γ s‖) +
      lam * (∫ s in a..b, C s * ‖deriv γ s‖) =
      ∫ s in a..b, C s * (-curveMeanCurvature (-1) γ s + lam) * ‖deriv γ s‖ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1_int h2_int]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [normalDeriv_def]; ring
  rwa [hint_eq] at hL

/-- **2D isoperimetric constant mean curvature equilibrium (Section 5, eqs. (21)–(22)).**
If a closed regular $C^2$ planar curve $\gamma$ on $[a, b]$ ($a < b$) is stationary for
`isoperimetricLagrangian lam V₀` under all smooth normal variations $C$ supported in $(a, b)$,
then $B_\alpha^\alpha(s) = \lambda$ for all $s \in [a, b]$. -/
theorem isoperimetric_constant_meanCurvature (lam V₀ : ℝ)
    {γ : ℝ → ℝ²} {a b : ℝ} (hab : a < b)
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ s ∈ Icc a b, deriv γ s ≠ 0)
    (hγ_per : γ b = γ a) (hγ'_per : deriv γ b = deriv γ a)
    (hstat : ∀ C : ℝ → ℝ, ContDiff ℝ ∞ C → tsupport C ⊆ Ioo a b →
      HasDerivAt (fun t ↦ isoperimetricLagrangian lam V₀ (normalVariation (-1) γ C t) a b) 0 0) :
    ∀ s ∈ Icc a b, curveMeanCurvature (-1) γ s = lam := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hreg' : ∀ s ∈ uIcc a b, deriv γ s ≠ 0 := by rwa [huIcc]
  have hstat_int : ∀ C : ℝ → ℝ, ContDiff ℝ ∞ C → tsupport C ⊆ Ioo a b →
      ∫ s in a..b, C s * (-curveMeanCurvature (-1) γ s + lam) * ‖deriv γ s‖ = 0 :=
        fun C hC hsupp ↦ by
    have ha0 : C a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hsupp hm).1.ne rfl
    have hb0 : C b = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hsupp hm).2.ne rfl
    exact (hasDerivAt_isoperimetricLagrangian lam V₀ hγ (hC.of_le (by norm_num)) hreg'
      hγ_per hγ'_per (hb0.trans ha0.symm)).unique (hstat C hC hsupp)
  have hγ'_cont : Continuous (deriv γ) := (hγ.deriv' : ContDiff ℝ 1 (deriv γ)).continuous
  have hf_cont : ContinuousOn (fun s ↦ -curveMeanCurvature (-1) γ s + lam) (Icc a b) :=
    (continuousOn_curveMeanCurvature (-1) hγ hreg).neg.add continuousOn_const
  have hzero := eq_zero_on_Icc_of_integral_mul_eq_zero hab hf_cont hγ'_cont.continuousOn.norm
    (fun s hs ↦ norm_pos_iff.mpr (hreg s hs)) hstat_int
  intro s hs; linarith [hzero s hs]

private lemma eq_at_left_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {a b : ℝ}
    (hg : ∀ s ∈ Icc a b, HasDerivAt g 0 s) :
    ∀ x ∈ Icc a b, g x = g a := by
  intro x hx
  have hsub : uIcc a x ⊆ Icc a b := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
  have hint : g x - g a = ∫ _s in a..x, (0 : E) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hg s (hsub hs))
      IntervalIntegrable.zero).symm
  rw [intervalIntegral.integral_zero] at hint
  exact sub_eq_zero.mp hint

/-- **Circle inclusion for constant-curvature planar curves.**
Any regular $C^2$ planar curve $\gamma$ on $[a, b]$ with constant nonzero signed curvature
$\kappa(s) = c \neq 0$ lies on a Euclidean circle of radius $|c|^{-1}$. -/
theorem planarCurve_subset_sphere_of_const_curvature
    {γ : ℝ → ℝ²} {a b c : ℝ} (hc : c ≠ 0)
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ s ∈ Icc a b, deriv γ s ≠ 0)
    (hκ : ∀ s ∈ Icc a b, EuclideanGeometry.planarSignedCurvature γ s = c) :
    ∃ p₀ : ℝ², ∀ s ∈ Icc a b, γ s ∈ Metric.sphere p₀ |c|⁻¹ := by
  let e : ℝ → ℝ² := fun s ↦ γ s + c⁻¹ • EuclideanGeometry.planarUnitNormal γ s
  have he_deriv : ∀ s ∈ Icc a b, HasDerivAt e 0 s := fun s hs ↦ by
    have h1 : HasDerivAt γ (deriv γ s) s := (hγ.differentiable (by norm_num) s).hasDerivAt
    have h2 := EuclideanGeometry.hasDerivAt_planarUnitNormal (hγ.contDiffAt.of_le le_rfl)
      (hreg s hs)
    convert h1.fun_add (h2.const_smul c⁻¹) using 1
    rw [hκ s hs, neg_smul, smul_neg, smul_smul, ← mul_assoc, mul_comm c⁻¹ ‖deriv γ s‖,
      mul_assoc, inv_mul_cancel₀ hc, mul_one,
      ← EuclideanGeometry.deriv_eq_norm_smul_planarUnitTangent (hreg s hs), add_neg_cancel]
  refine ⟨e a, fun s hs ↦ ?_⟩
  have hes : e s = e a := eq_at_left_of_hasDerivAt_zero he_deriv s hs
  have hdiff : γ s - e a = (-c⁻¹) • EuclideanGeometry.planarUnitNormal γ s := by
    calc γ s - e a = (e s - c⁻¹ • EuclideanGeometry.planarUnitNormal γ s) - e a := by
          dsimp only [e]; rw [add_sub_cancel_right]
      _ = (-c⁻¹) • EuclideanGeometry.planarUnitNormal γ s := by
          rw [hes, sub_sub_cancel_left, neg_smul]
  rw [Metric.mem_sphere, dist_eq_norm, hdiff, norm_smul,
    EuclideanGeometry.norm_planarUnitNormal (hreg s hs), mul_one, Real.norm_eq_abs, abs_neg,
    abs_inv]

private lemma unit_orth_eq_planarCross_smul_rot90 {u v : ℝ²}
    (hu : ‖u‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    v = EuclideanGeometry.planarCross u v • EuclideanGeometry.rot90 u := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have huv2 : u 0 * v 0 + u 1 * v 1 = 0 := by
    rw [real_inner_comm] at huv
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] using huv
  ext i; fin_cases i
  · simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.planarCross_def,
      EuclideanGeometry.rot90_def]
    change v 0 = (u 0 * v 1 - u 1 * v 0) * (-u 1)
    linear_combination -v 0 * hu2 + u 0 * huv2
  · simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.planarCross_def,
      EuclideanGeometry.rot90_def]
    change v 1 = (u 0 * v 1 - u 1 * v 0) * u 0
    linear_combination -v 1 * hu2 + u 1 * huv2

private lemma exists_angle_cos_sin_eq {A B : ℝ} (hAB : A ^ 2 + B ^ 2 = 1) :
    ∃ φ ∈ Icc (0 : ℝ) (2 * Real.pi), Real.cos φ = A ∧ Real.sin φ = B := by
  obtain ⟨hA1, hA2⟩ := abs_le_of_sq_le_sq' (by nlinarith : A ^ 2 ≤ (1 : ℝ) ^ 2) zero_le_one
  have hcos : Real.cos (Real.arccos A) = A := Real.cos_arccos hA1 hA2
  have hsin_sq : Real.sin (Real.arccos A) ^ 2 = B ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.arccos A)]
  have hsin_nonneg : 0 ≤ Real.sin (Real.arccos A) := Real.sin_arccos A ▸ Real.sqrt_nonneg _
  by_cases hB : 0 ≤ B
  · exact ⟨Real.arccos A, ⟨Real.arccos_nonneg A,
      (Real.arccos_le_pi A).trans (by linarith [Real.pi_pos])⟩, hcos, by nlinarith⟩
  · refine ⟨2 * Real.pi - Real.arccos A,
      ⟨by linarith [Real.arccos_le_pi A, Real.pi_pos], by linarith [Real.arccos_nonneg A]⟩,
      by rw [Real.cos_two_pi_sub, hcos], ?_⟩
    rw [Real.sin_two_pi_sub]
    have hsin_eq : Real.sin (Real.arccos A) = -B := by nlinarith
    linarith

private lemma unit_circle_reparam_surjective {w : ℝ → ℝ²} {a b : ℝ} (hab : a < b)
    (hw_cont : Continuous w) (hw'_cont : Continuous (deriv w))
    (hw_norm : ∀ s ∈ Icc a b, ‖w s‖ = 1)
    (hw_deriv : ∀ s : ℝ, HasDerivAt w (deriv w s) s)
    (hw_reg : ∀ s ∈ Icc a b, deriv w s ≠ 0) (hw_per : w b = w a) :
    ∀ u : ℝ², ‖u‖ = 1 → ∃ s ∈ Icc a b, w s = u := by
  have hw_orth : ∀ s ∈ Icc a b, ⟪w s, deriv w s⟫_ℝ = 0 := by
    have hIoo : ∀ s ∈ Ioo a b, ⟪w s, deriv w s⟫_ℝ = 0 := fun s hs ↦ by
      have hev : (fun r ↦ ⟪w r, w r⟫_ℝ) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
        eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq, hw_norm r (Ioo_subset_Icc_self hr), one_pow]
      have hd1 : HasDerivAt (fun r ↦ ⟪w r, w r⟫_ℝ) (2 * ⟪w s, deriv w s⟫_ℝ) s := by
        convert (hw_deriv s).inner ℝ (hw_deriv s) using 1; rw [real_inner_comm]; ring
      linarith [hd1.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)]
    intro s hs
    have hneBot : (𝓝[Ioo a b] s).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact hs)
    exact tendsto_nhds_unique ((hw_cont.inner hw'_cont).continuousAt.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hIoo r hr).symm))
  let angVel : ℝ → ℝ := fun s ↦ EuclideanGeometry.planarCross (w s) (deriv w s)
  have hang_cont : Continuous angVel := by
    rw [show angVel = fun s ↦ ⟪EuclideanGeometry.rot90CLM (w s), deriv w s⟫_ℝ from
      funext fun s ↦ by simp [angVel, EuclideanGeometry.planarCross_eq_inner_rot90]]
    exact (EuclideanGeometry.rot90CLM.continuous.comp hw_cont).inner hw'_cont
  have hdw_rot : ∀ s ∈ Icc a b, deriv w s = angVel s • EuclideanGeometry.rot90 (w s) :=
    fun s hs ↦ unit_orth_eq_planarCross_smul_rot90 (hw_norm s hs) (hw_orth s hs)
  have hang_ne : ∀ s ∈ Icc a b, angVel s ≠ 0 := fun s hs h0 ↦
    hw_reg s hs (by rw [hdw_rot s hs, h0, zero_smul])
  have hang_sign : (∀ s ∈ Icc a b, 0 < angVel s) ∨ (∀ s ∈ Icc a b, angVel s < 0) := by
    by_contra hnot; push Not at hnot
    obtain ⟨⟨s₁, hs₁, hs₁_le⟩, ⟨s₂, hs₂, hs₂_ge⟩⟩ := hnot
    have hs₁_lt : angVel s₁ < 0 := lt_of_le_of_ne hs₁_le (hang_ne s₁ hs₁)
    have hs₂_gt : 0 < angVel s₂ := lt_of_le_of_ne hs₂_ge (hang_ne s₂ hs₂).symm
    rcases le_total s₁ s₂ with h12 | h21
    · obtain ⟨s₀, hs₀, h0⟩ :=
        intermediate_value_Icc h12 hang_cont.continuousOn ⟨hs₁_lt.le, hs₂_gt.le⟩
      exact hang_ne s₀ (Icc_subset_Icc hs₁.1 hs₂.2 hs₀) h0
    · obtain ⟨s₀, hs₀, h0⟩ :=
        intermediate_value_Icc' h21 hang_cont.continuousOn ⟨hs₁_lt.le, hs₂_gt.le⟩
      exact hang_ne s₀ (Icc_subset_Icc hs₂.1 hs₁.2 hs₀) h0
  let θ : ℝ → ℝ := fun s ↦ ∫ r in a..s, angVel r
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (angVel s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hang_cont.intervalIntegrable a s)
      (hang_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hang_cont.continuousAt
  let z : ℝ → ℝ² := fun s ↦ EuclideanGeometry.planarRot (-θ s) (w s)
  have hz_deriv : ∀ s ∈ Icc a b, HasDerivAt z 0 s := fun s hs ↦ by
    rw [show z = fun r ↦ Real.cos (-θ r) • w r + Real.sin (-θ r) • EuclideanGeometry.rot90 (w r)
      from funext fun r ↦ EuclideanGeometry.planarRot_apply (-θ r) (w r)]
    have hcos_d := (Real.hasDerivAt_cos (-θ s)).comp s (hθ_deriv s).neg
    have hsin_d := (Real.hasDerivAt_sin (-θ s)).comp s (hθ_deriv s).neg
    have hrot_d := EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt s (hw_deriv s)
    convert (hcos_d.smul (hw_deriv s)).fun_add (hsin_d.smul hrot_d) using 1
    · ext r; simp
    · rw [hdw_rot s hs, EuclideanGeometry.rot90CLM_apply, EuclideanGeometry.rot90_smul,
        EuclideanGeometry.rot90_rot90]
      simp only [Function.comp_apply, Pi.neg_apply, EuclideanGeometry.rot90CLM_apply,
        smul_neg, smul_smul]
      rw [← neg_smul, add_assoc, add_comm ((-(Real.sin (-θ s) * angVel s)) • w s),
        add_left_comm ((-Real.sin (-θ s) * -angVel s) • w s), ← add_assoc,
        ← add_smul, ← add_smul]
      have hc1 : Real.cos (-θ s) * angVel s + Real.cos (-θ s) * -angVel s = 0 := by ring
      have hc2 : -Real.sin (-θ s) * -angVel s + -(Real.sin (-θ s) * angVel s) = 0 := by ring
      rw [hc1, hc2, zero_smul, zero_smul, zero_add]
  have hz_const : ∀ s ∈ Icc a b, z s = z a := eq_at_left_of_hasDerivAt_zero hz_deriv
  have hw_rot : ∀ s ∈ Icc a b, w s = EuclideanGeometry.planarRot (θ s) (w a) := fun s hs ↦ by
    have hzs : EuclideanGeometry.planarRot (-θ s) (w s) = w a :=
      (hz_const s hs).trans (by simp [z, θ])
    calc w s = EuclideanGeometry.planarRot (θ s) (EuclideanGeometry.planarRot (-θ s) (w s)) := by
          simp only [← EuclideanGeometry.planarRot_add, add_neg_cancel,
            EuclideanGeometry.planarRot_zero]; rfl
      _ = EuclideanGeometry.planarRot (θ s) (w a) := by rw [hzs]
  have hrot_b : EuclideanGeometry.planarRot (θ b) (w a) = w a :=
    (hw_rot b (right_mem_Icc.mpr hab.le)).symm.trans hw_per
  have hwa_norm : ‖w a‖ = 1 := hw_norm a (left_mem_Icc.mpr hab.le)
  have hcos_b : Real.cos (θ b) = 1 := by
    have hwa_sq : ⟪w a, w a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hwa_norm, one_pow]
    have horth_a : ⟪EuclideanGeometry.rot90 (w a), w a⟫_ℝ = 0 := by simp
    have hinner := congrArg (fun v : ℝ² ↦ ⟪v, w a⟫_ℝ) hrot_b
    rw [EuclideanGeometry.planarRot_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hwa_sq, horth_a, mul_one, mul_zero, add_zero] at hinner
    exact hinner
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (θ b)).mp hcos_b
  have hθb_ne : θ b ≠ 0 := by
    rcases hang_sign with hpos | hneg
    · exact (intervalIntegral.integral_pos hab hang_cont.continuousOn
        (fun s hs ↦ (hpos s (Ioc_subset_Icc_self hs)).le)
        ⟨a, left_mem_Icc.mpr hab.le, hpos a (left_mem_Icc.mpr hab.le)⟩).ne'
    · have hpos' : 0 < ∫ s in a..b, -angVel s :=
        intervalIntegral.integral_pos hab hang_cont.continuousOn.neg
          (fun s hs ↦ neg_nonneg.mpr (hneg s (Ioc_subset_Icc_self hs)).le)
          ⟨a, left_mem_Icc.mpr hab.le, neg_pos.mpr (hneg a (left_mem_Icc.mpr hab.le))⟩
      rw [intervalIntegral.integral_neg] at hpos'; exact (neg_pos.mp hpos').ne
  have hk_ne : k ≠ 0 := fun hk0 ↦ hθb_ne (by rw [← hk, hk0, Int.cast_zero, zero_mul])
  have h2pi_le : 2 * Real.pi ≤ |θ b| := by
    rw [← hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    nlinarith [Real.pi_pos]
  intro u hu_norm
  let A : ℝ := ⟪w a, u⟫_ℝ
  let B : ℝ := ⟪EuclideanGeometry.rot90 (w a), u⟫_ℝ
  have hAB : A ^ 2 + B ^ 2 = 1 := by
    have hwa2 : w a 0 ^ 2 + w a 1 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq (w a); rw [hwa_norm, one_pow, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq u; rw [hu_norm, one_pow, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    have hA_eq : A = w a 0 * u 0 + w a 1 * u 1 := by
      simp only [A, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial]; ring
    have hB_eq : B = -w a 1 * u 0 + w a 0 * u 1 := by
      simp only [B, EuclideanGeometry.rot90_def, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_trivial]; ring
    rw [hA_eq, hB_eq]; nlinarith
  obtain ⟨φ₁, hφ₁, hcos₁, hsin₁⟩ := exists_angle_cos_sin_eq hAB
  have hrot_eq : ∀ φ : ℝ, Real.cos φ = A → Real.sin φ = B →
      EuclideanGeometry.planarRot φ (w a) = u := fun φ hcos hsin ↦ by
    have hinner1 : ⟪EuclideanGeometry.planarRot φ (w a), u⟫_ℝ = 1 := by
      rw [EuclideanGeometry.planarRot_apply, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]
      change Real.cos φ * A + Real.sin φ * B = 1
      rw [hcos, hsin]; simpa [sq] using hAB
    have hsq0 : ‖EuclideanGeometry.planarRot φ (w a) - u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, hwa_norm, hu_norm, hinner1]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hθa : θ a = 0 := intervalIntegral.integral_same
  have hθ_cont : Continuous θ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hang_cont.intervalIntegrable a b) a
  rcases lt_trichotomy (θ b) 0 with hneg | hzero | hpos
  · have hle : θ b ≤ -2 * Real.pi := by linarith [abs_of_neg hneg]
    obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc' hab.le hθ_cont.continuousOn
      (by rw [hθa]; exact ⟨by linarith [hφ₁.1], by linarith [hφ₁.2]⟩ :
        φ₁ - 2 * Real.pi ∈ Icc (θ b) (θ a))
    exact ⟨s, hs, (hw_rot s hs).trans (hrot_eq (θ s)
      (by rw [hθs]; simp [Real.cos_sub_two_pi, hcos₁])
      (by rw [hθs]; simp [Real.sin_sub_two_pi, hsin₁]))⟩
  · exact absurd hzero hθb_ne
  · have hge : 2 * Real.pi ≤ θ b := by linarith [abs_of_pos hpos]
    obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc hab.le hθ_cont.continuousOn
      (by rw [hθa]; exact ⟨hφ₁.1, hφ₁.2.trans hge⟩ : φ₁ ∈ Icc (θ a) (θ b))
    exact ⟨s, hs, (hw_rot s hs).trans (hrot_eq (θ s) (hθs ▸ hcos₁) (hθs ▸ hsin₁))⟩

/-- **Closed constant-mean-curvature planar curve is a full Euclidean circle (Section 5).**
For any closed regular $C^2$ planar curve $\gamma$ on $[a, b]$ ($a < b$) with constant mean
curvature $B_\alpha^\alpha(s) = \lambda$, we have $\lambda \neq 0$ and the image $\gamma([a, b])$
equals the full Euclidean circle `Metric.sphere p₀ |λ|⁻¹` for some center $p_0 \in \mathbb{R}^2$. -/
theorem closed_planarCurve_image_eq_sphere_of_const_meanCurvature
    {γ : ℝ → ℝ²} {a b lam : ℝ} (hab : a < b)
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ s ∈ Icc a b, deriv γ s ≠ 0)
    (hγ_per : γ b = γ a)
    (hH : ∀ s ∈ Icc a b, curveMeanCurvature (-1) γ s = lam) :
    lam ≠ 0 ∧ ∃ p₀ : ℝ², γ '' Icc a b = Metric.sphere p₀ |lam|⁻¹ := by
  have hγ'_cont : Continuous (deriv γ) := (hγ.deriv' : ContDiff ℝ 1 (deriv γ)).continuous
  have hlam_ne : lam ≠ 0 := by
    intro hlam0
    have hκ0 : ∀ s ∈ Icc a b, EuclideanGeometry.planarSignedCurvature γ s = 0 := fun s hs ↦ by
      have h1 := hH s hs; rw [curveMeanCurvature_def, hlam0] at h1; linarith
    let T₀ : ℝ² := EuclideanGeometry.planarUnitTangent γ a
    have hT_const : ∀ s ∈ Icc a b, EuclideanGeometry.planarUnitTangent γ s = T₀ :=
      eq_at_left_of_hasDerivAt_zero fun s hs ↦ by
        simpa [hκ0 s hs] using EuclideanGeometry.hasDerivAt_planarUnitTangent
          (hγ.contDiffAt.of_le le_rfl) (hreg s hs)
    have hproj_deriv : ∀ s ∈ Icc a b, HasDerivAt (fun r ↦ ⟪γ r, T₀⟫_ℝ) ‖deriv γ s‖ s :=
      fun s hs ↦ by
      have hd := (hγ.differentiable (by norm_num) s).hasDerivAt.inner ℝ (hasDerivAt_const s T₀)
      simp only [inner_zero_right, zero_add] at hd
      rw [EuclideanGeometry.deriv_eq_norm_smul_planarUnitTangent (hreg s hs), inner_smul_left,
        RCLike.conj_to_real] at hd
      convert hd using 2
      rw [← hT_const s hs, real_inner_self_eq_norm_sq,
        EuclideanGeometry.norm_planarUnitTangent (hreg s hs), one_pow, mul_one]
    have hint : ⟪γ b, T₀⟫_ℝ - ⟪γ a, T₀⟫_ℝ = ∫ s in a..b, ‖deriv γ s‖ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hproj_deriv s (uIcc_of_le hab.le ▸ hs))
        hγ'_cont.continuousOn.norm.intervalIntegrable).symm
    have hpos : 0 < ∫ s in a..b, ‖deriv γ s‖ :=
      intervalIntegral.integral_pos hab hγ'_cont.continuousOn.norm (fun s _ ↦ norm_nonneg _)
        ⟨a, left_mem_Icc.mpr hab.le, norm_pos_iff.mpr (hreg a (left_mem_Icc.mpr hab.le))⟩
    rw [hγ_per, sub_self] at hint; linarith
  obtain ⟨p₀, hp₀_c⟩ := planarCurve_subset_sphere_of_const_curvature (neg_ne_zero.mpr hlam_ne)
    hγ hreg (fun s hs ↦ by have h1 := hH s hs; rw [curveMeanCurvature_def] at h1; linarith)
  have hp₀ : ∀ s ∈ Icc a b, γ s ∈ Metric.sphere p₀ |lam|⁻¹ := by
    simpa [abs_neg] using hp₀_c
  refine ⟨hlam_ne, p₀, Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact hp₀ s hs) ?_⟩
  let R : ℝ := |lam|⁻¹
  have hR_pos : 0 < R := inv_pos.mpr (abs_pos.mpr hlam_ne)
  let w : ℝ → ℝ² := fun s ↦ R⁻¹ • (γ s - p₀)
  have hw_cont : Continuous w := (hγ.continuous.sub continuous_const).const_smul R⁻¹
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (R⁻¹ • deriv γ s) s := fun s ↦
    ((hγ.differentiable (by norm_num) s).hasDerivAt.sub_const p₀).const_smul R⁻¹
  have hw_dw : deriv w = fun s ↦ R⁻¹ • deriv γ s := funext fun s ↦ (hw_deriv s).deriv
  have hnorm_scaled : ∀ v : ℝ², ‖v - p₀‖ = |lam|⁻¹ → ‖R⁻¹ • (v - p₀)‖ = 1 := fun v hv ↦ by
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos),
      inv_mul_cancel₀ hR_pos.ne']
  have hsurj := unit_circle_reparam_surjective hab hw_cont
    (by rw [hw_dw]; exact hγ'_cont.const_smul R⁻¹)
    (fun s hs ↦ hnorm_scaled (γ s) (by simpa [Metric.mem_sphere, dist_eq_norm] using hp₀ s hs))
    (fun s ↦ by rw [hw_dw]; exact hw_deriv s)
    (fun s hs ↦ by rw [hw_dw]; exact smul_ne_zero (inv_ne_zero hR_pos.ne') (hreg s hs))
    (by simp [w, hγ_per])
  intro y hy
  rw [Metric.mem_sphere, dist_eq_norm] at hy
  obtain ⟨s, hs, hws⟩ := hsurj (R⁻¹ • (y - p₀)) (hnorm_scaled y hy)
  refine ⟨s, hs, ?_⟩
  calc γ s = p₀ + R • w s := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, add_sub_cancel]
    _ = p₀ + R • (R⁻¹ • (y - p₀)) := by rw [hws]
    _ = y := by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, add_sub_cancel]

/-- **2D isoperimetric circle characterization (Section 5, eqs. (21)–(22)).**
Any closed regular $C^2$ planar curve $\gamma$ on $[a, b]$ ($a < b$) stationary for
`isoperimetricLagrangian lam V₀` under all smooth compactly supported normal variations has
nonzero constant mean curvature $\lambda \neq 0$ and traces the full Euclidean circle of radius
$|\lambda|^{-1}$. -/
theorem isoperimetric_2d_circle_characterization (lam V₀ : ℝ)
    {γ : ℝ → ℝ²} {a b : ℝ} (hab : a < b)
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ s ∈ Icc a b, deriv γ s ≠ 0)
    (hγ_per : γ b = γ a) (hγ'_per : deriv γ b = deriv γ a)
    (hstat : ∀ C : ℝ → ℝ, ContDiff ℝ ∞ C → tsupport C ⊆ Ioo a b →
      HasDerivAt (fun t ↦ isoperimetricLagrangian lam V₀ (normalVariation (-1) γ C t) a b) 0 0) :
    lam ≠ 0 ∧ (∀ s ∈ Icc a b, curveMeanCurvature (-1) γ s = lam) ∧
      ∃ p₀ : ℝ², γ '' Icc a b = Metric.sphere p₀ |lam|⁻¹ := by
  have hH := isoperimetric_constant_meanCurvature lam V₀ hab hγ hreg hγ_per hγ'_per hstat
  obtain ⟨hlam, hsph⟩ := closed_planarCurve_image_eq_sphere_of_const_meanCurvature
    hab hγ hreg hγ_per hH
  exact ⟨hlam, hH, hsph⟩

/-- **$n$-dimensional isoperimetric constant mean curvature sphere characterization
(Section 5, eq. (22), Alexandrov 1962 / Ros 1987).**
For any $C^2$ bounded connected domain $\Omega \subset \mathbb{R}^{n+1}$ ($n \ge 1$) whose
boundary $\partial\Omega$ has constant mean curvature $H \equiv \lambda$, $\partial\Omega$
is a Euclidean sphere. -/
theorem isoperimetric_nd_constant_meanCurvature_sphere
    {n : ℕ} (hn : 1 ≤ n) (lam : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hΩ : HypersurfaceRigidity.IsC2BoundedDomain n Ω)
    (hH : HypersurfaceRigidity.HasMeanCurvature Ω ν H)
    (hconst : ∀ x ∈ frontier Ω, H x = lam) :
    HypersurfaceRigidity.IsSphere (frontier Ω) :=
  (HypersurfaceRigidity.const_meanCurvature_iff_isSphere_frontier hn hΩ hH).mp ⟨lam, hconst⟩

/-- **Non-vacuity witness for the 2D isoperimetric equilibrium (Section 5).**
The unit disk `Metric.ball (0 : ℝ²) 1` is a $C^2$ bounded domain with constant outward mean
curvature $\lambda = 1$ and spherical boundary, and its boundary curve
$\gamma(s) = (\cos s, \sin s)$ on $[0, 2\pi]$ has length $2\pi$, enclosed area $\pi$,
constant mean curvature, and vanishing first variation of `isoperimetricLagrangian (-1) π`. -/
theorem witness_isoperimetric_unitDisk :
    HypersurfaceRigidity.IsC2BoundedDomain 1 (Metric.ball (0 : ℝ²) 1) ∧
      HypersurfaceRigidity.HasMeanCurvature (Metric.ball (0 : ℝ²) 1)
        (fun x ↦ (1 : ℝ)⁻¹ • (x - 0)) (fun _ ↦ 1) ∧
      HypersurfaceRigidity.IsSphere (frontier (Metric.ball (0 : ℝ²) 1)) ∧
      (let γ : ℝ → ℝ² := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
       curveLength γ 0 (2 * Real.pi) = 2 * Real.pi ∧
       enclosedSignedArea γ 0 (2 * Real.pi) = Real.pi ∧
       (∀ s : ℝ, curveMeanCurvature 1 γ s = 1) ∧
       (∀ C : ℝ → ℝ, ContDiff ℝ 1 C → C (2 * Real.pi) = C 0 →
         HasDerivAt (fun t ↦ isoperimetricLagrangian (-1) Real.pi
           (normalVariation (-1) γ C t) 0 (2 * Real.pi)) 0 0)) := by
  have hdom := HypersurfaceRigidity.isC2BoundedDomain_ball 1 0 zero_lt_one
  have hmc : HypersurfaceRigidity.HasMeanCurvature (Metric.ball (0 : ℝ²) 1)
      (fun x ↦ (1 : ℝ)⁻¹ • (x - 0)) (fun _ ↦ 1) := by
    simpa using HypersurfaceRigidity.hasMeanCurvature_ball 1 0 zero_lt_one
  have hsph : HypersurfaceRigidity.IsSphere (frontier (Metric.ball (0 : ℝ²) 1)) :=
    ⟨0, 1, zero_lt_one, frontier_ball (0 : ℝ²) one_ne_zero⟩
  refine ⟨hdom, hmc, hsph, ?_⟩
  intro γ
  rw [show γ = unitCircleCurve from rfl]
  have hlen : curveLength unitCircleCurve 0 (2 * Real.pi) = 2 * Real.pi := by
    rw [curveLength_def, intervalIntegral.integral_congr (fun s _ ↦ norm_deriv_unitCircleCurve s :
      EqOn _ (fun _ ↦ (1 : ℝ)) (uIcc 0 (2 * Real.pi))),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have harea : enclosedSignedArea unitCircleCurve 0 (2 * Real.pi) = Real.pi := by
    rw [enclosedSignedArea_def, intervalIntegral.integral_congr (fun s _ ↦ by
      dsimp only; rw [deriv_unitCircleCurve]
      simp only [unitCircleCurve, EuclideanGeometry.planarCross_def, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [Real.cos_sq_add_sin_sq s] : EqOn _ (fun _ ↦ (1 : ℝ)) (uIcc 0 (2 * Real.pi))),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  refine ⟨hlen, harea, fun s ↦ curveMeanCurvature_unitCircleCurve 1 s, fun C hC hC_per ↦ ?_⟩
  have hd := hasDerivAt_isoperimetricLagrangian (-1) Real.pi
    (contDiff_unitCircleCurve.of_le (by norm_num)) hC
    (fun s _ ↦ deriv_unitCircleCurve_ne_zero s)
    unitCircleCurve_periodic.1 unitCircleCurve_periodic.2 hC_per
  have hint0 : (∫ s in (0 : ℝ)..(2 * Real.pi),
      C s * (-curveMeanCurvature (-1) unitCircleCurve s + -1) * ‖deriv unitCircleCurve s‖) = 0 := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ by
      dsimp only; rw [curveMeanCurvature_unitCircleCurve]; ring :
      EqOn _ (fun _ ↦ (0 : ℝ)) (uIcc 0 (2 * Real.pi))), intervalIntegral.integral_zero]
  rwa [hint0] at hd

/-! ### Section 3: Minimal Surface Patch with Fixed Boundary (Section 5) -/

/-- **First variation of arc length under normal variations (Section 5, eq. (23)).**
For a regular $C^2$ planar curve $\gamma$ on $[a, b]$ and $C^1$ normal speed $C$,
$$\left.\frac{d}{dt}\right|_{t=0} L(\gamma_t) =
  -\int_a^b C(s)\,B_\alpha^\alpha(s)\,\|\gamma'(s)\|\,ds.$$ -/
theorem hasDerivAt_curveLength_normalVariation (σ : ℝ)
    {γ : ℝ → ℝ²} {C : ℝ → ℝ} {a b : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hC : ContDiff ℝ 1 C)
    (hreg : ∀ s ∈ uIcc a b, deriv γ s ≠ 0) :
    HasDerivAt (fun t ↦ curveLength (normalVariation σ γ C t) a b)
      (-(∫ s in a..b, C s * curveMeanCurvature σ γ s * ‖deriv γ s‖)) 0 := by
  have hS := hasDerivAt_curveIntegral_normalVariation (σ := σ) hγ hC isOpen_univ
    (fun _ _ ↦ mem_univ _) (contDiff_const (c := (1 : ℝ))).contDiffOn hreg
  rw [show (fun t ↦ curveIntegral (normalVariation σ γ C t) (fun _ ↦ (1 : ℝ)) a b) =
      fun t ↦ curveLength (normalVariation σ γ C t) a b from
      funext fun t ↦ by rw [curveIntegral_def, curveLength_def]; simp] at hS
  have hint : (∫ s in a..b,
      C s * (normalDeriv (fun _ : ℝ² ↦ (1 : ℝ)) (curveUnitNormal σ γ s) (γ s) -
        (1 : ℝ) * curveMeanCurvature σ γ s) * ‖deriv γ s‖) =
      -(∫ s in a..b, C s * curveMeanCurvature σ γ s * ‖deriv γ s‖) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [normalDeriv_def]
  rwa [hint] at hS

/-- **First variation of arc length with fixed endpoints (Section 5, eq. (23)).**
When $C(a) = C(b) = 0$, the normal variation fixes the boundary endpoints
$\gamma_t(a) = \gamma(a)$ and $\gamma_t(b) = \gamma(b)$, and its length derivative at $t = 0$ is
$-\int_a^b C(s)\,B_\alpha^\alpha(s)\,\|\gamma'(s)\|\,ds$. -/
theorem hasDerivAt_curveLength_fixedEndpoints (σ : ℝ)
    {γ : ℝ → ℝ²} {C : ℝ → ℝ} {a b : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hC : ContDiff ℝ 1 C)
    (hreg : ∀ s ∈ uIcc a b, deriv γ s ≠ 0)
    (ha : C a = 0) (hb : C b = 0) :
    (∀ t : ℝ, normalVariation σ γ C t a = γ a ∧ normalVariation σ γ C t b = γ b) ∧
      HasDerivAt (fun t ↦ curveLength (normalVariation σ γ C t) a b)
        (-(∫ s in a..b, C s * curveMeanCurvature σ γ s * ‖deriv γ s‖)) 0 :=
  ⟨fun t ↦ ⟨by simp [normalVariation_def, ha], by simp [normalVariation_def, hb]⟩,
    hasDerivAt_curveLength_normalVariation σ hγ hC hreg⟩

/-- **Zero mean curvature equilibrium for fixed-boundary minimal curves (Section 5, eq. (2)).**
If a regular $C^2$ planar curve $\gamma$ on $[a, b]$ ($a < b$) is stationary for arc length under
all smooth compactly supported normal variations $C$ with $\mathrm{supp}(C) \subseteq (a, b)$, then
$B_\alpha^\alpha(s) = 0$ for all $s \in [a, b]$. -/
theorem minimalCurve_meanCurvature_eq_zero (σ : ℝ)
    {γ : ℝ → ℝ²} {a b : ℝ} (hab : a < b)
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ s ∈ Icc a b, deriv γ s ≠ 0)
    (hstat : ∀ C : ℝ → ℝ, ContDiff ℝ ∞ C → tsupport C ⊆ Ioo a b →
      HasDerivAt (fun t ↦ curveLength (normalVariation σ γ C t) a b) 0 0) :
    ∀ s ∈ Icc a b, curveMeanCurvature σ γ s = 0 := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hreg' : ∀ s ∈ uIcc a b, deriv γ s ≠ 0 := by rwa [huIcc]
  have hstat_int : ∀ C : ℝ → ℝ, ContDiff ℝ ∞ C → tsupport C ⊆ Ioo a b →
      ∫ s in a..b, C s * curveMeanCurvature σ γ s * ‖deriv γ s‖ = 0 := by
    intro C hC hsupp
    have hL := hasDerivAt_curveLength_normalVariation σ hγ (hC.of_le (by norm_num)) hreg'
    exact neg_eq_zero.mp (hL.unique (hstat C hC hsupp))
  have hγ'_cont : Continuous (deriv γ) := (hγ.deriv' : ContDiff ℝ 1 (deriv γ)).continuous
  exact eq_zero_on_Icc_of_integral_mul_eq_zero hab
    (continuousOn_curveMeanCurvature σ hγ hreg) hγ'_cont.continuousOn.norm
    (fun s hs ↦ norm_pos_iff.mpr (hreg s hs)) hstat_int

/-- **Non-vacuity witness for fixed-boundary minimal curves (Section 5, eq. (2)).**
The straight line segment $\gamma(s) = (s, 0)$ on $[0, 1]$ has vanishing mean curvature
$B_\alpha^\alpha(s) = 0$ and vanishing first length variation under all smooth fixed-endpoint
normal variations. -/
theorem witness_minimalCurve_lineSegment (σ : ℝ) :
    let γ : ℝ → ℝ² := fun s ↦ WithLp.toLp 2 ![s, 0]
    ContDiff ℝ 2 γ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, deriv γ s ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, curveMeanCurvature σ γ s = 0) ∧
      (∀ C : ℝ → ℝ, ContDiff ℝ 1 C → C 0 = 0 → C 1 = 0 →
        (∀ t : ℝ, normalVariation σ γ C t 0 = γ 0 ∧ normalVariation σ γ C t 1 = γ 1) ∧
          HasDerivAt (fun t ↦ curveLength (normalVariation σ γ C t) 0 1) 0 0) := by
  intro γ
  have hγ_eq : γ = fun s : ℝ ↦
      WithLp.toLp 2 ![(0 : ℝ), 0] + s • WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext s i; fin_cases i <;> simp [γ]
  have hγ_cd : ContDiff ℝ 2 γ :=
    hγ_eq ▸ (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hκ : ∀ s : ℝ, curveMeanCurvature σ γ s = 0 := fun s ↦ by
    rw [curveMeanCurvature_def, hγ_eq, EuclideanGeometry.planarSignedCurvature_line, mul_zero]
  have hderiv : ∀ s : ℝ, deriv γ s = WithLp.toLp 2 ![(1 : ℝ), 0] := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦
        WithLp.toLp 2 ![(0 : ℝ), 0] + r • WithLp.toLp 2 ![(1 : ℝ), 0])
        (WithLp.toLp 2 ![(1 : ℝ), 0]) s := by
      simpa using ((hasDerivAt_id s).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).const_add
        (WithLp.toLp 2 ![(0 : ℝ), 0])
    rw [hγ_eq]; exact hd.deriv
  have hreg : ∀ s : ℝ, deriv γ s ≠ 0 := fun s h0 ↦ by
    rw [hderiv] at h0; simpa using congrArg (fun v : ℝ² ↦ v 0) h0
  refine ⟨hγ_cd, fun s _ ↦ hreg s, fun s _ ↦ hκ s, fun C hC hC0 hC1 ↦ ?_⟩
  obtain ⟨hfix, hd⟩ := hasDerivAt_curveLength_fixedEndpoints σ hγ_cd hC
    (fun s _ ↦ hreg s) hC0 hC1
  have hint0 : -(∫ s in (0 : ℝ)..1, C s * curveMeanCurvature σ γ s * ‖deriv γ s‖) = 0 := by
    have heq : EqOn (fun s ↦ C s * curveMeanCurvature σ γ s * ‖deriv γ s‖)
        (fun _ ↦ (0 : ℝ)) (uIcc 0 1) := fun s _ ↦ by simp [hκ s]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero, neg_zero]
  rw [hint0] at hd
  exact ⟨hfix, hd⟩

/-- **Mean curvature vector characterization of minimal immersions (Section 5, eq. (2)).**
An immersion $i : V \to E$ is minimal at $x$ (`TauCeti.IsMinimalAt i x`) if and only if
$Di(x)$ is injective and `TauCeti.meanCurvatureVector i x = 0`. -/
theorem minimalSurface_meanCurvatureVector_eq_zero_iff
    {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : V → E) (x : V) :
    TauCeti.IsMinimalAt i x ↔
      Function.Injective (fderiv ℝ i x) ∧ TauCeti.meanCurvatureVector i x = 0 :=
  TauCeti.isMinimalAt_iff

/-- At any $C^2$ minimal point of a parametric surface $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$,
its scalar mean curvature `ParametricSurface.meanCurvature σ p` vanishes. -/
theorem parametricSurface_meanCurvature_eq_zero_of_isMinimalAt
    {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (hmin : TauCeti.IsMinimalAt σ p) :
    ParametricSurface.meanCurvature σ p = 0 := by
  rw [ParametricSurface.meanCurvature_eq_half_inner_meanCurvatureVector hσ,
    ((minimalSurface_meanCurvatureVector_eq_zero_iff σ p).mp hmin).2, inner_zero_right, mul_zero]

/-- **Mean curvature characterization of minimal graphs (Section 5, eq. (2)).**
A height function $u : \mathbb{R}^2 \to \mathbb{R}$ defines a minimal graph on $\Omega$
(`MinimalSurface.IsMinimalGraphOn u Ω`) if and only if $\Omega$ is open, $u$ is $C^2$ on $\Omega$,
and `ParametricSurface.meanCurvature (TauCeti.graphImmersion u) x = 0` for all $x \in \Omega$. -/
theorem minimalGraph_meanCurvature_eq_zero_iff (u : ℝ² → ℝ) (Ω : Set ℝ²) :
    MinimalSurface.IsMinimalGraphOn u Ω ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 u Ω ∧
        ∀ x ∈ Ω, ParametricSurface.meanCurvature (TauCeti.graphImmersion u) x = 0 :=
  MinimalSurface.isMinimalGraphOn_iff_meanCurvature_eq_zero

/-! ### Section 4: Euler's Minimal Surface of Revolution ODE (Section 1, eq. (1) & Section 5) -/

/-- Surface of revolution generated by revolving the profile curve $(y(x), 0, x)$ around the
$z$-axis: $X(x, \theta) = (y(x)\cos\theta, y(x)\sin\theta, x)$. -/
@[expose] noncomputable def revolutionProfileSurface (y : ℝ → ℝ) (p : ℝ²) : ℝ³ :=
  PaperLib.ParametricSurface.surfaceOfRevolution y id p

/-- Definitional unfolding of `revolutionProfileSurface`. -/
@[simp]
theorem revolutionProfileSurface_def (y : ℝ → ℝ) (p : ℝ²) :
    revolutionProfileSurface y p = PaperLib.ParametricSurface.surfaceOfRevolution y id p := rfl

private lemma revolutionProfileSurface_unapplied (y : ℝ → ℝ) :
    revolutionProfileSurface y = PaperLib.ParametricSurface.surfaceOfRevolution y id := rfl

private lemma norm_normalCross_revolutionProfileSurface {y : ℝ → ℝ} {p : ℝ²}
    (hy : DifferentiableAt ℝ y (p 0)) (hy_pos : 0 < y (p 0)) :
    ‖ParametricSurface.normalCross (revolutionProfileSurface y) p‖ =
      y (p 0) * √(1 + deriv y (p 0) ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, Matrix.det_fin_two]
  have hid : DifferentiableAt ℝ id (p 0) := differentiableAt_id
  simp only [ParametricSurface.firstFundForm_apply, revolutionProfileSurface_unapplied]
  rw [PaperLib.ParametricSurface.inner_paramTangent_surfaceOfRevolution_zero_self hy hid,
    PaperLib.ParametricSurface.inner_paramTangent_surfaceOfRevolution_one_self hy hid,
    PaperLib.ParametricSurface.inner_paramTangent_surfaceOfRevolution_zero_one hy hid,
    deriv_id (p 0), mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- **Mean curvature of a surface of revolution (Section 1, eq. (1) & Section 5).**
For a $C^2$ profile $y : \mathbb{R} \to \mathbb{R}$ with $y(x) > 0$, the surface of revolution
$X(x, \theta) = (y(x)\cos\theta, y(x)\sin\theta, x)$ has scalar mean curvature
$$H(x, \theta) = -\frac{y(x)\,y''(x) - (y'(x))^2 - 1}{2\,y(x)\,(1 + (y'(x))^2)^{3/2}}$$
relative to its inward cross-product normal. -/
theorem meanCurvature_revolutionProfileSurface {y : ℝ → ℝ} {p : ℝ²}
    (hy : ContDiffAt ℝ 2 y (p 0)) (hy_pos : 0 < y (p 0)) :
    ParametricSurface.meanCurvature (revolutionProfileSurface y) p =
      -(y (p 0) * deriv (deriv y) (p 0) - deriv y (p 0) ^ 2 - 1) /
        (2 * y (p 0) * (1 + deriv y (p 0) ^ 2) ^ (3 / 2 : ℝ)) := by
  have hy_diff : DifferentiableAt ℝ y (p 0) := hy.differentiableAt (by norm_num)
  have hy'_diff : DifferentiableAt ℝ (deriv y) (p 0) :=
    ((hy.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hq_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ y (q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.eventually
      ((hy.eventually (by norm_num)).mono fun _ hu ↦ hu.differentiableAt (by norm_num))
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hT0_ev : (fun q ↦ ParametricSurface.paramTangent (revolutionProfileSurface y) q 0) =ᶠ[𝓝 p]
      fun q ↦ (deriv y (q 0) * Real.cos (q 1)) • e0 +
        (deriv y (q 0) * Real.sin (q 1)) • e1 + e2 :=
    hq_ev.mono fun q hqy ↦ by
      dsimp only
      rw [revolutionProfileSurface_unapplied,
        PaperLib.ParametricSurface.paramTangent_surfaceOfRevolution_zero hqy differentiableAt_id,
        deriv_id (q 0)]
      ext k; fin_cases k <;> simp [e0, e1, e2]
  have hT1_ev : (fun q ↦ ParametricSurface.paramTangent (revolutionProfileSurface y) q 1) =ᶠ[𝓝 p]
      fun q ↦ (-y (q 0) * Real.sin (q 1)) • e0 + (y (q 0) * Real.cos (q 1)) • e1 :=
    hq_ev.mono fun q hqy ↦ by
      dsimp only
      rw [revolutionProfileSurface_unapplied,
        PaperLib.ParametricSurface.paramTangent_surfaceOfRevolution_one hqy differentiableAt_id]
      ext k; fin_cases k <;> simp [e0, e1]
  have hd_q0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)
  have hd_q1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)
  have hcos := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hd_q1
  have hsin := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p hd_q1
  have hII00_deriv : ParametricSurface.paramSecondDeriv (revolutionProfileSurface y) p 0 0 =
      (deriv (deriv y) (p 0) * Real.cos (p 1)) • e0 +
        (deriv (deriv y) (p 0) * Real.sin (p 1)) • e1 := by
    rw [ParametricSurface.paramSecondDeriv_def, hT0_ev.fderiv_eq]
    have hy'c := hy'_diff.hasDerivAt.comp_hasFDerivAt p hd_q0
    have htot := (((hy'c.mul hcos).smul_const e0).add ((hy'c.mul hsin).smul_const e1)).add
      (hasFDerivAt_const e2 p)
    change HasFDerivAt (fun q : ℝ² ↦ (deriv y (q 0) * Real.cos (q 1)) • e0 +
      (deriv y (q 0) * Real.sin (q 1)) • e1 + e2) _ p at htot
    rw [htot.fderiv]; simp; congr 2 <;> ring
  have hII11_deriv : ParametricSurface.paramSecondDeriv (revolutionProfileSurface y) p 1 1 =
      (-y (p 0) * Real.cos (p 1)) • e0 + (-y (p 0) * Real.sin (p 1)) • e1 := by
    rw [ParametricSurface.paramSecondDeriv_def, hT1_ev.fderiv_eq]
    have hyc := hy_diff.hasDerivAt.comp_hasFDerivAt p hd_q0
    have htot := ((hyc.neg.mul hsin).smul_const e0).add ((hyc.mul hcos).smul_const e1)
    change HasFDerivAt (fun q : ℝ² ↦ (-y (q 0) * Real.sin (q 1)) • e0 +
      (y (q 0) * Real.cos (q 1)) • e1) _ p at htot
    rw [htot.fderiv]; simp [neg_mul]
  have hnc_val : ParametricSurface.normalCross (revolutionProfileSurface y) p =
      WithLp.toLp 2 ![-y (p 0) * Real.cos (p 1), -y (p 0) * Real.sin (p 1),
        y (p 0) * deriv y (p 0)] := by
    rw [ParametricSurface.normalCross_def, revolutionProfileSurface_unapplied,
      PaperLib.ParametricSurface.paramTangent_surfaceOfRevolution_zero hy_diff differentiableAt_id,
      PaperLib.ParametricSurface.paramTangent_surfaceOfRevolution_one hy_diff differentiableAt_id,
      deriv_id (p 0)]
    ext k; fin_cases k
    · simp [cross_apply]
    · simp [cross_apply]
    · simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      calc (deriv y (p 0) * Real.cos (p 1)) * (y (p 0) * Real.cos (p 1)) -
            (deriv y (p 0) * Real.sin (p 1)) * (-y (p 0) * Real.sin (p 1))
          = y (p 0) * deriv y (p 0) * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) := by ring
        _ = y (p 0) * deriv y (p 0) := by rw [Real.cos_sq_add_sin_sq, mul_one]
  let s1 : ℝ := √(1 + deriv y (p 0) ^ 2)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by positivity)
  have hnorm_nc : ‖ParametricSurface.normalCross (revolutionProfileSurface y) p‖ =
      y (p 0) * s1 := norm_normalCross_revolutionProfileSurface hy_diff hy_pos
  have hnc_ne : ParametricSurface.normalCross (revolutionProfileSurface y) p ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm_nc]; exact mul_ne_zero hy_pos.ne' hs1_pos.ne'
  have hN_val : ParametricSurface.unitNormal (revolutionProfileSurface y) p =
      (y (p 0) * s1)⁻¹ • ParametricSurface.normalCross (revolutionProfileSurface y) p := by
    rw [ParametricSurface.unitNormal_def, hnorm_nc]
  have hII00 : ParametricSurface.secondFundFormMat (revolutionProfileSurface y) p 0 0 =
      -(y (p 0) * deriv (deriv y) (p 0)) / (y (p 0) * s1) := by
    rw [ParametricSurface.secondFundFormMat_apply, hII00_deriv, hN_val, hnc_val, inner_smul_right,
      inner_add_left, inner_smul_left, inner_smul_left]
    simp only [e0, e1, EuclideanSpace.inner_single_left, Matrix.cons_val_zero,
      Matrix.cons_val_one, starRingEnd_apply, star_trivial, one_mul]
    rw [inv_mul_eq_div]; congr 1
    calc deriv (deriv y) (p 0) * Real.cos (p 1) * (-y (p 0) * Real.cos (p 1)) +
          deriv (deriv y) (p 0) * Real.sin (p 1) * (-y (p 0) * Real.sin (p 1))
        = -(y (p 0) * deriv (deriv y) (p 0)) *
            (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) := by ring
      _ = -(y (p 0) * deriv (deriv y) (p 0)) := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hII11 : ParametricSurface.secondFundFormMat (revolutionProfileSurface y) p 1 1 =
      y (p 0) ^ 2 / (y (p 0) * s1) := by
    rw [ParametricSurface.secondFundFormMat_apply, hII11_deriv, hN_val, hnc_val, inner_smul_right,
      inner_add_left, inner_smul_left, inner_smul_left]
    simp only [e0, e1, EuclideanSpace.inner_single_left, Matrix.cons_val_zero,
      Matrix.cons_val_one, starRingEnd_apply, star_trivial, one_mul]
    rw [inv_mul_eq_div]; congr 1
    calc -y (p 0) * Real.cos (p 1) * (-y (p 0) * Real.cos (p 1)) +
          -y (p 0) * Real.sin (p 1) * (-y (p 0) * Real.sin (p 1))
        = y (p 0) ^ 2 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) := by ring
      _ = y (p 0) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hid : DifferentiableAt ℝ id (p 0) := differentiableAt_id
  have hI00 : ParametricSurface.firstFundForm (revolutionProfileSurface y) p 0 0 =
      1 + deriv y (p 0) ^ 2 := by
    rw [ParametricSurface.firstFundForm_apply, revolutionProfileSurface_unapplied,
      PaperLib.ParametricSurface.inner_paramTangent_surfaceOfRevolution_zero_self hy_diff hid,
      deriv_id (p 0)]; ring
  have hI11 : ParametricSurface.firstFundForm (revolutionProfileSurface y) p 1 1 = y (p 0) ^ 2 := by
    rw [ParametricSurface.firstFundForm_apply, revolutionProfileSurface_unapplied,
      PaperLib.ParametricSurface.inner_paramTangent_surfaceOfRevolution_one_self hy_diff hid]
  have hI01 : ParametricSurface.firstFundForm (revolutionProfileSurface y) p 0 1 = 0 := by
    rw [ParametricSurface.firstFundForm_apply, revolutionProfileSurface_unapplied,
      PaperLib.ParametricSurface.inner_paramTangent_surfaceOfRevolution_zero_one hy_diff hid]
  have hrpow : (1 + deriv y (p 0) ^ 2) ^ (3 / 2 : ℝ) = (1 + deriv y (p 0) ^ 2) * s1 := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [ParametricSurface.meanCurvature_eq_div hnc_ne]
  dsimp only; rw [hI00, hI11, hI01, hII00, hII11, hrpow]
  have h1sq : (1 + deriv y (p 0) ^ 2) ≠ 0 := by positivity
  field_simp [hy_pos.ne', hs1_pos.ne', h1sq]; ring

/-- **Euler's minimal surface of revolution ODE (Section 1, eq. (1) `\label{Euler}`, Section 5).**
For a $C^2$ profile $y : \mathbb{R} \to \mathbb{R}$ with $y(x) > 0$, the surface of revolution
$X(x, \theta) = (y(x)\cos\theta, y(x)\sin\theta, x)$ has zero mean curvature at $(x, \theta)$ if and
only if
$$y(x)\,y''(x) - (y'(x))^2 - 1 = 0.$$ -/
theorem euler_minimal_revolution_ode_iff_meanCurvature_zero {y : ℝ → ℝ} {p : ℝ²}
    (hy : ContDiffAt ℝ 2 y (p 0)) (hy_pos : 0 < y (p 0)) :
    ParametricSurface.meanCurvature (revolutionProfileSurface y) p = 0 ↔
      y (p 0) * deriv (deriv y) (p 0) - deriv y (p 0) ^ 2 - 1 = 0 := by
  rw [meanCurvature_revolutionProfileSurface hy hy_pos]
  have hden_pos : 0 < 2 * y (p 0) * (1 + deriv y (p 0) ^ 2) ^ (3 / 2 : ℝ) := by positivity
  rw [div_eq_zero_iff, neg_eq_zero, or_iff_left hden_pos.ne']

/-- **The catenary solves Euler's minimal surface of revolution ODE (Section 1, eq. (1)).**
For any $c \neq 0$ and $x_0 \in \mathbb{R}$, $y(x) = c \cosh((x - x_0)/c)$ satisfies
$y(x)\,y''(x) - (y'(x))^2 - 1 = 0$ for all $x \in \mathbb{R}$. -/
theorem catenary_solves_euler_ode {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    let y : ℝ → ℝ := fun t ↦ c * Real.cosh ((t - x₀) / c)
    y x * deriv (deriv y) x - deriv y x ^ 2 - 1 = 0 := by
  intro y
  have hy_d : ∀ t : ℝ, HasDerivAt y (Real.sinh ((t - x₀) / c)) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r - x₀) / c) c⁻¹ t := by
      simpa using ((hasDerivAt_id t).sub_const x₀).div_const c
    have h2 := ((Real.hasDerivAt_cosh ((t - x₀) / c)).comp t h1).const_mul c
    change HasDerivAt y _ t at h2
    convert h2 using 1; field_simp [hc]
  have hy'_eq : deriv y = fun t ↦ Real.sinh ((t - x₀) / c) := funext fun t ↦ (hy_d t).deriv
  have hy''_d : HasDerivAt (deriv y) (c⁻¹ * Real.cosh ((x - x₀) / c)) x := by
    rw [hy'_eq]
    have h1 : HasDerivAt (fun r : ℝ ↦ (r - x₀) / c) c⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).div_const c
    have h2 := (Real.hasDerivAt_sinh ((x - x₀) / c)).comp x h1
    change HasDerivAt (fun t ↦ Real.sinh ((t - x₀) / c)) _ x at h2
    convert h2 using 1; ring
  rw [hy''_d.deriv, (hy_d x).deriv]; dsimp only [y]
  calc (c * Real.cosh ((x - x₀) / c)) * (c⁻¹ * Real.cosh ((x - x₀) / c)) -
        Real.sinh ((x - x₀) / c) ^ 2 - 1
      = (c * c⁻¹) * Real.cosh ((x - x₀) / c) ^ 2 - Real.sinh ((x - x₀) / c) ^ 2 - 1 := by ring
    _ = Real.cosh ((x - x₀) / c) ^ 2 - Real.sinh ((x - x₀) / c) ^ 2 - 1 := by
        rw [mul_inv_cancel₀ hc, one_mul]
    _ = 0 := by linarith [Real.cosh_sq_sub_sinh_sq ((x - x₀) / c)]

/-- **The catenoid has zero mean curvature everywhere (Section 1, eq. (1) & Section 5).**
For any $c > 0$ and $x_0 \in \mathbb{R}$, revolving $y(x) = c \cosh((x - x_0)/c)$ produces a
surface with vanishing scalar mean curvature at every point $(x, \theta) \in \mathbb{R}^2$. -/
theorem meanCurvature_revolutionProfileSurface_catenary {c : ℝ} (hc : 0 < c) (x₀ x θ : ℝ) :
    let y : ℝ → ℝ := fun t ↦ c * Real.cosh ((t - x₀) / c)
    ParametricSurface.meanCurvature (revolutionProfileSurface y) (WithLp.toLp 2 ![x, θ]) = 0 := by
  intro y
  have hy_cd : ContDiff ℝ 2 y := by
    dsimp only [y]
    exact contDiff_const.mul
      (Real.contDiff_cosh.comp ((contDiff_id.sub contDiff_const).div_const c))
  have hy_pos : 0 < y x := mul_pos hc (Real.cosh_pos _)
  have hp0 : (WithLp.toLp 2 ![x, θ] : ℝ²) 0 = x := rfl
  rw [euler_minimal_revolution_ode_iff_meanCurvature_zero
    (hp0 ▸ hy_cd.contDiffAt) (hp0 ▸ hy_pos), hp0]
  exact catenary_solves_euler_ode hc.ne' x₀ x

/-! ### Section 5: Lagrange's Minimal Graph PDE & Eq. (3) Counterexample (Section 1) -/

/-- **Lagrange's minimal graph PDE equivalence (Section 1, eq. (3) `\label{Lagrange}`, Section 5).**
For $u : \mathbb{R}^2 \to \mathbb{R}$ of class $C^2$ at $x$, the graph immersion
$X(x, y) = (x, y, u(x, y))$ has zero scalar mean curvature at $x$ if and only if
$$(1 + u_y^2)\,u_{xx} - 2\,u_x\,u_y\,u_{xy} + (1 + u_x^2)\,u_{yy} = 0.$$ -/
theorem lagrange_minimal_graph_pde_iff_meanCurvature_zero {u : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) :
    ParametricSurface.meanCurvature (TauCeti.graphImmersion u) x = 0 ↔
      (1 + MinimalSurface.partialY u x ^ 2) * MinimalSurface.partialXX u x -
        2 * MinimalSurface.partialX u x * MinimalSurface.partialY u x *
          MinimalSurface.partialXY u x +
        (1 + MinimalSurface.partialX u x ^ 2) * MinimalSurface.partialYY u x = 0 := by
  rw [MinimalSurface.meanCurvature_graphImmersion hu, MinimalSurface.minimalGraphOp_def]
  have hden_pos : 0 < 2 * TauCeti.graphAreaElement u x ^ 3 :=
    mul_pos two_pos (pow_pos (TauCeti.graphAreaElement_pos u x) 3)
  rw [div_eq_zero_iff, or_iff_left hden_pos.ne']

/-- Helicoid minimal graph height function $z(x, y) = \arctan(y / x)$ on the right half-plane
$\{x \in \mathbb{R}^2 \mid x_0 > 0\}$. -/
@[expose] noncomputable def helicoidGraph (x : ℝ²) : ℝ :=
  Real.arctan (x 1 / x 0)

/-- Definitional unfolding of `helicoidGraph`. -/
@[simp]
theorem helicoidGraph_def (x : ℝ²) :
    helicoidGraph x = Real.arctan (x 1 / x 0) := rfl

private lemma contDiffOn_helicoidGraph :
    ContDiffOn ℝ 2 helicoidGraph {x : ℝ² | 0 < x 0} := by
  rw [show helicoidGraph = fun x : ℝ² ↦ Real.arctan (x 1 / x 0) from rfl]
  exact Real.contDiff_arctan.comp_contDiffOn
    (ContDiffOn.div (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
      (fun x (hx : 0 < x 0) ↦ hx.ne'))

private lemma differentiableAt_helicoidGraph {x : ℝ²} (hx : 0 < x 0) :
    DifferentiableAt ℝ helicoidGraph x :=
  (contDiffOn_helicoidGraph.contDiffAt ((isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hx)).differentiableAt
    (by norm_num)

private lemma partialX_helicoidGraph_eq {x : ℝ²} (hx : 0 < x 0) :
    MinimalSurface.partialX helicoidGraph x = -x 1 / (x 0 ^ 2 + x 1 ^ 2) := by
  refine MinimalSurface.partialX_eq_of_hasDerivAt (differentiableAt_helicoidGraph hx) ?_
  have hdiv : HasDerivAt (fun t : ℝ ↦ x 1 / t) (-x 1 / x 0 ^ 2) (x 0) := by
    convert ((hasDerivAt_id (x 0)).inv hx.ne').const_mul (x 1) using 1
    · ext t; simp [div_eq_mul_inv]
    · simp only [id_eq]; ring
  have harc := (Real.hasDerivAt_arctan (x 1 / x 0)).comp (x 0) hdiv
  have hfn : (Real.arctan ∘ fun t : ℝ ↦ x 1 / t) =
      fun t : ℝ ↦ helicoidGraph (WithLp.toLp 2 ![t, x 1]) := by
    ext t; simp [helicoidGraph]
  rw [hfn] at harc
  convert harc using 1
  field_simp [hx.ne']

private lemma partialY_helicoidGraph_eq {x : ℝ²} (hx : 0 < x 0) :
    MinimalSurface.partialY helicoidGraph x = x 0 / (x 0 ^ 2 + x 1 ^ 2) := by
  refine MinimalSurface.partialY_eq_of_hasDerivAt (differentiableAt_helicoidGraph hx) ?_
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / x 0) (1 / x 0) (x 1) := by
    simpa using (hasDerivAt_id (x 1)).div_const (x 0)
  have harc := (Real.hasDerivAt_arctan (x 1 / x 0)).comp (x 1) hdiv
  have hfn : (Real.arctan ∘ fun t : ℝ ↦ t / x 0) =
      fun t : ℝ ↦ helicoidGraph (WithLp.toLp 2 ![x 0, t]) := by
    ext t; simp [helicoidGraph]
  rw [hfn] at harc
  convert harc using 1
  field_simp [hx.ne']

private lemma differentiableAt_partials_helicoidGraph {x : ℝ²} (hx : 0 < x 0) :
    DifferentiableAt ℝ (MinimalSurface.partialX helicoidGraph) x ∧
      DifferentiableAt ℝ (MinimalSurface.partialY helicoidGraph) x := by
  have hopen : IsOpen {y : ℝ² | 0 < y 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hcd := MinimalSurface.contDiffOn_partials_of_isOpen (m := 1) (n := 2) hopen
    contDiffOn_helicoidGraph le_rfl
  exact ⟨(hcd.1.contDiffAt (hopen.mem_nhds hx)).differentiableAt one_ne_zero,
    (hcd.2.contDiffAt (hopen.mem_nhds hx)).differentiableAt one_ne_zero⟩

private lemma partialXX_helicoidGraph_eq {x : ℝ²} (hx : 0 < x 0) :
    MinimalSurface.partialXX helicoidGraph x = 2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  rw [MinimalSurface.partialXX_def]
  refine MinimalSurface.partialX_eq_of_hasDerivAt (differentiableAt_partials_helicoidGraph hx).1 ?_
  have hev : (fun t : ℝ ↦ MinimalSurface.partialX helicoidGraph (WithLp.toLp 2 ![t,
    x 1])) =ᶠ[𝓝 (x 0)] fun t : ℝ ↦ -x 1 / (t ^ 2 + x 1 ^ 2) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact partialX_helicoidGraph_eq (by simpa using ht)
  have hd := ((hasDerivAt_const (x 0) (-x 1)).div
    (by simpa using (hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2))
    (by positivity : x 0 ^ 2 + x 1 ^ 2 ≠ 0)).congr_of_eventuallyEq hev
  convert hd using 1; ring

private lemma partialXY_helicoidGraph_eq {x : ℝ²} (hx : 0 < x 0) :
    MinimalSurface.partialXY helicoidGraph x =
      (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  rw [MinimalSurface.partialXY_def]
  refine MinimalSurface.partialY_eq_of_hasDerivAt (differentiableAt_partials_helicoidGraph hx).1 ?_
  have hev : (fun t : ℝ ↦ MinimalSurface.partialX helicoidGraph (WithLp.toLp 2 ![x 0,
    t])) =ᶠ[𝓝 (x 1)] fun t : ℝ ↦ -t / (x 0 ^ 2 + t ^ 2) :=
    Eventually.of_forall fun t ↦ partialX_helicoidGraph_eq (by simpa using hx)
  have hd := ((hasDerivAt_id (x 1)).neg.div
    (by simpa using (hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2))
    (by positivity : x 0 ^ 2 + x 1 ^ 2 ≠ 0)).congr_of_eventuallyEq hev
  convert hd using 1; simp only [Pi.neg_apply, id_eq]; ring

private lemma partialYY_helicoidGraph_eq {x : ℝ²} (hx : 0 < x 0) :
    MinimalSurface.partialYY helicoidGraph x = -2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  rw [MinimalSurface.partialYY_def]
  refine MinimalSurface.partialY_eq_of_hasDerivAt (differentiableAt_partials_helicoidGraph hx).2 ?_
  have hev : (fun t : ℝ ↦ MinimalSurface.partialY helicoidGraph (WithLp.toLp 2 ![x 0,
    t])) =ᶠ[𝓝 (x 1)] fun t : ℝ ↦ x 0 / (x 0 ^ 2 + t ^ 2) :=
    Eventually.of_forall fun t ↦ partialY_helicoidGraph_eq (by simpa using hx)
  have hd := ((hasDerivAt_const (x 1) (x 0)).div
    (by simpa using (hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2))
    (by positivity : x 0 ^ 2 + x 1 ^ 2 ≠ 0)).congr_of_eventuallyEq hev
  convert hd using 1; ring

/-- **Source erratum counterexample for eq. (3) (`BrachistochroneCMS.tex:125`).**
Equation (3) prints Lagrange's minimal graph PDE with $+2 z_x z_y z_{xy}$ instead of
$-2 z_x z_y z_{xy}$. The helicoid graph $z(x, y) = \arctan(y / x)$ on $\{x \in \mathbb{R}^2 \mid
x_0 > 0\}$ is a genuine minimal graph (`MinimalSurface.IsMinimalGraphOn`, with zero mean
curvature and `minimalGraphOp helicoidGraph x = 0` everywhere on $\{x_0 > 0\}$), yet at $p = (1, 2)$
the printed $+2 z_x z_y z_{xy}$ expression evaluates to $-24 / 625 \neq 0$. -/
theorem erratum_lagrange_eq3_plus_sign_counterexample :
    let p : ℝ² := WithLp.toLp 2 ![1, 2]
    0 < p 0 ∧
      MinimalSurface.IsMinimalGraphOn helicoidGraph {x : ℝ² | 0 < x 0} ∧
      ParametricSurface.meanCurvature (TauCeti.graphImmersion helicoidGraph) p = 0 ∧
      MinimalSurface.minimalGraphOp helicoidGraph p = 0 ∧
      (1 + MinimalSurface.partialY helicoidGraph p ^ 2) *
          MinimalSurface.partialXX helicoidGraph p +
        2 * MinimalSurface.partialX helicoidGraph p * MinimalSurface.partialY helicoidGraph p *
          MinimalSurface.partialXY helicoidGraph p +
        (1 + MinimalSurface.partialX helicoidGraph p ^ 2) *
          MinimalSurface.partialYY helicoidGraph p = -(24 / 625 : ℝ) ∧
      (1 + MinimalSurface.partialY helicoidGraph p ^ 2) *
          MinimalSurface.partialXX helicoidGraph p +
        2 * MinimalSurface.partialX helicoidGraph p * MinimalSurface.partialY helicoidGraph p *
          MinimalSurface.partialXY helicoidGraph p +
        (1 + MinimalSurface.partialX helicoidGraph p ^ 2) *
          MinimalSurface.partialYY helicoidGraph p ≠ 0 := by
  intro p
  have hp_pos : 0 < p 0 := by simp [p]
  have hopen : IsOpen {x : ℝ² | 0 < x 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hpde : ∀ x ∈ {x : ℝ² | 0 < x 0}, MinimalSurface.minimalGraphOp helicoidGraph x = 0 :=
    fun x (hx : 0 < x 0) ↦ by
      rw [MinimalSurface.minimalGraphOp_def, partialX_helicoidGraph_eq hx,
        partialY_helicoidGraph_eq hx, partialXX_helicoidGraph_eq hx,
        partialXY_helicoidGraph_eq hx, partialYY_helicoidGraph_eq hx]
      have hden : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by positivity
      field_simp [hden]; ring
  have hval : (1 + MinimalSurface.partialY helicoidGraph p ^ 2) *
        MinimalSurface.partialXX helicoidGraph p +
      2 * MinimalSurface.partialX helicoidGraph p * MinimalSurface.partialY helicoidGraph p *
        MinimalSurface.partialXY helicoidGraph p +
      (1 + MinimalSurface.partialX helicoidGraph p ^ 2) *
        MinimalSurface.partialYY helicoidGraph p = -(24 / 625 : ℝ) := by
    rw [partialX_helicoidGraph_eq hp_pos, partialY_helicoidGraph_eq hp_pos,
      partialXX_helicoidGraph_eq hp_pos, partialXY_helicoidGraph_eq hp_pos,
      partialYY_helicoidGraph_eq hp_pos, (by simp [p] : p 0 = 1), (by simp [p] : p 1 = 2)]
    norm_num
  exact ⟨hp_pos,
    (MinimalSurface.isMinimalGraphOn_iff helicoidGraph {x : ℝ² | 0 < x 0}).mpr
      ⟨hopen, contDiffOn_helicoidGraph, hpde⟩,
    (lagrange_minimal_graph_pde_iff_meanCurvature_zero
      (contDiffOn_helicoidGraph.contDiffAt (hopen.mem_nhds hp_pos))).mpr
      (by rw [← MinimalSurface.minimalGraphOp_def]; exact hpde p hp_pos),
    hpde p hp_pos, hval, by rw [hval]; norm_num⟩

/-- **Catenoid minimal graph verification (Section 1, eq. (1) & eq. (3), Section 5).**
For any waist radius $c > 0$, the upper catenoid graph `MinimalSurface.catenoidGraph c` is a
minimal graph on `MinimalSurface.catenoidExterior c` whose scalar mean curvature and mean
curvature vector vanish at every point. -/
theorem catenoidGraph_minimalSurface {c : ℝ} (hc : 0 < c) :
    MinimalSurface.IsMinimalGraphOn (MinimalSurface.catenoidGraph c)
      (MinimalSurface.catenoidExterior c) ∧
    ∀ x ∈ MinimalSurface.catenoidExterior c,
      ParametricSurface.meanCurvature
        (TauCeti.graphImmersion (MinimalSurface.catenoidGraph c)) x = 0 ∧
      TauCeti.IsMinimalAt (TauCeti.graphImmersion (MinimalSurface.catenoidGraph c)) x :=
  ⟨MinimalSurface.isMinimalGraphOn_catenoid hc,
    fun _ hx ↦ ⟨MinimalSurface.meanCurvature_catenoidGraph hc hx,
      MinimalSurface.isMinimalAt_catenoidGraph hc hx⟩⟩

end Papers.arxiv_2608_19496
