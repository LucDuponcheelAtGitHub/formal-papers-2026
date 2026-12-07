module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor B. Furtat, "Convex Density Design for
   Regional Phase-Volume Contraction of Nonlinear Systems", arXiv:2610.06066,
   https://arxiv.org/abs/2610.06066. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.LiouvilleTransport
public import Papers.arxiv_2610_06066.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Transport Identity and Regional Weighted Phase-Volume Contraction

Formalization of Sections 2 and 4 of Igor B. Furtat, "Convex Density Design for Regional
Phase-Volume Contraction of Nonlinear Systems" (`arXiv:2610.06066v1`):

* Density-weighted measure evaluation and identification with Bochner set integrals on
  precompact measurable sets (`weightedMeasure_apply`, `weightedMeasure_real_eq`).
* Liouville / Reynolds transport identity for the time derivative of the density-weighted volume
  along a forward-complete $C^1$ flow (`hasDerivAt_weightedVolume_flowOf`,
  `hasDerivWithinAt_weightedVolume_flowOf`,
  `hasDerivAt_weightedVolume_flowOf_eq_divergence_smul`).
* Exponential regional weighted phase-volume contraction on compact positively invariant sets via
  Gronwall's inequality (`weightedVolume_flowOf_le_exp_mul`,
  `weightedVolume_flowOf_le_exp_mul_of_mem_admissibleSet`).
* Two-sided comparison with Riemannian volume on compact sets, equivalence of null sets, and
  vanishing of compact Jordan-measurable invariant sets under nonpositive density divergence with
  dense strict negativity (`weightedVolume_bounds_on_compact`,
  `weightedMeasure_eq_zero_iff_riemannianVolume_eq_zero`,
  `weightedVolume_eq_zero_of_isJordanMeasurable_invariant`).

## Source correspondence

* `SCL_density_design_SCL_ready_v2_arxiv.tex` (`arXiv:2610.06066v1`):
  - Section 2: Proposition 1, Eqs. (2)–(3).
  - Section 4: Theorem 2, Remark 4, Proposition 5, Eqs. (20)–(22).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2610_06066

section HelperLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma continuous_density {p : ℕ} {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : Continuous ψ) (θ : EuclideanSpace ℝ (Fin p)) :
    Continuous (density ψ θ) := by
  have heq : density ψ θ = fun x ↦ Real.exp (inner ℝ θ (ψ x)) := funext (density_def ψ θ)
  rw [heq]
  exact Real.continuous_exp.comp (continuous_const.inner hψ)

private lemma continuous_baseDiv [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M))) :
    Continuous (baseDiv (I := I) f) := by
  have heq : baseDiv (I := I) f = TauCeti.Manifold.divergence I f := funext (baseDiv_def f)
  rw [heq]
  exact (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1)
    (by simp) (by simp) hf).continuous

omit [FiniteDimensional ℝ E] in
private lemma continuous_baseLie [IsManifold I 2 M] {p : ℕ}
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ) :
    Continuous (baseLie (I := I) f ψ) := by
  have heq : baseLie (I := I) f ψ =
      fun x ↦ (tangentMap I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ψ ⟨x, f x⟩).2 := by
    ext x
    rw [baseLie_def]
    rfl
  rw [heq]
  exact continuous_snd.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin p))).continuous.comp
      ((hψ.contMDiff_tangentMap (m := 0) le_rfl).continuous.comp hf.continuous))

private lemma continuous_densityDiv [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    Continuous (densityDiv (I := I) f ψ θ) := by
  have heq : densityDiv (I := I) f ψ θ =
      fun x ↦ baseDiv (I := I) f x + inner ℝ θ (baseLie (I := I) f ψ x) :=
    funext (densityDiv_def f ψ θ)
  rw [heq]
  exact (continuous_baseDiv hf).add (continuous_const.inner (continuous_baseLie hf hψ))

private lemma riemannianVolume_pos_of_isOpen_nonempty [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < TauCeti.riemannianVolume I M U := by
  obtain ⟨x₀, hx₀⟩ := hne
  let U' := U ∩ (chartAt H x₀).source
  have hU'_open : IsOpen U' := hU.inter (chartAt H x₀).open_source
  have hU'_ne : U'.Nonempty := ⟨x₀, hx₀, mem_chart_source H x₀⟩
  calc 0 < TauCeti.chartRiemannianVolume (I := I) x₀ U' :=
        TauCeti.chartRiemannianVolume_pos_of_isOpen_subset_source
          x₀ hU'_open inter_subset_right hU'_ne
    _ = TauCeti.riemannianVolume I M U' :=
        (TauCeti.riemannianVolume_apply_of_subset inter_subset_right).symm
    _ ≤ TauCeti.riemannianVolume I M U :=
        measure_mono inter_subset_left

end HelperLemmas

section TransportIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Evaluation of the density-weighted measure `μ_θ(D)` on a measurable set `D`. -/
theorem weightedMeasure_apply [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p))
    {D : Set M} (hD : MeasurableSet D) :
    weightedMeasure (I := I) ψ θ D =
      ∫⁻ x in D, ENNReal.ofReal (density ψ θ x) ∂TauCeti.riemannianVolume I M := by
  rw [weightedMeasure_def, withDensity_apply _ hD]

/-- On a measurable set `D` with compact closure, the real-valued weighted measure
`(μ_θ).real D` equals the Bochner integral `weightedVolume ψ θ D`. -/
theorem weightedMeasure_real_eq [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (θ : EuclideanSpace ℝ (Fin p)) {D : Set M} (hD : MeasurableSet D)
    (hK : IsCompact (closure D)) :
    (weightedMeasure (I := I) ψ θ).real D = weightedVolume (I := I) ψ θ D := by
  have hint : IntegrableOn (density ψ θ) D (TauCeti.riemannianVolume I M) :=
    ((continuous_density hψ θ).continuousOn.integrableOn_compact'
      hK isClosed_closure.measurableSet).mono_set subset_closure
  have hof : ENNReal.ofReal (weightedVolume (I := I) ψ θ D) =
      weightedMeasure (I := I) ψ θ D := by
    rw [weightedVolume_def,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (density_pos ψ θ x).le),
      weightedMeasure_apply ψ θ hD]
  have hnonneg : 0 ≤ weightedVolume (I := I) ψ θ D := by
    rw [weightedVolume_def]
    exact setIntegral_nonneg hD fun x _ ↦ (density_pos ψ θ x).le
  rw [Measure.real, ← hof, ENNReal.toReal_ofReal hnonneg]

/-- **Transport identity**: for a
forward-complete $C^1$ vector field `f` on a boundaryless $C^2$ Riemannian manifold with $C^1$
metric, a $C^1$ basis map `ψ`, and a measurable set `D` with compact closure, the density-weighted
volume `μ_θ(Φ_t(D))` has derivative `∫_{Φ_t(D)} D_θ f · ρ_θ dV_g` at every `t ≥ 0`. -/
theorem hasDerivAt_weightedVolume_flowOf [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain f)
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    (θ : EuclideanSpace ℝ (Fin p)) {D : Set M} (hD : MeasurableSet D)
    (hK : IsCompact (closure D)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun s ↦ weightedVolume (I := I) ψ θ (TauCeti.flowOf f s '' D))
      (∫ y in TauCeti.flowOf f t '' D,
        densityDiv (I := I) f ψ θ y * density ψ θ y ∂TauCeti.riemannianVolume I M) t := by
  have hlin : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ inner ℝ θ (ψ y)) :=
    ((innerSL ℝ θ).contDiff.of_le le_top).contMDiff.comp hψ
  have hdens_eq : density ψ θ = fun y ↦ Real.exp (inner ℝ θ (ψ y)) := funext (density_def ψ θ)
  have hdens : ContMDiff I 𝓘(ℝ) 1 (density ψ θ) := by
    rw [hdens_eq]
    exact (Real.contDiff_exp.of_le le_top).contMDiff.comp hlin
  have htr := Dynamics.hasDerivAt_setIntegral_flowOf_of_nonneg hf hforw hD hK hdens ht
  have hfn : (fun s ↦ ∫ y in TauCeti.flowOf f s '' D,
      density ψ θ y ∂TauCeti.riemannianVolume I M) =
      fun s ↦ weightedVolume (I := I) ψ θ (TauCeti.flowOf f s '' D) :=
    funext fun s ↦ (weightedVolume_def ψ θ _).symm
  rw [hfn] at htr
  refine htr.congr_deriv (congrArg (fun g ↦ ∫ y in TauCeti.flowOf f t '' D,
    g y ∂TauCeti.riemannianVolume I M) (funext fun y ↦ ?_))
  have hlie_exp : Dynamics.lieDerivScalar I f (density ψ θ) y =
      density ψ θ y * Dynamics.lieDerivScalar I f (fun z ↦ inner ℝ θ (ψ z)) y := by
    rw [hdens_eq, Dynamics.lieDerivScalar_exp (hlin.contMDiffAt.mdifferentiableAt one_ne_zero) f]
  have hlie_lin : Dynamics.lieDerivScalar I f (fun z ↦ inner ℝ θ (ψ z)) y =
      inner ℝ θ (baseLie (I := I) f ψ y) := by
    have hcomp := HasMFDerivAt.comp y
      ((innerSL ℝ θ).hasFDerivAt.hasMFDerivAt (x := ψ y))
      (hψ.contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
    exact congrArg (fun L ↦ L (f y)) hcomp.mfderiv
  rw [hlie_exp, hlie_lin, densityDiv_def, baseDiv_def]
  ring

/-- One-sided derivative within `[0, ∞)` corollary of `hasDerivAt_weightedVolume_flowOf`. -/
theorem hasDerivWithinAt_weightedVolume_flowOf [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain f)
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    (θ : EuclideanSpace ℝ (Fin p)) {D : Set M} (hD : MeasurableSet D)
    (hK : IsCompact (closure D)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ weightedVolume (I := I) ψ θ (TauCeti.flowOf f s '' D))
      (∫ y in TauCeti.flowOf f t '' D,
        densityDiv (I := I) f ψ θ y * density ψ θ y ∂TauCeti.riemannianVolume I M)
      (Set.Ici 0) t :=
  (hasDerivAt_weightedVolume_flowOf hf hforw hψ θ hD hK ht).hasDerivWithinAt

/-- **Flux-divergence form of the transport identity**: `(d/dt) μ_θ(Φ_t(D)) = ∫_{Φ_t(D)}
div_g(ρ_θ f) dV_g`. -/
theorem hasDerivAt_weightedVolume_flowOf_eq_divergence_smul [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain f)
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    (θ : EuclideanSpace ℝ (Fin p)) {D : Set M} (hD : MeasurableSet D)
    (hK : IsCompact (closure D)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun s ↦ weightedVolume (I := I) ψ θ (TauCeti.flowOf f s '' D))
      (∫ y in TauCeti.flowOf f t '' D,
        TauCeti.Manifold.divergence I (fun z ↦ density ψ θ z • f z) y
        ∂TauCeti.riemannianVolume I M) t := by
  refine (hasDerivAt_weightedVolume_flowOf hf hforw hψ θ hD hK ht).congr_deriv
    (congrArg (fun g ↦ ∫ y in TauCeti.flowOf f t '' D,
      g y ∂TauCeti.riemannianVolume I M) (funext fun y ↦ ?_))
  rw [densityDiv_eq_inv_mul_divergence_smul (I := I) θ
    (hf.contMDiffAt.mdifferentiableAt one_ne_zero)
    (hψ.contMDiffAt.mdifferentiableAt one_ne_zero),
    mul_comm, mul_inv_cancel_left₀ (density_ne_zero ψ θ y)]

end TransportIdentity

section VolumeContractionAndInvariantSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Regional weighted phase-volume contraction**: if `K` is compact and positively invariant
under `f`, and
`D_θ f(x) ≤ -λ` for all `x ∈ K`, then every measurable `D ⊆ K` satisfies
`μ_θ(Φ_t(D)) ≤ exp(-λ t) μ_θ(D)` for all `t ≥ 0`. -/
theorem weightedVolume_flowOf_le_exp_mul [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain f)
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    (θ : EuclideanSpace ℝ (Fin p)) {K : Set M} (hK : IsCompact K)
    (hinv : ∀ (t : ℝ) (x : M), 0 ≤ t → x ∈ K → TauCeti.flowOf f t x ∈ K)
    (lam : ℝ) (hdiv : ∀ x ∈ K, densityDiv (I := I) f ψ θ x ≤ -lam)
    {D : Set M} (hD : MeasurableSet D) (hDK : D ⊆ K) {t : ℝ} (ht : 0 ≤ t) :
    weightedVolume (I := I) ψ θ (TauCeti.flowOf f t '' D) ≤
      Real.exp (-lam * t) * weightedVolume (I := I) ψ θ D := by
  have hclosureD : IsCompact (closure D) :=
    hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.mpr hDK)
  let V : ℝ → ℝ := fun s ↦ weightedVolume (I := I) ψ θ (TauCeti.flowOf f s '' D)
  let V' : ℝ → ℝ := fun s ↦ ∫ y in TauCeti.flowOf f s '' D,
    densityDiv (I := I) f ψ θ y * density ψ θ y ∂TauCeti.riemannianVolume I M
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * V s
  let g' : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * (lam * V s + V' s)
  have hg_hasDeriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt g (g' s) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (lam * r)) (lam * Real.exp (lam * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul lam).exp
    have htr := hasDerivAt_weightedVolume_flowOf hf hforw hψ θ hD hclosureD hs
    refine (hexp.mul htr).congr_deriv ?_
    simp only [g']
    ring
  have hg'_nonpos : ∀ s : ℝ, 0 ≤ s → g' s ≤ 0 := by
    intro s hs
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hS_sub_K : TauCeti.flowOf f s '' D ⊆ K := by
      rintro _ ⟨x, hxD, rfl⟩
      exact hinv s x hs (hDK hxD)
    have hP_meas : MeasurableSet (TauCeti.flowOf f s '' D) := by
      let P := Dynamics.flowPartialDiffeomorph hf s univ isOpen_univ fun x _ ↦ hforw s x hs
      have hm := Dynamics.measurableSet_image_of_partialDiffeomorph P hD (Set.subset_univ _)
      rwa [Dynamics.coe_flowPartialDiffeomorph] at hm
    have hdens_cont : Continuous (density ψ θ) := continuous_density hψ.continuous θ
    have hdiv_cont : Continuous (densityDiv (I := I) f ψ θ) := continuous_densityDiv hf hψ θ
    have hint1 : IntegrableOn (fun y ↦ lam * density ψ θ y)
        (TauCeti.flowOf f s '' D) (TauCeti.riemannianVolume I M) :=
      ((continuous_const.mul hdens_cont).continuousOn.integrableOn_compact'
        hK hK.isClosed.measurableSet).mono_set hS_sub_K
    have hint2 : IntegrableOn (fun y ↦ densityDiv (I := I) f ψ θ y * density ψ θ y)
        (TauCeti.flowOf f s '' D) (TauCeti.riemannianVolume I M) :=
      ((hdiv_cont.mul hdens_cont).continuousOn.integrableOn_compact'
        hK hK.isClosed.measurableSet).mono_set hS_sub_K
    have hsum : lam * V s + V' s = ∫ y in TauCeti.flowOf f s '' D,
        (lam * density ψ θ y + densityDiv (I := I) f ψ θ y * density ψ θ y)
        ∂TauCeti.riemannianVolume I M := by
      simp only [V, V', weightedVolume_def]
      rw [← integral_const_mul, ← integral_add hint1 hint2]
    rw [hsum]
    refine setIntegral_nonpos hP_meas fun y hy ↦ ?_
    have hle : lam + densityDiv (I := I) f ψ θ y ≤ 0 := by
      linarith [hdiv y (hS_sub_K hy)]
    calc lam * density ψ θ y + densityDiv (I := I) f ψ θ y * density ψ θ y
        = (lam + densityDiv (I := I) f ψ θ y) * density ψ θ y := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (density_pos ψ θ y).le
  have hneg_mono : MonotoneOn (fun s ↦ -g s) (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) t)
      (fun s hs ↦ (hg_hasDeriv s hs.1).continuousAt.continuousWithinAt.neg)
      (fun s hs ↦ ?_) (fun s hs ↦ neg_nonneg.mpr (hg'_nonpos s (interior_subset hs).1))
    exact ((hg_hasDeriv s (interior_subset hs).1).hasDerivWithinAt.neg).mono
      (interior_subset.trans Set.Icc_subset_Ici_self)
  have hgt_le_g0 : g t ≤ g 0 :=
    neg_le_neg_iff.mp (hneg_mono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht)
  have hg0 : g 0 = weightedVolume (I := I) ψ θ D := by
    simp [g, V]
  calc weightedVolume (I := I) ψ θ (TauCeti.flowOf f t '' D)
      = Real.exp (-lam * t) * g t := by
        simp only [g, V, ← mul_assoc, ← Real.exp_add]
        ring_nf
        simp
    _ ≤ Real.exp (-lam * t) * g 0 :=
        mul_le_mul_of_nonneg_left hgt_le_g0 (Real.exp_pos _).le
    _ = Real.exp (-lam * t) * weightedVolume (I := I) ψ θ D := by rw [hg0]

/-- Admissible-set specialization of `weightedVolume_flowOf_le_exp_mul`. -/
theorem weightedVolume_flowOf_le_exp_mul_of_mem_admissibleSet
    [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain f)
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {K : Set M} (hK : IsCompact K)
    (hinv : ∀ (t : ℝ) (x : M), 0 ≤ t → x ∈ K → TauCeti.flowOf f t x ∈ K)
    {lam : ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ∈ admissibleSet (I := I) f ψ Θ K lam)
    {D : Set M} (hD : MeasurableSet D) (hDK : D ⊆ K) {t : ℝ} (ht : 0 ≤ t) :
    weightedVolume (I := I) ψ θ (TauCeti.flowOf f t '' D) ≤
      Real.exp (-lam * t) * weightedVolume (I := I) ψ θ D :=
  weightedVolume_flowOf_le_exp_mul hf hforw hψ θ hK hinv lam hθ.2 hD hDK ht

/-- **Two-sided volume comparison on compact regions**: for a nonempty compact set `K`, the
infimum `m_θ = inf_K ρ_θ` is
strictly positive and `m_θ vol_g(S) ≤ μ_θ(S) ≤ M_θ vol_g(S)` for every measurable `S ⊆ K`. -/
theorem weightedVolume_bounds_on_compact [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (θ : EuclideanSpace ℝ (Fin p)) {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    {S : Set M} (hS : MeasurableSet S) (hSK : S ⊆ K) :
    0 < sInf ((density ψ θ) '' K) ∧
      sInf ((density ψ θ) '' K) * (TauCeti.riemannianVolume I M).real S ≤
        weightedVolume (I := I) ψ θ S ∧
      weightedVolume (I := I) ψ θ S ≤
        sSup ((density ψ θ) '' K) * (TauCeti.riemannianVolume I M).real S := by
  have hcont : Continuous (density ψ θ) := continuous_density hψ θ
  have himg_comp : IsCompact ((density ψ θ) '' K) := hK.image hcont
  have himg_ne : ((density ψ θ) '' K).Nonempty := hKne.image _
  obtain ⟨x₀, hx₀K, hx₀_eq⟩ := himg_comp.sInf_mem himg_ne
  have hm_pos : 0 < sInf ((density ψ θ) '' K) := hx₀_eq ▸ density_pos ψ θ x₀
  have hS_fin : (TauCeti.riemannianVolume I M) S ≠ ⊤ :=
    ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
  have hint_m : IntegrableOn (fun _ : M ↦ sInf ((density ψ θ) '' K)) S
      (TauCeti.riemannianVolume I M) := integrableOn_const hS_fin
  have hint_M : IntegrableOn (fun _ : M ↦ sSup ((density ψ θ) '' K)) S
      (TauCeti.riemannianVolume I M) := integrableOn_const hS_fin
  have hint_ρ : IntegrableOn (density ψ θ) S (TauCeti.riemannianVolume I M) :=
    (hcont.continuousOn.integrableOn_compact' hK hK.isClosed.measurableSet).mono_set hSK
  refine ⟨hm_pos, ?_, ?_⟩
  · calc sInf ((density ψ θ) '' K) * (TauCeti.riemannianVolume I M).real S
        = ∫ _ in S, sInf ((density ψ θ) '' K) ∂TauCeti.riemannianVolume I M := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, density ψ θ x ∂TauCeti.riemannianVolume I M :=
          setIntegral_mono_on hint_m hint_ρ hS fun x hx ↦
            csInf_le himg_comp.bddBelow ⟨x, hSK hx, rfl⟩
      _ = weightedVolume (I := I) ψ θ S := (weightedVolume_def ψ θ S).symm
  · calc weightedVolume (I := I) ψ θ S
        = ∫ x in S, density ψ θ x ∂TauCeti.riemannianVolume I M := weightedVolume_def ψ θ S
      _ ≤ ∫ _ in S, sSup ((density ψ θ) '' K) ∂TauCeti.riemannianVolume I M :=
          setIntegral_mono_on hint_ρ hint_M hS fun x hx ↦
            le_csSup himg_comp.bddAbove ⟨x, hSK hx, rfl⟩
      _ = sSup ((density ψ θ) '' K) * (TauCeti.riemannianVolume I M).real S := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Equivalence of null sets**: the density-weighted measure `μ_θ` and
the Riemannian volume `vol_g` have the exact same null sets. -/
theorem weightedMeasure_eq_zero_iff_riemannianVolume_eq_zero [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (θ : EuclideanSpace ℝ (Fin p)) (S : Set M) :
    weightedMeasure (I := I) ψ θ S = 0 ↔ TauCeti.riemannianVolume I M S = 0 := by
  have hmeas : Measurable (fun x : M ↦ ENNReal.ofReal (density ψ θ x)) :=
    ENNReal.measurable_ofReal.comp (continuous_density hψ θ).measurable
  have hsupp : {x : M | ENNReal.ofReal (density ψ θ x) ≠ 0} = Set.univ := by
    ext x
    simp [ENNReal.ofReal_eq_zero, not_le, density_pos ψ θ x]
  rw [weightedMeasure_def, withDensity_apply_eq_zero hmeas, hsupp, Set.univ_inter]

/-- **Vanishing of compact Jordan-measurable invariant sets**: if `O` is open, `D_θ f ≤ 0` on
`O`, and `{x ∈ O | D_θ f(x) < 0}` is
dense in `O`, then every compact Jordan-measurable `A ⊆ O` invariant under `Φ_t` (`t ≥ 0`) has
`μ_θ(A) = 0` and `vol_g(A) = 0`. -/
theorem weightedVolume_eq_zero_of_isJordanMeasurable_invariant
    [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain f)
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    (θ : EuclideanSpace ℝ (Fin p)) {O : Set M} (hO : IsOpen O)
    (hdiv_nonpos : ∀ x ∈ O, densityDiv (I := I) f ψ θ x ≤ 0)
    (hdense : O ⊆ closure {x ∈ O | densityDiv (I := I) f ψ θ x < 0})
    {A : Set M} (hAO : A ⊆ O) (hA_jordan : IsJordanMeasurable I M A)
    (hA_inv : ∀ t : ℝ, 0 ≤ t → TauCeti.flowOf f t '' A = A) :
    weightedVolume (I := I) ψ θ A = 0 ∧
      (TauCeti.riemannianVolume I M).real A = 0 ∧
      TauCeti.riemannianVolume I M A = 0 := by
  have _ := hO
  obtain ⟨hA_comp, hA_front⟩ := (isJordanMeasurable_iff I M A).mp hA_jordan
  have hA_closed : IsClosed A := hA_comp.isClosed
  have hA_meas : MeasurableSet A := hA_closed.measurableSet
  have hA_closure : IsCompact (closure A) := by rwa [hA_closed.closure_eq]
  suffices hvol_zero : TauCeti.riemannianVolume I M A = 0 by
    refine ⟨?_, ?_, hvol_zero⟩
    · rw [weightedVolume_def, Measure.restrict_eq_zero.mpr hvol_zero, integral_zero_measure]
    · rw [Measure.real, hvol_zero, ENNReal.toReal_zero]
  by_contra hvol_ne
  have hint_ne : (interior A).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hint_empty
    have hfront_eq : frontier A = A := by
      rw [frontier, hA_closed.closure_eq, hint_empty, Set.sdiff_empty]
    exact hvol_ne (hfront_eq ▸ hA_front)
  have hint_integral_zero :
      (∫ y in A, densityDiv (I := I) f ψ θ y * density ψ θ y
        ∂TauCeti.riemannianVolume I M) = 0 := by
    have hd1 :=
      (hasDerivAt_weightedVolume_flowOf hf hforw hψ θ hA_meas hA_closure le_rfl).hasDerivWithinAt
        (s := Set.Ici (0 : ℝ))
    have heq_on : Set.EqOn
        (fun s ↦ weightedVolume (I := I) ψ θ (TauCeti.flowOf f s '' A))
        (fun _ : ℝ ↦ weightedVolume (I := I) ψ θ A) (Set.Ici 0) :=
      fun s hs ↦ by dsimp only; rw [hA_inv s hs]
    have hd2 : HasDerivWithinAt
        (fun s ↦ weightedVolume (I := I) ψ θ (TauCeti.flowOf f s '' A)) 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ))
        (weightedVolume (I := I) ψ θ A)).congr heq_on (heq_on le_rfl)
    have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd1 hd2
    simpa [TauCeti.flowOf_zero] using huniq
  let g : M → ℝ := fun y ↦ -(densityDiv (I := I) f ψ θ y * density ψ θ y)
  have hg_cont : Continuous g :=
    ((continuous_densityDiv hf hψ θ).mul (continuous_density hψ.continuous θ)).neg
  have hg_int : IntegrableOn g A (TauCeti.riemannianVolume I M) :=
    hg_cont.continuousOn.integrableOn_compact' hA_comp hA_meas
  have hg_nonneg_ae : 0 ≤ᵐ[(TauCeti.riemannianVolume I M).restrict A] g := by
    filter_upwards [ae_restrict_mem hA_meas] with y hy
    have hle : densityDiv (I := I) f ψ θ y ≤ 0 := hdiv_nonpos y (hAO hy)
    have hpos : 0 ≤ density ψ θ y := (density_pos ψ θ y).le
    simp only [g, Pi.zero_apply, Left.nonneg_neg_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hle hpos
  have hg_int_zero : (∫ y in A, g y ∂TauCeti.riemannianVolume I M) = 0 := by
    simp only [g, integral_neg, hint_integral_zero, neg_zero]
  have hg_ae_zero : g =ᵐ[(TauCeti.riemannianVolume I M).restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg_ae hg_int).mp hg_int_zero
  have hg_ae_int : g =ᵐ[(TauCeti.riemannianVolume I M).restrict (interior A)] 0 :=
    hg_ae_zero.filter_mono (ae_mono (Measure.restrict_mono interior_subset le_rfl))
  have hdiv_int_zero : ∀ y ∈ interior A, densityDiv (I := I) f ψ θ y = 0 := by
    intro y hy
    have hgy : g y = 0 := by
      by_contra hne
      let U := interior A ∩ {z : M | g z ≠ 0}
      have hU_open : IsOpen U :=
        isOpen_interior.inter (isOpen_ne_fun hg_cont continuous_const)
      have hU_pos : 0 < TauCeti.riemannianVolume I M U :=
        riemannianVolume_pos_of_isOpen_nonempty hU_open ⟨y, hy, hne⟩
      have hU_null : TauCeti.riemannianVolume I M U = 0 := by
        have hnull_set :
            ((TauCeti.riemannianVolume I M).restrict (interior A)) {z : M | g z ≠ 0} = 0 :=
          ae_iff.mp hg_ae_int
        rw [Measure.restrict_apply (isOpen_ne_fun hg_cont continuous_const).measurableSet,
          inter_comm] at hnull_set
        exact hnull_set
      exact hU_pos.ne' hU_null
    have hmul : densityDiv (I := I) f ψ θ y * density ψ θ y = 0 := neg_eq_zero.mp hgy
    exact (mul_eq_zero.mp hmul).resolve_right (density_ne_zero ψ θ y)
  obtain ⟨y₀, hy₀⟩ := hint_ne
  have hy₀_clos : y₀ ∈ closure {x ∈ O | densityDiv (I := I) f ψ θ x < 0} :=
    hdense (hAO (interior_subset hy₀))
  obtain ⟨z, hz_int, hz_O, hz_neg⟩ :=
    mem_closure_iff_nhds.mp hy₀_clos (interior A) (isOpen_interior.mem_nhds hy₀)
  exact lt_irrefl 0 (hdiv_int_zero z hz_int ▸ hz_neg)

end VolumeContractionAndInvariantSets

end Papers.arxiv_2610_06066
