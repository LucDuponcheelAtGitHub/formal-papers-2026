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
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Papers.arxiv_2610_06066.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Density Conditioning, Discrete-Time Systems, Distance Moments, and Conformal Metrics

Formalization of Remark 3, Section 5, Section 6, and Section 7 of Igor B. Furtat,
*Convex Density Design for Regional Phase-Volume Contraction of Nonlinear Systems*
(`arXiv:2610.06066v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_06066.conditioning_ratio_eq_exp_oscillation` and
  `Papers.arxiv_2610_06066.conditioning_ratio_le_iff_mem_conditioningRestrictedSet`:
  equivalence between the density conditioning ratio `max_K ρ_θ / min_K ρ_θ ≤ κ` and the
  logarithmic oscillation constraint `θ ∈ Θ_κ`.
* `Papers.arxiv_2610_06066.weightedVolume_image_of_partialDiffeomorph`,
  `Papers.arxiv_2610_06066.weightedVolume_iterate_le_exp_mul`,
  `Papers.arxiv_2610_06066.concaveOn_discreteContractionMargin`,
  `Papers.arxiv_2610_06066.lipschitz_discreteContractionMargin`, and
  `Papers.arxiv_2610_06066.exists_isMaxOn_discreteContractionMargin`: change of variables,
  exponential weighted-volume contraction under iteration, concavity, Lipschitz continuity, and
  constrained optimum attainment for discrete-time partial diffeomorphisms.
* `Papers.arxiv_2610_06066.weightedVolume_iInter_iterate_eq_zero`,
  `Papers.arxiv_2610_06066.riemannianVolume_iInter_iterate_eq_zero`, and
  `Papers.arxiv_2610_06066.image_iInter_iterate_eq`: zero weighted and Riemannian volume and
  set invariance of the global attractor `A_∞ = ⋂_{k ≥ 0} P^k(B)`.
* `Papers.arxiv_2610_06066.distanceMoment_flowOf_le_exp_mul` and
  `Papers.arxiv_2610_06066.infDist_flowOf_le_exp_mul`: exponential decay of distance-weighted
  moments and pointwise exponential attraction near invariant sets.
* `Papers.arxiv_2610_06066.riemannianVolume_conformalMetric` and
  `Papers.arxiv_2610_06066.divergence_conformalMetric`: conformal Riemannian volume density
  `dV_{g̃_θ} = ρ_θ dV_g` and conformal divergence identity `div_{g̃_θ} f = D_θ f`.

## Source correspondence

* `SCL_density_design_SCL_ready_v2_arxiv.tex` (`arXiv:2610.06066v1`):
  - Remark 3: Eq. (16).
  - Section 5: Theorem 3, Corollary 2.
  - Section 6: Theorem 4.
  - Section 7: Proposition 6.

## Formalization Notes

`distanceMoment_flowOf_le_exp_mul` (Theorem 4) uses `C^1` regularity for the basis `ψ` and
`sqDistToSet N` on `U` on a `C^2` manifold without requiring `SigmaCompactSpace M` or `C^∞`
manifold structure.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2610_06066

section Helpers

private lemma continuous_density {M : Type*} [TopologicalSpace M] {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (θ : EuclideanSpace ℝ (Fin p)) : Continuous (density ψ θ) := by
  have heq : density ψ θ = fun x ↦ Real.exp (inner ℝ θ (ψ x)) := funext (density_def ψ θ)
  rw [heq]; exact Real.continuous_exp.comp (continuous_const.inner hψ)

private lemma contMDiff_density {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {p : ℕ} {n : WithTop ℕ∞} {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) n ψ)
    (θ : EuclideanSpace ℝ (Fin p)) : ContMDiff I 𝓘(ℝ) n (density ψ θ) := by
  have heq : density ψ θ = fun x ↦ Real.exp (inner ℝ θ (ψ x)) := funext (density_def ψ θ)
  rw [heq]
  exact (Real.contDiff_exp.contMDiff.of_le le_top).comp
    (((innerSL ℝ θ).contDiff.contMDiff.of_le le_top).comp hψ)

private lemma lieDerivScalar_density {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {p : ℕ} (f : (x : M) → TangentSpace I x)
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    (θ : EuclideanSpace ℝ (Fin p)) (x : M) :
    Dynamics.lieDerivScalar I f (density ψ θ) x =
      density ψ θ x * inner ℝ θ (baseLie (I := I) f ψ x) := by
  have heq : density ψ θ = fun z ↦ Real.exp (inner ℝ θ (ψ z)) := funext (density_def ψ θ)
  have hψ_md := (hψ x).mdifferentiableAt one_ne_zero
  have hlin_md : MDiffAt (fun z ↦ inner ℝ θ (ψ z)) x :=
    ((innerSL ℝ θ).differentiableAt.mdifferentiableAt).comp x hψ_md
  rw [heq, Dynamics.lieDerivScalar_exp hlin_md f, Dynamics.lieDerivScalar_def]
  have hcomp := HasMFDerivAt.comp x
    ((innerSL ℝ θ).hasFDerivAt.hasMFDerivAt (x := ψ x)) hψ_md.hasMFDerivAt
  congr 1
  exact (congrArg (fun L ↦ L (f x)) hcomp.mfderiv).trans rfl

private lemma le_exp_mul_of_hasDerivAt_le {φ φ' : ℝ → ℝ} {r t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt φ (φ' s) s)
    (hle : ∀ s ∈ Set.Icc (0 : ℝ) t, φ' s ≤ r * φ s) :
    φ t ≤ Real.exp (r * t) * φ 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-r * s) * φ s
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (Real.exp (-r * s) * (-r * φ s + φ' s)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (Real.exp (-r * s) * (-r)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (-r)).exp
    refine (hexp.mul (hderiv s hs)).congr_deriv ?_; ring
  have hg_anti : AntitoneOn g (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hg_deriv s (interior_subset hs)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [hle s (interior_subset hs)])
  have hg_le := hg_anti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hg_le
  calc φ t = Real.exp (r * t) * (Real.exp (-r * t) * φ t) := by
        rw [← mul_assoc, ← Real.exp_add, show r * t + -r * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (r * t) * φ 0 := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos _).le

private lemma iterate_image_subset {M : Type*} {S : Set M} (P : M → M) (hS : P '' S ⊆ S) (k : ℕ) :
    P^[k] '' S ⊆ S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Set.image_comp]; exact (Set.image_mono ih).trans hS

private lemma measurableSet_iterate_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    (P : PartialDiffeomorph I I M M 1) {K D : Set M}
    (hKP : K ⊆ P.source) (hK_inv : P '' K ⊆ K)
    (hD : MeasurableSet D) (hDK : D ⊆ K) (k : ℕ) :
    MeasurableSet (P^[k] '' D) := by
  induction k with
  | zero => simpa using hD
  | succ k ih =>
    rw [Function.iterate_succ', Set.image_comp]
    exact Dynamics.measurableSet_image_of_partialDiffeomorph P ih
      (((Set.image_mono hDK).trans (iterate_image_subset P hK_inv k)).trans hKP)

end Helpers

section ConditioningRatio

variable {M : Type*} [TopologicalSpace M] {p : ℕ}

/-- On a nonempty compact set `K`, the ratio of maximum to minimum density equals
`exp(osc_K(⟪θ, ψ(·)⟫))`. -/
theorem conditioning_ratio_eq_exp_oscillation
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p))
    {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hψ : ContinuousOn ψ K) :
    sSup ((density ψ θ) '' K) / sInf ((density ψ θ) '' K) =
      Real.exp (oscillation K (fun x ↦ inner ℝ θ (ψ x))) := by
  let h : M → ℝ := fun x ↦ inner ℝ θ (ψ x)
  have hh_cont : ContinuousOn h K := continuousOn_const.inner hψ
  have hh_comp : IsCompact (h '' K) := hK_comp.image_of_continuousOn hh_cont
  have hdens_cont : ContinuousOn (density ψ θ) K := by
    have heq : density ψ θ = fun x ↦ Real.exp (h x) := funext (density_def ψ θ)
    rw [heq]; exact Real.continuous_exp.comp_continuousOn hh_cont
  obtain ⟨x_max, hx_max, hmax_eq⟩ := hh_comp.sSup_mem (hK_ne.image h)
  obtain ⟨x_min, hx_min, hmin_eq⟩ := hh_comp.sInf_mem (hK_ne.image h)
  have hsup_dens : sSup ((density ψ θ) '' K) = Real.exp (h x_max) :=
    le_antisymm (csSup_le (hK_ne.image _) (by
        rintro _ ⟨x, hx, rfl⟩
        rw [density_def]
        exact Real.exp_le_exp.mpr (hmax_eq ▸ le_csSup hh_comp.bddAbove ⟨x, hx, rfl⟩)))
      (le_csSup (hK_comp.image_of_continuousOn hdens_cont).bddAbove
        ⟨x_max, hx_max, density_def ψ θ x_max⟩)
  have hinf_dens : sInf ((density ψ θ) '' K) = Real.exp (h x_min) :=
    le_antisymm (csInf_le (hK_comp.image_of_continuousOn hdens_cont).bddBelow
        ⟨x_min, hx_min, density_def ψ θ x_min⟩)
      (le_csInf (hK_ne.image _) (by
        rintro _ ⟨x, hx, rfl⟩
        rw [density_def]
        exact Real.exp_le_exp.mpr (hmin_eq ▸ csInf_le hh_comp.bddBelow ⟨x, hx, rfl⟩)))
  rw [hsup_dens, hinf_dens, ← Real.exp_sub, oscillation_def, ← hmax_eq, ← hmin_eq]

/-- For `θ ∈ Θ` and `κ ≥ 1`, the conditioning ratio bound `max_K ρ_θ / min_K ρ_θ ≤ κ` is
equivalent to membership `θ ∈ Θ_κ`. -/
theorem conditioning_ratio_le_iff_mem_conditioningRestrictedSet
    (ψ : M → EuclideanSpace ℝ (Fin p)) {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hψ : ContinuousOn ψ K)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ Θ) {kappa : ℝ} (hkappa : 1 ≤ kappa) :
    sSup ((density ψ θ) '' K) / sInf ((density ψ θ) '' K) ≤ kappa ↔
      θ ∈ conditioningRestrictedSet ψ Θ K kappa := by
  rw [conditioning_ratio_eq_exp_oscillation ψ θ hK_ne hK_comp hψ,
    ← Real.le_log_iff_exp_le (by linarith)]
  exact ⟨fun h ↦ ⟨hθ, h⟩, fun h ↦ h.2⟩

end ConditioningRatio

section DiscreteSystems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Change-of-variables formula: for a $C^1$ partial diffeomorphism `P`
and measurable `D ⊆ P.source`, `μ_θ(P(D)) = ∫_D J_θ P(x) ρ_θ(x) dV_g(x)`. -/
theorem weightedVolume_image_of_partialDiffeomorph
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Measurable ψ)
    (θ : EuclideanSpace ℝ (Fin p)) (P : PartialDiffeomorph I I M M 1)
    {D : Set M} (hD : MeasurableSet D) (hDP : D ⊆ P.source) :
    weightedVolume (I := I) ψ θ (P '' D) =
      ∫ x in D, weightedDiscreteJacobian (I := I) ψ θ P x * density ψ θ x
        ∂TauCeti.riemannianVolume I M := by
  have hdens_meas : Measurable (density ψ θ) := by
    have heq : density ψ θ = fun x ↦ Real.exp (inner ℝ θ (ψ x)) := funext (density_def ψ θ)
    rw [heq]
    exact Real.continuous_exp.measurable.comp
      (continuous_inner.measurable.comp (measurable_const.prodMk hψ))
  rw [weightedVolume_def,
    Dynamics.setIntegral_riemannianVolume_image_of_partialDiffeomorph P hD hDP hdens_meas]
  refine setIntegral_congr_fun hD fun x _ ↦ ?_
  have hJ : discreteJacobian (I := I) P x = Dynamics.riemannianDiffJacobian I P x := rfl
  rw [weightedDiscreteJacobian_def, hJ, mul_assoc, div_mul_cancel₀ _ (density_ne_zero ψ θ x)]

/-- Exponential contraction of density-weighted volume under discrete iteration
(Theorem 3, Eq. (26)). -/
theorem weightedVolume_iterate_le_exp_mul
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (θ : EuclideanSpace ℝ (Fin p)) (P : PartialDiffeomorph I I M M 1)
    {K : Set M} (hK_comp : IsCompact K) (hKP : K ⊆ P.source) (hK_inv : P '' K ⊆ K)
    (γ : ℝ) (hlog : ∀ x ∈ K, logWeightedJacobian (I := I) ψ θ P x ≤ -γ)
    {D : Set M} (hD : MeasurableSet D) (hDK : D ⊆ K) (k : ℕ) :
    weightedVolume (I := I) ψ θ (P^[k] '' D) ≤
      Real.exp (-(k : ℝ) * γ) * weightedVolume (I := I) ψ θ D := by
  have hdens_cont := continuous_density hψ θ
  have hJ_cont := (Dynamics.continuousOn_riemannianDiffJacobian (I := I)
    P.open_source P.contMDiffOn_toFun).mono hKP
  have hwJ_cont : ContinuousOn
      (fun x ↦ weightedDiscreteJacobian (I := I) ψ θ P x * density ψ θ x) K := by
    have heq : EqOn (fun x ↦ weightedDiscreteJacobian (I := I) ψ θ P x * density ψ θ x)
        (fun x ↦ discreteJacobian (I := I) P x * density ψ θ (P x)) K := by
      intro x _
      dsimp only
      rw [weightedDiscreteJacobian_def, mul_assoc, div_mul_cancel₀ _ (density_ne_zero ψ θ x)]
    exact (hJ_cont.mul (hdens_cont.comp_continuousOn
      (P.contMDiffOn_toFun.continuousOn.mono hKP))).congr heq
  induction k with
  | zero => simp
  | succ k ih =>
    set Dk := P^[k] '' D
    have hDk_meas := measurableSet_iterate_image P hKP hK_inv hD hDK k
    have hDk_sub_K : Dk ⊆ K := (Set.image_mono hDK).trans (iterate_image_subset P hK_inv k)
    have hDk_fin : (TauCeti.riemannianVolume I M) Dk ≠ ⊤ :=
      ((measure_mono hDk_sub_K).trans_lt hK_comp.measure_lt_top).ne
    have hstep : weightedVolume (I := I) ψ θ (P '' Dk) ≤
        Real.exp (-γ) * weightedVolume (I := I) ψ θ Dk := by
      rw [weightedVolume_image_of_partialDiffeomorph hψ.measurable θ P hDk_meas
        (hDk_sub_K.trans hKP), weightedVolume_def, ← integral_const_mul]
      refine setIntegral_mono_on
        (hwJ_cont.integrableOn_of_subset_isCompact hK_comp hDk_meas hDk_sub_K hDk_fin)
        ((hdens_cont.const_mul (Real.exp (-γ))).continuousOn.integrableOn_of_subset_isCompact
          hK_comp hDk_meas hDk_sub_K hDk_fin) hDk_meas fun x hx ↦ ?_
      have hxK : x ∈ K := hDk_sub_K hx
      have hJ_pos := Dynamics.riemannianDiffJacobian_pos_of_partialDiffeomorph P (hKP hxK)
      have hwJ_pos : 0 < weightedDiscreteJacobian (I := I) ψ θ P x := by
        rw [weightedDiscreteJacobian_def]
        exact mul_pos hJ_pos (div_pos (density_pos ψ θ (P x)) (density_pos ψ θ x))
      have hwJ_le : weightedDiscreteJacobian (I := I) ψ θ P x ≤ Real.exp (-γ) := by
        rw [← Real.exp_log hwJ_pos, ← logWeightedJacobian_def]
        exact Real.exp_le_exp.mpr (hlog x hxK)
      exact mul_le_mul_of_nonneg_right hwJ_le (density_pos ψ θ x).le
    rw [Function.iterate_succ', Set.image_comp]
    calc weightedVolume (I := I) ψ θ (P '' Dk)
        ≤ Real.exp (-γ) * weightedVolume (I := I) ψ θ Dk := hstep
      _ ≤ Real.exp (-γ) * (Real.exp (-(k : ℝ) * γ) * weightedVolume (I := I) ψ θ D) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (-((k + 1 : ℕ) : ℝ) * γ) * weightedVolume (I := I) ψ θ D := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

private lemma continuousOn_logWeightedJacobian {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (P : PartialDiffeomorph I I M M 1) {K : Set M} (hKP : K ⊆ P.source)
    (θ : EuclideanSpace ℝ (Fin p)) :
    ContinuousOn (logWeightedJacobian (I := I) ψ θ P) K := by
  have heq : EqOn (logWeightedJacobian (I := I) ψ θ P)
      (fun x ↦ Real.log (discreteJacobian (I := I) P x) + inner ℝ θ (ψ (P x) - ψ x)) K :=
    fun x hx ↦ logWeightedJacobian_eq ψ θ
      (Dynamics.riemannianDiffJacobian_pos_of_partialDiffeomorph P (hKP hx))
  have hJ_cont := (Dynamics.continuousOn_riemannianDiffJacobian (I := I)
    P.open_source P.contMDiffOn_toFun).mono hKP
  have hlogJ := hJ_cont.log fun x hx ↦
    (Dynamics.riemannianDiffJacobian_pos_of_partialDiffeomorph P (hKP hx)).ne'
  have hdiff_ψ :=
    (hψ.comp_continuousOn (P.contMDiffOn_toFun.continuousOn.mono hKP)).sub hψ.continuousOn
  exact (hlogJ.add (continuousOn_const.inner hdiff_ψ)).congr heq

/-- Concavity of the discrete-time contraction margin `q_K^P(θ)` on `ℝ^p`. -/
theorem concaveOn_discreteContractionMargin {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (P : PartialDiffeomorph I I M M 1) {K : Set M}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hKP : K ⊆ P.source) :
    ConcaveOn ℝ Set.univ (discreteContractionMargin (I := I) ψ P K) := by
  have hconv : ConvexOn ℝ Set.univ
      (Optimization.supEnvelope K (fun x θ' ↦ logWeightedJacobian (I := I) ψ θ' P x)) := by
    refine Optimization.convexOn_supEnvelope convex_univ hK_ne hK_comp (fun x hx ↦ ?_)
      (fun θ _ ↦ continuousOn_logWeightedJacobian hψ P hKP θ)
    have hJ_pos := Dynamics.riemannianDiffJacobian_pos_of_partialDiffeomorph P (hKP hx)
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b _ _ hab ↦ ?_⟩
    dsimp only
    rw [logWeightedJacobian_eq ψ _ hJ_pos, logWeightedJacobian_eq ψ θ₁ hJ_pos,
      logWeightedJacobian_eq ψ θ₂ hJ_pos, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    simp only [smul_eq_mul]
    calc Real.log (discreteJacobian (I := I) P x) +
            (a * inner ℝ θ₁ (ψ (P x) - ψ x) + b * inner ℝ θ₂ (ψ (P x) - ψ x))
        = (a + b) * Real.log (discreteJacobian (I := I) P x) +
            a * inner ℝ θ₁ (ψ (P x) - ψ x) + b * inner ℝ θ₂ (ψ (P x) - ψ x) := by
          rw [hab, one_mul]; ring
      _ ≤ a * (Real.log (discreteJacobian (I := I) P x) + inner ℝ θ₁ (ψ (P x) - ψ x)) +
            b * (Real.log (discreteJacobian (I := I) P x) + inner ℝ θ₂ (ψ (P x) - ψ x)) := by
          linarith
  have heq : discreteContractionMargin (I := I) ψ P K =
      fun θ ↦ -Optimization.supEnvelope K
        (fun x θ' ↦ logWeightedJacobian (I := I) ψ θ' P x) θ := by
    ext θ; rw [discreteContractionMargin_def, Optimization.supEnvelope_def]
    refine le_antisymm ?_ ?_
    · rw [le_neg]; refine csSup_le (hK_ne.image _) ?_; rintro _ ⟨x, hx, rfl⟩; rw [le_neg]
      exact csInf_le (hK_comp.image_of_continuousOn
        (continuousOn_logWeightedJacobian hψ P hKP θ).neg).bddBelow ⟨x, hx, rfl⟩
    · refine le_csInf (hK_ne.image _) ?_; rintro _ ⟨x, hx, rfl⟩; rw [neg_le_neg_iff]
      exact le_csSup (hK_comp.image_of_continuousOn
        (continuousOn_logWeightedJacobian hψ P hKP θ)).bddAbove ⟨x, hx, rfl⟩
  rw [heq]; exact hconv.neg

/-- Global Lipschitz continuity of the discrete-time contraction margin `q_K^P`. -/
theorem lipschitz_discreteContractionMargin {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (P : PartialDiffeomorph I I M M 1) {K : Set M}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hKP : K ⊆ P.source)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) :
    |discreteContractionMargin (I := I) ψ P K θ₁ -
        discreteContractionMargin (I := I) ψ P K θ₂| ≤
      sSup ((fun x ↦ ‖ψ (P x) - ψ x‖) '' K) * ‖θ₁ - θ₂‖ := by
  set BK := sSup ((fun x ↦ ‖ψ (P x) - ψ x‖) '' K)
  have hB_bdd : BddAbove ((fun x ↦ ‖ψ (P x) - ψ x‖) '' K) :=
    (hK_comp.image_of_continuousOn
      ((hψ.comp_continuousOn (P.contMDiffOn_toFun.continuousOn.mono hKP)).sub
        hψ.continuousOn).norm).bddAbove
  have hone (u₁ u₂ : EuclideanSpace ℝ (Fin p)) :
      discreteContractionMargin (I := I) ψ P K u₂ -
        discreteContractionMargin (I := I) ψ P K u₁ ≤ BK * ‖u₁ - u₂‖ := by
    have hle : discreteContractionMargin (I := I) ψ P K u₂ - BK * ‖u₁ - u₂‖ ≤
        discreteContractionMargin (I := I) ψ P K u₁ := by
      rw [discreteContractionMargin_def, discreteContractionMargin_def]
      refine le_csInf (hK_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hbx : ‖ψ (P x) - ψ x‖ ≤ BK := le_csSup hB_bdd ⟨x, hx, rfl⟩
      have hJ_pos := Dynamics.riemannianDiffJacobian_pos_of_partialDiffeomorph P (hKP hx)
      have hdiff : -logWeightedJacobian (I := I) ψ u₂ P x -
          (-logWeightedJacobian (I := I) ψ u₁ P x) ≤ BK * ‖u₁ - u₂‖ := by
        rw [logWeightedJacobian_eq ψ u₂ hJ_pos, logWeightedJacobian_eq ψ u₁ hJ_pos]
        have hid : -(Real.log (discreteJacobian (I := I) P x) + inner ℝ u₂ (ψ (P x) - ψ x)) -
            -(Real.log (discreteJacobian (I := I) P x) + inner ℝ u₁ (ψ (P x) - ψ x)) =
            inner ℝ (u₁ - u₂) (ψ (P x) - ψ x) := by rw [inner_sub_left]; ring
        rw [hid]
        calc inner ℝ (u₁ - u₂) (ψ (P x) - ψ x)
            ≤ ‖u₁ - u₂‖ * ‖ψ (P x) - ψ x‖ := real_inner_le_norm _ _
          _ ≤ ‖u₁ - u₂‖ * BK := mul_le_mul_of_nonneg_left hbx (norm_nonneg _)
          _ = BK * ‖u₁ - u₂‖ := mul_comm _ _
      have hq₂ : sInf ((fun x ↦ -logWeightedJacobian (I := I) ψ u₂ P x) '' K) ≤
          -logWeightedJacobian (I := I) ψ u₂ P x :=
        csInf_le (hK_comp.image_of_continuousOn
          (continuousOn_logWeightedJacobian hψ P hKP u₂).neg).bddBelow ⟨x, hx, rfl⟩
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith [hone θ₁ θ₂], by simpa [norm_sub_rev] using hone θ₂ θ₁⟩

/-- Attainment of the constrained optimal discrete contraction margin over any nonempty compact
set `Θ`. -/
theorem exists_isMaxOn_discreteContractionMargin {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (P : PartialDiffeomorph I I M M 1) {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hKP : K ⊆ P.source)
    (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ) :
    ∃ θstar ∈ Θ, IsMaxOn (discreteContractionMargin (I := I) ψ P K) Θ θstar := by
  have hcont : Continuous (discreteContractionMargin (I := I) ψ P K) := by
    set BK := sSup ((fun x ↦ ‖ψ (P x) - ψ x‖) '' K)
    have hB_bdd : BddAbove ((fun x ↦ ‖ψ (P x) - ψ x‖) '' K) :=
      (hK_comp.image_of_continuousOn
        ((hψ.comp_continuousOn (P.contMDiffOn_toFun.continuousOn.mono hKP)).sub
          hψ.continuousOn).norm).bddAbove
    have hBK_nonneg : 0 ≤ BK := by
      obtain ⟨x₀, hx₀⟩ := hK_ne
      exact (norm_nonneg _).trans (le_csSup hB_bdd ⟨x₀, hx₀, rfl⟩)
    refine Metric.continuous_iff.mpr fun θ ε hε ↦
      ⟨ε / (BK + 1), div_pos hε (by positivity), fun θ' hdist ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
    calc |discreteContractionMargin (I := I) ψ P K θ' -
            discreteContractionMargin (I := I) ψ P K θ|
        ≤ BK * ‖θ' - θ‖ := lipschitz_discreteContractionMargin hψ P hK_ne hK_comp hKP θ' θ
      _ ≤ (BK + 1) * ‖θ' - θ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (BK + 1) * (ε / (BK + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact hΘ_comp.exists_isMaxOn hΘ_ne hcont.continuousOn

private lemma weightedMeasure_iInter_iterate_eq_zero
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (θ : EuclideanSpace ℝ (Fin p)) (P : PartialDiffeomorph I I M M 1)
    {K B : Set M} (hK_comp : IsCompact K) (hKP : K ⊆ P.source) (hK_inv : P '' K ⊆ K)
    (hB_meas : MeasurableSet B) (hBK : B ⊆ K) (hB_inv : P '' B ⊆ B)
    {γ : ℝ} (hγ : 0 < γ) (hlog : ∀ x ∈ K, logWeightedJacobian (I := I) ψ θ P x ≤ -γ) :
    weightedMeasure (I := I) ψ θ (⋂ k : ℕ, P^[k] '' B) = 0 := by
  let S : ℕ → Set M := fun k ↦ P^[k] '' B
  have hS_meas := measurableSet_iterate_image P hKP hK_inv hB_meas hBK
  have hS_sub_K : ∀ k, S k ⊆ K :=
    fun k ↦ (Set.image_mono hBK).trans (iterate_image_subset P hK_inv k)
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun k ↦ by
    change P^[k + 1] '' B ⊆ P^[k] '' B
    rw [Function.iterate_succ, Set.image_comp]; exact Set.image_mono (f := P^[k]) hB_inv
  have hμ_eq (k : ℕ) :
      ENNReal.ofReal (weightedVolume (I := I) ψ θ (S k)) = weightedMeasure (I := I) ψ θ (S k) := by
    have hSk_fin : (TauCeti.riemannianVolume I M) (S k) ≠ ⊤ :=
      ((measure_mono (hS_sub_K k)).trans_lt hK_comp.measure_lt_top).ne
    have hint := (continuous_density hψ θ).continuousOn.integrableOn_of_subset_isCompact
      hK_comp (hS_meas k) (hS_sub_K k) hSk_fin
    rw [weightedMeasure_def, withDensity_apply _ (hS_meas k), weightedVolume_def,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (density_pos ψ θ x).le)]
  have htend_μ := tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti
    ⟨0, by rw [← hμ_eq 0]; exact ENNReal.ofReal_ne_top⟩
  have htend_vol : Tendsto (fun k ↦ weightedVolume (I := I) ψ θ (S k)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) * γ) * weightedVolume (I := I) ψ θ B)
        atTop (𝓝 0) := by
      have hexp := Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hγ))
      simpa [neg_mul] using hexp.mul_const (weightedVolume (I := I) ψ θ B)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k ↦ integral_nonneg fun x ↦ (density_pos ψ θ x).le)
      (fun k ↦ weightedVolume_iterate_le_exp_mul hψ θ P hK_comp hKP hK_inv γ hlog hB_meas hBK k)
  have htend_μ_zero : Tendsto (fun k ↦ weightedMeasure (I := I) ψ θ (S k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hμ_eq, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_vol
  exact tendsto_nhds_unique htend_μ htend_μ_zero

/-- Zero weighted volume of the global attractor `A_∞ = ⋂_{k ≥ 0} P^k(B)`
(Corollary 2). -/
theorem weightedVolume_iInter_iterate_eq_zero
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (θ : EuclideanSpace ℝ (Fin p)) (P : PartialDiffeomorph I I M M 1)
    {K B : Set M} (hK_comp : IsCompact K) (hKP : K ⊆ P.source) (hK_inv : P '' K ⊆ K)
    (hB_meas : MeasurableSet B) (hBK : B ⊆ K) (hB_inv : P '' B ⊆ B)
    {γ : ℝ} (hγ : 0 < γ) (hlog : ∀ x ∈ K, logWeightedJacobian (I := I) ψ θ P x ≤ -γ) :
    weightedVolume (I := I) ψ θ (⋂ k : ℕ, P^[k] '' B) = 0 := by
  have hμ0 := weightedMeasure_iInter_iterate_eq_zero hψ θ P hK_comp hKP hK_inv
    hB_meas hBK hB_inv hγ hlog
  have hA_meas := MeasurableSet.iInter (measurableSet_iterate_image P hKP hK_inv hB_meas hBK)
  have hA_sub_K : (⋂ k : ℕ, P^[k] '' B) ⊆ K := (iInter_subset _ 0).trans (by simpa using hBK)
  have hA_fin : (TauCeti.riemannianVolume I M) (⋂ k : ℕ, P^[k] '' B) ≠ ⊤ :=
    ((measure_mono hA_sub_K).trans_lt hK_comp.measure_lt_top).ne
  have hint := (continuous_density hψ θ).continuousOn.integrableOn_of_subset_isCompact
    hK_comp hA_meas hA_sub_K hA_fin
  rw [weightedMeasure_def, withDensity_apply _ hA_meas,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (density_pos ψ θ x).le),
    ← weightedVolume_def, ENNReal.ofReal_eq_zero] at hμ0
  exact le_antisymm hμ0 (integral_nonneg fun x ↦ (density_pos ψ θ x).le)

/-- Zero ambient Riemannian volume of the global attractor `A_∞ = ⋂_{k ≥ 0} P^k(B)`
(Corollary 2). -/
theorem riemannianVolume_iInter_iterate_eq_zero
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {p : ℕ}
    {ψ : M → EuclideanSpace ℝ (Fin p)} (hψ : Continuous ψ)
    (θ : EuclideanSpace ℝ (Fin p)) (P : PartialDiffeomorph I I M M 1)
    {K B : Set M} (hK_comp : IsCompact K) (hKP : K ⊆ P.source) (hK_inv : P '' K ⊆ K)
    (hB_meas : MeasurableSet B) (hBK : B ⊆ K) (hB_inv : P '' B ⊆ B)
    {γ : ℝ} (hγ : 0 < γ) (hlog : ∀ x ∈ K, logWeightedJacobian (I := I) ψ θ P x ≤ -γ) :
    TauCeti.riemannianVolume I M (⋂ k : ℕ, P^[k] '' B) = 0 := by
  have hμ0 := weightedMeasure_iInter_iterate_eq_zero hψ θ P hK_comp hKP hK_inv
    hB_meas hBK hB_inv hγ hlog
  have hA_meas := MeasurableSet.iInter (measurableSet_iterate_image P hKP hK_inv hB_meas hBK)
  rw [weightedMeasure_def, withDensity_apply _ hA_meas] at hμ0
  change ∫⁻ x in ⋂ k : ℕ, P^[k] '' B, (ENNReal.ofReal ∘ density ψ θ) x
    ∂TauCeti.riemannianVolume I M = 0 at hμ0
  rw [setLIntegral_eq_zero_iff' hA_meas
    (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_density hψ θ).aemeasurable),
    ← ae_restrict_iff' hA_meas] at hμ0
  have hemp : ∀ᵐ x ∂((TauCeti.riemannianVolume I M).restrict (⋂ k : ℕ, P^[k] '' B)), False := by
    filter_upwards [hμ0] with x hx
    exact absurd hx (ENNReal.ofReal_pos.mpr (density_pos ψ θ x)).ne'
  rw [← Measure.restrict_eq_zero]
  exact ae_eq_bot.mp (Filter.empty_mem_iff_bot.mp hemp)

end DiscreteSystems

section DiscreteInvariance

/-- Strict invariance `P(A_∞) = A_∞` of the nested intersection `A_∞ = ⋂_{k ≥ 0} P^k(B)`. -/
theorem image_iInter_iterate_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (P : PartialDiffeomorph I I M M 1) {B : Set M}
    (hBP : B ⊆ P.source) (hB_inv : P '' B ⊆ B) :
    P '' (⋂ k : ℕ, P^[k] '' B) = ⋂ k : ℕ, P^[k] '' B := by
  ext y; simp only [mem_image, mem_iInter]
  constructor
  · rintro ⟨x, hx, rfl⟩ k
    cases k with
    | zero => simpa using hB_inv ⟨x, by simpa using hx 0, rfl⟩
    | succ k =>
      obtain ⟨z, hzB, hz⟩ := hx k
      exact ⟨z, hzB, by rw [Function.iterate_succ_apply', hz]⟩
  · intro hy
    obtain ⟨x, hxB, rfl⟩ : y ∈ P '' B := by simpa using hy 1
    refine ⟨x, fun k ↦ ?_, rfl⟩
    obtain ⟨z, hzB, hPz⟩ := hy (k + 1)
    rw [Function.iterate_succ_apply'] at hPz
    have hxz : x = P^[k] z :=
      P.injOn (hBP hxB) (hBP (iterate_image_subset P hB_inv k ⟨z, hzB, rfl⟩)) hPz.symm
    exact ⟨z, hzB, hxz.symm⟩

end DiscreteInvariance

section DistanceMoments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [I.Boundaryless]

private lemma measurable_indicator_of_continuousOn_isOpen {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {U : Set M} (hU : IsOpen U) {g : M → ℝ}
    (hg : ContinuousOn g U) : Measurable (U.indicator g) := by
  refine measurable_of_isOpen fun s hs ↦ ?_
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : U.indicator g ⁻¹' s = (U ∩ g ⁻¹' s) ∪ Uᶜ := by
      ext y
      by_cases hy : y ∈ U
      · simp [hy]
      · simp [hy, h0]
    rw [hpre]
    exact (hg.isOpen_inter_preimage hU hs).measurableSet.union hU.isClosed_compl.measurableSet
  · have hpre : U.indicator g ⁻¹' s = U ∩ g ⁻¹' s := by
      ext y
      by_cases hy : y ∈ U
      · simp [hy]
      · simp [hy, h0]
    rw [hpre]
    exact (hg.isOpen_inter_preimage hU hs).measurableSet

omit [I.Boundaryless] in
private lemma continuousOn_lieDerivScalar_of_contMDiffOn
    [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) {h : M → ℝ} (hh_c1 : ContMDiffOn I 𝓘(ℝ) 1 h U) :
    ContinuousOn (fun y : M ↦ Dynamics.lieDerivScalar I v h y) U := by
  intro y hy
  have hgrad : ContinuousAt
      (fun z : M ↦ (⟨z, TauCeti.Manifold.mgradient I h z⟩ : TangentBundle I M)) y := by
    have hM1 : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by norm_num)
    have : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using hM1
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
    have hhy : ContMDiffAt I 𝓘(ℝ) ((0 : ℕ∞ω) + 1) h y := by
      simpa using hh_c1.contMDiffAt (hU.mem_nhds hy)
    exact (TauCeti.Manifold.contMDiffAt_mgradient (n := 0) hhy).continuousAt
  have heq : (fun z : M ↦ Dynamics.lieDerivScalar I v h z) =
      fun z : M ↦ inner ℝ (TauCeti.Manifold.mgradient I h z) (v z) :=
    funext fun z ↦ Dynamics.lieDerivScalar_eq_inner_mgradient h z
  rw [heq]
  exact (ContinuousAt.inner_bundle (F := E)
    (E := fun z : M ↦ TangentSpace I z) hgrad (hv y).continuousAt).continuousWithinAt

private theorem hasDerivAt_setIntegral_flowOf_of_contMDiffOn
    [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {D : Set M} (hD : MeasurableSet D) (hK : IsCompact (closure D))
    {U : Set M} (hU : IsOpen U)
    {h : M → ℝ} (hh_meas : Measurable h) (hh_c1 : ContMDiffOn I 𝓘(ℝ) 1 h U)
    {t : ℝ} (ht_dom : ∀ x ∈ closure D, (t, x) ∈ TauCeti.flowDomain v)
    (ht_U : ∀ x ∈ closure D, TauCeti.flowOf v t x ∈ U) :
    HasDerivAt
      (fun s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M)
      (∫ y in TauCeti.flowOf v t '' D,
        (Dynamics.lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y)
        ∂TauCeti.riemannianVolume I M) t := by
  have : IsManifold I (↑(1 : ℕ∞)) M :=
    IsManifold.of_le (m := (↑(1 : ℕ∞) : ℕ∞ω)) (n := 2) (by norm_num)
  have hΩ_open : IsOpen
      (TauCeti.flowDomain v ∩ (fun p : ℝ × M ↦ TauCeti.flowOf v p.1 p.2) ⁻¹' U) :=
    ((TauCeti.contMDiffOn_flowOf le_rfl hv).continuousOn).isOpen_inter_preimage
      (TauCeti.isOpen_flowDomain hv) hU
  obtain ⟨W_t, V, hWt_open, hV_open, ht_mem, hKV, hWV⟩ :=
    generalized_tube_lemma (s := {t}) isCompact_singleton hK hΩ_open
      (by
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        rw [mem_singleton_iff] at hs
        subst hs
        exact ⟨ht_dom x hx, ht_U x hx⟩)
  rw [singleton_subset_iff] at ht_mem
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hWt_open t ht_mem
  have hbox_dom : ∀ s ∈ Metric.ball t ε, ∀ x ∈ V, (s, x) ∈ TauCeti.flowDomain v :=
    fun s hs x hx ↦ (hWV (Set.mk_mem_prod (hε_ball hs) hx)).1
  have hbox_U : ∀ s ∈ Metric.ball t ε, ∀ x ∈ V, TauCeti.flowOf v s x ∈ U :=
    fun s hs x hx ↦ (hWV (Set.mk_mem_prod (hε_ball hs) hx)).2
  let F : ℝ → M → ℝ := fun s x ↦
    Dynamics.riemannianDiffJacobian I (TauCeti.flowOf v s) x * h (TauCeti.flowOf v s x)
  let F' : ℝ → M → ℝ := fun s x ↦
    Dynamics.riemannianDiffJacobian I (TauCeti.flowOf v s) x *
      (Dynamics.lieDerivScalar I v h (TauCeti.flowOf v s x) +
        h (TauCeti.flowOf v s x) * TauCeti.Manifold.divergence I v (TauCeti.flowOf v s x))
  have h_cov (s : ℝ) (hs : s ∈ Metric.ball t ε) :
      (∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M) =
        ∫ x in D, F s x ∂TauCeti.riemannianVolume I M := by
    let P_s := Dynamics.flowPartialDiffeomorph hv s V hV_open (hbox_dom s hs)
    exact Dynamics.setIntegral_riemannianVolume_image_of_partialDiffeomorph P_s hD
      (subset_closure.trans hKV) hh_meas
  have hD_fin : (TauCeti.riemannianVolume I M) D ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have hsub_dom : Metric.ball t ε ×ˢ closure D ⊆ TauCeti.flowDomain v :=
    fun p hp ↦ hbox_dom p.1 hp.1 p.2 (hKV hp.2)
  have hsub_U : MapsTo (fun p : ℝ × M ↦ TauCeti.flowOf v p.1 p.2)
      (Metric.ball t ε ×ˢ closure D) U :=
    fun p hp ↦ hbox_U p.1 hp.1 p.2 (hKV hp.2)
  have hJ :
      ContinuousOn (fun p : ℝ × M ↦ Dynamics.riemannianDiffJacobian I (TauCeti.flowOf v p.1) p.2)
        (Metric.ball t ε ×ˢ closure D) :=
    (Dynamics.continuousOn_riemannianDiffJacobian_flowOf hv).mono hsub_dom
  have hflow : ContinuousOn (fun p : ℝ × M ↦ TauCeti.flowOf v p.1 p.2)
      (Metric.ball t ε ×ˢ closure D) :=
    ((TauCeti.contMDiffOn_flowOf le_rfl hv).continuousOn).mono hsub_dom
  have hF_cont : ContinuousOn F.uncurry (Metric.ball t ε ×ˢ closure D) :=
    hJ.mul (hh_c1.continuousOn.comp hflow hsub_U)
  have hF_deriv : ∀ s ∈ Metric.ball t ε, ∀ x ∈ closure D,
      HasDerivAt (fun r ↦ F r x) (F' s x) s := by
    intro s hs x hx
    have hsx : (s, x) ∈ TauCeti.flowDomain v := hbox_dom s hs x (hKV hx)
    have hU_mem : TauCeti.flowOf v s x ∈ U := hbox_U s hs x (hKV hx)
    have hJ_d := Dynamics.hasDerivAt_riemannianDiffJacobian_flowOf hv hsx
    have hh_d := TauCeti.hasDerivAt_comp_flowOf hv hsx
      ((hh_c1.contMDiffAt (hU.mem_nhds hU_mem)).mdifferentiableAt one_ne_zero)
    have hprod := hJ_d.mul hh_d
    refine hprod.congr_deriv ?_
    simp only [F', Dynamics.lieDerivScalar_def]
    ring
  have hlie_contOn : ContinuousOn (fun y : M ↦ Dynamics.lieDerivScalar I v h y) U :=
    continuousOn_lieDerivScalar_of_contMDiffOn hv hU hh_c1
  have hdiv_cont : Continuous (TauCeti.Manifold.divergence I v) :=
    (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1)
      (by simp) (by simp) hv).continuous
  have hF'_cont : ContinuousOn (Function.uncurry F') (Metric.ball t ε ×ˢ closure D) :=
    hJ.mul ((hlie_contOn.comp hflow hsub_U).add
      ((hh_c1.continuousOn.comp hflow hsub_U).mul (hdiv_cont.comp_continuousOn hflow)))
  have hparam_fderiv := hasFDerivAt_integral_of_continuousOn_fderiv
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))
    hK hD hD_fin subset_closure hF_cont
    (fun x hx s hs ↦ (hF_deriv s hs x hx).differentiableAt.differentiableWithinAt)
    (by
      have heq : EqOn (fun p : ℝ × M ↦ fderiv ℝ (fun r ↦ F r p.2) p.1)
          (fun p : ℝ × M ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' p.1 p.2))
          (Metric.ball t ε ×ˢ closure D) :=
        fun p hp ↦ (hF_deriv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
        hF'_cont).congr heq)
  have hparam_deriv : HasDerivAt (fun s ↦ ∫ x in D, F s x ∂TauCeti.riemannianVolume I M)
      (∫ x in D, F' t x ∂TauCeti.riemannianVolume I M) t := by
    refine hparam_fderiv.hasDerivAt.congr_deriv ?_
    have hF'_int : IntegrableOn (F' t) D (TauCeti.riemannianVolume I M) :=
      (hF'_cont.uncurry_left t (Metric.mem_ball_self hε_pos)).integrableOn_of_subset_isCompact
        hK hD subset_closure hD_fin
    have hfd_int : Integrable (fun x ↦ fderiv ℝ (fun r ↦ F r x) t)
        ((TauCeti.riemannianVolume I M).restrict D) := by
      refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).integrable_comp
        hF'_int).congr ?_
      refine ae_restrict_of_forall_mem hD fun x hx ↦ ?_
      exact ((hF_deriv t (Metric.mem_ball_self hε_pos) x
        (subset_closure hx)).hasFDerivAt.fderiv).symm
    rw [ContinuousLinearMap.integral_apply hfd_int]
    refine integral_congr_ae (ae_restrict_of_forall_mem hD fun x hx ↦ ?_)
    dsimp only
    rw [(hF_deriv t (Metric.mem_ball_self hε_pos) x (subset_closure hx)).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hev : (fun s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M) =ᶠ[𝓝 t]
      fun s ↦ ∫ x in D, F s x ∂TauCeti.riemannianVolume I M := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)] with s hs
    exact h_cov s hs
  have h_final_rhs :
      (∫ x in D, F' t x ∂TauCeti.riemannianVolume I M) =
        ∫ y in TauCeti.flowOf v t '' D,
          (Dynamics.lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y)
          ∂TauCeti.riemannianVolume I M := by
    let P_t := Dynamics.flowPartialDiffeomorph hv t V hV_open
      (hbox_dom t (Metric.mem_ball_self hε_pos))
    let g : M → ℝ := fun y ↦
      Dynamics.lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y
    have hg_cont : ContinuousOn g U :=
      hlie_contOn.add (hh_c1.continuousOn.mul hdiv_cont.continuousOn)
    have hg_meas : Measurable (U.indicator g) :=
      measurable_indicator_of_continuousOn_isOpen hU hg_cont
    have hcov_ind := Dynamics.setIntegral_riemannianVolume_image_of_partialDiffeomorph P_t hD
      (subset_closure.trans hKV) hg_meas
    change (∫ y in TauCeti.flowOf v t '' D, U.indicator g y ∂TauCeti.riemannianVolume I M) =
      ∫ x in D, Dynamics.riemannianDiffJacobian I (TauCeti.flowOf v t) x *
        U.indicator g (TauCeti.flowOf v t x) ∂TauCeti.riemannianVolume I M at hcov_ind
    have himg_meas : MeasurableSet (TauCeti.flowOf v t '' D) :=
      Dynamics.measurableSet_image_of_partialDiffeomorph P_t hD (subset_closure.trans hKV)
    have hlhs_eq :
        (∫ y in TauCeti.flowOf v t '' D, U.indicator g y ∂TauCeti.riemannianVolume I M) =
          ∫ y in TauCeti.flowOf v t '' D, g y ∂TauCeti.riemannianVolume I M := by
      refine setIntegral_congr_fun himg_meas ?_
      rintro y ⟨x, hxD, rfl⟩
      exact Set.indicator_of_mem (ht_U x (subset_closure hxD)) g
    have hrhs_eq :
        (∫ x in D, Dynamics.riemannianDiffJacobian I (TauCeti.flowOf v t) x *
            U.indicator g (TauCeti.flowOf v t x) ∂TauCeti.riemannianVolume I M) =
          ∫ x in D, F' t x ∂TauCeti.riemannianVolume I M := by
      refine setIntegral_congr_fun hD fun x hxD ↦ ?_
      have hxU : TauCeti.flowOf v t x ∈ U := ht_U x (subset_closure hxD)
      rw [Set.indicator_of_mem hxU]
    rw [← hrhs_eq, ← hcov_ind, hlhs_eq]
  rw [← h_final_rhs]
  exact hparam_deriv.congr_of_eventuallyEq hev

/-- Exponential decay of distance-weighted moments (Theorem 4, Eq. (28)) near an
invariant set `N`. -/
theorem distanceMoment_flowOf_le_exp_mul
    [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {p : ℕ} {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hforw : ∀ (s : ℝ) (x : M), 0 ≤ s → (s, x) ∈ TauCeti.flowDomain f)
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    (θ : EuclideanSpace ℝ (Fin p)) {U N : Set M}
    (hU : IsOpen U) (hU_inv : ∀ (s : ℝ) (x : M), 0 ≤ s → x ∈ U → TauCeti.flowOf f s x ∈ U)
    (hδ_smooth : ContMDiffOn I 𝓘(ℝ) 1 (sqDistToSet N) U)
    (lam : ℝ)
    (hcond : ∀ x ∈ U, Dynamics.lieDerivScalar I f (sqDistToSet N) x +
      sqDistToSet N x * densityDiv (I := I) f ψ θ x ≤ -lam * sqDistToSet N x)
    {D : Set M} (hD : MeasurableSet D) (hD_comp : IsCompact (closure D)) (hDU : closure D ⊆ U)
    {t : ℝ} (ht : 0 ≤ t) :
    distanceMoment (I := I) ψ N θ (TauCeti.flowOf f t '' D) ≤
      Real.exp (-lam * t) * distanceMoment (I := I) ψ N θ D := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by norm_num)
  let Kt : Set M :=
    (fun q : ℝ × M ↦ TauCeti.flowOf f q.1 q.2) '' (Set.Icc 0 t ×ˢ closure D)
  have hKt_comp : IsCompact Kt := (isCompact_Icc.prod hD_comp).image_of_continuousOn
    ((TauCeti.contMDiffOn_flowOf le_rfl hf).continuousOn.mono fun q hq ↦ hforw q.1 q.2 hq.1.1)
  have hKt_sub_U : Kt ⊆ U := by rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩; exact hU_inv s x hs.1 (hDU hx)
  have hdens_c1 := contMDiff_density (I := I) hψ θ
  let h : M → ℝ := fun y ↦ sqDistToSet N y * density ψ θ y
  have hh_cont : Continuous h :=
    ((Metric.continuous_infDist_pt N).pow 2).mul (continuous_density hψ.continuous θ)
  have hh_meas : Measurable h := hh_cont.measurable
  have hh_c1 : ContMDiffOn I 𝓘(ℝ) 1 h U := hδ_smooth.mul hdens_c1.contMDiffOn
  have hh_diss : ∀ y ∈ U,
      Dynamics.lieDerivScalar I f h y + h y * TauCeti.Manifold.divergence I f y ≤ -lam * h y := by
    intro y hy
    have hδ_md := (hδ_smooth.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt one_ne_zero
    have hdens_md := (hdens_c1 y).mdifferentiableAt one_ne_zero
    have hcond_y := hcond y hy
    rw [densityDiv_def, baseDiv_def] at hcond_y
    change Dynamics.lieDerivScalar I f (sqDistToSet N * density ψ θ) y +
      (sqDistToSet N y * density ψ θ y) * TauCeti.Manifold.divergence I f y ≤
      -lam * (sqDistToSet N y * density ψ θ y)
    rw [Dynamics.lieDerivScalar_mul hδ_md hdens_md f, lieDerivScalar_density f hψ θ y]
    calc sqDistToSet N y * (density ψ θ y * inner ℝ θ (baseLie (I := I) f ψ y)) +
            density ψ θ y * Dynamics.lieDerivScalar I f (sqDistToSet N) y +
            sqDistToSet N y * density ψ θ y * TauCeti.Manifold.divergence I f y
        = density ψ θ y * (Dynamics.lieDerivScalar I f (sqDistToSet N) y +
            sqDistToSet N y * (TauCeti.Manifold.divergence I f y +
              inner ℝ θ (baseLie (I := I) f ψ y))) := by ring
      _ ≤ density ψ θ y * (-lam * sqDistToSet N y) :=
          mul_le_mul_of_nonneg_left hcond_y (density_pos ψ θ y).le
      _ = -lam * (sqDistToSet N y * density ψ θ y) := by ring
  let φ : ℝ → ℝ := fun s ↦ ∫ y in TauCeti.flowOf f s '' D, h y ∂TauCeti.riemannianVolume I M
  have himg_meas {s : ℝ} (hs : 0 ≤ s) : MeasurableSet (TauCeti.flowOf f s '' D) :=
    Dynamics.measurableSet_image_of_partialDiffeomorph
      (Dynamics.flowPartialDiffeomorph hf s univ isOpen_univ (fun x _ ↦ hforw s x hs))
      hD (subset_univ D)
  have hdiv_cont : Continuous (TauCeti.Manifold.divergence I f) :=
    (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1)
      (by simp) (by simp) hf).continuous
  have hlie_contOn : ContinuousOn (fun y : M ↦ Dynamics.lieDerivScalar I f h y) U :=
    continuousOn_lieDerivScalar_of_contMDiffOn hf hU hh_c1
  have hφ_le := le_exp_mul_of_hasDerivAt_le (r := -lam) ht
    (fun s hs ↦ hasDerivAt_setIntegral_flowOf_of_contMDiffOn hf hD hD_comp hU hh_meas hh_c1
      (fun x _ ↦ hforw s x hs.1) (fun x hx ↦ hU_inv s x hs.1 (hDU hx)))
    fun s hs ↦ by
      have hsub_Kt : TauCeti.flowOf f s '' D ⊆ Kt := by
        rintro _ ⟨x, hxD, rfl⟩; exact ⟨(s, x), ⟨hs, subset_closure hxD⟩, rfl⟩
      have himg_fin : (TauCeti.riemannianVolume I M) (TauCeti.flowOf f s '' D) ≠ ⊤ :=
        ((measure_mono hsub_Kt).trans_lt hKt_comp.measure_lt_top).ne
      calc ∫ y in TauCeti.flowOf f s '' D,
              (Dynamics.lieDerivScalar I f h y + h y * TauCeti.Manifold.divergence I f y)
              ∂TauCeti.riemannianVolume I M
          ≤ ∫ y in TauCeti.flowOf f s '' D, (-lam * h y) ∂TauCeti.riemannianVolume I M :=
            setIntegral_mono_on
              (((hlie_contOn.add (hh_c1.continuousOn.mul hdiv_cont.continuousOn)).mono
                hKt_sub_U).integrableOn_of_subset_isCompact
                hKt_comp (himg_meas hs.1) hsub_Kt himg_fin)
              ((hh_cont.const_mul (-lam)).continuousOn.integrableOn_of_subset_isCompact
                hKt_comp (himg_meas hs.1) hsub_Kt himg_fin)
              (himg_meas hs.1) fun y hy ↦ hh_diss y (hKt_sub_U (hsub_Kt hy))
        _ = -lam * φ s := integral_const_mul (-lam) _
  calc distanceMoment (I := I) ψ N θ (TauCeti.flowOf f t '' D)
      = φ t := rfl
    _ ≤ Real.exp (-lam * t) * φ 0 := hφ_le
    _ = Real.exp (-lam * t) * distanceMoment (I := I) ψ N θ D := by
          simp [φ, distanceMoment_def]
          rfl

omit [FiniteDimensional ℝ E] in
/-- Pointwise exponential attraction (Theorem 4, Eq. (30)) under a differential Lyapunov
inequality on the squared distance `δ_N`. -/
theorem infDist_flowOf_le_exp_mul
    [IsManifold I 1 M] [T2Space M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hforw : ∀ (s : ℝ) (x : M), 0 ≤ s → (s, x) ∈ TauCeti.flowDomain f)
    {U N : Set M} (hU : IsOpen U)
    (hU_inv : ∀ (s : ℝ) (x : M), 0 ≤ s → x ∈ U → TauCeti.flowOf f s x ∈ U)
    (hδ_smooth : ContMDiffOn I 𝓘(ℝ) 1 (sqDistToSet N) U)
    {η : ℝ} (hη : 0 < η)
    (hη_cond : ∀ x ∈ U, Dynamics.lieDerivScalar I f (sqDistToSet N) x ≤ -2 * η * sqDistToSet N x)
    {x : M} (hx : x ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    Metric.infDist (TauCeti.flowOf f t x) N ≤ Real.exp (-η * t) * Metric.infDist x N := by
  have _ := hη
  let δ : ℝ → ℝ := fun s ↦ sqDistToSet N (TauCeti.flowOf f s x)
  have hδt_le : δ t ≤ Real.exp (-2 * η * t) * δ 0 :=
    le_exp_mul_of_hasDerivAt_le (r := -2 * η) ht
      (fun s hs ↦ TauCeti.hasDerivAt_comp_flowOf hf (hforw s x hs.1)
        ((hδ_smooth.contMDiffAt (hU.mem_nhds (hU_inv s x hs.1 hx))).mdifferentiableAt
          one_ne_zero))
      (fun s hs ↦ hη_cond (TauCeti.flowOf f s x) (hU_inv s x hs.1 hx))
  have hsqrt_0 : Real.sqrt (δ 0) = Metric.infDist x N := by
    simp only [δ, TauCeti.flowOf_zero, sqDistToSet_def]
    exact Real.sqrt_sq Metric.infDist_nonneg
  calc Metric.infDist (TauCeti.flowOf f t x) N
      = Real.sqrt (δ t) := (Real.sqrt_sq Metric.infDist_nonneg).symm
    _ ≤ Real.sqrt (Real.exp (-2 * η * t) * δ 0) := Real.sqrt_le_sqrt hδt_le
    _ = Real.sqrt (Real.exp (-2 * η * t)) * Real.sqrt (δ 0) :=
          Real.sqrt_mul (Real.exp_pos _).le _
    _ = Real.exp (-η * t) * Metric.infDist x N := by
          rw [← Real.exp_half, show -2 * η * t / 2 = -η * t by ring, hsqrt_0]

end DistanceMoments

section ConformalInterpretation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [TopologicalSpace M] in
private lemma conformal_factor_rpow_finrank_div_two {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (x : M) :
    (density ψ θ x ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ))) ^ ((Module.finrank ℝ E : ℝ) / 2) =
      density ψ θ x := by
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [← Real.rpow_mul (density_pos ψ θ x).le,
    show (2 : ℝ) / (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) / 2) = 1 by
      field_simp [hn_ne], Real.rpow_one]

private lemma chartVolumeDensity_conformalMetric [IsManifold I 1 M] {p : ℕ}
    (g : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x))
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p))
    (hcont : ContMDiff I 𝓘(ℝ) 1 fun x ↦ density ψ θ x ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)))
    (α u : M) :
    TauCeti.chartVolumeDensity (I := I)
      (TauCeti.WithMetric.toWithMetric
        (conformalMetric (I := I) g ψ θ (Module.finrank ℝ E) hcont) α)
      (TauCeti.WithMetric.toWithMetric
        (conformalMetric (I := I) g ψ θ (Module.finrank ℝ E) hcont) u) =
      density ψ θ u * TauCeti.chartVolumeDensity (I := I)
        (TauCeti.WithMetric.toWithMetric g α) (TauCeti.WithMetric.toWithMetric g u) := by
  have h := TauCeti.WithMetric.chartVolumeDensity_rescale (I := I) (g := g)
    (hf := hcont) (hf_pos := fun x ↦ Real.rpow_pos_of_pos (density_pos ψ θ x) _) α u
  rw [conformal_factor_rpow_finrank_div_two] at h
  exact (conformalMetric_def (I := I) g ψ θ (Module.finrank ℝ E) hcont).symm ▸ h

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE in
/-- Conformal volume identity (Proposition 6, Eq. (31)): the Riemannian volume measure of
`g̃_θ = ρ_θ^(2/n) g` pulls back to `ρ_θ dV_g`. -/
theorem riemannianVolume_conformalMetric
    [IsManifold I 1 M] [LindelofSpace M] {p : ℕ}
    (g : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x))
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p))
    (hcont : ContMDiff I 𝓘(ℝ) 1 fun x ↦ density ψ θ x ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ))) :
    let g1 := conformalMetric (I := I) g ψ θ (Module.finrank ℝ E) hcont
    Measure.map (TauCeti.WithMetric.diffeomorphWithMetric g g1 1).symm
        (TauCeti.riemannianVolume I (TauCeti.WithMetric g1)) =
      (TauCeti.riemannianVolume I (TauCeti.WithMetric g)).withDensity
        (fun x ↦ ENNReal.ofReal (density ψ θ x.ofWithMetric)) := by
  intro g1
  let φ : TauCeti.WithMetric g1 → TauCeti.WithMetric g :=
    fun x ↦ TauCeti.WithMetric.toWithMetric g x.ofWithMetric
  let φ_inv : TauCeti.WithMetric g → TauCeti.WithMetric g1 :=
    fun x ↦ TauCeti.WithMetric.toWithMetric g1 x.ofWithMetric
  have hφ_cont : Continuous φ :=
    TauCeti.WithMetric.continuous_toWithMetric.comp TauCeti.WithMetric.continuous_ofWithMetric
  have hφ_inv_cont : Continuous φ_inv :=
    TauCeti.WithMetric.continuous_toWithMetric.comp TauCeti.WithMetric.continuous_ofWithMetric
  let μg := TauCeti.riemannianVolume I (TauCeti.WithMetric g)
  let μg1 := TauCeti.riemannianVolume I (TauCeti.WithMetric g1)
  let w : TauCeti.WithMetric g → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (density ψ θ x.ofWithMetric)
  have hpush : Measure.map φ_inv (μg.withDensity w) = μg1 := by
    rw [TauCeti.eq_riemannianVolume_iff]
    intro a1
    let α : M := a1.ofWithMetric
    let a0 : TauCeti.WithMetric g := TauCeti.WithMetric.toWithMetric g α
    ext S hS
    rw [Measure.restrict_apply hS, Measure.map_apply hφ_inv_cont.measurable
      (hS.inter (chartAt H a1).open_source.measurableSet)]
    have hpre : φ_inv ⁻¹' (S ∩ (chartAt H a1).source) =
        φ_inv ⁻¹' S ∩ (chartAt H a0).source := by
      ext x; simp only [mem_preimage, mem_inter_iff]
      refine and_congr_right fun _ ↦ ?_
      rw [TauCeti.WithMetric.mem_chartAt_source_iff, TauCeti.WithMetric.mem_chartAt_source_iff]
    let T : Set (TauCeti.WithMetric g) := φ_inv ⁻¹' S ∩ (chartAt H a0).source
    have hT_meas : MeasurableSet T :=
      (hφ_inv_cont.measurable hS).inter (chartAt H a0).open_source.measurableSet
    rw [hpre, withDensity_apply w hT_meas,
      TauCeti.setLIntegral_riemannianVolume_of_subset inter_subset_right hT_meas w,
      TauCeti.chartRiemannianVolume_apply a1 hS]
    have himg : extChartAt I a0 '' T = extChartAt I a1 '' (S ∩ (extChartAt I a1).source) := by
      ext z; simp only [T, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨x, ⟨hxS, hxChart⟩, rfl⟩
        refine ⟨φ_inv x, ⟨hxS, ?_⟩, ?_⟩
        · rw [extChartAt_source, TauCeti.WithMetric.mem_chartAt_source_iff]
          rwa [TauCeti.WithMetric.mem_chartAt_source_iff] at hxChart
        · rw [TauCeti.WithMetric.extChartAt_apply, TauCeti.WithMetric.extChartAt_apply]
      · rintro ⟨y, ⟨hyS, hyChart⟩, rfl⟩
        refine ⟨φ y, ⟨hyS, ?_⟩, ?_⟩
        · rw [TauCeti.WithMetric.mem_chartAt_source_iff]
          rwa [extChartAt_source, TauCeti.WithMetric.mem_chartAt_source_iff] at hyChart
        · rw [TauCeti.WithMetric.extChartAt_apply, TauCeti.WithMetric.extChartAt_apply]
    rw [himg]
    have himg_meas : MeasurableSet (extChartAt I a1 '' (S ∩ (extChartAt I a1).source)) := by
      rw [← Set.image_domRestrict]
      exact (TauCeti.measurableEmbedding_extChartAt_restrict a1).measurableSet_image.mpr
        (hS.preimage measurable_subtype_coe)
    refine setLIntegral_congr_fun himg_meas fun z _ ↦ ?_
    have ha0 : a0 = TauCeti.WithMetric.toWithMetric g α := rfl
    have ha1 : a1 = TauCeti.WithMetric.toWithMetric g1 α := rfl
    have he0 : (extChartAt I a0).symm z =
        TauCeti.WithMetric.toWithMetric g ((extChartAt I α).symm z) :=
      TauCeti.WithMetric.extChartAt_symm_apply a0 z
    have he1 : (extChartAt I a1).symm z =
        TauCeti.WithMetric.toWithMetric g1 ((extChartAt I α).symm z) :=
      TauCeti.WithMetric.extChartAt_symm_apply a1 z
    rw [ha0, ha1, he0, he1, chartVolumeDensity_conformalMetric, mul_comm,
      ← ENNReal.ofReal_mul (density_pos _ _ _).le]
  have hφ_eq : ⇑(TauCeti.WithMetric.diffeomorphWithMetric g g1 1).symm = φ := by
    ext x; simp [φ]
  rw [hφ_eq]
  calc Measure.map φ μg1
      = Measure.map φ (Measure.map φ_inv (μg.withDensity w)) := by rw [hpush]
    _ = Measure.map (φ ∘ φ_inv) (μg.withDensity w) :=
          Measure.map_map hφ_cont.measurable hφ_inv_cont.measurable
    _ = μg.withDensity w := by
          rw [show (φ ∘ φ_inv) = id from rfl, Measure.map_id]

/-- Conformal divergence identity (Proposition 6, Eq. (32)): the divergence of `f` with
respect to `g̃_θ = ρ_θ^(2/n) g` equals the density divergence `D_θ f`. -/
theorem divergence_conformalMetric
    [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (g : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ x v w, g.inner x v w = inner ℝ v w)
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    {ψ : M → EuclideanSpace ℝ (Fin p)}
    (hψ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 1 ψ)
    (θ : EuclideanSpace ℝ (Fin p))
    (hcont : ContMDiff I 𝓘(ℝ) 1 fun x ↦ density ψ θ x ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ))) :
    let g1 := conformalMetric (I := I) g ψ θ (Module.finrank ℝ E) hcont
    let f1 : (y : TauCeti.WithMetric g1) → TangentSpace I y :=
      fun y ↦ mfderiv I I (TauCeti.WithMetric.toWithMetric g1) y.ofWithMetric (f y.ofWithMetric)
    ∀ x : M, TauCeti.Manifold.divergence I f1 (TauCeti.WithMetric.toWithMetric g1 x) =
      densityDiv (I := I) f ψ θ x := by
  intro g1 f1 x
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  let y : TauCeti.WithMetric g1 := TauCeti.WithMetric.toWithMetric g1 x
  have hy_base := mem_baseSet_trivializationAt E (TangentSpace I) y
  have hx_base := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hf_md := (hf x).mdifferentiableAt one_ne_zero
  have hf1_c1 : ContMDiff I I.tangent 1
      (fun z ↦ (⟨z, f1 z⟩ : TangentBundle I (TauCeti.WithMetric g1))) := by
    change ContMDiff I I.tangent 1 (tangentMap I I (TauCeti.WithMetric.toWithMetric g1) ∘
      (fun u ↦ (⟨u, f u⟩ : TangentBundle I M)) ∘ TauCeti.WithMetric.ofWithMetric)
    exact ((TauCeti.WithMetric.contMDiff_toWithMetric (k := 1 + 1)).contMDiff_tangentMap
      le_rfl).comp (hf.comp TauCeti.WithMetric.contMDiff_ofWithMetric)
  have hf1_md := (hf1_c1 y).mdifferentiableAt one_ne_zero
  let ρ1 : TauCeti.WithMetric g1 → ℝ := TauCeti.chartVolumeDensity (I := I) y
  let ρ : M → ℝ := TauCeti.chartVolumeDensity (I := I) x
  have hρ_g_eq (u : M) : TauCeti.chartVolumeDensity (I := I) (TauCeti.WithMetric.toWithMetric g x)
      (TauCeti.WithMetric.toWithMetric g u) = ρ u := by
    dsimp only [ρ]
    rw [TauCeti.chartVolumeDensity_def, TauCeti.chartVolumeDensity_def]
    congr 2; ext i j
    rw [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartGramMatrix_apply,
      TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
      TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame]
    exact hg u _ _
  have hρ1_eq (z : TauCeti.WithMetric g1) :
      ρ1 z = density ψ θ z.ofWithMetric * ρ z.ofWithMetric := by
    change TauCeti.chartVolumeDensity (I := I) (TauCeti.WithMetric.toWithMetric g1 x)
      (TauCeti.WithMetric.toWithMetric g1 z.ofWithMetric) = _
    rw [chartVolumeDensity_conformalMetric, hρ_g_eq]
  let b := Module.finBasis ℝ E
  let ex := trivializationAt E (TangentSpace I) x
  let ey := trivializationAt E (TangentSpace I) y
  let c : Fin (Module.finrank ℝ E) → M → ℝ := fun k u ↦ ex.localFrameCoeff I b k u (f u)
  have hc_eq (k : Fin (Module.finrank ℝ E)) (z : TauCeti.WithMetric g1) :
      ey.localFrameCoeff I b k z (f1 z) = c k z.ofWithMetric := by
    dsimp only [c]
    by_cases hz : z ∈ ey.baseSet
    · have hzu : z.ofWithMetric ∈ ex.baseSet := by
        simpa only [ey, ex, TangentBundle.trivializationAt_baseSet] using
          (TauCeti.WithMetric.mem_chartAt_source_iff y z).1 hz
      have hf1_val : f1 z = f z.ofWithMetric :=
        TauCeti.WithMetric.mfderiv_toWithMetric_apply z.ofWithMetric (f z.ofWithMetric)
      rw [ey.localFrameCoeff_eq_coeff hz, ex.localFrameCoeff_eq_coeff hzu]; dsimp only; rw [hf1_val]
      exact congrArg (fun v ↦ b.repr v k)
        (TauCeti.WithMetric.trivializationAt_apply_snd y z (f z.ofWithMetric))
    · have hzu : z.ofWithMetric ∉ ex.baseSet := by
        simpa only [ey, ex, TangentBundle.trivializationAt_baseSet] using
          (TauCeti.WithMetric.mem_chartAt_source_iff y z).not.1 hz
      rw [ey.localFrameCoeff_apply_of_notMem_baseSet (I := I) (b := b) hz,
        ex.localFrameCoeff_apply_of_notMem_baseSet (I := I) (b := b) hzu]; rfl
  have hterm (k : Fin (Module.finrank ℝ E)) :
      mvfderiv I (fun z : TauCeti.WithMetric g1 ↦ ρ1 z * ey.localFrameCoeff I b k z (f1 z)) y
        (Riemannian.Tensor.chartLocalFrame (I := I) y k y) =
      mvfderiv I (fun u : M ↦ density ψ θ u * (ρ u * c k u)) x
        (Riemannian.Tensor.chartLocalFrame (I := I) x k x) := by
    have hfun : (fun z : TauCeti.WithMetric g1 ↦ ρ1 z * ey.localFrameCoeff I b k z (f1 z)) =
        (fun u : M ↦ density ψ θ u * (ρ u * c k u)) ∘ TauCeti.WithMetric.ofWithMetric := by
      funext z; simp only [Function.comp_apply, hρ1_eq, hc_eq, mul_assoc]
    rw [hfun, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame]
  have hdens_md := ((contMDiff_density (I := I) hψ θ) x).mdifferentiableAt one_ne_zero
  have hρ_md := ((TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 1) x).contMDiffAt
    (ex.open_baseSet.mem_nhds hx_base)).mdifferentiableAt one_ne_zero
  have hprod_sum :
      ∑ k, mvfderiv I (fun u : M ↦ density ψ θ u * (ρ u * c k u)) x
        (Riemannian.Tensor.chartLocalFrame (I := I) x k x) =
      density ψ θ x * (ρ x * TauCeti.Manifold.divergence I f x) +
        ρ x * mvfderiv I (density ψ θ) x (f x) := by
    have hsplit (k : Fin (Module.finrank ℝ E)) :
        mvfderiv I (fun u : M ↦ density ψ θ u * (ρ u * c k u)) x
          (Riemannian.Tensor.chartLocalFrame (I := I) x k x) =
        density ψ θ x * mvfderiv I (fun u : M ↦ ρ u * c k u) x
          (Riemannian.Tensor.chartLocalFrame (I := I) x k x) +
        ρ x * (c k x * mvfderiv I (density ψ θ) x
          (Riemannian.Tensor.chartLocalFrame (I := I) x k x)) := by
      have hrc_md : MDiffAt (fun u : M ↦ ρ u * c k u) x :=
        hρ_md.mul (mdifferentiableAt_localFrameCoeff (e := ex) (b := b) (s := f) hx_base hf_md k)
      change mvfderiv I (density ψ θ * fun u : M ↦ ρ u * c k u) x
        (Riemannian.Tensor.chartLocalFrame (I := I) x k x) = _
      rw [mvfderiv_mul hdens_md hrc_md, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      exact (TauCeti.chartVolumeDensity_mul_divergence (I := I) x (X := f) hx_base hf_md).symm
    · congr 1
      have hfx : f x = ∑ k, (ex.localFrameCoeff I b k x (f x)) • ex.localFrame b k x :=
        ex.eq_sum_localFrameCoeff_smul (b := b) (s := f) hx_base
      rw [hfx, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, Riemannian.Tensor.chartLocalFrame_def]
  have hmain : (density ψ θ x * ρ x) *
      TauCeti.Manifold.divergence I f1 (TauCeti.WithMetric.toWithMetric g1 x) =
      (density ψ θ x * ρ x) * densityDiv (I := I) f ψ θ x := by
    calc (density ψ θ x * ρ x) *
            TauCeti.Manifold.divergence I f1 (TauCeti.WithMetric.toWithMetric g1 x)
        = ρ1 y * TauCeti.Manifold.divergence I f1 y := by rw [hρ1_eq y]
      _ = ∑ k, mvfderiv I (fun z : TauCeti.WithMetric g1 ↦
            ρ1 z * ey.localFrameCoeff I b k z (f1 z)) y
            (Riemannian.Tensor.chartLocalFrame (I := I) y k y) :=
            TauCeti.chartVolumeDensity_mul_divergence (I := I) y hy_base hf1_md
      _ = ∑ k, mvfderiv I (fun u : M ↦ density ψ θ u * (ρ u * c k u)) x
            (Riemannian.Tensor.chartLocalFrame (I := I) x k x) :=
            Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = density ψ θ x * (ρ x * TauCeti.Manifold.divergence I f x) +
            ρ x * mvfderiv I (density ψ θ) x (f x) := hprod_sum
      _ = (density ψ θ x * ρ x) *
            (TauCeti.Manifold.divergence I f x + inner ℝ θ (baseLie (I := I) f ψ x)) := by
            rw [← Dynamics.lieDerivScalar_def, lieDerivScalar_density f hψ θ x]; ring
      _ = (density ψ θ x * ρ x) * densityDiv (I := I) f ψ θ x := by
            rw [densityDiv_def, baseDiv_def]
  exact mul_left_cancel₀
    (mul_ne_zero (density_ne_zero ψ θ x) (TauCeti.chartVolumeDensity_pos (I := I) x hx_base).ne')
    hmain

end ConformalInterpretation

end Papers.arxiv_2610_06066
