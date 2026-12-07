module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masakazu Kato, Hiroyuki Takamura, Kyouhei
   Wakasa, "A revisit via slicing method on a quadratic semilinear wave equation in two space
   dimensions", arXiv:2605.07290 (v2), https://arxiv.org/abs/2605.07290. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.Planar.Agemi
public import PaperLib.Analysis.Wave.Planar.LinearEstimate
public import Papers.arxiv_2605_07290.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Linear Wave Lower Bound and Slicing Iteration Frame for 2D Quadratic Waves

This module formalizes the Section 2 finite propagation speed property, Duhamel integral
formulation, Agemi's spherical mean inequality, the Hörmander–Lindblad–IKTW linear wave estimate
and spherical-mean lower bound, and the sliced characteristic iteration frame from
Kato–Takamura–Wakasa, "A revisit via slicing method on a quadratic semilinear wave equation in
two space dimensions" (`arXiv:2605.07290v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_07290.exists_radius_ge_one_of_hasCompactSupport`: common support radius
  `k ≥ 1` for compactly supported Cauchy data `(f, g)`.
* `Papers.arxiv_2605_07290.isQuadraticWaveSol_eq_zero_of_lt`: finite propagation speed outside
  the forward light cone `‖x‖ ≤ t + k`.
* `Papers.arxiv_2605_07290.isQuadraticWaveSol_integral_eq`: equivalence of classical solutions
  with the Duhamel integral equation `u = ε u⁰ + L(u²)`.
* `Papers.arxiv_2605_07290.agemi_sphericalMean_ineq` and
  `trivial_linear_lower_bound`: Agemi's spherical mean lower bound and the immediate comparison
  `ε ũ⁰ ≤ ũ`.
* `Papers.arxiv_2605_07290.linear_wave_estimate_of_support` and
  `Papers.arxiv_2605_07290.exists_linear_lower_bound`: the Hörmander–Lindblad–IKTW free wave
  pointwise decay estimate and the spherical mean lower bound
  `ũ⁰(r, t) ≥ B / (√(t + r) √(t - r))` for `M ≤ t - r ≤ r`.
* `Papers.arxiv_2605_07290.slicingConstD` and `Papers.arxiv_2605_07290.slicing_frame_ineq`:
  the characteristic slicing constant `D = (4√2 π)⁻¹` and the sliced iteration frame inequality on
  `Σ_j`.

## Source correspondence

* `Japan-Spain_KTW_arxiv_revised.tex` (`arXiv:2605.07290v2`):
  `\label{supp_initial}`, `\label{frame}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07290

open PlanarWave TauCeti MeasureTheory Metric Set Filter Topology

/-! ### Support radius, finite propagation speed, and Duhamel integral equation -/

section SupportAndIntegral

/-- Compactly supported Cauchy data `(f, g)` on `ℝ²` admit a common support radius `k ≥ 1`. -/
theorem exists_radius_ge_one_of_hasCompactSupport {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    ∃ k : ℝ, 1 ≤ k ∧ Function.support f ⊆ Metric.closedBall 0 k ∧
      Function.support g ⊆ Metric.closedBall 0 k := by
  obtain ⟨Rf, hRf⟩ := hf.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨Rg, hRg⟩ := hg.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨max 1 (max Rf Rg), le_max_left _ _, ?_, ?_⟩
  · exact subset_tsupport f |>.trans hRf |>.trans
      (closedBall_subset_closedBall ((le_max_left Rf Rg).trans (le_max_right 1 _)))
  · exact subset_tsupport g |>.trans hRg |>.trans
      (closedBall_subset_closedBall ((le_max_right Rf Rg).trans (le_max_right 1 _)))

/-- Finite propagation speed for classical solutions of `∂ₜ² u - Δₓ u = u²`: if `f` and `g` are
supported in `closedBall 0 k`, then `u x t = 0` whenever `t ∈ [0, T)` and `t + k < ‖x‖`. -/
theorem isQuadraticWaveSol_eq_zero_of_lt {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hu : IsQuadraticWaveSol f g ε T u)
    (hsupp_f : Function.support f ⊆ Metric.closedBall 0 k)
    (hsupp_g : Function.support g ⊆ Metric.closedBall 0 k)
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + k < ‖x‖) :
    u x t = 0 := by
  have hT : 0 < T := ht.1.trans_lt ht.2
  rw [isQuadraticWaveSol_iff] at hu
  rcases hu with ⟨hu_cd, hu0, hu1, hpde⟩
  have hdisj : ∀ y ∈ closedBall x t, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) k := by
    intro y hy hyk
    have hxy : ‖y - x‖ ≤ t := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hy0 : ‖y‖ ≤ k := mem_closedBall_zero_iff.mp hyk
    have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_insert' x y
    rw [norm_sub_rev] at htri
    linarith
  refine PlanarWave.eq_zero_of_waveOp_eq_sq_of_lt hT hu_cd ht (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    fun s hs y _ ↦ hpde y s ⟨hs.1, hs.2.trans ht.2⟩
  · have hf0 : f y = 0 := Function.notMem_support.mp fun h ↦ hdisj y hy (hsupp_f h)
    rw [hu0 y, hf0, mul_zero]
  · have hg0 : g y = 0 := Function.notMem_support.mp fun h ↦ hdisj y hy (hsupp_g h)
    rw [hu1 y, hg0, mul_zero]

/-- Integral representation of classical solutions to the 2D quadratic semilinear wave IVP:
`u(x, t) = ε u⁰(x, t) + L(u²)(x, t)` for all `(x, t) ∈ ℝ² × [0, T)`. -/
theorem isQuadraticWaveSol_integral_eq {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hu : IsQuadraticWaveSol f g ε T u) (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ∈ Set.Ico 0 T) :
    u x t = ε * PlanarWave.wavePoisson2D f g t x +
      PlanarWave.waveDuhamel2D (fun y s ↦ u y s ^ 2) x t := by
  have hT : 0 < T := ht.1.trans_lt ht.2
  rw [isQuadraticWaveSol_iff] at hu
  rcases hu with ⟨hu_cd, hu0, hu1, hpde⟩
  have hv_cd : ContDiffOn ℝ 2 (Function.uncurry fun y s ↦ u y s ^ 2) (Set.univ ×ˢ Set.Ico 0 T) :=
    hu_cd.pow 2
  have hrep := PlanarWave.eq_wavePoisson2D_add_waveDuhamel2D hT hu_cd
    (show ContDiff ℝ 3 (ε • f) from hf.const_smul ε)
    (show ContDiff ℝ 2 (ε • g) from hg.const_smul ε) hv_cd hu0 hu1 hpde x t ht
  rw [hrep, PlanarWave.wavePoisson2D_smul, smul_eq_mul]

end SupportAndIntegral

/-! ### Continuity of spherical means and Agemi's spherical mean inequality -/

section AgemiInequality

/-- If `(y, s) ↦ u y s` is continuous on `ℝ² × [0, t]`, then `(λ, τ) ↦ M_{u(·, τ)}(λ, 0)` is
continuous on `[0, R] × [0, t]` for every `R : ℝ`. -/
theorem continuousOn_sphericalMean_of_continuousOn {R t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 t)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0)
      (Set.Icc 0 R ×ˢ Set.Icc 0 t) := by
  let S₀ : Set (ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc 0 t
  have hu_cpt : ContinuousOn (Function.uncurry u)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R 0) ×ˢ Set.Icc 0 t) :=
    hu.mono (prod_mono (subset_univ _) Subset.rfl)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R 0)).prod
    isCompact_Icc).exists_bound_of_continuousOn hu_cpt
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hint_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        u (0 + p.1 • (θ : EuclideanSpace ℝ (Fin 2))) p.2 ∂μ) S₀ := by
    refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · intro p hp
      exact (hu.comp_continuous ((continuous_const.add
        ((continuous_const_smul p.1).comp continuous_subtype_val)).prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, hp.2⟩).aestronglyMeasurable
    · intro p hp
      filter_upwards with θ
      have hmem : 0 + p.1 • (θ : EuclideanSpace ℝ (Fin 2)) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R 0) := by
        rw [zero_add, mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
          Real.norm_of_nonneg hp.1.1]
        exact hp.1.2.trans (le_max_left R 0)
      exact hC (0 + p.1 • (θ : EuclideanSpace ℝ (Fin 2)), p.2) ⟨hmem, hp.2⟩
    · filter_upwards with θ
      exact hu.comp ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
        continuous_snd).continuousOn fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  have hconst_mul : ContinuousOn
      (fun p : ℝ × ℝ ↦ (μ.real univ)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        u (0 + p.1 • (θ : EuclideanSpace ℝ (Fin 2))) p.2 ∂μ) S₀ :=
    continuousOn_const.mul hint_cont
  refine hconst_mul.congr fun p _ ↦ ?_
  dsimp only
  rw [TauCeti.sphericalMean_eq_integral, smul_eq_mul]

/-- For any classical solution `u` of the 2D quadratic wave IVP on `[0, T)`, the origin-centered
spherical mean `(λ, τ) ↦ ũ(λ, τ)` is continuous on `[0, R] × [0, t]` whenever `t < T`. -/
theorem continuousOn_sphericalMean_of_isQuadraticWaveSol {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε T R t : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hu : IsQuadraticWaveSol f g ε T u)
    (ht : t < T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0)
      (Set.Icc 0 R ×ˢ Set.Icc 0 t) := by
  have hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T) :=
    (isQuadraticWaveSol_iff f g ε T u).mp hu |>.1
  exact continuousOn_sphericalMean_of_continuousOn
    (hu_cd.continuousOn.mono (prod_mono Subset.rfl fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht⟩))

/-- Agemi's spherical mean inequality for classical solutions of the 2D quadratic wave IVP:
for `1 ≤ k ≤ t - r ≤ r` and `t ∈ [0, T)`,
`ε ũ⁰(r, t) + (2π√r)⁻¹ ∬_{T_{r,t}} √λ ũ(λ, τ)² dλ dτ ≤ ũ(r, t)`. -/
theorem agemi_sphericalMean_ineq {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k r t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hk : 1 ≤ k) (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 2 g) (hu : IsQuadraticWaveSol f g ε T u)
    (hktr : k ≤ t - r) (htr : t - r ≤ r) (ht : t ∈ Set.Ico 0 T) :
    ε * TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 +
        (2 * Real.pi * Real.sqrt r)⁻¹ *
          ∫ p in PlanarWave.agemiCharDomain k r t,
            Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2 ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  have hk0 : 0 ≤ k := by linarith
  have htr_pos : 0 < t - r := by linarith
  have hr_pos : 0 < r := htr_pos.trans_le htr
  have hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T) :=
    (isQuadraticWaveSol_iff f g ε T u).mp hu |>.1
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 t) :=
    hu_cd.continuousOn.mono (prod_mono Subset.rfl fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
  let v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun y s ↦ u y s ^ 2
  have hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 t) := hu_cont.pow 2
  have hv_nn : ∀ y, ∀ s ∈ Set.Icc 0 t, 0 ≤ v y s := fun y s _ ↦ sq_nonneg (u y s)
  have hfun_u : (fun y ↦ u y t) =
      (ε • fun y ↦ PlanarWave.wavePoisson2D f g t y) +
        (fun y ↦ PlanarWave.waveDuhamel2D v y t) :=
    funext fun y ↦ isQuadraticWaveSol_integral_eq hf hg hu y ht
  have hp_cont : Continuous (fun y ↦ ε * PlanarWave.wavePoisson2D f g t y) :=
    continuous_const.mul
      ((PlanarWave.contDiff_wavePoisson2D (k := 0) (hf.of_le (by norm_num))
        (contDiff_zero.mpr hg.continuous)).continuous.comp
        (continuous_const.prodMk continuous_id))
  have hu_t_cont : Continuous (fun y ↦ u y t) :=
    hu_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨mem_univ _, ht.1, le_rfl⟩
  have hd_cont : Continuous (fun y ↦ PlanarWave.waveDuhamel2D v y t) := by
    have hsub : (fun y ↦ PlanarWave.waveDuhamel2D v y t) =
        (fun y ↦ u y t) - (fun y ↦ ε * PlanarWave.wavePoisson2D f g t y) :=
      funext fun y ↦ eq_sub_of_add_eq' (isQuadraticWaveSol_integral_eq hf hg hu y ht).symm
    rw [hsub]
    exact hu_t_cont.sub hp_cont
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hp_int : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (ε • fun y ↦ PlanarWave.wavePoisson2D f g t y)
        (0 + r • (θ : EuclideanSpace ℝ (Fin 2)))) μ :=
    (hp_cont.comp (continuous_const.add
      ((continuous_const_smul r).comp continuous_subtype_val))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hd_int : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      PlanarWave.waveDuhamel2D v (0 + r • (θ : EuclideanSpace ℝ (Fin 2))) t) μ :=
    (hd_cont.comp (continuous_const.add
      ((continuous_const_smul r).comp continuous_subtype_val))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsm_u : TauCeti.sphericalMean (fun y ↦ u y t) r 0 =
      ε * TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 +
        TauCeti.sphericalMean (fun y ↦ PlanarWave.waveDuhamel2D v y t) r 0 := by
    rw [hfun_u, TauCeti.sphericalMean_add hp_int hd_int, TauCeti.sphericalMean_smul, smul_eq_mul]
  have hagemi := PlanarWave.sphericalMean_waveDuhamel2D_ge hk0 htr_pos hktr htr hv_cont hv_nn
  have hsm_sq_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2)
      (Set.Icc 0 (t + r) ×ˢ Set.Icc 0 t) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousOn.mul
      ((continuousOn_sphericalMean_of_continuousOn hu_cont).pow 2)
  have hsm_v_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ v y p.2) p.1 0)
      (Set.Icc 0 (t + r) ×ˢ Set.Icc 0 t) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousOn.mul
      (continuousOn_sphericalMean_of_continuousOn hv_cont)
  have hint_sq : IntegrableOn
      (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2)
      (PlanarWave.agemiCharDomain k r t) :=
    (hsm_sq_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      PlanarWave.agemiCharDomain_subset_prod_Icc
  have hint_v : IntegrableOn
      (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ v y p.2) p.1 0)
      (PlanarWave.agemiCharDomain k r t) :=
    (hsm_v_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      PlanarWave.agemiCharDomain_subset_prod_Icc
  have hcs_int : ∫ p in PlanarWave.agemiCharDomain k r t,
        Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2 ≤
      ∫ p in PlanarWave.agemiCharDomain k r t,
        Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ v y p.2) p.1 0 := by
    refine setIntegral_mono_on hint_sq hint_v (PlanarWave.measurableSet_agemiCharDomain k r t)
      fun p hp ↦ ?_
    have hp_icc := PlanarWave.agemiCharDomain_subset_prod_Icc hp
    have hu_p2 : Continuous (fun y ↦ u y p.2) :=
      hu_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, hp_icc.2⟩
    exact mul_le_mul_of_nonneg_left (PlanarWave.sphericalMean_sq_le hu_p2 p.1 0)
      (Real.sqrt_nonneg _)
  have hmul_cs : (2 * Real.pi * Real.sqrt r)⁻¹ *
        ∫ p in PlanarWave.agemiCharDomain k r t,
          Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2 ≤
      (2 * Real.pi * Real.sqrt r)⁻¹ *
        ∫ p in PlanarWave.agemiCharDomain k r t,
          Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ v y p.2) p.1 0 :=
    mul_le_mul_of_nonneg_left hcs_int (inv_nonneg.mpr (by positivity))
  rw [hsm_u]
  exact add_le_add_right (hmul_cs.trans hagemi) _

/-- Immediate linear comparison `ε ũ⁰(r, t) ≤ ũ(r, t)` obtained by dropping the nonnegative
characteristic integral in Agemi's inequality. -/
theorem trivial_linear_lower_bound {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k r t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hk : 1 ≤ k) (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 2 g) (hu : IsQuadraticWaveSol f g ε T u)
    (hktr : k ≤ t - r) (htr : t - r ≤ r) (ht : t ∈ Set.Ico 0 T) :
    ε * TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  have hagemi := agemi_sphericalMean_ineq hk hf hg hu hktr htr ht
  have hr_pos : 0 < r := (by linarith : 0 < t - r).trans_le htr
  have hnn : 0 ≤ (2 * Real.pi * Real.sqrt r)⁻¹ *
      ∫ p in PlanarWave.agemiCharDomain k r t,
        Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (setIntegral_nonneg (PlanarWave.measurableSet_agemiCharDomain k r t) fun _ _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  linarith

end AgemiInequality

/-! ### Free linear wave decay estimate and spherical-mean lower bound -/

section LinearLowerBound

/-- Pointwise decay estimate for solutions of the 2D homogeneous linear wave equation with
compactly supported `C³ × C²` Cauchy data. -/
theorem linear_wave_estimate_of_support {k : ℝ} (hk : 1 ≤ k)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hsupp_f : Function.support f ⊆ Metric.closedBall 0 k)
    (hsupp_g : Function.support g ⊆ Metric.closedBall 0 k) :
    ∃ D₁ > 0, ∃ D₂ > 0, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ t + k →
      |PlanarWave.wavePoisson2D f g t x -
        (D₁ / (Real.sqrt (t + ‖x‖ + 2 * k) * Real.sqrt (t - ‖x‖ + 2 * k))) *
          ∫ y : EuclideanSpace ℝ (Fin 2), g y| ≤
        D₂ / (Real.sqrt (t + ‖x‖ + 2 * k) * (t - ‖x‖ + 2 * k) ^ (3 / 2 : ℝ)) :=
  PlanarWave.exists_abs_wavePoisson2D_sub_le_of_support_subset hk (hf.of_le (by norm_num))
    hg.continuous hsupp_f hsupp_g

/-- Spherical-mean lower bound for the 2D free linear wave when `∫ g > 0`:
there exist `B > 0` and `M ≥ 2k` such that `B / (√(t + r) √(t - r)) ≤ ũ⁰(r, t)` for all
`M ≤ t - r ≤ r`. -/
theorem exists_linear_lower_bound {k : ℝ} (hk : 1 ≤ k)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hsupp_f : Function.support f ⊆ Metric.closedBall 0 k)
    (hsupp_g : Function.support g ⊆ Metric.closedBall 0 k)
    (hg_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin 2), g y) :
    ∃ B > 0, ∃ M ≥ 2 * k, ∀ r t : ℝ, M ≤ t - r → t - r ≤ r →
      B / (Real.sqrt (t + r) * Real.sqrt (t - r)) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 := by
  obtain ⟨D₁, hD₁_pos, D₂, hD₂_pos, hest⟩ :=
    linear_wave_estimate_of_support hk hf hg hsupp_f hsupp_g
  set I : ℝ := ∫ y : EuclideanSpace ℝ (Fin 2), g y
  set B : ℝ := D₁ * I / 4
  set M : ℝ := max (2 * k) (2 * D₂ / (D₁ * I))
  have hB_pos : 0 < B := by positivity
  have hM_ge : 2 * k ≤ M := le_max_left _ _
  refine ⟨B, hB_pos, M, hM_ge, fun r t hMtr htr ↦ ?_⟩
  have htr_ge_2k : 2 * k ≤ t - r := hM_ge.trans hMtr
  have htr_pos : 0 < t - r := by linarith
  have hr_pos : 0 < r := htr_pos.trans_le htr
  have ht_pos : 0 < t := by linarith
  have hpt : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      B / (Real.sqrt (t + r) * Real.sqrt (t - r)) ≤
        PlanarWave.wavePoisson2D f g t (0 + r • (θ : EuclideanSpace ℝ (Fin 2))) := by
    intro θ
    set x : EuclideanSpace ℝ (Fin 2) := 0 + r • (θ : EuclideanSpace ℝ (Fin 2))
    have hx_norm : ‖x‖ = r := by
      dsimp only [x]
      rw [zero_add, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr_pos.le]
    have habs := hest x t ht_pos.le (by linarith [hx_norm])
    rw [hx_norm] at habs
    set a : ℝ := t + r + 2 * k
    set b : ℝ := t - r + 2 * k
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hb_pos : 0 < b := by dsimp only [b]; linarith
    have hb_rpow : b ^ (3 / 2 : ℝ) = b * Real.sqrt b := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hlow1 : (D₁ / (Real.sqrt a * Real.sqrt b)) * I -
        D₂ / (Real.sqrt a * (b * Real.sqrt b)) ≤ PlanarWave.wavePoisson2D f g t x := by
      rw [hb_rpow] at habs
      linarith [(abs_le.mp habs).1]
    have hD₂_le : 2 * D₂ ≤ D₁ * I * b := by
      have hM2 : 2 * D₂ / (D₁ * I) ≤ t - r := (le_max_right _ _).trans hMtr
      have hDI : 0 < D₁ * I := mul_pos hD₁_pos hg_pos
      have h1 : 2 * D₂ ≤ (t - r) * (D₁ * I) := (div_le_iff₀ hDI).mp hM2
      have h2 : (t - r) * (D₁ * I) ≤ b * (D₁ * I) :=
        mul_le_mul_of_nonneg_right (by dsimp only [b]; linarith) hDI.le
      linarith
    have hlow2 : (D₁ * I / 2) / (Real.sqrt a * Real.sqrt b) ≤
        (D₁ / (Real.sqrt a * Real.sqrt b)) * I - D₂ / (Real.sqrt a * (b * Real.sqrt b)) := by
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
      have hdiff : ((D₁ / (Real.sqrt a * Real.sqrt b)) * I -
            D₂ / (Real.sqrt a * (b * Real.sqrt b))) -
          (D₁ * I / 2) / (Real.sqrt a * Real.sqrt b) =
          (D₁ * I * b - 2 * D₂) / (2 * Real.sqrt a * b * Real.sqrt b) := by
        field_simp [hsa.ne', hsb.ne', hb_pos.ne']
        ring
      have hnn : 0 ≤ (D₁ * I * b - 2 * D₂) / (2 * Real.sqrt a * b * Real.sqrt b) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have ha_le : a ≤ 2 * (t + r) := by dsimp only [a]; linarith
    have hb_le : b ≤ 2 * (t - r) := by dsimp only [b]; linarith
    have hden_le : Real.sqrt a * Real.sqrt b ≤
        2 * (Real.sqrt (t + r) * Real.sqrt (t - r)) := by
      calc Real.sqrt a * Real.sqrt b
          ≤ Real.sqrt (2 * (t + r)) * Real.sqrt (2 * (t - r)) :=
            mul_le_mul (Real.sqrt_le_sqrt ha_le) (Real.sqrt_le_sqrt hb_le)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (t + r) * Real.sqrt (t - r)) := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
            ring
        _ = 2 * (Real.sqrt (t + r) * Real.sqrt (t - r)) := by
            rw [Real.mul_self_sqrt zero_le_two]
    have hlow3 : B / (Real.sqrt (t + r) * Real.sqrt (t - r)) ≤
        (D₁ * I / 2) / (Real.sqrt a * Real.sqrt b) := by
      have h1 : B / (Real.sqrt (t + r) * Real.sqrt (t - r)) =
          (D₁ * I / 2) / (2 * (Real.sqrt (t + r) * Real.sqrt (t - r))) := by
        dsimp only [B]
        ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    exact hlow3.trans (hlow2.trans hlow1)
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have : NeZero μ := ⟨(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere_ne_zero⟩
  have hp_cont : Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      PlanarWave.wavePoisson2D f g t (0 + r • (θ : EuclideanSpace ℝ (Fin 2)))) :=
    ((PlanarWave.contDiff_wavePoisson2D (k := 0) (hf.of_le (by norm_num))
      (contDiff_zero.mpr hg.continuous)).continuous.comp
      (continuous_const.prodMk (continuous_const.add
        ((continuous_const_smul r).comp continuous_subtype_val))))
  have hp_int : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      PlanarWave.wavePoisson2D f g t (0 + r • (θ : EuclideanSpace ℝ (Fin 2)))) μ :=
    hp_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsub_nn : 0 ≤ ⨍ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (PlanarWave.wavePoisson2D f g t (0 + r • (θ : EuclideanSpace ℝ (Fin 2))) -
        B / (Real.sqrt (t + r) * Real.sqrt (t - r))) ∂μ :=
    average_nonneg fun θ ↦ sub_nonneg.mpr (hpt θ)
  rw [average_fun_sub hp_int (integrable_const _), average_const,
    ← TauCeti.sphericalMean_def] at hsub_nn
  linarith

end LinearLowerBound

/-! ### Slicing constant and sliced characteristic iteration frame -/

section SlicingFrame

/-- The characteristic slicing constant `D = (4√2 π)⁻¹` in `\label{frame}`. -/
def slicingConstD : ℝ := (4 * Real.sqrt 2 * Real.pi)⁻¹

/-- Definitional unfolding of `slicingConstD`. -/
theorem slicingConstD_def : slicingConstD = (4 * Real.sqrt 2 * Real.pi)⁻¹ := by rfl

/-- Positivity of `slicingConstD`. -/
theorem slicingConstD_pos : 0 < slicingConstD := by
  rw [slicingConstD_def]
  positivity

/-- Sliced characteristic iteration frame inequality: for `(r, t) ∈ Σ_j`,
`(D / √(t + r)) ∫_{l_j M}^{t - r} ∫_{2(t - r) + β}^{3(t - r)} √(α - β) ũ((α - β)/2, (α + β)/2)²`
`dα dβ ≤ ũ(r, t)`. -/
theorem slicing_frame_ineq {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k M r t : ℝ} {j : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hε : 0 < ε)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g) (hu : IsQuadraticWaveSol f g ε T u)
    (hlin : 0 ≤ TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0)
    (hp : (r, t) ∈ slicedDomain M T j) :
    (slicingConstD / Real.sqrt (t + r)) *
        ∫ β in (slicer j * M)..(t - r),
          ∫ α in (2 * (t - r) + β)..(3 * (t - r)),
            Real.sqrt (α - β) *
              TauCeti.sphericalMean (fun y ↦ u y ((α + β) / 2)) ((α - β) / 2) 0 ^ 2 ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  rw [mem_slicedDomain] at hp
  rcases hp with ⟨hr_pos, ht0, htT, hlj_le, htr_le_r⟩
  have hlj1 : 1 ≤ slicer j := slicer_ge_one j
  have hM_ge : 2 * k ≤ slicer j * M := by
    calc 2 * k = 1 * (2 * k) := (one_mul _).symm
      _ ≤ slicer j * M := mul_le_mul hlj1 hkM (by linarith) (by linarith)
  have hk_le_ljM : k ≤ slicer j * M := by linarith
  have hktr : k ≤ t - r := hk_le_ljM.trans hlj_le
  have htr_pos : 0 < t - r := by linarith
  have h3tr_le : 3 * (t - r) ≤ t + r := by linarith
  have ht_mem : t ∈ Set.Ico 0 T := ⟨ht0, htT⟩
  have hagemi := agemi_sphericalMean_ineq hk hf hg hu hktr htr_le_r ht_mem
  have hε_lin : 0 ≤ ε * TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 :=
    mul_nonneg hε.le hlin
  let Φ : ℝ × ℝ → ℝ := fun p ↦ TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 (t + r) ×ˢ Set.Icc 0 t) :=
    (continuousOn_sphericalMean_of_isQuadraticWaveSol hu htT).pow 2
  have hcov := PlanarWave.setIntegral_agemiCharDomain (by linarith : 0 ≤ k) htr_pos hktr
    htr_le_r hΦ_cont
  let G : ℝ → ℝ → ℝ := fun α β ↦ Real.sqrt (α - β) * Φ ((α - β) / 2, (α + β) / 2)
  let Rect : Set (ℝ × ℝ) := Set.Icc (2 * (t - r) + k) (t + r) ×ˢ Set.Icc k (t - r)
  have hG_cont : ContinuousOn (Function.uncurry G) Rect := by
    have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.1 - q.2) / 2, (q.1 + q.2) / 2)) Rect :=
      (((continuous_fst.sub continuous_snd).div_const 2).prodMk
        ((continuous_fst.add continuous_snd).div_const 2)).continuousOn
    refine (Real.continuous_sqrt.comp (continuous_fst.sub continuous_snd)).continuousOn.mul
      (hΦ_cont.comp hmap fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦ ?_)
    exact ⟨⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩,
      ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩⟩
  let H_full : ℝ → ℝ := fun β ↦ ∫ α in (2 * (t - r) + β)..(t + r), G α β
  let H_trunc : ℝ → ℝ := fun β ↦ ∫ α in (2 * (t - r) + β)..(3 * (t - r)), G α β
  have hlow_map : MapsTo (fun β : ℝ ↦ 2 * (t - r) + β) (Set.Icc k (t - r))
      (Set.Icc (2 * (t - r) + k) (t + r)) :=
    fun β hβ ↦ ⟨by linarith [hβ.1], by linarith [hβ.2, h3tr_le]⟩
  have hH_full_cont : ContinuousOn H_full (Set.Icc k (t - r)) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hG_cont
      (continuous_const.add continuous_id).continuousOn continuousOn_const hlow_map
      fun _ _ ↦ ⟨by linarith [hktr, h3tr_le], le_rfl⟩
  have hH_trunc_cont : ContinuousOn H_trunc (Set.Icc k (t - r)) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hG_cont
      (continuous_const.add continuous_id).continuousOn continuousOn_const hlow_map
      fun _ _ ↦ ⟨by linarith [hktr], h3tr_le⟩
  have hH_trunc_nn : ∀ β ∈ Set.Icc k (t - r), 0 ≤ H_trunc β := fun β hβ ↦
    intervalIntegral.integral_nonneg (by linarith [hβ.2]) fun α _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have houter_mono1 : ∫ β in (slicer j * M)..(t - r), H_trunc β ≤
      ∫ β in k..(t - r), H_trunc β :=
    intervalIntegral.integral_mono_interval hk_le_ljM hlj_le le_rfl
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
        exact hH_trunc_nn β (Ioc_subset_Icc_self hβ))
      (hH_trunc_cont.intervalIntegrable_of_Icc hktr)
  have houter_mono2 : ∫ β in k..(t - r), H_trunc β ≤ ∫ β in k..(t - r), H_full β := by
    refine intervalIntegral.integral_mono_on hktr
      (hH_trunc_cont.intervalIntegrable_of_Icc hktr)
      (hH_full_cont.intervalIntegrable_of_Icc hktr) fun β hβ ↦ ?_
    refine intervalIntegral.integral_mono_interval le_rfl (by linarith [hβ.2]) h3tr_le
      (ae_of_all _ fun α ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) ?_
    exact intervalIntegral.intervalIntegrable_slice_left hG_cont (hlow_map hβ)
      ⟨by linarith [hktr, h3tr_le], le_rfl⟩ hβ
  have hint_nn : 0 ≤ ∫ β in (slicer j * M)..(t - r), H_trunc β :=
    intervalIntegral.integral_nonneg hlj_le fun β hβ ↦
      hH_trunc_nn β ⟨hk_le_ljM.trans hβ.1, hβ.2⟩
  have hpref_le : slicingConstD / Real.sqrt (t + r) ≤
      (2 * Real.pi * Real.sqrt r)⁻¹ * (2 * Real.sqrt 2)⁻¹ := by
    have htr_pos' : 0 < t + r := by linarith
    have hsqrt_r : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hsqrt_tr : 0 < Real.sqrt (t + r) := Real.sqrt_pos.mpr htr_pos'
    have hsqrt_le : Real.sqrt r ≤ Real.sqrt (t + r) := Real.sqrt_le_sqrt (by linarith)
    rw [slicingConstD_def, div_eq_mul_inv]
    calc (4 * Real.sqrt 2 * Real.pi)⁻¹ * (Real.sqrt (t + r))⁻¹
        ≤ (4 * Real.sqrt 2 * Real.pi)⁻¹ * (Real.sqrt r)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hsqrt_r hsqrt_le) (by positivity)
      _ = (2 * Real.pi * Real.sqrt r)⁻¹ * (2 * Real.sqrt 2)⁻¹ := by
          field_simp [Real.pi_ne_zero, hsqrt_r.ne']
          ring
  calc (slicingConstD / Real.sqrt (t + r)) * ∫ β in (slicer j * M)..(t - r), H_trunc β
      ≤ ((2 * Real.pi * Real.sqrt r)⁻¹ * (2 * Real.sqrt 2)⁻¹) *
          ∫ β in (slicer j * M)..(t - r), H_trunc β :=
        mul_le_mul_of_nonneg_right hpref_le hint_nn
    _ ≤ ((2 * Real.pi * Real.sqrt r)⁻¹ * (2 * Real.sqrt 2)⁻¹) *
          ∫ β in k..(t - r), H_full β :=
        mul_le_mul_of_nonneg_left (houter_mono1.trans houter_mono2) (by positivity)
    _ = (2 * Real.pi * Real.sqrt r)⁻¹ *
          ∫ p in PlanarWave.agemiCharDomain k r t,
            Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2 := by
        rw [hcov]
        dsimp only [H_full, G, Φ]
        ring
    _ ≤ ε * TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 +
          (2 * Real.pi * Real.sqrt r)⁻¹ *
            ∫ p in PlanarWave.agemiCharDomain k r t,
              Real.sqrt p.1 * TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2 :=
        le_add_of_nonneg_left hε_lin
    _ ≤ TauCeti.sphericalMean (fun y ↦ u y t) r 0 := hagemi

end SlicingFrame

end Papers.arxiv_2605_07290
