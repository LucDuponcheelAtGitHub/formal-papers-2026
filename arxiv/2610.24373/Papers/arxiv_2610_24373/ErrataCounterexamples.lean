module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Iman Shames, "Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
   Variance-Free Gradient Estimation", arXiv:2610.24373v1, https://arxiv.org/abs/2610.24373v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import Papers.arxiv_2610_24373.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Genuine-Carrier Counterexamples for Source Statement Refinements

Constructive, `sorry`-free counterexamples under standard Lean axioms establishing the three
source statement refinements recorded in `Papers/arxiv_2610_24373/README.md`
(`## Formalization Notes`) for `arXiv:2610.24373v1`:

1. **Probe-region excursion (`erratum_probe_region_counterexample`)**: on
   `EuclideanSpace ℝ (Fin 1)` with `p = 5`, `x₀ = 0`, `Δ₀ = 1`, `μ = 1`, a `C^5` smooth objective
   with `L`-Lipschitz gradient and finite derivative bounds satisfies
   `M₃(0, 1, 1) = M₅(0, 1, 1) = 0`
   on `\mathcal{M}(0, 1, 1) = [-2, 2]`, yet at the boundary point `x = 2 ∈ \mathcal{M}(0, 1, 1)` the
   probe point `x + μ e₀ = 3` exits `\mathcal{M}(0, 1, 1)` and the antipodal spherical `t`-design
   oracle has error `1 / 2 > 0 = (d / 6) μ² M₃(0, 1, 1)`.
2. **Unit-sphere sample complexity (`erratum_accuracy_sphere_counterexample`)**: on
   `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) for the quadratic objective `f(y) = (1 / 2) ‖y‖²`, the
   unit-sphere oracle at `x = e₀` has exact MSE `(d - 1) / m`, so with `δ = 1 / 2` and `m = 4 d`
   its relative RMSE is strictly below `δ` while `m < (d + 1) / δ²`.
3. **Local Lyapunov decrease without continuity or invariance (`erratum_iss_las_counterexample`)**:
   on `EuclideanSpace ℝ (Fin 1)` with `z^e = 0` and `R = 1`, a locally Lipschitz function `V`
   satisfies the class-`K_∞` sandwich and decrease bounds on `B_1(0)` for a map `w` with `w(0) = 0`,
   yet the discrete dynamics are not locally asymptotically stable.

## Main declarations

* `Papers.arxiv_2610_24373.erratum_probe_region_counterexample`
* `Papers.arxiv_2610_24373.erratum_accuracy_sphere_counterexample`
* `Papers.arxiv_2610_24373.erratum_accuracy_sphere_counterexample_dim2`
* `Papers.arxiv_2610_24373.erratum_iss_las_counterexample`

## Source correspondence

* `Papers/arxiv_2610_24373/README.md` (`## Formalization Notes`) and
  `v2_MP_sphere.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ContDiff NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

/-! ### 1. Probe-Region Excursion Counterexample -/

section ProbeRegionCounterexample

/-- Truncated monomial `t ↦ max(0, t)^k` used to assemble a compactly supported `C^5` bump. -/
private def posPow (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ k

private theorem posPow_nonneg (k : ℕ) (t : ℝ) : 0 ≤ posPow k t := by
  unfold posPow
  split_ifs with h
  · exact le_rfl
  · exact pow_nonneg (le_of_not_ge h) k

private theorem posPow_eq_zero {k : ℕ} {t : ℝ} (ht : t ≤ 0) : posPow k t = 0 := by
  simp [posPow, ht]

private theorem posPow_eq_pow {k : ℕ} {t : ℝ} (ht : 0 < t) : posPow k t = t ^ k := by
  simp [posPow, not_le.mpr ht]

private theorem hasDerivAt_posPow_succ {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (posPow (k + 1)) (((k + 1 : ℕ) : ℝ) * posPow k t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [posPow_eq_zero ht.le, mul_zero]
    have hEq : posPow (k + 1) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ posPow_eq_zero (le_of_lt hs)
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [posPow_eq_zero le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun h : ℝ ↦ |h| ^ k) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ ↦ |h| ^ k) := continuous_abs.pow k
      have hlim : Tendsto (fun h : ℝ ↦ |h| ^ k) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow (by omega : k ≠ 0)] using hcont.tendsto 0
      exact hlim.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
    rw [posPow_eq_zero le_rfl, sub_zero, zero_add, smul_eq_mul]
    by_cases hle : h ≤ 0
    · rw [posPow_eq_zero hle, mul_zero, norm_zero]
      exact pow_nonneg (abs_nonneg h) k
    · have hpos : 0 < h := lt_of_not_ge hle
      rw [posPow_eq_pow hpos, pow_succ', ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul,
        Real.norm_eq_abs, abs_pow]
  · rw [posPow_eq_pow ht]
    have hEq : posPow (k + 1) =ᶠ[𝓝 t] fun s ↦ s ^ (k + 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ posPow_eq_pow hs
    simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (k + 1) t).congr_of_eventuallyEq hEq

private theorem contDiff_posPow : ∀ n : ℕ, ContDiff ℝ n (posPow (n + 1))
  | 0 => by
      rw [Nat.cast_zero, contDiff_zero]
      have heq : posPow 1 = fun t : ℝ ↦ max 0 t := by
        ext t
        unfold posPow
        split_ifs with h
        · simp [max_eq_left h]
        · simp [max_eq_right (le_of_not_ge h)]
      rw [heq]
      exact continuous_const.max continuous_id
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      have hderiv : ∀ t : ℝ, HasDerivAt (posPow (n + 2))
          (((n + 2 : ℕ) : ℝ) * posPow (n + 1) t) t := fun t ↦
        hasDerivAt_posPow_succ (by omega : 1 ≤ n + 1) t
      refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
      have hfn : deriv (posPow (n + 2)) = fun t ↦ ((n + 2 : ℕ) : ℝ) * posPow (n + 1) t := by
        ext t
        exact (hderiv t).deriv
      rw [hfn]
      exact ⟨fun h ↦ by simp at h, contDiff_const.mul (contDiff_posPow n)⟩

/-- Compactly supported `C^5` bump supported on `[2, 4]` with peak value `1` at `t = 3`. -/
private def probeBump (t : ℝ) : ℝ :=
  posPow 6 (t - 2) * posPow 6 (4 - t)

private theorem contDiff_probeBump : ContDiff ℝ 5 probeBump :=
  ((contDiff_posPow 5).comp (contDiff_id.sub contDiff_const)).mul
    ((contDiff_posPow 5).comp (contDiff_const.sub contDiff_id))

private theorem probeBump_nonneg (t : ℝ) : 0 ≤ probeBump t :=
  mul_nonneg (posPow_nonneg 6 _) (posPow_nonneg 6 _)

private theorem probeBump_eq_zero_of_le_two {t : ℝ} (ht : t ≤ 2) : probeBump t = 0 := by
  unfold probeBump
  rw [posPow_eq_zero (t := t - 2) (by linarith), zero_mul]

private theorem probeBump_eq_zero_of_four_le {t : ℝ} (ht : 4 ≤ t) : probeBump t = 0 := by
  unfold probeBump
  rw [posPow_eq_zero (t := 4 - t) (by linarith), mul_zero]

private theorem probeBump_three : probeBump 3 = 1 := by
  unfold probeBump
  rw [show (3 : ℝ) - 2 = 1 by norm_num, show (4 : ℝ) - 3 = 1 by norm_num,
    posPow_eq_pow zero_lt_one]
  norm_num

/-- Scalar profile `g(t) = t^2 + probeBump(t)`. -/
private def probeScalar (t : ℝ) : ℝ :=
  t ^ 2 + probeBump t

private theorem contDiff_probeScalar : ContDiff ℝ 5 probeScalar :=
  (contDiff_id.pow 2).add contDiff_probeBump

private theorem probeScalar_eq_sq_of_le_two {t : ℝ} (ht : t ≤ 2) :
    probeScalar t = t ^ 2 := by
  simp [probeScalar, probeBump_eq_zero_of_le_two ht]

private theorem probeScalar_eq_sq_of_four_le {t : ℝ} (ht : 4 ≤ t) :
    probeScalar t = t ^ 2 := by
  simp [probeScalar, probeBump_eq_zero_of_four_le ht]

private theorem deriv_probeScalar_eq_two_mul_of_le_two {t : ℝ} (ht : t ≤ 2) :
    deriv probeScalar t = 2 * t := by
  have hcont : Continuous (deriv probeScalar) :=
    contDiff_probeScalar.continuous_deriv (by norm_num)
  have hlt : ∀ s : ℝ, s < 2 → deriv probeScalar s = 2 * s := by
    intro s hs
    have hEq : probeScalar =ᶠ[𝓝 s] fun u ↦ u ^ 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun u hu ↦
        probeScalar_eq_sq_of_le_two (le_of_lt hu)
    simpa using (hasDerivAt_pow 2 s).congr_of_eventuallyEq hEq |>.deriv
  have htend : Tendsto (fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 : Tendsto (fun n : ℕ ↦ deriv probeScalar (t - 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (deriv probeScalar t)) := hcont.continuousAt.tendsto.comp htend
  have h2 : Tendsto (fun n : ℕ ↦ 2 * (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * t)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp htend
  have heq : (fun n : ℕ ↦ deriv probeScalar (t - 1 / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ 2 * (t - 1 / ((n : ℝ) + 1)) := by
    ext n
    apply hlt
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private theorem exists_lipschitz_deriv_probeScalar :
    ∃ L : ℝ, 0 < L ∧ ∀ s t : ℝ, ‖deriv probeScalar s - deriv probeScalar t‖ ≤ L * ‖s - t‖ := by
  have hcont2 : Continuous (fun t ↦ ‖deriv (deriv probeScalar) t‖) := by
    have h1 : ContDiff ℝ 1 (deriv probeScalar) := by
      have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) probeScalar :=
        contDiff_probeScalar.of_le (by norm_num)
      exact (contDiff_succ_iff_deriv.mp h2).2.2
    exact (h1.continuous_deriv le_rfl).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (2 : ℝ)) (b := 4)).bddAbove_image hcont2.continuousOn
  refine ⟨max 2 M, lt_of_lt_of_le (by norm_num) (le_max_left 2 M), ?_⟩
  have hbound : ∀ t : ℝ, ‖deriv (deriv probeScalar) t‖ ≤ max 2 M := by
    intro t
    by_cases ht2 : t < 2
    · have hEq : probeScalar =ᶠ[𝓝 t] fun u ↦ u ^ 2 :=
        Filter.eventually_of_mem (Iio_mem_nhds ht2) fun u hu ↦
          probeScalar_eq_sq_of_le_two (le_of_lt hu)
      have hd1 : deriv probeScalar =ᶠ[𝓝 t] fun u ↦ 2 * u :=
        (hEq.deriv).mono fun u hu ↦ by
          simpa using hu.trans (hasDerivAt_pow 2 u).deriv
      have hd2 : deriv (deriv probeScalar) t = 2 := by
        have := ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_of_eventuallyEq hd1
        simpa using this.deriv
      rw [hd2, Real.norm_of_nonneg (by norm_num)]
      exact le_max_left 2 M
    · by_cases ht4 : 4 < t
      · have hEq : probeScalar =ᶠ[𝓝 t] fun u ↦ u ^ 2 :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht4) fun u hu ↦
            probeScalar_eq_sq_of_four_le (le_of_lt hu)
        have hd1 : deriv probeScalar =ᶠ[𝓝 t] fun u ↦ 2 * u :=
          (hEq.deriv).mono fun u hu ↦ by
            simpa using hu.trans (hasDerivAt_pow 2 u).deriv
        have hd2 : deriv (deriv probeScalar) t = 2 := by
          have := ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_of_eventuallyEq hd1
          simpa using this.deriv
        rw [hd2, Real.norm_of_nonneg (by norm_num)]
        exact le_max_left 2 M
      · have hmem : t ∈ Set.Icc (2 : ℝ) 4 := ⟨not_lt.mp ht2, not_lt.mp ht4⟩
        exact (hM ⟨t, hmem, rfl⟩).trans (le_max_right 2 M)
  have hdiff : Differentiable ℝ (deriv probeScalar) := by
    have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) probeScalar :=
      contDiff_probeScalar.of_le (by norm_num)
    exact (contDiff_succ_iff_deriv.mp h2).2.2.differentiable one_ne_zero
  intro s t
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hdiff u)
    (fun u _ ↦ hbound u) (Set.mem_univ t) (Set.mem_univ s)

/-- Objective on `ℝ¹` for the probe-region counterexample. -/
private def probeFun (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  probeScalar (y 0)

private theorem contDiff_probeFun : ContDiff ℝ 5 probeFun :=
  contDiff_probeScalar.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

private theorem gradient_probeFun (y : EuclideanSpace ℝ (Fin 1)) :
    gradient probeFun y = deriv probeScalar (y 0) • EuclideanSpace.single (0 : Fin 1) 1 := by
  have hd : HasDerivAt probeScalar (deriv probeScalar (y 0)) (y 0) :=
    (contDiff_probeScalar.differentiable (by norm_num) (y 0)).hasDerivAt
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hf : HasFDerivAt probeFun
      ((deriv probeScalar (y 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y :=
    hd.comp_hasFDerivAt y hproj
  have hg : HasGradientAt probeFun
      (deriv probeScalar (y 0) • EuclideanSpace.single (0 : Fin 1) 1) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hf.congr_fderiv ?_
    ext v
    simp [EuclideanSpace.inner_single_left]
  exact hg.gradient

private theorem norm_fin1 (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private theorem dist_fin1 (y z : EuclideanSpace ℝ (Fin 1)) : dist y z = |y 0 - z 0| := by
  rw [dist_eq_norm, norm_fin1]
  rfl

private theorem sublevelSet_probeFun :
    sublevelSet probeFun 0 1 = {y : EuclideanSpace ℝ (Fin 1) | |y 0| ≤ 1} := by
  ext y
  simp only [mem_sublevelSet_iff, Set.mem_ofPred_eq, probeFun, PiLp.zero_apply,
    probeScalar_eq_sq_of_le_two (by norm_num : (0 : ℝ) ≤ 2), zero_pow (by norm_num : 2 ≠ 0),
    zero_add]
  constructor
  · intro hy
    have hsq : (y 0) ^ 2 ≤ 1 := by
      have hb := probeBump_nonneg (y 0)
      unfold probeScalar at hy
      linarith
    have h1 : |y 0| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (y 0)]
  · intro hy
    have hle2 : y 0 ≤ 2 := by linarith [(abs_le.mp hy).2]
    rw [probeScalar_eq_sq_of_le_two hle2]
    have h1 := abs_le.mp hy
    nlinarith

private theorem smoothRegion_probeFun :
    smoothRegion probeFun 0 1 1 = {y : EuclideanSpace ℝ (Fin 1) | |y 0| ≤ 2} := by
  ext y
  rw [mem_smoothRegion_iff, sublevelSet_probeFun, Set.mem_ofPred_eq]
  constructor
  · intro hy
    have hne : ({z : EuclideanSpace ℝ (Fin 1) | |z 0| ≤ 1}).Nonempty :=
      ⟨0, by simp⟩
    have hle : |y 0| - 1 ≤ Metric.infDist y {z : EuclideanSpace ℝ (Fin 1) | |z 0| ≤ 1} := by
      refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
      rw [Set.mem_ofPred_eq] at hz
      rw [dist_fin1]
      have htri : |y 0| - |z 0| ≤ |y 0 - z 0| := abs_sub_abs_le_abs_sub (y 0) (z 0)
      linarith
    linarith
  · intro hy
    let c : ℝ := max (-1) (min 1 (y 0))
    let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 c
    have hz : z ∈ {w : EuclideanSpace ℝ (Fin 1) | |w 0| ≤ 1} := by
      simp only [Set.mem_ofPred_eq, z, c]
      simp [abs_le]
    have hdist : dist y z ≤ 1 := by
      rw [dist_fin1]
      have hz0 : z 0 = c := by simp [z]
      rw [hz0]
      have hy' := abs_le.mp hy
      rw [abs_le]
      dsimp only [c]
      rcases le_total (y 0) (-1) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left h1]
        constructor <;> linarith
      · rcases le_total (y 0) 1 with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]
          constructor <;> linarith
        · rw [min_eq_left h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
          constructor <;> linarith
    exact (Metric.infDist_le_dist_of_mem hz).trans hdist

private theorem iteratedFDeriv_probeFun_eq_zero {j : ℕ} (hj3 : 3 ≤ j) (hj5 : j ≤ 5)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y 0 ≤ 2) :
    iteratedFDeriv ℝ j probeFun y = 0 := by
  let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (z 0) ^ 2
  have hq_zero : ∀ z : EuclideanSpace ℝ (Fin 1), iteratedFDeriv ℝ j q z = 0 := by
    have h3 : ∀ w : EuclideanSpace ℝ (Fin 1), iteratedFDeriv ℝ 3 q w = 0 := by
      have hf1 : fderiv ℝ q = fun w ↦ (2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext w v
        have hq_eq : q = (fun t : ℝ ↦ t ^ 2) ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := rfl
        have hfw : HasFDerivAt q ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w := by
          rw [hq_eq]
          have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w 0)
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w) := by
            simpa using hasDerivAt_pow 2 (w 0)
          exact hpow.comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
        rw [hfw.fderiv]
      have hf2 : fderiv ℝ (fderiv ℝ q) = fun _ ↦
          (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) := by
        rw [hf1]
        ext w u v
        have hlin : HasFDerivAt (fun a : EuclideanSpace ℝ (Fin 1) ↦
            (2 * a 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
            ((2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))) w := by
          have hsc : HasFDerivAt (fun a : EuclideanSpace ℝ (Fin 1) ↦ 2 * a 0)
              ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).const_mul 2
          refine (hsc.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).congr_fderiv ?_
          ext a b
          simp [smul_apply]
          ring
        rw [hlin.fderiv]
      intro w
      have h2const : ∀ a, iteratedFDeriv ℝ 2 q a = iteratedFDeriv ℝ 2 q 0 := by
        intro a
        ext m
        simp only [iteratedFDeriv_two_apply]
        have ha := congrFun hf2 a
        have h0 := congrFun hf2 0
        simp_all
      have hconst : fderiv ℝ (fun a ↦ iteratedFDeriv ℝ 2 q a) w = 0 := by
        rw [show (fun a ↦ iteratedFDeriv ℝ 2 q a) = fun _ ↦ iteratedFDeriv ℝ 2 q 0 from
          funext h2const, fderiv_const_apply]
      have h3eq : iteratedFDeriv ℝ 3 q w =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1)) ℝ).symm
            (fderiv ℝ (iteratedFDeriv ℝ 2 q) w) := by
        rw [iteratedFDeriv_succ_eq_comp_left]
        rfl
      rw [h3eq, hconst]
      ext m
      simp
    have hadd : ∀ m : ℕ, ∀ z : EuclideanSpace ℝ (Fin 1), iteratedFDeriv ℝ (3 + m) q z = 0 := by
      intro m
      induction m with
      | zero => exact h3
      | succ k ih =>
          intro z
          have hfun : iteratedFDeriv ℝ (3 + k) q = fun _ ↦ 0 := funext ih
          rw [show 3 + (k + 1) = (3 + k) + 1 by omega, iteratedFDeriv_succ_eq_comp_left]
          change (continuousMultilinearCurryLeftEquiv ℝ
              (fun _ : Fin (3 + k + 1) ↦ EuclideanSpace ℝ (Fin 1)) ℝ).symm
              (fderiv ℝ (iteratedFDeriv ℝ (3 + k) q) z) = 0
          rw [hfun, fderiv_const_apply]
          ext m
          simp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj3
    exact hadd m
  have hlt : ∀ z : EuclideanSpace ℝ (Fin 1), z 0 < 2 → iteratedFDeriv ℝ j probeFun z = 0 := by
    intro z hz
    have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 1) | w 0 < 2} :=
      isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    have hEq : probeFun =ᶠ[𝓝 z] q :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦
        probeScalar_eq_sq_of_le_two (le_of_lt hw)
    rw [(hEq.iteratedFDeriv ℝ j).eq_of_nhds, hq_zero z]
  have hcont : Continuous (iteratedFDeriv ℝ j probeFun) :=
    contDiff_probeFun.continuous_iteratedFDeriv (by exact_mod_cast hj5)
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
    y - (1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 1) 1
  have htend : Tendsto seq atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        atTop (𝓝 0) := by
      simpa [zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    simpa [seq] using tendsto_const_nhds.sub h0
  have hlim : Tendsto (fun n ↦ iteratedFDeriv ℝ j probeFun (seq n)) atTop
      (𝓝 (iteratedFDeriv ℝ j probeFun y)) :=
    hcont.continuousAt.tendsto.comp htend
  have hzero : (fun n ↦ iteratedFDeriv ℝ j probeFun (seq n)) = fun _ ↦ 0 := by
    refine funext fun n ↦ hlt _ ?_
    simp only [seq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    rw [hs0, mul_one]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private theorem isSphericalDesignVec_antipodal_fin1 (t : ℕ) :
    IsSphericalDesignVec t
      (![-(EuclideanSpace.single (0 : Fin 1) 1), EuclideanSpace.single (0 : Fin 1) 1]) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let u : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![-e₀, e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hu_norm : ∀ i : Fin 2, ‖u i‖ = 1 := by
    intro i
    fin_cases i <;> simp [u, e₀]
  rw [isSphericalDesignVec_iff]
  refine ⟨le_rfl, by norm_num, hu_norm, fun P _ ↦ ?_⟩
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ :=
    MvPolynomial.sphereEval P
  let negMap : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
  have hneg_cont : Continuous negMap :=
    ((LinearIsometryEquiv.neg ℝ).continuous.comp continuous_subtype_val).subtype_mk _
  have hg_cont : Continuous g := (MvPolynomial.sphereEval P).continuous
  have hmap :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).map negMap =
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) :=
    (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
  have hint_neg :
      ∫ v, g (negMap v) ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
        ∫ v, g v ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) := by
    have h := integral_map hneg_cont.measurable.aemeasurable
      (by rw [hmap]; exact hg_cont.aestronglyMeasurable)
    rw [hmap] at h
    exact h.symm
  let vpos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
  let vneg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-e₀, mem_sphere_zero_iff_norm.mpr (by simp [he₀_norm])⟩
  have hsum_const : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      g v + g (negMap v) = g vneg + g vpos := by
    intro v
    have hv_norm : |(v : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      rw [← norm_fin1, mem_sphere_zero_iff_norm.mp v.2]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hv_norm with hv1 | hvm1
    · have hv_eq : v = vpos := by
        apply Subtype.ext
        ext i
        fin_cases i
        simp [vpos, e₀, hv1]
      have hnv_eq : negMap v = vneg := by
        rw [hv_eq]
        apply Subtype.ext
        ext i
        fin_cases i
        change -((vpos : EuclideanSpace ℝ (Fin 1)) 0) = (vneg : EuclideanSpace ℝ (Fin 1)) 0
        simp [vpos, vneg, e₀]
      rw [hnv_eq, hv_eq, add_comm]
    · have hv_eq : v = vneg := by
        apply Subtype.ext
        ext i
        fin_cases i
        simp [vneg, e₀, hvm1]
      have hnv_eq : negMap v = vpos := by
        rw [hv_eq]
        apply Subtype.ext
        ext i
        fin_cases i
        change -((vneg : EuclideanSpace ℝ (Fin 1)) 0) = (vpos : EuclideanSpace ℝ (Fin 1)) 0
        simp [vpos, vneg, e₀]
      rw [hnv_eq, hv_eq]
  have hg_int : Integrable g
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hgn_int : Integrable (fun v ↦ g (negMap v))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) :=
    (hg_cont.comp hneg_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 :
      2 * ∫ v, g v ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
        g vneg + g vpos := by
    calc
      2 * ∫ v, g v ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
          = (∫ v, g v ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) +
              ∫ v, g (negMap v)
                ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) := by
            rw [hint_neg, two_mul]
      _ = ∫ v, (g v + g (negMap v))
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) :=
            (integral_add hg_int hgn_int).symm
      _ = ∫ _v, (g vneg + g vpos)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) :=
            integral_congr_ae (Filter.Eventually.of_forall hsum_const)
      _ = g vneg + g vpos := by
            rw [integral_const, probReal_univ, one_smul]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change ((2 : ℕ) : ℝ)⁻¹ *
      (MvPolynomial.eval (fun j ↦ (-e₀) j) P + MvPolynomial.eval (fun j ↦ e₀ j) P) =
    ∫ v, MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin 1)) j) P
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
  have h_lhs :
      MvPolynomial.eval (fun j ↦ (-e₀) j) P + MvPolynomial.eval (fun j ↦ e₀ j) P =
        g vneg + g vpos := by
    simp [g, MvPolynomial.sphereEval_apply, vneg, vpos]
  have h_rhs :
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin 1)) j) P
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
        ∫ v, g v ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp [g, MvPolynomial.sphereEval_apply]
  rw [h_lhs, h_rhs]
  push_cast
  linarith

/-- **Probe-region excursion counterexample**:
On `ℝ¹` with `p = 5`, `x₀ = 0`, `Δ₀ = 1`, `μ = 1`, there exist a `C^5` objective `f` with
`L`-Lipschitz gradient (`L > 0`) and finite derivative bounds on `\mathcal{M}(0, 1, 1)`, an
antipodal spherical `t`-design `u` (valid for every `t : ℕ`), and a boundary point
`x ∈ \mathcal{M}(0, 1, 1)` such that:
* `sublevelSet f 0 1 = {y | |y 0| ≤ 1}` and `smoothRegion f 0 1 1 = {y | |y 0| ≤ 2}`;
* `derivBound f 0 1 1 3 = 0` and `derivBound f 0 1 1 5 = 0`;
* the probe point `x + μ u₁` lies outside `\mathcal{M}(0, 1, 1)`;
* `‖designOracle u f 1 x - gradient f x‖ = 1 / 2 > 0 = (1 / 6) * 1² * derivBound f 0 1 1 3`. -/
theorem erratum_probe_region_counterexample :
    ∃ (L : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)),
      0 < L ∧
      IsSmoothObjective 5 L f ∧
      HasFiniteDerivBounds f 0 1 1 5 ∧
      sublevelSet f 0 1 = {y | |y 0| ≤ 1} ∧
      smoothRegion f 0 1 1 = {y | |y 0| ≤ 2} ∧
      derivBound f 0 1 1 3 = 0 ∧
      derivBound f 0 1 1 5 = 0 ∧
      (∀ t : ℕ, IsSphericalDesignVec t u) ∧
      x ∈ smoothRegion f 0 1 1 ∧
      x + (1 : ℝ) • u 1 ∉ smoothRegion f 0 1 1 ∧
      ‖designOracle u f 1 x - gradient f x‖ = 1 / 2 ∧
      (1 / 6 : ℝ) * (1 : ℝ) ^ 2 * derivBound f 0 1 1 3 <
        ‖designOracle u f 1 x - gradient f x‖ := by
  obtain ⟨L, hL_pos, hL_lip⟩ := exists_lipschitz_deriv_probeScalar
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let u : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![-e₀, e₀]
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hsmooth : IsSmoothObjective 5 L probeFun := by
    refine isSmoothObjective_of_lipschitz_grad (by norm_num) contDiff_probeFun ?_ hL_pos.le ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact add_nonneg (sq_nonneg _) (probeBump_nonneg _)
    · intro y₁ y₂
      rw [gradient_probeFun, gradient_probeFun, ← sub_smul, norm_smul,
        show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one, norm_fin1]
      exact hL_lip (y₁ 0) (y₂ 0)
  have hfin : HasFiniteDerivBounds probeFun 0 1 1 5 := by
    rw [hasFiniteDerivBounds_iff]
    intro j _ hj5
    have hK : IsCompact (smoothRegion probeFun 0 1 1) := by
      have heq : smoothRegion probeFun 0 1 1 =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
        rw [smoothRegion_probeFun]
        ext y
        simp [Metric.mem_closedBall, dist_eq_norm, norm_fin1]
      rw [heq]
      exact isCompact_closedBall 0 2
    have hcont : Continuous (fun y ↦ ‖iteratedFDeriv ℝ j probeFun y‖) :=
      (contDiff_probeFun.continuous_iteratedFDeriv (by exact_mod_cast hj5)).norm
    exact hK.bddAbove_image hcont.continuousOn
  have hM_zero : ∀ j : ℕ, 3 ≤ j → j ≤ 5 → derivBound probeFun 0 1 1 j = 0 := by
    intro j hj3 hj5
    rw [derivBound_def]
    have himg : ((fun y ↦ ‖iteratedFDeriv ℝ j probeFun y‖) ''
        smoothRegion probeFun 0 1 1) = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [smoothRegion_probeFun, Set.mem_ofPred_eq] at hy
        rw [iteratedFDeriv_probeFun_eq_zero hj3 hj5 (abs_le.mp hy).2, norm_zero]
      · rintro rfl
        refine ⟨0, ?_, ?_⟩
        · rw [smoothRegion_probeFun]; simp
        · rw [iteratedFDeriv_probeFun_eq_zero hj3 hj5 (by simp), norm_zero]
    rw [himg, csSup_singleton]
  have hM3 : derivBound probeFun 0 1 1 3 = 0 := hM_zero 3 le_rfl (by norm_num)
  have hM5 : derivBound probeFun 0 1 1 5 = 0 := hM_zero 5 (by norm_num) le_rfl
  have hx_mem : x ∈ smoothRegion probeFun 0 1 1 := by
    rw [smoothRegion_probeFun]
    simp [x]
  have hx_out : x + (1 : ℝ) • u 1 ∉ smoothRegion probeFun 0 1 1 := by
    rw [smoothRegion_probeFun]
    simp [x, u, e₀]
    norm_num
  have herr : ‖designOracle u probeFun 1 x - gradient probeFun x‖ = 1 / 2 := by
    have hgrad : gradient probeFun x = (4 : ℝ) • e₀ := by
      rw [gradient_probeFun]
      have hx0 : x 0 = 2 := by simp [x]
      rw [hx0, deriv_probeScalar_eq_two_mul_of_le_two le_rfl]
      change (2 * (2 : ℝ)) • e₀ = (4 : ℝ) • e₀
      norm_num
    have hcd : centralDiff probeFun 1 x e₀ = 9 / 2 := by
      rw [centralDiff_def]
      have hp : (x + (1 : ℝ) • e₀) 0 = 3 := by
        simp [x, e₀]; norm_num
      have hm : (x - (1 : ℝ) • e₀) 0 = 1 := by
        simp [x, e₀]; norm_num
      change (probeScalar ((x + (1 : ℝ) • e₀) 0) - probeScalar ((x - (1 : ℝ) • e₀) 0)) /
          (2 * 1) = 9 / 2
      rw [hp, hm, probeScalar, probeBump_three,
        probeScalar_eq_sq_of_le_two (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num
    have horacle : designOracle u probeFun 1 x = (9 / 2 : ℝ) • e₀ := by
      rw [designOracle_def]
      simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
        centralDiff_neg_dir, hcd, neg_smul, smul_neg, neg_neg, Nat.cast_one, Nat.cast_ofNat]
      rw [← add_smul, smul_smul]
      congr 1
      norm_num
    rw [horacle, hgrad, ← sub_smul, norm_smul, he₀_norm, mul_one]
    norm_num
  refine ⟨L, probeFun, u, x, hL_pos, hsmooth, hfin, sublevelSet_probeFun, smoothRegion_probeFun,
    hM3, hM5, isSphericalDesignVec_antipodal_fin1, hx_mem, hx_out, herr, ?_⟩
  rw [hM3, herr]
  norm_num

end ProbeRegionCounterexample

/-! ### 2. Unit-Sphere Oracle Sample-Complexity Counterexample -/

section AccuracySphereCounterexample

/-- Standard quadratic objective `f(y) = (1 / 2) ‖y‖²` on `ℝ^d`. -/
private def halfNormSq (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖y‖ ^ 2

private theorem contDiff_halfNormSq (d : ℕ) : ContDiff ℝ 3 (halfNormSq d) := by
  have h : ContDiff ℝ ⊤ (halfNormSq d) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  exact h.of_le (by norm_num)

private theorem hasFDerivAt_halfNormSq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (halfNormSq d) (innerSL ℝ y) y := by
  have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪z, z⟫)
      ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (y, y) ∘SL
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) y :=
    ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪z, z⟫) = halfNormSq d := by
    ext z
    simp [halfNormSq]
  rw [heq] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul, real_inner_comm,
    innerSL_apply_apply]
  ring

private theorem gradient_halfNormSq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    gradient (halfNormSq d) y = y := by
  have hg : HasGradientAt (halfNormSq d) y y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hasFDerivAt_halfNormSq y).congr_fderiv (by ext v; simp)
  exact hg.gradient

private theorem isSmoothObjective_halfNormSq (d : ℕ) :
    IsSmoothObjective 3 1 (halfNormSq d) := by
  refine isSmoothObjective_of_lipschitz_grad (by norm_num) (contDiff_halfNormSq d) ?_
    zero_le_one ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  · intro x y
    rw [gradient_halfNormSq, gradient_halfNormSq, one_mul]

private theorem hasFiniteDerivBounds_halfNormSq (d : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ) :
    HasFiniteDerivBounds (halfNormSq d) x₀ Δ₀ r 3 := by
  have hf1 : fderiv ℝ (halfNormSq d) = fun y ↦ innerSL ℝ y := by
    ext y v
    rw [(hasFDerivAt_halfNormSq y).fderiv]
  have h2const : ∀ y : EuclideanSpace ℝ (Fin d),
      iteratedFDeriv ℝ 2 (halfNormSq d) y = iteratedFDeriv ℝ 2 (halfNormSq d) 0 := by
    have hf2 : fderiv ℝ (fderiv ℝ (halfNormSq d)) = fun _ ↦ innerSL ℝ := by
      rw [hf1]
      ext y u v
      rw [(innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.fderiv]
    intro y
    ext m
    simp only [iteratedFDeriv_two_apply]
    have hy := congrFun hf2 y
    have h0 := congrFun hf2 0
    simp_all
  have h3zero : ∀ y : EuclideanSpace ℝ (Fin d), iteratedFDeriv ℝ 3 (halfNormSq d) y = 0 := by
    intro y
    have h3eq : iteratedFDeriv ℝ 3 (halfNormSq d) y =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d)) ℝ).symm
          (fderiv ℝ (iteratedFDeriv ℝ 2 (halfNormSq d)) y) := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      rfl
    have hfn : iteratedFDeriv ℝ 2 (halfNormSq d) = fun _ ↦ iteratedFDeriv ℝ 2 (halfNormSq d) 0 :=
      funext h2const
    rw [h3eq, hfn, fderiv_const_apply]
    ext m
    simp
  rw [hasFiniteDerivBounds_iff]
  intro j hj2 hj3
  have hj_cases : j = 2 ∨ j = 3 := by omega
  rcases hj_cases with rfl | rfl
  · refine ⟨‖iteratedFDeriv ℝ 2 (halfNormSq d) 0‖, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    dsimp only
    rw [h2const y]
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    dsimp only
    rw [h3zero y, norm_zero]

private theorem centralDiff_halfNormSq {d : ℕ} {μ : ℝ} (hμ : μ ≠ 0)
    (x v : EuclideanSpace ℝ (Fin d)) :
    centralDiff (halfNormSq d) μ x v = ⟪x, v⟫ := by
  rw [centralDiff_def]
  simp only [halfNormSq, norm_add_sq_real, norm_sub_sq_real, inner_smul_right]
  field_simp [hμ]
  ring

private theorem sphereOracle_halfNormSq_mse {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    {μ : ℝ} (hμ : μ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖sphereOracle (halfNormSq d) μ x u - gradient (halfNormSq d) x‖ ^ 2
        ∂NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m =
      (((d : ℝ) - 1) / (m : ℝ)) * ‖x‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial E := inferInstance
  have hfin : (Module.finrank ℝ E : ℝ) = (d : ℝ) := by
    simp [E]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ξ : Metric.sphere (0 : E) 1 → E := fun v ↦
    (d : ℝ) • (⟪x, (v : E)⟫ • (v : E))
  have hξ_cont : Continuous ξ := by
    have hin : Continuous (fun v : Metric.sphere (0 : E) 1 ↦ ⟪x, (v : E)⟫) :=
      Continuous.inner continuous_const continuous_subtype_val
    exact (continuous_const : Continuous (fun _ : Metric.sphere (0 : E) 1 ↦ (d : ℝ))).smul
      (hin.smul continuous_subtype_val)
  have hξ_lp : MemLp ξ 2 (uniformSphereMeasure E) := by
    refine MemLp.of_bound hξ_cont.aestronglyMeasurable ((d : ℝ) * ‖x‖)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg d), Real.norm_eq_abs, hv,
      mul_one]
    have hcs : |⟪x, (v : E)⟫| ≤ ‖x‖ := by
      simpa [hv] using abs_real_inner_le_norm x (v : E)
    exact mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg d)
  have hξ_mean : ∫ v : Metric.sphere (0 : E) 1, ξ v ∂uniformSphereMeasure E = x := by
    refine ext_inner_left ℝ fun w ↦ ?_
    rw [← innerSL_apply_apply ℝ w _,
      ← (innerSL ℝ w).integral_comp_comm (hξ_lp.integrable one_le_two)]
    have hlin : (fun v : Metric.sphere (0 : E) 1 ↦ innerSL ℝ w (ξ v)) =
        fun v : Metric.sphere (0 : E) 1 ↦ (d : ℝ) * (⟪x, (v : E)⟫ * ⟪w, (v : E)⟫) := by
      ext v
      simp only [ξ, innerSL_apply_apply, inner_smul_right]
    rw [hlin, integral_const_mul, integral_inner_mul_inner_uniformSphereMeasure, hfin,
      mul_div_cancel₀ _ hd_ne, real_inner_comm]
  have hξ_sq : ∫ v : Metric.sphere (0 : E) 1, ‖ξ v‖ ^ 2 ∂uniformSphereMeasure E =
      (d : ℝ) * ‖x‖ ^ 2 := by
    have hnorm : (fun v : Metric.sphere (0 : E) 1 ↦ ‖ξ v‖ ^ 2) =
        fun v : Metric.sphere (0 : E) 1 ↦ (d : ℝ) ^ 2 * (⟪x, (v : E)⟫ * ⟪x, (v : E)⟫) := by
      ext v
      have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      simp only [ξ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg d), Real.norm_eq_abs, hv,
        mul_one, mul_pow, sq_abs]
      ring
    rw [hnorm, integral_const_mul, integral_inner_mul_inner_uniformSphereMeasure, hfin,
      real_inner_self_eq_norm_sq]
    field_simp [hd_ne]
  have hξ_var : ∫ v : Metric.sphere (0 : E) 1, ‖ξ v - x‖ ^ 2 ∂uniformSphereMeasure E =
      ((d : ℝ) - 1) * ‖x‖ ^ 2 := by
    have hexp : (fun v : Metric.sphere (0 : E) 1 ↦ ‖ξ v - x‖ ^ 2) =
        fun v ↦ (‖ξ v‖ ^ 2 - 2 * ⟪x, ξ v⟫) + ‖x‖ ^ 2 := by
      ext v
      rw [norm_sub_sq_real, real_inner_comm]
    have h_int1 : Integrable (fun v ↦ ‖ξ v‖ ^ 2) (uniformSphereMeasure E) :=
      (hξ_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_int2 : Integrable (fun v ↦ 2 * ⟪x, ξ v⟫) (uniformSphereMeasure E) :=
      ((innerSL ℝ x).integrable_comp (hξ_lp.integrable one_le_two)).const_mul 2
    have h_int12 : Integrable (fun v ↦ ‖ξ v‖ ^ 2 - 2 * ⟪x, ξ v⟫) (uniformSphereMeasure E) :=
      h_int1.sub h_int2
    have h_inner : ∫ v, ⟪x, ξ v⟫ ∂uniformSphereMeasure E = ‖x‖ ^ 2 := by
      simp_rw [← innerSL_apply_apply ℝ x _]
      rw [(innerSL ℝ x).integral_comp_comm (hξ_lp.integrable one_le_two), hξ_mean,
        innerSL_apply_apply, real_inner_self_eq_norm_sq]
    rw [hexp, integral_add (f := fun v ↦ ‖ξ v‖ ^ 2 - 2 * ⟪x, ξ v⟫) (g := fun _ ↦ ‖x‖ ^ 2)
        h_int12 (integrable_const _),
      integral_sub h_int1 h_int2, integral_const_mul, hξ_sq, h_inner,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have horacle_eq : ∀ u : Fin m → Metric.sphere (0 : E) 1,
      sphereOracle (halfNormSq d) μ x u = (m : ℝ)⁻¹ • ∑ j : Fin m, ξ (u j) := by
    intro u
    rw [sphereOracle_def]
    simp_rw [centralDiff_halfNormSq hμ, ξ, ← Finset.smul_sum, smul_smul, div_eq_inv_mul]
  simp_rw [horacle_eq, gradient_halfNormSq]
  have hbatch :=
    NonsmoothOptimization.integral_norm_empiricalAvg_sub_mean_sq_uniformSphereBatchMeasure
      E hm hξ_lp
  rw [hξ_mean] at hbatch
  rw [hbatch, hξ_var]
  ring

/-- **Unit-sphere sample complexity counterexample**:
For every dimension `d ≥ 1` and nonzero smoothing radius `μ ≠ 0`, on `ℝ^d` the quadratic objective
`f(y) = (1 / 2) ‖y‖²` satisfies `IsSmoothObjective 3 1 f` and `HasFiniteDerivBounds f x₀ Δ₀ r 3`
for all `x₀, Δ₀, r`. At `x = e₀` (`‖∇f(x)‖ = 1 ≠ 0`), with `δ = 1 / 2` and `m = 4 d`, the
unit-sphere oracle satisfies relative RMSE strictly below `δ`, yet `m < (d + 1) / δ²`. -/
theorem erratum_accuracy_sphere_counterexample {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (m : ℕ),
      0 < δ ∧
      δ < 1 ∧
      0 < m ∧
      IsSmoothObjective 3 1 f ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ), HasFiniteDerivBounds f x₀ Δ₀ r 3) ∧
      ‖gradient f x‖ ≠ 0 ∧
      ∫ u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖sphereOracle f μ x u - gradient f x‖ ^ 2
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m =
        ((d : ℝ) - 1) / (m : ℝ) ∧
      Real.sqrt
          (∫ u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ‖sphereOracle f μ x u - gradient f x‖ ^ 2
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) /
          ‖gradient f x‖ < δ ∧
      (m : ℝ) < ((d : ℝ) + 1) / δ ^ 2 := by
  let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hgrad_norm : ‖gradient (halfNormSq d) x‖ = 1 := by
    rw [gradient_halfNormSq, hx_norm]
  have hm_pos : 0 < 4 * d := by omega
  have hmse :
      ∫ u : Fin (4 * d) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖sphereOracle (halfNormSq d) μ x u - gradient (halfNormSq d) x‖ ^ 2
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) (4 * d) =
        ((d : ℝ) - 1) / ((4 * d : ℕ) : ℝ) := by
    rw [sphereOracle_halfNormSq_mse hd hm_pos hμ x, hx_norm, one_pow, mul_one]
  refine ⟨halfNormSq d, x, 1 / 2, 4 * d, by norm_num, by norm_num, hm_pos,
    isSmoothObjective_halfNormSq d, hasFiniteDerivBounds_halfNormSq d, by rw [hgrad_norm]; norm_num,
    hmse, ?_, ?_⟩
  · rw [hmse, hgrad_norm, div_one]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : ((d : ℝ) - 1) / ((4 * d : ℕ) : ℝ) < (1 / 2 : ℝ) ^ 2 := by
      push_cast
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hnonneg : 0 ≤ ((d : ℝ) - 1) / ((4 * d : ℕ) : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact div_nonneg (by linarith) (by positivity)
    calc
      Real.sqrt (((d : ℝ) - 1) / ((4 * d : ℕ) : ℝ)) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt hnonneg hlt
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  · push_cast
    have hcalc : ((d : ℝ) + 1) / (1 / 2 : ℝ) ^ 2 = 4 * (d : ℝ) + 4 := by ring
    linarith

/-- Concrete `d = 2`, `μ = 1`, `δ = 1 / 2`, `m = 8` specialization of
`erratum_accuracy_sphere_counterexample`, where MSE equals `1 / 8`, relative RMSE equals
`√(1 / 8) < 1 / 2`, and `m = 8 < 12 = (2 + 1) / (1 / 2)²`. -/
theorem erratum_accuracy_sphere_counterexample_dim2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      IsSmoothObjective 3 1 f ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (Δ₀ r : ℝ), HasFiniteDerivBounds f x₀ Δ₀ r 3) ∧
      ‖gradient f x‖ = 1 ∧
      ∫ u : Fin 8 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖sphereOracle f 1 x u - gradient f x‖ ^ 2
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin 2)) 8 =
        1 / 8 ∧
      Real.sqrt
          (∫ u : Fin 8 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖sphereOracle f 1 x u - gradient f x‖ ^ 2
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin 2)) 8) /
          ‖gradient f x‖ < 1 / 2 ∧
      (8 : ℝ) < ((2 : ℝ) + 1) / (1 / 2 : ℝ) ^ 2 := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hmse :
      ∫ u : Fin 8 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖sphereOracle (halfNormSq 2) 1 x u - gradient (halfNormSq 2) x‖ ^ 2
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin 2)) 8 =
        1 / 8 := by
    rw [sphereOracle_halfNormSq_mse (d := 2) (m := 8) (by norm_num) (by norm_num) one_ne_zero x,
      hx_norm]
    norm_num
  refine ⟨halfNormSq 2, x, isSmoothObjective_halfNormSq 2, hasFiniteDerivBounds_halfNormSq 2,
    by rw [gradient_halfNormSq, hx_norm], hmse, ?_, by norm_num⟩
  rw [hmse, gradient_halfNormSq, hx_norm, div_one]
  calc
    Real.sqrt (1 / 8 : ℝ) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 1 / 2 := Real.sqrt_sq (by norm_num)

/-- Uniform small-`μ` unit-sphere sample complexity counterexample: for every `d ≥ 1`, with
`δ = 1 / 2` and `m = 4 d`, there exist `f` (`IsSmoothObjective 3 1 f`, global
`HasFiniteDerivBounds`) and `x` (`‖∇f(x)‖ = 1 ≠ 0`) such that for ALL `μ ∈ Set.Ioo (0 : ℝ) 1`,
the unit-sphere oracle attains relative RMSE strictly below `δ`, refuting `m ≥ (d + 1) / δ²`
even in the `μ → 0⁺` regime. -/
theorem erratum_accuracy_sphere_limit_counterexample {d : ℕ} (hd : 1 ≤ d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (m : ℕ),
      0 < δ ∧
      δ < 1 ∧
      0 < m ∧
      IsSmoothObjective 3 1 f ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ), HasFiniteDerivBounds f x₀ Δ₀ r 3) ∧
      ‖gradient f x‖ ≠ 0 ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) 1,
        Real.sqrt
            (∫ u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              ‖sphereOracle f μ x u - gradient f x‖ ^ 2
              ∂NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) /
            ‖gradient f x‖ < δ) ∧
      (m : ℝ) < ((d : ℝ) + 1) / δ ^ 2 := by
  let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hgrad_norm : ‖gradient (halfNormSq d) x‖ = 1 := by
    rw [gradient_halfNormSq, hx_norm]
  have hm_pos : 0 < 4 * d := by omega
  refine ⟨halfNormSq d, x, 1 / 2, 4 * d, by norm_num, by norm_num, hm_pos,
    isSmoothObjective_halfNormSq d, hasFiniteDerivBounds_halfNormSq d,
    by rw [hgrad_norm]; norm_num, ?_, ?_⟩
  · intro μ hμ
    have hmse :
        ∫ u : Fin (4 * d) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ‖sphereOracle (halfNormSq d) μ x u - gradient (halfNormSq d) x‖ ^ 2
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d))
              (4 * d) =
          ((d : ℝ) - 1) / ((4 * d : ℕ) : ℝ) := by
      rw [sphereOracle_halfNormSq_mse hd hm_pos hμ.1.ne' x, hx_norm, one_pow, mul_one]
    rw [hmse, hgrad_norm, div_one]
    have hlt : ((d : ℝ) - 1) / ((4 * d : ℕ) : ℝ) < (1 / 2 : ℝ) ^ 2 := by
      push_cast
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hnonneg : 0 ≤ ((d : ℝ) - 1) / ((4 * d : ℕ) : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact div_nonneg (by linarith) (by positivity)
    calc
      Real.sqrt (((d : ℝ) - 1) / ((4 * d : ℕ) : ℝ)) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt hnonneg hlt
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  · push_cast
    have hcalc : ((d : ℝ) + 1) / (1 / 2 : ℝ) ^ 2 = 4 * (d : ℝ) + 4 := by ring
    linarith

end AccuracySphereCounterexample

/-! ### 3. Local Lyapunov Decrease without Continuity or Invariance Counterexample -/

section ISSLASCounterexample

/-- Locally Lipschitz Lyapunov candidate `V(z) = (‖z‖ * max 0 (2 - ‖z‖))²` on `ℝ¹`. -/
private def lyapCounterV (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (‖z‖ * max 0 (2 - ‖z‖)) ^ 2

/-- Discontinuous discrete map `w(0) = 0`, `w(z) = 100 e₀` for `z ≠ 0` on `ℝ¹`. -/
private def lyapCounterW (z : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  if z = 0 then 0 else EuclideanSpace.single 0 (100 : ℝ)

private theorem locallyLipschitz_lyapCounterV : LocallyLipschitz lyapCounterV := by
  have hnorm : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖) :=
    lipschitzWith_one_norm
  have hcut : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ max (0 : ℝ) (2 - ‖z‖)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, max_comm 0 (2 - ‖x‖), max_comm 0 (2 - ‖y‖)]
    have h1 : |max (2 - ‖x‖) 0 - max (2 - ‖y‖) 0| ≤ |(2 - ‖x‖) - (2 - ‖y‖)| :=
      abs_max_sub_max_le_abs (2 - ‖x‖) (2 - ‖y‖) 0
    have h2 : |(2 - ‖x‖) - (2 - ‖y‖)| = |‖y‖ - ‖x‖| := by ring_nf
    calc
      |max (2 - ‖x‖) 0 - max (2 - ‖y‖) 0| ≤ |‖y‖ - ‖x‖| := by rw [← h2]; exact h1
      _ ≤ dist y x := abs_norm_sub_norm_le y x
      _ = dist x y := dist_comm y x
  intro z
  let C₁ : ℝ := ‖z‖ + 3
  let K : ℝ≥0 := ⟨4 * (‖z‖ + 1) * C₁, by positivity⟩
  refine ⟨K, Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx_lt : ‖x‖ ≤ ‖z‖ + 1 := by
    have h1 : dist x z < 1 := Metric.mem_ball.mp hx
    have h2 : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
    rw [dist_eq_norm] at h1
    linarith
  have hy_lt : ‖y‖ ≤ ‖z‖ + 1 := by
    have h1 : dist y z < 1 := Metric.mem_ball.mp hy
    have h2 : ‖y‖ - ‖z‖ ≤ ‖y - z‖ := norm_sub_norm_le y z
    rw [dist_eq_norm] at h1
    linarith
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ ‖u‖ * max (0 : ℝ) (2 - ‖u‖)
  have hgx_nn : 0 ≤ g x := mul_nonneg (norm_nonneg x) (le_max_left _ _)
  have hgy_nn : 0 ≤ g y := mul_nonneg (norm_nonneg y) (le_max_left _ _)
  have hcut_x : max (0 : ℝ) (2 - ‖x‖) ≤ 2 := max_le (by norm_num) (by linarith [norm_nonneg x])
  have hcut_y : max (0 : ℝ) (2 - ‖y‖) ≤ 2 := max_le (by norm_num) (by linarith [norm_nonneg y])
  have hgx_le : g x ≤ 2 * (‖z‖ + 1) := by
    calc g x ≤ ‖x‖ * 2 := mul_le_mul_of_nonneg_left hcut_x (norm_nonneg x)
      _ ≤ (‖z‖ + 1) * 2 := mul_le_mul_of_nonneg_right hx_lt (by norm_num)
      _ = 2 * (‖z‖ + 1) := by ring
  have hgy_le : g y ≤ 2 * (‖z‖ + 1) := by
    calc g y ≤ ‖y‖ * 2 := mul_le_mul_of_nonneg_left hcut_y (norm_nonneg y)
      _ ≤ (‖z‖ + 1) * 2 := mul_le_mul_of_nonneg_right hy_lt (by norm_num)
      _ = 2 * (‖z‖ + 1) := by ring
  have hg_diff : |g x - g y| ≤ C₁ * dist x y := by
    have hnx : |‖x‖ - ‖y‖| ≤ dist x y := by simpa [Real.dist_eq] using hnorm.dist_le_mul x y
    have hcx : |max (0 : ℝ) (2 - ‖x‖) - max (0 : ℝ) (2 - ‖y‖)| ≤ dist x y := by
      simpa [Real.dist_eq] using hcut.dist_le_mul x y
    have hid : g x - g y =
        (‖x‖ - ‖y‖) * max (0 : ℝ) (2 - ‖x‖) +
          ‖y‖ * (max (0 : ℝ) (2 - ‖x‖) - max (0 : ℝ) (2 - ‖y‖)) := by
      dsimp only [g]; ring
    calc |g x - g y|
        ≤ |(‖x‖ - ‖y‖) * max (0 : ℝ) (2 - ‖x‖)| +
            |‖y‖ * (max (0 : ℝ) (2 - ‖x‖) - max (0 : ℝ) (2 - ‖y‖))| := by
          rw [hid]; exact abs_add_le _ _
      _ = |‖x‖ - ‖y‖| * max (0 : ℝ) (2 - ‖x‖) +
            ‖y‖ * |max (0 : ℝ) (2 - ‖x‖) - max (0 : ℝ) (2 - ‖y‖)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) (2 - ‖x‖)),
            abs_of_nonneg (norm_nonneg y)]
      _ ≤ dist x y * 2 + (‖z‖ + 1) * dist x y := by
          gcongr
      _ = C₁ * dist x y := by dsimp only [C₁]; ring
  have hv_id : lyapCounterV x - lyapCounterV y = (g x + g y) * (g x - g y) := by
    simp only [lyapCounterV, g]; ring
  rw [Real.dist_eq, hv_id, abs_mul, abs_of_nonneg (add_nonneg hgx_nn hgy_nn)]
  have hsum : g x + g y ≤ 4 * (‖z‖ + 1) := by linarith
  calc (g x + g y) * |g x - g y| ≤ (4 * (‖z‖ + 1)) * (C₁ * dist x y) := by gcongr
    _ = (K : ℝ) * dist x y := by
      have hK : (K : ℝ) = 4 * (‖z‖ + 1) * C₁ := rfl
      rw [hK]
      ring

/-- **Local Lyapunov decrease without continuity or invariance counterexample**:
On `E = EuclideanSpace ℝ (Fin 1)` with equilibrium `z^e = 0` and radius `R = 1`, there exist a
locally Lipschitz function `V : E → ℝ`, a map `w : E → E` fixing `0`, and `K_∞`-functions
`α₁, α₂, α₃` satisfying all local Lyapunov inequalities on `closedBall 0 1`, yet `w` is not
locally asymptotically stable at `0`. -/
theorem erratum_iss_las_counterexample :
    ∃ (V : EuclideanSpace ℝ (Fin 1) → ℝ)
      (w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (α₁ α₂ α₃ : ℝ → ℝ),
      w 0 = 0 ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), 0 ≤ V z) ∧
      LocallyLipschitz V ∧
      ODE.IsClassKInf α₁ ∧
      ODE.IsClassKInf α₂ ∧
      ODE.IsClassKInf α₃ ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        α₁ ‖z‖ ≤ V z ∧ V z ≤ α₂ ‖z‖ ∧ V (w z) - V z ≤ -α₃ ‖z‖) ∧
      ¬ (∃ δ > (0 : ℝ), ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ z₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) δ,
          ∀ k : ℕ, ‖w^[k] z₀‖ ≤ β ‖z₀‖ k) := by
  let α₁ : ℝ → ℝ := fun r ↦ r ^ 2
  let α₂ : ℝ → ℝ := fun r ↦ 4 * r ^ 2
  let α₃ : ℝ → ℝ := fun r ↦ r ^ 2
  have hα₁ : ODE.IsClassKInf α₁ := ODE.isClassKInf_pow (by norm_num : 2 ≠ 0)
  have hα₂ : ODE.IsClassKInf α₂ :=
    (ODE.isClassKInf_mul_left (by norm_num : (0 : ℝ) < 4)).comp hα₁
  refine ⟨lyapCounterV, lyapCounterW, α₁, α₂, α₃, by simp [lyapCounterW],
    fun z ↦ sq_nonneg _, locallyLipschitz_lyapCounterV, hα₁, hα₂, hα₁, ?_, ?_⟩
  · intro z hz
    have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzn0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hmax : max (0 : ℝ) (2 - ‖z‖) = 2 - ‖z‖ := max_eq_right (by linarith)
    have hV : lyapCounterV z = (‖z‖ * (2 - ‖z‖)) ^ 2 := by
      simp [lyapCounterV, hmax]
    have hprod_le : ‖z‖ ≤ ‖z‖ * (2 - ‖z‖) := by nlinarith
    have hprod_ge : ‖z‖ * (2 - ‖z‖) ≤ 2 * ‖z‖ := by nlinarith
    have hlow : α₁ ‖z‖ ≤ lyapCounterV z := by
      rw [hV]
      dsimp [α₁]
      nlinarith
    have hhigh : lyapCounterV z ≤ α₂ ‖z‖ := by
      rw [hV]
      dsimp [α₂]
      nlinarith
    refine ⟨hlow, hhigh, ?_⟩
    by_cases hz0 : z = 0
    · subst hz0
      simp [lyapCounterW, lyapCounterV, α₃]
    · have hwz : lyapCounterW z = EuclideanSpace.single 0 (100 : ℝ) := by
        simp [lyapCounterW, hz0]
      have hVwz : lyapCounterV (lyapCounterW z) = 0 := by
        have hw_norm : ‖lyapCounterW z‖ = 100 := by
          rw [hwz, norm_fin1]
          simp
        rw [lyapCounterV, hw_norm]
        have hneg : max (0 : ℝ) (2 - 100) = 0 := max_eq_left (by norm_num)
        rw [hneg, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
      rw [hVwz, zero_sub]
      dsimp [α₃]
      linarith [hlow]
  · rintro ⟨δ, hδ, β, hβ, hbound⟩
    let r : ℝ := min (δ / 2) 1
    have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
    have hr_le : r ≤ δ := (min_le_left _ _).trans (by linarith)
    let z₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
    have hz₀_norm : ‖z₀‖ = r := by
      simp [z₀, Real.norm_of_nonneg hr_pos.le]
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      have : r = 0 := by simpa [h0] using hz₀_norm.symm
      linarith
    have hz₀_mem : z₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) δ := by
      simp [Metric.mem_closedBall, dist_zero_right, hz₀_norm, hr_le]
    have hiter : ∀ k : ℕ, lyapCounterW^[k + 1] z₀ = EuclideanSpace.single 0 (100 : ℝ) := by
      intro k
      induction k with
      | zero =>
          simp [lyapCounterW, hz₀_ne]
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          have h100 : (EuclideanSpace.single (0 : Fin 1) (100 : ℝ)) ≠ 0 := by
            intro h0
            have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
            simp at hval
          simp [lyapCounterW, h100]
    have h100_le : ∀ k : ℕ, (100 : ℝ) ≤ β ‖z₀‖ ((k + 1 : ℕ) : ℝ) := by
      intro k
      have hb := hbound z₀ hz₀_mem (k + 1)
      have hnorm_iter : ‖lyapCounterW^[k + 1] z₀‖ = 100 := by
        rw [hiter k, norm_fin1]
        simp
      rwa [hnorm_iter] at hb
    have htend_real : Tendsto (fun t : ℝ ↦ β ‖z₀‖ t) atTop (𝓝 0) :=
      (ODE.isClassKL_iff.mp hβ).2 ‖z₀‖ (norm_nonneg z₀) |>.2
    have htend_nat : Tendsto (fun k : ℕ ↦ β ‖z₀‖ ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      htend_real.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hev : ∀ᶠ k : ℕ in atTop, β ‖z₀‖ ((k + 1 : ℕ) : ℝ) < 100 :=
      htend_nat.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 100))
    obtain ⟨k, hk⟩ := hev.exists
    linarith [h100_le k]

end ISSLASCounterexample

end Papers.arxiv_2610_24373
