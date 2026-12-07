module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_25997.KernelEntropyBase

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Empirical Metric Entropy and Rational Approximation of the Normalized Laplace Kernel Class

Formalizes the empirical $L^2(\hat{P}_X)$ entropy, Hellinger-transform contraction, and uniform
rational convex-combination approximation results of Appendix C and Theorem 5.1 in Yifei Xiong,
Nianqiao Phyllis Ju, and Vinayak Rao, "Statistical Properties of Nonparametric MLE under Laplace
Noise" (`arXiv:2608.25997`), building on `Papers.arxiv_2608_25997.KernelEntropyBase`:

1. **Empirical $L^2(\hat{P}_X)$ entropy (Appendix C, Proposition C.3, Eq. (34))**:
   `empiricalEvalLinear`, `dist_empiricalEvalLinear`, `prop_entropy_bound_empirical`,
   `empiricalEvalLinear_mixtureRatio_mem_convexHull`, `memLp_mixtureRatio`.
2. **Hellinger-transform class and rational net (Theorem 5.1)**:
   `mixtureHellingerTransform`, `abs_mixtureHellingerTransform_le_one`,
   `abs_mixtureHellingerTransform_sub_le`, `hellingerTransformClass`,
   `prop_entropy_bound_hellingerTransform_empirical`, `exists_rational_approx_mixtureRatio`,
   `exists_rational_approx_hellingerTransform`.

## Source correspondence

* `main.tex` (`arXiv:2608.25997`, `CC BY 4.0`):
  - Appendix C, Proposition C.3, Eq. (34) (L1349–1395):
    `prop_entropy_bound_empirical` (transferred from `KernelEntropyBase`).
  - Hellinger-transform class, entropy transfer, and countable approximation in
    Theorem 5.1 (L1407–1435): `empiricalEvalLinear_mixtureRatio_mem_convexHull`,
    `mixtureHellingerTransform`, `abs_mixtureHellingerTransform_sub_le`,
    `hellingerTransformClass`, `prop_entropy_bound_hellingerTransform_empirical`,
    `exists_rational_approx_mixtureRatio`, `exists_rational_approx_hellingerTransform`.

## Formalization notes

The repaired convex-hull metric entropy theorem (Appendix C, Lemma C.2), its
counterexample witnesses, and the general $L^2(Q)$ kernel-class entropy bound are proved in
`Papers.arxiv_2608_25997.KernelEntropyBase`; this module establishes the empirical
$L^2(\hat{P}_X)$ transfer, Hellinger-transform entropy bound, and countable rational
approximation needed downstream.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2608_25997

/-! ### 4. Empirical $L^2(\hat{P}_X)$ entropy, Hellinger-transform class, and rational grid -/

section EmpiricalAndHellinger

/-- Linear scaled evaluation `f ↦ (n^{-1/2} f(X_i))_i` into `EuclideanSpace ℝ (Fin n)`. -/
def empiricalEvalLinear {n : ℕ} (X : Fin n → ℝ) : (ℝ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun f := WithLp.toLp 2 (fun i : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ * f (X i))
  map_add' f g := by
    ext i; simp [PiLp.add_apply, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext i; simp [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Coordinate formula for `empiricalEvalLinear`. -/
theorem empiricalEvalLinear_apply {n : ℕ} (X : Fin n → ℝ) (f : ℝ → ℝ) (i : Fin n) :
    empiricalEvalLinear X f i = (Real.sqrt (n : ℝ))⁻¹ * f (X i) := by rfl

/-- Exact distance preservation: `dist (empiricalEvalLinear X f) (empiricalEvalLinear X g)`
equals `ProbabilityTheory.empiricalL2Dist X f g`. -/
theorem dist_empiricalEvalLinear {n : ℕ} (X : Fin n → ℝ) (f g : ℝ → ℝ) :
    dist (empiricalEvalLinear X f) (empiricalEvalLinear X g) =
      ProbabilityTheory.empiricalL2Dist X f g := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, ProbabilityTheory.empiricalL2Dist_def,
    ProbabilityTheory.empiricalExpectation_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpos : (0 : ℝ) < n := by positivity
    congr 1
    rw [Fintype.card_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, empiricalEvalLinear_apply, empiricalEvalLinear_apply, Real.norm_eq_abs,
      sq_abs, ← mul_sub, mul_pow, inv_pow, Real.sq_sqrt hpos.le]

/-- Exact covering-number transfer between `EmpiricalL2 X` and `EuclideanSpace ℝ (Fin n)` via
`empiricalEvalLinear X`. -/
private lemma coveringNumber_toEmpiricalL2_eq_evalLinear {n : ℕ} (X : Fin n → ℝ)
    (ε : ℝ≥0) (S : Set (ℝ → ℝ)) :
    Metric.coveringNumber ε (ProbabilityTheory.toEmpiricalL2 X '' S) =
      Metric.coveringNumber ε (empiricalEvalLinear X '' S) := by
  let ψ : ProbabilityTheory.EmpiricalL2 X → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ empiricalEvalLinear X ((ProbabilityTheory.toEmpiricalL2 X).symm u)
  have hψ_dist : ∀ u v, dist (ψ u) (ψ v) = dist u v := fun u v ↦
    dist_empiricalEvalLinear X ((ProbabilityTheory.toEmpiricalL2 X).symm u)
      ((ProbabilityTheory.toEmpiricalL2 X).symm v)
  have himg : ψ '' (ProbabilityTheory.toEmpiricalL2 X '' S) = empiricalEvalLinear X '' S := by
    ext y; exact ⟨by rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩,
      by rintro ⟨f, hf, rfl⟩; exact ⟨ProbabilityTheory.toEmpiricalL2 X f, ⟨f, hf, rfl⟩, rfl⟩⟩
  rw [← himg]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun C hCsub ↦ le_iInf fun hCcov ↦ ?_
    have hchoose : ∀ y : EuclideanSpace ℝ (Fin n),
        ∃ u : ProbabilityTheory.EmpiricalL2 X,
          y ∈ C → u ∈ ProbabilityTheory.toEmpiricalL2 X '' S ∧ ψ u = y := fun y ↦ by
      by_cases hy : y ∈ C
      · obtain ⟨u, hu, rfl⟩ := hCsub hy; exact ⟨u, fun _ ↦ ⟨hu, rfl⟩⟩
      · exact ⟨0, fun h ↦ absurd h hy⟩
    choose g hg using hchoose
    have hg_sub : g '' C ⊆ ProbabilityTheory.toEmpiricalL2 X '' S := by
      rintro _ ⟨y, hy, rfl⟩; exact (hg y hy).1
    have hg_cov : Metric.IsCover ε (ProbabilityTheory.toEmpiricalL2 X '' S) (g '' C) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hCcov ⊢
      intro u hu
      obtain ⟨y, hyC, huy⟩ := Set.mem_iUnion₂.mp (hCcov ⟨u, hu, rfl⟩)
      refine Set.mem_iUnion₂.mpr ⟨g y, ⟨y, hyC, rfl⟩, Metric.mem_closedBall.mpr ?_⟩
      rw [← hψ_dist u (g y), (hg y hyC).2]
      exact Metric.mem_closedBall.mp huy
    exact (hg_cov.coveringNumber_le_encard hg_sub).trans (Set.encard_image_le g C)
  · refine le_iInf₂ fun C hCsub ↦ le_iInf fun hCcov ↦ ?_
    have hsub' : ψ '' C ⊆ ψ '' (ProbabilityTheory.toEmpiricalL2 X '' S) :=
      Set.image_mono hCsub
    have hcov' : Metric.IsCover ε (ψ '' (ProbabilityTheory.toEmpiricalL2 X '' S)) (ψ '' C) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hCcov ⊢
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨c, hcC, huc⟩ := Set.mem_iUnion₂.mp (hCcov hu)
      refine Set.mem_iUnion₂.mpr ⟨ψ c, ⟨c, hcC, rfl⟩, Metric.mem_closedBall.mpr ?_⟩
      rw [hψ_dist u c]
      exact Metric.mem_closedBall.mp huc
    exact (hcov'.coveringNumber_le_encard hsub').trans (Set.encard_image_le ψ C)

/-- Contraction lemma for internal covering numbers: if `T : S → T'` satisfies
`dist (T x) (T y) ≤ L * dist x y` with `L > 0`, then `N(L * ε, T '' S) ≤ N(ε, S)`. -/
private lemma coveringNumber_image_lipschitz_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {T : X → Y} {L : ℝ} (hL : 0 < L) {S : Set X}
    (hT : ∀ x ∈ S, ∀ y ∈ S, dist (T x) (T y) ≤ L * dist x y) {r : ℝ} (hr : 0 < r) :
    Metric.coveringNumber (Real.toNNReal (L * r)) (T '' S) ≤
      Metric.coveringNumber (Real.toNNReal r) S := by
  refine le_iInf₂ fun C hCsub ↦ le_iInf fun hCcov ↦ ?_
  have hsub' : T '' C ⊆ T '' S := Set.image_mono hCsub
  have hcov' : Metric.IsCover (Real.toNNReal (L * r)) (T '' S) (T '' C) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hCcov ⊢
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp (hCcov hx)
    refine Set.mem_iUnion₂.mpr ⟨T c, ⟨c, hcC, rfl⟩, Metric.mem_closedBall.mpr ?_⟩
    rw [Real.coe_toNNReal _ (mul_pos hL hr).le]
    have hxc' : dist x c ≤ r := by
      simpa [Real.coe_toNNReal r hr.le] using Metric.mem_closedBall.mp hxc
    exact (hT x hx c (hCsub hcC)).trans (mul_le_mul_of_nonneg_left hxc' hL.le)
  exact (hcov'.coveringNumber_le_encard hsub').trans (Set.encard_image_le T C)

/-- Empirical `L²(\hat{P}_X)` version of Appendix C, Proposition C.3: uniform in
`(a, b, g₀, n, X)` for every `γ > 0`. -/
theorem prop_entropy_bound_empirical :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, 0 < b →
      ∀ (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {n : ℕ} (X : Fin n → ℝ) {γ : ℝ},
      0 < γ →
      Metric.coveringNumber (Real.toNNReal γ)
          (ProbabilityTheory.toEmpiricalL2 X ''
            convexHull ℝ (normalizedKernelClass a b g₀)) ≠ ⊤ ∧
      Real.log ((Metric.coveringNumber (Real.toNNReal γ)
        (ProbabilityTheory.toEmpiricalL2 X ''
          convexHull ℝ (normalizedKernelClass a b g₀))).toNat : ℝ) ≤
        C * (entropyScale a b / γ) ^ (2 / 3 : ℝ) := by
  refine ⟨262144, by norm_num, fun {a b} hb g₀ {n} X {γ} hγ ↦ ?_⟩
  have ha : 0 ≤ a := by linarith [g₀.le]
  let φ : Set.Icc (-a) a → EuclideanSpace ℝ (Fin n) :=
    fun θ ↦ empiricalEvalLinear X (kernelRatio b g₀ (θ : ℝ))
  have himg_eq : empiricalEvalLinear X '' convexHull ℝ (normalizedKernelClass a b g₀) =
      convexHull ℝ (Set.range φ) := by
    rw [LinearMap.image_convexHull]
    congr 1; ext y
    simp only [Set.mem_image, mem_normalizedKernelClass_iff, Set.mem_range, φ]
    exact ⟨by rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩; exact ⟨⟨θ, hθ⟩, rfl⟩,
      by rintro ⟨θ, rfl⟩; exact ⟨kernelRatio b g₀ θ, ⟨θ, θ.2, rfl⟩, rfl⟩⟩
  rw [coveringNumber_toEmpiricalL2_eq_evalLinear, himg_eq]
  have hlip : ∀ θ₁ θ₂ : Set.Icc (-a) a,
      dist (φ θ₁) (φ θ₂) ≤ (b⁻¹ * Real.exp (2 * a / b)) * |(θ₁ : ℝ) - (θ₂ : ℝ)| := by
    intro θ₁ θ₂
    rw [show dist (φ θ₁) (φ θ₂) =
      ProbabilityTheory.empiricalL2Dist X (kernelRatio b g₀ θ₁) (kernelRatio b g₀ θ₂) from
      dist_empiricalEvalLinear X _ _]
    rw [ProbabilityTheory.empiricalL2Dist_def]
    have hsq : ProbabilityTheory.empiricalExpectation X
        (fun x ↦ (kernelRatio b g₀ θ₁ x - kernelRatio b g₀ θ₂ x) ^ 2) ≤
        ((b⁻¹ * Real.exp (2 * a / b)) * |(θ₁ : ℝ) - (θ₂ : ℝ)|) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [ProbabilityTheory.empiricalExpectation_of_isEmpty]; positivity
      · have hconst : ProbabilityTheory.empiricalExpectation X
            (fun _ ↦ ((b⁻¹ * Real.exp (2 * a / b)) * |(θ₁ : ℝ) - (θ₂ : ℝ)|) ^ 2) =
            ((b⁻¹ * Real.exp (2 * a / b)) * |(θ₁ : ℝ) - (θ₂ : ℝ)|) ^ 2 := by
          simp [ProbabilityTheory.empiricalExpectation_def, hn.ne']
        rw [← hconst]
        exact ProbabilityTheory.empiricalExpectation_mono fun i ↦ by
          have h1 := kernelRatio_lipschitz ha hb g₀ θ₁.2 θ₂.2 (X i)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hdiam : ∀ θ₁ θ₂ : Set.Icc (-a) a, dist (φ θ₁) (φ θ₂) ≤ Real.exp (2 * a / b) := by
    intro θ₁ θ₂
    rw [show dist (φ θ₁) (φ θ₂) =
      ProbabilityTheory.empiricalL2Dist X (kernelRatio b g₀ θ₁) (kernelRatio b g₀ θ₂) from
      dist_empiricalEvalLinear X _ _]
    rw [ProbabilityTheory.empiricalL2Dist_def]
    have hsq : ProbabilityTheory.empiricalExpectation X
        (fun x ↦ (kernelRatio b g₀ θ₁ x - kernelRatio b g₀ θ₂ x) ^ 2) ≤
        (Real.exp (2 * a / b)) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [ProbabilityTheory.empiricalExpectation_of_isEmpty]; positivity
      · have hconst : ProbabilityTheory.empiricalExpectation X
            (fun _ ↦ (Real.exp (2 * a / b)) ^ 2) = (Real.exp (2 * a / b)) ^ 2 := by
          simp [ProbabilityTheory.empiricalExpectation_def, hn.ne']
        rw [← hconst]
        exact ProbabilityTheory.empiricalExpectation_mono fun i ↦ by
          have h1 : |kernelRatio b g₀ θ₁ (X i) - kernelRatio b g₀ θ₂ (X i)| ≤
              Real.exp (2 * a / b) := abs_sub_le_iff.mpr
            ⟨by linarith [kernelRatio_le ha hb g₀ θ₁.2 (X i), kernelRatio_nonneg b g₀ θ₂ (X i)],
             by linarith [kernelRatio_le ha hb g₀ θ₂.2 (X i), kernelRatio_nonneg b g₀ θ₁ (X i)]⟩
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.exp_nonneg _))
  have hA : 0 < 2 * entropyScale a b := mul_pos two_pos (entropyScale_pos ha hb)
  have hcov : ∀ δ ∈ Set.Ioc 0 (2 * entropyScale a b),
      Metric.coveringNumber (Real.toNNReal δ) (Set.range φ) ≤
        (Nat.floor ((2 * entropyScale a b) / δ) : ℕ∞) :=
    fun _ hδ ↦ coveringNumber_lipschitz_Icc_le ha hb φ hlip hdiam hδ
  by_cases hle : γ ≤ 2 * entropyScale a b
  · refine ⟨Metric.coveringNumber_convexHull_ne_top hA hcov ⟨hγ, hle⟩, ?_⟩
    have hlog := Metric.log_coveringNumber_convexHull_le hA hcov ⟨hγ, hle⟩
    have h2pow : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)).trans_eq
        (Real.rpow_one 2)
    have hrpow : (2 * entropyScale a b / γ) ^ (2 / 3 : ℝ) =
        (2 : ℝ) ^ (2 / 3 : ℝ) * (entropyScale a b / γ) ^ (2 / 3 : ℝ) := by
      rw [mul_div_assoc, Real.mul_rpow zero_le_two (div_pos (entropyScale_pos ha hb) hγ).le]
    rw [hrpow] at hlog
    have hnonneg : 0 ≤ (entropyScale a b / γ) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg (div_pos (entropyScale_pos ha hb) hγ).le _
    exact hlog.trans (by nlinarith)
  · have hge : 2 * entropyScale a b ≤ γ := le_of_not_ge hle
    have h1 := Metric.coveringNumber_convexHull_le_one hA hcov hge
    have hne : Metric.coveringNumber (Real.toNNReal γ) (convexHull ℝ (Set.range φ)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENat.one_ne_top h1
    refine ⟨hne, ?_⟩
    have htoNat : (Metric.coveringNumber (Real.toNNReal γ) (convexHull ℝ (Set.range φ))).toNat ≤
        1 := ENat.natCast_le_natCast.mp ((ENat.natCast_toNat hne).symm ▸ h1)
    have hlog0 : Real.log ((Metric.coveringNumber (Real.toNNReal γ)
        (convexHull ℝ (Set.range φ))).toNat : ℝ) ≤ 0 :=
      Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast htoNat)
    exact hlog0.trans (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (div_pos (entropyScale_pos ha hb) hγ).le _))

/-- Finite-sample convex-hull membership: on any sample `X : Fin n → ℝ`, the density ratio vector
`(m_g(X_i) / m_{g₀}(X_i))_i` lies in `convexHull ℝ (empiricalEvalLinear X '' 𝒦_{a,b})` for every
`g ∈ 𝒫([-a, a])`. -/
theorem empiricalEvalLinear_mixtureRatio_mem_convexHull {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {n : ℕ} (X : Fin n → ℝ) :
    empiricalEvalLinear X (fun x ↦ mixtureDensity b g x / mixtureDensity b g₀ x) ∈
      convexHull ℝ (empiricalEvalLinear X '' normalizedKernelClass a b g₀) := by
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ empiricalEvalLinear X (kernelRatio b g₀ θ)
  let K : Set (EuclideanSpace ℝ (Fin n)) := v '' Set.Icc (-a) a
  have hK_eq : empiricalEvalLinear X '' normalizedKernelClass a b g₀ = K := by
    ext y; simp [K, v]
  rw [hK_eq]
  have hv_cont : Continuous v := by
    have hpi : Continuous (fun θ (i : Fin n) ↦
        (Real.sqrt (n : ℝ))⁻¹ * kernelRatio b g₀ θ (X i)) := by
      simp_rw [kernelRatio_def]
      exact continuous_pi fun i ↦ continuous_const.mul
        (((continuous_laplaceKernel b).comp (continuous_const.sub continuous_id)).div_const
          (mixtureDensity b g₀ (X i)))
    exact (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.symm.continuous.comp hpi
  have hC_comp : IsCompact (convexHull ℝ K) := IsCompact.convexHull (isCompact_Icc.image hv_cont)
  by_contra hnot
  obtain ⟨L, u, hL1, hL2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ K)
    hC_comp.isClosed hnot
  have hv_int : Integrable v g.toMeasure := by
    refine Integrable.of_bound hv_cont.measurable.aestronglyMeasurable
      (Real.exp (2 * a / b) + 1) ?_
    filter_upwards [g.ae_mem_Icc] with θ hθ
    have hnorm : ‖v θ‖ = ProbabilityTheory.empiricalL2Dist X (kernelRatio b g₀ θ) 0 := by
      have := dist_empiricalEvalLinear X (kernelRatio b g₀ θ) 0
      simpa [v, dist_zero_right] using this
    rw [hnorm, ProbabilityTheory.empiricalL2Dist_def]
    have hsq : ProbabilityTheory.empiricalExpectation X (fun x ↦ (kernelRatio b g₀ θ x - 0) ^ 2) ≤
        (Real.exp (2 * a / b)) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [ProbabilityTheory.empiricalExpectation_of_isEmpty]; positivity
      · have hconst : ProbabilityTheory.empiricalExpectation X
            (fun _ ↦ (Real.exp (2 * a / b)) ^ 2) = (Real.exp (2 * a / b)) ^ 2 := by
          simp [ProbabilityTheory.empiricalExpectation_def, hn.ne']
        rw [← hconst]
        exact ProbabilityTheory.empiricalExpectation_mono fun i ↦ by
          simpa using pow_le_pow_left₀ (kernelRatio_nonneg b g₀ θ (X i))
            (kernelRatio_le ha hb g₀ hθ (X i)) 2
    exact ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.exp_nonneg _))).trans (by linarith)
  have hint_eq : ∫ θ, v θ ∂g.toMeasure =
      empiricalEvalLinear X (fun x ↦ mixtureDensity b g x / mixtureDensity b g₀ x) := by
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
      WithLp.linearEquiv 2 ℝ (Fin n → ℝ) |>.toContinuousLinearEquiv
    apply e.injective
    have he_int : e (∫ θ, v θ ∂g.toMeasure) = ∫ θ, e (v θ) ∂g.toMeasure :=
      (e.toContinuousLinearMap.integral_comp_comm hv_int).symm
    rw [he_int]
    ext i
    have hv_pi : ∀ j : Fin n, Integrable (fun θ ↦ e (v θ) j) g.toMeasure :=
      integrable_pi_iff.mp (e.toContinuousLinearMap.integrable_comp hv_int)
    rw [MeasureTheory.eval_integral hv_pi i]
    have he_v : ∀ θ, e (v θ) i =
        (Real.sqrt (n : ℝ))⁻¹ * (laplaceKernel b (X i - θ) / mixtureDensity b g₀ (X i)) :=
      fun θ ↦ by rw [← kernelRatio_def b g₀ θ (X i)]; rfl
    simp_rw [he_v]
    rw [integral_const_mul, integral_div]
    simp only [mixtureDensity_def]
    rfl
  have hL_eq : L (empiricalEvalLinear X (fun x ↦ mixtureDensity b g x / mixtureDensity b g₀ x)) =
      ∫ θ, L (v θ) ∂g.toMeasure := by
    rw [← hint_eq]; exact (L.integral_comp_comm hv_int).symm
  have hae_le : ∀ᵐ θ ∂g.toMeasure, u ≤ L (v θ) := by
    filter_upwards [g.ae_mem_Icc] with θ hθ
    exact (hL2 (v θ) (subset_convexHull ℝ K ⟨θ, hθ, rfl⟩)).le
  linarith [hL_eq, hL1, show u ≤ ∫ θ, L (v θ) ∂g.toMeasure from by
    simpa using integral_mono_ae (integrable_const u) (L.integrable_comp hv_int) hae_le]

/-- Mixture density ratio `x ↦ m_g(x) / m_{g₀}(x)` belongs to `L²(Q)` for any probability measure
`Q` on `ℝ`. -/
theorem memLp_mixtureRatio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    MemLp (fun x ↦ mixtureDensity b g x / mixtureDensity b g₀ x) 2 Q :=
  MemLp.of_bound
    ((continuous_mixtureDensity b g).div (continuous_mixtureDensity b g₀)
      (fun x ↦ (mixtureDensity_pos hb g₀ x).ne')).measurable.aestronglyMeasurable
    (Real.exp (2 * a / b))
    (ae_of_all Q fun x ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (mixtureDensity_nonneg b g x)
        (mixtureDensity_nonneg b g₀ x))]
      exact mixtureDensity_ratio_le ha hb g g₀ x)

/-- Hellinger-transform function `ψ_g(x) = (m_g(x) - m_{g₀}(x)) / (m_g(x) + m_{g₀}(x))` used in
Theorem 5.1 (L1409). -/
def mixtureHellingerTransform {a : ℝ} (b : ℝ)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) : ℝ :=
  (mixtureDensity b g x - mixtureDensity b g₀ x) /
    (mixtureDensity b g x + mixtureDensity b g₀ x)

/-- Definitional unfolding of `mixtureHellingerTransform`. -/
theorem mixtureHellingerTransform_def {a : ℝ} (b : ℝ)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureHellingerTransform b g g₀ x =
      (mixtureDensity b g x - mixtureDensity b g₀ x) /
        (mixtureDensity b g x + mixtureDensity b g₀ x) := by rfl

/-- Equivalent formula `ψ_g(x) = 2 m_g(x) / (m_g(x) + m_{g₀}(x)) - 1`. -/
theorem mixtureHellingerTransform_eq_two_mul_div_sub_one {a b : ℝ} (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureHellingerTransform b g g₀ x =
      2 * mixtureDensity b g x / (mixtureDensity b g x + mixtureDensity b g₀ x) - 1 := by
  have hpos : 0 < mixtureDensity b g x + mixtureDensity b g₀ x :=
    add_pos (mixtureDensity_pos hb g x) (mixtureDensity_pos hb g₀ x)
  rw [mixtureHellingerTransform_def]; field_simp [hpos.ne']; ring

/-- Uniform bound `|ψ_g(x)| ≤ 1` for `b > 0`. -/
theorem abs_mixtureHellingerTransform_le_one {a b : ℝ} (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    |mixtureHellingerTransform b g g₀ x| ≤ 1 := by
  have h1 := mixtureDensity_pos hb g x
  have h2 := mixtureDensity_pos hb g₀ x
  rw [mixtureHellingerTransform_def, abs_div, abs_of_pos (add_pos h1 h2),
    div_le_one (add_pos h1 h2)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pointwise contraction (`main.tex` L1418):
`|ψ_{g₁}(x) - ψ_{g₂}(x)| ≤ 2 * |m_{g₁}(x) / m_{g₀}(x) - m_{g₂}(x) / m_{g₀}(x)|`. -/
theorem abs_mixtureHellingerTransform_sub_le {a b : ℝ} (hb : 0 < b)
    (g₁ g₂ g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    |mixtureHellingerTransform b g₁ g₀ x - mixtureHellingerTransform b g₂ g₀ x| ≤
      2 * |mixtureDensity b g₁ x / mixtureDensity b g₀ x -
        mixtureDensity b g₂ x / mixtureDensity b g₀ x| := by
  have h1 := mixtureDensity_pos hb g₁ x
  have h2 := mixtureDensity_pos hb g₂ x
  have h0 := mixtureDensity_pos hb g₀ x
  have hsum1 : 0 < mixtureDensity b g₁ x + mixtureDensity b g₀ x := add_pos h1 h0
  have hsum2 : 0 < mixtureDensity b g₂ x + mixtureDensity b g₀ x := add_pos h2 h0
  have hid : mixtureHellingerTransform b g₁ g₀ x - mixtureHellingerTransform b g₂ g₀ x =
      (2 * mixtureDensity b g₀ x * (mixtureDensity b g₁ x - mixtureDensity b g₂ x)) /
        ((mixtureDensity b g₁ x + mixtureDensity b g₀ x) *
          (mixtureDensity b g₂ x + mixtureDensity b g₀ x)) := by
    rw [mixtureHellingerTransform_def, mixtureHellingerTransform_def]
    field_simp [hsum1.ne', hsum2.ne']; ring
  rw [hid, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos h0,
    abs_of_pos (mul_pos hsum1 hsum2), ← sub_div, abs_div, abs_of_pos h0]
  have hden : mixtureDensity b g₀ x * mixtureDensity b g₀ x ≤
      (mixtureDensity b g₁ x + mixtureDensity b g₀ x) *
        (mixtureDensity b g₂ x + mixtureDensity b g₀ x) :=
    mul_le_mul (by linarith) (by linarith) h0.le hsum1.le
  calc 2 * mixtureDensity b g₀ x * |mixtureDensity b g₁ x - mixtureDensity b g₂ x| /
        ((mixtureDensity b g₁ x + mixtureDensity b g₀ x) *
          (mixtureDensity b g₂ x + mixtureDensity b g₀ x))
      ≤ 2 * mixtureDensity b g₀ x * |mixtureDensity b g₁ x - mixtureDensity b g₂ x| /
        (mixtureDensity b g₀ x * mixtureDensity b g₀ x) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos h0 h0) hden
    _ = 2 * (|mixtureDensity b g₁ x - mixtureDensity b g₂ x| / mixtureDensity b g₀ x) := by
        field_simp [h0.ne']

/-- Hellinger-transform function class `Ψ_{a,b} = { ψ_g : g ∈ 𝒫([-a, a]) }`. -/
def hellingerTransformClass (a b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Set (ℝ → ℝ) :=
  Set.range (fun g : MeasureTheory.WassersteinIcc 1 (-a) a ↦ mixtureHellingerTransform b g g₀)

/-- Definitional unfolding of `hellingerTransformClass`. -/
theorem hellingerTransformClass_def (a b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    hellingerTransformClass a b g₀ =
      Set.range (fun g : MeasureTheory.WassersteinIcc 1 (-a) a ↦
        mixtureHellingerTransform b g g₀) := by rfl

/-- Membership characterization for `hellingerTransformClass`. -/
@[simp]
theorem mem_hellingerTransformClass_iff {a b : ℝ} {g₀ : MeasureTheory.WassersteinIcc 1 (-a) a}
    {f : ℝ → ℝ} :
    f ∈ hellingerTransformClass a b g₀ ↔
      ∃ g : MeasureTheory.WassersteinIcc 1 (-a) a, mixtureHellingerTransform b g g₀ = f := by
  simp [hellingerTransformClass_def]

/-- Empirical `L²(\hat{P}_X)` entropy bound for `hellingerTransformClass a b g₀`:
uniform in `(a, b, g₀, n, X)` for every `γ > 0` (`main.tex` L1423–1435). -/
theorem prop_entropy_bound_hellingerTransform_empirical :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, 0 < b →
      ∀ (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {n : ℕ} (X : Fin n → ℝ) {γ : ℝ},
      0 < γ →
      Metric.coveringNumber (Real.toNNReal γ)
          (ProbabilityTheory.toEmpiricalL2 X '' hellingerTransformClass a b g₀) ≠ ⊤ ∧
      Real.log ((Metric.coveringNumber (Real.toNNReal γ)
        (ProbabilityTheory.toEmpiricalL2 X '' hellingerTransformClass a b g₀)).toNat : ℝ) ≤
        C * (entropyScale a b / γ) ^ (2 / 3 : ℝ) := by
  obtain ⟨C₀, hC₀, hconv⟩ := prop_entropy_bound_empirical
  refine ⟨4 * C₀, by positivity, fun {a b} hb g₀ {n} X {γ} hγ ↦ ?_⟩
  have ha : 0 ≤ a := by linarith [g₀.le]
  let S_rat : Set (EuclideanSpace ℝ (Fin n)) :=
    Set.range (fun g : MeasureTheory.WassersteinIcc 1 (-a) a ↦
      empiricalEvalLinear X (fun x ↦ mixtureDensity b g x / mixtureDensity b g₀ x))
  let S_psi : Set (EuclideanSpace ℝ (Fin n)) :=
    empiricalEvalLinear X '' hellingerTransformClass a b g₀
  rw [coveringNumber_toEmpiricalL2_eq_evalLinear]
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ WithLp.toLp 2 (fun i : Fin n ↦
      let r : ℝ := Real.sqrt (n : ℝ) * u i
      (Real.sqrt (n : ℝ))⁻¹ * ((r - 1) / (r + 1)))
  have hΦ_apply : ∀ g : MeasureTheory.WassersteinIcc 1 (-a) a,
      Φ (empiricalEvalLinear X (fun x ↦ mixtureDensity b g x / mixtureDensity b g₀ x)) =
        empiricalEvalLinear X (mixtureHellingerTransform b g g₀) := by
    intro g; ext i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    · have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h0 := mixtureDensity_pos hb g₀ (X i)
      have h1 := mixtureDensity_pos hb g (X i)
      change (Real.sqrt (n : ℝ))⁻¹ *
          ((Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ *
            (mixtureDensity b g (X i) / mixtureDensity b g₀ (X i))) - 1) /
          (Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ *
            (mixtureDensity b g (X i) / mixtureDensity b g₀ (X i))) + 1)) =
        (Real.sqrt (n : ℝ))⁻¹ * mixtureHellingerTransform b g g₀ (X i)
      rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul, mixtureHellingerTransform_def]
      congr 1
      have hsum : 0 < mixtureDensity b g (X i) + mixtureDensity b g₀ (X i) := add_pos h1 h0
      field_simp [h0.ne', hsum.ne']
  have hS_psi_eq : S_psi = Φ '' S_rat := by
    ext y; simp only [S_psi, S_rat, Set.mem_image, mem_hellingerTransformClass_iff, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨_, ⟨g, rfl⟩, hΦ_apply g⟩,
      by rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨_, ⟨g, rfl⟩, (hΦ_apply g).symm⟩⟩
  have hΦ_lip : ∀ u ∈ S_rat, ∀ v ∈ S_rat, dist (Φ u) (Φ v) ≤ 2 * dist u v := by
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
    rw [hΦ_apply g₁, hΦ_apply g₂, dist_empiricalEvalLinear, dist_empiricalEvalLinear,
      ProbabilityTheory.empiricalL2Dist_def, ProbabilityTheory.empiricalL2Dist_def]
    have hsq : ProbabilityTheory.empiricalExpectation X
        (fun x ↦ (mixtureHellingerTransform b g₁ g₀ x - mixtureHellingerTransform b g₂ g₀ x) ^ 2) ≤
        4 * ProbabilityTheory.empiricalExpectation X
          (fun x ↦ (mixtureDensity b g₁ x / mixtureDensity b g₀ x -
            mixtureDensity b g₂ x / mixtureDensity b g₀ x) ^ 2) := by
      rw [← ProbabilityTheory.empiricalExpectation_const_mul]
      exact ProbabilityTheory.empiricalExpectation_mono fun i ↦ by
        have h1 := abs_mixtureHellingerTransform_sub_le hb g₁ g₂ g₀ (X i)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
        simpa [sq_abs] using h2
    calc Real.sqrt (ProbabilityTheory.empiricalExpectation X _)
        ≤ Real.sqrt (4 * ProbabilityTheory.empiricalExpectation X _) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt (ProbabilityTheory.empiricalExpectation X _) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hS_rat_sub :
      S_rat ⊆ convexHull ℝ (empiricalEvalLinear X '' normalizedKernelClass a b g₀) := by
    rintro _ ⟨g, rfl⟩
    exact empiricalEvalLinear_mixtureRatio_mem_convexHull ha hb g g₀ X
  have hcov_chain : Metric.coveringNumber (Real.toNNReal γ) S_psi ≤
      Metric.coveringNumber (Real.toNNReal (γ / 4))
        (ProbabilityTheory.toEmpiricalL2 X '' convexHull ℝ (normalizedKernelClass a b g₀)) := by
    rw [hS_psi_eq, coveringNumber_toEmpiricalL2_eq_evalLinear, LinearMap.image_convexHull]
    have h1 := coveringNumber_image_lipschitz_le two_pos hΦ_lip (r := γ / 2) (half_pos hγ)
    rw [show 2 * (γ / 2) = γ by ring] at h1
    have h2 := Metric.coveringNumber_subset_le (ε := Real.toNNReal (γ / 2)) hS_rat_sub
    have hdiv : Real.toNNReal (γ / 2) / 2 = Real.toNNReal (γ / 4) := by
      ext; rw [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ (half_pos hγ).le,
        Real.coe_toNNReal _ (by positivity)]; ring
    rw [hdiv] at h2
    exact h1.trans h2
  obtain ⟨hne_conv, hlog_conv⟩ := hconv hb g₀ X (γ := γ / 4) (by positivity)
  have hne_psi : Metric.coveringNumber (Real.toNNReal γ) S_psi ≠ ⊤ :=
    ne_top_of_le_ne_top hne_conv hcov_chain
  refine ⟨hne_psi, ?_⟩
  have hpsi_ne : S_psi.Nonempty := ⟨empiricalEvalLinear X (mixtureHellingerTransform b g₀ g₀),
    ⟨mixtureHellingerTransform b g₀ g₀, ⟨g₀, rfl⟩, rfl⟩⟩
  have hpos_psi : 0 < ((Metric.coveringNumber (Real.toNNReal γ) S_psi).toNat : ℝ) :=
    Nat.cast_pos.mpr (Nat.cast_lt.mp (ENat.natCast_toNat hne_psi ▸
      Metric.coveringNumber_pos_iff.mpr hpsi_ne))
  have htoNat : (Metric.coveringNumber (Real.toNNReal γ) S_psi).toNat ≤
      (Metric.coveringNumber (Real.toNNReal (γ / 4))
        (ProbabilityTheory.toEmpiricalL2 X ''
          convexHull ℝ (normalizedKernelClass a b g₀))).toNat :=
    ENat.natCast_le_natCast.mp
      (by rw [ENat.natCast_toNat hne_psi, ENat.natCast_toNat hne_conv]; exact hcov_chain)
  have h4pow : (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num)).trans_eq
      (Real.rpow_one 4)
  have hrpow : (entropyScale a b / (γ / 4)) ^ (2 / 3 : ℝ) =
      (4 : ℝ) ^ (2 / 3 : ℝ) * (entropyScale a b / γ) ^ (2 / 3 : ℝ) := by
    rw [show entropyScale a b / (γ / 4) = 4 * (entropyScale a b / γ) by ring,
      Real.mul_rpow (by norm_num) (div_pos (entropyScale_pos ha hb) hγ).le]
  have hlog1 := (Real.log_le_log hpos_psi (Nat.cast_le.mpr htoNat)).trans hlog_conv
  rw [hrpow] at hlog1
  have hnonneg : 0 ≤ (entropyScale a b / γ) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (div_pos (entropyScale_pos ha hb) hγ).le _
  calc Real.log ((Metric.coveringNumber (Real.toNNReal γ) S_psi).toNat : ℝ)
      ≤ C₀ * ((4 : ℝ) ^ (2 / 3 : ℝ) * (entropyScale a b / γ) ^ (2 / 3 : ℝ)) := hlog1
    _ ≤ C₀ * (4 * (entropyScale a b / γ) ^ (2 / 3 : ℝ)) := by gcongr
    _ = 4 * C₀ * (entropyScale a b / γ) ^ (2 / 3 : ℝ) := by ring

/-- Countable rational convex-combination approximation of `m_g / m_{g₀}` uniformly on any
`g ∈ 𝒫([-a, a])` and all `x ∈ ℝ`: for every `ε > 0`, there exists a finite `ℚ`-weighted convex
combination of `kernelRatio b g₀ q_j` (`q_j ∈ ℚ ∩ [-a, a]`) uniformly within `ε` of `m_g / m_{g₀}`
on all of `ℝ` (enabling countable reduction for symmetrization). -/
theorem exists_rational_approx_mixtureRatio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (q : Fin m → ℚ) (w : Fin m → ℚ),
      (∀ j, (q j : ℝ) ∈ Set.Icc (-a) a) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ x : ℝ, |mixtureDensity b g x / mixtureDensity b g₀ x -
        ∑ j : Fin m, (w j : ℝ) * kernelRatio b g₀ (q j : ℝ) x| ≤ ε := by
  classical
  let L : ℝ := b⁻¹ * Real.exp (2 * a / b)
  have hL_pos : 0 < L := by positivity
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by simp, fun _ ↦ zero_le_one, by simp, fun x ↦ ?_⟩
    have h0 : mixtureDensity b g x / mixtureDensity b g₀ x = kernelRatio b g₀ 0 x := by
      rw [mixtureDensity_def, kernelRatio_def, ← integral_div]
      have hae : ∀ᵐ θ ∂g.toMeasure, laplaceKernel b (x - θ) / mixtureDensity b g₀ x =
          laplaceKernel b (x - 0) / mixtureDensity b g₀ x := by
        filter_upwards [g.ae_mem_Icc] with θ hθ
        have hθ0 : θ = 0 := le_antisymm hθ.2 (by simpa using hθ.1)
        rw [hθ0]
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    rw [h0]; simp [hε.le]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let M : ℕ := Nat.ceil (4 * a * L / ε) + 1
    have hM_pos : 0 < M := Nat.succ_pos _
    have hM_r : (0 : ℝ) < M := by positivity
    have hstep : 2 * a / (M : ℝ) ≤ ε / (2 * L) := by
      have hc : 4 * a * L / ε ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp [M]; push_cast; linarith)
      rw [div_le_iff₀ hM_r]
      have := (div_le_iff₀ hε).mp hc
      have h2L : (0 : ℝ) < 2 * L := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ h2L]
      linarith
    have hq_exists (j : Fin M) : ∃ q : ℚ,
        (q : ℝ) ∈ Set.Icc (-a + (j : ℝ) * (2 * a / M))
          (-a + ((j : ℝ) + 1) * (2 * a / M)) := by
      have hlt : -a + (j : ℝ) * (2 * a / M) < -a + ((j : ℝ) + 1) * (2 * a / M) := by
        have : (0 : ℝ) < 2 * a / M := by positivity
        linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, hq1.le, hq2.le⟩
    choose q hq using hq_exists
    have hq_Icc (j : Fin M) : (q j : ℝ) ∈ Set.Icc (-a) a := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hj1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
      constructor
      · exact le_trans (by linarith [show 0 ≤ (j : ℝ) * (2 * a / M) by positivity]) (hq j).1
      · refine (hq j).2.trans ?_
        have h1 : ((j : ℝ) + 1) * (2 * a / M) ≤ (M : ℝ) * (2 * a / M) :=
          mul_le_mul_of_nonneg_right hj1 (by positivity)
        have h2 : (M : ℝ) * (2 * a / M) = 2 * a := by field_simp [hM_r.ne']
        linarith
    let I (j : Fin M) : Set ℝ :=
      if j.1 + 1 = M then Set.Icc (-a + (j : ℝ) * (2 * a / M)) a
      else Set.Ico (-a + (j : ℝ) * (2 * a / M)) (-a + ((j : ℝ) + 1) * (2 * a / M))
    have hI_meas (j : Fin M) : MeasurableSet (I j) := by
      dsimp only [I]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
    have hI_disj : Pairwise (fun j₁ j₂ : Fin M ↦ Disjoint (I j₁) (I j₂)) := by
      have hlt_disj : ∀ i₁ i₂ : Fin M, i₁.1 < i₂.1 → Disjoint (I i₁) (I i₂) := by
        intro i₁ i₂ hlt
        have hi₁_ne : i₁.1 + 1 ≠ M := by omega
        refine Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
        dsimp only [I] at ht₁ ht₂
        rw [ite_eq_right hi₁_ne] at ht₁
        have hi_le : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hlt
        have hbd : -a + ((i₁ : ℝ) + 1) * (2 * a / M) ≤ -a + (i₂ : ℝ) * (2 * a / M) := by
          linarith [mul_le_mul_of_nonneg_right hi_le (show 0 ≤ 2 * a / M by positivity)]
        split_ifs at ht₂ with h2 <;> linarith [ht₁.2, ht₂.1]
      intro j₁ j₂ hne
      have hval : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · exact hlt_disj j₁ j₂ hlt
      · exact (hlt_disj j₂ j₁ hgt).symm
    have hI_union : (⋃ j : Fin M, I j) = Set.Icc (-a) a := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨j, hj⟩
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hj1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
        dsimp only [I] at hj; split_ifs at hj with hlast
        · exact ⟨le_trans (by linarith [show 0 ≤ (j : ℝ) * (2 * a / M) by positivity]) hj.1, hj.2⟩
        · have h1 : ((j : ℝ) + 1) * (2 * a / M) ≤ 2 * a := by
            calc ((j : ℝ) + 1) * (2 * a / M) ≤ (M : ℝ) * (2 * a / M) :=
                  mul_le_mul_of_nonneg_right hj1 (by positivity)
              _ = 2 * a := by field_simp [hM_r.ne']
          exact ⟨le_trans (by linarith [show 0 ≤ (j : ℝ) * (2 * a / M) by positivity]) hj.1,
            by linarith [hj.2]⟩
      · rintro ⟨ht1, ht2⟩
        let s : ℝ := (t + a) * (M : ℝ) / (2 * a)
        have hs0 : 0 ≤ s := div_nonneg (mul_nonneg (by linarith) hM_r.le) (by positivity)
        have hsM : s ≤ M := by rw [div_le_iff₀ (by positivity)]; nlinarith
        let idx : ℕ := min (Nat.floor s) (M - 1)
        have hidx_lt : idx < M := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM_pos one_pos)
        refine ⟨⟨idx, hidx_lt⟩, ?_⟩
        dsimp only [I]
        have ht_eq : t = -a + s * (2 * a / M) := by
          dsimp only [s]; field_simp [hM_r.ne', ha_pos.ne']; ring
        by_cases hlast : idx + 1 = M
        · rw [ite_eq_left hlast]; refine ⟨?_, ht2⟩
          have hle_s : (idx : ℝ) ≤ s := by
            have : idx ≤ Nat.floor s := Nat.min_le_left _ _
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le hs0)
          rw [ht_eq]; linarith [mul_le_mul_of_nonneg_right hle_s (show 0 ≤ 2 * a / M by positivity)]
        · rw [ite_eq_right hlast]
          have hfl_lt : Nat.floor s < M - 1 := by
            by_contra hge
            have : idx = M - 1 := min_eq_right (not_lt.mp hge)
            omega
          have hidx_eq : idx = Nat.floor s := min_eq_left hfl_lt.le
          have h1 : (idx : ℝ) ≤ s := hidx_eq ▸ Nat.floor_le hs0
          have h2 : s < (idx : ℝ) + 1 := hidx_eq ▸ Nat.lt_floor_add_one s
          rw [ht_eq]
          exact ⟨by linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * a / M by positivity)],
            by linarith [mul_lt_mul_of_pos_right h2 (show 0 < 2 * a / M by positivity)]⟩
    have hI_dist : ∀ (j : Fin M), ∀ θ ∈ I j, |θ - (q j : ℝ)| ≤ 2 * a / M := by
      intro j θ hθ
      have hq1 := (hq j).1; have hq2 := (hq j).2
      dsimp only [I] at hθ; split_ifs at hθ with hlast
      · have htop : -a + ((j : ℝ) + 1) * (2 * a / M) = a := by
          have hj_eq : (j : ℝ) + 1 = M := by exact_mod_cast hlast
          rw [hj_eq]; field_simp [hM_r.ne']; ring
        exact abs_le.mpr ⟨by linarith [hθ.1, hq2], by linarith [hθ.2, hq1, htop]⟩
      · exact abs_le.mpr ⟨by linarith [hθ.1, hq2], by linarith [hθ.2, hq1]⟩
    let p (j : Fin M) : ℝ := g.toMeasure.real (I j)
    have hp0 (j : Fin M) : 0 ≤ p j := measureReal_nonneg
    have hp1 : ∑ j : Fin M, p j = 1 := by
      have hsum : (∑ j : Fin M, g.toMeasure (I j)) = g.toMeasure (Set.Icc (-a) a) := by
        rw [← hI_union, measure_iUnion hI_disj hI_meas, tsum_fintype]
      have hIcc1 : g.toMeasure (Set.Icc (-a) a) = 1 := by
        have hcompl : g.toMeasure (Set.Icc (-a) a)ᶜ = 0 := ae_iff.mp g.ae_mem_Icc
        have hadd := measure_add_measure_compl (μ := g.toMeasure) (s := Set.Icc (-a) a)
          measurableSet_Icc
        rw [hcompl, add_zero, measure_univ] at hadd; exact hadd
      simp only [p, measureReal_def, ← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _), hsum,
        hIcc1, ENNReal.toReal_one]
    have hstep1 : ∀ x : ℝ, |mixtureDensity b g x / mixtureDensity b g₀ x -
        ∑ j : Fin M, p j * kernelRatio b g₀ (q j : ℝ) x| ≤ ε / 2 := by
      intro x
      have hint : Integrable (fun θ ↦ kernelRatio b g₀ θ x) g.toMeasure := by
        have hmeas : AEStronglyMeasurable (fun θ ↦ kernelRatio b g₀ θ x) g.toMeasure := by
          simp_rw [kernelRatio_def]
          exact (((continuous_laplaceKernel b).comp (continuous_const.sub continuous_id)).div_const
            (mixtureDensity b g₀ x)).aestronglyMeasurable
        refine Integrable.of_bound hmeas (Real.exp (2 * a / b)) ?_
        filter_upwards [g.ae_mem_Icc] with θ hθ
        rw [Real.norm_of_nonneg (kernelRatio_nonneg b g₀ θ x)]
        exact kernelRatio_le ha hb g₀ hθ x
      have hm_eq : mixtureDensity b g x / mixtureDensity b g₀ x =
          ∑ j : Fin M, ∫ θ in I j, kernelRatio b g₀ θ x ∂g.toMeasure := by
        rw [mixtureDensity_eq_setIntegral, ← integral_div]
        simp only [← kernelRatio_def]
        rw [← hI_union, integral_iUnion_fintype hI_meas hI_disj (fun _ ↦ hint.integrableOn)]
      have hconst_eq (j : Fin M) : p j * kernelRatio b g₀ (q j : ℝ) x =
          ∫ _ in I j, kernelRatio b g₀ (q j : ℝ) x ∂g.toMeasure := by
        rw [setIntegral_const, smul_eq_mul]
      rw [hm_eq, Finset.sum_congr rfl fun j _ ↦ hconst_eq j, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (j : Fin M) :
          |∫ θ in I j, kernelRatio b g₀ θ x ∂g.toMeasure -
              ∫ _ in I j, kernelRatio b g₀ (q j : ℝ) x ∂g.toMeasure| ≤ p j * (ε / 2) := by
        rw [← integral_sub hint.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
          ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hbd : ∫ θ in I j, ‖kernelRatio b g₀ θ x - kernelRatio b g₀ (q j : ℝ) x‖ ∂g.toMeasure ≤
            ∫ _ in I j, (ε / 2) ∂g.toMeasure := by
          refine setIntegral_mono_on (hint.integrableOn.sub
            (integrableOn_const (hs := measure_ne_top _ _))).norm
            (integrableOn_const (hs := measure_ne_top _ _)) (hI_meas j) fun θ hθ ↦ ?_
          have hθ_Icc : θ ∈ Set.Icc (-a) a := hI_union ▸ Set.mem_iUnion.mpr ⟨j, hθ⟩
          rw [Real.norm_eq_abs]
          calc |kernelRatio b g₀ θ x - kernelRatio b g₀ (q j : ℝ) x|
              ≤ L * |θ - (q j : ℝ)| := kernelRatio_lipschitz ha hb g₀ hθ_Icc (hq_Icc j) x
            _ ≤ L * (2 * a / M) := mul_le_mul_of_nonneg_left (hI_dist j θ hθ) hL_pos.le
            _ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left hstep hL_pos.le
            _ = ε / 2 := by field_simp [hL_pos.ne']
        exact hbd.trans_eq (by rw [setIntegral_const, smul_eq_mul])
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by rw [← Finset.sum_mul, hp1, one_mul])
    let K : ℕ := Nat.ceil (4 * (M : ℝ) * Real.exp (2 * a / b) / ε) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hK_r : (0 : ℝ) < K := by positivity
    let k (j : Fin M) : ℕ := Nat.floor ((K : ℝ) * p j)
    have hk_le (j : Fin M) : (k j : ℝ) ≤ (K : ℝ) * p j := Nat.floor_le (by positivity)
    have hk_gt (j : Fin M) : (K : ℝ) * p j - 1 < (k j : ℝ) := by
      linarith [Nat.lt_floor_add_one ((K : ℝ) * p j)]
    have hk_sum_le : ∑ j : Fin M, k j ≤ K := by
      exact_mod_cast (show ((∑ j : Fin M, k j : ℕ) : ℝ) ≤ K from by
        push_cast
        exact (Finset.sum_le_sum fun j _ ↦ hk_le j).trans_eq
          (by rw [← Finset.mul_sum, hp1, mul_one]))
    let rem : ℕ := K - ∑ j : Fin M, k j
    let j0 : Fin M := ⟨0, hM_pos⟩
    let w (j : Fin M) : ℚ := ((if j = j0 then k j + rem else k j : ℕ) : ℚ) / (K : ℚ)
    have hw0 (j : Fin M) : 0 ≤ w j := by dsimp [w]; positivity
    have hw1 : ∑ j : Fin M, w j = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div]
      have hnum : (∑ j : Fin M, ((if j = j0 then k j + rem else k j : ℕ) : ℚ)) = (K : ℚ) := by
        have hnat : ∑ j : Fin M, (if j = j0 then k j + rem else k j) = K := by
          have : ∑ j : Fin M, (if j = j0 then k j + rem else k j) =
              (∑ j : Fin M, k j) + ∑ j : Fin M, (if j = j0 then rem else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> omega
          rw [this, Finset.sum_ite_eq' Finset.univ j0 (fun _ ↦ rem),
            ite_eq_left (Finset.mem_univ j0)]
          omega
        exact_mod_cast hnat
      rw [hnum, div_self (by positivity)]
    have hl1_w : ∑ j : Fin M, |p j - (w j : ℝ)| ≤ 2 * (M : ℝ) / (K : ℝ) := by
      have hrem_le : (rem : ℝ) ≤ M := by
        have hsum_gt : (K : ℝ) - (M : ℝ) < ∑ j : Fin M, (k j : ℝ) := by
          have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨j0⟩)
            (fun j _ ↦ hk_gt j)
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, mul_one, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
          exact this
        have hrem_eq : (rem : ℝ) = (K : ℝ) - ∑ j : Fin M, (k j : ℝ) := by
          rw [show rem = K - ∑ j : Fin M, k j from rfl, Nat.cast_sub hk_sum_le]; push_cast; rfl
        linarith
      have hterm (j : Fin M) :
          |p j - (w j : ℝ)| ≤ (1 : ℝ) / (K : ℝ) + (if j = j0 then (rem : ℝ) / (K : ℝ) else 0) := by
        have hw_eq : (w j : ℝ) = (k j : ℝ) / (K : ℝ) +
            (if j = j0 then (rem : ℝ) / (K : ℝ) else 0) := by
          dsimp only [w]; by_cases hj0 : j = j0 <;> simp [hj0, add_div]
        rw [hw_eq]
        have h1 : |p j - (k j : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
          rw [show p j - (k j : ℝ) / (K : ℝ) = ((K : ℝ) * p j - (k j : ℝ)) / (K : ℝ) by
            field_simp [hK_r.ne'], abs_div, abs_of_pos hK_r]
          refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hK_r.le
          · linarith [hk_le j]
          · linarith [hk_gt j]
        have htri : |p j - ((k j : ℝ) / (K : ℝ) + (if j = j0 then (rem : ℝ) / (K : ℝ) else 0))| ≤
            |p j - (k j : ℝ) / (K : ℝ)| + |if j = j0 then (rem : ℝ) / (K : ℝ) else 0| := by
          rw [sub_add_eq_sub_sub]
          exact abs_sub _ _
        refine htri.trans (add_le_add h1 ?_)
        split_ifs <;> [exact le_of_eq (abs_of_nonneg (by positivity)); simp]
      calc ∑ j : Fin M, |p j - (w j : ℝ)|
          ≤ ∑ j : Fin M, ((1 : ℝ) / (K : ℝ) + (if j = j0 then (rem : ℝ) / (K : ℝ) else 0)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (M : ℝ) / (K : ℝ) + (rem : ℝ) / (K : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one_div, Finset.sum_ite_eq' Finset.univ j0,
              ite_eq_left (Finset.mem_univ j0)]
        _ ≤ (M : ℝ) / (K : ℝ) + (M : ℝ) / (K : ℝ) := by gcongr
        _ = 2 * (M : ℝ) / (K : ℝ) := by ring
    refine ⟨M, q, w, hq_Icc, hw0, hw1, fun x ↦ ?_⟩
    have hstep2 : |∑ j : Fin M, p j * kernelRatio b g₀ (q j : ℝ) x -
        ∑ j : Fin M, (w j : ℝ) * kernelRatio b g₀ (q j : ℝ) x| ≤ ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (j : Fin M) :
          |p j * kernelRatio b g₀ (q j : ℝ) x - (w j : ℝ) * kernelRatio b g₀ (q j : ℝ) x| ≤
            |p j - (w j : ℝ)| * Real.exp (2 * a / b) := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (kernelRatio_nonneg b g₀ (q j : ℝ) x)]
        exact mul_le_mul_of_nonneg_left (kernelRatio_le ha hb g₀ (hq_Icc j) x) (abs_nonneg _)
      have hK_bd : (2 * (M : ℝ) / (K : ℝ)) * Real.exp (2 * a / b) ≤ ε / 2 := by
        have hc : 4 * (M : ℝ) * Real.exp (2 * a / b) / ε ≤ (K : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp [K]; push_cast; linarith)
        have h1 := (div_le_iff₀ hε).mp hc
        rw [div_mul_eq_mul_div, div_le_iff₀ hK_r]
        linarith
      exact ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (Finset.sum_mul _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_right hl1_w (Real.exp_nonneg _)).trans hK_bd)
    calc |mixtureDensity b g x / mixtureDensity b g₀ x -
            ∑ j : Fin M, (w j : ℝ) * kernelRatio b g₀ (q j : ℝ) x|
        ≤ |mixtureDensity b g x / mixtureDensity b g₀ x -
            ∑ j : Fin M, p j * kernelRatio b g₀ (q j : ℝ) x| +
          |∑ j : Fin M, p j * kernelRatio b g₀ (q j : ℝ) x -
            ∑ j : Fin M, (w j : ℝ) * kernelRatio b g₀ (q j : ℝ) x| := abs_sub_le _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hstep1 x) hstep2
      _ = ε := add_halves ε

/-- Countable rational mixture approximation for `mixtureHellingerTransform b g g₀`: for every
`ε > 0`, there exists a finite `ℚ`-weighted mixture `g_q = finsetMixture θ_q w_q` on rational
atoms `q_j ∈ ℚ ∩ [-a, a]` such that `|ψ_g(x) - ψ_{g_q}(x)| ≤ ε` for every `x ∈ ℝ`. -/
theorem exists_rational_approx_hellingerTransform {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (q : Fin m → ℚ) (w : Fin m → ℚ)
      (hq : ∀ j, (q j : ℝ) ∈ Set.Icc (-a) a)
      (hw0 : ∀ j, 0 ≤ (w j : ℝ)) (hw1 : ∑ j, (w j : ℝ) = 1),
      ∀ x : ℝ, |mixtureHellingerTransform b g g₀ x -
        mixtureHellingerTransform b
          (finsetMixture (fun j ↦ ⟨(q j : ℝ), hq j⟩) (fun j ↦ (w j : ℝ)) hw0 hw1) g₀ x| ≤ ε := by
  obtain ⟨m, q, w, hq, hw0, hw1, happrox⟩ :=
    exists_rational_approx_mixtureRatio ha hb g g₀ (half_pos hε)
  refine ⟨m, q, w, hq, fun j ↦ by exact_mod_cast hw0 j, by exact_mod_cast hw1, fun x ↦ ?_⟩
  let gq := finsetMixture (fun j ↦ ⟨(q j : ℝ), hq j⟩) (fun j ↦ (w j : ℝ))
    (fun j ↦ by exact_mod_cast hw0 j) (by exact_mod_cast hw1)
  have hrat_eq : mixtureDensity b gq x / mixtureDensity b g₀ x =
      ∑ j : Fin m, (w j : ℝ) * kernelRatio b g₀ (q j : ℝ) x := by
    rw [mixtureDensity_finsetMixture, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc, kernelRatio_def]
  have h1 := abs_mixtureHellingerTransform_sub_le hb g gq g₀ x
  rw [hrat_eq] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left (happrox x) zero_le_two).trans_eq
    (mul_div_cancel₀ ε two_ne_zero))

end EmpiricalAndHellinger

end Papers.arxiv_2608_25997
