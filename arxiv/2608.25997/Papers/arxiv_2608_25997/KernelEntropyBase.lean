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

public import PaperLib.Probability.EmpiricalProcess.ConvexHullEntropy
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2608_25997.Model

/-!
# Envelope Bound, Repaired Convex-Hull Entropy, and Kernel-Class Metric Entropy

Formalizes the foundational results of Appendix C preceding the empirical
$L^2(\hat{P}_X)$ reduction and Hellinger convergence rate theorem in Yifei Xiong, Nianqiao Phyllis
Ju, and Vinayak Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise"
(`arXiv:2608.25997`):

1. **Envelope bound (Appendix C, Lemma C.1, Eq. (31))**:
   `laplaceKernel_eq_proj_mul`, `laplaceKernel_le_proj`,
   `exp_neg_mul_laplaceKernel_proj_le_mixtureDensity`, `envelope_bound`, `mixtureDensity_ratio_le`,
   `kernelRatio`, and `iSup_kernelRatio_le`.
2. **Convex-hull entropy bound (Appendix C, Lemma C.2) and counterexample witnesses**:
   `convex_hull_entropy_bound`, `convex_hull_entropy_bound_of_pos`,
   `convexHullEntropy_counterexample_large_gamma`, `convexHullEntropy_counterexample_lp_one`,
   `not_convex_hull_entropy_normedSpace`.
3. **Kernel-class metric entropy (Appendix C, Proposition C.3, Eq. (34))**:
   `normalizedKernelClass`, `kernelRatioLp`, `kernelClassLp`, `entropyScale`,
   `coveringNumber_lipschitz_Icc_le`, `kernelClassLp_coveringNumber_le`, `prop_entropy_bound`, and
   `prop_entropy_bound_external` giving uniform
   $O(((1 + a / b) e^{2a/b} / \gamma)^{2/3})$ covering-number bounds in $L^2(Q)$ for any
   probability measure $Q$ on $\mathbb{R}$.

## Source correspondence

* `main.tex` (`arXiv:2608.25997`, `CC BY 4.0`):
  - Appendix C, Lemma C.1, Eq. (31), Eq. (32), Eq. (33) (L1293–1319):
    `laplaceKernel_le_proj`, `envelope_bound`, `mixtureDensity_ratio_le`, `iSup_kernelRatio_le`.
  - Appendix C, Lemma C.2 (L1323–1339): `convex_hull_entropy_bound`,
    `convex_hull_entropy_bound_of_pos` (repaired to real inner product spaces),
    `convexHullEntropy_counterexample_large_gamma`, `convexHullEntropy_counterexample_lp_one`,
    `not_convex_hull_entropy_normedSpace`.
  - Appendix C, Proposition C.3, Eq. (34) (L1349–1395):
    `kernelRatio_lipschitz`, `kernelClassLp_coveringNumber_le`, `prop_entropy_bound`,
    `prop_entropy_bound_external`.

## Formalization notes

Appendix C, Lemma C.2 (`main.tex` L1323–1339) states the convex-hull covering
bound for arbitrary normed linear spaces and all $\gamma > 0$. Both unguarded aspects fail:
(1) for $\gamma > A$, the hypothesis $V(\gamma, \mathcal{F}) \le A / \gamma$ fails even on a
singleton (`convexHullEntropy_counterexample_large_gamma`), and (2) in $\ell^1(\mathbb{N})$ the
harmonic spike set satisfies the $O(1/\gamma)$ covering bound on $(0, 2]$ while its convex hull
has $\Omega(1/\gamma)$ metric entropy (`convexHullEntropy_counterexample_lp_one`,
`not_convex_hull_entropy_normedSpace`). Restricting to real inner product spaces (such as $L^2(Q)$)
and $\gamma \in (0, A]$ repairs the lemma and preserves Appendix C, Proposition C.3
for all $\gamma > 0$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2608_25997

/-! ### 1. Uniform envelope bound for Laplace kernels (Appendix C, Lemma C.1) -/

section EnvelopeBound

private lemma abs_sub_eq_abs_sub_proj_add {a x θ : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Set.Icc (-a) a) :
    |x - θ| = |x - max (-a) (min x a)| + |θ - max (-a) (min x a)| := by
  set p := max (-a) (min x a)
  have hθ1 : -a ≤ θ := hθ.1
  have hθ2 : θ ≤ a := hθ.2
  by_cases hx1 : x < -a
  · have hp : p = -a := by
      dsimp only [p]; rw [min_eq_left (by linarith), max_eq_left hx1.le]
    rw [hp, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring
  · by_cases hx2 : a < x
    · have hp : p = a := by
        simp only [p, min_eq_right hx2.le, max_eq_right (by linarith : -a ≤ a)]
      rw [hp, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    · have hp : p = x := by
        simp only [p, min_eq_left (not_lt.mp hx2), max_eq_right (not_lt.mp hx1)]
      rw [hp, sub_self, abs_zero, zero_add, abs_sub_comm]

/-- For `0 ≤ a`, `0 < b`, and `θ ∈ [-a, a]`, the Laplace kernel `f_b(x - θ)` factors through the
metric projection `max (-a) (min x a)` of `x` onto `[-a, a]`. -/
theorem laplaceKernel_eq_proj_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-a) a) :
    laplaceKernel b (x - θ) =
      laplaceKernel b (x - max (-a) (min x a)) *
        Real.exp (-|θ - max (-a) (min x a)| / b) := by
  rw [laplaceKernel_of_pos hb, laplaceKernel_of_pos hb, mul_assoc, ← Real.exp_add,
    abs_sub_eq_abs_sub_proj_add ha hθ]
  congr 2; ring

/-- The Laplace kernel `θ ↦ f_b(x - θ)` on `[-a, a]` attains its maximum at the projection
`max (-a) (min x a)`. -/
theorem laplaceKernel_le_proj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-a) a) :
    laplaceKernel b (x - θ) ≤ laplaceKernel b (x - max (-a) (min x a)) := by
  rw [laplaceKernel_eq_proj_mul ha hb x hθ]
  exact mul_le_of_le_one_right (laplaceKernel_nonneg b _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hb.le))

/-- Lower bound `e^{-2a/b} f_b(x - π_x) ≤ m_{g₀}(x)` (Eq. (33)). -/
theorem exp_neg_mul_laplaceKernel_proj_le_mixtureDensity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    Real.exp (-(2 * a / b)) * laplaceKernel b (x - max (-a) (min x a)) ≤
      mixtureDensity b g₀ x := by
  have hp_mem : max (-a) (min x a) ∈ Set.Icc (-a) a :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hint : Integrable (fun θ ↦ laplaceKernel b (x - θ)) g₀.toMeasure := by
    refine Integrable.of_bound
      ((continuous_laplaceKernel b).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (2 * b)⁻¹ (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]
    exact laplaceKernel_le hb _
  have hae : ∀ᵐ θ ∂g₀.toMeasure,
      Real.exp (-(2 * a / b)) * laplaceKernel b (x - max (-a) (min x a)) ≤
        laplaceKernel b (x - θ) := by
    filter_upwards [g₀.ae_mem_Icc] with θ hθ
    rw [laplaceKernel_eq_proj_mul ha hb x hθ, mul_comm]
    have habs : |θ - max (-a) (min x a)| ≤ 2 * a :=
      abs_sub_le_iff.mpr ⟨by linarith [hθ.2, hp_mem.1], by linarith [hp_mem.2, hθ.1]⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (laplaceKernel_nonneg b _)
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg habs) hb.le
  simpa [mixtureDensity_def] using integral_mono_ae (integrable_const _) hint hae

/-- **Envelope bound (Appendix C, Lemma C.1, Eq. (31))**:
for every `x : ℝ` and `θ ∈ [-a, a]`, `f_b(x - θ) / m_{g₀}(x) ≤ exp(2a/b)`. -/
theorem envelope_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-a) a) :
    laplaceKernel b (x - θ) / mixtureDensity b g₀ x ≤ Real.exp (2 * a / b) := by
  have hm_pos : 0 < mixtureDensity b g₀ x := mixtureDensity_pos hb g₀ x
  rw [div_le_iff₀ hm_pos]
  have hlow := exp_neg_mul_laplaceKernel_proj_le_mixtureDensity ha hb g₀ x
  have h1 : laplaceKernel b (x - max (-a) (min x a)) ≤
      Real.exp (2 * a / b) * mixtureDensity b g₀ x := by
    have := mul_le_mul_of_nonneg_left hlow (Real.exp_nonneg (2 * a / b))
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  exact (laplaceKernel_le_proj ha hb x hθ).trans h1

/-- Uniform mixture density ratio bound: for any `g, g₀ ∈ 𝒫([-a, a])` and `x : ℝ`,
`m_g(x) / m_{g₀}(x) ≤ exp(2a/b)`. -/
theorem mixtureDensity_ratio_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    mixtureDensity b g x / mixtureDensity b g₀ x ≤ Real.exp (2 * a / b) := by
  have hm_pos : 0 < mixtureDensity b g₀ x := mixtureDensity_pos hb g₀ x
  rw [div_le_iff₀ hm_pos, mixtureDensity_def]
  have hint : Integrable (fun θ ↦ laplaceKernel b (x - θ)) g.toMeasure := by
    refine Integrable.of_bound
      ((continuous_laplaceKernel b).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (2 * b)⁻¹ (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]
    exact laplaceKernel_le hb _
  have hae : ∀ᵐ θ ∂g.toMeasure,
      laplaceKernel b (x - θ) ≤ Real.exp (2 * a / b) * mixtureDensity b g₀ x := by
    filter_upwards [g.ae_mem_Icc] with θ hθ
    exact (div_le_iff₀ hm_pos).mp (envelope_bound ha hb g₀ x hθ)
  simpa using integral_mono_ae hint (integrable_const _) hae

/-- Normalized Laplace kernel `x ↦ f_b(x - θ) / m_{g₀}(x)` relative to `g₀ ∈ 𝒫([-a, a])`. -/
def kernelRatio {a : ℝ} (b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (θ x : ℝ) : ℝ :=
  laplaceKernel b (x - θ) / mixtureDensity b g₀ x

/-- Definitional unfolding of `kernelRatio`. -/
theorem kernelRatio_def {a : ℝ} (b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (θ x : ℝ) :
    kernelRatio b g₀ θ x = laplaceKernel b (x - θ) / mixtureDensity b g₀ x := by rfl

/-- Supremum form of the envelope bound (Appendix C, Lemma C.1, Eq. (31)):
`sup_{|\theta| \le a} f_b(x - \theta) / m_{g₀}(x) \le \exp(2a/b)`. -/
theorem iSup_kernelRatio_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    ⨆ θ : Set.Icc (-a) a, kernelRatio b g₀ (θ : ℝ) x ≤ Real.exp (2 * a / b) := by
  have : Nonempty (Set.Icc (-a) a) := ⟨⟨0, neg_nonpos.mpr ha, ha⟩⟩
  exact ciSup_le fun θ ↦ envelope_bound ha hb g₀ x θ.2

end EnvelopeBound

/-! ### 2. Repaired convex-hull entropy lemma (Lemma C.2) and counterexamples -/

section ConvexHullEntropyRepaired

/-- **Convex-hull metric entropy bound (Appendix C, Lemma C.2, repaired)**:
in a real inner product space `E`, if `F ⊆ E` satisfies `N^{\mathrm{ext}}(γ, F) ≤ ⌊A / γ⌋` for
every `γ ∈ (0, A]`, then `convexHull ℝ F` has finite external covering numbers and satisfies
`log N^{\mathrm{ext}}(γ, conv(F)) ≤ 65536 (A / γ)^{2/3}` for all `γ ∈ (0, A]`. -/
theorem convex_hull_entropy_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {A : ℝ} (hA : 0 < A)
    (hF : ∀ γ ∈ Set.Ioc 0 A,
      Metric.externalCoveringNumber (Real.toNNReal γ) F ≤ (Nat.floor (A / γ) : ℕ∞))
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 A) :
    Metric.externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≠ ⊤ ∧
      Real.log ((Metric.externalCoveringNumber (Real.toNNReal γ)
        (convexHull ℝ F)).toNat : ℝ) ≤ (65536 : ℝ) * (A / γ) ^ (2 / 3 : ℝ) :=
  ⟨Metric.externalCoveringNumber_convexHull_ne_top hA hF hγ,
    Metric.log_externalCoveringNumber_convexHull_le hA hF hγ⟩

/-- **Convex-hull metric entropy bound (Appendix C, Lemma C.2, repaired, all `γ > 0`)**:
in a real inner product space `E`, if `F ⊆ E` satisfies `N^{\mathrm{ext}}(δ, F) ≤ ⌊A / δ⌋` for
every `δ ∈ (0, A]`, then for **every** `γ > 0`, `convexHull ℝ F` has finite external covering
numbers and satisfies `log N^{\mathrm{ext}}(γ, conv(F)) ≤ 65536 (A / γ)^{2/3}`. -/
theorem convex_hull_entropy_bound_of_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} {A : ℝ} (hA : 0 < A)
    (hF : ∀ δ ∈ Set.Ioc 0 A,
      Metric.externalCoveringNumber (Real.toNNReal δ) F ≤ (Nat.floor (A / δ) : ℕ∞))
    {γ : ℝ} (hγ : 0 < γ) :
    Metric.externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≠ ⊤ ∧
      Real.log ((Metric.externalCoveringNumber (Real.toNNReal γ)
        (convexHull ℝ F)).toNat : ℝ) ≤ (65536 : ℝ) * (A / γ) ^ (2 / 3 : ℝ) := by
  by_cases hle : γ ≤ A
  · exact convex_hull_entropy_bound hA hF ⟨hγ, hle⟩
  · have h1 := Metric.externalCoveringNumber_convexHull_le_one hA hF (le_of_not_ge hle)
    have hne : Metric.externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ≠ ⊤ :=
      ne_top_of_le_ne_top ENat.one_ne_top h1
    refine ⟨hne, (Real.log_nonpos (Nat.cast_nonneg _) (by
      exact_mod_cast ENat.natCast_le_natCast.mp ((ENat.natCast_toNat hne).symm ▸ h1))).trans
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_pos hA hγ).le _))⟩

/-- **Counterexample witness 1 for Appendix C, Lemma C.2 (large scales `γ > A`)**:
for `F = {(0 : ℝ)}`, `A = 1/2`, and `γ = 1 > A`, the covering hypothesis holds on `(0, A]` while
`V(γ, conv(F)) = 1 > A / γ` (for both external and internal covering numbers). -/
theorem convexHullEntropy_counterexample_large_gamma :
    ∃ (F : Set ℝ) (A γ : ℝ), 0 < A ∧ A < γ ∧
      (∀ δ ∈ Set.Ioc 0 A,
        Metric.externalCoveringNumber (Real.toNNReal δ) F ≤ (Nat.floor (A / δ) : ℕ∞) ∧
        Metric.coveringNumber (Real.toNNReal δ) F ≤ (Nat.floor (A / δ) : ℕ∞)) ∧
      (Nat.floor (A / γ) : ℕ∞) <
        Metric.externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F) ∧
      A / γ < ((Metric.externalCoveringNumber (Real.toNNReal γ) (convexHull ℝ F)).toNat : ℝ) ∧
      (Nat.floor (A / γ) : ℕ∞) < Metric.coveringNumber (Real.toNNReal γ) (convexHull ℝ F) ∧
      A / γ < ((Metric.coveringNumber (Real.toNNReal γ) (convexHull ℝ F)).toNat : ℝ) := by
  refine ⟨{(0 : ℝ)}, 1 / 2, 1, by norm_num, by norm_num, fun δ hδ ↦ ?_, ?_⟩
  · simp only [Metric.externalCoveringNumber_singleton, Metric.coveringNumber_singleton, and_self]
    exact Nat.one_le_cast.mpr
      (Nat.le_floor ((le_div_iff₀ hδ.1).mpr (by simpa only [Nat.cast_one, one_mul] using hδ.2)))
  · simp only [convexHull_singleton, Metric.externalCoveringNumber_singleton,
      Metric.coveringNumber_singleton, ENat.toNat_one, Nat.cast_one,
      Nat.floor_eq_zero.mpr (by norm_num : (1 / 2 : ℝ) / 1 < 1)]
    norm_num

/-- **Counterexample witness 2 for Appendix C, Lemma C.2 (general Banach spaces)**:
in `ℓ¹(ℕ)`, `Metric.lpOneHarmonicSet` satisfies `N^{\mathrm{ext}}(γ, F) ≤ N(γ, F) ≤ ⌊2 / γ⌋` on
`(0, 2]`, yet `log N(γ, conv(F))` exceeds `C (2 / γ)^{2/3}` for every constant `C : ℝ`. -/
theorem convexHullEntropy_counterexample_lp_one :
    (∀ γ ∈ Set.Ioc (0 : ℝ) 2,
      Metric.externalCoveringNumber (Real.toNNReal γ) Metric.lpOneHarmonicSet ≤
        (Nat.floor (2 / γ) : ℕ∞) ∧
      Metric.coveringNumber (Real.toNNReal γ) Metric.lpOneHarmonicSet ≤
        (Nat.floor (2 / γ) : ℕ∞)) ∧
    (∀ C : ℝ, ∃ γ ∈ Set.Ioc (0 : ℝ) 2,
      C * (2 / γ) ^ (2 / 3 : ℝ) <
        Real.log ((Metric.externalCoveringNumber (Real.toNNReal γ)
          (convexHull ℝ Metric.lpOneHarmonicSet)).toNat : ℝ) ∧
      C * (2 / γ) ^ (2 / 3 : ℝ) <
        Real.log ((Metric.coveringNumber (Real.toNNReal γ)
          (convexHull ℝ Metric.lpOneHarmonicSet)).toNat : ℝ)) :=
  ⟨fun _ hγ ↦ ⟨Metric.externalCoveringNumber_lpOneHarmonicSet_le hγ,
    Metric.coveringNumber_lpOneHarmonicSet_le hγ⟩,
    Metric.not_log_coveringNumber_convexHull_le_lp_one⟩

/-- Direct negation of the general normed-space version of Appendix C, Lemma C.2
(`main.tex` L1323–1339): there is no universal constant `C > 0` such that the `(A / γ)^{2/3}`
convex-hull log-covering bound holds across all real normed spaces `E` and scales `γ ∈ (0, A]`. -/
theorem not_convex_hull_entropy_normedSpace :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Set E) {A : ℝ}, 0 < A →
        (∀ γ ∈ Set.Ioc 0 A,
          Metric.externalCoveringNumber (Real.toNNReal γ) F ≤ (Nat.floor (A / γ) : ℕ∞)) →
        ∀ γ ∈ Set.Ioc 0 A,
          Real.log ((Metric.externalCoveringNumber (Real.toNNReal γ)
            (convexHull ℝ F)).toNat : ℝ) ≤ C * (A / γ) ^ (2 / 3 : ℝ) := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨γ, hγ, hlt, _⟩ := convexHullEntropy_counterexample_lp_one.2 C
  exact hlt.not_ge (hbound (lp (fun _ : ℕ ↦ ℝ) 1) Metric.lpOneHarmonicSet (by norm_num)
    (fun δ hδ ↦ (convexHullEntropy_counterexample_lp_one.1 δ hδ).1) γ hγ)

end ConvexHullEntropyRepaired

/-! ### 3. Normalized Laplace kernel class & $L^2$ metric entropy (Appendix C, Proposition C.3) -/

section KernelClassEntropy

/-- Nonnegativity of `kernelRatio`. -/
theorem kernelRatio_nonneg {a : ℝ} (b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (θ x : ℝ) : 0 ≤ kernelRatio b g₀ θ x :=
  div_nonneg (laplaceKernel_nonneg b _) (mixtureDensity_nonneg b g₀ x)

/-- Pointwise uniform upper bound `kernelRatio b g₀ θ x ≤ exp(2a/b)` for `θ ∈ [-a, a]`. -/
theorem kernelRatio_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) (x : ℝ) :
    kernelRatio b g₀ θ x ≤ Real.exp (2 * a / b) :=
  envelope_bound ha hb g₀ x hθ

/-- Continuity of `x ↦ kernelRatio b g₀ θ x` for `b > 0`. -/
theorem continuous_kernelRatio {a b : ℝ} (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (θ : ℝ) :
    Continuous (kernelRatio b g₀ θ) :=
  ((continuous_laplaceKernel b).comp (continuous_id.sub continuous_const)).div
    (continuous_mixtureDensity b g₀) (fun x ↦ (mixtureDensity_pos hb g₀ x).ne')

/-- Measurability of `x ↦ kernelRatio b g₀ θ x` for `b > 0`. -/
@[fun_prop]
theorem measurable_kernelRatio {a b : ℝ} (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (θ : ℝ) :
    Measurable (kernelRatio b g₀ θ) :=
  (continuous_kernelRatio hb g₀ θ).measurable

private lemma abs_exp_neg_sub_le_max_mul {u v : ℝ} :
    |Real.exp (-u) - Real.exp (-v)| ≤ max (Real.exp (-u)) (Real.exp (-v)) * |u - v| := by
  wlog huv : u ≤ v with H
  · rw [abs_sub_comm (Real.exp (-u)), max_comm, abs_sub_comm u v]
    exact H (le_of_not_ge huv)
  have hle : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg huv)
  rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle),
    abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
  have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
  rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-u))

/-- Pointwise Lipschitz bound for `θ ↦ kernelRatio b g₀ θ x` on `[-a, a]` with constant
`b⁻¹ * exp(2a/b)` (Appendix C, Proposition C.3, proof L1358–1370). -/
theorem kernelRatio_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (-a) a) (hθ₂ : θ₂ ∈ Set.Icc (-a) a) (x : ℝ) :
    |kernelRatio b g₀ θ₁ x - kernelRatio b g₀ θ₂ x| ≤
      (b⁻¹ * Real.exp (2 * a / b)) * |θ₁ - θ₂| := by
  have hm_pos : 0 < mixtureDensity b g₀ x := mixtureDensity_pos hb g₀ x
  have hkern : |laplaceKernel b (x - θ₁) - laplaceKernel b (x - θ₂)| ≤
      max (laplaceKernel b (x - θ₁)) (laplaceKernel b (x - θ₂)) * (|θ₁ - θ₂| / b) := by
    rw [laplaceKernel_of_pos hb, laplaceKernel_of_pos hb, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * b)), ← mul_max_of_nonneg _ _ (by positivity),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := abs_exp_neg_sub_le_max_mul (u := |x - θ₁| / b) (v := |x - θ₂| / b)
    rw [show -(|x - θ₁| / b) = -|x - θ₁| / b from (neg_div _ _).symm,
      show -(|x - θ₂| / b) = -|x - θ₂| / b from (neg_div _ _).symm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (le_max_of_le_left (Real.exp_nonneg _)))
    rw [← sub_div, abs_div, abs_of_pos hb]
    refine div_le_div_of_nonneg_right ?_ hb.le
    simpa [sub_sub_sub_cancel_left, abs_sub_comm] using abs_abs_sub_abs_le_abs_sub (x - θ₁) (x - θ₂)
  rw [kernelRatio_def, kernelRatio_def, ← sub_div, abs_div, abs_of_pos hm_pos]
  calc |laplaceKernel b (x - θ₁) - laplaceKernel b (x - θ₂)| / mixtureDensity b g₀ x
      ≤ (max (laplaceKernel b (x - θ₁)) (laplaceKernel b (x - θ₂)) * (|θ₁ - θ₂| / b)) /
          mixtureDensity b g₀ x := div_le_div_of_nonneg_right hkern hm_pos.le
    _ = (max (laplaceKernel b (x - θ₁)) (laplaceKernel b (x - θ₂)) / mixtureDensity b g₀ x) *
          (|θ₁ - θ₂| / b) := by rw [mul_div_right_comm]
    _ ≤ Real.exp (2 * a / b) * (|θ₁ - θ₂| / b) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hm_pos]
        exact max_le ((div_le_iff₀ hm_pos).mp (envelope_bound ha hb g₀ x hθ₁))
          ((div_le_iff₀ hm_pos).mp (envelope_bound ha hb g₀ x hθ₂))
    _ = (b⁻¹ * Real.exp (2 * a / b)) * |θ₁ - θ₂| := by ring

/-- Normalized Laplace kernel class `𝒦_{a,b} = { f_b(· - θ) / m_{g₀}(·) : θ ∈ [-a, a] }`. -/
def normalizedKernelClass (a b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    Set (ℝ → ℝ) :=
  (fun θ : Set.Icc (-a) a ↦ kernelRatio b g₀ (θ : ℝ)) '' Set.univ

/-- Definitional unfolding of `normalizedKernelClass`. -/
theorem normalizedKernelClass_def (a b : ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    normalizedKernelClass a b g₀ =
      (fun θ : Set.Icc (-a) a ↦ kernelRatio b g₀ (θ : ℝ)) '' Set.univ := by rfl

/-- Membership characterization for `normalizedKernelClass`. -/
@[simp]
theorem mem_normalizedKernelClass_iff {a b : ℝ} {g₀ : MeasureTheory.WassersteinIcc 1 (-a) a}
    {f : ℝ → ℝ} :
    f ∈ normalizedKernelClass a b g₀ ↔ ∃ θ ∈ Set.Icc (-a) a, kernelRatio b g₀ θ = f := by
  simp [normalizedKernelClass_def]

/-- Square-integrability of `kernelRatio b g₀ θ` under any probability measure `Q` on `ℝ`. -/
theorem memLp_kernelRatio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) :
    MemLp (kernelRatio b g₀ θ) 2 Q :=
  MemLp.of_bound (measurable_kernelRatio hb g₀ θ).aestronglyMeasurable (Real.exp (2 * a / b))
    (ae_of_all Q fun x ↦ by
      rw [Real.norm_of_nonneg (kernelRatio_nonneg b g₀ θ x)]
      exact kernelRatio_le ha hb g₀ hθ x)

/-- Canonical `L²(Q)` element representing `kernelRatio b g₀ θ` for `θ ∈ [-a, a]`. -/
def kernelRatioLp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (θ : Set.Icc (-a) a) : Lp ℝ 2 Q :=
  (memLp_kernelRatio ha hb g₀ Q θ.2).toLp (kernelRatio b g₀ (θ : ℝ))

/-- Definitional unfolding of `kernelRatioLp`. -/
theorem kernelRatioLp_def {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (θ : Set.Icc (-a) a) :
    kernelRatioLp ha hb g₀ Q θ =
      (memLp_kernelRatio ha hb g₀ Q θ.2).toLp (kernelRatio b g₀ (θ : ℝ)) := by rfl

/-- The normalized kernel class `𝒦_{a,b}` embedded in the real Hilbert space `L²(Q)`. -/
def kernelClassLp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    Set (Lp ℝ 2 Q) :=
  Set.range (kernelRatioLp ha hb g₀ Q)

/-- Definitional unfolding of `kernelClassLp`. -/
theorem kernelClassLp_def {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    kernelClassLp ha hb g₀ Q = Set.range (kernelRatioLp ha hb g₀ Q) := by rfl

/-- Membership characterization for `kernelClassLp`. -/
@[simp]
theorem mem_kernelClassLp_iff {a b : ℝ} {ha : 0 ≤ a} {hb : 0 < b}
    {g₀ : MeasureTheory.WassersteinIcc 1 (-a) a} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {u : Lp ℝ 2 Q} :
    u ∈ kernelClassLp ha hb g₀ Q ↔ ∃ θ : Set.Icc (-a) a, kernelRatioLp ha hb g₀ Q θ = u := by
  simp [kernelClassLp_def]

private lemma norm_toLp_le_of_bound {Q : Measure ℝ} [IsProbabilityMeasure Q] {f : ℝ → ℝ}
    (hf : MemLp f 2 Q) {M : ℝ} (hM : 0 ≤ M) (hle : ∀ x, |f x| ≤ M) :
    ‖hf.toLp f‖ ≤ M := by
  rw [Lp.norm_toLp]
  have hel : eLpNorm f 2 Q ≤ ENNReal.ofReal M := by
    have h1 := eLpNorm_le_of_ae_bound (p := 2) hf.aestronglyMeasurable (C := M)
      (ae_of_all Q fun x ↦ by simpa [Real.norm_eq_abs] using hle x)
    simpa [measure_univ] using h1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel).trans_eq (ENNReal.toReal_ofReal hM)

/-- `L²(Q)` Lipschitz continuity of `θ ↦ kernelRatioLp ha hb g₀ Q θ` with constant
`b⁻¹ * exp(2a/b)`. -/
theorem dist_kernelRatioLp_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (θ₁ θ₂ : Set.Icc (-a) a) :
    dist (kernelRatioLp ha hb g₀ Q θ₁) (kernelRatioLp ha hb g₀ Q θ₂) ≤
      (b⁻¹ * Real.exp (2 * a / b)) * |(θ₁ : ℝ) - (θ₂ : ℝ)| := by
  rw [dist_eq_norm, kernelRatioLp_def, kernelRatioLp_def, ← MemLp.toLp_sub]
  exact norm_toLp_le_of_bound _ (by positivity) fun x ↦
    kernelRatio_lipschitz ha hb g₀ θ₁.2 θ₂.2 x

/-- Uniform `L²(Q)` diameter bound for `kernelRatioLp`: every two elements are within
`exp(2a/b)`. -/
theorem dist_kernelRatioLp_le_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (θ₁ θ₂ : Set.Icc (-a) a) :
    dist (kernelRatioLp ha hb g₀ Q θ₁) (kernelRatioLp ha hb g₀ Q θ₂) ≤ Real.exp (2 * a / b) := by
  rw [dist_eq_norm, kernelRatioLp_def, kernelRatioLp_def, ← MemLp.toLp_sub]
  exact norm_toLp_le_of_bound _ (Real.exp_nonneg _) fun x ↦ abs_sub_le_iff.mpr
    ⟨by linarith [kernelRatio_le ha hb g₀ θ₁.2 x, kernelRatio_nonneg b g₀ θ₂ x],
     by linarith [kernelRatio_le ha hb g₀ θ₂.2 x, kernelRatio_nonneg b g₀ θ₁ x]⟩

/-- Scale parameter `A_{a,b} = (1 + a / b) * exp(2 * a / b)` appearing in
Appendix C, Proposition C.3 and Theorem 5.1. -/
def entropyScale (a b : ℝ) : ℝ := (1 + a / b) * Real.exp (2 * a / b)

/-- Definitional unfolding of `entropyScale`. -/
theorem entropyScale_def (a b : ℝ) : entropyScale a b = (1 + a / b) * Real.exp (2 * a / b) := by
  rfl

/-- Strict positivity of `entropyScale a b` when `0 ≤ a` and `0 < b`. -/
theorem entropyScale_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 < entropyScale a b := by
  rw [entropyScale_def]; positivity

/-- `1 ≤ entropyScale a b` when `0 ≤ a` and `0 < b`. -/
theorem one_le_entropyScale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 1 ≤ entropyScale a b := by
  rw [entropyScale_def]
  have h1 : (1 : ℝ) ≤ 1 + a / b := le_add_of_nonneg_right (div_nonneg ha hb.le)
  have h2 : (1 : ℝ) ≤ Real.exp (2 * a / b) := Real.one_le_exp (by positivity)
  nlinarith

/-- Covering-number bound for any Lipschitz image of `[-a, a]` of diameter at most
`exp(2 * a / b)`. -/
theorem coveringNumber_lipschitz_Icc_le {X : Type*} [PseudoMetricSpace X]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (φ : Set.Icc (-a) a → X)
    (hlip : ∀ θ₁ θ₂, dist (φ θ₁) (φ θ₂) ≤ (b⁻¹ * Real.exp (2 * a / b)) * |(θ₁ : ℝ) - (θ₂ : ℝ)|)
    (hdiam : ∀ θ₁ θ₂, dist (φ θ₁) (φ θ₂) ≤ Real.exp (2 * a / b))
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (2 * entropyScale a b)) :
    Metric.coveringNumber (Real.toNNReal γ) (Set.range φ) ≤
      (Nat.floor ((2 * entropyScale a b) / γ) : ℕ∞) := by
  classical
  have hγ_pos : 0 < γ := hγ.1
  have hE_pos : 0 < Real.exp (2 * a / b) := Real.exp_pos _
  by_cases ha0 : a = 0
  · subst ha0
    let p₀ : Set.Icc (-(0 : ℝ)) 0 := ⟨0, by simp⟩
    have hcov : Metric.IsCover (Real.toNNReal γ) (Set.range φ) ({φ p₀} : Set X) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      rintro _ ⟨θ, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨φ p₀, rfl, Metric.mem_closedBall.mpr ?_⟩
      have hθ0 : (θ : ℝ) = 0 := le_antisymm θ.2.2 (by simpa using θ.2.1)
      have : θ = p₀ := Subtype.ext hθ0
      rw [this, dist_self]; exact NNReal.coe_nonneg _
    have h1 : (1 : ℕ∞) ≤ (Nat.floor ((2 * entropyScale 0 b) / γ) : ℕ∞) :=
      Nat.cast_le.mpr ((Nat.one_le_floor_iff _).mpr ((one_le_div hγ_pos).mpr hγ.2))
    have hsub : ({φ p₀} : Set X) ⊆ Set.range φ := Set.singleton_subset_iff.mpr ⟨p₀, rfl⟩
    exact ((hcov.coveringNumber_le_encard hsub).trans_eq
      (Set.encard_singleton _)).trans h1
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hbig : Real.exp (2 * a / b) ≤ γ
    · let p₀ : Set.Icc (-a) a := ⟨0, neg_nonpos.mpr ha, ha⟩
      have hcov : Metric.IsCover (Real.toNNReal γ) (Set.range φ) ({φ p₀} : Set X) := by
        rw [Metric.isCover_iff_subset_iUnion_closedBall]
        rintro _ ⟨θ, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨φ p₀, rfl, Metric.mem_closedBall.mpr ?_⟩
        rw [Real.coe_toNNReal γ hγ_pos.le]
        exact (hdiam θ p₀).trans hbig
      have h1 : (1 : ℕ∞) ≤ (Nat.floor ((2 * entropyScale a b) / γ) : ℕ∞) :=
        Nat.cast_le.mpr ((Nat.one_le_floor_iff _).mpr ((one_le_div hγ_pos).mpr hγ.2))
      have hsub : ({φ p₀} : Set X) ⊆ Set.range φ := Set.singleton_subset_iff.mpr ⟨p₀, rfl⟩
      exact ((hcov.coveringNumber_le_encard hsub).trans_eq
        (Set.encard_singleton _)).trans h1
    · push Not at hbig
      let step : ℝ := b * γ / Real.exp (2 * a / b)
      have hstep_pos : 0 < step := by positivity
      let M : ℕ := Nat.floor (a / step) + 1
      have hM_pos : 0 < M := Nat.succ_pos _
      have hM_ge : a / step < (M : ℝ) := by
        dsimp [M]; push_cast; exact Nat.lt_floor_add_one (a / step)
      let grid (j : Fin M) : Set.Icc (-a) a :=
        ⟨-a + (2 * (j : ℝ) + 1) * (a / (M : ℝ)), by
          have hj1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          have hj2 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
          have hM_r : (0 : ℝ) < M := by positivity
          constructor
          · linarith [show 0 ≤ (2 * (j : ℝ) + 1) * (a / (M : ℝ)) by positivity]
          · have h2 : (2 * (j : ℝ) + 1) ≤ 2 * (M : ℝ) := by linarith
            have h3 : (2 * (j : ℝ) + 1) * (a / (M : ℝ)) ≤ 2 * a := by
              calc (2 * (j : ℝ) + 1) * (a / (M : ℝ))
                  ≤ (2 * (M : ℝ)) * (a / (M : ℝ)) :=
                    mul_le_mul_of_nonneg_right h2 (by positivity)
                _ = 2 * a := by field_simp [hM_r.ne']
            linarith⟩
      let C : Finset X := Finset.univ.image (fun j : Fin M ↦ φ (grid j))
      have hC_sub : (C : Set X) ⊆ Set.range φ := by
        rintro _ hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact ⟨grid j, rfl⟩
      have hC_cov : Metric.IsCover (Real.toNNReal γ) (Set.range φ) (C : Set X) := by
        rw [Metric.isCover_iff_subset_iUnion_closedBall]
        rintro _ ⟨θ, rfl⟩
        have hM_r : (0 : ℝ) < M := by positivity
        let t : ℝ := ((θ : ℝ) + a) * (M : ℝ) / (2 * a)
        have ht0 : 0 ≤ t := by
          have := θ.2.1; exact div_nonneg (mul_nonneg (by linarith) hM_r.le) (by positivity)
        have htM : t ≤ (M : ℝ) := by
          have hθ2 := θ.2.2
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        let idx : ℕ := min (Nat.floor t) (M - 1)
        have hidx_lt : idx < M := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM_pos one_pos)
        let j : Fin M := ⟨idx, hidx_lt⟩
        refine Set.mem_iUnion₂.mpr ⟨φ (grid j),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
          Metric.mem_closedBall.mpr ?_⟩
        rw [Real.coe_toNNReal γ hγ_pos.le]
        have hdist_t : |t - ((idx : ℝ) + 1 / 2)| ≤ 1 / 2 := by
          by_cases hfl : Nat.floor t ≤ M - 1
          · have hidx_eq : idx = Nat.floor t := min_eq_left hfl
            rw [hidx_eq]
            have h1 := Nat.floor_le ht0
            have h2 := Nat.lt_floor_add_one t
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hidx_eq : idx = M - 1 := min_eq_right (le_of_not_ge hfl)
            have hfl_ge : M ≤ Nat.floor t := by omega
            have ht_ge : (M : ℝ) ≤ t := (Nat.cast_le.mpr hfl_ge).trans (Nat.floor_le ht0)
            have ht_eq : t = (M : ℝ) := le_antisymm htM ht_ge
            have hidx_r : (idx : ℝ) = (M : ℝ) - 1 := by
              rw [hidx_eq, Nat.cast_sub hM_pos]; simp
            rw [ht_eq, hidx_r]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hdiff : |(θ : ℝ) - (grid j : ℝ)| ≤ a / (M : ℝ) := by
          have hrel : (θ : ℝ) - (grid j : ℝ) = (2 * a / (M : ℝ)) * (t - ((idx : ℝ) + 1 / 2)) := by
            dsimp only [grid, j, t]
            field_simp [hM_r.ne', ha_pos.ne']; ring
          rw [hrel, abs_mul, abs_of_pos (by positivity)]
          exact (mul_le_mul_of_nonneg_left hdist_t (by positivity)).trans_eq (by ring)
        have hstep_le : a / (M : ℝ) ≤ step := by
          rw [div_le_iff₀ hM_r]
          have := (div_lt_iff₀ hstep_pos).mp hM_ge
          linarith
        calc dist (φ θ) (φ (grid j))
            ≤ (b⁻¹ * Real.exp (2 * a / b)) * |(θ : ℝ) - (grid j : ℝ)| := hlip θ (grid j)
          _ ≤ (b⁻¹ * Real.exp (2 * a / b)) * step :=
              mul_le_mul_of_nonneg_left (hdiff.trans hstep_le) (by positivity)
          _ = γ := by dsimp only [step]; field_simp [hb.ne', hE_pos.ne']
      have hcard_le : M ≤ Nat.floor ((2 * entropyScale a b) / γ) := by
        have hdiv_nn : 0 ≤ (2 * entropyScale a b) / γ :=
          div_nonneg (mul_pos two_pos (entropyScale_pos ha hb)).le hγ_pos.le
        refine (Nat.le_floor_iff hdiv_nn).mpr ?_
        have hfl_le : (Nat.floor (a / step) : ℝ) ≤ a / step := Nat.floor_le (by positivity)
        have h1 : (M : ℝ) ≤ a / step + 1 := by dsimp [M]; push_cast; linarith
        have hstep_inv : a / step = (a / b) * Real.exp (2 * a / b) / γ := by
          dsimp only [step]; field_simp [hb.ne', hE_pos.ne', hγ_pos.ne']
        have h2 : (1 : ℝ) ≤ Real.exp (2 * a / b) / γ := (one_le_div hγ_pos).mpr hbig.le
        have h5 : (0 : ℝ) ≤ (1 + a / b) * Real.exp (2 * a / b) / γ := by positivity
        have h3 : a / step + 1 ≤ (2 * entropyScale a b) / γ := by
          rw [hstep_inv, entropyScale_def, show 2 * ((1 + a / b) * Real.exp (2 * a / b)) / γ =
            (a / b) * Real.exp (2 * a / b) / γ + Real.exp (2 * a / b) / γ +
              (1 + a / b) * Real.exp (2 * a / b) / γ by ring]
          linarith
        linarith
      exact ((hC_cov.coveringNumber_le_encard hC_sub).trans_eq
        (Set.encard_coe_eq_coe_finsetCard C)).trans (ENat.natCast_le_natCast.mpr
        ((Finset.card_image_le.trans_eq (by simp)).trans hcard_le))

/-- Covering-number bound for the normalized kernel class `kernelClassLp` in `L²(Q)`:
for every `γ ∈ (0, 2 A_{a,b}]`, `N(γ, 𝒦_{a,b}, L²(Q)) ≤ ⌊2 A_{a,b} / γ⌋`. -/
theorem kernelClassLp_coveringNumber_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (2 * entropyScale a b)) :
    Metric.coveringNumber (Real.toNNReal γ) (kernelClassLp ha hb g₀ Q) ≤
      (Nat.floor ((2 * entropyScale a b) / γ) : ℕ∞) :=
  coveringNumber_lipschitz_Icc_le ha hb (kernelRatioLp ha hb g₀ Q)
    (dist_kernelRatioLp_le ha hb g₀ Q) (dist_kernelRatioLp_le_exp ha hb g₀ Q) hγ

/-- **Proposition (Appendix C, Proposition C.3, Eq. (34), internal covering)**:
there exists a universal constant `C > 0` independent of `a, b, g₀, Q, γ` such that for every
probability measure `Q` on `ℝ` and every `γ > 0`, `convexHull ℝ (kernelClassLp ha hb g₀ Q)` has
finite `γ`-covering number and satisfies
`log N(γ, conv(𝒦_{a,b}), L²(Q)) ≤ C * (((1 + a / b) * exp(2a/b)) / γ)^{2/3}`. -/
theorem prop_entropy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
      (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q]
      {γ : ℝ}, 0 < γ →
      Metric.coveringNumber (Real.toNNReal γ) (convexHull ℝ (kernelClassLp ha hb g₀ Q)) ≠ ⊤ ∧
      Real.log ((Metric.coveringNumber (Real.toNNReal γ)
        (convexHull ℝ (kernelClassLp ha hb g₀ Q))).toNat : ℝ) ≤
        C * (entropyScale a b / γ) ^ (2 / 3 : ℝ) := by
  refine ⟨262144, by norm_num, fun {a b} ha hb g₀ Q _ {γ} hγ ↦ ?_⟩
  have hA : 0 < 2 * entropyScale a b := mul_pos two_pos (entropyScale_pos ha hb)
  have hcov : ∀ δ ∈ Set.Ioc 0 (2 * entropyScale a b),
      Metric.coveringNumber (Real.toNNReal δ) (kernelClassLp ha hb g₀ Q) ≤
        (Nat.floor ((2 * entropyScale a b) / δ) : ℕ∞) :=
    fun _ hδ ↦ kernelClassLp_coveringNumber_le ha hb g₀ Q hδ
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
    have hne : Metric.coveringNumber (Real.toNNReal γ)
        (convexHull ℝ (kernelClassLp ha hb g₀ Q)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENat.one_ne_top h1
    refine ⟨hne, ?_⟩
    have htoNat : (Metric.coveringNumber (Real.toNNReal γ)
        (convexHull ℝ (kernelClassLp ha hb g₀ Q))).toNat ≤ 1 :=
      ENat.natCast_le_natCast.mp ((ENat.natCast_toNat hne).symm ▸ h1)
    have hlog0 : Real.log ((Metric.coveringNumber (Real.toNNReal γ)
        (convexHull ℝ (kernelClassLp ha hb g₀ Q))).toNat : ℝ) ≤ 0 :=
      Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast htoNat)
    exact hlog0.trans (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (div_pos (entropyScale_pos ha hb) hγ).le _))

/-- External covering-number counterpart of Appendix C, Proposition C.3 in `L²(Q)`, matching the
paper's definition of `V(γ, ·, ‖·‖_{2,Q})` with centers in `L²(Q)`. -/
theorem prop_entropy_bound_external :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
      (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (Q : Measure ℝ) [IsProbabilityMeasure Q]
      {γ : ℝ}, 0 < γ →
      Metric.externalCoveringNumber (Real.toNNReal γ)
          (convexHull ℝ (kernelClassLp ha hb g₀ Q)) ≠ ⊤ ∧
      Real.log ((Metric.externalCoveringNumber (Real.toNNReal γ)
        (convexHull ℝ (kernelClassLp ha hb g₀ Q))).toNat : ℝ) ≤
        C * (entropyScale a b / γ) ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := prop_entropy_bound
  refine ⟨C, hC, fun {a b} ha hb g₀ Q _ {γ} hγ ↦ ?_⟩
  obtain ⟨hne_int, hlog_int⟩ := hmain ha hb g₀ Q hγ
  have hle_ext : Metric.externalCoveringNumber (Real.toNNReal γ)
      (convexHull ℝ (kernelClassLp ha hb g₀ Q)) ≤
      Metric.coveringNumber (Real.toNNReal γ) (convexHull ℝ (kernelClassLp ha hb g₀ Q)) :=
    Metric.externalCoveringNumber_le_coveringNumber _ _
  have hne_ext : Metric.externalCoveringNumber (Real.toNNReal γ)
      (convexHull ℝ (kernelClassLp ha hb g₀ Q)) ≠ ⊤ :=
    ne_top_of_le_ne_top hne_int hle_ext
  refine ⟨hne_ext, ?_⟩
  have hne_set : (convexHull ℝ (kernelClassLp ha hb g₀ Q)).Nonempty :=
    ⟨kernelRatioLp ha hb g₀ Q ⟨0, neg_nonpos.mpr ha, ha⟩,
      subset_convexHull ℝ _ ⟨⟨0, neg_nonpos.mpr ha, ha⟩, rfl⟩⟩
  have hpos_ext : 0 < ((Metric.externalCoveringNumber (Real.toNNReal γ)
      (convexHull ℝ (kernelClassLp ha hb g₀ Q))).toNat : ℝ) :=
    Nat.cast_pos.mpr (Nat.cast_lt.mp (ENat.natCast_toNat hne_ext ▸
      Metric.externalCoveringNumber_pos_iff.mpr hne_set))
  have htoNat : (Metric.externalCoveringNumber (Real.toNNReal γ)
      (convexHull ℝ (kernelClassLp ha hb g₀ Q))).toNat ≤
      (Metric.coveringNumber (Real.toNNReal γ)
        (convexHull ℝ (kernelClassLp ha hb g₀ Q))).toNat :=
    ENat.natCast_le_natCast.mp
      (by rw [ENat.natCast_toNat hne_ext, ENat.natCast_toNat hne_int]; exact hle_ext)
  exact (Real.log_le_log hpos_ext (Nat.cast_le.mpr htoNat)).trans hlog_int

end KernelClassEntropy

end Papers.arxiv_2608_25997
