module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2609_38725.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Spherical-Cap Probabilities, Radial–Spherical Disintegration, and Beta Asymptotics

Exact finite-dimensional spherical-cap probability formulas, polar disintegration of the
memoryless Gaussian source law, and incomplete-beta factorization with Bohr–Mollerup log-Gamma
asymptotics for `arXiv:2609.38725v2` under standard Lean axioms:

1. **Unit-sphere cap area and coordinate law**: range, antitonicity, Borel measurability, and
   exact identification of `sphericalCapArea k t` with the `uniformSphereMeasure` tail probability
   $\mathbb{P}[\langle e, U \rangle \ge t]$ in all dimensions $k \ge 1$.
2. **Distortion-ball covering on spheres**: exact evaluation of
   `(sphericalReproductionMeasure k r).real (distortionBall d s)` via `sphericalCapArea` and
   specialization at radius $r = \sigma^2 - d$ to `sphericalCapProb`.
3. **Polar decomposition and radial–spherical disintegration of `gaussianSourceMeasure`**:
   chi-squared law of $\|S^k\|^2 / \sigma^2$, centered closed-ball probability, Gamma density
   `sourceEnergyPDF` of `normalizedSourceEnergy`, and disintegration of arbitrary integrable
   observables over radial shells `sphericalReproductionMeasure k (σ ^ 2 * υ)`.
4. **Incomplete-beta factorization and prefactor asymptotics**: definitions of `capPrefactor`
   ($\lambda_k$) and `capCorrection` ($\ell_k$), exact factorization
   $L_k(t) = \lambda_k (1 - t^2)^{(k - 1)/2} \ell_k(1 - t^2)$, two-sided bounds
   $1 \le \ell_k(s) \le (1 - s)^{-1/2}$, and $O(k^{-1})$ expansion of $-\log \lambda_k$.

## Main declarations

- `Papers.arxiv_2609_38725.sphericalCapArea_mem_Icc`,
  `Papers.arxiv_2609_38725.antitone_sphericalCapArea`,
  `Papers.arxiv_2609_38725.measurable_sphericalCapArea`,
  `Papers.arxiv_2609_38725.uniformSphereMeasure_inner_ge_eq_sphericalCapArea`
- `Papers.arxiv_2609_38725.sphericalReproductionMeasure_distortionBall`,
  `Papers.arxiv_2609_38725.sphericalReproductionMeasure_distortionBall_eq_sphericalCapProb`
- `Papers.arxiv_2609_38725.map_norm_sq_div_gaussianSourceMeasure`,
  `Papers.arxiv_2609_38725.gaussianSourceMeasure_real_closedBall_zero`,
  `Papers.arxiv_2609_38725.map_normalizedSourceEnergy_eq_chiSquared_div`,
  `Papers.arxiv_2609_38725.map_normalizedSourceEnergy_eq_withDensity`,
  `Papers.arxiv_2609_38725.integral_gaussianSourceMeasure_eq_radial_spherical`,
  `Papers.arxiv_2609_38725.integral_comp_normalizedSourceEnergy`
- `Papers.arxiv_2609_38725.capPrefactor`, `Papers.arxiv_2609_38725.capCorrection`,
  `Papers.arxiv_2609_38725.sphericalCapArea_eq_capPrefactor_mul`,
  `Papers.arxiv_2609_38725.one_le_capCorrection`,
  `Papers.arxiv_2609_38725.capCorrection_le_inv_sqrt`,
  `Papers.arxiv_2609_38725.exists_abs_neg_log_capPrefactor_sub_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section II, Lemma 1 and Corollary 1,
- Appendix A, Proof of Lemma 1,
- Section II / Section III / Appendix F radial–spherical source decomposition,
- Appendix B, incomplete-beta factorization and Stirling expansion.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Unit-sphere cap area properties and coordinate law -/

/-- For every dimension index `k` and threshold `t`, the normalized spherical-cap area
`sphericalCapArea k t` lies in `[0, 1]`. -/
theorem sphericalCapArea_mem_Icc (k : ℕ) (t : ℝ) : sphericalCapArea k t ∈ Icc (0 : ℝ) 1 := by
  rw [sphericalCapArea_def]
  have h0 := TauCeti.regularizedIncompleteBeta_nonneg (((k : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2)
  have h1 := TauCeti.regularizedIncompleteBeta_le_one (((k : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2)
  split_ifs <;> constructor <;> linarith

/-- Nonnegativity of `sphericalCapArea`. -/
theorem sphericalCapArea_nonneg (k : ℕ) (t : ℝ) : 0 ≤ sphericalCapArea k t :=
  (sphericalCapArea_mem_Icc k t).1

/-- Upper bound `sphericalCapArea k t ≤ 1`. -/
theorem sphericalCapArea_le_one (k : ℕ) (t : ℝ) : sphericalCapArea k t ≤ 1 :=
  (sphericalCapArea_mem_Icc k t).2

/-- For every dimension `k ≥ 1`, `sphericalCapArea k` is nonincreasing in the cap height `t`. -/
theorem antitone_sphericalCapArea {k : ℕ} (hk : 1 ≤ k) : Antitone (sphericalCapArea k) := by
  intro t₁ t₂ h
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · rw [sphericalCapArea_one, sphericalCapArea_one]
    split_ifs <;> linarith
  · have hmono := TauCeti.regularizedIncompleteBeta_monotone (((k : ℝ) - 1) / 2) (1 / 2)
    have hb₁0 := TauCeti.regularizedIncompleteBeta_nonneg (((k : ℝ) - 1) / 2) (1 / 2) (1 - t₁ ^ 2)
    have hb₁1 := TauCeti.regularizedIncompleteBeta_le_one (((k : ℝ) - 1) / 2) (1 / 2) (1 - t₁ ^ 2)
    have hb₂0 := TauCeti.regularizedIncompleteBeta_nonneg (((k : ℝ) - 1) / 2) (1 / 2) (1 - t₂ ^ 2)
    have hb₂1 := TauCeti.regularizedIncompleteBeta_le_one (((k : ℝ) - 1) / 2) (1 / 2) (1 - t₂ ^ 2)
    rw [sphericalCapArea_of_two_le hk2 t₁, sphericalCapArea_of_two_le hk2 t₂]
    split_ifs with h1t₂ ht₂m h0t₂ h1t₁ ht₁m h0t₁ h1t₁' ht₁m' h0t₁'
    all_goals try linarith
    · linarith [hmono (by nlinarith : 1 - t₂ ^ 2 ≤ 1 - t₁ ^ 2)]
    · linarith [hmono (by nlinarith : 1 - t₁ ^ 2 ≤ 1 - t₂ ^ 2)]

/-- Borel measurability of `sphericalCapArea k` for `k ≥ 1`. -/
theorem measurable_sphericalCapArea {k : ℕ} (hk : 1 ≤ k) : Measurable (sphericalCapArea k) :=
  (antitone_sphericalCapArea hk).measurable

private lemma measureReal_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  simp [Measure.real, Measure.map_apply hf hs]

private lemma betaMeasure_singleton (α β y : ℝ) : betaMeasure α β {y} = 0 := by
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ (measurableSet_singleton y)]
  simp

private lemma measureReal_Ici_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (y : ℝ) :
    (betaMeasure α β).real (Ici y) = 1 - TauCeti.regularizedIncompleteBeta α β y := by
  have hunion : Ici y = Ioi y ∪ {y} := by ext x; simp [le_iff_lt_or_eq]
  have hmeas : betaMeasure α β (Ici y) = betaMeasure α β (Ioi y) := by
    rw [hunion, measure_union (by simp) (measurableSet_singleton y),
      betaMeasure_singleton α β y, add_zero]
  rw [Measure.real, hmeas, ← Measure.real, TauCeti.Probability.measureReal_Ioi_betaMeasure hα hβ]

private lemma uniformSphereMeasure_inner_neg_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (s : ℝ) :
    (TauCeti.Probability.uniformSphereMeasure E).real (Metric.closedSphericalCap (-v) s) =
      (TauCeti.Probability.uniformSphereMeasure E).real (Metric.closedSphericalCap v s) := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hneg : μ.map (fun u : Metric.sphere (0 : E) 1 ↦ -u) = μ :=
    (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
  have hset : MeasurableSet (Metric.closedSphericalCap v s) :=
    (Metric.isClosed_closedSphericalCap v s).measurableSet
  have hpre : (fun u : Metric.sphere (0 : E) 1 ↦ -u) ⁻¹' Metric.closedSphericalCap v s =
      Metric.closedSphericalCap (-v) s := by
    ext u
    exact Metric.neg_mem_closedSphericalCap
  rw [← hpre, ← measureReal_map measurable_neg hset, hneg]

private lemma uniformSphereMeasure_inner_ge_of_nonneg {k : ℕ} (hk : 2 ≤ k)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))).real
        (Metric.closedSphericalCap (e : EuclideanSpace ℝ (Fin k)) t) =
      (1 / 2 : ℝ) *
        TauCeti.regularizedIncompleteBeta (((k : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2) := by
  let E := EuclideanSpace ℝ (Fin k)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hdim : 2 ≤ Module.finrank ℝ E := by simpa [E] using hk
  have ha : 0 < ((k : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have he_norm : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
  have hsq_law : μ.map (fun u : Metric.sphere (0 : E) 1 ↦ ⟪(e : E), u.val⟫ ^ 2) =
      betaMeasure (1 / 2) (((k : ℝ) - 1) / 2) := by
    simpa [E, he_norm] using TauCeti.Probability.map_sq_inner_uniformSphereMeasure hdim (e : E)
  have hmeas_neg : ∀ r : ℝ, MeasurableSet (Metric.closedSphericalCap (-(e : E)) r) :=
    fun r ↦ (Metric.isClosed_closedSphericalCap (-(e : E)) r).measurableSet
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial E := inferInstance
    have hzero_null : μ {u : Metric.sphere (0 : E) 1 | ⟪(e : E), u.val⟫ = 0} = 0 := by
      have hpre : {u : Metric.sphere (0 : E) 1 | ⟪(e : E), u.val⟫ = 0} =
          (fun u : Metric.sphere (0 : E) 1 ↦ ⟪(e : E), u.val⟫ ^ 2) ⁻¹' {(0 : ℝ)} := by
        ext u; simp
      rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0), hsq_law]
      exact betaMeasure_singleton _ _ 0
    have hinter :
        Metric.closedSphericalCap (e : E) 0 ∩ Metric.closedSphericalCap (-(e : E)) 0 =
          {u : Metric.sphere (0 : E) 1 | ⟪(e : E), u.val⟫ = 0} := by
      ext u
      simp only [mem_inter_iff, Metric.mem_closedSphericalCap, inner_neg_right, mem_ofPred_eq,
        real_inner_comm u.val (e : E)]
      exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
    have hunion :
        Metric.closedSphericalCap (e : E) 0 ∪ Metric.closedSphericalCap (-(e : E)) 0 = univ := by
      ext u
      simp only [mem_union, Metric.mem_closedSphericalCap, inner_neg_right, mem_univ, iff_true]
      rcases le_total 0 ⟪u.val, (e : E)⟫ with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hadd := measure_union_add_inter
      (Metric.closedSphericalCap (e : E) 0) (hmeas_neg 0) (μ := μ)
    rw [hunion, hinter, hzero_null, add_zero, measure_univ] at hadd
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
    change 1 = μ.real _ + μ.real _ at hreal
    rw [uniformSphereMeasure_inner_neg_ge] at hreal
    rw [show (1 : ℝ) - 0 ^ 2 = 1 by ring,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl]
    linarith
  · have hdisj : Disjoint (Metric.closedSphericalCap (e : E) t)
        (Metric.closedSphericalCap (-(e : E)) t) := by
      rw [Set.disjoint_iff]
      intro u hu
      simp only [mem_inter_iff, Metric.mem_closedSphericalCap, inner_neg_right] at hu
      linarith
    have hunion :
        Metric.closedSphericalCap (e : E) t ∪ Metric.closedSphericalCap (-(e : E)) t =
          (fun u : Metric.sphere (0 : E) 1 ↦ ⟪(e : E), u.val⟫ ^ 2) ⁻¹' Ici (t ^ 2) := by
      ext u
      have hcomm : ⟪(u : E), (e : E)⟫ = ⟪(e : E), u.val⟫ := real_inner_comm _ _
      simp only [mem_union, Metric.mem_closedSphericalCap, inner_neg_right, mem_preimage, mem_Ici,
        hcomm]
      constructor
      · rintro (h | h) <;> nlinarith
      · intro hsq
        have habs : t ≤ |⟪(e : E), u.val⟫| := by
          rw [← sq_le_sq₀ ht_pos.le (abs_nonneg _), sq_abs]; exact hsq
        rcases le_abs.mp habs with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
    have hsum : 2 * μ.real (Metric.closedSphericalCap (e : E) t) =
        (betaMeasure (1 / 2) (((k : ℝ) - 1) / 2)).real (Ici (t ^ 2)) := by
      calc
        2 * μ.real (Metric.closedSphericalCap (e : E) t)
            = μ.real (Metric.closedSphericalCap (e : E) t) +
                μ.real (Metric.closedSphericalCap (-(e : E)) t) := by
              rw [uniformSphereMeasure_inner_neg_ge, two_mul]
        _ = μ.real (Metric.closedSphericalCap (e : E) t ∪
              Metric.closedSphericalCap (-(e : E)) t) :=
              (measureReal_union hdisj (hmeas_neg t)).symm
        _ = (μ.map (fun u : Metric.sphere (0 : E) 1 ↦ ⟪(e : E), u.val⟫ ^ 2)).real
              (Ici (t ^ 2)) := by
              rw [hunion, ← measureReal_map (by fun_prop) measurableSet_Ici]
        _ = (betaMeasure (1 / 2) (((k : ℝ) - 1) / 2)).real (Ici (t ^ 2)) := by rw [hsq_law]
    rw [measureReal_Ici_betaMeasure hb ha, TauCeti.regularizedIncompleteBeta_symm hb ha] at hsum
    linarith

/-- Under the uniform distribution on the unit sphere in `EuclideanSpace ℝ (Fin k)` (`k ≥ 1`), the
probability that the inner product with any unit vector `e` is at least `t` equals
`sphericalCapArea k t`. -/
theorem uniformSphereMeasure_inner_ge_eq_sphericalCapArea {k : ℕ} (hk : 1 ≤ k)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (t : ℝ) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))).real
        (Metric.closedSphericalCap (e : EuclideanSpace ℝ (Fin k)) t) =
      sphericalCapArea k t := by
  let E := EuclideanSpace ℝ (Fin k)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have he_norm : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
  have hmeas : ∀ r : ℝ, MeasurableSet (Metric.closedSphericalCap (e : E) r) :=
    fun r ↦ (Metric.isClosed_closedSphericalCap (e : E) r).measurableSet
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · classical
    have hdim : Module.finrank ℝ E = 1 := by simp [E]
    have hdir := TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one hdim e
    let S : Set (Metric.sphere (0 : E) 1) := Metric.closedSphericalCap (e : E) t
    have he_mem : e ∈ S ↔ t ≤ 1 := by simp [S]
    have hne_mem : (-e : Metric.sphere (0 : E) 1) ∈ S ↔ t ≤ -1 := by simp [S]
    have hm : μ S = (1 / 2 : ℝ≥0∞) * S.indicator 1 e + (1 / 2 : ℝ≥0∞) * S.indicator 1 (-e) := by
      rw [show μ = _ from hdir, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' e (hmeas t), Measure.dirac_apply' (-e) (hmeas t),
        smul_eq_mul, smul_eq_mul]
    change μ.real S = sphericalCapArea 1 t
    rw [Measure.real, hm, Set.indicator_apply, Set.indicator_apply, sphericalCapArea_one]
    simp only [Pi.one_apply, he_mem, hne_mem]
    rcases lt_or_ge 1 t with h1 | h1
    · have hm1 : ¬ t ≤ 1 := not_le.mpr h1
      have hm2 : ¬ t ≤ -1 := by linarith
      simp [h1, hm1, hm2]
    · rcases le_or_gt t (-1) with h2 | h2
      · simp [not_lt.mpr h1, h1, h2, ← two_mul]
      · simp [not_lt.mpr h1, h1, not_le.mpr h2]
  · have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial E := inferInstance
    rw [sphericalCapArea_of_two_le hk2]
    rcases le_or_gt 0 t with ht0 | ht_neg
    · have hval := uniformSphereMeasure_inner_ge_of_nonneg hk2 e ht0
      split_ifs with h1t htm
      · have hnp : 1 - t ^ 2 ≤ 0 := by nlinarith
        have ha_ne : (((k : ℝ) - 1) / 2) ≠ 0 := by
          have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
          linarith
        rw [hval, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha_ne _ hnp, mul_zero]
      · linarith
      · exact hval
    · have hdim : 2 ≤ Module.finrank ℝ E := by simpa [E] using hk2
      have hsq_law : μ.map (fun u : Metric.sphere (0 : E) 1 ↦ ⟪(e : E), u.val⟫ ^ 2) =
          betaMeasure (1 / 2) (((k : ℝ) - 1) / 2) := by
        simpa [E, he_norm] using TauCeti.Probability.map_sq_inner_uniformSphereMeasure hdim (e : E)
      have heq_null : μ {u : Metric.sphere (0 : E) 1 | -⟪(e : E), u.val⟫ = -t} = 0 := by
        have hsub : {u : Metric.sphere (0 : E) 1 | -⟪(e : E), u.val⟫ = -t} ⊆
            (fun u : Metric.sphere (0 : E) 1 ↦ ⟪(e : E), u.val⟫ ^ 2) ⁻¹' {t ^ 2} := by
          intro u hu
          simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff] at hu ⊢
          nlinarith
        refine measure_mono_null hsub ?_
        rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton _), hsq_law]
        exact betaMeasure_singleton _ _ _
      have hcompl : (Metric.closedSphericalCap (e : E) t)ᶜ =
          {u : Metric.sphere (0 : E) 1 | -t < -⟪(e : E), u.val⟫} := by
        ext u
        have hcomm : ⟪(u : E), (e : E)⟫ = ⟪(e : E), u.val⟫ := real_inner_comm _ _
        simp only [mem_compl_iff, Metric.mem_closedSphericalCap, not_le, mem_ofPred_eq, hcomm]
        exact neg_lt_neg_iff.symm
      have hle_eq : Metric.closedSphericalCap (-(e : E)) (-t) =
          {u : Metric.sphere (0 : E) 1 | -t < -⟪(e : E), u.val⟫} ∪
            {u : Metric.sphere (0 : E) 1 | -⟪(e : E), u.val⟫ = -t} := by
        ext u
        have hcomm : ⟪(u : E), (e : E)⟫ = ⟪(e : E), u.val⟫ := real_inner_comm _ _
        simp only [mem_union, Metric.mem_closedSphericalCap, inner_neg_right, hcomm,
          mem_ofPred_eq]
        exact ⟨fun h ↦ (lt_or_eq_of_le h).imp_right Eq.symm,
          fun h ↦ h.elim le_of_lt fun heq ↦ by linarith⟩
      have hdisj : Disjoint {u : Metric.sphere (0 : E) 1 | -t < -⟪(e : E), u.val⟫}
          {u : Metric.sphere (0 : E) 1 | -⟪(e : E), u.val⟫ = -t} := by
        rw [Set.disjoint_iff]
        intro u hu
        simp only [mem_inter_iff, mem_ofPred_eq] at hu
        linarith
      have hmeas_eq : MeasurableSet {u : Metric.sphere (0 : E) 1 | -⟪(e : E), u.val⟫ = -t} :=
        (isClosed_eq (continuous_const.inner continuous_subtype_val).neg
          continuous_const).measurableSet
      have hlt_real : μ.real {u : Metric.sphere (0 : E) 1 | -t < -⟪(e : E), u.val⟫} =
          μ.real (Metric.closedSphericalCap (e : E) (-t)) := by
        have hm : μ (Metric.closedSphericalCap (-(e : E)) (-t)) =
            μ {u : Metric.sphere (0 : E) 1 | -t < -⟪(e : E), u.val⟫} := by
          rw [hle_eq, measure_union hdisj hmeas_eq, heq_null, add_zero]
        rw [Measure.real, ← hm, ← Measure.real, uniformSphereMeasure_inner_neg_ge (e : E) (-t)]
      have hprob : μ.real (Metric.closedSphericalCap (e : E) t) =
          1 - μ.real (Metric.closedSphericalCap (e : E) (-t)) := by
        have hc := probReal_compl_eq_one_sub (μ := μ) (hmeas t)
        rw [hcompl, hlt_real] at hc
        linarith
      have hval := uniformSphereMeasure_inner_ge_of_nonneg hk2 e (by linarith : 0 ≤ -t)
      rw [show 1 - (-t) ^ 2 = 1 - t ^ 2 by ring] at hval
      rw [hprob, hval]
      split_ifs with h1t htm h0t
      · linarith
      · have hnp : 1 - t ^ 2 ≤ 0 := by nlinarith
        have ha_ne : (((k : ℝ) - 1) / 2) ≠ 0 := by
          have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
          linarith
        rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha_ne _ hnp]
        ring
      · linarith
      · rfl

/-! ### 2. Spherical-cap probability of squared-error distortion balls -/

/-- For any nonzero center `s` in `EuclideanSpace ℝ (Fin k)` (`k ≥ 1`), positive per-coordinate
reproduction energy `r > 0`, and distortion threshold `d`, the probability under
`sphericalReproductionMeasure k r` of the closed distortion ball `distortionBall d s` equals
`sphericalCapArea k ((‖s‖ ^ 2 + k * r - k * d) / (2 * √(k * r) * ‖s‖))`. -/
theorem sphericalReproductionMeasure_distortionBall {k : ℕ} (hk : 1 ≤ k)
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ≠ 0) {r d : ℝ} (hr : 0 < r) :
    (sphericalReproductionMeasure k r).real (distortionBall d s) =
      sphericalCapArea k
        ((‖s‖ ^ 2 + (k : ℝ) * r - (k : ℝ) * d) / (2 * √((k : ℝ) * r) * ‖s‖)) := by
  let E := EuclideanSpace ℝ (Fin k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkr_pos : 0 < (k : ℝ) * r := mul_pos hk_pos hr
  let R := √((k : ℝ) * r)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hkr_pos
  have hR_sq : R ^ 2 = (k : ℝ) * r := Real.sq_sqrt hkr_pos.le
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  let e : Metric.sphere (0 : E) 1 := ⟨‖s‖⁻¹ • s, by simp [norm_smul, hs_pos.ne']⟩
  have hs_eq : s = ‖s‖ • (e : E) := by
    change s = ‖s‖ • (‖s‖⁻¹ • s); rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hball_meas : MeasurableSet (distortionBall d s) := by
    rw [distortionBall_def]
    exact (isClosed_le ((continuous_const.sub continuous_id).norm.pow 2)
      continuous_const).measurableSet
  let t := (‖s‖ ^ 2 + (k : ℝ) * r - (k : ℝ) * d) / (2 * R * ‖s‖)
  have hpre : (fun u : Metric.sphere (0 : E) 1 ↦ R • u.val) ⁻¹' distortionBall d s =
      Metric.closedSphericalCap (e : E) t := by
    ext u
    have hu_norm : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hnorm_sq :
        ‖s - R • u.val‖ ^ 2 = ‖s‖ ^ 2 + (k : ℝ) * r - 2 * R * ‖s‖ * ⟪u.val, (e : E)⟫ := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hR_pos.le, hu_norm, mul_one, hR_sq]
      nth_rw 2 [hs_eq]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (e : E) u.val]
      ring
    have hden : 0 < 2 * R * ‖s‖ := by positivity
    rw [mem_preimage, mem_distortionBall, Metric.mem_closedSphericalCap]
    rw [hnorm_sq]
    dsimp only [t]
    rw [div_le_iff₀ hden]
    constructor <;> intro h <;> linarith
  rw [sphericalReproductionMeasure_def, measureReal_map (by fun_prop) hball_meas, hpre,
    uniformSphereMeasure_inner_ge_eq_sphericalCapArea hk e t]

/-- Under the uniform distribution on the reproduction sphere of per-coordinate energy `σ^2 - d`
(`0 < d < σ^2`, `k ≥ 1`), the probability of covering a nonzero source vector `s` within
per-symbol squared distortion `d` equals `sphericalCapProb k σ d (normalizedSourceEnergy σ s)`. -/
theorem sphericalReproductionMeasure_distortionBall_eq_sphericalCapProb {k : ℕ} (hk : 1 ≤ k)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ≠ 0) :
    (sphericalReproductionMeasure k (σ ^ 2 - d)).real (distortionBall d s) =
      sphericalCapProb k σ d (normalizedSourceEnergy σ s) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hr : 0 < σ ^ 2 - d := sub_pos.mpr hd.2
  rw [sphericalReproductionMeasure_distortionBall hk hs hr, sphericalCapProb_def,
    normalizedSourceEnergy_def]
  congr 1
  have h1δ : 1 - d / σ ^ 2 = (σ ^ 2 - d) / σ ^ 2 := by field_simp
  have hsqrt_υ : √(‖s‖ ^ 2 / ((k : ℝ) * σ ^ 2)) = ‖s‖ / (√(k : ℝ) * σ) := by
    rw [Real.sqrt_div (sq_nonneg ‖s‖), Real.sqrt_sq (norm_nonneg s),
      Real.sqrt_mul hk_pos.le, Real.sqrt_sq hσ.le]
  have hsqrt_δ : √(1 - d / σ ^ 2) = √(σ ^ 2 - d) / σ := by
    rw [h1δ, Real.sqrt_div hr.le, Real.sqrt_sq hσ.le]
  have hsqrt_kr : √((k : ℝ) * (σ ^ 2 - d)) = √(k : ℝ) * √(σ ^ 2 - d) :=
    Real.sqrt_mul hk_pos.le (σ ^ 2 - d)
  have hs_ne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hsqrt_k_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hsqrt_r_ne : √(σ ^ 2 - d) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  rw [hsqrt_υ, hsqrt_δ, hsqrt_kr]
  field_simp
  rw [Real.sq_sqrt hk_pos.le]
  ring

/-- Range bound `sphericalCapProb k σ d υ ∈ [0, 1]`. -/
theorem sphericalCapProb_mem_Icc (k : ℕ) (σ d υ : ℝ) :
    sphericalCapProb k σ d υ ∈ Icc (0 : ℝ) 1 := by
  rw [sphericalCapProb_def]; exact sphericalCapArea_mem_Icc k _

/-- Nonnegativity of `sphericalCapProb`. -/
theorem sphericalCapProb_nonneg (k : ℕ) (σ d υ : ℝ) : 0 ≤ sphericalCapProb k σ d υ :=
  (sphericalCapProb_mem_Icc k σ d υ).1

/-- Upper bound `sphericalCapProb k σ d υ ≤ 1`. -/
theorem sphericalCapProb_le_one (k : ℕ) (σ d υ : ℝ) : sphericalCapProb k σ d υ ≤ 1 :=
  (sphericalCapProb_mem_Icc k σ d υ).2

/-- Borel measurability of `υ ↦ sphericalCapProb k σ d υ` for `k ≥ 1`. -/
theorem measurable_sphericalCapProb {k : ℕ} (hk : 1 ≤ k) (σ d : ℝ) :
    Measurable (sphericalCapProb k σ d) := by
  rw [funext (sphericalCapProb_def k σ d)]
  exact (measurable_sphericalCapArea hk).comp (by fun_prop)

/-- Range bound `maximalSourceCap k σ d υ ∈ [0, 1]`. -/
theorem maximalSourceCap_mem_Icc (k : ℕ) (σ d υ : ℝ) :
    maximalSourceCap k σ d υ ∈ Icc (0 : ℝ) 1 := by
  rw [maximalSourceCap_def]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact sphericalCapArea_mem_Icc k _

/-- Nonnegativity of `maximalSourceCap`. -/
theorem maximalSourceCap_nonneg (k : ℕ) (σ d υ : ℝ) : 0 ≤ maximalSourceCap k σ d υ :=
  (maximalSourceCap_mem_Icc k σ d υ).1

/-- Upper bound `maximalSourceCap k σ d υ ≤ 1`. -/
theorem maximalSourceCap_le_one (k : ℕ) (σ d υ : ℝ) : maximalSourceCap k σ d υ ≤ 1 :=
  (maximalSourceCap_mem_Icc k σ d υ).2

/-- Borel measurability of `υ ↦ maximalSourceCap k σ d υ` for `k ≥ 1`. -/
theorem measurable_maximalSourceCap {k : ℕ} (hk : 1 ≤ k) (σ d : ℝ) :
    Measurable (maximalSourceCap k σ d) := by
  rw [funext (maximalSourceCap_def k σ d)]
  exact Measurable.ite measurableSet_Iic measurable_const
    ((measurable_sphericalCapArea hk).comp (by fun_prop))

/-! ### 3. Polar decomposition and radial–spherical disintegration of `gaussianSourceMeasure` -/

/-- Borel measurability of `normalizedSourceEnergy σ` on `EuclideanSpace ℝ (Fin k)`. -/
theorem measurable_normalizedSourceEnergy (k : ℕ) (σ : ℝ) :
    Measurable (normalizedSourceEnergy (k := k) σ) := by
  rw [funext (normalizedSourceEnergy_def σ)]
  fun_prop

/-- Under `gaussianSourceMeasure k σ` (`σ > 0`), the scaled squared norm `‖s‖^2 / σ^2` has law
`chiSquaredMeasure k`. -/
theorem map_norm_sq_div_gaussianSourceMeasure {k : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (gaussianSourceMeasure k σ).map (fun s ↦ ‖s‖ ^ 2 / σ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure k := by
  let E := EuclideanSpace ℝ (Fin k)
  rw [gaussianSourceMeasure_eq_map_stdGaussian k σ,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      ((fun s : E ↦ ‖s‖ ^ 2 / σ ^ 2) ∘ fun z : E ↦ σ • z) = fun z : E ↦ ‖z‖ ^ 2 := by
    ext z
    simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow]
    exact mul_div_cancel_left₀ (‖z‖ ^ 2) (pow_ne_zero 2 hσ.ne')
  rw [hcomp, TauCeti.Probability.stdGaussian_map_norm_sq E, finrank_euclideanSpace_fin]

/-- A nondegenerate memoryless Gaussian source in positive dimension `k ≥ 1` assigns mass zero
to `{0}`. -/
theorem gaussianSourceMeasure_singleton_zero {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    gaussianSourceMeasure k σ {0} = 0 := by
  have hpre :
      (fun s : EuclideanSpace ℝ (Fin k) ↦ ‖s‖ ^ 2 / σ ^ 2) ⁻¹' {(0 : ℝ)} = {0} := by
    ext s; simp [pow_ne_zero 2 hσ.ne']
  rw [← hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    map_norm_sq_div_gaussianSourceMeasure hσ]
  exact TauCeti.Probability.chiSquaredMeasure_singleton (by positivity) 0

/-- Under `gaussianSourceMeasure k σ` (`σ > 0`), the probability of the closed centered ball of
radius `R ≥ 0` equals the chi-squared CDF `cdf (chiSquaredMeasure k) (R^2 / σ^2)`. -/
theorem gaussianSourceMeasure_real_closedBall_zero {k : ℕ} {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) :
    (gaussianSourceMeasure k σ).real (Metric.closedBall 0 R) =
      cdf (TauCeti.Probability.chiSquaredMeasure k) (R ^ 2 / σ ^ 2) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hpre : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R =
      (fun s ↦ ‖s‖ ^ 2 / σ ^ 2) ⁻¹' Iic (R ^ 2 / σ ^ 2) := by
    ext s
    simp only [Metric.mem_closedBall, dist_zero_right, mem_preimage, mem_Iic]
    rw [div_le_div_iff_of_pos_right hσ2, sq_le_sq₀ (norm_nonneg s) hR]
  rw [hpre, ← measureReal_map (by fun_prop) measurableSet_Iic,
    map_norm_sq_div_gaussianSourceMeasure hσ, cdf_eq_real]

/-- Under `gaussianSourceMeasure k σ` (`σ > 0`), `normalizedSourceEnergy σ` has the scaled
chi-squared law `(chiSquaredMeasure k).map (fun x ↦ x / k)`. -/
theorem map_normalizedSourceEnergy_eq_chiSquared_div {k : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (gaussianSourceMeasure k σ).map (normalizedSourceEnergy σ) =
      (TauCeti.Probability.chiSquaredMeasure k).map (fun x ↦ x / (k : ℝ)) := by
  have hcomp : normalizedSourceEnergy (k := k) σ =
      (fun x : ℝ ↦ x / (k : ℝ)) ∘ fun s : EuclideanSpace ℝ (Fin k) ↦ ‖s‖ ^ 2 / σ ^ 2 := by
    ext s; rw [normalizedSourceEnergy_def, Function.comp_apply, div_div, mul_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_norm_sq_div_gaussianSourceMeasure hσ]

private lemma map_div_chiSquaredMeasure_eq_gammaMeasure {k : ℕ} (hk : 1 ≤ k) :
    (TauCeti.Probability.chiSquaredMeasure k).map (fun x ↦ x / (k : ℝ)) =
      gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfun : (fun x : ℝ ↦ x / (k : ℝ)) = fun x : ℝ ↦ (k : ℝ)⁻¹ * x := by ext x; ring
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk_pos, hfun,
    TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hk_pos)]
  congr 1; field_simp

/-- Under `gaussianSourceMeasure k σ` (`k ≥ 1`, `σ > 0`), `normalizedSourceEnergy σ` has Lebesgue
density `sourceEnergyPDF k`. -/
theorem map_normalizedSourceEnergy_eq_withDensity {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianSourceMeasure k σ).map (normalizedSourceEnergy σ) =
      volume.withDensity (fun υ ↦ ENNReal.ofReal (sourceEnergyPDF k υ)) := by
  rw [map_normalizedSourceEnergy_eq_chiSquared_div hσ,
    map_div_chiSquaredMeasure_eq_gammaMeasure hk,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  rfl

/-- `sourceEnergyPDF k` integrates to `1` over `(0, ∞)` for every `k ≥ 1`. -/
theorem integral_sourceEnergyPDF_Ioi {k : ℕ} (hk : 1 ≤ k) :
    ∫ υ in Ioi (0 : ℝ), sourceEnergyPDF k υ = 1 := by
  have hk2 : 0 < (k : ℝ) / 2 := by positivity
  have : IsProbabilityMeasure (gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2)) :=
    isProbabilityMeasure_gammaMeasure hk2 hk2
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2) = 1 := by simp
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hk2 hk2] at h1
  rw [← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun υ hυ ↦ ?_
  rw [sourceEnergyPDF_of_nonneg k hυ.out.le,
    show -((k : ℝ) * υ / 2) = -((k : ℝ) / 2 * υ) by ring]
  simp [smul_eq_mul]

private lemma gaussianSourceMeasure_eq_map_gamma_prod_sphere {k : ℕ} (hk : 1 ≤ k) {σ : ℝ}
    (hσ : 0 < σ) :
    gaussianSourceMeasure k σ =
      ((gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2)).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)))).map
          (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
            √((k : ℝ) * (σ ^ 2 * p.1)) • p.2.val) := by
  let E := EuclideanSpace ℝ (Fin k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2 : 0 < (k : ℝ) / 2 := by positivity
  let e : Metric.sphere (0 : E) 1 :=
    ⟨EuclideanSpace.basisFun (Fin k) ℝ ⟨0, by omega⟩,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.1 _)⟩
  have hpolar := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e
  rw [finrank_euclideanSpace_fin] at hpolar
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure k 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg k) one_pos
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  have : IsProbabilityMeasure (gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2)) :=
    isProbabilityMeasure_gammaMeasure hk2 hk2
  have hrad_law : (TauCeti.Probability.chiMeasure k 1).map (fun r : ℝ ↦ r ^ 2 / (k : ℝ)) =
      gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2) := by
    have hcomp : (fun r : ℝ ↦ r ^ 2 / (k : ℝ)) = (fun x : ℝ ↦ x / (k : ℝ)) ∘ fun r : ℝ ↦ r ^ 2 :=
      rfl
    have h1 : (TauCeti.Probability.chiSquaredMeasure k).map (fun x : ℝ ↦ (1 : ℝ) ^ 2 * x) =
        TauCeti.Probability.chiSquaredMeasure k := by simp [one_pow, one_mul]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.chiMeasure_map_sq one_pos, h1,
      map_div_chiSquaredMeasure_eq_gammaMeasure hk]
  let ψ : E → ℝ × Metric.sphere (0 : E) 1 :=
    fun z ↦ (‖z‖ ^ 2 / (k : ℝ), TauCeti.sphereDirection e z)
  have hψ_meas : Measurable ψ :=
    (measurable_norm.pow_const 2 |>.div_const _).prodMk (TauCeti.measurable_sphereDirection e)
  have hψ_law : (stdGaussian E).map ψ =
      (gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2)).prod
        (TauCeti.Probability.uniformSphereMeasure E) := by
    have hψ_eq : ψ = Prod.swap ∘ Prod.map (id : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
        (fun r : ℝ ↦ r ^ 2 / (k : ℝ)) ∘ fun z : E ↦ (TauCeti.sphereDirection e z, ‖z‖) := rfl
    rw [hψ_eq,
      ← Measure.map_map measurable_swap
        ((measurable_id.prodMap (by fun_prop)).comp
          ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm)),
      ← Measure.map_map (measurable_id.prodMap (by fun_prop))
        ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm),
      hpolar, ← Measure.map_prod_map _ _ measurable_id (by fun_prop),
      Measure.map_id, hrad_law, Measure.prod_swap]
  let Φ : ℝ × Metric.sphere (0 : E) 1 → E :=
    fun p ↦ √((k : ℝ) * (σ ^ 2 * p.1)) • p.2.val
  have hΦ_meas : Measurable Φ := by fun_prop
  have hcomp : Φ ∘ ψ = fun z : E ↦ σ • z := by
    ext z
    simp only [Function.comp_apply, Φ, ψ]
    have hrad : (k : ℝ) * (σ ^ 2 * (‖z‖ ^ 2 / (k : ℝ))) = (σ * ‖z‖) ^ 2 := by field_simp
    rw [hrad, Real.sqrt_sq (mul_nonneg hσ.le (norm_nonneg z)), ← smul_smul,
      TauCeti.norm_smul_sphereDirection]
  rw [gaussianSourceMeasure_eq_map_stdGaussian k σ, ← hcomp,
    ← Measure.map_map hΦ_meas hψ_meas, hψ_law]

/-- Radial–spherical disintegration of `gaussianSourceMeasure k σ` (`k ≥ 1`, `σ > 0`): for any
integrable function `g` on `EuclideanSpace ℝ (Fin k)`, its expectation under
`gaussianSourceMeasure k σ` equals the integral over `υ ∈ (0, ∞)` against `sourceEnergyPDF k υ`
of its spherical shell average under `sphericalReproductionMeasure k (σ^2 * υ)`. -/
theorem integral_gaussianSourceMeasure_eq_radial_spherical {k : ℕ} (hk : 1 ≤ k) {σ : ℝ}
    (hσ : 0 < σ) {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg : Integrable g (gaussianSourceMeasure k σ)) :
    ∫ s, g s ∂gaussianSourceMeasure k σ =
      ∫ υ in Ioi (0 : ℝ),
        sourceEnergyPDF k υ * ∫ s, g s ∂sphericalReproductionMeasure k (σ ^ 2 * υ) := by
  let E := EuclideanSpace ℝ (Fin k)
  let μΥ := gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2)
  let μU := TauCeti.Probability.uniformSphereMeasure E
  let Φ : ℝ × Metric.sphere (0 : E) 1 → E :=
    fun p ↦ √((k : ℝ) * (σ ^ 2 * p.1)) • p.2.val
  have hk2 : 0 < (k : ℝ) / 2 := by positivity
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  have : IsProbabilityMeasure μΥ := isProbabilityMeasure_gammaMeasure hk2 hk2
  have hΦ_meas : Measurable Φ := by fun_prop
  have hmap := gaussianSourceMeasure_eq_map_gamma_prod_sphere hk hσ
  let g₀ : E → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h_ae : g =ᵐ[gaussianSourceMeasure k σ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ (gaussianSourceMeasure k σ) := hg.congr h_ae
  have hg₀_prod : Integrable (g₀ ∘ Φ) (μΥ.prod μU) := by
    rw [hmap] at hg₀_int
    exact (integrable_map_measure hg₀_int.aestronglyMeasurable hΦ_meas.aemeasurable).mp hg₀_int
  obtain ⟨M, hM_sub, hM_meas, hM_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp h_ae)
  have hΦM_null : (μΥ.prod μU) (Φ ⁻¹' M) = 0 := by
    rw [← Measure.map_apply hΦ_meas hM_meas, ← hmap]; exact hM_null
  have h_fiber_ae :
      ∀ᵐ υ ∂μΥ, ∫ u, g₀ (Φ (υ, u)) ∂μU =
        ∫ s, g s ∂sphericalReproductionMeasure k (σ ^ 2 * υ) := by
    have hprod_ae : ∀ᵐ p ∂μΥ.prod μU, Φ p ∉ M := by
      rw [ae_iff]
      convert hΦM_null using 2
      ext p; simp
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_ae] with υ hυ
    have hshell_null : sphericalReproductionMeasure k (σ ^ 2 * υ) M = 0 := by
      rw [sphericalReproductionMeasure_def, Measure.map_apply (by fun_prop) hM_meas]
      convert ae_iff.mp hυ using 2
      ext u; simp [Φ]
    have hshell_ae : g =ᵐ[sphericalReproductionMeasure k (σ ^ 2 * υ)] g₀ := by
      rw [EventuallyEq, ae_iff]; exact measure_mono_null hM_sub hshell_null
    rw [integral_congr_ae hshell_ae, sphericalReproductionMeasure_def,
      integral_map (by fun_prop) hg₀_meas.aestronglyMeasurable]
  calc
    ∫ s, g s ∂gaussianSourceMeasure k σ
        = ∫ s, g₀ s ∂gaussianSourceMeasure k σ := integral_congr_ae h_ae
    _ = ∫ p, g₀ (Φ p) ∂(μΥ.prod μU) := by
          rw [hmap, integral_map hΦ_meas.aemeasurable hg₀_meas.aestronglyMeasurable]
    _ = ∫ υ, (∫ u, g₀ (Φ (υ, u)) ∂μU) ∂μΥ := integral_prod (g₀ ∘ Φ) hg₀_prod
    _ = ∫ υ, (∫ s, g s ∂sphericalReproductionMeasure k (σ ^ 2 * υ)) ∂μΥ :=
          integral_congr_ae h_fiber_ae
    _ = ∫ υ in Ioi (0 : ℝ),
          sourceEnergyPDF k υ * ∫ s, g s ∂sphericalReproductionMeasure k (σ ^ 2 * υ) := by
          rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hk2 hk2]
          refine setIntegral_congr_fun measurableSet_Ioi fun υ hυ ↦ ?_
          rw [sourceEnergyPDF_of_nonneg k hυ.out.le,
            show -((k : ℝ) * υ / 2) = -((k : ℝ) / 2 * υ) by ring, smul_eq_mul]

/-- Any measurable radial observable bounded on `(0, ∞)` is integrable under
`gaussianSourceMeasure k σ` (`k ≥ 1`, `σ > 0`). -/
theorem integrable_comp_normalizedSourceEnergy {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    {h : ℝ → ℝ} (hh : Measurable h) (hbdd : ∃ M, ∀ υ > 0, |h υ| ≤ M) :
    Integrable (fun s ↦ h (normalizedSourceEnergy σ s)) (gaussianSourceMeasure k σ) := by
  obtain ⟨M, hM⟩ := hbdd
  have hk2 : 0 < (k : ℝ) / 2 := by positivity
  let μΥ := gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2)
  have : IsProbabilityMeasure μΥ := isProbabilityMeasure_gammaMeasure hk2 hk2
  have hlaw : (gaussianSourceMeasure k σ).map (normalizedSourceEnergy σ) = μΥ := by
    rw [map_normalizedSourceEnergy_eq_chiSquared_div hσ,
      map_div_chiSquaredMeasure_eq_gammaMeasure hk]
  have hh_int : Integrable h μΥ := by
    refine Integrable.of_bound hh.aestronglyMeasurable M ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ((k : ℝ) / 2) ((k : ℝ) / 2)] with υ hυ
    simpa [Real.norm_eq_abs] using hM υ hυ
  rw [← hlaw] at hh_int
  exact (integrable_map_measure hh.aestronglyMeasurable
    (measurable_normalizedSourceEnergy k σ).aemeasurable).mp hh_int

/-- Radial expectation formula under `gaussianSourceMeasure k σ` (`k ≥ 1`, `σ > 0`): for any
measurable function `h : ℝ → ℝ` bounded on `(0, ∞)`, the expectation of
`h (normalizedSourceEnergy σ s)` equals `∫ υ in Ioi 0, sourceEnergyPDF k υ * h υ`. -/
theorem integral_comp_normalizedSourceEnergy {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    {h : ℝ → ℝ} (hh : Measurable h) (hbdd : ∃ M, ∀ υ > 0, |h υ| ≤ M) :
    ∫ s, h (normalizedSourceEnergy σ s) ∂gaussianSourceMeasure k σ =
      ∫ υ in Ioi (0 : ℝ), sourceEnergyPDF k υ * h υ := by
  have hint := integrable_comp_normalizedSourceEnergy hk hσ hh hbdd
  rw [integral_gaussianSourceMeasure_eq_radial_spherical hk hσ hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun υ hυ ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hg_meas : Measurable (fun s : EuclideanSpace ℝ (Fin k) ↦ h (normalizedSourceEnergy σ s)) :=
    hh.comp (measurable_normalizedSourceEnergy k σ)
  have hshell :
      ∫ s, h (normalizedSourceEnergy σ s) ∂sphericalReproductionMeasure k (σ ^ 2 * υ) = h υ := by
    rw [sphericalReproductionMeasure_def,
      integral_map (by fun_prop) hg_meas.aestronglyMeasurable]
    have hconst : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        h (normalizedSourceEnergy σ (√((k : ℝ) * (σ ^ 2 * υ)) • u.val)) = h υ := by
      intro u
      congr 1
      have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hrad : 0 ≤ (k : ℝ) * (σ ^ 2 * υ) := mul_nonneg hk_pos.le (mul_nonneg hσ2.le hυ.out.le)
      rw [normalizedSourceEnergy_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu,
        mul_one, Real.sq_sqrt hrad]
      field_simp
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin k)) := inferInstance
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  rw [hshell]

/-! ### 4. Incomplete-beta factorization and Stirling prefactor asymptotics -/

/-- Gamma prefactor $\lambda_k = \frac{\Gamma(k/2)}{\sqrt{\pi} (k - 1) \Gamma((k - 1)/2)}$
in the local spherical-cap factorization. -/
def capPrefactor (k : ℕ) : ℝ :=
  Real.Gamma ((k : ℝ) / 2) / (√Real.pi * ((k : ℝ) - 1) * Real.Gamma (((k : ℝ) - 1) / 2))

lemma capPrefactor_def (k : ℕ) :
    capPrefactor k =
      Real.Gamma ((k : ℝ) / 2) /
        (√Real.pi * ((k : ℝ) - 1) * Real.Gamma (((k : ℝ) - 1) / 2)) :=
  rfl

/-- Strict positivity of `capPrefactor k` for `k ≥ 2`. -/
theorem capPrefactor_pos {k : ℕ} (hk : 2 ≤ k) : 0 < capPrefactor k := by
  rw [capPrefactor_def]
  have hk_sub : 0 < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hk_sub)
      (Real.Gamma_pos_of_pos (by positivity)))

/-- Bounded beta-integral correction factor
$\ell_k(s) = \frac{k - 1}{2} \int_0^1 \tau^{(k - 3)/2} (1 - s \tau)^{-1/2}\, d\tau$
in the local spherical-cap factorization. -/
def capCorrection (k : ℕ) (s : ℝ) : ℝ :=
  (((k : ℝ) - 1) / 2) *
    ∫ τ in Ioo (0 : ℝ) 1, τ ^ (((k : ℝ) - 3) / 2) * (1 - s * τ) ^ (-(1 / 2 : ℝ))

lemma capCorrection_def (k : ℕ) (s : ℝ) :
    capCorrection k s =
      (((k : ℝ) - 1) / 2) *
        ∫ τ in Ioo (0 : ℝ) 1, τ ^ (((k : ℝ) - 3) / 2) * (1 - s * τ) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Exact incomplete-beta factorization of `sphericalCapArea k t` for `k ≥ 2` and `t ∈ (0, 1)`:
$L_k(t) = \lambda_k (1 - t^2)^{(k - 1)/2} \ell_k(1 - t^2)$. -/
theorem sphericalCapArea_eq_capPrefactor_mul {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    sphericalCapArea k t =
      capPrefactor k * (1 - t ^ 2) ^ (((k : ℝ) - 1) / 2) * capCorrection k (1 - t ^ 2) := by
  set s : ℝ := 1 - t ^ 2
  have hs0 : 0 < s := by nlinarith [ht.1, ht.2]
  have hs1 : s < 1 := by nlinarith [ht.1, ht.2]
  have ha : 0 < ((k : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  rw [sphericalCapArea_of_two_le hk]
  have hnot1 : ¬ 1 ≤ t := not_le.mpr ht.2
  have hnotm : ¬ t ≤ -1 := by linarith [ht.1]
  simp only [hnot1, hnotm, ht.1.le, ↓reduceIte]
  rw [show 1 - t ^ 2 = s from rfl,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hs0.le, hs1.le⟩,
    show ((k : ℝ) - 1) / 2 - 1 = ((k : ℝ) - 3) / 2 by ring,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  have hsub :
      ∫ u in (0 : ℝ)..s, u ^ (((k : ℝ) - 3) / 2) * (1 - u) ^ (-(1 / 2 : ℝ)) =
        s ^ (((k : ℝ) - 1) / 2) *
          ∫ τ in Ioo (0 : ℝ) 1, τ ^ (((k : ℝ) - 3) / 2) * (1 - s * τ) ^ (-(1 / 2 : ℝ)) := by
    have hcomp :=
      intervalIntegral.smul_integral_comp_mul_left
        (f := fun u : ℝ ↦ u ^ (((k : ℝ) - 3) / 2) * (1 - u) ^ (-(1 / 2 : ℝ)))
        (a := (0 : ℝ)) (b := 1) s
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [← hcomp, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr :
        ∫ τ in Ioo (0 : ℝ) 1, (s * τ) ^ (((k : ℝ) - 3) / 2) * (1 - s * τ) ^ (-(1 / 2 : ℝ)) =
          ∫ τ in Ioo (0 : ℝ) 1,
            s ^ (((k : ℝ) - 3) / 2) *
              (τ ^ (((k : ℝ) - 3) / 2) * (1 - s * τ) ^ (-(1 / 2 : ℝ))) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [Real.mul_rpow hs0.le hτ.1.le, mul_assoc]
    rw [hcongr, integral_const_mul, ← mul_assoc]
    congr 1
    nth_rw 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hs0]
    congr 1; ring
  have hbeta : ProbabilityTheory.beta (((k : ℝ) - 1) / 2) (1 / 2) =
      Real.Gamma (((k : ℝ) - 1) / 2) * √Real.pi / Real.Gamma ((k : ℝ) / 2) := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]; congr 2; ring
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hGamma_ne : Real.Gamma (((k : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGamma_k_ne : Real.Gamma ((k : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) / 2)).ne'
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hsub, hbeta, capPrefactor_def, capCorrection_def]
  field_simp

/-- Algebraic identity for $1 - t(\upsilon)^2$ where
$t(\upsilon) = \frac{\upsilon + 1 - 2 \delta}{2 \sqrt{\upsilon} \sqrt{1 - \delta}}$:
$1 - t(\upsilon)^2 =
\frac{\delta}{\upsilon} \left(1 - \frac{(\upsilon - 1)^2}{4 \delta (1 - \delta)}\right)$. -/
theorem one_sub_sq_capThreshold_eq {δ υ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hυ : 0 < υ) :
    1 - ((υ + 1 - 2 * δ) / (2 * √υ * √(1 - δ))) ^ 2 =
      (δ / υ) * (1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ))) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hden : (2 * √υ * √(1 - δ)) ^ 2 = 4 * υ * (1 - δ) := by
    calc
      (2 * √υ * √(1 - δ)) ^ 2 = 4 * (√υ) ^ 2 * (√(1 - δ)) ^ 2 := by ring
      _ = 4 * υ * (1 - δ) := by rw [Real.sq_sqrt hυ.le, Real.sq_sqrt h1δ.le]
  rw [div_pow, hden]
  have hδ_ne : δ ≠ 0 := hδ.1.ne'
  have h1δ_ne : 1 - δ ≠ 0 := h1δ.ne'
  have hυ_ne : υ ≠ 0 := hυ.ne'
  field_simp
  ring

private lemma integrableOn_and_integral_rpow_cap {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (((k : ℝ) - 3) / 2)) (Ioo 0 1) ∧
      (((k : ℝ) - 1) / 2) * (∫ τ in Ioo (0 : ℝ) 1, τ ^ (((k : ℝ) - 3) / 2)) = 1 := by
  set a : ℝ := ((k : ℝ) - 1) / 2
  have ha : 0 < a := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    dsimp [a]; linarith
  have ha1 : ((k : ℝ) - 3) / 2 = a - 1 := by dsimp [a]; ring
  have hint_beta := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := a) (b := 1)).mpr
    ⟨ha, one_pos⟩
  simp only [sub_self, Real.rpow_zero, mul_one] at hint_beta
  have hint : IntegrableOn (fun τ : ℝ ↦ τ ^ (((k : ℝ) - 3) / 2)) (Ioo 0 1) := by rwa [ha1]
  refine ⟨hint, ?_⟩
  have hval := TauCeti.integral_rpow_mul_one_sub_rpow ha one_pos
  simp only [sub_self, Real.rpow_zero, mul_one, ProbabilityTheory.beta_one_right ha,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hval
  rw [ha1, hval, mul_one_div_cancel ha.ne']

private lemma integrableOn_capCorrection_integrand {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (((k : ℝ) - 3) / 2) * (1 - s * τ) ^ (-(1 / 2 : ℝ)))
      (Ioo 0 1) := by
  have hdom :
      IntegrableOn (fun τ : ℝ ↦ τ ^ (((k : ℝ) - 3) / 2) * (1 - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
    (integrableOn_and_integral_rpow_cap hk).1.mul_const _
  have hcont :
      ContinuousOn (fun τ : ℝ ↦ τ ^ (((k : ℝ) - 3) / 2) * (1 - s * τ) ^ (-(1 / 2 : ℝ)))
        (Ioo 0 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const continuousOn_id fun τ hτ ↦ Or.inl hτ.1.ne'
    · exact ContinuousOn.rpow_const
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun τ hτ ↦ Or.inl (by nlinarith [hs.1, hs.2, hτ.1, hτ.2])
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have h1sτ : 1 - s ≤ 1 - s * τ := by nlinarith [hs.1, hτ.2]
  have hrpow_pos : 0 ≤ τ ^ (((k : ℝ) - 3) / 2) := Real.rpow_nonneg hτ.1.le _
  have hsub_pos : 0 ≤ (1 - s * τ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (mul_nonneg hrpow_pos hsub_pos)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos h1s h1sτ (by norm_num)) hrpow_pos

/-- Lower bound `1 ≤ capCorrection k s` for `k ≥ 2` and `s ∈ (0, 1)`. -/
theorem one_le_capCorrection {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 ≤ capCorrection k s := by
  obtain ⟨hmono_int, hmono_val⟩ := integrableOn_and_integral_rpow_cap hk
  have hg_int := integrableOn_capCorrection_integrand hk hs
  have ha : 0 ≤ ((k : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hle : ∫ τ in Ioo (0 : ℝ) 1, τ ^ (((k : ℝ) - 3) / 2) ≤
      ∫ τ in Ioo (0 : ℝ) 1, τ ^ (((k : ℝ) - 3) / 2) * (1 - s * τ) ^ (-(1 / 2 : ℝ)) := by
    refine setIntegral_mono_on hmono_int hg_int measurableSet_Ioo fun τ hτ ↦ ?_
    have hrpow_pos : 0 ≤ τ ^ (((k : ℝ) - 3) / 2) := Real.rpow_nonneg hτ.1.le _
    have h1sτ : 0 < 1 - s * τ := by nlinarith [hs.1, hs.2, hτ.1, hτ.2]
    have h1_le : (1 : ℝ) ≤ (1 - s * τ) ^ (-(1 / 2 : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_nonpos h1sτ (by nlinarith [hs.1, hτ.1] : 1 - s * τ ≤ 1)
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    simpa using mul_le_mul_of_nonneg_left h1_le hrpow_pos
  calc
    1 = (((k : ℝ) - 1) / 2) * ∫ τ in Ioo (0 : ℝ) 1, τ ^ (((k : ℝ) - 3) / 2) := hmono_val.symm
    _ ≤ capCorrection k s := by rw [capCorrection_def]; exact mul_le_mul_of_nonneg_left hle ha

/-- Upper bound `capCorrection k s ≤ (1 - s) ^ (-1/2)` for `k ≥ 2` and `s ∈ (0, 1)`. -/
theorem capCorrection_le_inv_sqrt {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    capCorrection k s ≤ (1 - s) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hmono_int, hmono_val⟩ := integrableOn_and_integral_rpow_cap hk
  have hg_int := integrableOn_capCorrection_integrand hk hs
  have ha : 0 ≤ ((k : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hle := setIntegral_mono_on hg_int (hmono_int.mul_const _) measurableSet_Ioo fun τ hτ ↦ by
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have h1sτ : 1 - s ≤ 1 - s * τ := by nlinarith [hs.1, hτ.2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h1s h1sτ (by norm_num))
      (Real.rpow_nonneg hτ.1.le _)
  calc
    capCorrection k s
        ≤ (((k : ℝ) - 1) / 2) *
            ∫ τ in Ioo (0 : ℝ) 1, τ ^ (((k : ℝ) - 3) / 2) * (1 - s) ^ (-(1 / 2 : ℝ)) := by
          rw [capCorrection_def]; exact mul_le_mul_of_nonneg_left hle ha
    _ = ((((k : ℝ) - 1) / 2) * ∫ τ in Ioo (0 : ℝ) 1, τ ^ (((k : ℝ) - 3) / 2)) *
          (1 - s) ^ (-(1 / 2 : ℝ)) := by rw [integral_mul_const, mul_assoc]
    _ = (1 - s) ^ (-(1 / 2 : ℝ)) := by rw [hmono_val, one_mul]

/-- Explicit Bohr–Mollerup log-Gamma bound showing that for every `k ≥ 2`,
$\left|-\log \lambda_k - \left(\frac{1}{2}\log k + \frac{1}{2}\log(2\pi)\right)\right| \le
\frac{1}{k}$. -/
theorem abs_neg_log_capPrefactor_sub_le_inv {k : ℕ} (hk : 2 ≤ k) :
    |-Real.log (capPrefactor k) -
        ((1 / 2 : ℝ) * Real.log (k : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi))| ≤
      1 / (k : ℝ) := by
  set x : ℝ := ((k : ℝ) - 1) / 2
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx : 0 < x := by dsimp [x]; linarith
  have hx1 : 0 < x + 1 := by linarith
  have hx12 : 0 < x + 1 / 2 := by linarith
  have hx32 : 0 < x + 3 / 2 := by linarith
  have hf_rec : ∀ y : ℝ, 0 < y →
      Real.log (Real.Gamma (y + 1)) = Real.log y + Real.log (Real.Gamma y) := by
    intro y hy
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
  have hconv1 := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr hx) (mem_Ioi.mpr hx1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid1 : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (x + 1) = x + 1 / 2 := by ring
  simp only [Function.comp_apply, smul_eq_mul] at hconv1
  rw [hmid1, hf_rec x hx] at hconv1
  have hconv2 := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr hx12) (mem_Ioi.mpr hx32)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid2 : (1 / 2 : ℝ) * (x + 1 / 2) + (1 / 2 : ℝ) * (x + 3 / 2) = x + 1 := by ring
  have h32 : x + 3 / 2 = (x + 1 / 2) + 1 := by ring
  simp only [Function.comp_apply, smul_eq_mul] at hconv2
  rw [hmid2, h32, hf_rec x hx, hf_rec (x + 1 / 2) hx12] at hconv2
  have hneg_log : -Real.log (capPrefactor k) =
      (1 / 2 : ℝ) * Real.log Real.pi + Real.log 2 + Real.log x -
        (Real.log (Real.Gamma (x + 1 / 2)) - Real.log (Real.Gamma x)) := by
    have hk_eq : (k : ℝ) / 2 = x + 1 / 2 := by dsimp [x]; ring
    have hx_eq : ((k : ℝ) - 1) / 2 = x := rfl
    have hk1_eq : (k : ℝ) - 1 = 2 * x := by dsimp [x]; ring
    rw [capPrefactor_def, hk_eq, hx_eq, hk1_eq,
      Real.log_div (Real.Gamma_pos_of_pos hx12).ne'
        (mul_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by positivity))
          (Real.Gamma_pos_of_pos hx)).ne',
      Real.log_mul (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by positivity)).ne'
        (Real.Gamma_pos_of_pos hx).ne',
      Real.log_mul (Real.sqrt_pos.mpr Real.pi_pos).ne' (by positivity),
      Real.log_mul two_ne_zero hx.ne', Real.log_sqrt Real.pi_pos.le]
    ring
  have htarget :
      (1 / 2 : ℝ) * Real.log (k : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi) =
        (1 / 2 : ℝ) * Real.log Real.pi + Real.log 2 + (1 / 2 : ℝ) * Real.log (x + 1 / 2) := by
    have hk_two : (k : ℝ) = 2 * (x + 1 / 2) := by dsimp [x]; ring
    rw [hk_two, Real.log_mul two_ne_zero hx12.ne', Real.log_mul two_ne_zero Real.pi_pos.ne']
    ring
  have hdiff_le : -Real.log (capPrefactor k) -
      ((1 / 2 : ℝ) * Real.log (k : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi)) ≤ 0 := by
    rw [hneg_log, htarget]; linarith
  have hlog_ratio : Real.log (x + 1 / 2) - Real.log x ≤ 1 / (2 * x) := by
    rw [← Real.log_div hx12.ne' hx.ne']
    calc
      Real.log ((x + 1 / 2) / x) ≤ (x + 1 / 2) / x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hx12 hx)
      _ = 1 / (2 * x) := by field_simp; ring
  have hinv_le : 1 / (2 * x) ≤ 2 * (1 / (k : ℝ)) := by
    have h2x : (k : ℝ) / 2 ≤ 2 * x := by dsimp [x]; linarith
    have hdiv := one_div_le_one_div_of_le (by positivity : 0 < (k : ℝ) / 2) h2x
    have htwo : 1 / ((k : ℝ) / 2) = 2 * (1 / (k : ℝ)) := by ring
    rwa [htwo] at hdiv
  have hdiff_ge : -(1 / (k : ℝ)) ≤ -Real.log (capPrefactor k) -
      ((1 / 2 : ℝ) * Real.log (k : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi)) := by
    rw [hneg_log, htarget]; linarith
  exact abs_le.mpr ⟨hdiff_ge, le_trans hdiff_le (by positivity)⟩

/-- Asymptotic $O(k^{-1})$ expansion of $-\log \lambda_k$: there exists $C > 0$ such that
$\left|-\log \lambda_k - \left(\frac{1}{2}\log k + \frac{1}{2}\log(2\pi)\right)\right| \le C / k$
for all $k \ge 2$. -/
theorem exists_abs_neg_log_capPrefactor_sub_le :
    ∃ C > 0, ∀ k : ℕ, 2 ≤ k →
      |-Real.log (capPrefactor k) -
          ((1 / 2 : ℝ) * Real.log (k : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi))| ≤
        C / (k : ℝ) :=
  ⟨1, one_pos, fun _ hk ↦ abs_neg_log_capPrefactor_sub_le_inv hk⟩

end Papers.arxiv_2609_38725
