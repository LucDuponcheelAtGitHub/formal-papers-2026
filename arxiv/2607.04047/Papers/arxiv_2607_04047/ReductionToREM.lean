module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04047.OrthogonalInvariance

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Reduction of the Sum-Product Matrix Ensemble to the Non-Gaussian REM

This module completes the formalization of Section 2 (`2_rearrange_to_REM.tex`) of Huang–Hanin
under standard Lean axioms (re-exporting `OrthogonalInvariance` for right-orthogonal invariance,
almost-sure invertibility, and Lemma 3 / `\eqref{eq:REM:first:derivation}`): removal of the sphere
supremum via sharp linear and square-root pointwise comparison (Lemma 4), conditional chi-squared
concentration around the truncated-product average (Lemma 5), and its logarithmic consequence
(Corollary 6).

## Main declarations

* **Pointwise-to-supremum comparison (Lemma 4)**:
  `exists_unit_norm_matVec_ge_topSingularValue_mul_abs_inner`,
  `measureReal_stdGaussian_abs_inner_div_norm_le`, `lem_sup_to_pointwise_unnormalized`,
  `lem_sup_to_pointwise_linear`, `lem_sup_to_pointwise`.
* **Quadratic and logarithmic concentration (Lemma 5 and Corollary 6)**:
  `chiSquaredMeasure_abs_div_sub_one_gt_le`, `lem_Hanson_Wright_explicit`, `lem_Hanson_Wright`,
  `cor_log_Hanson_Wright_explicit`, `cor_log_Hanson_Wright`.

## Source correspondence

* Lemma 4: `2_rearrange_to_REM.tex`.
* Lemma 5: `2_rearrange_to_REM.tex`.
* Corollary 6: `2_rearrange_to_REM.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_04047

/-! ### 1. Lemma 4 (`lem:sup:to:pointwise`) -/

section Lemma4SupToPointwise

private lemma eq_zero_of_quadratic_nonpos {a b : ℝ} (h : ∀ t : ℝ, b * t + a * t ^ 2 ≤ 0) :
    b = 0 := by
  by_contra hb
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · let t : ℝ := -((-b) / (2 * (|a| + 1)))
    have h1 := h t
    have habs : a * t ^ 2 ≥ -|a| * t ^ 2 := by
      have := neg_abs_le a
      nlinarith [sq_nonneg t]
    have hstrict : 0 < b * t - |a| * t ^ 2 := by
      have hden : 0 < 2 * (|a| + 1) := by positivity
      have ht_eq : t = b / (2 * (|a| + 1)) := by dsimp only [t]; ring
      rw [ht_eq]
      have hcalc : b * (b / (2 * (|a| + 1))) - |a| * (b / (2 * (|a| + 1))) ^ 2 =
          (b ^ 2 / (2 * (|a| + 1)) ^ 2) * (2 + |a|) := by
        field_simp [hden.ne']; ring
      rw [hcalc]
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have h2a : 0 < 2 + |a| := by positivity
      positivity
    linarith
  · let t : ℝ := b / (2 * (|a| + 1))
    have h1 := h t
    have habs : a * t ^ 2 ≥ -|a| * t ^ 2 := by
      have := neg_abs_le a
      nlinarith [sq_nonneg t]
    have hstrict : 0 < b * t - |a| * t ^ 2 := by
      have hden : 0 < 2 * (|a| + 1) := by positivity
      have hcalc : b * t - |a| * t ^ 2 = (b ^ 2 / (2 * (|a| + 1)) ^ 2) * (2 + |a|) := by
        dsimp only [t]; field_simp [hden.ne']; ring
      rw [hcalc]
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos hgt
      have h2a : 0 < 2 + |a| := by positivity
      positivity
    linarith

/-- Deterministic leading-right-singular-vector lower bound: for any $1 \le n$ and
$A \in \mathbb{R}^{n \times n}$, there exists a unit maximizer $v_1 \in \mathcal{S}^{n-1}$ such
that $\|A u\| \ge s_1(A) |\langle u, v_1 \rangle|$ for every $u \in \mathbb{R}^n$. -/
theorem exists_unit_norm_matVec_ge_topSingularValue_mul_abs_inner {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ v₁ ∈ unitSphere n, ∀ u : EuclideanSpace ℝ (Fin n),
      topSingularValue A * |⟪u, v₁⟫| ≤ ‖matVec A u‖ := by
  have hne : (unitSphere n).Nonempty := unitSphere_nonempty hn
  obtain ⟨v₁, hv₁, hmax⟩ := (isCompact_unitSphere n).exists_isMaxOn hne
    (continuous_norm.comp (continuous_matVec_right A)).continuousOn
  have hv₁_norm : ‖v₁‖ = 1 := mem_unitSphere_iff.mp hv₁
  have hv₁_s1 : ‖matVec A v₁‖ = topSingularValue A := by
    refine le_antisymm (norm_matVec_le_topSingularValue_of_mem_unitSphere A hv₁) ?_
    rw [topSingularValue_eq_sSup_unitSphere hn]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ
  have hortho : ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, v₁⟫ = 0 →
      ⟪matVec A v₁, matVec A w⟫ = 0 := fun w hw ↦ by
    have hquad : ∀ t : ℝ,
        (2 * ⟪matVec A v₁, matVec A w⟫) * t +
          (‖matVec A w‖ ^ 2 - topSingularValue A ^ 2 * ‖w‖ ^ 2) * t ^ 2 ≤ 0 := fun t ↦ by
      have hbound := norm_matVec_le_topSingularValue_mul_norm A (v₁ + t • w)
      have hsq : ‖matVec A (v₁ + t • w)‖ ^ 2 ≤
          topSingularValue A ^ 2 * ‖v₁ + t • w‖ ^ 2 := by
        have h1 : 0 ≤ ‖matVec A (v₁ + t • w)‖ := norm_nonneg _
        have h2 : 0 ≤ topSingularValue A * ‖v₁ + t • w‖ :=
          mul_nonneg (topSingularValue_nonneg A) (norm_nonneg _)
        nlinarith [sq_nonneg (‖matVec A (v₁ + t • w)‖ - topSingularValue A * ‖v₁ + t • w‖)]
      have hlhs : ‖matVec A (v₁ + t • w)‖ ^ 2 =
          topSingularValue A ^ 2 + 2 * ⟪matVec A v₁, matVec A w⟫ * t +
            ‖matVec A w‖ ^ 2 * t ^ 2 := by
        rw [matVec_add_right, matVec_smul_right, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, inner_smul_right, hv₁_s1]
        ring
      have hrhs : ‖v₁ + t • w‖ ^ 2 = 1 + ‖w‖ ^ 2 * t ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
          real_inner_comm w v₁, hw, hv₁_norm]
        ring
      rw [hlhs, hrhs] at hsq
      linarith
    have h2b := eq_zero_of_quadratic_nonpos hquad
    linarith
  refine ⟨v₁, hv₁, fun u ↦ ?_⟩
  let c : ℝ := ⟪u, v₁⟫
  let w : EuclideanSpace ℝ (Fin n) := u - c • v₁
  have hw_ortho : ⟪w, v₁⟫ = 0 := by
    simp only [w, c, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one, sub_self]
  have hu_eq : u = c • v₁ + w := by simp [w]
  have hsq : (topSingularValue A * |c|) ^ 2 ≤ ‖matVec A u‖ ^ 2 := by
    rw [hu_eq, matVec_add_right, matVec_smul_right, norm_add_sq_real, inner_smul_left,
      RCLike.conj_to_real, hortho w hw_ortho, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hv₁_s1]
    have hnonneg : 0 ≤ ‖matVec A w‖ ^ 2 := sq_nonneg _
    rw [mul_pow, mul_pow, mul_comm (|c| ^ 2)]
    linarith
  have hnonneg : 0 ≤ topSingularValue A * |c| :=
    mul_nonneg (topSingularValue_nonneg A) (abs_nonneg c)
  nlinarith [norm_nonneg (matVec A u),
    sq_nonneg (‖matVec A u‖ - topSingularValue A * |c|)]

private lemma gaussianReal_abs_le_le {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 1 {z : ℝ | |z| ≤ a} ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi) * a) := by
  have hset : {z : ℝ | |z| ≤ a} = Set.Icc (-a) a := by
    ext z; simp [abs_le]
  rw [hset, gaussianReal_apply 0 one_ne_zero]
  have hle : ∀ z : ℝ, gaussianPDF 0 1 z ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) :=
    fun z ↦ by
      rw [gaussianPDF, gaussianPDFReal]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hexp : Real.exp (-z ^ 2 / 2) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z])
      have hinv : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      nlinarith
  calc
    ∫⁻ z in Set.Icc (-a) a, gaussianPDF 0 1 z
        ≤ ∫⁻ _ in Set.Icc (-a) a, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) :=
          setLIntegral_mono' measurableSet_Icc fun z _ ↦ hle z
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * volume (Set.Icc (-a) a) := by
          rw [setLIntegral_const]
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (2 * a) := by
          rw [Real.volume_Icc]; ring_nf
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * a)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * a) := by
          congr 1
          have hpi : 0 < Real.pi := Real.pi_pos
          have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          have hpine : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [h2ne, hpine]
          nlinarith [h2]

/-- Gaussian spherical small-ball estimate: for $1 \le n$, $\varepsilon \in (0, 1)$, and any unit
vector $v \in \mathcal{S}^{n-1}$,
$\gamma_n(\{g \neq 0 : |\langle g, v \rangle| / \|g\| \le \varepsilon / \sqrt{n}\}) \le
\varepsilon$. -/
theorem measureReal_stdGaussian_abs_inner_div_norm_le {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ unitSphere n)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {g | g ≠ 0 ∧ |⟪g, v⟫| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} ≤ ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [← unitSphere_def, mem_unitSphere_iff]; simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have hv' : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := unitSphere_def n ▸ hv
  obtain ⟨U, hU⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (⟨e₀, he₀⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ⟨v, hv'⟩
  have hUe : U e₀ = v := by
    simpa [LinearIsometryEquiv.coe_smul_unitSphere] using congrArg Subtype.val hU
  have hS_meas : MeasurableSet
      {g : EuclideanSpace ℝ (Fin n) | g ≠ 0 ∧ |⟪g, v⟫| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} := by
    rw [show {g : EuclideanSpace ℝ (Fin n) | g ≠ 0 ∧ |⟪g, v⟫| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} =
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∩
          {g | |⟪g, v⟫| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} by ext g; simp]
    exact (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl.inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hrot :
      (stdGaussian (EuclideanSpace ℝ (Fin n)))
          {g | g ≠ 0 ∧ |⟪g, v⟫| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} =
        (stdGaussian (EuclideanSpace ℝ (Fin n)))
          {g | g ≠ 0 ∧ |g i₀| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} := by
    conv_lhs => rw [← stdGaussian_map U]
    rw [Measure.map_apply U.continuous.measurable hS_meas]
    congr 1; ext g
    simp only [mem_preimage, Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map]
    rw [← hUe, U.inner_map_map]
    have hinner : ⟪g, e₀⟫ = g i₀ := by
      simp [e₀, EuclideanSpace.single, PiLp.inner_apply]
    rw [hinner]
    simp
  rw [measureReal_def, hrot]
  by_cases hn1 : n = 1
  · subst hn1
    have hempty : {g : EuclideanSpace ℝ (Fin 1) |
        g ≠ 0 ∧ |g i₀| / ‖g‖ ≤ ε / Real.sqrt (1 : ℝ)} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hg
      have hnorm : ‖g‖ = |g i₀| := by
        rw [EuclideanSpace.norm_eq]
        simp [i₀, Real.sqrt_sq_eq_abs]
      have hpos : 0 < |g i₀| := hnorm ▸ norm_pos_iff.mpr hg
      rw [hnorm, div_self hpos.ne', Real.sqrt_one, div_one]
      exact hε.2
    rw [Nat.cast_one, hempty, measure_empty, ENNReal.toReal_zero]
    exact hε.1.le
  have hn2 : 2 ≤ n := by omega
  have hne_eps : 0 < (n : ℝ) - ε ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [hε.1, hε.2]
  let α : ℝ := ε / Real.sqrt ((n : ℝ) - ε ^ 2)
  have hα_pos : 0 < α := div_pos hε.1 (Real.sqrt_pos.mpr hne_eps)
  set μ₀ : Measure ℝ := gaussianReal 0 1
  set μ_rest : Measure ({j : Fin n // j ≠ i₀} → ℝ) :=
    Measure.pi fun _ : {j : Fin n // j ≠ i₀} ↦ gaussianReal 0 1
  let eSplit := Equiv.piSplitAt i₀ (fun _ : Fin n ↦ ℝ)
  have hmp_split : MeasurePreserving eSplit (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (μ₀.prod μ_rest) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ gaussianReal 0 1) i₀
  have hmp_euc : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hS0_meas : MeasurableSet
      {g : EuclideanSpace ℝ (Fin n) | g ≠ 0 ∧ |g i₀| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} := by
    rw [show {g : EuclideanSpace ℝ (Fin n) | g ≠ 0 ∧ |g i₀| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} =
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∩
          {g | |g i₀| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} by ext g; simp]
    exact (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl.inter
      (measurableSet_le (by fun_prop) measurable_const)
  rw [← hmp_euc.map_eq, Measure.map_apply hmp_euc.measurable hS0_meas]
  let R : ({j : Fin n // j ≠ i₀} → ℝ) → ℝ :=
    fun y ↦ Real.sqrt (∑ j : {j : Fin n // j ≠ i₀}, y j ^ 2)
  have hR_meas : Measurable R := by dsimp only [R]; fun_prop
  have hsub : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      {g | g ≠ 0 ∧ |g i₀| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} ⊆
      eSplit ⁻¹' {p : ℝ × ({j : Fin n // j ≠ i₀} → ℝ) | |p.1| ≤ α * R p.2} := by
    intro x ⟨hx_ne, hx_le⟩
    simp only [mem_preimage, Set.mem_ofPred_eq, eSplit, Equiv.piSplitAt_apply]
    have hx_norm_pos : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ :=
      norm_pos_iff.mpr hx_ne
    have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        x i₀ ^ 2 + R (fun j : {j : Fin n // j ≠ i₀} ↦ x j.1) ^ 2 := by
      have hsum_nonneg : 0 ≤ ∑ j : {j : Fin n // j ≠ i₀}, x j.1 ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt hsum_nonneg,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      refine Finset.sum_bij (fun j hj ↦ (⟨j, Finset.ne_of_mem_erase hj⟩ : {j : Fin n // j ≠ i₀}))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hratio : |x i₀| ≤ (ε / Real.sqrt (n : ℝ)) *
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ :=
      (div_le_iff₀ hx_norm_pos).mp hx_le
    have hsq_le : x i₀ ^ 2 ≤ (ε ^ 2 / (n : ℝ)) *
        (x i₀ ^ 2 + R (fun j : {j : Fin n // j ≠ i₀} ↦ x j.1) ^ 2) := by
      have h1 : |x i₀| ^ 2 ≤ ((ε / Real.sqrt (n : ℝ)) *
          ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hratio 2
      rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt hn_pos.le, hnorm_sq] at h1
      exact h1
    have hmul_n : ((n : ℝ) - ε ^ 2) * x i₀ ^ 2 ≤
        ε ^ 2 * R (fun j : {j : Fin n // j ≠ i₀} ↦ x j.1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq_le hn_pos.le
      have hcancel : (n : ℝ) * (ε ^ 2 / (n : ℝ) *
          (x i₀ ^ 2 + R (fun j : {j : Fin n // j ≠ i₀} ↦ x j.1) ^ 2)) =
          ε ^ 2 * (x i₀ ^ 2 + R (fun j : {j : Fin n // j ≠ i₀} ↦ x j.1) ^ 2) := by
        field_simp [hn_pos.ne']
      rw [hcancel] at hmul
      linarith
    have hsq_final : |x i₀| ^ 2 ≤ (α * R (fun j : {j : Fin n // j ≠ i₀} ↦ x j.1)) ^ 2 := by
      rw [sq_abs, mul_pow, show α ^ 2 = ε ^ 2 / ((n : ℝ) - ε ^ 2) by
        dsimp only [α]; rw [div_pow, Real.sq_sqrt hne_eps.le]]
      rw [div_mul_eq_mul_div, le_div_iff₀ hne_eps]
      linarith
    have hrhs_nonneg : 0 ≤ α * R (fun j : {j : Fin n // j ≠ i₀} ↦ x j.1) :=
      mul_nonneg hα_pos.le (Real.sqrt_nonneg _)
    nlinarith [abs_nonneg (x i₀),
      sq_nonneg (|x i₀| - α * R (fun j : {j : Fin n // j ≠ i₀} ↦ x j.1))]
  have hA_meas : MeasurableSet {p : ℝ × ({j : Fin n // j ≠ i₀} → ℝ) | |p.1| ≤ α * R p.2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hsq_int : Integrable (fun y : {j : Fin n // j ≠ i₀} → ℝ ↦ R y ^ 2) μ_rest := by
    have hfun : (fun y : {j : Fin n // j ≠ i₀} → ℝ ↦ R y ^ 2) =
        fun y ↦ ∑ j : {j : Fin n // j ≠ i₀}, y j ^ 2 := by
      funext y; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hfun]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hmpj := measurePreserving_eval (fun _ : {j : Fin n // j ≠ i₀} ↦ gaussianReal 0 1) j
    have h2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    exact (hmpj.integrable_comp h2.aestronglyMeasurable).mpr h2
  have hsq_val : ∫ y, R y ^ 2 ∂μ_rest = (n : ℝ) - 1 := by
    have hfun : (fun y : {j : Fin n // j ≠ i₀} → ℝ ↦ R y ^ 2) =
        fun y ↦ ∑ j : {j : Fin n // j ≠ i₀}, y j ^ 2 := by
      funext y; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ ?_]
    · have hterm (j : {j : Fin n // j ≠ i₀}) : ∫ y, y j ^ 2 ∂μ_rest = 1 := by
        have hmpj := measurePreserving_eval (fun _ : {j : Fin n // j ≠ i₀} ↦ gaussianReal 0 1) j
        have h := integral_map (μ := μ_rest) (φ := Function.eval j) (f := fun t : ℝ ↦ t ^ 2)
          (measurable_pi_apply j).aemeasurable (by fun_prop)
        rw [hmpj.map_eq] at h
        rw [← h]; simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
      simp [hterm, Nat.cast_sub hn]
    · have hmpj := measurePreserving_eval (fun _ : {j : Fin n // j ≠ i₀} ↦ gaussianReal 0 1) j
      have h2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      exact (hmpj.integrable_comp h2.aestronglyMeasurable).mpr h2
  have hR_int : Integrable R μ_rest := by
    refine ((integrable_const (1 : ℝ)).add hsq_int).mono' hR_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hR0 : 0 ≤ R y := Real.sqrt_nonneg _
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hR0]
    nlinarith [sq_nonneg (R y - 1)]
  have hR_le : ∫ y, R y ∂μ_rest ≤ Real.sqrt ((n : ℝ) - 1) := by
    set s : ℝ := Real.sqrt ((n : ℝ) - 1)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hn1_pos
    have hpt : ∀ y, R y ≤ (R y ^ 2 / s + s) / 2 := fun y ↦ by
      have hsq : 0 ≤ (R y - s) ^ 2 := sq_nonneg _
      have : 2 * s * R y ≤ R y ^ 2 + s ^ 2 := by linarith
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_add' _ _ _ hs_pos.ne',
        le_div_iff₀ hs_pos]
      nlinarith
    have hrhs_int : Integrable (fun y ↦ (R y ^ 2 / s + s) / 2) μ_rest :=
      ((hsq_int.div_const s).add (integrable_const s)).div_const 2
    calc
      ∫ y, R y ∂μ_rest ≤ ∫ y, (R y ^ 2 / s + s) / 2 ∂μ_rest := integral_mono hR_int hrhs_int hpt
      _ = ((∫ y, R y ^ 2 ∂μ_rest) / s + s) / 2 := by
            rw [integral_div, integral_add (hsq_int.div_const s) (integrable_const s),
              integral_div, integral_const, probReal_univ, one_smul]
      _ = s := by
            rw [hsq_val, show ((n : ℝ) - 1) / s = s by
              rw [div_eq_iff hs_pos.ne']; exact (Real.mul_self_sqrt hn1_pos.le).symm]
            ring
  have hmeas_le :
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
            {g | g ≠ 0 ∧ |g i₀| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)}) ≤
        ENNReal.ofReal ε := by
    calc
      _ ≤ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
            (eSplit ⁻¹' {p : ℝ × ({j : Fin n // j ≠ i₀} → ℝ) | |p.1| ≤ α * R p.2}) :=
          measure_mono hsub
      _ = (μ₀.prod μ_rest) {p | |p.1| ≤ α * R p.2} := by
          rw [← hmp_split.map_eq, Measure.map_apply hmp_split.measurable hA_meas]
      _ = ∫⁻ y, μ₀ {z | |z| ≤ α * R y} ∂μ_rest := Measure.prod_apply_symm hA_meas
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (α * R y)) ∂μ_rest :=
          lintegral_mono fun y ↦ gaussianReal_abs_le_le (mul_nonneg hα_pos.le (Real.sqrt_nonneg _))
      _ = ENNReal.ofReal (∫ y, Real.sqrt (2 / Real.pi) * (α * R y) ∂μ_rest) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((hR_int.const_mul α).const_mul (Real.sqrt (2 / Real.pi)))
            (ae_of_all _ fun y ↦ by positivity)]
      _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * α * ∫ y, R y ∂μ_rest) := by
          congr 1; simp_rw [← mul_assoc, integral_const_mul]
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq2pi : Real.sqrt (2 / Real.pi) ≤ 1 := by
            have hlt : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
            calc Real.sqrt (2 / Real.pi) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hlt
              _ = 1 := Real.sqrt_one
          have hratio_le : Real.sqrt ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) - ε ^ 2) ≤ 1 := by
            refine (div_le_one (Real.sqrt_pos.mpr hne_eps)).mpr (Real.sqrt_le_sqrt ?_)
            nlinarith [hε.1, hε.2]
          calc
            Real.sqrt (2 / Real.pi) * α * ∫ y, R y ∂μ_rest
                ≤ Real.sqrt (2 / Real.pi) * α * Real.sqrt ((n : ℝ) - 1) :=
                  mul_le_mul_of_nonneg_left hR_le (by positivity)
            _ = Real.sqrt (2 / Real.pi) * ε *
                  (Real.sqrt ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) - ε ^ 2)) := by
                  dsimp only [α]; ring
            _ ≤ 1 * ε * 1 := by
                  have h1 : Real.sqrt (2 / Real.pi) * ε ≤ 1 * ε :=
                    mul_le_mul_of_nonneg_right hsq2pi hε.1.le
                  calc
                    Real.sqrt (2 / Real.pi) * ε *
                        (Real.sqrt ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) - ε ^ 2))
                        ≤ Real.sqrt (2 / Real.pi) * ε * 1 :=
                          mul_le_mul_of_nonneg_left hratio_le
                            (mul_nonneg (Real.sqrt_nonneg _) hε.1.le)
                    _ ≤ 1 * ε * 1 := mul_le_mul_of_nonneg_right h1 zero_le_one
            _ = ε := by ring
  exact ENNReal.toReal_le_of_le_ofReal hε.1.le hmeas_le

private lemma ae_ne_zero_stdGaussian {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ (Fin n)), g ≠ 0 := by
  have hzero : (stdGaussian (EuclideanSpace ℝ (Fin n))) {0} = 0 := by
    have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable (measurableSet_singleton 0)]
    have hsub : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' {0} ⊆
        (fun x : Fin n → ℝ ↦ x ⟨0, hn⟩) ⁻¹' {0} := by
      intro x hx
      have hx0 : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) = 0 := hx
      exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) hx0
    refine measure_mono_null hsub ?_
    have hmp0 := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) ⟨0, hn⟩
    rw [hmp0.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
  rw [ae_iff]
  simpa using hzero

/-- **Sharp unnormalized form of Lemma 4 (`lem:sup:to:pointwise`)**: for $1 \le m, 1 \le n,
1 \le N$, $\varepsilon \in (0, 1)$, and $\theta \in \mathcal{S}^{n-1}$,
$\mathbb{P}\big(|\log \|X \theta\| - \log s_1(X)| \ge \frac{1}{2} \log(n / \varepsilon^2)\big)
\le \varepsilon$. -/
theorem lem_sup_to_pointwise_unnormalized {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (hX : IsSumProductModel P X)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    P.real {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
        Real.log (topSingularValue (sumProductMatrix X ω))| ≥
          (1 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2)} ≤ ε := by
  let _ := hX.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set μX : Measure (Matrix (Fin n) (Fin n) ℝ) := P.map (sumProductMatrix X)
  have _ : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable_sumProductMatrix).mpr inferInstance
  set γ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  let B : EuclideanSpace ℝ (Fin n) → Set (Matrix (Fin n) (Fin n) ℝ) := fun u ↦
    {A | |Real.log ‖matVec A u‖ - Real.log (topSingularValue A)| ≥
      (1 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2)}
  have hB_meas (u : EuclideanSpace ℝ (Fin n)) : MeasurableSet (B u) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_matVec_left u))).sub
        (Real.measurable_log.comp (measurable_topSingularValue n))))
  have hpre : {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
      Real.log (topSingularValue (sumProductMatrix X ω))| ≥
        (1 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2)} = (sumProductMatrix X) ⁻¹' B θ := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable_sumProductMatrix (hB_meas θ)]
  have hB_eq : ∀ u ∈ unitSphere n, μX (B u) = μX (B θ) := fun u hu ↦ by
    obtain ⟨R, hR⟩ := exists_orthogonal_matVec_eq hθ hu
    have hmpR := measurePreserving_mul_right_sumProduct hN hX R
    have hpreR : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A * (R : Matrix (Fin n) (Fin n) ℝ)) ⁻¹' B θ =
        B u := by
      ext A
      simp only [mem_preimage, B, Set.mem_ofPred_eq, matVec_mul, hR,
        topSingularValue_mul_orthogonal]
    rw [← hpreR, hmpR.measure_preimage (hB_meas θ).nullMeasurableSet]
  let E : Set (Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {p | p.2 ≠ 0 ∧ p.1 ∈ B (‖p.2‖⁻¹ • p.2)}
  have hE_meas : MeasurableSet E := by
    have hmat : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        matVec p.1 p.2) := by
      have h : (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦ matVec p.1 p.2) =
          (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
            fun p ↦ (fun i ↦ ∑ j : Fin n, p.1 i j * p.2 j) := by
        funext p; ext i; simp [matVec_def, Matrix.mulVec, dotProduct]
      rw [h]
      exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).mul
            ((PiLp.continuous_apply 2 _ j).measurable.comp measurable_snd))
    have hunit : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        ‖p.2‖⁻¹ • p.2) :=
      (continuous_norm.measurable.comp measurable_snd).inv.smul measurable_snd
    have hmv : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        matVec p.1 (‖p.2‖⁻¹ • p.2)) :=
      hmat.comp (measurable_fst.prodMk hunit)
    have hE_eq : E = (Prod.snd ⁻¹' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) ∩
        {p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) |
          (1 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2) ≤
            |Real.log ‖matVec p.1 (‖p.2‖⁻¹ • p.2)‖ - Real.log (topSingularValue p.1)|} := by
      ext p; simp [E, B]
    rw [hE_eq]
    refine ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl.preimage
      measurable_snd).inter ?_
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((Real.measurable_log.comp (continuous_norm.measurable.comp hmv)).sub
        (Real.measurable_log.comp ((measurable_topSingularValue n).comp measurable_fst))))
  have hLHS : (μX.prod γ) E = μX (B θ) := by
    rw [Measure.prod_apply_symm hE_meas]
    have hcongr : (fun g ↦ μX ((fun A ↦ (A, g)) ⁻¹' E)) =ᵐ[γ] fun _ ↦ μX (B θ) := by
      filter_upwards [ae_ne_zero_stdGaussian hn] with g hg
      have hu : ‖g‖⁻¹ • g ∈ unitSphere n := by
        rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
      have hsec : (fun A ↦ (A, g)) ⁻¹' E = B (‖g‖⁻¹ • g) := by
        ext A; simp [E, hg]
      rw [hsec, hB_eq _ hu]
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  have hdet_meas : MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | IsUnit A.det} := by
    have hset : {A : Matrix (Fin n) (Fin n) ℝ | IsUnit A.det} =
        (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.det) ⁻¹' {0}ᶜ := by
      ext A; simp [isUnit_iff_ne_zero]
    rw [hset]
    exact (measurableSet_singleton 0).compl.preimage continuous_id.matrix_det.measurable
  have hae_inv : ∀ᵐ A ∂μX, IsUnit A.det :=
    (ae_map_iff hX.aemeasurable_sumProductMatrix hdet_meas).mpr
      (ae_isUnit_det_sumProductMatrix hm hn hN hX)
  have hRHS : (μX.prod γ) E ≤ ENNReal.ofReal ε := by
    rw [Measure.prod_apply hE_meas]
    calc
      ∫⁻ A, γ (Prod.mk A ⁻¹' E) ∂μX
          ≤ ∫⁻ _, ENNReal.ofReal ε ∂μX := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_inv] with A hA
            obtain ⟨v₁, hv₁, hv₁_bound⟩ :=
              exists_unit_norm_matVec_ge_topSingularValue_mul_abs_inner hn A
            have hs1_pos : 0 < topSingularValue A := topSingularValue_pos_of_isUnit_det hn hA
            have hsub : Prod.mk A ⁻¹' E ⊆
                {g | g ≠ 0 ∧ |⟪g, v₁⟫| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} := by
              intro g ⟨hg, hB_mem⟩
              refine ⟨hg, ?_⟩
              have hg_norm : 0 < ‖g‖ := norm_pos_iff.mpr hg
              have hu : ‖g‖⁻¹ • g ∈ unitSphere n := by
                rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg_norm.ne']
              have hAu_pos : 0 < ‖matVec A (‖g‖⁻¹ • g)‖ :=
                norm_pos_iff.mpr (matVec_ne_zero_of_mem_unitSphere_of_isUnit_det hA hu)
              have hAu_le : ‖matVec A (‖g‖⁻¹ • g)‖ ≤ topSingularValue A :=
                norm_matVec_le_topSingularValue_of_mem_unitSphere A hu
              have hlog_le : Real.log ‖matVec A (‖g‖⁻¹ • g)‖ ≤ Real.log (topSingularValue A) :=
                Real.log_le_log hAu_pos hAu_le
              have hlog_diff :
                  Real.log (topSingularValue A) - Real.log ‖matVec A (‖g‖⁻¹ • g)‖ ≥
                    (1 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2) := by
                have hmem : |Real.log ‖matVec A (‖g‖⁻¹ • g)‖ - Real.log (topSingularValue A)| ≥
                    (1 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2) := hB_mem
                rw [abs_of_nonpos (sub_nonpos.mpr hlog_le)] at hmem
                linarith
              have hlog_rhs : (1 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2) =
                  Real.log (Real.sqrt (n : ℝ) / ε) := by
                rw [Real.log_div (Real.sqrt_ne_zero'.mpr hn_pos) hε.1.ne',
                  Real.log_div hn_pos.ne' (pow_ne_zero 2 hε.1.ne'), Real.log_sqrt hn_pos.le,
                  Real.log_pow]
                push_cast; ring
              rw [← Real.log_div hs1_pos.ne' hAu_pos.ne', hlog_rhs] at hlog_diff
              have hratio_ge : Real.sqrt (n : ℝ) / ε ≤
                  topSingularValue A / ‖matVec A (‖g‖⁻¹ • g)‖ :=
                (Real.log_le_log_iff (div_pos (Real.sqrt_pos.mpr hn_pos) hε.1)
                  (div_pos hs1_pos hAu_pos)).mp hlog_diff
              have hnorm_le : ‖matVec A (‖g‖⁻¹ • g)‖ ≤
                  (ε / Real.sqrt (n : ℝ)) * topSingularValue A := by
                have h1 := (div_le_div_iff₀ hε.1 hAu_pos).mp hratio_ge
                rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
                linarith
              have hinner_le : topSingularValue A * (|⟪g, v₁⟫| / ‖g‖) ≤
                  ‖matVec A (‖g‖⁻¹ • g)‖ := by
                have hb := hv₁_bound (‖g‖⁻¹ • g)
                rwa [inner_smul_left, RCLike.conj_to_real, abs_mul,
                  abs_of_pos (inv_pos.mpr hg_norm), inv_mul_eq_div] at hb
              exact le_of_mul_le_mul_left (hinner_le.trans (by linarith)) hs1_pos
            have hgb := measureReal_stdGaussian_abs_inner_div_norm_le hn hv₁ hε
            rw [measureReal_def] at hgb
            calc
              γ (Prod.mk A ⁻¹' E)
                  ≤ γ {g | g ≠ 0 ∧ |⟪g, v₁⟫| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)} := measure_mono hsub
              _ = ENNReal.ofReal
                    (γ {g | g ≠ 0 ∧ |⟪g, v₁⟫| / ‖g‖ ≤ ε / Real.sqrt (n : ℝ)}).toReal :=
                  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
              _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hgb
      _ = ENNReal.ofReal ε := by rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal hε.1.le (hLHS ▸ hRHS)

/-- **Sharp linear-in-$\varepsilon$ form of Lemma 4 (`lem:sup:to:pointwise`)**: for
$1 \le m, 1 \le n, 1 \le N$, $\varepsilon \in (0, 1)$, and $\theta \in \mathcal{S}^{n-1}$,
$\mathbb{P}\big(\big|\frac{1}{N}\log \|X \theta\| - \frac{1}{N}\sup_{\theta' \in \mathcal{S}^{n-1}}
\log \|X \theta'\|\big| \ge \frac{1}{2N} \log(n / \varepsilon^2)\big) \le \varepsilon$. -/
theorem lem_sup_to_pointwise_linear {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (hX : IsSumProductModel P X)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    P.real {ω | |(1 / (N : ℝ)) * Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
        (1 / (N : ℝ)) * supSphereLogNorm (sumProductMatrix X ω)| ≥
          (1 / (2 * (N : ℝ))) * Real.log ((n : ℝ) / ε ^ 2)} ≤ ε := by
  let _ := hX.isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hae_eq :
      {ω | |(1 / (N : ℝ)) * Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
          (1 / (N : ℝ)) * supSphereLogNorm (sumProductMatrix X ω)| ≥
            (1 / (2 * (N : ℝ))) * Real.log ((n : ℝ) / ε ^ 2)} =ᵐ[P]
        {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
            Real.log (topSingularValue (sumProductMatrix X ω))| ≥
              (1 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2)} := by
    filter_upwards [ae_supSphereLogNorm_eq_log_topSingularValue hm hn hN hX] with ω hω
    simp only [hω, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos),
      show (1 / (2 * (N : ℝ))) * Real.log ((n : ℝ) / ε ^ 2) =
        (1 / (N : ℝ)) * ((1 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2)) by ring]
    exact mul_le_mul_iff_right₀ (one_div_pos.mpr hN_pos)
  rw [measureReal_congr hae_eq]
  exact lem_sup_to_pointwise_unnormalized hm hn hN hX hε hθ

/-- **Lemma 4 (`lem:sup:to:pointwise`)**: there exists a universal constant $C > 0$ such that for
all $1 \le m, 1 \le n, 1 \le N$, $\varepsilon \in (0, 1)$, and $\theta \in \mathcal{S}^{n-1}$,
$\mathbb{P}\big(\big|\frac{1}{N}\log \|X \theta\| - \frac{1}{N}\sup_{\theta' \in \mathcal{S}^{n-1}}
\log \|X \theta'\|\big| \ge \frac{1}{2N} \log(n / \varepsilon^2)\big) \le (C \varepsilon)^{1/2}$.
-/
theorem lem_sup_to_pointwise :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m n N : ℕ}, 1 ≤ m → 1 ≤ n → 1 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
          {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ},
          IsSumProductModel P X →
          ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
            ∀ {θ : EuclideanSpace ℝ (Fin n)}, θ ∈ unitSphere n →
              P.real {ω | |(1 / (N : ℝ)) * Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
                  (1 / (N : ℝ)) * supSphereLogNorm (sumProductMatrix X ω)| ≥
                    (1 / (2 * (N : ℝ))) * Real.log ((n : ℝ) / ε ^ 2)} ≤
                (C * ε) ^ (1 / 2 : ℝ) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro m n N hm hn hN Ω _ P X hX ε hε θ hθ
  refine (lem_sup_to_pointwise_linear hm hn hN hX hε hθ).trans ?_
  rw [one_mul, ← Real.sqrt_eq_rpow]
  have hsq : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε.2]
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.1.le).symm
    _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt hsq

end Lemma4SupToPointwise

/-! ### 2. Lemma 5 (`lem:Hanson:Wright`) -/

section Lemma5HansonWright

private lemma log_one_add_sub_le_neg_quarter_min {ε : ℝ} (hε : 0 ≤ ε) :
    Real.log (1 + ε) - ε ≤ -(1 / 4 : ℝ) * min (ε ^ 2) ε := by
  let g : ℝ → ℝ := fun x ↦ x - x ^ 2 / 4 - Real.log (1 + x)
  have hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (x * (1 - x) / (2 * (1 + x))) x :=
    fun x hx ↦ by
      have hx1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
      exact ((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 4)).sub
        (((hasDerivAt_id' x).const_add 1).log hx1.ne')).congr_deriv (by field_simp; ring))
  have hg_mono : MonotoneOn g (Icc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hg_deriv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx' : x ∈ Icc (0 : ℝ) 1 := interior_subset hx
      have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx'.2
      have h2 : 0 ≤ x := hx'.1
      have h3 : 0 < 1 + x := by linarith
      positivity)
  have hg0 : g 0 = 0 := by simp [g]
  by_cases hle1 : ε ≤ 1
  · have hge : 0 ≤ g ε := hg0 ▸ hg_mono ⟨le_rfl, zero_le_one⟩ ⟨hε, hle1⟩ hε
    have hmin : min (ε ^ 2) ε = ε ^ 2 := min_eq_left (by nlinarith)
    rw [hmin]; dsimp only [g] at hge; linarith
  · have hge1 : 1 ≤ ε := (not_le.mp hle1).le
    have hg1 : 0 ≤ g 1 := hg0 ▸ hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    let h : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) * x - Real.log (1 + x)
    have hh_deriv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt h ((3 * x - 1) / (4 * (1 + x))) x :=
      fun x hx ↦ by
        have hx1 : (0 : ℝ) < 1 + x := by linarith [show (1 : ℝ) ≤ x from hx]
        exact ((((hasDerivAt_id' x).const_mul (3 / 4 : ℝ)).sub
          (((hasDerivAt_id' x).const_add 1).log hx1.ne')).congr_deriv (by field_simp; ring))
    have hh_mono : MonotoneOn h (Ici 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hh_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx' : (1 : ℝ) ≤ x := interior_subset hx
        have hnum : 0 ≤ 3 * x - 1 := by linarith
        have hden : 0 < 4 * (1 + x) := by linarith
        positivity)
    have hh1 : h 1 = g 1 := by simp only [h, g]; ring
    have hhε : 0 ≤ h ε := (hh1 ▸ hg1).trans (hh_mono le_rfl hge1 hge1)
    have hmin : min (ε ^ 2) ε = ε := min_eq_right (by nlinarith)
    rw [hmin]; dsimp only [h] at hhε; linarith

/-- Universal two-sided chi-squared concentration bound: for $k > 0$ and $\varepsilon > 0$,
$\mathbb{P}(|\chi^2_k / k - 1| > \varepsilon) \le 2 \exp(-\frac{1}{8} k \min(\varepsilon^2,
\varepsilon))$. -/
theorem chiSquaredMeasure_abs_div_sub_one_gt_le {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | |x / k - 1| > ε} ≤
      2 * Real.exp (-(1 / 8 : ℝ) * k * min (ε ^ 2) ε) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  have hset : {x : ℝ | |x / k - 1| > ε} =
      {x : ℝ | x < (1 - ε) * k} ∪ {x : ℝ | (1 + ε) * k < x} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, gt_iff_lt, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr ((lt_div_iff₀ hk).mp (by linarith))
      · exact Or.inl ((div_lt_iff₀ hk).mp (by linarith))
    · rintro (h | h)
      · exact Or.inr (by have := (div_lt_iff₀ hk).mpr h; linarith)
      · exact Or.inl (by have := (lt_div_iff₀ hk).mpr h; linarith)
  rw [hset]
  have hupper : (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | (1 + ε) * k < x} ≤
      Real.exp (-(1 / 8 : ℝ) * k * min (ε ^ 2) ε) := by
    have hsub : {x : ℝ | (1 + ε) * k < x} ⊆ {x : ℝ | (1 + ε) * k ≤ x} :=
      fun _ (hx : (1 + ε) * k < _) ↦ le_of_lt hx
    refine (measureReal_mono hsub).trans ?_
    set t : ℝ := ε / (2 * (1 + ε))
    have h1ε : 0 < 1 + ε := by linarith
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have ht_half : t < 2⁻¹ := by
      dsimp only [t]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x))
        (TauCeti.Probability.chiSquaredMeasure k) := by
      have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk, mem_Iio]
        rwa [one_div]
      simpa [integrableExpSet] using hmem
    have h12t : 1 - 2 * t = (1 + ε)⁻¹ := by dsimp only [t]; field_simp; ring
    refine (measure_ge_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure k) (X := id)
      ((1 + ε) * k) ht0 hint).trans ?_
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk.le ht_half, h12t,
      Real.inv_rpow h1ε.le, Real.rpow_neg h1ε.le, inv_inv, Real.rpow_def_of_pos h1ε, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlin : -t * ((1 + ε) * k) + Real.log (1 + ε) * (k / 2) =
        (k / 2) * (Real.log (1 + ε) - ε) := by
      dsimp only [t]; field_simp; ring
    rw [hlin]
    have hmul := mul_le_mul_of_nonneg_left (log_one_add_sub_le_neg_quarter_min hε.le)
      (by positivity : 0 ≤ k / 2)
    linarith
  have hlower : (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | x < (1 - ε) * k} ≤
      Real.exp (-(1 / 8 : ℝ) * k * min (ε ^ 2) ε) := by
    by_cases hε1 : ε < 1
    · have hsub : {x : ℝ | x < (1 - ε) * k} ⊆ {x : ℝ | x ≤ (1 - ε) * k} :=
        fun _ (hx : _ < (1 - ε) * k) ↦ le_of_lt hx
      refine (measureReal_mono hsub).trans
        ((chiSquaredMeasure_le_le_exp_sq hk.le hε.le hε1).trans (Real.exp_le_exp.mpr ?_))
      have hmin : min (ε ^ 2) ε = ε ^ 2 := min_eq_left (by nlinarith)
      rw [hmin]
      have : 0 ≤ k * ε ^ 2 := by positivity
      linarith
    · have hnonpos : (1 - ε) * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
      have hnull : TauCeti.Probability.chiSquaredMeasure k {x : ℝ | x < (1 - ε) * k} = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_)
          (ae_iff.mp (TauCeti.Probability.ae_pos_chiSquaredMeasure hk))
        simp only [Set.mem_ofPred_eq, not_lt] at hx ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  exact (measureReal_union_le _ _).trans ((add_le_add hlower hupper).trans_eq (by ring))

private lemma map_avg_matVec_pi_gaussianFactorLaw {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (φ : Fin m → EuclideanSpace ℝ (Fin n)) :
    (Measure.pi fun _ : Fin m ↦ gaussianFactorLaw n).map
        (fun A ↦ (1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (A i) (φ i)) =
      multivariateGaussian 0
        ((((1 / (m : ℝ)) * ∑ i : Fin m, ‖φ i‖ ^ 2) / (n : ℝ)) •
          (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set μ_top : Measure (Fin m → Matrix (Fin n) (Fin n) ℝ) :=
    Measure.pi fun _ : Fin m ↦ gaussianFactorLaw n
  set κSq : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, ‖φ i‖ ^ 2
  have hκSq_nonneg : 0 ≤ κSq :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let F : (Fin m → Matrix (Fin n) (Fin n) ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun A ↦ (1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (A i) (φ i)
  have hF_meas : Measurable F := by
    dsimp only [F]
    exact (continuous_const_smul _).measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_matVec_left (φ i)).comp (measurable_pi_apply i))
  apply Measure.ext_of_charFun
  ext t
  have hchar_lhs : charFun (μ_top.map F) t =
      ∏ i : Fin m, charFun ((gaussianFactorLaw n).map fun G ↦ matVec G (φ i))
        ((1 / Real.sqrt (m : ℝ)) • t) := by
    rw [charFun_apply, integral_map hF_meas.aemeasurable (by fun_prop)]
    have hexp (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
        Complex.exp (↑⟪F A, t⟫ * Complex.I) =
          ∏ i : Fin m, Complex.exp (↑⟪matVec (A i) (φ i), (1 / Real.sqrt (m : ℝ)) • t⟫ *
            Complex.I) := by
      rw [← Complex.exp_sum]
      congr 1
      simp only [F, inner_smul_left, inner_smul_right, RCLike.conj_to_real, sum_inner,
        Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
    simp_rw [hexp]
    rw [integral_fintype_prod_eq_prod
      (f := fun i G ↦ Complex.exp (↑⟪matVec G (φ i), (1 / Real.sqrt (m : ℝ)) • t⟫ * Complex.I))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [charFun_apply, integral_map (measurable_matVec_left (φ i)).aemeasurable (by fun_prop)]
  rw [hchar_lhs]
  have hterm (i : Fin m) :
      charFun ((gaussianFactorLaw n).map fun G ↦ matVec G (φ i))
          ((1 / Real.sqrt (m : ℝ)) • t) =
        Complex.exp (-((1 / (m : ℝ)) * (‖φ i‖ ^ 2 / (n : ℝ)) * ‖t‖ ^ 2 / 2 : ℝ)) := by
    rw [map_matVec_gaussianFactorLaw hn (φ i),
      charFun_multivariateGaussian (Matrix.PosSemidef.one.smul (by positivity))]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hdot : ((1 / Real.sqrt (m : ℝ)) • t).ofLp ⬝ᵥ ((1 / Real.sqrt (m : ℝ)) • t).ofLp =
        (1 / (m : ℝ)) * ‖t‖ ^ 2 := by
      have h1 : ‖(1 / Real.sqrt (m : ℝ)) • t‖ ^ 2 = (1 / (m : ℝ)) * ‖t‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hm_pos.le]
      rw [← h1, EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    rw [hdot]
    push_cast; ring
  simp_rw [hterm]
  rw [← Complex.exp_sum,
    charFun_multivariateGaussian (Matrix.PosSemidef.one.smul (by positivity))]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hdot_t : t.ofLp ⬝ᵥ t.ofLp = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [hdot_t]
  have hsum : ∑ i : Fin m, -((1 / (m : ℝ)) * (‖φ i‖ ^ 2 / (n : ℝ)) * ‖t‖ ^ 2 / 2) =
      -(κSq / (n : ℝ) * ‖t‖ ^ 2 / 2) := by
    simp only [κSq, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
    ring
  simp_rw [← Complex.ofReal_neg]
  rw [← Complex.ofReal_sum, hsum]
  push_cast; ring

private lemma conditional_Hanson_Wright {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (φ : Fin m → EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin m ↦ gaussianFactorLaw n)
        {A | |‖(1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (A i) (φ i)‖ ^ 2 -
            (1 / (m : ℝ)) * ∑ i : Fin m, ‖φ i‖ ^ 2| >
          ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖φ i‖ ^ 2)} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * min (ε ^ 2) ε)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set μ_top : Measure (Fin m → Matrix (Fin n) (Fin n) ℝ) :=
    Measure.pi fun _ : Fin m ↦ gaussianFactorLaw n
  set κSq : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, ‖φ i‖ ^ 2
  have hκSq_nonneg : 0 ≤ κSq :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases hκSq_nonneg.eq_or_lt with hκ0 | hκ_pos
  · have hφ0 : ∀ i : Fin m, φ i = 0 := fun i ↦ by
      have hsum0 : ∑ j : Fin m, ‖φ j‖ ^ 2 = 0 := by
        have h1 : (1 / (m : ℝ)) * ∑ j : Fin m, ‖φ j‖ ^ 2 = 0 := hκ0.symm
        rcases mul_eq_zero.mp h1 with h | h
        · exfalso; exact (one_div_pos.mpr hm_pos).ne' h
        · exact h
      have hi0 : ‖φ i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (‖φ j‖)).mp
          hsum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    have hempty : {A : Fin m → Matrix (Fin n) (Fin n) ℝ |
        |‖(1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (A i) (φ i)‖ ^ 2 - κSq| > ε * κSq} = ∅ := by
      ext A; simp [hφ0, ← hκ0]
    rw [hempty, measure_empty]; exact bot_le
  · let F : (Fin m → Matrix (Fin n) (Fin n) ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun A ↦ (1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (A i) (φ i)
    have hF_meas : Measurable F := (continuous_const_smul _).measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_matVec_left (φ i)).comp (measurable_pi_apply i))
    have hsq_law : μ_top.map (fun A ↦ ‖F A‖ ^ 2) =
        (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).map (fun x ↦ (κSq / (n : ℝ)) * x) := by
      have h1 : μ_top.map (fun A ↦ ‖F A‖ ^ 2) = (μ_top.map F).map (fun x ↦ ‖x‖ ^ 2) := by
        rw [Measure.map_map (by fun_prop) hF_meas]; rfl
      have hscale :
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
              ((κSq / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
            (stdGaussian (EuclideanSpace ℝ (Fin n))).map
              (fun z ↦ Real.sqrt (κSq / (n : ℝ)) • z) := by
        have h := TauCeti.Probability.map_add_smul_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 (Real.sqrt (κSq / (n : ℝ)))
        simp only [zero_add, smul_zero, multivariateGaussian_zero_one,
          Real.sq_sqrt (div_nonneg hκ_pos.le hn_pos.le)] at h
        exact h.symm
      rw [h1, map_avg_matVec_pi_gaussianFactorLaw hm hn φ, hscale,
        Measure.map_map (by fun_prop) (continuous_const_smul _).measurable]
      have hstd_sq : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ ‖z‖ ^ 2) =
          TauCeti.Probability.chiSquaredMeasure (n : ℝ) := by
        simp
      rw [← hstd_sq, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; funext z
      simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg hκ_pos.le hn_pos.le)]
    have hS_meas : MeasurableSet {y : ℝ | |y - κSq| > ε * κSq} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hpre : {A | |‖F A‖ ^ 2 - κSq| > ε * κSq} =
        (fun A ↦ ‖F A‖ ^ 2) ⁻¹' {y | |y - κSq| > ε * κSq} := rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) hS_meas, hsq_law,
      Measure.map_apply (by fun_prop) hS_meas]
    have hpre2 : (fun x : ℝ ↦ (κSq / (n : ℝ)) * x) ⁻¹' {y | |y - κSq| > ε * κSq} =
        {x : ℝ | |x / (n : ℝ) - 1| > ε} := by
      ext x
      simp only [mem_preimage, Set.mem_ofPred_eq, gt_iff_lt]
      have hfac : (κSq / (n : ℝ)) * x - κSq = (x / (n : ℝ) - 1) * κSq := by ring
      rw [hfac, abs_mul, abs_of_pos hκ_pos]
      exact mul_lt_mul_iff_left₀ hκ_pos
    rw [hpre2]
    let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
    have hbd := chiSquaredMeasure_abs_div_sub_one_gt_le hn_pos hε
    rw [measureReal_def] at hbd
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hbd

/-- **Explicit-constant form of Lemma 5 (`lem:Hanson:Wright`)** with $c = 1/8$: for all $1 \le N$,
$\varepsilon > 0$, and $\theta \in \mathbb{R}^n$,
$\mathbb{P}\big(\big|\|X \theta\|^2 - \frac{1}{m}\sum_{i=1}^m \|X_{i, N-1:1} \theta\|^2\big| >
\varepsilon \frac{1}{m}\sum_{i=1}^m \|X_{i, N-1:1} \theta\|^2\big) \le
2 \exp(-\frac{1}{8} n \min(\varepsilon^2, \varepsilon))$. -/
theorem lem_Hanson_Wright_explicit {m n N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSumProductModel P X) {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin n)) :
    P.real {ω |
        |‖matVec (sumProductMatrix X ω) θ‖ ^ 2 -
            (1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2| >
          ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)} ≤
      2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * min (ε ^ 2) ε) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : {ω | |‖matVec (sumProductMatrix X ω) θ‖ ^ 2 -
        (1 / ((0 : ℕ) : ℝ)) * ∑ i : Fin 0, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2| >
        ε * ((1 / ((0 : ℕ) : ℝ)) *
          ∑ i : Fin 0, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)} = ∅ := by
      ext ω; simp
    rw [hempty, measureReal_empty]; positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hθ0 : θ = 0 := Subsingleton.elim θ 0
    have hempty : {ω | |‖matVec (sumProductMatrix X ω) θ‖ ^ 2 -
        (1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2| >
        ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)} = ∅ := by
      ext ω; simp [hθ0]
    rw [hempty, measureReal_empty]; positivity
  let _ := hX.isProbabilityMeasure
  let E : Set (Fin m × Fin N → Matrix (Fin n) (Fin n) ℝ) :=
    {W | |‖matVec (sumProductMatrix (canonicalFactors m n N) W) θ‖ ^ 2 -
        (1 / (m : ℝ)) *
          ∑ i : Fin m, ‖matVec (truncProductMatrix (canonicalFactors m n N) i W) θ‖ ^ 2| >
      ε * ((1 / (m : ℝ)) *
        ∑ i : Fin m, ‖matVec (truncProductMatrix (canonicalFactors m n N) i W) θ‖ ^ 2)}
  have hS_meas : Measurable (sumProductMatrix (canonicalFactors m n N)) :=
    Measurable.sumProductMatrix fun i j ↦ measurable_canonicalFactors m n N i j
  have hT_meas (i : Fin m) : Measurable (truncProductMatrix (canonicalFactors m n N) i) :=
    Measurable.truncProductMatrix fun j ↦ measurable_canonicalFactors m n N i j
  have hE_meas : MeasurableSet E := by
    have hnormS : Measurable (fun W ↦
        ‖matVec (sumProductMatrix (canonicalFactors m n N) W) θ‖ ^ 2) :=
      (continuous_norm.measurable.comp ((measurable_matVec_left θ).comp hS_meas)).pow_const 2
    have hκ : Measurable (fun W ↦ (1 / (m : ℝ)) *
        ∑ i : Fin m, ‖matVec (truncProductMatrix (canonicalFactors m n N) i W) θ‖ ^ 2) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (continuous_norm.measurable.comp
          ((measurable_matVec_left θ).comp (hT_meas i))).pow_const 2).const_mul _
    exact measurableSet_lt (hκ.const_mul ε) (continuous_abs.measurable.comp (hnormS.sub hκ))
  have hpre : {ω | |‖matVec (sumProductMatrix X ω) θ‖ ^ 2 -
      (1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2| >
      ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)} =
      (fun ω (p : Fin m × Fin N) ↦ X p.1 p.2 ω) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, E, sumProductMatrix_def, productMatrix_def,
      truncProductMatrix_def, canonicalFactors_apply]
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.hasLaw_factors.aemeasurable hE_meas,
    hX.hasLaw_factors.map_eq, sumProductMeasure_def]
  let j_top : Fin N := ⟨N - 1, by omega⟩
  let p : Fin m × Fin N → Prop := fun q ↦ q.2 = j_top
  rw [Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm
    (fun _ : Fin m × Fin N ↦ gaussianFactorLaw n) p hE_meas]
  let eTop : Fin m ≃ {q : Fin m × Fin N // p q} :=
    { toFun := fun i ↦ ⟨(i, j_top), rfl⟩
      invFun := fun q ↦ q.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, j⟩, hj⟩ ↦ Subtype.ext (Prod.ext rfl hj.symm) }
  have hmp_top := measurePreserving_piCongrLeft (fun _ : {q : Fin m × Fin N // p q} ↦
    gaussianFactorLaw n) eTop
  have hfiber (z : {q : Fin m × Fin N // ¬p q} → Matrix (Fin n) (Fin n) ℝ) :
      Measure.pi (fun _ : {q : Fin m × Fin N // p q} ↦ gaussianFactorLaw n)
          {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E} ≤
        ENNReal.ofReal (2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * min (ε ^ 2) ε)) := by
    let W₀ : Fin m × Fin N → Matrix (Fin n) (Fin n) ℝ :=
      (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (fun _ ↦ 0, z)
    let φ : Fin m → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ matVec (truncProductMatrix (canonicalFactors m n N) i W₀) θ
    have htrunc_indep (y : {q : Fin m × Fin N // p q} → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
        truncProductMatrix (canonicalFactors m n N) i
            ((MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z)) =
          truncProductMatrix (canonicalFactors m n N) i W₀ := by
      dsimp only [W₀]
      rw [truncProductMatrix_def, truncProductMatrix_def]
      suffices ∀ k ≤ N - 1,
          matrixProdUpTo (fun j ↦ canonicalFactors m n N i j
              ((MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z))) k =
            matrixProdUpTo (fun j ↦ canonicalFactors m n N i j
              ((MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (fun _ ↦ 0, z))) k from
        this (N - 1) le_rfl
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hkN : k < N := by omega
        rw [matrixProdUpTo_succ_of_lt _ hkN, matrixProdUpTo_succ_of_lt _ hkN, ih (by omega)]
        congr 1
        have hnp : ¬p (i, ⟨k, hkN⟩) := by
          intro hp; have : k = N - 1 := congrArg Fin.val hp; omega
        simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hnp]
    have hsum_eq (y : {q : Fin m × Fin N // p q} → Matrix (Fin n) (Fin n) ℝ) :
        matVec (sumProductMatrix (canonicalFactors m n N)
            ((MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z))) θ =
          (1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (y (eTop i)) (φ i) := by
      rw [matVec_sumProductMatrix]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [productMatrix_eq_mul_truncProductMatrix _ i _ hN, matVec_mul, htrunc_indep y i]
      have htop : canonicalFactors m n N i j_top
          ((MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z)) = y (eTop i) := by
        simp [eTop, p, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      exact congrArg (fun M ↦ matVec M (φ i)) htop
    have hmeas_top : MeasurableSet
        {A : Fin m → Matrix (Fin n) (Fin n) ℝ |
          |‖(1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (A i) (φ i)‖ ^ 2 -
              (1 / (m : ℝ)) * ∑ i : Fin m, ‖φ i‖ ^ 2| >
            ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖φ i‖ ^ 2)} := by
      have hF : Measurable (fun A : Fin m → Matrix (Fin n) (Fin n) ℝ ↦
          ‖(1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (A i) (φ i)‖ ^ 2) :=
        (continuous_norm.measurable.comp ((continuous_const_smul _).measurable.comp
          (Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_matVec_left (φ i)).comp (measurable_pi_apply i)))).pow_const 2
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hF.sub measurable_const))
    have hmp_inv : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Matrix (Fin n) (Fin n) ℝ) eTop).symm
        (Measure.pi fun _ : {q : Fin m × Fin N // p q} ↦ gaussianFactorLaw n)
        (Measure.pi fun _ : Fin m ↦ gaussianFactorLaw n) :=
      hmp_top.symm (MeasurableEquiv.piCongrLeft (fun _ ↦ Matrix (Fin n) (Fin n) ℝ) eTop)
    have hpre_inv :
        {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E} =
          (MeasurableEquiv.piCongrLeft (fun _ ↦ Matrix (Fin n) (Fin n) ℝ) eTop).symm ⁻¹'
            {A : Fin m → Matrix (Fin n) (Fin n) ℝ |
              |‖(1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (A i) (φ i)‖ ^ 2 -
                  (1 / (m : ℝ)) * ∑ i : Fin m, ‖φ i‖ ^ 2| >
                ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖φ i‖ ^ 2)} := by
      ext y
      have hsymm : ∀ i : Fin m,
          (MeasurableEquiv.piCongrLeft (fun _ ↦ Matrix (Fin n) (Fin n) ℝ) eTop).symm y i =
            y (eTop i) := fun i ↦ by
        simp [MeasurableEquiv.piCongrLeft]
      have hφ_eq : ∀ i : Fin m,
          ‖matVec (truncProductMatrix (canonicalFactors m n N) i
            ((MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z))) θ‖ ^ 2 = ‖φ i‖ ^ 2 :=
        fun i ↦ by rw [htrunc_indep y i]
      simp only [Set.mem_ofPred_eq, mem_preimage, E, hsum_eq y, hsymm, hφ_eq]
    rw [hpre_inv, hmp_inv.measure_preimage hmeas_top.nullMeasurableSet]
    exact conditional_Hanson_Wright hm hn φ hε
  have hle :
      (∫⁻ z, Measure.pi (fun _ : {q : Fin m × Fin N // p q} ↦ gaussianFactorLaw n)
          {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E}
        ∂Measure.pi fun _ : {q : Fin m × Fin N // ¬p q} ↦ gaussianFactorLaw n) ≤
        ENNReal.ofReal (2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * min (ε ^ 2) ε)) := by
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal (2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * min (ε ^ 2) ε))
            ∂Measure.pi fun _ : {q : Fin m × Fin N // ¬p q} ↦ gaussianFactorLaw n :=
          lintegral_mono hfiber
      _ = ENNReal.ofReal (2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * min (ε ^ 2) ε)) := by
          rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

/-- **Lemma 5 (`lem:Hanson:Wright`)**: there exists a universal constant $c > 0$ such that for all
$1 \le N$, $\varepsilon > 0$, and $\theta \in \mathbb{R}^n$,
$\mathbb{P}\big(\big|\|X \theta\|^2 - \frac{1}{m}\sum_{i=1}^m \|X_{i, N-1:1} \theta\|^2\big| >
\varepsilon \frac{1}{m}\sum_{i=1}^m \|X_{i, N-1:1} \theta\|^2\big) \le
2 \exp(-c n \min(\varepsilon^2, \varepsilon))$. -/
theorem lem_Hanson_Wright :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n N : ℕ}, 1 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
          {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ},
          IsSumProductModel P X →
          ∀ {ε : ℝ}, 0 < ε → ∀ (θ : EuclideanSpace ℝ (Fin n)),
            P.real {ω |
                |‖matVec (sumProductMatrix X ω) θ‖ ^ 2 -
                    (1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2| >
                  ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)} ≤
              2 * Real.exp (-c * (n : ℝ) * min (ε ^ 2) ε) := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro m n N hN Ω _ P X hX ε hε θ
  exact lem_Hanson_Wright_explicit hN hX hε θ

end Lemma5HansonWright

/-! ### 3. Corollary 6 (`cor:log:Hanson:Wright`) -/

section Corollary6LogHansonWright

private lemma abs_log_one_add_lt {ε Δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hΔ : |Δ| ≤ ε) :
    |Real.log (1 + Δ)| < ε / (1 - ε) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1Δ : 0 < 1 + Δ := by linarith [(abs_le.mp hΔ).1]
  rcases le_or_gt 0 Δ with hΔ0 | hΔneg
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    have hlog : Real.log (1 + Δ) ≤ Δ := by linarith [Real.log_le_sub_one_of_pos h1Δ]
    have hlt : ε < ε / (1 - ε) := by
      rw [lt_div_iff₀ h1ε]; nlinarith [hε.1, hε.2]
    linarith [(abs_le.mp hΔ).2]
  · rw [abs_of_neg (Real.log_neg h1Δ (by linarith)), ← Real.log_inv]
    have hinv_ne : (1 + Δ)⁻¹ ≠ 1 := by
      intro heq
      have h1 : 1 + Δ = 1 := by
        have := congrArg Inv.inv heq; simpa using this
      linarith
    have hstrict : Real.log (1 + Δ)⁻¹ < (1 + Δ)⁻¹ - 1 :=
      Real.log_lt_sub_one_of_pos (inv_pos.mpr h1Δ) hinv_ne
    have hfrac : (1 + Δ)⁻¹ - 1 = (-Δ) / (1 + Δ) := by
      field_simp [h1Δ.ne']; ring
    have hle : (-Δ) / (1 + Δ) ≤ ε / (1 - ε) := by
      rw [div_le_div_iff₀ h1Δ h1ε]
      have h1 : -Δ ≤ ε := by linarith [(abs_le.mp hΔ).1]
      nlinarith [hε.1, h1ε]
    linarith

/-- **Explicit-constant form of Corollary 6 (`cor:log:Hanson:Wright`)** with $c = 1/8$: for all
$1 \le m, 1 \le n, 1 \le N$, $\varepsilon \in (0, 1)$, and
$\theta \in \mathbb{R}^n \setminus \{0\}$,
$\mathbb{P}\big(\big|\log \|X \theta\| - \frac{1}{2} \log\big(\frac{1}{m}\sum_{i=1}^m
\|X_{i, N-1:1} \theta\|^2\big)\big| \ge \frac{\varepsilon}{2(1 - \varepsilon)}\big) \le
2 \exp(-\frac{1}{8} n \varepsilon^2)$. -/
theorem cor_log_Hanson_Wright_explicit {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (hX : IsSumProductModel P X)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    P.real {ω |
        |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
            (1 / 2 : ℝ) *
              Real.log ((1 / (m : ℝ)) *
                ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)| ≥
          ε / (2 * (1 - ε))} ≤
      2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * ε ^ 2) := by
  let _ := hX.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let i₀ : Fin m := ⟨0, hm⟩
  have hκ_ae : ∀ᵐ ω ∂P,
      0 < (1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2 := by
    filter_upwards [ae_norm_matVec_truncProductMatrix_pos hn hX i₀ hθ] with ω hω
    have hsum_pos : 0 < ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos hω)
        (Finset.single_le_sum (f := fun i : Fin m ↦ ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    positivity
  have hsub_ae :
      {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
          (1 / 2 : ℝ) *
            Real.log ((1 / (m : ℝ)) *
              ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)| ≥
          ε / (2 * (1 - ε))} ≤ᵐ[P]
        {ω | |‖matVec (sumProductMatrix X ω) θ‖ ^ 2 -
            (1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2| >
          ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)} := by
    filter_upwards [hκ_ae] with ω hκ hlog
    by_contra hnot
    push Not at hnot
    set κSq : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2
    set Δ : ℝ := (‖matVec (sumProductMatrix X ω) θ‖ ^ 2 - κSq) / κSq
    have hΔ_le : |Δ| ≤ ε := by
      dsimp only [Δ]
      rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
      exact hnot
    have h1Δ : 0 < 1 + Δ := by linarith [(abs_le.mp hΔ_le).1, hε.2]
    have hnorm_sq : ‖matVec (sumProductMatrix X ω) θ‖ ^ 2 = (1 + Δ) * κSq := by
      dsimp only [Δ]; field_simp [hκ.ne']; ring
    have hdiff :
        Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * Real.log κSq =
          (1 / 2 : ℝ) * Real.log (1 + Δ) := by
      have hlog2 : Real.log (‖matVec (sumProductMatrix X ω) θ‖ ^ 2) =
          2 * Real.log ‖matVec (sumProductMatrix X ω) θ‖ := by
        rw [Real.log_pow]; norm_num
      rw [show Real.log ‖matVec (sumProductMatrix X ω) θ‖ =
          (1 / 2 : ℝ) * Real.log (‖matVec (sumProductMatrix X ω) θ‖ ^ 2) by linarith,
        hnorm_sq, Real.log_mul h1Δ.ne' hκ.ne']
      ring
    have hstrict : |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * Real.log κSq| <
        ε / (2 * (1 - ε)) := by
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hlt := abs_log_one_add_lt hε hΔ_le
      have h1ε : 1 - ε ≠ 0 := (sub_pos.mpr hε.2).ne'
      have heq : (1 / 2 : ℝ) * (ε / (1 - ε)) = ε / (2 * (1 - ε)) := by field_simp [h1ε]
      linarith
    exact (not_le_of_gt hstrict) hlog
  have hmin : min (ε ^ 2) ε = ε ^ 2 := min_eq_left (by nlinarith [hε.1, hε.2])
  have hmono :
      P.real {ω |
          |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
              (1 / 2 : ℝ) *
                Real.log ((1 / (m : ℝ)) *
                  ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)| ≥
            ε / (2 * (1 - ε))} ≤
        P.real {ω |
            |‖matVec (sumProductMatrix X ω) θ‖ ^ 2 -
                (1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2| >
              ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  calc
    _ ≤ P.real {ω |
            |‖matVec (sumProductMatrix X ω) θ‖ ^ 2 -
                (1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2| >
              ε * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)} :=
          hmono
    _ ≤ 2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * min (ε ^ 2) ε) :=
          lem_Hanson_Wright_explicit hN hX hε.1 θ
    _ = 2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * ε ^ 2) := by rw [hmin]

/-- **Corollary 6 (`cor:log:Hanson:Wright`)**: there exists a universal constant $c > 0$ such that
for all $1 \le m, 1 \le n, 1 \le N$, $\varepsilon \in (0, 1)$, and
$\theta \in \mathbb{R}^n \setminus \{0\}$,
$\mathbb{P}\big(\big|\log \|X \theta\| - \frac{1}{2} \log\big(\frac{1}{m}\sum_{i=1}^m
\|X_{i, N-1:1} \theta\|^2\big)\big| \ge \frac{\varepsilon}{2(1 - \varepsilon)}\big) \le
2 \exp(-c n \varepsilon^2)$. -/
theorem cor_log_Hanson_Wright :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n N : ℕ}, 1 ≤ m → 1 ≤ n → 1 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
          {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ},
          IsSumProductModel P X →
          ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
            ∀ {θ : EuclideanSpace ℝ (Fin n)}, θ ≠ 0 →
              P.real {ω |
                  |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
                      (1 / 2 : ℝ) *
                        Real.log ((1 / (m : ℝ)) *
                          ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)| ≥
                    ε / (2 * (1 - ε))} ≤
                2 * Real.exp (-c * (n : ℝ) * ε ^ 2) := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro m n N hm hn hN Ω _ P X hX ε hε θ hθ
  exact cor_log_Hanson_Wright_explicit hm hn hN hX hε hθ

end Corollary6LogHansonWright

end Papers.arxiv_2607_04047
