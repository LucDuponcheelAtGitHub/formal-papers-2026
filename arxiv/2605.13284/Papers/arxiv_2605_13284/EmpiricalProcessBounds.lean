module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.EmpiricalProcess.L2Bracketing

import PaperLib.Probability.EmpiricalProcess.Basic
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import PaperLib.Statistics.HighDimensional.SubgaussianProcess

/-!
# Scalar Empirical Process Maximal Bounds via Symmetrization and Dudley Chaining

This module proves the scalar empirical-process deviation tail bound
`measureReal_sSup_empiricalProcess_ge_le` via Rademacher symmetrization and Dudley L²-chaining for
Lipschitz-in-parameter real-valued classes over compact Euclidean parameter sets, together with
finite-dimensional Euclidean sample helper lemmas used in `StochasticEquicontinuity.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2605_13284

section EmpiricalProcessChaining

private lemma expect_units_eq_integral_rademacherProductMeasure
    {n : ℕ} (F : (Fin n → ℝ) → ℝ) :
    (let _ := Classical.decEq (Fin n)
    𝔼 ε : Fin n → ℤˣ, F (fun i ↦ ((ε i : ℤ) : ℝ))) =
      ∫ ω_r : Fin n → Bool,
        F (fun i ↦ rademacherEuclideanVec (Fin n) ω_r i)
        ∂rademacherProductMeasure (Fin n) := by
  let _ := Classical.decEq (Fin n)
  let e1 : Bool ≃ ℤˣ :=
    { toFun := fun b ↦ if b then 1 else -1
      invFun := fun u ↦ decide (u = 1)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide }
  let e : (Fin n → Bool) ≃ (Fin n → ℤˣ) := Equiv.piCongrRight fun _ ↦ e1
  have he_coord : ∀ (ω_r : Fin n → Bool) (i : Fin n),
      ((e ω_r i : ℤ) : ℝ) = rademacherEuclideanVec (Fin n) ω_r i := fun ω_r i ↦ by
    cases h : ω_r i <;> simp [e, e1, rademacherEuclideanVec_apply, h]
  have hcard : (Fintype.card (Fin n → ℤˣ) : ℝ) = (2 : ℝ) ^ n := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_pi]
  rw [Fintype.expect_eq_sum_div_card, hcard, integral_fintype Integrable.of_finite]
  have hsum : ∑ ε : Fin n → ℤˣ, F (fun i ↦ ((ε i : ℤ) : ℝ)) =
      ∑ ω_r : Fin n → Bool, F (fun i ↦ rademacherEuclideanVec (Fin n) ω_r i) := by
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun ω_r _ ↦ by congr 1; ext i; exact he_coord ω_r i
  have hprob : ∀ ω_r : Fin n → Bool,
      (rademacherProductMeasure (Fin n)).real {ω_r} = ((2 : ℝ) ^ n)⁻¹ := fun ω_r ↦ by
    rw [Measure.real, rademacherProductMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
    have hcoord : ∀ i : Fin n,
        (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ {ω_r i}).toReal =
          (2 : ℝ)⁻¹ := fun i ↦ by
      change (bernoulliMeasure true false ⟨1 / 2, _⟩).real {ω_r i} = (2 : ℝ)⁻¹
      cases ω_r i
      · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _
          (MeasurableSingletonClass.measurableSet_singleton _) (by decide) (by decide)]
        norm_num
      · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _
          (MeasurableSingletonClass.measurableSet_singleton _) (by decide) (by decide)]
        norm_num
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hsum, div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω_r _ ↦ by rw [hprob ω_r, smul_eq_mul]

private lemma sqrt_mul_absEmpiricalRademacherComplexity_finset_le_chaining
    {𝓏 : Type*}
    {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → 𝓏)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {t₀ : EuclideanSpace ℝ (Fin d)} (ht₀ : t₀ ∈ K)
    {R : ℝ} (hR : 0 < R) (hKball : K ⊆ Metric.closedBall t₀ R)
    {g : EuclideanSpace ℝ (Fin d) → 𝓏 → ℝ} (hg0 : g t₀ = 0)
    (hg_cont : ∀ z, ContinuousOn (fun t ↦ g t z) K)
    {L D_env : ℝ} (hL : 0 ≤ L) (hD_env : 0 < D_env) {M : 𝓏 → ℝ}
    (hlip : ∀ t ∈ K, ∀ s ∈ K, ∀ z, |g t z - g s z| ≤ L * ‖t - s‖ * M z)
    (henv : ∀ t ∈ K, ∀ z, |g t z| ≤ D_env * M z)
    (F : Finset (EuclideanSpace ℝ (Fin d))) (ht₀F : t₀ ∈ F)
    (hFK : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) :
    √(n : ℝ) * absEmpiricalRademacherComplexity (g '' (F : Set _)) x ≤
      24 * √((d : ℝ) + 1) * D_env * √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2) *
        (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1) := by
  classical
  have hF_ne : F.Nonempty := ⟨t₀, ht₀F⟩
  have hsup_eq : ∀ ε : Fin n → ℤˣ,
      sSup ((fun f : 𝓏 → ℝ ↦
        |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) ''
        (g '' (F : Set _))) =
      F.sup' hF_ne (fun t ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g t (x i)|) := fun ε ↦ by
    rw [← Set.image_comp]
    have himg : ((fun f : 𝓏 → ℝ ↦
        |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) ∘ g) ''
        (F : Set (EuclideanSpace ℝ (Fin d))) =
        (fun t ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g t (x i)|) '' (F : Set _) := by
      simp only [Function.comp_def, Fintype.card_fin]
    rw [himg, ← Finset.sup'_eq_csSup_image]
  simp_rw [absEmpiricalRademacherComplexity_def, hsup_eq]
  rw [expect_units_eq_integral_rademacherProductMeasure (n := n)
    (fun v ↦ F.sup' hF_ne fun t ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, v i * g t (x i)|),
    ← integral_const_mul]
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ξ : Fin n → (Fin n → Bool) → ℝ := fun m ω_r ↦ rademacherEuclideanVec (Fin n) ω_r m
  have hξ_eq : ξ = fun m ω_r ↦ φ (ω_r m) :=
    funext fun m ↦ funext fun ω_r ↦ by simp [ξ, φ, rademacherEuclideanVec_apply]
  have hindep_ξ : iIndepFun ξ (rademacherProductMeasure (Fin n)) := by
    rw [hξ_eq, rademacherProductMeasure_def]
    exact iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hmeas_ξ : ∀ m : Fin n, Measurable (ξ m) := fun m ↦ by
    rw [hξ_eq]
    exact (measurable_of_countable (f := φ)).comp (measurable_pi_apply m)
  have hsubg_ξ : ∀ m : Fin n, HasSubgaussianMGF (ξ m) 1 (rademacherProductMeasure (Fin n)) :=
    fun m ↦
      (isSubgaussianVec_rademacherEuclideanVec (Fin n)).hasSubgaussianMGF_coord_euclideanSpace m
  have hpt_le : ∀ ω_r : Fin n → Bool,
      √(n : ℝ) * F.sup' hF_ne (fun t ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, rademacherEuclideanVec (Fin n) ω_r i * g t (x i)|) ≤
      sSup ((fun t ↦ |normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g t)) ω_r|) '' K) := by
    intro ω_r
    rw [show √(n : ℝ) * F.sup' hF_ne (fun t ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, rademacherEuclideanVec (Fin n) ω_r i * g t (x i)|) =
        F.sup' hF_ne (fun t ↦
          √(n : ℝ) * |(n : ℝ)⁻¹ * ∑ i : Fin n, rademacherEuclideanVec (Fin n) ω_r i * g t (x i)|)
      from ?_]
    · rw [Finset.sup'_le_iff]
      intro t htF
      have hnw_eq : √(n : ℝ) * |(n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω_r * g t (x i)| =
          |normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g t)) ω_r| := by
        rw [normalizedWeightedProcess_def, toEmpiricalL2_symm_apply]
        simp_rw [toEmpiricalL2_apply]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsq : √(n : ℝ) * (n : ℝ)⁻¹ = |√(n : ℝ)|⁻¹ := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), ← sq_eq_sq₀ (by positivity) (by positivity),
            mul_pow, Real.sq_sqrt hn_pos.le, inv_pow, inv_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne']
        rw [← abs_of_nonneg (Real.sqrt_nonneg _), ← abs_mul, ← mul_assoc, hsq]
      rw [hnw_eq]
      have hbdd : BddAbove ((fun s ↦
          |normalizedWeightedProcess n ξ x (toEmpiricalL2 x (g s)) ω_r|) '' K) :=
        (hK.image_of_continuousOn (continuousOn_const.mul
          (continuousOn_finsetSum Finset.univ fun m _ ↦
            continuousOn_const.mul (hg_cont (x m)))).abs).bddAbove
      exact le_csSup hbdd ⟨t, hFK (Finset.mem_coe.mpr htF), rfl⟩
    · refine le_antisymm ?_ ?_
      · rw [← le_div_iff₀' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
        rw [Finset.sup'_le_iff]
        intro t htF
        rw [le_div_iff₀' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
        exact Finset.le_sup' (fun s ↦
          √(n : ℝ) * |(n : ℝ)⁻¹ * ∑ i : Fin n, rademacherEuclideanVec (Fin n) ω_r i * g s (x i)|)
          htF
      · rw [Finset.sup'_le_iff]
        intro t htF
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun s ↦
          |(n : ℝ)⁻¹ * ∑ i : Fin n, rademacherEuclideanVec (Fin n) ω_r i * g s (x i)|) htF)
          (Real.sqrt_nonneg _)
  have hint_rhs := integrable_sSup_abs_normalizedWeightedProcess_of_compact_lipschitz
    x hindep_ξ hmeas_ξ hsubg_ξ hK ht₀ hR hKball hg0 hg_cont hL hD_env hlip henv
  have hchain := integral_sSup_abs_normalizedWeightedProcess_le_of_compact_lipschitz
    x hindep_ξ hmeas_ξ hsubg_ξ hK ht₀ hR hKball hg0 hg_cont hL hD_env hlip henv
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one] at hchain
  exact (integral_mono Integrable.of_finite hint_rhs hpt_le).trans hchain

private lemma integrable_sq_l2SampleAvg
    {𝓏 : Type*} [MeasurableSpace 𝓏] {μ₀ : Measure 𝓏} [IsProbabilityMeasure μ₀]
    {M : 𝓏 → ℝ} (hM_lp : MemLp M 2 μ₀) (n : ℕ) :
    Integrable (fun x : Fin n → 𝓏 ↦ (√((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)) ^ 2)
      (Measure.pi (fun _ : Fin n ↦ μ₀)) := by
  have hsq_coord : ∀ m : Fin n, Integrable (fun x : Fin n → 𝓏 ↦ (M (x m)) ^ 2)
      (Measure.pi (fun _ : Fin n ↦ μ₀)) := fun m ↦
    (hM_lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ₀) m)).integrable_sq
  have hsq_eq : (fun x : Fin n → 𝓏 ↦ (√((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)) ^ 2) =
      fun x ↦ (n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2 := funext fun x ↦
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [hsq_eq]; exact (integrable_finsetSum Finset.univ fun m _ ↦ hsq_coord m).const_mul _

private lemma memLp_l2SampleAvg
    {𝓏 : Type*} [MeasurableSpace 𝓏] {μ₀ : Measure 𝓏} [IsProbabilityMeasure μ₀]
    {M : 𝓏 → ℝ} (hM_lp : MemLp M 2 μ₀) (n : ℕ) :
    MemLp (fun x : Fin n → 𝓏 ↦ √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)) 2
      (Measure.pi (fun _ : Fin n ↦ μ₀)) := by
  let πμ₀ : Measure (Fin n → 𝓏) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let Mn : (Fin n → 𝓏) → ℝ := fun x ↦ √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)
  have hMn_sq_int := integrable_sq_l2SampleAvg hM_lp n
  have hMn_meas : AEStronglyMeasurable Mn πμ₀ := by
    rw [show Mn = fun x ↦ √((Mn x) ^ 2) from
      funext fun x ↦ (Real.sqrt_sq (Real.sqrt_nonneg _)).symm]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable
      hMn_sq_int.aemeasurable).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hMn_meas).mpr hMn_sq_int

private lemma integral_l2SampleAvg_le_l2Norm
    {𝓏 : Type*} [MeasurableSpace 𝓏] {μ₀ : Measure 𝓏} [IsProbabilityMeasure μ₀]
    {M : 𝓏 → ℝ} (hM_lp : MemLp M 2 μ₀) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x : Fin n → 𝓏, √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)
      ∂Measure.pi (fun _ : Fin n ↦ μ₀) ≤ l2Norm μ₀ M := by
  let πμ₀ : Measure (Fin n → 𝓏) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let Mn : (Fin n → 𝓏) → ℝ := fun x ↦ √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)
  have hsq_coord : ∀ m : Fin n, Integrable (fun x : Fin n → 𝓏 ↦ (M (x m)) ^ 2) πμ₀ := fun m ↦
    (hM_lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ₀) m)).integrable_sq
  have hsq_int_eq : ∀ m : Fin n,
      ∫ x : Fin n → 𝓏, (M (x m)) ^ 2 ∂πμ₀ = ∫ z, (M z) ^ 2 ∂μ₀ := fun m ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ₀) m
    rw [← hmp.map_eq, integral_map (measurable_pi_apply m).aemeasurable
      (hmp.map_eq.symm ▸ hM_lp.integrable_sq.aestronglyMeasurable)]
  have hcs := integral_abs_le_l2Norm (memLp_l2SampleAvg hM_lp n)
  rw [show (fun x ↦ |Mn x|) = Mn from funext fun x ↦ abs_of_nonneg (Real.sqrt_nonneg _)] at hcs
  refine hcs.trans ?_
  rw [l2Norm_def, show (fun x : Fin n → 𝓏 ↦ (Mn x) ^ 2) =
      fun x ↦ (n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2 from funext fun x ↦
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    integral_const_mul, integral_finsetSum (s := Finset.univ) fun m _ ↦ hsq_coord m]
  simp_rw [hsq_int_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul, ← l2Norm_def]

/-- Pushforward of the `n`-sample projection `(Z 0, ..., Z (n-1))` equals the `n`-fold product
measure of `P.map (Z 0)` for i.i.d. observations `Z`. -/
theorem map_fin_sample_eq_pi
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    {P : Measure Ω} {Z : ℕ → Ω → 𝓏}
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (n : ℕ) :
    P.map (fun ω (i : Fin n) ↦ Z i.1 ω) = Measure.pi (fun _ : Fin n ↦ P.map (Z 0)) := by
  rw [(hindep.precomp Fin.val_injective).map_fun_eq_pi_map
    (fun i : Fin n ↦ (hident i.1).aemeasurable_fst)]
  congr 1; exact funext fun i ↦ (hident i.1).map_eq

/-- Scalar empirical-process supremum deviation tail bound via Rademacher symmetrization and
Dudley `L²` chaining over a compact Euclidean set `K`. -/
theorem measureReal_sSup_empiricalProcess_ge_le
    {Ω 𝓏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓏]
    {d n : ℕ} (hn : 1 ≤ n)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {t₀ : EuclideanSpace ℝ (Fin d)} (ht₀ : t₀ ∈ K)
    {R : ℝ} (hR : 0 < R) (hKball : K ⊆ Metric.closedBall t₀ R)
    {Z : ℕ → Ω → 𝓏}
    (hindep : iIndepFun Z P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {g : EuclideanSpace ℝ (Fin d) → 𝓏 → ℝ} (hg0 : g t₀ = 0)
    (hg_cont : ∀ z, ContinuousOn (fun t ↦ g t z) K)
    (hg_meas : ∀ t ∈ K, Measurable (fun z ↦ g t z))
    {L D_env : ℝ} (hL : 0 ≤ L) (hD_env : 0 < D_env) {M : 𝓏 → ℝ}
    (hM_lp : MemLp M 2 (P.map (Z 0)))
    (hlip : ∀ t ∈ K, ∀ s ∈ K, ∀ z, |g t z - g s z| ≤ L * ‖t - s‖ * M z)
    (henv : ∀ t ∈ K, ∀ z, |g t z| ≤ D_env * M z)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ √(n : ℝ) * sSup ((fun t ↦
      |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g t (Z i ω)) -
        ∫ ω', g t (Z 0 ω') ∂P|) '' K)} ≤
      (48 * √((d : ℝ) + 1) * D_env * l2Norm (P.map (Z 0)) M *
        (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1)) / ε := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let μ₀ : Measure 𝓏 := P.map (Z 0)
  let πμ₀ : Measure (Fin n → 𝓏) := Measure.pi (fun _ : Fin n ↦ μ₀)
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have hM_int : Integrable M μ₀ := hM_lp.integrable one_le_two
  have hg_int : ∀ t ∈ K, Integrable (g t) μ₀ := fun t ht ↦
    (hM_int.const_mul D_env).mono' (hg_meas t ht).aestronglyMeasurable
      (ae_of_all μ₀ fun z ↦ by rw [Real.norm_eq_abs]; exact henv t ht z)
  have hg_int_eq : ∀ t ∈ K, ∫ ω', g t (Z 0 ω') ∂P = ∫ z, g t z ∂μ₀ := fun t ht ↦
    (integral_map hZ0 (hg_meas t ht).aestronglyMeasurable).symm
  let C_chain : ℝ := 24 * √((d : ℝ) + 1) * D_env *
    (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1)
  have hC_nn : 0 ≤ C_chain := by positivity
  have : Nonempty ↥K := ⟨⟨t₀, ht₀⟩⟩
  let d_seq : ℕ → ↥K := TopologicalSpace.denseSeq ↥K
  let F : ℕ → Finset (EuclideanSpace ℝ (Fin d)) := fun k ↦
    insert t₀ ((Finset.range (k + 1)).image fun j ↦ (d_seq j : EuclideanSpace ℝ (Fin d)))
  have ht₀F : ∀ k, t₀ ∈ F k := fun _ ↦ Finset.mem_insert_self _ _
  have hFK : ∀ k, (F k : Set (EuclideanSpace ℝ (Fin d))) ⊆ K := fun k t ht ↦ by
    simp only [F, Finset.coe_insert, Finset.coe_image, mem_insert_iff, mem_image,
      Finset.mem_coe, Finset.mem_range] at ht
    rcases ht with rfl | ⟨j, _, rfl⟩
    · exact ht₀
    · exact (d_seq j).2
  have hFmono : Monotone F := fun k₁ k₂ hle t ht ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ht ⊢
    rcases ht with rfl | ⟨j, hj, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, by omega, rfl⟩
  have hgF_meas : ∀ k f, f ∈ (F k).image g → Measurable f := fun k f hf ↦ by
    obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hf; exact hg_meas t (hFK k htF)
  have hgF_int : ∀ k f, f ∈ (F k).image g → Integrable f μ₀ := fun k f hf ↦ by
    obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hf; exact hg_int t (hFK k htF)
  let Y : ℕ → (Fin n → 𝓏) → ℝ := fun k x ↦
    √(n : ℝ) * empiricalSupDiscrepancy μ₀ ↑((F k).image g) x
  let S_sup : (Fin n → 𝓏) → ℝ := fun x ↦
    √(n : ℝ) * empiricalSupDiscrepancy μ₀ (g '' K) x
  have hY_nn : ∀ k x, 0 ≤ Y k x := fun k x ↦
    mul_nonneg (Real.sqrt_nonneg _) (empiricalSupDiscrepancy_nonneg _ _ _)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ by
    have hne : ((F k).image g).Nonempty := ⟨g t₀, Finset.mem_image_of_mem g (ht₀F k)⟩
    let Φ : (𝓏 → ℝ) → (Fin n → 𝓏) → ℝ := fun f x ↦
      |empiricalExpectation x f - ∫ z, f z ∂μ₀|
    have hΦ_meas : ∀ f ∈ (F k).image g, Measurable (Φ f) := fun f hf ↦
      continuous_abs.measurable.comp
        ((measurable_empiricalExpectation (κ := Fin n) (hgF_meas k f hf)).sub measurable_const)
    have hsup_eq :
        (fun x : Fin n → 𝓏 ↦ ((F k).image g).sup' hne (fun f ↦ Φ f x)) =
          ((F k).image g).sup' hne Φ :=
      funext fun x ↦ (Finset.sup'_apply hne Φ x).symm
    have hsup_meas :
        Measurable (fun x : Fin n → 𝓏 ↦ ((F k).image g).sup' hne (fun f ↦ Φ f x)) :=
      hsup_eq ▸ Finset.measurable_sup' hne hΦ_meas
    have h_eq : Y k = fun x ↦ √(n : ℝ) * ((F k).image g).sup' hne (fun f ↦ Φ f x) := by
      ext x; dsimp only [Y, Φ]
      exact congrArg (√(n : ℝ) * ·) (empiricalSupDiscrepancy_coe_finset_eq_sup' μ₀ hne x)
    rw [h_eq]
    exact measurable_const.mul hsup_meas
  have hhint_cont : ContinuousOn (fun s ↦ ∫ z, g s z ∂μ₀) K :=
    MeasureTheory.continuousOn_of_dominated
      (fun s hs ↦ (hg_meas s hs).aestronglyMeasurable)
      (fun s hs ↦ ae_of_all μ₀ fun z ↦ by rw [Real.norm_eq_abs]; exact henv s hs z)
      (hM_int.const_mul D_env) (ae_of_all μ₀ fun z ↦ hg_cont z)
  have hemp_cont : ∀ x : Fin n → 𝓏, ContinuousOn (fun t ↦ empiricalExpectation x (g t)) K :=
    fun x ↦ by
      simp_rw [empiricalExpectation_def]
      exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦ hg_cont (x i))
  have hS_bdd : ∀ x : Fin n → 𝓏,
      BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ z, f z ∂μ₀|) '' (g '' K)) := fun x ↦ by
    rw [← Set.image_comp]
    exact (hK.image_of_continuousOn ((hemp_cont x).sub hhint_cont).abs).bddAbove
  have hY_le_S : ∀ k x, Y k x ≤ S_sup x := fun k x ↦
    mul_le_mul_of_nonneg_left
      (empiricalSupDiscrepancy_mono (Finset.coe_image (f := g) ▸ Set.image_mono (hFK k))
        (hS_bdd x)) (Real.sqrt_nonneg _)
  have hY_mono : Monotone Y := fun k₁ k₂ hle x ↦
    mul_le_mul_of_nonneg_left (empiricalSupDiscrepancy_mono
      (by rw [Finset.coe_image, Finset.coe_image]; exact Set.image_mono (hFmono hle))
      ((Finset.finite_toSet _).image _).bddAbove) (Real.sqrt_nonneg _)
  have htendsto : ∀ x, Tendsto (fun k ↦ Y k x) atTop (𝓝 (S_sup x)) := fun x ↦ by
    have hbdd_Y : BddAbove (Set.range (fun k ↦ Y k x)) :=
      ⟨S_sup x, by rintro _ ⟨k, rfl⟩; exact hY_le_S k x⟩
    have hci : ⨆ k, Y k x = S_sup x := by
      refine le_antisymm (ciSup_le fun k ↦ hY_le_S k x) ?_
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      change √(n : ℝ) * empiricalSupDiscrepancy μ₀ (g '' K) x ≤ ⨆ k, Y k x
      rw [empiricalSupDiscrepancy_def, ← le_div_iff₀' hsqrt_pos]
      refine csSup_le
        ⟨|empiricalExpectation x (g t₀) - ∫ z, g t₀ z ∂μ₀|, ⟨g t₀, ⟨t₀, ht₀, rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨_, ⟨t, htK, rfl⟩, rfl⟩
      rw [le_div_iff₀' hsqrt_pos]
      by_contra! hgt
      let φ : ↥K → ℝ := fun u ↦ √(n : ℝ) * |empiricalExpectation x (g u.1) - ∫ z, g u.1 z ∂μ₀|
      have hφ_cont : Continuous φ :=
        continuous_const.mul
          (continuousOn_iff_continuous_domRestrict.mp ((hemp_cont x).sub hhint_cont).abs)
      obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ↥K).exists_mem_open
        (isOpen_lt continuous_const hφ_cont) ⟨⟨t, htK⟩, hgt⟩
      have hj_mem : g (d_seq j : EuclideanSpace ℝ (Fin d)) ∈ ((F j).image g : Set (𝓏 → ℝ)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem g
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_range.mpr (Nat.lt_succ_self j)))))
      have h1 : φ (d_seq j) ≤ Y j x := mul_le_mul_of_nonneg_left
        (abs_sub_le_empiricalSupDiscrepancy (((Finset.finite_toSet _).image _).bddAbove) hj_mem)
        (Real.sqrt_nonneg _)
      have hlt_j : ⨆ k, Y k x < φ (d_seq j) := hj
      linarith [show Y j x ≤ ⨆ k, Y k x from le_ciSup hbdd_Y j]
    rw [← hci]
    exact tendsto_atTop_ciSup (fun k₁ k₂ hle ↦ hY_mono hle x) hbdd_Y
  have hY_int_le : ∀ k : ℕ, ∫ x, Y k x ∂πμ₀ ≤ 2 * C_chain * l2Norm μ₀ M := fun k ↦ by
    have hsym := integral_empiricalSupDiscrepancy_finset_le (κ := Fin n) μ₀
      ⟨g t₀, Finset.mem_image_of_mem g (ht₀F k)⟩ (hgF_meas k) (hgF_int k)
    have hrad_int := integrable_absEmpiricalRademacherComplexity_finset (κ := Fin n) μ₀
      (hgF_meas k) (hgF_int k)
    have hrad_bound : ∫ x : Fin n → 𝓏,
        √(n : ℝ) * absEmpiricalRademacherComplexity ↑((F k).image g) x ∂πμ₀ ≤
        C_chain * l2Norm μ₀ M := by
      have hMn_int : Integrable (fun x : Fin n → 𝓏 ↦
          C_chain * √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2)) πμ₀ :=
        ((memLp_l2SampleAvg hM_lp n).integrable one_le_two).const_mul _
      calc ∫ x : Fin n → 𝓏, √(n : ℝ) * absEmpiricalRademacherComplexity ↑((F k).image g) x ∂πμ₀
        _ ≤ ∫ x : Fin n → 𝓏, C_chain * √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2) ∂πμ₀ := by
            refine integral_mono (hrad_int.const_mul _) hMn_int fun x ↦ ?_
            have hc := sqrt_mul_absEmpiricalRademacherComplexity_finset_le_chaining
              hn x hK ht₀ hR hKball hg0 hg_cont hL hD_env hlip henv (F k) (ht₀F k) (hFK k)
            rw [Finset.coe_image]
            have heq : 24 * √((d : ℝ) + 1) * D_env * √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2) *
                (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1) =
                C_chain * √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2) := by
              dsimp only [C_chain]; ring
            linarith
        _ = C_chain * ∫ x : Fin n → 𝓏, √((n : ℝ)⁻¹ * ∑ m : Fin n, (M (x m)) ^ 2) ∂πμ₀ :=
            integral_const_mul _ _
        _ ≤ C_chain * l2Norm μ₀ M :=
            mul_le_mul_of_nonneg_left (integral_l2SampleAvg_le_l2Norm hM_lp hn) hC_nn
    have hY_eq : ∫ x, Y k x ∂πμ₀ = √(n : ℝ) *
        ∫ x, empiricalSupDiscrepancy μ₀ ↑((F k).image g) x ∂πμ₀ := by
      dsimp only [Y]; exact integral_const_mul _ _
    have hsym' : √(n : ℝ) * ∫ x, empiricalSupDiscrepancy μ₀ ↑((F k).image g) x ∂πμ₀ ≤
        √(n : ℝ) * (2 * absPopulationRademacherComplexity (Fin n) μ₀ ↑((F k).image g)) :=
      mul_le_mul_of_nonneg_left hsym (Real.sqrt_nonneg _)
    have hrew : √(n : ℝ) * (2 * absPopulationRademacherComplexity (Fin n) μ₀ ↑((F k).image g)) =
        2 * ∫ x, √(n : ℝ) * absEmpiricalRademacherComplexity ↑((F k).image g) x ∂πμ₀ := by
      rw [absPopulationRademacherComplexity_def, integral_const_mul]; ring
    calc ∫ x, Y k x ∂πμ₀
      _ = √(n : ℝ) * ∫ x, empiricalSupDiscrepancy μ₀ ↑((F k).image g) x ∂πμ₀ := hY_eq
      _ ≤ √(n : ℝ) * (2 * absPopulationRademacherComplexity (Fin n) μ₀ ↑((F k).image g)) := hsym'
      _ = 2 * ∫ x, √(n : ℝ) * absEmpiricalRademacherComplexity ↑((F k).image g) x ∂πμ₀ := hrew
      _ ≤ 2 * (C_chain * l2Norm μ₀ M) := mul_le_mul_of_nonneg_left hrad_bound zero_le_two
      _ = 2 * C_chain * l2Norm μ₀ M := by ring
  have hS_meas : Measurable S_sup :=
    measurable_of_tendsto_metrizable hY_meas (tendsto_pi_nhds.mpr htendsto)
  have hS_iSup :
      (fun x ↦ ENNReal.ofReal (S_sup x)) = fun x ↦ ⨆ k, ENNReal.ofReal (Y k x) := by
    ext x; refine le_antisymm
      (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto (S_sup x)).comp (htendsto x))
        (Filter.Eventually.of_forall fun k ↦ le_iSup (fun j ↦ ENNReal.ofReal (Y j x)) k))
      (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hY_le_S k x))
  have hY_int : ∀ k, Integrable (Y k) πμ₀ := fun k ↦
    (integrable_empiricalSupDiscrepancy_finset μ₀ (hgF_meas k) (hgF_int k)).const_mul _
  have hS_lint :
      ∫⁻ x, ENNReal.ofReal (S_sup x) ∂πμ₀ ≤ ENNReal.ofReal (2 * C_chain * l2Norm μ₀ M) := by
    rw [hS_iSup, lintegral_iSup (fun k ↦ (hY_meas k).ennreal_ofReal)
      (fun k₁ k₂ hle x ↦ ENNReal.ofReal_le_ofReal (hY_mono hle x))]
    refine iSup_le fun k ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hY_int k) (ae_of_all _ (hY_nn k))]
    exact ENNReal.ofReal_le_ofReal (hY_int_le k)
  let Z_fin : Ω → (Fin n → 𝓏) := fun ω (i : Fin n) ↦ Z i.1 ω
  have hZ_fin_meas : AEMeasurable Z_fin P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hident i.1).aemeasurable_fst
  have hmap_eq : P.map Z_fin = πμ₀ := map_fin_sample_eq_pi hindep hident n
  let devG : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun t ω ↦
    |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g t (Z i ω)) - ∫ ω', g t (Z 0 ω') ∂P|
  have hS_Z_eq : ∀ ω : Ω, S_sup (Z_fin ω) = √(n : ℝ) * sSup ((fun t ↦ devG t ω) '' K) := fun ω ↦ by
    dsimp only [S_sup, empiricalSupDiscrepancy_def, empiricalExpectation_def, devG]
    congr 2; ext y
    simp only [Set.mem_image, exists_exists_and_eq_and, Fintype.card_fin]
    exact exists_congr fun t ↦ and_congr_right fun ht ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ g t (Z i ω)) n, hg_int_eq t ht]
  have hmarkov_π := MeasureTheory.mul_meas_ge_le_lintegral (μ := πμ₀)
    hS_meas.ennreal_ofReal (ENNReal.ofReal ε)
  have hset_eq : {x : Fin n → 𝓏 | ENNReal.ofReal ε ≤ ENNReal.ofReal (S_sup x)} =
      {x : Fin n → 𝓏 | ε ≤ S_sup x} := by
    ext x; exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _)
      (empiricalSupDiscrepancy_nonneg _ _ _))
  rw [hset_eq] at hmarkov_π
  have hmeas_pull : P {ω | ε ≤ S_sup (Z_fin ω)} = πμ₀ {x | ε ≤ S_sup x} := by
    rw [← show Z_fin ⁻¹' {x | ε ≤ S_sup x} = {ω | ε ≤ S_sup (Z_fin ω)} from rfl, ← hmap_eq]
    exact (Measure.map_apply_of_aemeasurable hZ_fin_meas (hS_meas measurableSet_Ici)).symm
  have hreal_le : ε * P.real {ω | ε ≤ S_sup (Z_fin ω)} ≤ 2 * C_chain * l2Norm μ₀ M := by
    have h1 : ENNReal.ofReal ε * P {ω | ε ≤ S_sup (Z_fin ω)} ≤
        ENNReal.ofReal (2 * C_chain * l2Norm μ₀ M) := by
      rw [hmeas_pull]; exact hmarkov_π.trans hS_lint
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg zero_le_two hC_nn) (l2Norm_nonneg μ₀ M))] at h2
    exact h2
  rw [le_div_iff₀' hε]
  calc ε * P.real {ω | ε ≤ √(n : ℝ) * sSup ((fun t ↦ devG t ω) '' K)}
    _ = ε * P.real {ω | ε ≤ S_sup (Z_fin ω)} := by simp_rw [hS_Z_eq]
    _ ≤ 2 * C_chain * l2Norm μ₀ M := hreal_le
    _ = 48 * √((d : ℝ) + 1) * D_env * l2Norm (P.map (Z 0)) M *
          (√(Real.log (2 * (1 + 4 * L * R / D_env)) + 1) + 1) := by dsimp only [C_chain, μ₀]; ring

end EmpiricalProcessChaining

end Papers.arxiv_2605_13284
