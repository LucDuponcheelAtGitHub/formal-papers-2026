module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehvish Sultan, Amjad Husssain, Babar
   Sultan, Tariq Mahmood, "Atomic decomposition of anisotropic Herz-Amalgam spaces and
   boundedness of sublinear operators", arXiv:2607.01260, https://arxiv.org/abs/2607.01260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01260.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Holder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Atomic Decomposition of Anisotropic Weighted Herz-Amalgam Spaces

This module formalizes the central-block atomic decomposition of homogeneous anisotropic
weighted Herz-Amalgam spaces $\dot{K}(L^p_w, L^q_v)_t(E)$ and the corresponding two-sided
quasi-norm equivalence (`Theorem 3.2` and `Remark 3.3` of `article__23_.tex`, lines 400--494).
-/

open MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Papers.arxiv_2607_01260

/-! ### 1. Countable Subadditivity of Weighted Amalgam Norms -/

section CountableSubadditivity

private lemma aestronglyMeasurable_fun_tsum {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [CompleteSpace F] {μ : Measure α} {u : ℤ → α → F}
    (hu : ∀ j : ℤ, AEStronglyMeasurable (u j) μ) :
    AEStronglyMeasurable (fun y ↦ ∑' j : ℤ, u j y) μ := by
  classical
  let v : ℤ → α → F := fun j ↦ (hu j).mk (u j)
  have hv_meas : ∀ j : ℤ, StronglyMeasurable (v j) := fun j ↦ (hu j).stronglyMeasurable_mk
  let S_conv : Set α := {y | Summable fun j : ℤ ↦ v j y}
  have hS_eq : S_conv = ⋂ m : ℕ, ⋃ s₀ : Finset ℤ,
      ⋂ (s₁ : Finset ℤ) (_ : s₀ ≤ s₁) (s₂ : Finset ℤ) (_ : s₀ ≤ s₂),
        {y | dist (∑ j ∈ s₁, v j y) (∑ j ∈ s₂, v j y) < 1 / ((m : ℝ) + 1)} := by
    ext y
    change (Summable fun j : ℤ ↦ v j y) ↔ _
    rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
    simp only [mem_iInter, mem_iUnion]
    constructor
    · intro h m
      obtain ⟨s₀, hs₀⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨s₀, fun s₁ hs₁ s₂ hs₂ ↦ hs₀ s₁ hs₁ s₂ hs₂⟩
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨s₀, hs₀⟩ := h m
      exact ⟨s₀, fun s₁ hs₁ s₂ hs₂ ↦ (hs₀ s₁ hs₁ s₂ hs₂).trans hm⟩
  have hS_meas : MeasurableSet S_conv := by
    rw [hS_eq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun s₀ ↦
      MeasurableSet.iInter fun s₁ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun s₂ ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hs1 : StronglyMeasurable (fun y ↦ ∑ j ∈ s₁, v j y) := by
      have heq : (fun y ↦ ∑ j ∈ s₁, v j y) = ∑ j ∈ s₁, v j := by ext y; simp
      rw [heq]; exact Finset.stronglyMeasurable_sum s₁ (fun j _ ↦ hv_meas j)
    have hs2 : StronglyMeasurable (fun y ↦ ∑ j ∈ s₂, v j y) := by
      have heq : (fun y ↦ ∑ j ∈ s₂, v j y) = ∑ j ∈ s₂, v j := by ext y; simp
      rw [heq]; exact Finset.stronglyMeasurable_sum s₂ (fun j _ ↦ hv_meas j)
    exact measurableSet_lt (hs1.dist hs2).measurable measurable_const
  let F_seq : Finset ℤ → α → F := fun s ↦ S_conv.indicator (fun y ↦ ∑ j ∈ s, v j y)
  have hF_meas : ∀ s : Finset ℤ, StronglyMeasurable (F_seq s) := fun s ↦ by
    have hs : StronglyMeasurable (fun y ↦ ∑ j ∈ s, v j y) := by
      have heq : (fun y ↦ ∑ j ∈ s, v j y) = ∑ j ∈ s, v j := by ext y; simp
      rw [heq]; exact Finset.stronglyMeasurable_sum s (fun j _ ↦ hv_meas j)
    exact hs.indicator hS_meas
  have hF_tendsto : ∀ y : α,
      Filter.Tendsto (fun s : Finset ℤ ↦ F_seq s y) Filter.atTop (𝓝 (∑' j : ℤ, v j y)) := by
    intro y
    by_cases hy : y ∈ S_conv
    · have hcongr : (fun s : Finset ℤ ↦ F_seq s y) = fun s : Finset ℤ ↦ ∑ j ∈ s, v j y := by
        ext s; exact indicator_of_mem hy _
      rw [hcongr]; exact hy.hasSum
    · have hcongr : (fun s : Finset ℤ ↦ F_seq s y) = fun _ : Finset ℤ ↦ (0 : F) := by
        ext s; exact indicator_of_notMem hy _
      rw [hcongr, tsum_eq_zero_of_not_summable hy]; exact tendsto_const_nhds
  have hv_tsum : StronglyMeasurable (fun y ↦ ∑' j : ℤ, v j y) :=
    stronglyMeasurable_of_tendsto Filter.atTop hF_meas (tendsto_pi_nhds.mpr hF_tendsto)
  have hae : (fun y ↦ ∑' j : ℤ, v j y) =ᵐ[μ] fun y ↦ ∑' j : ℤ, u j y := by
    have hall : ∀ᵐ y ∂μ, ∀ j : ℤ, u j y = v j y := ae_all_iff.mpr fun j ↦ (hu j).ae_eq_mk
    filter_upwards [hall] with y hy
    simp_rw [hy]
  exact hv_tsum.aestronglyMeasurable.congr hae

private lemma eLpNorm_iSup_nat_eq {α : Type*} [MeasurableSpace α] (ν : Measure α) (p : ℝ≥0∞)
    {g : ℕ → α → ℝ≥0∞} (hg : ∀ n : ℕ, AEMeasurable (g n) ν) (hmono : Monotone g) :
    eLpNorm (fun x ↦ ⨆ n : ℕ, g n x) p ν = ⨆ n : ℕ, eLpNorm (g n) p ν := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [eLpNorm_exponent_zero (AEMeasurable.iSup hg).aestronglyMeasurable]
    simp_rw [fun n ↦ eLpNorm_exponent_zero (hg n).aestronglyMeasurable]
    exact (iSup_const (a := (0 : ℝ≥0∞)) (ι := ℕ)).symm
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [eLpNorm_exponent_top (AEMeasurable.iSup hg).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm]
    simp_rw [fun n ↦ eLpNorm_exponent_top (hg n).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    refine le_antisymm ?_ (iSup_le fun n ↦ essSup_mono_ae
      (Filter.Eventually.of_forall fun x ↦ le_iSup (fun m ↦ g m x) n))
    rw [essSup_eq_sInf]
    refine sInf_le ?_
    have hall : ∀ᵐ x ∂ν, ∀ n : ℕ, g n x ≤ ⨆ m : ℕ, essSup (g m) ν := by
      rw [ae_all_iff]
      intro n
      filter_upwards [ae_le_essSup (μ := ν) (f := g n)] with x hx
      exact hx.trans (le_iSup (fun m ↦ essSup (g m) ν) n)
    rw [ae_iff] at hall
    refine measure_mono_null (fun x hx ↦ ?_) hall
    simp only [mem_ofPred_eq] at hx
    simp only [mem_ofPred_eq, not_forall, not_le]
    by_contra! hle
    exact not_le_of_gt hx (iSup_le hle)
  have hpp : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hiSup_aem : AEMeasurable (fun x ↦ ⨆ n : ℕ, g n x) ν := AEMeasurable.iSup hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hiSup_aem.aestronglyMeasurable]
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hg _).aestronglyMeasurable,
    eNorm_eq_self]
  have hpow_iSup : (fun x ↦ (⨆ n : ℕ, g n x) ^ p.toReal) = fun x ↦ ⨆ n : ℕ, (g n x) ^ p.toReal := by
    ext x
    exact ENNReal.iSup_rpow_of_nonneg (f := fun n : ℕ ↦ g n x) hpp.le
  rw [hpow_iSup, lintegral_iSup' (fun n ↦ (hg n).pow_const p.toReal)
    (Filter.Eventually.of_forall fun x n m hnm ↦ ENNReal.rpow_le_rpow (hmono hnm x) hpp.le),
    ENNReal.iSup_rpow_of_nonneg (one_div_nonneg.mpr hpp.le)]

private lemma ennreal_mul_iSup {ι : Type*} [Nonempty ι] (c : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    c * ⨆ i, f i = ⨆ i, c * f i := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  by_cases hctop : c = ∞
  · subst hctop
    by_cases hf0 : ∀ i, f i = 0
    · simp [hf0]
    · push Not at hf0
      obtain ⟨i₀, hi₀⟩ := hf0
      refine le_antisymm ?_ (iSup_le fun i ↦ mul_le_mul_right (le_iSup f i) _)
      have h1 : ∞ * f i₀ = ∞ := ENNReal.top_mul hi₀
      have h2 : (⨆ i, ∞ * f i) = ∞ :=
        eq_top_iff.mpr (le_trans (le_of_eq h1.symm) (le_iSup (fun i ↦ ∞ * f i) i₀))
      rw [h2]; exact le_top
  refine le_antisymm ?_ (iSup_le fun i ↦ mul_le_mul_right (le_iSup f i) _)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop)]
  exact iSup_le fun i ↦
    (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop)).mpr
      (mul_comm (f i) c ▸ le_iSup (fun i ↦ c * f i) i)

private lemma eWeightedAmalgamNorm_finset_sum_le {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞} (hw : Measurable w)
    (v : E → ℝ≥0∞) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : ℝ)
    {ι : Type*} (s : Finset ι) {u : ι → E → ℝ≥0∞}
    (hu : ∀ j ∈ s, AEStronglyMeasurable (u j) μ) :
    eWeightedAmalgamNorm μ w v p q t (fun x ↦ ∑ j ∈ s, u j x) ≤
      ∑ j ∈ s, eWeightedAmalgamNorm μ w v p q t (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change eWeightedAmalgamNorm μ w v p q t (0 : E → ℝ≥0∞) ≤ 0
    simp
  | @insert a s ha ih =>
    have ha_meas : AEStronglyMeasurable (u a) μ := hu a (Finset.mem_insert_self a s)
    have hs_meas : ∀ j ∈ s, AEStronglyMeasurable (u j) μ :=
      fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ j ∈ s, u j x) μ := by
      have h : (fun x ↦ ∑ j ∈ s, u j x) = ∑ j ∈ s, u j := by ext x; simp
      rw [h]; exact Finset.aestronglyMeasurable_sum s hs_meas
    have heq : (fun x ↦ ∑ j ∈ insert a s, u j x) = u a + fun x ↦ ∑ j ∈ s, u j x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact (eWeightedAmalgamNorm_add_le μ hw v hp hq t ha_meas hsum_meas).trans
      (add_le_add_right (ih hs_meas) _)

/-- Countable subadditivity of the weighted Wiener amalgam quasi-seminorm for `1 ≤ p, q ≤ ∞`. -/
theorem eWeightedAmalgamNorm_tsum_le {E ι : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] [Countable ι]
    {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞} (hw : Measurable w)
    (v : E → ℝ≥0∞) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : ℝ)
    {u : ι → E → ℝ≥0∞} (hu : ∀ j : ι, AEStronglyMeasurable (u j) μ) :
    eWeightedAmalgamNorm μ w v p q t (fun x ↦ ∑' j : ι, u j x) ≤
      ∑' j : ι, eWeightedAmalgamNorm μ w v p q t (u j) := by
  classical
  obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat ι
  let F_set : ℕ → Finset ι := fun n ↦ (Finset.range (n + 1)).preimage φ hφ.injOn
  have hF_mono : Monotone F_set := fun n m hnm j hj ↦ by
    simp only [F_set, Finset.mem_preimage, Finset.mem_range] at hj ⊢
    omega
  let S : ℕ → E → ℝ≥0∞ := fun n x ↦ ∑ j ∈ F_set n, u j x
  have hS_meas : ∀ n : ℕ, AEStronglyMeasurable (S n) μ := fun n ↦ by
    have h : S n = ∑ j ∈ F_set n, u j := by ext x; simp [S]
    rw [h]; exact Finset.aestronglyMeasurable_sum (F_set n) (fun j _ ↦ hu j)
  have hS_mono : Monotone S := fun n m hnm x ↦
    Finset.sum_le_sum_of_subset (hF_mono hnm)
  have htsum_eq : (fun x ↦ ∑' j : ι, u j x) = fun x ↦ ⨆ n : ℕ, S n x := by
    ext x
    rw [tsum_eq_iSup_sum]
    refine le_antisymm ?_ (iSup_le fun n ↦ le_iSup (fun s : Finset ι ↦ ∑ j ∈ s, u j x) (F_set n))
    refine iSup_le fun s ↦ ?_
    let N : ℕ := s.sup φ
    have hsub : s ⊆ F_set N := fun j hj ↦ by
      simp only [F_set, Finset.mem_preimage, Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup hj)
    exact (Finset.sum_le_sum_of_subset hsub).trans (le_iSup (fun n ↦ S n x) N)
  have havg_eq :
      weightedLocalLpAvg μ w p t (fun x ↦ ∑' j : ι, u j x) =
        fun x ↦ ⨆ n : ℕ, weightedLocalLpAvg μ w p t (S n) x := by
    ext x
    rw [htsum_eq, weightedLocalLpAvg_apply]
    have hS_aem :
        ∀ n : ℕ, AEMeasurable (S n) ((μ.withDensity w).restrict (Metric.ball x t)) :=
      fun n ↦ (((hS_meas n).mono_ac (withDensity_absolutelyContinuous μ w)).restrict).aemeasurable
    rw [eLpNorm_iSup_nat_eq _ p hS_aem hS_mono, ennreal_mul_iSup]
    rfl
  have havg_aem :
      ∀ n : ℕ, AEMeasurable (weightedLocalLpAvg μ w p t (S n)) (μ.withDensity v) :=
    fun n ↦ (aemeasurable_weightedLocalLpAvg hw p t (hS_meas n)).mono_ac
      (withDensity_absolutelyContinuous μ v)
  have havg_mono : Monotone (fun n : ℕ ↦ weightedLocalLpAvg μ w p t (S n)) := fun n m hnm x ↦ by
    refine weightedLocalLpAvg_mono_ae
      ((hS_meas n).mono_ac (withDensity_absolutelyContinuous μ w))
      (Filter.Eventually.of_forall fun y ↦ ?_) x
    simpa [eNorm_eq_self] using hS_mono hnm y
  rw [eWeightedAmalgamNorm_def, havg_eq, eLpNorm_iSup_nat_eq _ q havg_aem havg_mono]
  refine iSup_le fun n ↦ ?_
  calc eLpNorm (weightedLocalLpAvg μ w p t (S n)) q (μ.withDensity v)
    _ = eWeightedAmalgamNorm μ w v p q t (S n) := rfl
    _ ≤ ∑ j ∈ F_set n, eWeightedAmalgamNorm μ w v p q t (u j) :=
        eWeightedAmalgamNorm_finset_sum_le hw v hp hq t (F_set n) (fun j _ ↦ hu j)
    _ ≤ ∑' j : ι, eWeightedAmalgamNorm μ w v p q t (u j) := sum_le_tsum (F_set n)

/-- Equation `(3.1)` (line 438): if `g` is represented `μ.withDensity w`-a.e.
as a series `∑' j, c j • b j` with `supp (b j) ⊆ B_j`, then on the shell `A_k = B_k \ B_{k-1}` all
terms with `j < k` vanish, so `‖g χ_{A_k}‖_{(L^p_w, L^q_v)_t} ≤
  ∑'_{j ≥ k} |c j| ‖b j‖_{(L^p_w, L^q_v)_t}`. -/
theorem eWeightedAmalgamNorm_indicator_shell_le_tsum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : ℝ) (k : ℤ)
    {g : E → F} {c : ℤ → ℝ} {b : ℤ → E → F}
    (hb_meas : ∀ j : ℤ, AEStronglyMeasurable (b j) μ)
    (hb_supp : ∀ j : ℤ, Function.support (b j) ⊆ A.ball j)
    (hg : g =ᵐ[μ.withDensity w] fun y ↦ ∑' j : ℤ, c j • b j y) :
    eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g) ≤
      ∑' j : {j : ℤ // k ≤ j},
        ENNReal.ofReal |c j.1| * eWeightedAmalgamNorm μ w v p q t (b j.1) := by
  let s : E → F := fun y ↦ ∑' j : ℤ, c j • b j y
  have hs_meas : AEStronglyMeasurable s μ :=
    aestronglyMeasurable_fun_tsum fun j ↦ (hb_meas j).const_smul (c j)
  have hcongr : (A.shell k).indicator g =ᵐ[μ.withDensity w] (A.shell k).indicator s := by
    filter_upwards [hg] with y hy
    by_cases hyk : y ∈ A.shell k <;> simp [hyk, hy, s]
  rw [eWeightedAmalgamNorm_congr_ae v hcongr]
  let u : {j : ℤ // k ≤ j} → E → ℝ≥0∞ := fun j y ↦ ENNReal.ofReal |c j.1| * ‖b j.1 y‖ₑ
  have hu_meas : ∀ j : {j : ℤ // k ≤ j}, AEStronglyMeasurable (u j) μ :=
    fun j ↦ ((hb_meas j.1).eNorm.const_mul (ENNReal.ofReal |c j.1|)).aestronglyMeasurable
  have hpoint :
      ∀ y : E, ‖(A.shell k).indicator s y‖ₑ ≤ ∑' j : {j : ℤ // k ≤ j}, u j y := by
    intro y
    by_cases hyk : y ∈ A.shell k
    · simp only [hyk, indicator_of_mem, s]
      have htsum_norm : ‖∑' j : ℤ, c j • b j y‖ₑ ≤ ∑' j : ℤ, ‖c j • b j y‖ₑ :=
        eNorm_tsum_le_tsum_eNorm
      have hzero : ∀ j : ℤ, ¬ (k ≤ j) → ‖c j • b j y‖ₑ = 0 := by
        intro j hjk
        have hjk' : j ≤ k - 1 := by omega
        have hy_not_ball : y ∉ A.ball (k - 1) := (A.mem_shell_iff.mp hyk).2
        have hy_not_j : y ∉ A.ball j := fun hyj ↦
          hy_not_ball (A.ball_subset_ball_of_le hjk' hyj)
        have hbj : b j y = 0 := by
          by_contra hne
          exact hy_not_j (hb_supp j (Function.mem_support.mpr hne))
        simp [hbj]
      have hsupp : Function.support (fun j : ℤ ↦ ‖c j • b j y‖ₑ) ⊆ {j : ℤ | k ≤ j} := by
        intro j hj
        by_contra hnk
        exact hj (hzero j hnk)
      have hsub :
          (∑' j : ℤ, ‖c j • b j y‖ₑ) = ∑' j : {j : ℤ // k ≤ j}, ‖c j.1 • b j.1 y‖ₑ :=
        (tsum_subtype_eq_of_support_subset hsupp).symm
      refine htsum_norm.trans ?_
      rw [hsub]
      refine tsum_le_tsum fun j ↦ ?_
      simp only [u, eNorm_smul, Real.eNorm_eq_ofReal_abs, le_rfl]
    · simp [hyk]
  calc eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator s)
    _ ≤ eWeightedAmalgamNorm μ w v p q t (fun y ↦ ∑' j : {j : ℤ // k ≤ j}, u j y) :=
        eWeightedAmalgamNorm_mono_ae hw v (hs_meas.indicator (A.measurableSet_shell k))
          (Filter.Eventually.of_forall hpoint)
    _ ≤ ∑' j : {j : ℤ // k ≤ j}, eWeightedAmalgamNorm μ w v p q t (u j) :=
        eWeightedAmalgamNorm_tsum_le hw v hp hq t hu_meas
    _ = ∑' j : {j : ℤ // k ≤ j},
          ENNReal.ofReal |c j.1| * eWeightedAmalgamNorm μ w v p q t (b j.1) := by
        refine tsum_congr fun j ↦ ?_
        have hsmul : u j = ‖c j.1‖₊ • fun y ↦ ‖b j.1 y‖ₑ := by
          ext y
          simp only [u, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ← eNorm_eq_nnNorm,
            Real.eNorm_eq_ofReal_abs]
        rw [hsmul, eWeightedAmalgamNorm_const_smul_nnreal]
        have havg :
            eWeightedAmalgamNorm μ w v p q t (fun y ↦ ‖b j.1 y‖ₑ) =
              eWeightedAmalgamNorm μ w v p q t (b j.1) := by
          simp only [eWeightedAmalgamNorm_def, weightedLocalLpAvg_def]
          congr 1; ext x; congr 1
          exact eLpNorm_eNorm (b j.1)
            (((hb_meas j.1).mono_ac (withDensity_absolutelyContinuous μ w)).restrict)
        rw [havg, NNReal.eNorm_eq_coe, ← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]

end CountableSubadditivity

/-! ### 2. Forward Atomic Decomposition: Theorem 3.2 `(i) → (ii)` -/

section ForwardDecomposition

private lemma indicator_w_pos_ae_eq {E F : Type*} [MeasurableSpace E] [Zero F]
    {μ : Measure E} {w : E → ℝ≥0∞} (hw : Measurable w) (f : E → F) :
    ({x : E | w x ≠ 0}.indicator f) =ᵐ[μ.withDensity w] f := by
  have hnull : (μ.withDensity w) {x : E | w x = 0} = 0 := by
    rw [withDensity_apply_eq_zero hw]
    have hemp : ({x : E | w x ≠ 0} ∩ {x : E | w x = 0}) = ∅ := by ext x; simp
    rw [hemp, measure_empty]
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  by_contra hne
  exact hx (indicator_of_mem hne f)

private lemma aestronglyMeasurable_indicator_w_pos {E F : Type*} [MeasurableSpace E]
    [TopologicalSpace F] [Zero F] {μ : Measure E} {w : E → ℝ≥0∞} (hw : Measurable w)
    {f : E → F} (hf : AEStronglyMeasurable f (μ.withDensity w)) :
    AEStronglyMeasurable ({x : E | w x ≠ 0}.indicator f) μ := by
  have hs : MeasurableSet {x : E | w x ≠ 0} := (hw (measurableSet_singleton 0)).compl
  rw [aestronglyMeasurable_indicator_iff hs]
  have hac : μ.restrict {x : E | w x ≠ 0} ≪ (μ.withDensity w).restrict {x : E | w x ≠ 0} := by
    refine Measure.AbsolutelyContinuous.mk fun t ht hzero ↦ ?_
    rw [Measure.restrict_apply ht, withDensity_apply w (ht.inter hs),
      setLIntegral_eq_zero_iff (ht.inter hs) hw] at hzero
    have hnot : ∀ᵐ x ∂μ, x ∉ t ∩ {x : E | w x ≠ 0} := by
      filter_upwards [hzero] with x hx hmem
      exact hmem.2 (hx hmem)
    rw [Measure.restrict_apply ht]
    have h := ae_iff.mp hnot
    simp only [not_not] at h
    exact h
  exact hf.restrict.mono_ac hac

private lemma ae_eq_zero_on_ball_of_weightedLocalLpAvg_eq_zero {E F : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {w : E → ℝ≥0∞} {p : ℝ≥0∞} (hp0 : p ≠ 0) {t : ℝ}
    (hw_ball_top : ∀ x : E, μ.withDensity w (Metric.ball x t) ≠ ∞)
    {f : E → F} {x : E} (hx_avg : weightedLocalLpAvg μ w p t f x = 0) :
    f =ᵐ[(μ.withDensity w).restrict (Metric.ball x t)] 0 := by
  rw [weightedLocalLpAvg_apply, mul_eq_zero] at hx_avg
  have hpow_ne : (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) ≠ 0 := by
    rw [ne_eq, ENNReal.rpow_eq_zero_iff]
    push Not
    refine ⟨fun _ ↦ ?_, fun htop ↦ absurd htop (hw_ball_top x)⟩
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) ENNReal.toReal_nonneg
  have help_zero : eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) = 0 := by
    rcases hx_avg with h1 | h2
    · exact absurd h1 hpow_ne
    · exact h2
  exact (eLpNorm_eq_zero_iff hp0).mp help_zero

private lemma ae_eq_zero_of_eWeightedAmalgamNorm_eq_zero {E F : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F]
    {μ : Measure E} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    {w : E → ℝ≥0∞} (hw : Measurable w)
    {v : E → ℝ≥0∞} (hv_meas : Measurable v) (hv : ∀ᵐ x ∂μ, v x ≠ 0)
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) {t : ℝ} (ht : 0 < t)
    (hw_ball_top : ∀ x : E, μ.withDensity w (Metric.ball x t) ≠ ∞)
    {f : E → F} (hf : AEStronglyMeasurable f μ)
    (hnorm : eWeightedAmalgamNorm μ w v p q t f = 0) :
    f =ᵐ[μ.withDensity w] 0 := by
  have havg_aem : AEMeasurable (weightedLocalLpAvg μ w p t f) (μ.withDensity v) :=
    (aemeasurable_weightedLocalLpAvg hw p t hf).mono_ac (withDensity_absolutelyContinuous μ v)
  rw [eWeightedAmalgamNorm_def] at hnorm
  have havg_ae_v : weightedLocalLpAvg μ w p t f =ᵐ[μ.withDensity v] 0 :=
    (eLpNorm_eq_zero_iff hq0).mp hnorm
  have hv_pos : ∀ᵐ x ∂μ, 0 < v x := hv.mono fun _ hx ↦ pos_iff_ne_zero.mpr hx
  have havg_ae_μ : weightedLocalLpAvg μ w p t f =ᵐ[μ] 0 := by
    rw [Filter.EventuallyEq, ae_iff] at havg_ae_v ⊢
    exact absolutelyContinuous_withDensity_of_ae_pos hv_meas hv_pos havg_ae_v
  rcases isEmpty_or_nonempty E with hE | hE
  · filter_upwards with x; exact False.elim (IsEmpty.false x)
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
    have h_ball : ∀ n : ℕ, f =ᵐ[(μ.withDensity w).restrict (Metric.ball (d n) (t / 2))] 0 := by
      intro n
      have hU_pos : 0 < μ (Metric.ball (d n) (t / 2)) :=
        Metric.isOpen_ball.measure_pos μ ⟨d n, Metric.mem_ball_self (half_pos ht)⟩
      have hex : ∃ x ∈ Metric.ball (d n) (t / 2), weightedLocalLpAvg μ w p t f x = 0 := by
        by_contra! hall
        have hsub : Metric.ball (d n) (t / 2) ⊆ {x | weightedLocalLpAvg μ w p t f x ≠ 0} :=
          fun x hx ↦ hall x hx
        exact hU_pos.ne' (measure_mono_null hsub (ae_iff.mp havg_ae_μ))
      obtain ⟨x, hx_mem, hx_avg⟩ := hex
      have hsub_ball : Metric.ball (d n) (t / 2) ⊆ Metric.ball x t := by
        intro y hy
        rw [Metric.mem_ball] at hy hx_mem ⊢
        calc dist y x ≤ dist y (d n) + dist (d n) x := dist_triangle y (d n) x
          _ < t / 2 + t / 2 := add_lt_add hy (dist_comm x (d n) ▸ hx_mem)
          _ = t := add_halves t
      exact ae_restrict_of_ae_restrict_of_subset hsub_ball
        (ae_eq_zero_on_ball_of_weightedLocalLpAvg_eq_zero hp0 hw_ball_top hx_avg)
    have hall_balls : ∀ᵐ y ∂(μ.withDensity w),
        ∀ n : ℕ, y ∈ Metric.ball (d n) (t / 2) → f y = 0 := by
      rw [ae_all_iff]
      intro n
      exact (ae_restrict_iff' measurableSet_ball).mp (h_ball n)
    filter_upwards [hall_balls] with y hy
    obtain ⟨n, hn⟩ := hd.exists_dist_lt y (half_pos ht)
    exact hy n (Metric.mem_ball.mpr (dist_comm (d n) y ▸ hn))

/-- Theorem 3.2 `(i) → (ii)`: every function `g ∈ \dot{K}(L^p_w, L^q_v)_t(E)` admits a central
$(\alpha, (L^p_w, L^q_v)_t)$-block decomposition `g = \sum_{k \in \mathbb{Z}} \lambda_k b_k`
with `\sum_{k \in \mathbb{Z}} |\lambda_k|^r = \|g\|_{\dot{K}(L^p_w, L^q_v)_t(E)}^r`. -/
theorem exists_centralBlock_decomp_of_memAnisoHerzAmalgam {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    [NullSingletonClass μ]
    {w : E → ℝ≥0∞} (hw : Measurable w)
    {v : E → ℝ≥0∞} (hv_meas : Measurable v) (hv : ∀ᵐ x ∂μ, v x ≠ 0)
    (α : ℝ) {p q r : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0) (hr : r ≠ ∞)
    {t : ℝ} (ht : 0 < t)
    (hw_ball_top : ∀ x : E, μ.withDensity w (Metric.ball x t) ≠ ∞)
    {g : E → F}
    (hg : MemAnisoHerzAmalgam A μ w v α p q r t g) :
    ∃ (c : ℤ → ℝ) (b : ℤ → E → F),
      (∀ k : ℤ, IsCentralBlock A μ w v α p q t k (b k)) ∧
      (g =ᵐ[μ.withDensity w] fun y ↦ ∑' k : ℤ, c k • b k y) ∧
      (∑' k : ℤ, ENNReal.ofReal (|c k| ^ r.toReal) =
        (eAnisoHerzAmalgamNorm A μ w v α p q r t g) ^ r.toReal) := by
  classical
  let N : ℤ → ℝ≥0∞ := fun k ↦ eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)
  have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hN_ne_top : ∀ k : ℤ, N k ≠ ∞ := by
    intro k
    have hnorm_lt : eAnisoHerzAmalgamNorm A μ w v α p q r t g < ∞ := hg.2
    rw [eAnisoHerzAmalgamNorm_eq_tsum hr0 hr] at hnorm_lt
    have htsum_ne :
        (∑' j : ℤ, (ENNReal.ofReal (A.base ^ ((j : ℝ) * α)) * N j) ^ r.toReal) ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hrr)] at hnorm_lt
      exact lt_irrefl ∞ hnorm_lt
    have hterm_ne :
        (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) * N k) ^ r.toReal ≠ ∞ :=
      ne_top_of_le_ne_top htsum_ne
        (le_tsum (fun j : ℤ ↦ (ENNReal.ofReal (A.base ^ ((j : ℝ) * α)) * N j) ^ r.toReal) k)
    have hmul_ne : ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) * N k ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos hrr] at hterm_ne
      exact hterm_ne rfl
    have hbase_ne : ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos A.base_pos _)).ne'
    intro hNk_top
    exact hmul_ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨hbase_ne, hNk_top⟩))
  let c : ℤ → ℝ := fun k ↦ A.base ^ ((k : ℝ) * α) * (N k).toReal
  let b : ℤ → E → F := fun k ↦ if N k = 0 then 0 else (c k)⁻¹ • ((A.shell k).indicator g)
  have hc_nonneg : ∀ k : ℤ, 0 ≤ c k := fun k ↦
    mul_nonneg (Real.rpow_nonneg A.base_pos.le _) ENNReal.toReal_nonneg
  have hc_ofReal : ∀ k : ℤ, ENNReal.ofReal (c k) =
    ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) * N k := by
    intro k
    simp only [c]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _), ENNReal.ofReal_toReal (hN_ne_top k)]
  refine ⟨c, b, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · simp only [b]
      split_ifs with hNk
      · exact aestronglyMeasurable_zero
      · exact (hg.1.indicator (A.measurableSet_shell k)).const_smul (c k)⁻¹
    · simp only [b]
      split_ifs with hNk
      · simp
      · refine (Function.support_smul_subset_right _ _).trans ?_
        exact support_indicator_subset.trans (A.shell_subset_ball k)
    · simp only [b]
      split_ifs with hNk
      · simp
      · have hNk_pos : 0 < (N k).toReal := ENNReal.toReal_pos hNk (hN_ne_top k)
        have hck_pos : 0 < c k := mul_pos (Real.rpow_pos_of_pos A.base_pos _) hNk_pos
        rw [eWeightedAmalgamNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_inv,
          abs_of_pos hck_pos]
        change ENNReal.ofReal (c k)⁻¹ * N k ≤ _
        rw [ENNReal.ofReal_inv_of_pos hck_pos, hc_ofReal k,
          ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
            (Real.rpow_pos_of_pos A.base_pos _)).ne') (Or.inl ENNReal.ofReal_ne_top),
          mul_assoc, ENNReal.inv_mul_cancel hNk (hN_ne_top k), mul_one,
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos A.base_pos _),
          ← Real.rpow_neg A.base_pos.le, neg_mul]
  · let g' : E → F := {x : E | w x ≠ 0}.indicator g
    have hg'_ae : g' =ᵐ[μ.withDensity w] g := indicator_w_pos_ae_eq hw g
    have hg'_meas : AEStronglyMeasurable g' μ := aestronglyMeasurable_indicator_w_pos hw hg.1
    have hzero_shell : ∀ k : ℤ, N k = 0 → (A.shell k).indicator g =ᵐ[μ.withDensity w] 0 := by
      intro k hNk
      have hcongr : (A.shell k).indicator g' =ᵐ[μ.withDensity w] (A.shell k).indicator g := by
        filter_upwards [hg'_ae] with y hy
        by_cases hyk : y ∈ A.shell k <;> simp [hyk, hy]
      have hNk' : eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g') = 0 := by
        rw [eWeightedAmalgamNorm_congr_ae v hcongr]; exact hNk
      have hae' : (A.shell k).indicator g' =ᵐ[μ.withDensity w] 0 :=
        ae_eq_zero_of_eWeightedAmalgamNorm_eq_zero hw hv_meas hv hp0 hq0 ht hw_ball_top
          (hg'_meas.indicator (A.measurableSet_shell k)) hNk'
      exact hcongr.symm.trans hae'
    have hall_zero : ∀ᵐ y ∂(μ.withDensity w),
        ∀ k : ℤ, N k = 0 → (A.shell k).indicator g y = 0 := by
      rw [ae_all_iff]
      intro k
      by_cases hNk : N k = 0
      · filter_upwards [hzero_shell k hNk] with y hy _; exact hy
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hNk
    have hne_zero : ∀ᵐ y ∂(μ.withDensity w), y ≠ 0 := by
      rw [ae_iff]
      have hset : {y : E | ¬ y ≠ 0} = {0} := by ext y; simp
      rw [hset]
      exact withDensity_absolutelyContinuous μ w (measure_singleton (0 : E))
    filter_upwards [hall_zero, hne_zero] with y hy_zero hy0
    have hy_compl : y ∈ ({0} : Set E)ᶜ := hy0
    rw [← A.iUnion_shell_eq_compl_zero, mem_iUnion] at hy_compl
    obtain ⟨k, hyk⟩ := hy_compl
    have hsingle : (∑' j : ℤ, c j • b j y) = c k • b k y := by
      refine tsum_eq_single k fun j hjk ↦ ?_
      have hyj : y ∉ A.shell j :=
        Set.disjoint_left.mp (A.pairwiseDisjoint_shell hjk.symm) hyk
      have hbj : b j y = 0 := by
        dsimp only [b]
        split_ifs
        · rfl
        · change (c j)⁻¹ • ((A.shell j).indicator g y) = 0
          rw [indicator_of_notMem hyj, smul_zero]
      rw [hbj, smul_zero]
    rw [hsingle]
    dsimp only [b]
    split_ifs with hNk
    · simp only [Pi.zero_apply, smul_zero]
      have hgk : (A.shell k).indicator g y = 0 := hy_zero k hNk
      rwa [indicator_of_mem hyk] at hgk
    · have hNk_pos : 0 < (N k).toReal := ENNReal.toReal_pos hNk (hN_ne_top k)
      have hck_ne : c k ≠ 0 :=
        (mul_pos (Real.rpow_pos_of_pos A.base_pos _) hNk_pos).ne'
      have h1 : ((c k)⁻¹ • (A.shell k).indicator g) y = (c k)⁻¹ • g y := by
        rw [Pi.smul_apply, indicator_of_mem hyk]
      rw [h1, smul_smul, mul_inv_cancel₀ hck_ne, one_smul]
  · rw [eAnisoHerzAmalgamNorm_eq_tsum hr0 hr, ← ENNReal.rpow_mul, one_div_mul_cancel hrr.ne',
      ENNReal.rpow_one]
    refine tsum_congr fun k ↦ ?_
    rw [abs_of_nonneg (hc_nonneg k), ← ENNReal.ofReal_rpow_of_nonneg (hc_nonneg k) hrr.le,
      hc_ofReal k]

end ForwardDecomposition

/-! ### 3. Reverse Synthesis & Equivalence: Theorem 3.2 `(ii) → (i)` and Remark 3.3 -/

section ReverseSynthesis

private lemma ennreal_rpow_tsum_le {ι : Type*} (a : ι → ℝ≥0∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (∑' i : ι, a i) ^ s ≤ ∑' i : ι, (a i) ^ s := by
  classical
  have hfin : ∀ S : Finset ι, (∑ i ∈ S, a i) ^ s ≤ ∑ i ∈ S, (a i) ^ s := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hs0]
    | @insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hs0.le hs1).trans (add_le_add_right ih _)
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_nonneg hs0.le]
  exact iSup_le fun S ↦ (hfin S).trans (sum_le_tsum S)

private lemma ennreal_tsum_mul_le_Lp_mul_Lq {ι : Type*} (u v : ι → ℝ≥0∞) {s s' : ℝ}
    (hss' : s.HolderConjugate s') :
    (∑' i : ι, u i * v i) ≤
      (∑' i : ι, u i ^ s) ^ (1 / s) * (∑' i : ι, v i ^ s') ^ (1 / s') := by
  have hs0 : 0 < s := hss'.pos
  have hs'0 : 0 < s' := hss'.symm.pos
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  calc ∑ i ∈ S, u i * v i
    _ ≤ (∑ i ∈ S, u i ^ s) ^ (1 / s) * (∑ i ∈ S, v i ^ s') ^ (1 / s') :=
        ENNReal.inner_le_Lp_mul_Lq S u v hss'
    _ ≤ (∑' i : ι, u i ^ s) ^ (1 / s) * (∑' i : ι, v i ^ s') ^ (1 / s') :=
        mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum S) (by positivity))
          (ENNReal.rpow_le_rpow (sum_le_tsum S) (by positivity))

private lemma tsum_shift_geom_eq (q : ℝ≥0∞) (a : ℤ → ℝ≥0∞) :
    (∑' k : ℤ, ∑' j : {j : ℤ // k ≤ j}, a j.1 * q ^ (j.1 - k).toNat) =
      (1 - q)⁻¹ * ∑' j : ℤ, a j := by
  have hinner : ∀ k : ℤ,
      (∑' j : {j : ℤ // k ≤ j}, a j.1 * q ^ (j.1 - k).toNat) =
        ∑' m : ℕ, a (k + (m : ℤ)) * q ^ m := by
    intro k
    let e : ℕ ≃ {j : ℤ // k ≤ j} :=
      { toFun := fun m ↦ ⟨k + (m : ℤ), by omega⟩
        invFun := fun j ↦ (j.1 - k).toNat
        left_inv := fun m ↦ by simp
        right_inv := fun j ↦ by ext; have hj : k ≤ j.1 := j.2; dsimp; omega }
    rw [← e.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hsub : ((e m).1 - k).toNat = m := by dsimp [e]; omega
    rw [hsub]
    rfl
  simp_rw [hinner]
  rw [tsum_comm]
  have hshift : ∀ m : ℕ, (∑' k : ℤ, a (k + (m : ℤ)) * q ^ m) = (∑' j : ℤ, a j) * q ^ m := by
    intro m
    rw [ENNReal.tsum_mul_right]
    congr 1
    exact (Equiv.addRight (m : ℤ)).tsum_eq a
  simp_rw [hshift, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_comm]

private lemma shell_weightedAmalgamNorm_le_geom_sum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : ℝ)
    {g : E → F} {c : ℤ → ℝ} {b : ℤ → E → F}
    (hb : ∀ j : ℤ, IsCentralBlock A μ w v α p q t j (b j))
    (hg : g =ᵐ[μ.withDensity w] fun y ↦ ∑' j : ℤ, c j • b j y) (k : ℤ) :
    ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
        eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g) ≤
      ∑' j : {j : ℤ // k ≤ j},
        ENNReal.ofReal |c j.1| * (ENNReal.ofReal (A.base ^ (-α))) ^ (j.1 - k).toNat := by
  let b' : ℤ → E → F := fun j ↦ {x : E | w x ≠ 0}.indicator (b j)
  have hb'_meas : ∀ j : ℤ, AEStronglyMeasurable (b' j) μ :=
    fun j ↦ aestronglyMeasurable_indicator_w_pos hw (hb j).1
  have hb'_supp : ∀ j : ℤ, Function.support (b' j) ⊆ A.ball j := by
    intro j y hy
    simp only [b', Function.mem_support, indicator_apply_ne_zero] at hy
    exact (hb j).2.1 (Function.mem_support.mpr hy.2)
  have hb'_ae : ∀ j : ℤ, b' j =ᵐ[μ.withDensity w] b j :=
    fun j ↦ indicator_w_pos_ae_eq hw (b j)
  have hall_ae : ∀ᵐ y ∂(μ.withDensity w), ∀ j : ℤ, b' j y = b j y :=
    ae_all_iff.mpr hb'_ae
  have hg' : g =ᵐ[μ.withDensity w] fun y ↦ ∑' j : ℤ, c j • b' j y := by
    filter_upwards [hg, hall_ae] with y hy hby
    rw [hy]; refine tsum_congr fun j ↦ by rw [hby j]
  have hshell_le :=
    eWeightedAmalgamNorm_indicator_shell_le_tsum A hw v hp hq t k hb'_meas hb'_supp hg'
  refine ((mul_le_mul_right hshell_le _).trans_eq ENNReal.tsum_mul_left.symm).trans ?_
  refine tsum_le_tsum fun j ↦ ?_
  rw [eWeightedAmalgamNorm_congr_ae v (hb'_ae j.1)]
  have hblock := (hb j.1).2.2
  have hjk : k ≤ j.1 := j.2
  have hpow :
      ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) * ENNReal.ofReal (A.base ^ (-(j.1 : ℝ) * α)) =
        (ENNReal.ofReal (A.base ^ (-α))) ^ (j.1 - k).toNat := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _),
      ← Real.rpow_add A.base_pos, ← ENNReal.ofReal_pow (Real.rpow_nonneg A.base_pos.le _),
      ← Real.rpow_natCast]
    congr 1
    have hcast : ((j.1 - k).toNat : ℝ) = (j.1 : ℝ) - (k : ℝ) := by
      have hnonneg : (0 : ℤ) ≤ j.1 - k := sub_nonneg.mpr hjk
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast, ← Real.rpow_mul A.base_pos.le]
    congr 1; ring
  calc ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
      (ENNReal.ofReal |c j.1| * eWeightedAmalgamNorm μ w v p q t (b j.1))
    _ ≤ ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          (ENNReal.ofReal |c j.1| * ENNReal.ofReal (A.base ^ (-(j.1 : ℝ) * α))) :=
        mul_le_mul_right (mul_le_mul_right hblock _) _
    _ = ENNReal.ofReal |c j.1| *
          (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) * ENNReal.ofReal (A.base ^ (-(j.1 : ℝ) * α)))
            := by
        ring
    _ = ENNReal.ofReal |c j.1| * (ENNReal.ofReal (A.base ^ (-α))) ^ (j.1 - k).toNat := by
        rw [hpow]

/-- Quantitative synthesis bound in Theorem 3.2 `(ii) → (i)` in both regimes `0 < r ≤ 1`
and `1 < r < ∞`. -/
theorem eAnisoHerzAmalgamNorm_le_of_centralBlock_decomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {α : ℝ} (hα : 0 < α) {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0) (hr : r ≠ ∞)
    (t : ℝ) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {g : E → F} {c : ℤ → ℝ} {b : ℤ → E → F},
        (∀ j : ℤ, IsCentralBlock A μ w v α p q t j (b j)) →
        (g =ᵐ[μ.withDensity w] fun y ↦ ∑' j : ℤ, c j • b j y) →
        eAnisoHerzAmalgamNorm A μ w v α p q r t g ≤
          (C : ℝ≥0∞) * (∑' j : ℤ, ENNReal.ofReal (|c j| ^ r.toReal)) ^ (1 / r.toReal) := by
  have hs_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  let s : ℝ := r.toReal
  by_cases hs1 : s ≤ 1
  · let q₀ : ℝ≥0∞ := ENNReal.ofReal (A.base ^ (-α))
    have hq₀_pow_eq : q₀ ^ s = ENNReal.ofReal (A.base ^ (-α * s)) := by
      calc ENNReal.ofReal (A.base ^ (-α)) ^ r.toReal
        _ = ENNReal.ofReal ((A.base ^ (-α)) ^ r.toReal) :=
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg A.base_pos.le _) hs_pos.le
        _ = ENNReal.ofReal (A.base ^ (-α * r.toReal)) := by
            rw [← Real.rpow_mul A.base_pos.le]
    have hq₀_pow_lt_one : q₀ ^ s < 1 := by
      rw [hq₀_pow_eq]
      exact ENNReal.ofReal_lt_one.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg A.one_lt_base (by nlinarith))
    have hinv_ne_top : (1 - q₀ ^ s)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq₀_pow_lt_one).ne'
    have hinv_pos : 0 < (1 - q₀ ^ s)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.sub_ne_top ENNReal.one_ne_top)
    have hC_ne_top : ((1 - q₀ ^ s)⁻¹) ^ (1 / s) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hs_pos.le) hinv_ne_top).ne
    have hC_pos : 0 < ((1 - q₀ ^ s)⁻¹) ^ (1 / s) := ENNReal.rpow_pos hinv_pos hinv_ne_top
    refine ⟨(((1 - q₀ ^ s)⁻¹) ^ (1 / s)).toNNReal,
      ENNReal.toNNReal_pos hC_pos.ne' hC_ne_top, ?_⟩
    intro g c b hb hg
    rw [ENNReal.coe_toNNReal hC_ne_top, eAnisoHerzAmalgamNorm_eq_tsum hr0 hr]
    have hsum_le :
        (∑' k : ℤ, (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)) ^ s) ≤
        (1 - q₀ ^ s)⁻¹ * ∑' j : ℤ, ENNReal.ofReal (|c j| ^ s) := by
      calc (∑' k : ℤ, (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)) ^ s)
        _ ≤ ∑' k : ℤ, (∑' j : {j : ℤ // k ≤ j},
              ENNReal.ofReal |c j.1| * q₀ ^ (j.1 - k).toNat) ^ s := by
            refine tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow ?_ hs_pos.le
            exact shell_weightedAmalgamNorm_le_geom_sum A hw v hp hq t hb hg k
        _ ≤ ∑' k : ℤ, ∑' j : {j : ℤ // k ≤ j},
              (ENNReal.ofReal |c j.1| * q₀ ^ (j.1 - k).toNat) ^ s :=
            tsum_le_tsum fun k ↦ ennreal_rpow_tsum_le _ hs_pos hs1
        _ = ∑' k : ℤ, ∑' j : {j : ℤ // k ≤ j},
              ENNReal.ofReal (|c j.1| ^ s) * (q₀ ^ s) ^ (j.1 - k).toNat := by
            refine tsum_congr fun k ↦ tsum_congr fun j ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le,
              ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs_pos.le,
              ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (Nat.cast _) s,
              ENNReal.rpow_mul, ENNReal.rpow_natCast]
        _ = (1 - q₀ ^ s)⁻¹ * ∑' j : ℤ, ENNReal.ofReal (|c j| ^ s) :=
            tsum_shift_geom_eq (q₀ ^ s) (fun j : ℤ ↦ ENNReal.ofReal (|c j| ^ s))
    calc (∑' k : ℤ, (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)) ^ s) ^ (1 / s)
      _ ≤ ((1 - q₀ ^ s)⁻¹ * ∑' j : ℤ, ENNReal.ofReal (|c j| ^ s)) ^ (1 / s) :=
          ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hs_pos.le)
      _ = ((1 - q₀ ^ s)⁻¹) ^ (1 / s) * (∑' j : ℤ, ENNReal.ofReal (|c j| ^ s)) ^ (1 / s) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hs_pos.le)
  · push Not at hs1
    have hss' : s.HolderConjugate (Real.conjExponent s) := Real.HolderConjugate.conjExponent hs1
    let s' : ℝ := Real.conjExponent s
    have hs'0 : 0 < s' := hss'.symm.pos
    let q₁ : ℝ≥0∞ := ENNReal.ofReal (A.base ^ (-α / 2))
    have hq₁_sq : q₁ * q₁ = ENNReal.ofReal (A.base ^ (-α)) := by
      simp only [q₁]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _), ← Real.rpow_add A.base_pos]
      congr 2; ring
    have hq₁_s_lt : q₁ ^ s < 1 := by
      have heq : q₁ ^ s = ENNReal.ofReal (A.base ^ (-α / 2 * s)) := by
        calc ENNReal.ofReal (A.base ^ (-α / 2)) ^ r.toReal
          _ = ENNReal.ofReal ((A.base ^ (-α / 2)) ^ r.toReal) :=
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg A.base_pos.le _) hs_pos.le
          _ = ENNReal.ofReal (A.base ^ (-α / 2 * r.toReal)) := by
              rw [← Real.rpow_mul A.base_pos.le]
      rw [heq]
      exact ENNReal.ofReal_lt_one.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg A.one_lt_base (by nlinarith))
    have hq₁_s'_lt : q₁ ^ s' < 1 := by
      have heq : q₁ ^ s' = ENNReal.ofReal (A.base ^ (-α / 2 * s')) := by
        calc ENNReal.ofReal (A.base ^ (-α / 2)) ^ s'
          _ = ENNReal.ofReal ((A.base ^ (-α / 2)) ^ s') :=
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg A.base_pos.le _) hs'0.le
          _ = ENNReal.ofReal (A.base ^ (-α / 2 * s')) := by
              rw [← Real.rpow_mul A.base_pos.le]
      rw [heq]
      exact ENNReal.ofReal_lt_one.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg A.one_lt_base (by nlinarith))
    have hinv_s'_ne_top : (1 - q₁ ^ s')⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq₁_s'_lt).ne'
    have hinv_s'_pos : 0 < (1 - q₁ ^ s')⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.sub_ne_top ENNReal.one_ne_top)
    have hinv_s_ne_top : (1 - q₁ ^ s)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq₁_s_lt).ne'
    have hinv_s_pos : 0 < (1 - q₁ ^ s)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.sub_ne_top ENNReal.one_ne_top)
    let M : ℝ≥0∞ := ((1 - q₁ ^ s')⁻¹) ^ (s / s') * (1 - q₁ ^ s)⁻¹
    have hM_ne_top : M ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hs_pos.le hs'0.le) hinv_s'_ne_top).ne
        hinv_s_ne_top
    have hM_pos : 0 < M :=
      ENNReal.mul_pos (ENNReal.rpow_pos hinv_s'_pos hinv_s'_ne_top).ne' hinv_s_pos.ne'
    have hC_ne_top : M ^ (1 / s) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hs_pos.le) hM_ne_top).ne
    have hC_pos : 0 < M ^ (1 / s) := ENNReal.rpow_pos hM_pos hM_ne_top
    refine ⟨(M ^ (1 / s)).toNNReal, ENNReal.toNNReal_pos hC_pos.ne' hC_ne_top, ?_⟩
    intro g c b hb hg
    rw [ENNReal.coe_toNNReal hC_ne_top, eAnisoHerzAmalgamNorm_eq_tsum hr0 hr]
    have hk_bound : ∀ k : ℤ,
        (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)) ^ s ≤
        ((1 - q₁ ^ s')⁻¹) ^ (s / s') *
          ∑' j : {j : ℤ // k ≤ j}, ENNReal.ofReal (|c j.1| ^ s) * (q₁ ^ s) ^ (j.1 - k).toNat := by
      intro k
      have hstep1 :
          ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g) ≤
          ∑' j : {j : ℤ // k ≤ j},
            (ENNReal.ofReal |c j.1| * q₁ ^ (j.1 - k).toNat) * q₁ ^ (j.1 - k).toNat := by
        refine (shell_weightedAmalgamNorm_le_geom_sum A hw v hp hq t hb hg k).trans_eq ?_
        refine tsum_congr fun j ↦ ?_
        rw [← hq₁_sq, mul_pow, mul_assoc]
      have hstep2 := ennreal_tsum_mul_le_Lp_mul_Lq
        (fun j : {j : ℤ // k ≤ j} ↦ ENNReal.ofReal |c j.1| * q₁ ^ (j.1 - k).toNat)
        (fun j : {j : ℤ // k ≤ j} ↦ q₁ ^ (j.1 - k).toNat) hss'
      have hgeom_s' :
          (∑' j : {j : ℤ // k ≤ j}, (q₁ ^ (j.1 - k).toNat) ^ s') = (1 - q₁ ^ s')⁻¹ := by
        let e : ℕ ≃ {j : ℤ // k ≤ j} :=
          { toFun := fun m ↦ ⟨k + (m : ℤ), by simp⟩
            invFun := fun j ↦ (j.1 - k).toNat
            left_inv := fun m ↦ by simp
            right_inv := fun j ↦ by
              ext; have hj : k ≤ j.1 := j.2; dsimp; omega }
        rw [← e.tsum_eq]
        have hterm : ∀ m : ℕ, (q₁ ^ ((e m).1 - k).toNat) ^ s' = (q₁ ^ s') ^ m := by
          intro m
          have hsub : ((e m).1 - k).toNat = m := by dsimp [e]; omega
          rw [hsub, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (Nat.cast m) s',
            ENNReal.rpow_mul, ENNReal.rpow_natCast]
        simp_rw [hterm, ENNReal.tsum_geometric]
      have hfirst_simp :
          (∑' j : {j : ℤ // k ≤ j}, (ENNReal.ofReal |c j.1| * q₁ ^ (j.1 - k).toNat) ^ s) =
            ∑' j : {j : ℤ // k ≤ j}, ENNReal.ofReal (|c j.1| ^ s) * (q₁ ^ s) ^ (j.1 - k).toNat := by
        refine tsum_congr fun j ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le,
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs_pos.le,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (Nat.cast _) s,
          ENNReal.rpow_mul, ENNReal.rpow_natCast]
      calc (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)) ^ s
        _ ≤ ((∑' j : {j : ℤ // k ≤ j},
              (ENNReal.ofReal |c j.1| * q₁ ^ (j.1 - k).toNat) ^ s) ^ (1 / s) *
              (∑' j : {j : ℤ // k ≤ j}, (q₁ ^ (j.1 - k).toNat) ^ s') ^ (1 / s')) ^ s :=
            ENNReal.rpow_le_rpow (hstep1.trans hstep2) hs_pos.le
        _ = ((∑' j : {j : ℤ // k ≤ j},
              (ENNReal.ofReal |c j.1| * q₁ ^ (j.1 - k).toNat) ^ s) ^ (1 / s)) ^ s *
              ((1 - q₁ ^ s')⁻¹ ^ (1 / s')) ^ s := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le, hgeom_s']
        _ = ((1 - q₁ ^ s')⁻¹) ^ (s / s') *
              ∑' j : {j : ℤ // k ≤
                j}, ENNReal.ofReal (|c j.1| ^ s) * (q₁ ^ s) ^ (j.1 - k).toNat := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one,
              ← ENNReal.rpow_mul, one_div_mul_eq_div, hfirst_simp, mul_comm]
    have hsum_le :
        (∑' k : ℤ, (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)) ^ s) ≤
        M * ∑' j : ℤ, ENNReal.ofReal (|c j| ^ s) := by
      calc (∑' k : ℤ, (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)) ^ s)
        _ ≤ ∑' k : ℤ, ((1 - q₁ ^ s')⁻¹) ^ (s / s') *
              ∑' j : {j : ℤ // k ≤ j},
                ENNReal.ofReal (|c j.1| ^ s) * (q₁ ^ s) ^ (j.1 - k).toNat :=
            tsum_le_tsum hk_bound
        _ = ((1 - q₁ ^ s')⁻¹) ^ (s / s') *
              ∑' k : ℤ, ∑' j : {j : ℤ // k ≤ j},
                ENNReal.ofReal (|c j.1| ^ s) * (q₁ ^ s) ^ (j.1 - k).toNat := by
            rw [ENNReal.tsum_mul_left]
        _ = M * ∑' j : ℤ, ENNReal.ofReal (|c j| ^ s) := by
            rw [tsum_shift_geom_eq (q₁ ^ s) (fun j : ℤ ↦ ENNReal.ofReal (|c j| ^ s)),
              ← mul_assoc]
    calc (∑' k : ℤ, (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)) ^ s) ^ (1 / s)
      _ ≤ (M * ∑' j : ℤ, ENNReal.ofReal (|c j| ^ s)) ^ (1 / s) :=
          ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hs_pos.le)
      _ = M ^ (1 / s) * (∑' j : ℤ, ENNReal.ofReal (|c j| ^ s)) ^ (1 / s) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hs_pos.le)

/-- Theorem 3.2 `(ii) → (i)`: any function `g` represented `μ.withDensity w`-a.e. as a series
`\sum_{k \in \mathbb{Z}} c_k b_k` of central `(\alpha, (L^p_w, L^q_v)_t)`-blocks with
`\sum_{k \in \mathbb{Z}} |c_k|^r < ∞` belongs to `\dot{K}(L^p_w, L^q_v)_t(E)`. -/
theorem memAnisoHerzAmalgam_of_centralBlock_decomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {α : ℝ} (hα : 0 < α) {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0) (hr : r ≠ ∞)
    (t : ℝ) {g : E → F} {c : ℤ → ℝ} {b : ℤ → E → F}
    (hb : ∀ j : ℤ, IsCentralBlock A μ w v α p q t j (b j))
    (hg : g =ᵐ[μ.withDensity w] fun y ↦ ∑' j : ℤ, c j • b j y)
    (hc : ∑' j : ℤ, ENNReal.ofReal (|c j| ^ r.toReal) < ∞) :
    MemAnisoHerzAmalgam A μ w v α p q r t g := by
  refine ⟨(aestronglyMeasurable_fun_tsum fun j ↦ (hb j).1.const_smul (c j)).congr hg.symm, ?_⟩
  obtain ⟨C, _, hC⟩ :=
    eAnisoHerzAmalgamNorm_le_of_centralBlock_decomp (μ := μ) (F := F) A hw v hα hp hq hr0 hr t
  refine (hC hb hg).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg) hc.ne)

/-- Theorem 3.2 `(i) ↔ (ii)`: full equivalence between membership in `\dot{K}(L^p_w, L^q_v)_t(E)`
and existence of an `\ell^r` central `(\alpha, (L^p_w, L^q_v)_t)`-block decomposition. -/
theorem memAnisoHerzAmalgam_iff_exists_centralBlock_decomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    [NullSingletonClass μ]
    {w : E → ℝ≥0∞} (hw : Measurable w)
    {v : E → ℝ≥0∞} (hv_meas : Measurable v) (hv : ∀ᵐ x ∂μ, v x ≠ 0)
    {α : ℝ} (hα : 0 < α) {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0) (hr : r ≠ ∞)
    {t : ℝ} (ht : 0 < t)
    (hw_ball_top : ∀ x : E, μ.withDensity w (Metric.ball x t) ≠ ∞)
    (g : E → F) :
    MemAnisoHerzAmalgam A μ w v α p q r t g ↔
      ∃ (c : ℤ → ℝ) (b : ℤ → E → F),
        (∀ k : ℤ, IsCentralBlock A μ w v α p q t k (b k)) ∧
        (g =ᵐ[μ.withDensity w] fun y ↦ ∑' k : ℤ, c k • b k y) ∧
        (∑' k : ℤ, ENNReal.ofReal (|c k| ^ r.toReal) < ∞) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  constructor
  · intro hg
    obtain ⟨c, b, hb, hg_eq, hsum_eq⟩ :=
      exists_centralBlock_decomp_of_memAnisoHerzAmalgam A hw hv_meas hv α hp0 hq0 hr0 hr ht
        hw_ball_top hg
    refine ⟨c, b, hb, hg_eq, ?_⟩
    rw [hsum_eq]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hg.2.ne
  · rintro ⟨c, b, hb, hg_eq, hc⟩
    exact memAnisoHerzAmalgam_of_centralBlock_decomp (μ := μ) A hw v hα hp hq hr0 hr t hb hg_eq hc

/-- Remark 3.3: two-sided equivalence between `anisoHerzAmalgamNorm A μ w v α p q r t g` and
`\ell^r` central-block decomposition norms, with exact equality for the canonical
decomposition. -/
theorem anisoHerzAmalgamNorm_equiv_centralBlock_decomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    [NullSingletonClass μ]
    {w : E → ℝ≥0∞} (hw : Measurable w)
    {v : E → ℝ≥0∞} (hv_meas : Measurable v) (hv : ∀ᵐ x ∂μ, v x ≠ 0)
    {α : ℝ} (hα : 0 < α) {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0) (hr : r ≠ ∞)
    {t : ℝ} (ht : 0 < t)
    (hw_ball_top : ∀ x : E, μ.withDensity w (Metric.ball x t) ≠ ∞) :
    (∃ C : ℝ, 0 < C ∧
      ∀ {g : E → F} {c : ℤ → ℝ} {b : ℤ → E → F},
        (∀ k : ℤ, IsCentralBlock A μ w v α p q t k (b k)) →
        (g =ᵐ[μ.withDensity w] fun y ↦ ∑' k : ℤ, c k • b k y) →
        (∑' k : ℤ, ENNReal.ofReal (|c k| ^ r.toReal) < ∞) →
        anisoHerzAmalgamNorm A μ w v α p q r t g ≤
          C * ((∑' k : ℤ, ENNReal.ofReal (|c k| ^ r.toReal)) ^ (1 / r.toReal)).toReal) ∧
    (∀ {g : E → F}, MemAnisoHerzAmalgam A μ w v α p q r t g →
      ∃ (c : ℤ → ℝ) (b : ℤ → E → F),
        (∀ k : ℤ, IsCentralBlock A μ w v α p q t k (b k)) ∧
        (g =ᵐ[μ.withDensity w] fun y ↦ ∑' k : ℤ, c k • b k y) ∧
        ((∑' k : ℤ, ENNReal.ofReal (|c k| ^ r.toReal)) ^ (1 / r.toReal)).toReal =
          anisoHerzAmalgamNorm A μ w v α p q r t g) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC_pos, hC⟩ :=
      eAnisoHerzAmalgamNorm_le_of_centralBlock_decomp (μ := μ) (F := F) A hw v hα hp hq hr0 hr t
    refine ⟨(C : ℝ), NNReal.coe_pos.mpr hC_pos, ?_⟩
    intro g c b hb hg hc
    have hsum_ne_top :
        ((∑' k : ℤ, ENNReal.ofReal (|c k| ^ r.toReal)) ^ (1 / r.toReal)) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hrr.le) hc.ne).ne
    simp only [anisoHerzAmalgamNorm_def]
    calc (eAnisoHerzAmalgamNorm A μ w v α p q r t g).toReal
      _ ≤ ((C : ℝ≥0∞) *
            (∑' k : ℤ, ENNReal.ofReal (|c k| ^ r.toReal)) ^ (1 / r.toReal)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hsum_ne_top)
            (hC hb hg)
      _ = (C : ℝ) * ((∑' k : ℤ, ENNReal.ofReal (|c k| ^ r.toReal)) ^ (1 / r.toReal)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  · intro g hg
    obtain ⟨c, b, hb, hg_eq, hsum_eq⟩ :=
      exists_centralBlock_decomp_of_memAnisoHerzAmalgam (μ := μ) A hw hv_meas hv α hp0 hq0 hr0 hr ht
        hw_ball_top hg
    refine ⟨c, b, hb, hg_eq, ?_⟩
    rw [hsum_eq, ← ENNReal.rpow_mul, mul_one_div_cancel hrr.ne', ENNReal.rpow_one,
      anisoHerzAmalgamNorm_def]

end ReverseSynthesis

end Papers.arxiv_2607_01260
