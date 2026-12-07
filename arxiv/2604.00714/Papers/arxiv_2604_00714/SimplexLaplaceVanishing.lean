module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_00714.CauchyFunctional
public import Papers.arxiv_2604_00714.MultidimBoxKernel
public import Papers.arxiv_2604_00714.MultidimRLCont
public import Papers.arxiv_2604_00714.MultidimRLLp
public import Papers.arxiv_2604_00714.MultidimRLLpSpectral
public import Papers.arxiv_2604_00714.RiemannLiouville1D

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Iterated Causal Box Convolutions and Simplex Laplace Vanishing

Formalization of iterated causal box convolutions `boxConvPow0` and convolution-power root
uniqueness `ae_eq_of_boxConv_pow_eq_rlKernel_two_pow` on bounded hyper-rectangles `openBox 0 T` for
*Characterizations of fractional operators via integral transforms* (`arXiv:2604.00714v2`) by Daniel
Cao Labora and Marc Jornet, proved in Lean with standard axioms.
-/
public section
open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology
namespace Papers.arxiv_2604_00714
lemma openBox_subset_of_mem {n : ℕ} {T t : Fin n → ℝ} (ht : t ∈ openBox 0 T) :
    openBox 0 t ⊆ openBox 0 T := fun _ hs ↦ mem_openBox_iff.mpr fun i ↦
  ⟨(mem_openBox_iff.mp hs i).1, (mem_openBox_iff.mp hs i).2.trans (mem_openBox_iff.mp ht i).2⟩

private lemma openBox_subset_posOrthant {n : ℕ} (T : Fin n → ℝ) : openBox 0 T ⊆ posOrthant n :=
  fun _ hs ↦ mem_posOrthant_iff.mpr fun j ↦ (mem_openBox_iff.mp hs j).1

private lemma measurePreserving_add_right_Ioi (c : ℝ) :
    MeasurePreserving (fun v : ℝ ↦ v + c)
      (volume.restrict (Ioi 0)) (volume.restrict (Ioi c)) := by
  have hpre : (fun v : ℝ ↦ v + c) ⁻¹' Ioi c = Ioi 0 := by ext v; simp
  rw [← hpre]; exact (measurePreserving_add_right volume c).restrict_preimage_emb
    (Homeomorph.addRight c).measurableEmbedding (Ioi c)

lemma measurePreserving_sub_left_openBox {n : ℕ} (t : Fin n → ℝ) :
    MeasurePreserving (fun s : Fin n → ℝ ↦ t - s)
      (volume.restrict (openBox 0 t)) (volume.restrict (openBox 0 t)) := by
  have hpre : (fun s : Fin n → ℝ ↦ t - s) ⁻¹' openBox 0 t = openBox 0 t := by
    ext s; simp only [mem_preimage, mem_openBox_iff, Pi.sub_apply, Pi.zero_apply]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h0 := (volume.measurePreserving_sub_left t).restrict_preimage_emb
    (Homeomorph.subLeft t).measurableEmbedding (openBox 0 t)
  rwa [hpre] at h0

/-- $k$-fold iterated causal box convolution of a kernel $K$ on $(0, \infty)^n$
(with `boxConvPow0 K 0 = 0` and `boxConvPow0 K 1 = K`). -/
noncomputable def boxConvPow0 {n : ℕ} (K : (Fin n → ℝ) → ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | 0 => fun _ ↦ 0
  | 1 => K
  | k + 2 => boxConv 0 K (boxConvPow0 K (k + 1))

lemma boxConvPow0_one {n : ℕ} (K : (Fin n → ℝ) → ℝ) : boxConvPow0 K 1 = K := by simp [boxConvPow0]

lemma boxConvPow0_succ {n : ℕ} (K : (Fin n → ℝ) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    boxConvPow0 K (k + 1) = boxConv 0 K (boxConvPow0 K k) := by
  cases k with | zero => omega | succ _ => simp [boxConvPow0]

lemma integrableOn_boxConvPow0 {n : ℕ} {T : Fin n → ℝ} {K : (Fin n → ℝ) → ℝ}
    (hK : IntegrableOn K (openBox 0 T) volume) :
    ∀ {k : ℕ}, 1 ≤ k → IntegrableOn (boxConvPow0 K k) (openBox 0 T) volume
  | 0, hk => by omega
  | 1, _ => hK
  | k + 2, _ => integrableOn_boxConv_zero hK (integrableOn_boxConvPow0 hK (by omega))

lemma boxConvPow0_rlKernel {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {t : Fin n → ℝ}, (∀ i, 0 < t i) →
      boxConvPow0 (multidimRLKernel α) k t = multidimRLKernel ((k : ℝ) • α) t
  | 0, hk, _, _ => by omega
  | 1, _, _, _ => by simp [boxConvPow0_one]
  | k + 2, _, t, ht => by
      rw [boxConvPow0_succ _ (by omega), boxConv_apply,
        setIntegral_congr_fun (measurableSet_openBox 0 t) (fun s hs ↦ by
          rw [boxConvPow0_rlKernel hα (k := k + 1) (by omega) fun i ↦ (mem_openBox_iff.mp hs i).1]),
        ← boxConv_apply, boxConv_zero_multidimRLKernel hα
          (fun i ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (by positivity) (hα i)) ht]
      congr 1; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma boxConv_zero_congr_ae_openBox {n : ℕ} {T : Fin n → ℝ}
    {K₁ K₂ g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hK : K₁ =ᵐ[volume.restrict (openBox 0 T)] K₂)
    (hg : g₁ =ᵐ[volume.restrict (openBox 0 T)] g₂)
    {t : Fin n → ℝ} (ht : t ∈ openBox 0 T) :
    boxConv 0 K₁ g₁ t = boxConv 0 K₂ g₂ t := by
  rw [boxConv_apply, boxConv_apply]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_sub_left_openBox t).quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset (openBox_subset_of_mem ht) hK),
    ae_restrict_of_ae_restrict_of_subset (openBox_subset_of_mem ht) hg] with _ hsK hsg
  dsimp only [Function.comp_apply] at hsK; rw [hsK, hsg]

lemma boxConvPow0_indicator_ae_eq {n : ℕ} {T : Fin n → ℝ} {K : (Fin n → ℝ) → ℝ} :
    ∀ {k : ℕ}, 1 ≤ k →
      boxConvPow0 ((openBox 0 T).indicator K) k =ᵐ[volume.restrict (openBox 0 T)]
        boxConvPow0 K k
  | 0, hk => by omega
  | 1, _ => (ae_restrict_iff' (measurableSet_openBox 0 T)).mpr
      (Eventually.of_forall fun _ ht ↦ indicator_of_mem ht K)
  | k + 2, _ => by
      have h1 : (openBox 0 T).indicator K =ᵐ[volume.restrict (openBox 0 T)] K :=
        (ae_restrict_iff' (measurableSet_openBox 0 T)).mpr
          (Eventually.of_forall fun _ ht ↦ indicator_of_mem ht K)
      filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with t ht
      exact boxConv_zero_congr_ae_openBox h1
        (boxConvPow0_indicator_ae_eq (T := T) (K := K) (k := k + 1) (by omega)) ht

lemma orthantLaplaceIntegrableAt_indicator_openBox {n : ℕ} {T : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f (openBox 0 T) volume)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    OrthantLaplaceIntegrableAt ((openBox 0 T).indicator f) x := by
  rw [orthantLaplaceIntegrableAt_iff]
  have hind : Integrable ((openBox 0 T).indicator f) (volume.restrict (posOrthant n)) :=
    ((integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hf).restrict
  refine hind.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hind.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant n)] with s hs
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (mem_posOrthant_iff.mp hs i).le)))

lemma boxConvPow0_indicator_supported {n : ℕ} {T : Fin n → ℝ} (K : (Fin n → ℝ) → ℝ) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ t,
      boxConvPow0 ((openBox 0 T).indicator K) m t =
        (openBox 0 ((m : ℝ) • T)).indicator
          (boxConvPow0 ((openBox 0 T).indicator K) m) t
  | 0, hm, _ => by omega
  | 1, _, t => by
      simp only [boxConvPow0_one, Nat.cast_one, one_smul]
      by_cases ht : t ∈ openBox 0 T <;> simp [ht]
  | m + 2, _, t => by
      by_cases ht : t ∈ openBox 0 (((m + 2 : ℕ) : ℝ) • T)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, boxConvPow0_succ _ (by omega), boxConv_apply]
        rw [mem_openBox_iff] at ht; push Not at ht; rcases ht with ⟨i, hi⟩
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_openBox 0 t)] with s hs
        simp only [Pi.zero_apply]
        have hti : 0 < t i := (mem_openBox_iff.mp hs i).1.trans (mem_openBox_iff.mp hs i).2
        by_cases hts : t - s ∈ openBox 0 T
        · have hs_not : s ∉ openBox 0 (((m + 1 : ℕ) : ℝ) • T) := fun hm' ↦ by
            have h1 := (mem_openBox_iff.mp hts i).2; have h2 := (mem_openBox_iff.mp hm' i).2
            have h3 : ((m + 2 : ℕ) : ℝ) * T i ≤ t i := by simpa using hi hti
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2; push_cast at h2 h3
            linarith
          rw [boxConvPow0_indicator_supported K (m := m + 1) (by omega) s,
            indicator_of_notMem hs_not, mul_zero]
        · rw [indicator_of_notMem hts, zero_mul]

lemma orthantLaplace_boxConvPow0_indicator {n : ℕ} {T : Fin n → ℝ}
    {K : (Fin n → ℝ) → ℝ} (hf : IntegrableOn K (openBox 0 T) volume)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ∀ {k : ℕ}, 1 ≤ k →
      orthantLaplace (boxConvPow0 ((openBox 0 T).indicator K) k) x =
        (orthantLaplace ((openBox 0 T).indicator K) x) ^ k
  | 0, hk => by omega
  | 1, _ => by simp [boxConvPow0_one]
  | k + 2, _ => by
      have hpow_int : IntegrableOn (boxConvPow0 ((openBox 0 T).indicator K) (k + 1))
          (openBox 0 (((k + 1 : ℕ) : ℝ) • T)) volume :=
        integrableOn_boxConvPow0
          ((integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hf).integrableOn (by omega)
      have hpow_lap : OrthantLaplaceIntegrableAt
          (boxConvPow0 ((openBox 0 T).indicator K) (k + 1)) x := by
        rw [funext (boxConvPow0_indicator_supported K (by omega))]
        exact orthantLaplaceIntegrableAt_indicator_openBox hpow_int (fun i ↦ (hx i).le)
      rw [boxConvPow0_succ _ (by omega),
        orthantLaplace_boxConv_zero (orthantLaplaceIntegrableAt_indicator_openBox hf
          (fun i ↦ (hx i).le)) hpow_lap,
        orthantLaplace_boxConvPow0_indicator hf hx (by omega), pow_succ']
      ring

lemma norm_orthantLaplace_le_exp_of_eq_zero_openBox {n : ℕ} {T : Fin n → ℝ}
    (hT : ∀ j, 0 < T j) {H : (Fin n → ℝ) → ℝ}
    (hH_int : Integrable H (volume.restrict (posOrthant n)))
    (hH_zero : H =ᵐ[volume.restrict (openBox 0 T)] 0) {x₀ : Fin n → ℝ} (hx₀ : ∀ j, 0 ≤ x₀ j)
    {lam : ℝ} (hlam : 0 < lam) :
    |orthantLaplace H (fun j ↦ x₀ j + lam / T j)| ≤
      (∫ s in posOrthant n, |H s|) * Real.exp (-lam) := by
  let x : Fin n → ℝ := fun j ↦ x₀ j + lam / T j
  have hx : ∀ j, 0 < x j := fun j ↦ add_pos_of_nonneg_of_pos (hx₀ j) (div_pos hlam (hT j))
  rw [orthantLaplace_apply, ← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hH_int.norm.mul_const _) ?_
  have hae_box : ∀ᵐ s ∂(volume.restrict (posOrthant n)), s ∈ openBox 0 T → H s = 0 := by
    rw [ae_iff, show {s | ¬ (s ∈ openBox 0 T → H s = 0)} = {s | H s ≠ 0} ∩ openBox 0 T by
        ext; simp [and_comm],
      ← Measure.restrict_apply' (measurableSet_openBox 0 T),
      Measure.restrict_restrict_of_subset (openBox_subset_posOrthant T)]
    exact ae_iff.mp hH_zero
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant n), hae_box] with s hs hzero
  by_cases hmem : s ∈ openBox 0 T
  · simp [hzero hmem]
  · rw [mem_openBox_iff] at hmem; push Not at hmem; rcases hmem with ⟨i, hi⟩
    have hsum_ge : lam ≤ ∑ j, x j * s j := by
      have hterm : lam ≤ x i * s i := by
        have h1 : lam ≤ (lam / T i) * s i := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (hT i)]
          exact mul_le_mul_of_nonneg_left (hi (mem_posOrthant_iff.mp hs i)) hlam.le
        have h2 : 0 ≤ x₀ i * s i := mul_nonneg (hx₀ i) (mem_posOrthant_iff.mp hs i).le
        dsimp only [x]; nlinarith
      exact hterm.trans (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (hx j).le (mem_posOrthant_iff.mp hs j).le) (Finset.mem_univ i))
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_comm (|H s|)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)

lemma abs_sub_one_of_iv_avoid_zero {f : ℝ → ℝ} {a b σ σ' : ℝ} {D : ℕ} (hD : 1 ≤ D)
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (havoid : ∀ t ∈ Icc a b, |f t ^ D - 1| < 1 / 2)
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (ha : |f a - σ| < 1 / 2) (hb : |f b - σ'| < 1 / 2) : σ = σ' := by
  by_contra hne; rw [abs_lt] at ha hb
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  · exact hne rfl
  · have hmem0 : (0 : ℝ) ∈ Icc (f b) (f a) := ⟨by linarith, by linarith⟩
    obtain ⟨t', ht', hz⟩ := intermediate_value_Icc' hab hcont hmem0
    have hbad := havoid t' ht'; rw [hz, zero_pow (by omega)] at hbad; norm_num at hbad
  · have hmem0 : (0 : ℝ) ∈ Icc (f a) (f b) := ⟨by linarith, by linarith⟩
    obtain ⟨t', ht', hz⟩ := intermediate_value_Icc hab hcont hmem0
    have hbad := havoid t' ht'; rw [hz, zero_pow (by omega)] at hbad; norm_num at hbad
  · exact hne rfl

lemma ae_integrableOn_boxConv_integrand {n : ℕ} {T : Fin n → ℝ}
    {K₁ K₂ : (Fin n → ℝ) → ℝ}
    (hK₁ : IntegrableOn K₁ (openBox 0 T) volume) (hK₂ : IntegrableOn K₂ (openBox 0 T) volume) :
    ∀ᵐ t ∂(volume.restrict (openBox 0 T)),
      IntegrableOn (fun s ↦ K₁ (t - s) * K₂ s) (openBox 0 t) volume := by
  let F₁ := (openBox 0 T).indicator K₁; let F₂ := (openBox 0 T).indicator K₂
  have hF₁ : Integrable F₁ volume := (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hK₁
  have hF₂ : Integrable F₂ volume := (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hK₂
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
    ae_restrict_of_ae (hF₁.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hF₂).prod_right_ae]
    with t ht hconv
  have hswap : Integrable (fun s ↦ F₁ (t - s) * F₂ s) volume := by
    have h0 := ((volume.measurePreserving_sub_left t).integrable_comp_emb
      (Homeomorph.subLeft t).measurableEmbedding (g := fun y ↦ F₁ y * F₂ (t - y))).mpr
      (by simpa [sub_sub_cancel] using hconv)
    exact h0.congr (Eventually.of_forall fun s ↦ by simp [Function.comp_apply, sub_sub_cancel])
  refine hswap.integrableOn.congr_fun (fun s hs ↦ ?_) (measurableSet_openBox 0 t)
  have htsT : t - s ∈ openBox 0 T := mem_openBox_iff.mpr fun i ↦ by
    have h1 := mem_openBox_iff.mp hs i; have h2 := mem_openBox_iff.mp ht i
    simp only [Pi.zero_apply, Pi.sub_apply] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
  simp [F₁, F₂, openBox_subset_of_mem ht hs, htsT]

lemma continuousOn_ray_orthantLaplace_ratio {n : ℕ} {T : Fin n → ℝ} (hT : ∀ j, 0 < T j)
    {f₀ : (Fin n → ℝ) → ℝ} (hf₀ : Integrable f₀ (volume.restrict (posOrthant n)))
    {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    {S : Set ℝ} {y : ℝ → Fin n → ℝ} (hy_cont : ContinuousOn y S)
    (hy_pos : ∀ t ∈ S, y t ∈ posOrthant n)
    {lam_fn : ℝ → ℝ} (hlam_cont : ContinuousOn lam_fn S) (hlam_pos : ∀ t ∈ S, 0 < lam_fn t) :
    ContinuousOn (fun t : ℝ ↦
      orthantLaplace f₀ (fun j ↦ y t j + lam_fn t / T j) /
        orthantLaplace (multidimRLKernel α) (fun j ↦ y t j + lam_fn t / T j)) S := by
  have harg_pos : ∀ t ∈ S, ∀ j, 0 < y t j + lam_fn t / T j := fun t ht j ↦
    add_pos (mem_posOrthant_iff.mp (hy_pos t ht) j) (div_pos (hlam_pos t ht) (hT j))
  have hnum : ContinuousOn
      (fun t : ℝ ↦ orthantLaplace f₀ (fun j ↦ y t j + lam_fn t / T j)) S := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro ⟨t₀, _⟩
    refine continuousAt_of_dominated
      (F := fun (u : S) (w : Fin n → ℝ) ↦
        Real.exp (- ∑ j, (y u.1 j + lam_fn u.1 / T j) * w j) * f₀ w)
      (bound := fun w ↦ |f₀ w|)
      (Eventually.of_forall fun _ ↦
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hf₀.aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_) hf₀.norm ?_
    · filter_upwards [ae_restrict_mem (measurableSet_posOrthant n)] with w hw
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (harg_pos u.1 u.2 j).le (mem_posOrthant_iff.mp hw j).le)))
    · filter_upwards [ae_restrict_mem (measurableSet_posOrthant n)] with w _
      have hy_r := continuousOn_iff_continuous_domRestrict.mp hy_cont
      have hl_r := continuousOn_iff_continuous_domRestrict.mp hlam_cont
      exact ((Real.continuous_exp.comp ((continuous_finsetSum Finset.univ fun j _ ↦
        (((continuous_apply j).comp hy_r).add (hl_r.div_const _)).mul
          continuous_const).neg)).mul continuous_const).continuousAt
  have hden : ContinuousOn
      (fun t : ℝ ↦ orthantLaplace (multidimRLKernel α) (fun j ↦ y t j + lam_fn t / T j)) S :=
    ContinuousOn.congr (continuousOn_finsetProd _ fun j _ ↦
      ((((continuous_apply j).continuousOn.comp hy_cont (mapsTo_image y S)).add
        (hlam_cont.div_const _)).rpow_const fun t ht ↦ Or.inl (harg_pos t ht j).ne'))
      fun t ht ↦ orthantLaplace_multidimRLKernel hα (harg_pos t ht)
  exact hnum.div hden fun t ht ↦ by
    rw [orthantLaplace_multidimRLKernel hα (harg_pos t ht)]
    exact (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (harg_pos t ht j) _).ne'

private lemma hasDerivAt_int_cexp_mul {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ v in (0 : ℝ)..1, Complex.exp (z * (v : ℂ)) * (h v : ℂ))
      (∫ v in (0 : ℝ)..1, Complex.exp (z₀ * (v : ℂ)) * ((v : ℂ) * (h v : ℂ))) z₀ := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let Mh : ℝ := max B₀ 1
  have hh_abs : ∀ v ∈ Icc (0 : ℝ) 1, |h v| ≤ Mh := fun v hv ↦
    (Real.norm_eq_abs (h v) ▸ hB₀ v hv).trans (le_max_left _ _)
  have hcont_z : ∀ z : ℂ,
      ContinuousOn (fun v : ℝ ↦ Complex.exp (z * (v : ℂ)) * (h v : ℂ)) (Icc 0 1) := fun z ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hh)
  have hcont_d :
      ContinuousOn (fun v : ℝ ↦ Complex.exp (z₀ * (v : ℂ)) * ((v : ℂ) * (h v : ℂ))) (Icc 0 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (Complex.continuous_ofReal.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hh))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z v ↦ Complex.exp (z * (v : ℂ)) * (h v : ℂ))
    (F' := fun z v ↦ Complex.exp (z * (v : ℂ)) * ((v : ℂ) * (h v : ℂ)))
    (bound := fun _ ↦ Real.exp (‖z₀‖ + 1) * Mh)
    (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦ (hcont_z z).aestronglyMeasurable measurableSet_Icc |>.mono_set
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self))
    ((hcont_z z₀).intervalIntegrable_of_Icc zero_le_one)
    (hcont_d.aestronglyMeasurable measurableSet_Icc |>.mono_set
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self))
    ?_ intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun v hv z hz ↦ ?_
    rw [uIoc_of_le zero_le_one] at hv
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_sub_norm_le z z₀; rw [← dist_eq_norm] at this; linarith [Metric.mem_ball.mp hz]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1.le,
      Complex.norm_real, Real.norm_eq_abs]
    have hMh_pos : 0 < Mh := zero_lt_one.trans_le (le_max_right _ _)
    have hzv : z.re * v ≤ ‖z₀‖ + 1 :=
      ((mul_le_mul_of_nonneg_right (Complex.re_le_norm z) hv.1.le).trans
        (mul_le_of_le_one_right (norm_nonneg z) hv.2)).trans hzn
    calc Real.exp (z.re * v) * (v * |h v|)
        ≤ Real.exp (‖z₀‖ + 1) * (1 * Mh) :=
          mul_le_mul (Real.exp_le_exp.mpr hzv)
            (mul_le_mul hv.2 (hh_abs v (Ioc_subset_Icc_self hv)) (abs_nonneg _) zero_le_one)
            (mul_nonneg hv.1.le (abs_nonneg _)) (Real.exp_pos _).le
      _ = Real.exp (‖z₀‖ + 1) * Mh := by ring
  · refine Eventually.of_forall fun v _ z _ ↦ ?_
    simpa [id, one_mul, mul_assoc] using
      (((hasDerivAt_id z).mul_const (v : ℂ)).cexp).mul_const (h v : ℂ)

/-- Paley–Wiener / Phragmén–Lindelöf uniqueness: if $g \in C([0, 1], \mathbb{R})$ has at most
polynomial growth for $\int_0^1 \mathrm{e}^{\lambda v} g(v)\,\mathrm{d}v$ as $\lambda \to +\infty$,
then $g \equiv 0$ on $[0, 1]$. -/
private lemma eq_zero_of_exp_integral_poly_bound {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) {C : ℝ} {M : ℕ} {Λ₀ : ℝ}
    (hbound : ∀ lam ≥ Λ₀, |∫ v in (0 : ℝ)..1, Real.exp (lam * v) * g v| ≤ C * lam ^ M) :
    ∀ v ∈ Icc (0 : ℝ) 1, g v = 0 := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let Mg : ℝ := max B₀ 1
  have hMg_pos : 0 < Mg := zero_lt_one.trans_le (le_max_right _ _)
  have hg_abs : ∀ v ∈ Icc (0 : ℝ) 1, |g v| ≤ Mg := fun v hv ↦
    (Real.norm_eq_abs (g v) ▸ hB₀ v hv).trans (le_max_left _ _)
  let F : ℂ → ℂ := fun z ↦ ∫ v in (0 : ℝ)..1, Complex.exp (z * (v : ℂ)) * (g v : ℂ)
  have hF_diff : Differentiable ℂ F := fun z ↦ (hasDerivAt_int_cexp_mul hg z).differentiableAt
  have hF_bd_all : ∀ z : ℂ, ‖F z‖ ≤ Mg * Real.exp (max z.re 0) := fun z ↦ by
    simpa [F] using intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Mg * Real.exp (max z.re 0)) (a := (0 : ℝ)) (b := 1) fun v hv ↦ by
      rw [uIoc_of_le zero_le_one] at hv
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hg_abs v (Ioc_subset_Icc_self hv))
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left z.re 0) hv.1.le).trans
          (mul_le_of_le_one_right (le_max_right _ _) hv.2)))
        (Real.exp_pos _).le hMg_pos.le
  have hF_lhp : ∀ z : ℂ, z.re ≤ 0 → ‖F z‖ ≤ Mg := fun z hz ↦ by
    simpa [max_eq_right hz] using hF_bd_all z
  let Φ : ℂ → ℂ := fun z ↦ F z / (z + 1) ^ M
  have hw1_ge : ∀ w : ℂ, 0 ≤ w.re → (1 : ℝ) ≤ ‖w + 1‖ := fun w hw ↦
    (by simp; linarith : (1 : ℝ) ≤ (w + 1).re).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hΦ_rhp : ∀ z : ℂ, 0 ≤ z.re → ‖Φ z‖ ≤ Mg := by
    intro z hz
    have hdiff : DifferentiableOn ℂ Φ (closure {w : ℂ | 0 < w.re}) := by
      have hcl : closure {w : ℂ | 0 < w.re} ⊆ {w : ℂ | -1 / 2 < w.re} :=
        ((isClosed_le continuous_const Complex.continuous_re).closure_subset_iff.mpr
          fun _ hw ↦ le_of_lt hw).trans fun w hw ↦ by
            change -1 / 2 < w.re; linarith [show (0 : ℝ) ≤ w.re from hw]
      refine DifferentiableOn.mono (fun w hw ↦ (hF_diff w).differentiableWithinAt.div
        (((differentiableAt_id.add (differentiableAt_const 1)).pow M).differentiableWithinAt)
        (pow_ne_zero M fun h0 ↦ by
          have hre := congrArg Complex.re h0; simp at hre
          linarith [show (-1 / 2 : ℝ) < w.re from hw])) hcl
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hdiff.diffContOnCl
      ⟨1, one_lt_two, 1, ?_⟩ ?_ (fun y ↦ ?_) hz
    · refine Asymptotics.IsBigO.of_bound Mg ?_
      filter_upwards [eventually_inf_principal.mpr
        (Eventually.of_forall fun w (hw : 0 < w.re) ↦ hw)]
        with w hw
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_div, norm_pow, Real.rpow_one, one_mul]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ (hw1_ge w hw.le))).trans
        ((hF_bd_all w).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ((max_eq_left hw.le).symm ▸ Complex.re_le_norm w)) hMg_pos.le))
    · refine ⟨|C|, Filter.eventually_atTop.mpr ⟨max Λ₀ 1, fun x hx ↦ ?_⟩⟩
      have hx0 : 0 ≤ x := zero_le_one.trans ((le_max_right _ _).trans hx)
      have hFx_eq : F x = ((∫ v in (0 : ℝ)..1, Real.exp (x * v) * g v : ℝ) : ℂ) := by
        dsimp [F]; rw [← intervalIntegral.integral_ofReal]
        exact intervalIntegral.integral_congr fun v _ ↦ by simp [Complex.ofReal_exp]
      have hx_le : x ≤ ‖(x : ℂ) + 1‖ :=
        (by simp : x ≤ ((x : ℂ) + 1).re).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      change ‖F (x : ℂ) / ((x : ℂ) + 1) ^ M‖ ≤ |C|
      rw [norm_div, norm_pow, hFx_eq, Complex.norm_real, Real.norm_eq_abs,
        div_le_iff₀ (pow_pos (zero_lt_one.trans_le (hw1_ge x (by simp [hx0]))) M)]
      exact (hbound x ((le_max_left _ _).trans hx)).trans (mul_le_mul
        (le_abs_self C) (pow_le_pow_left₀ hx0 hx_le M) (pow_nonneg hx0 M) (abs_nonneg C))
    · rw [norm_div, norm_pow]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ (hw1_ge _ (by simp)))).trans
        (hF_lhp _ (by simp))
  obtain ⟨P, _, hFP⟩ := hF_diff.exists_eq_polynomial_eval_of_isBigO_pow (n := M)
    (Asymptotics.IsBigO.of_bound (Mg * 2 ^ M) (by
      have hmem : (Metric.closedBall (0 : ℂ) 1)ᶜ ∈ Bornology.cobounded ℂ :=
        Bornology.isBounded_def.mp (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1))
      filter_upwards [hmem] with z hz
      have hz1 : (1 : ℝ) < ‖z‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [norm_pow]
      have hbd : ‖F z‖ ≤ Mg * (‖z‖ + 1) ^ M := by
        rcases le_total z.re 0 with hzre | hzre
        · exact (hF_lhp z hzre).trans (le_mul_of_one_le_right hMg_pos.le
            (one_le_pow₀ (by linarith [norm_nonneg z])))
        · have h1 := hΦ_rhp z hzre
          rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (zero_lt_one.trans_le (hw1_ge z hzre)) M)]
            at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le z 1).trans (by simp)) M) hMg_pos.le)
      have h2 : ‖z‖ + 1 ≤ 2 * ‖z‖ := by linarith
      exact hbd.trans (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 M)
        hMg_pos.le)).trans_eq (by rw [mul_pow]; ring))))
  have hF_neg_tend : Tendsto (fun k : ℕ ↦ F (-(k : ℂ))) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ ∫ v in Ioc (0 : ℝ) 1,
        Complex.exp (-(k : ℂ) * (v : ℂ)) * (g v : ℂ)) atTop
        (𝓝 (∫ _ in Ioc (0 : ℝ) 1, (0 : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Mg)
        (Eventually.of_forall fun _ ↦ ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          ((Complex.continuous_ofReal.comp_continuousOn hg).aestronglyMeasurable
            measurableSet_Icc)).mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun k ↦ ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.natCast_re,
          Complex.ofReal_re, Complex.neg_im, Complex.natCast_im, neg_zero, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hv.1.le))).trans
          (hg_abs v (Ioc_subset_Icc_self hv))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        have he0 : Tendsto (fun k : ℕ ↦ Complex.exp (-(k : ℂ) * (v : ℂ))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero,
            show (fun k : ℕ ↦ ‖Complex.exp (-(k : ℂ) * (v : ℂ))‖) =
              fun k : ℕ ↦ Real.exp (-v * (k : ℝ)) by ext k; rw [Complex.norm_exp]; simp [mul_comm]]
          exact Real.tendsto_exp_atBot.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hv.1))
        simpa using he0.mul_const (g v : ℂ)
    simpa [F, intervalIntegral.integral_of_le zero_le_one] using ht
  have hP0 : P = 0 := by
    by_contra hPne
    rcases lt_or_ge 0 P.degree with hdeg | hdeg
    · exact not_tendsto_nhds_of_tendsto_atTop
        (P.tendsto_norm_atTop hdeg (z := fun k : ℕ ↦ -(k : ℂ))
          (by simpa using tendsto_natCast_atTop_atTop)) 0
        (by simpa [hFP] using tendsto_zero_iff_norm_tendsto_zero.mp hF_neg_tend)
    · rw [Polynomial.eq_C_of_degree_le_zero hdeg] at hFP hPne
      have hc0 : P.coeff 0 = 0 := by simpa [hFP] using hF_neg_tend
      exact hPne (by simp [hc0])
  have hderiv_zero : ∀ m : ℕ, ∀ z : ℂ,
      (∫ v in (0 : ℝ)..1, Complex.exp (z * (v : ℂ)) * ((v : ℂ) ^ m * (g v : ℂ))) = 0 := by
    intro m; induction m with
    | zero =>
      intro z
      have hFz : F z = 0 := by rw [hFP, hP0]; simp
      simpa [F] using hFz
    | succ m ih =>
      intro z
      have hstep := hasDerivAt_int_cexp_mul ((continuous_pow m).continuousOn.mul hg) z
      have heq_f : (fun w : ℂ ↦ ∫ v in (0 : ℝ)..1,
            Complex.exp (w * (v : ℂ)) * ((((fun a : ℝ ↦ a ^ m) * g) v : ℝ) : ℂ)) =
          fun w : ℂ ↦ ∫ v in (0 : ℝ)..1,
            Complex.exp (w * (v : ℂ)) * ((v : ℂ) ^ m * (g v : ℂ)) := by
        ext w; refine intervalIntegral.integral_congr fun v _ ↦ ?_
        simp only [Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_pow]
      have heq_d : (∫ v in (0 : ℝ)..1,
            Complex.exp (z * (v : ℂ)) * ((v : ℂ) * ((((fun a : ℝ ↦ a ^ m) * g) v : ℝ) : ℂ))) =
          ∫ v in (0 : ℝ)..1, Complex.exp (z * (v : ℂ)) * ((v : ℂ) ^ (m + 1) * (g v : ℂ)) := by
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        simp only [Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_pow, pow_succ]; ring
      rw [heq_f, heq_d] at hstep
      exact (hstep.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (ih w).symm)).unique
        (hasDerivAt_const z 0)
  have hpoly_zero : ∀ Q : Polynomial ℝ, ∫ v in (0 : ℝ)..1, Q.eval v * g v = 0 := by
    intro Q; induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hint : ∀ R : Polynomial ℝ, IntervalIntegrable (fun v ↦ R.eval v * g v) volume 0 1 :=
        fun R ↦ (R.continuous.continuousOn.mul hg).intervalIntegrable_of_Icc zero_le_one
      simp only [Polynomial.eval_add, add_mul]
      rw [intervalIntegral.integral_add (hint p) (hint q), ihp, ihq, add_zero]
    | monomial m c =>
      have hm0 : ∫ v in (0 : ℝ)..1, v ^ m * g v = 0 := by
        have h0 := hderiv_zero m 0
        rw [show (fun v : ℝ ↦ Complex.exp (0 * (v : ℂ)) * ((v : ℂ) ^ m * (g v : ℂ))) =
            fun v ↦ ((v ^ m * g v : ℝ) : ℂ) by ext v; simp, intervalIntegral.integral_ofReal] at h0
        exact Complex.ofReal_eq_zero.mp h0
      simp only [Polynomial.eval_monomial, mul_assoc, intervalIntegral.integral_const_mul,
        hm0, mul_zero]
  have hsq_zero : ∫ v in Ioc (0 : ℝ) 1, g v * g v = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_self_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (ε / Mg) (div_pos hε hMg_pos)
    have hdiff : ∫ v in Ioc (0 : ℝ) 1, g v * g v =
        ∫ v in Ioc (0 : ℝ) 1, (g v - Q.eval v) * g v := by
      have hi1 := ((hg.sub Q.continuous.continuousOn).mul hg).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
      have hi2 := (Q.continuous.continuousOn.mul hg).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
      have hadd := intervalIntegral.integral_add hi1 hi2
      simp only [Pi.mul_apply, Pi.sub_apply] at hadd
      rw [hpoly_zero Q, add_zero] at hadd
      rw [← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one, ← hadd]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hdiff, zero_add]
    refine (setIntegral_mono_on
      ((((hg.sub Q.continuous.continuousOn).mul hg).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (integrableOn_const (C := ε) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun v hv ↦ ?_).trans (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc]; norm_num)
    have hv' := Ioc_subset_Icc_self hv
    calc (g v - Q.eval v) * g v ≤ |g v - Q.eval v| * |g v| :=
        (le_abs_self _).trans (by rw [abs_mul])
      _ ≤ (ε / Mg) * Mg :=
          mul_le_mul (by rw [abs_sub_comm]; exact (hQ v hv').le) (hg_abs v hv')
            (abs_nonneg _) (div_nonneg hε.le hMg_pos.le)
      _ = ε := div_mul_cancel₀ _ hMg_pos.ne'
  have hae_sq : (fun v ↦ g v * g v) =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_self_nonneg _)
      (((hg.mul hg).integrableOn_Icc).mono_set Ioc_subset_Icc_self)).mp hsq_zero
  have hIoo_zero : EqOn g 0 (Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
      (hae_sq.mono fun _ hv ↦ mul_self_eq_zero.mp hv)) isOpen_Ioo
      (hg.mono Ioo_subset_Icc_self) continuousOn_const
  intro v hv
  have hv_cl : v ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hv
  have h1 : Tendsto g (𝓝[Ioo (0 : ℝ) 1] v) (𝓝 (g v)) :=
    (hg v hv).mono_left (nhdsWithin_mono v Ioo_subset_Icc_self)
  have h2 : Tendsto g (𝓝[Ioo (0 : ℝ) 1] v) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hIoo_zero hx).symm)
  have : NeBot (𝓝[Ioo (0 : ℝ) 1] v) := mem_closure_iff_nhdsWithin_neBot.mp hv_cl
  exact tendsto_nhds_unique h1 h2

lemma ae_eq_zero_of_ray_laplace_poly_exp_decay {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, 0 < T j) {h : (Fin n → ℝ) → ℝ} (hh : IntegrableOn h (openBox 0 T) volume)
    (hdecay : ∀ x₀ ∈ posOrthant n, ∃ (C : ℝ) (M : ℕ) (Λ₀ : ℝ), 1 ≤ Λ₀ ∧
      ∀ lam ≥ Λ₀, |orthantLaplace ((openBox 0 T).indicator h) (fun j ↦ x₀ j + lam / T j)| ≤
        C * lam ^ M * Real.exp (-lam)) :
    ∀ᵐ s ∂(volume.restrict (openBox 0 T)), (∑ j : Fin n, s j / T j) < 1 → h s = 0 := by
  have hint_exp0 : ∀ b : ℝ, 0 < b → IntegrableOn (fun r : ℝ ↦ Real.exp (-b * r)) (Ioi 0) volume :=
    fun b hb ↦ (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hb).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hval_exp0 : ∀ b : ℝ, 0 < b → ∫ r in Ioi (0 : ℝ), Real.exp (-b * r) = 1 / b :=
    fun b hb ↦ by simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hb
  let ρ : (Fin n → ℝ) → ℝ := fun s ↦ ∑ j : Fin n, s j / T j
  have hρ_meas : Measurable ρ :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).div_const _
  have h_slice_zero : ∀ x₀ ∈ posOrthant n, ∀ u ∈ Ioo (0 : ℝ) 1,
      (∫ s in openBox 0 T,
        (if ρ s < u then Real.exp (- ∑ j, x₀ j * s j) * h s else (0 : ℝ))) = 0 := by
    intro x₀ hx₀ u hu; obtain ⟨C, M, Λ₀, hΛ₀, hdec⟩ := hdecay x₀ hx₀
    let hx : (Fin n → ℝ) → ℝ := fun s ↦ Real.exp (- ∑ j, x₀ j * s j) * h s
    have hhx : IntegrableOn hx (openBox 0 T) volume := by
      refine hh.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hh.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with s hs
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mem_posOrthant_iff.mp hx₀ j).le (mem_openBox_iff.mp hs j).1.le)))
    let W : ℝ → ℝ := fun r ↦ ∫ s in openBox 0 T, (if ρ s < r then hx s else (0 : ℝ))
    let M_h : ℝ := ∫ s in openBox 0 T, |hx s|
    have hW_bound : ∀ r : ℝ, |W r| ≤ M_h := fun r ↦ by
      dsimp only [W, M_h]; rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hhx.norm
        (Eventually.of_forall fun _ ↦ by split_ifs <;> simp)
    have hW_cont : Continuous W := by
      rw [continuous_iff_continuousAt]; intro u₀
      refine continuousAt_of_dominated (F := fun r s ↦ if ρ s < r then hx s else (0 : ℝ))
        (bound := fun s ↦ |hx s|)
        (Eventually.of_forall fun r ↦ (hhx.aestronglyMeasurable.indicator
          (measurableSet_lt hρ_meas (measurable_const : Measurable fun _ : Fin n → ℝ ↦ r))).congr
          (Eventually.of_forall fun _ ↦ by simp [indicator_apply]))
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs]; split_ifs <;> simp) hhx.norm ?_
      have hnull : volume {s : Fin n → ℝ | ρ s = u₀} = 0 := by
        cases n with
        | zero => omega
        | succ d =>
          let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
          have hmp : MeasurePreserving e (volume.prod volume) volume := by
            rw [show (volume : Measure (Fin (d + 1) → ℝ)) = Measure.pi (fun _ ↦ volume) from
              volume_pi, show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ ↦ volume) from
              volume_pi]
            exact (measurePreserving_piFinSuccAbove
              (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) 0).symm
          have hmeas_eq := measurableSet_eq_fun hρ_meas (measurable_const (a := u₀))
          rw [← hmp.measure_preimage hmeas_eq.nullMeasurableSet,
            Measure.prod_apply_symm (hmeas_eq.preimage e.measurable)]
          have hslice0 : ∀ y : Fin d → ℝ, volume {a : ℝ | ρ (e (a, y)) = u₀} = 0 := fun y ↦ by
            have hpre : {a : ℝ | ρ (e (a, y)) = u₀} =
                {(u₀ - ∑ j : Fin d, y j / T (Fin.succ j)) * T 0} := by
              ext t
              simp only [mem_ofPred_eq, mem_singleton_iff, ρ, e,
                MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
                Fin.insertNth_zero, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, cast_eq]
              have hT0 : T 0 ≠ 0 := (hT 0).ne'
              exact ⟨fun h ↦ by field_simp [hT0] at h ⊢; linarith,
                fun h ↦ by rw [h]; field_simp [hT0]; ring⟩
            rw [hpre, Real.volume_singleton]
          simp [hslice0]
      filter_upwards [ae_restrict_of_ae
        ((ae_iff (p := fun s ↦ ρ s ≠ u₀)).mpr (by simpa [ne_eq] using hnull))] with s hs_ne
      by_cases hlt : ρ s < u₀
      · refine (continuousAt_const (y := hx s)).congr ?_
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hlt] with _ hr
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hr h).symm
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hs_ne))] with _ hr
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hr)).symm
    have hW_lap : ∀ lam : ℝ, 0 < lam →
        ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * W r =
          orthantLaplace ((openBox 0 T).indicator h) (fun j ↦ x₀ j + lam / T j) / lam := by
      intro lam hlam
      let μ := volume.restrict (openBox 0 T); let ν := volume.restrict (Ioi (0 : ℝ))
      let F : (Fin n → ℝ) × ℝ → ℝ := fun p ↦
        if ρ p.1 < p.2 then Real.exp (-lam * p.2) * hx p.1 else 0
      have hF_meas : AEStronglyMeasurable F (μ.prod ν) :=
        (((Continuous.aestronglyMeasurable
            (by fun_prop : Continuous fun p : (Fin n → ℝ) × ℝ ↦ Real.exp (-lam * p.2))).mul
          (hhx.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)).indicator
          (measurableSet_lt (hρ_meas.comp measurable_fst) measurable_snd)).congr
          (Eventually.of_forall fun _ ↦ by simp [F, indicator_apply])
      have hFr_int : ∀ s : Fin n → ℝ, Integrable (fun r : ℝ ↦ F (s, r)) ν := fun s ↦ by
        refine ((hint_exp0 lam hlam).mul_const |hx s|).mono'
          ((((Continuous.aestronglyMeasurable
              (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-lam * r) * hx s)).indicator
            (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ ρ s)
              continuous_id).measurableSet).congr
            (Eventually.of_forall fun _ ↦ by simp [F, indicator_apply])))
          (Eventually.of_forall fun _ ↦ ?_)
        dsimp only [F]; split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        · rw [norm_zero]; positivity
      have hF_int : Integrable F (μ.prod ν) := by
        rw [integrable_prod_iff hF_meas]
        refine ⟨Eventually.of_forall hFr_int,
          (hhx.norm.const_mul (1 / lam)).mono' hF_meas.norm.integral_prod_right' ?_⟩
        filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with s _
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc (∫ r, ‖F (s, r)‖ ∂ν) ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * |hx s| :=
              integral_mono_ae (hFr_int s).norm ((hint_exp0 lam hlam).mul_const |hx s|)
                (Eventually.of_forall fun _ ↦ by
                  dsimp only [F]; split_ifs
                  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                  · rw [norm_zero]; positivity)
          _ = (1 / lam) * |hx s| := by rw [integral_mul_const, hval_exp0 lam hlam, mul_comm]
      have hlhs : ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * W r = ∫ p, F p ∂(μ.prod ν) := by
        rw [integral_prod_symm _ hF_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
        dsimp only [W, F]; rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_openBox 0 T) fun _ _ ↦ by split_ifs <;> ring
      have hrhs_box : orthantLaplace ((openBox 0 T).indicator h) (fun j ↦ x₀ j + lam / T j) =
          ∫ s in openBox 0 T, Real.exp (- ∑ i, (x₀ i + lam / T i) * s i) * h s := by
        rw [orthantLaplace_apply,
          show (fun s ↦ Real.exp (- ∑ i, (x₀ i + lam / T i) * s i) * (openBox 0 T).indicator h s) =
            (openBox 0 T).indicator (fun s ↦ Real.exp (- ∑ i, (x₀ i + lam / T i) * s i) * h s) by
              ext s; by_cases hs : s ∈ openBox 0 T <;> simp [hs],
          setIntegral_indicator (measurableSet_openBox 0 T),
          inter_eq_right.mpr (openBox_subset_posOrthant T)]
      refine hlhs.trans ?_
      rw [integral_prod _ hF_int, hrhs_box, ← integral_div]
      refine setIntegral_congr_fun (measurableSet_openBox 0 T) fun s hs ↦ ?_
      have hρ_pos : 0 < ρ s := by
        have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
        exact Finset.sum_pos (fun j _ ↦ div_pos (mem_openBox_iff.mp hs j).1 (hT j))
          Finset.univ_nonempty
      rw [show (fun r : ℝ ↦ F (s, r)) = (Ioi (ρ s)).indicator
          (fun r ↦ Real.exp (-lam * r) * hx s) by ext r; simp [F, indicator_apply],
        integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hρ_pos.le), integral_mul_const,
        ← (measurePreserving_add_right_Ioi (ρ s)).integral_comp
          (Homeomorph.addRight (ρ s)).measurableEmbedding,
        show (fun v : ℝ ↦ Real.exp (-lam * (v + ρ s))) =
          fun v ↦ Real.exp (-lam * ρ s) * Real.exp (-lam * v) by
            ext v; rw [← Real.exp_add]; congr 1; ring,
        integral_const_mul, hval_exp0 lam hlam]
      dsimp only [hx, ρ]
      have hexp_comb : -lam * ∑ j, s j / T j + -∑ j, x₀ j * s j =
          -∑ i, (x₀ i + lam / T i) * s i := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      calc Real.exp (-lam * ∑ j, s j / T j) * (1 / lam) * (Real.exp (-∑ j, x₀ j * s j) * h s)
          = (Real.exp (-lam * ∑ j, s j / T j) * Real.exp (-∑ j, x₀ j * s j)) * h s / lam := by ring
        _ = Real.exp (-∑ i, (x₀ i + lam / T i) * s i) * h s / lam := by
            rw [← Real.exp_add, hexp_comb]
    have hM_nn : 0 ≤ M_h := setIntegral_nonneg (measurableSet_openBox 0 T) fun _ _ ↦ abs_nonneg _
    have hg_poly : ∀ lam ≥ Λ₀,
        |∫ v in (0 : ℝ)..1, Real.exp (lam * v) * W (1 - v)| ≤ (|C| + M_h) * lam ^ M := by
      intro lam hlam
      have hlam_pos : 0 < lam := zero_lt_one.trans_le (hΛ₀.trans hlam)
      have h1_le_pow : (1 : ℝ) ≤ lam ^ M := one_le_pow₀ (hΛ₀.trans hlam)
      have hsub_v : (∫ v in (0 : ℝ)..1, Real.exp (lam * v) * W (1 - v)) =
          Real.exp lam * ∫ r in Ioc (0 : ℝ) 1, Real.exp (-lam * r) * W r := by
        have h1 := intervalIntegral.integral_comp_sub_left
          (fun r : ℝ ↦ Real.exp (lam * (1 - r)) * W r) (1 : ℝ) (a := 0) (b := 1)
        simp only [sub_self, sub_zero, sub_sub_cancel] at h1
        rw [h1, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hint_all : IntegrableOn (fun r ↦ Real.exp (-lam * r) * W r) (Ioi 0) volume :=
        ((hint_exp0 lam hlam_pos).const_mul M_h).mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul hW_cont.aestronglyMeasurable)
          (Eventually.of_forall fun r ↦ by
            rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hW_bound r) (Real.exp_pos _).le)
      have hsplit_oi : (∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * W r) =
          (∫ r in Ioc (0 : ℝ) 1, Real.exp (-lam * r) * W r) +
            ∫ r in Ioi (1 : ℝ), Real.exp (-lam * r) * W r := by
        rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_all.mono_set fun _ h ↦ h.1) (hint_all.mono_set (Ioi_subset_Ioi zero_le_one))]
      have htail1 : |∫ r in Ioi (1 : ℝ), Real.exp (-lam * r) * W r| ≤
          M_h * Real.exp (-lam) / lam := by
        rw [← Real.norm_eq_abs]
        refine LE.le.trans_eq (norm_integral_le_of_norm_le
          (((hint_exp0 lam hlam_pos).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul M_h)
          (Eventually.of_forall fun r ↦ by
            rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hW_bound r) (Real.exp_pos _).le)) ?_
        rw [integral_const_mul,
          ← (measurePreserving_add_right_Ioi 1).integral_comp
            (Homeomorph.addRight 1).measurableEmbedding,
          show (fun v : ℝ ↦ Real.exp (-lam * (v + 1))) =
            fun v ↦ Real.exp (-lam) * Real.exp (-lam * v) by
              ext v; rw [← Real.exp_add]; congr 1; ring,
          integral_const_mul, hval_exp0 lam hlam_pos]; ring
      have hlap_bd : |∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * W r| ≤
          |C| * lam ^ M * Real.exp (-lam) / lam := by
        rw [hW_lap lam hlam_pos, abs_div, abs_of_pos hlam_pos]
        exact div_le_div_of_nonneg_right ((hdec lam hlam).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hlam_pos.le M))
            (Real.exp_pos _).le)) hlam_pos.le
      have h_ioc : |∫ r in Ioc (0 : ℝ) 1, Real.exp (-lam * r) * W r| ≤
          (|C| * lam ^ M + M_h) * Real.exp (-lam) / lam := by
        rw [show (∫ r in Ioc (0 : ℝ) 1, Real.exp (-lam * r) * W r) =
            (∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) * W r) -
              ∫ r in Ioi (1 : ℝ), Real.exp (-lam * r) * W r by linarith [hsplit_oi],
          add_mul, add_div]
        exact (abs_sub _ _).trans (add_le_add hlap_bd htail1)
      rw [hsub_v, abs_mul, abs_of_pos (Real.exp_pos lam)]
      have he1 : Real.exp lam * Real.exp (-lam) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp lam * |∫ r in Ioc (0 : ℝ) 1, Real.exp (-lam * r) * W r|
          ≤ Real.exp lam * ((|C| * lam ^ M + M_h) * Real.exp (-lam) / lam) :=
            mul_le_mul_of_nonneg_left h_ioc (Real.exp_pos lam).le
        _ = (Real.exp lam * Real.exp (-lam)) * ((|C| * lam ^ M + M_h) / lam) := by ring
        _ = (|C| * lam ^ M + M_h) / lam := by rw [he1, one_mul]
        _ ≤ (|C| * lam ^ M + M_h) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one (hΛ₀.trans hlam)
        _ ≤ (|C| + M_h) * lam ^ M := by rw [div_one]; nlinarith
    simpa [W, hx] using eq_zero_of_exp_integral_poly_bound
      (hW_cont.comp (continuous_const.sub continuous_id)).continuousOn hg_poly
      (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hU_zero : ∀ u ∈ Ioo (0 : ℝ) 1,
      ∀ᵐ s ∂(volume.restrict (openBox 0 T)), ρ s < u → h s = 0 := by
    intro u hu
    let U : Set (Fin n → ℝ) := openBox 0 T ∩ {s | ρ s < u}
    have hU_meas : MeasurableSet U :=
      (measurableSet_openBox 0 T).inter (measurableSet_lt hρ_meas measurable_const)
    have hU_int : OrthantLaplaceIntegrableAt (U.indicator h) (fun _ ↦ 1) := by
      have h1 := orthantLaplaceIntegrableAt_indicator_openBox hh (fun _ ↦ zero_le_one)
      rw [orthantLaplaceIntegrableAt_iff] at h1 ⊢
      refine h1.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (((integrable_indicator_iff hU_meas).mpr (hh.mono_set inter_subset_left)).restrict
          |>.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_posOrthant n)] with s _
      rw [norm_mul, norm_mul]
      by_cases hsU : s ∈ U
      · simp [hsU, hsU.1]
      · simp only [hsU, indicator_of_notMem, not_false_eq_true, mul_zero, norm_zero]
        positivity
    have hU_lap : ∀ m : Fin n → ℕ,
        orthantLaplace (U.indicator h) (fun i ↦ (1 : ℝ) + m i) = 0 := fun m ↦ by
      let x₀ : Fin n → ℝ := fun i ↦ 1 + m i
      have hx₀ : x₀ ∈ posOrthant n := mem_posOrthant_iff.mpr fun i ↦ by
        dsimp [x₀]; linarith [Nat.cast_nonneg (α := ℝ) (m i)]
      rw [orthantLaplace_apply,
        show (fun s ↦ Real.exp (- ∑ i, x₀ i * s i) * U.indicator h s) =
          U.indicator (fun s ↦ Real.exp (- ∑ i, x₀ i * s i) * h s) by
            ext s; by_cases hsU : s ∈ U <;> simp [hsU],
        setIntegral_indicator hU_meas,
        inter_eq_self_of_subset_right (inter_subset_left.trans (openBox_subset_posOrthant T)),
        show (∫ s in U, Real.exp (- ∑ i, x₀ i * s i) * h s) =
          ∫ s in openBox 0 T, if ρ s < u then Real.exp (- ∑ i, x₀ i * s i) * h s else 0 by
            have h1 : (∫ s in openBox 0 T,
                U.indicator (fun s ↦ Real.exp (- ∑ i, x₀ i * s i) * h s) s) =
                ∫ s in U, Real.exp (- ∑ i, x₀ i * s i) * h s := by
              rw [setIntegral_indicator hU_meas,
                inter_eq_self_of_subset_right (inter_subset_left : U ⊆ openBox 0 T)]
            rw [← h1]
            refine setIntegral_congr_fun (measurableSet_openBox 0 T) fun s hs ↦ ?_
            by_cases hρs : ρ s < u <;> simp [U, hs, hρs]]
      exact h_slice_zero x₀ hx₀ u hu
    have hae_box := ae_restrict_of_ae_restrict_of_subset (openBox_subset_posOrthant T)
      (ae_eq_zero_of_orthantLaplace_eq_zero_nat hU_int hU_lap)
    filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T), hae_box] with s hs h0 hρs
    have hmU : s ∈ U := ⟨hs, hρs⟩; simpa [hmU] using h0
  have hall : ∀ᵐ s ∂(volume.restrict (openBox 0 T)),
      ∀ k : ℕ, ρ s < 1 - 1 / ((k : ℝ) + 2) → h s = 0 :=
    ae_all_iff.mpr fun k ↦ hU_zero (1 - 1 / ((k : ℝ) + 2))
      ⟨by have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          rw [sub_pos, div_lt_one this]; linarith [Nat.cast_nonneg (α := ℝ) k],
       by have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          exact sub_lt_self 1 hpos⟩
  filter_upwards [hall] with s hs hρ1
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ρ s))
  have h1ρ : 0 < 1 - ρ s := sub_pos.mpr hρ1
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine hs k ?_
  have h1 : 1 < (k : ℝ) * (1 - ρ s) := (div_lt_iff₀ h1ρ).mp hk
  have hlt : 1 / ((k : ℝ) + 2) < 1 - ρ s := by rw [div_lt_iff₀ hk2]; nlinarith
  linarith

lemma ae_eq_zero_of_boxConv_rlKernel_eq_zero_on {n : ℕ} {T : Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ openBox 0 T)
    (hU_down : ∀ t ∈ U, ∀ s ∈ openBox 0 T, (∀ i, s i ≤ t i) → s ∈ U)
    {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    {H : (Fin n → ℝ) → ℝ} (hH : IntegrableOn H (openBox 0 T) volume)
    (hzero : ∀ᵐ t ∂(volume.restrict U), boxConv 0 (multidimRLKernel α) H t = 0) :
    H =ᵐ[volume.restrict U] 0 := by
  have hones_pow : ∀ (m : ℕ) {G : (Fin n → ℝ) → ℝ}, IntegrableOn G (openBox 0 T) volume →
      (∀ᵐ t ∂(volume.restrict U),
        boxConv 0 (boxConvPow0 (multidimRLKernel (onesVec n)) (m + 1)) G t = 0) →
      G =ᵐ[volume.restrict U] 0 := by
    intro m; induction m with
    | zero => exact ae_eq_zero_of_boxConv_onesVec_eq_zero_on hU_open hU_sub hU_down
    | succ m ih =>
      intro G hG hz
      have hK1 := integrableOn_multidimRLKernel (T := T) fun _ ↦ zero_lt_one
      have hKm := integrableOn_boxConvPow0 hK1 (k := m + 1) (by omega)
      have hassoc := ae_restrict_of_ae_restrict_of_subset hU_sub (boxConv_zero_assoc_ae hK1 hKm hG)
      exact ih hG (ae_eq_zero_of_boxConv_onesVec_eq_zero_on hU_open hU_sub hU_down
        (integrableOn_boxConv_zero hKm hG) (by
          filter_upwards [hz, hassoc] with t h1 h2
          have h2' : boxConv 0 (boxConv 0 (multidimRLKernel (onesVec n))
              (boxConvPow0 (multidimRLKernel (onesVec n)) (m + 1))) G t =
              boxConv 0 (multidimRLKernel (onesVec n))
                (boxConv 0 (boxConvPow0 (multidimRLKernel (onesVec n)) (m + 1)) G) t := h2
          rw [← h2']; exact h1))
  let m : ℕ := Finset.univ.sup fun i ↦ ⌈α i⌉₊
  let β : Fin n → ℝ := fun i ↦ (m : ℝ) + 1 - α i
  have hβ : ∀ i, 0 < β i := fun i ↦ by
    have h1 : α i ≤ (⌈α i⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈α i⌉₊ : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun j ↦ ⌈α j⌉₊) (Finset.mem_univ i))
    dsimp [β]; linarith
  have hiter_zero : ∀ t ∈ U,
      boxConv 0 (multidimRLKernel β) (boxConv 0 (multidimRLKernel α) H) t = 0 := by
    intro t htU
    have happ : boxConv 0 (multidimRLKernel β) (boxConv 0 (multidimRLKernel α) H) t =
        ∫ s in openBox 0 t, multidimRLKernel β (t - s) * boxConv 0 (multidimRLKernel α) H s :=
      boxConv_apply (0 : Fin n → ℝ) (multidimRLKernel β) (boxConv 0 (multidimRLKernel α) H) t
    rw [happ]; refine integral_eq_zero_of_ae ?_
    have hsub_t : openBox 0 t ⊆ U := fun s hs ↦
      hU_down t htU s (openBox_subset_of_mem (hU_sub htU) hs) fun i ↦ (mem_openBox_iff.mp hs i).2.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t hzero] with s hs0
    simp only [Pi.zero_apply]; rw [hs0, mul_zero]
  have hassoc := ae_restrict_of_ae_restrict_of_subset hU_sub
    (boxConv_zero_assoc_ae (integrableOn_multidimRLKernel hβ) (integrableOn_multidimRLKernel hα) hH)
  have hker_eq : boxConv 0 (multidimRLKernel β) (multidimRLKernel α)
      =ᵐ[volume.restrict (openBox 0 T)]
      boxConvPow0 (multidimRLKernel (onesVec n)) (m + 1) := by
    filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with t ht
    have ht_pos : ∀ i, 0 < t i := fun i ↦ (mem_openBox_iff.mp ht i).1
    rw [boxConv_zero_multidimRLKernel hβ hα ht_pos,
      boxConvPow0_rlKernel (α := onesVec n) (fun _ ↦ zero_lt_one) (Nat.le_add_left 1 m) ht_pos]
    congr 1; ext i; simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, β]
    push_cast; ring
  refine hones_pow m hH ?_
  filter_upwards [ae_restrict_mem hU_open.measurableSet, hassoc] with t htU hass_t
  have hass_t' : boxConv 0 (boxConv 0 (multidimRLKernel β) (multidimRLKernel α)) H t =
      boxConv 0 (multidimRLKernel β) (boxConv 0 (multidimRLKernel α) H) t := hass_t
  rw [← boxConv_zero_congr_ae_openBox hker_eq EventuallyEq.rfl (hU_sub htU), hass_t']
  exact hiter_zero t htU

end Papers.arxiv_2604_00714
