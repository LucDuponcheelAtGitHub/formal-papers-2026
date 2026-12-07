module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Upadhyay, Siddhartha Ganguly,
   Debasish Chatterjee, "Exact Solutions to a Class of Constrained Optimal Control Problems via
   Lossless Convexification for Digital Control", arXiv:2607.12109v1,
   https://arxiv.org/abs/2607.12109, DOI: https://doi.org/10.1016/j.automatica.2026.113169.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12109.CSIPFormulation
public import Papers.arxiv_2607_12109.ProblemSetup

import PaperLib.Optimization.Control.LosslessConvexification
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Repaired Theorem 2.2: Lossless Convexification Recovery

Formalizes the repaired lossless convexification theorems corresponding to `Problem_Setup.tex`
(`arXiv:2607.12109v1`, Theorem 2.2):

1. **Friend-subspace generalization**: `lossless_convexification_of_friend`,
   `isOptimalControl_paramControlFun_of_friend`, and proper-subspace nonzero-`C` witness
   `mainResults_lossless_friend_witness_fin_two`, covering arbitrary linear state subspaces
   `P.stateSubspace` containing `reachableSubmoduleEuclidean P.A (P.B * G)`, arbitrary `P.C`
   under `P.C * G = 0` or strict interior polyhedral slack `C u*(t₀) < d`, `P.rF = 0`, and
   nontrivial terminal cost gradient `cF.linear` on the friend subspace.
2. **Controllable specialization**: `lossless_convexification_of_controllable`,
   `isOptimalControl_paramControlFun_of_isRelaxedOptimal`, and `Fin 2` witness
   `mainResults_lossless_witness_fin_two`.
3. **Pontryagin transversality bridge**: `lossless_convexification_of_pontryagin_transversality`
   handling arbitrary terminal constraints `P.rF` (including fixed-endpoint `rF = id` with
   `cF = 0`) under `P.stateSubspace = ⊤`, `P.C = 0`, `P.kappa = norm`, controllability, and
   explicit pointwise minimization `hmin` of the Pontryagin control Hamiltonian
   `⟪Bᵀ exp((T - t) • Aᵀ) η, u⟫ + p₀ * P.c s` along a nontrivial adjoint `η ≠ 0`, together with
   nonlinear-cost fixed-endpoint witness `mainResults_lossless_pontryagin_witness_fin_two`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_12109

/-! ### 1. Repaired Theorem 1: Lossless Convexification -/

section LosslessConvexification

private lemma linearMap_apply_eq_dotProduct {dx : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) →ₗ[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin dx)) :
    f y = (fun i : Fin dx ↦ f (EuclideanSpace.single i 1)) ⬝ᵥ y.ofLp := by
  have hy : y = ∑ i : Fin dx, y.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    apply (WithLp.equiv 2 (Fin dx → ℝ)).injective
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma exp_add_mul_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp (t • A) = NormedSpace.exp ((s + t) • A) := by
  rw [add_smul]
  exact (Matrix.exp_add_of_commute (s • A) (t • A)
    (((Commute.refl A).smul_left s).smul_right t)).symm

private lemma dotProduct_exp_mulVec_B {dx du : ℕ} (A : Matrix (Fin dx) (Fin dx) ℝ)
    (B : Matrix (Fin dx) (Fin du) ℝ) (q : Fin dx → ℝ) (T s : ℝ) (v : Fin du → ℝ) :
    q ⬝ᵥ (NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ v)) =
      (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ (NormedSpace.exp (T • Aᵀ) *ᵥ q))) ⬝ᵥ v := by
  have hexp_t : (NormedSpace.exp ((T - s) • A))ᵀ = NormedSpace.exp ((T - s) • Aᵀ) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  have hexp_split : NormedSpace.exp ((T - s) • Aᵀ) *ᵥ q =
      NormedSpace.exp ((-s) • Aᵀ) *ᵥ (NormedSpace.exp (T • Aᵀ) *ᵥ q) := by
    rw [show T - s = -s + T by ring, ← exp_add_mul_exp Aᵀ (-s) T, Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hexp_t, hexp_split,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma integral_Icc_indicator_eq_intervalIntegral {a b T : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (f : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..T, (Icc a b).indicator f s = ∫ s in a..b, f s := by
  have hT : 0 ≤ T := (ha.le.trans hab).trans hb
  have hsub : Ioc (0 : ℝ) T ∩ Icc a b = Icc a b := by
    ext s; simp only [mem_inter_iff, mem_Ioc, mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ha.trans_le h.1, h.2.trans hb⟩, h⟩⟩
  rw [intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Icc,
    hsub, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]

private lemma continuous_exp_smul_local {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma continuous_matrix_mulVec_pair {p q : ℕ} :
    Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ z.1 *ᵥ z.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ ∑ j : Fin q, z.1 i j * z.2 j
  fun_prop

private lemma pow_mulVec_mem_reachableSubmodule {dx du : ℕ}
    (A : Matrix (Fin dx) (Fin dx) ℝ) (B : Matrix (Fin dx) (Fin du) ℝ)
    {z : Fin dx → ℝ} (hz : z ∈ Matrix.reachableSubmodule A B) :
    ∀ k : ℕ, (A ^ k) *ᵥ z ∈ Matrix.reachableSubmodule A B
  | 0 => by simpa using hz
  | k + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact Matrix.map_mulVecLin_reachableSubmodule_le A B
      ⟨(A ^ k) *ᵥ z, pow_mulVec_mem_reachableSubmodule A B hz k, rfl⟩

private lemma exp_smul_mulVec_mem_reachableSubmodule {dx du : ℕ}
    (A : Matrix (Fin dx) (Fin dx) ℝ) (B : Matrix (Fin dx) (Fin du) ℝ)
    (c : ℝ) {z : Fin dx → ℝ} (hz : z ∈ Matrix.reachableSubmodule A B) :
    NormedSpace.exp (c • A) *ᵥ z ∈ Matrix.reachableSubmodule A B := by
  let R := Matrix.reachableSubmodule A B
  have hR_closed : IsClosed (R : Set (Fin dx → ℝ)) := Submodule.isClosed_of_finiteDimensional R
  let L_z : Matrix (Fin dx) (Fin dx) ℝ →L[ℝ] (Fin dx → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ z
        map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
        map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ _ }
  have hhasSum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((c • A) ^ k))
      (NormedSpace.exp (c • A)) := by
    have hs := (NormedSpace.expSeries_summable (𝕂 := ℝ) (c • A)).hasSum
    simp_rw [NormedSpace.expSeries_apply_eq] at hs
    have htsum : (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • ((c • A) ^ k)) =
        NormedSpace.exp (c • A) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
    rwa [htsum] at hs
  have htend : Tendsto
      (fun N : ℕ ↦ L_z (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • ((c • A) ^ k)))
      atTop (𝓝 (L_z (NormedSpace.exp (c • A)))) :=
    L_z.continuous.continuousAt.tendsto.comp hhasSum.tendsto_sum_nat
  refine hR_closed.mem_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  rw [map_sum]
  refine Submodule.sum_mem R fun k _ ↦ ?_
  change (((k.factorial : ℝ)⁻¹) • ((c • A) ^ k)) *ᵥ z ∈ R
  rw [Matrix.smul_mulVec, smul_pow, Matrix.smul_mulVec]
  exact R.smul_mem _ (R.smul_mem _ (pow_mulVec_mem_reachableSubmodule A B hz k))

private lemma integral_mem_euclideanSubmodule {dx : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin dx)))
    {f : ℝ → Fin dx → ℝ} {a b : ℝ} (hf_int : IntervalIntegrable f volume a b)
    (hf_mem : ∀ s, WithLp.toLp 2 (f s) ∈ S) :
    WithLp.toLp 2 (∫ s in a..b, f s) ∈ S := by
  let e : (Fin dx → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin dx) :=
    (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toContinuousLinearMap
  have hcomm : WithLp.toLp 2 (∫ s in a..b, f s) = ∫ s in a..b, WithLp.toLp 2 (f s) :=
    (e.intervalIntegral_comp_comm hf_int).symm
  rw [hcomm]
  have hf_int' : IntervalIntegrable (fun s ↦ WithLp.toLp 2 (f s)) volume a b :=
    ⟨e.integrable_comp hf_int.1, e.integrable_comp hf_int.2⟩
  have hproj_int : S.starProjection (∫ s in a..b, WithLp.toLp 2 (f s)) =
      ∫ s in a..b, S.starProjection (WithLp.toLp 2 (f s)) :=
    (S.starProjection.intervalIntegral_comp_comm hf_int').symm
  have hcongr : ∫ s in a..b, S.starProjection (WithLp.toLp 2 (f s)) =
      ∫ s in a..b, WithLp.toLp 2 (f s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact Submodule.starProjection_eq_self_iff.mpr (hf_mem s)
  rw [hcongr] at hproj_int
  rw [← hproj_int]
  exact Submodule.starProjection_apply_mem S _

private lemma dotProduct_weightedControllabilityGramian_pos_of_nontrivial
    {dx du : ℕ} {A : Matrix (Fin dx) (Fin dx) ℝ} {B : Matrix (Fin dx) (Fin du) ℝ}
    {S : ℝ → ℝ} {a b T : ℝ} (hab : a < b) (hS : ContinuousOn S (Icc a b))
    (hS_nonneg : ∀ s ∈ Icc a b, 0 ≤ S s) (hS_pos : ∃ s₀ ∈ Ioo a b, 0 < S s₀)
    {q : Fin dx → ℝ} (hq_nontriv : ∃ z ∈ Matrix.reachableSubmodule A B, q ⬝ᵥ z ≠ 0) :
    let ξ : Fin dx → ℝ := NormedSpace.exp (T • Aᵀ) *ᵥ q
    0 < ξ ⬝ᵥ (Matrix.weightedControllabilityGramian A B S a b *ᵥ ξ) := by
  intro ξ
  have hpsd := Matrix.posSemidef_weightedControllabilityGramian A B hab.le hS hS_nonneg
  have hnonneg : 0 ≤ ξ ⬝ᵥ (Matrix.weightedControllabilityGramian A B S a b *ᵥ ξ) :=
    hpsd.dotProduct_mulVec_nonneg ξ
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hint_zero :
      ∫ s in a..b,
        S s * ((Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ))) = 0 := by
    rw [← Matrix.dotProduct_weightedControllabilityGramian_mulVec A B hab.le hS ξ]
    exact hzero.symm
  let g : ℝ → ℝ := fun s ↦
    S s * ((Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ)) ⬝ᵥ
      (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ)))
  have hv_cont : Continuous fun s : ℝ ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ) :=
    continuous_matrix_mulVec_pair.comp (continuous_const.prodMk
      (continuous_matrix_mulVec_pair.comp (((continuous_exp_smul_local Aᵀ).comp
        continuous_neg).prodMk continuous_const)))
  have hnorm_cont : Continuous fun s : ℝ ↦
      (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ)) := by
    change Continuous fun s : ℝ ↦
      ∑ j : Fin du, (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ)) j *
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ)) j
    fun_prop
  have hg_cont : ContinuousOn g (Icc a b) := hS.mul hnorm_cont.continuousOn
  have hg_nonneg : ∀ s ∈ Icc a b, 0 ≤ g s := fun s hs ↦
    mul_nonneg (hS_nonneg s hs) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab.le
  have hg_eq_zero : ∀ s ∈ Ioo a b, g s = 0 := by
    intro s hs
    by_contra hne
    have hpos : 0 < g s := lt_of_le_of_ne (hg_nonneg s (Ioo_subset_Icc_self hs)) (Ne.symm hne)
    have hcontAt : ContinuousAt g s := hg_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hev : ∀ᶠ r in 𝓝 s, 0 < g r ∧ r ∈ Ioo a b :=
      (hcontAt.eventually (Ioi_mem_nhds hpos)).and (Ioo_mem_nhds hs.1 hs.2)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    have hsub : Ioo (s - δ) (s + δ) ⊆ Function.support g ∩ Ioc a b := by
      intro r hr
      have hdist : dist r s < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨hgr, hrIoo⟩ := hδ hdist
      exact ⟨Function.mem_support.mpr hgr.ne', Ioo_subset_Ioc_self hrIoo⟩
    have h0ae : 0 ≤ᵐ[volume.restrict (uIoc a b)] g := by
      rw [Filter.EventuallyLE, uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun r hr ↦ hg_nonneg r (Ioc_subset_Icc_self hr)
    have hmeas_pos : 0 < volume (Function.support g ∩ Ioc a b) := by
      have hIoo_pos : 0 < volume (Ioo (s - δ) (s + δ)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      exact hIoo_pos.trans_le (measure_mono hsub)
    have hpos_int : 0 < ∫ r in a..b, g r :=
      (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0ae hg_int).mpr ⟨hab, hmeas_pos⟩
    linarith
  obtain ⟨s₀, hs₀, hSs₀⟩ := hS_pos
  have hScontAt : ContinuousAt S s₀ := hS.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)
  have hevS : ∀ᶠ s in 𝓝 s₀, 0 < S s ∧ s ∈ Ioo a b :=
    (hScontAt.eventually (Ioi_mem_nhds hSs₀)).and (Ioo_mem_nhds hs₀.1 hs₀.2)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hevS
  have hbase : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
      Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ) = 0 := by
    intro s hs
    have hdist : dist s s₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hSs, hsIoo⟩ := hδ hdist
    have hgs : g s = 0 := hg_eq_zero s hsIoo
    have hdot : (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ)) = 0 :=
      (mul_eq_zero.mp hgs).resolve_left hSs.ne'
    exact dotProduct_self_eq_zero.mp hdot
  have hiter : ∀ k : ℕ, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
      (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ) = 0 := by
    intro k
    induction k with
    | zero => intro s hs; simpa using hbase s hs
    | succ k ih =>
      intro s hs
      have hderiv0 : HasDerivAt
          (fun r : ℝ ↦ (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((-r) • Aᵀ) *ᵥ ξ)) 0 s := by
        refine (hasDerivAt_const s (0 : Fin du → ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact ih r hr
      have hderiv1 : HasDerivAt
          (fun r : ℝ ↦ (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((-r) • Aᵀ) *ᵥ ξ))
          (-((Bᵀ * Aᵀ ^ (k + 1)) *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ ξ))) s := by
        have hexp := (Matrix.hasDerivAt_exp_smul_mulVec Aᵀ ξ (-s)).scomp s (hasDerivAt_neg s)
        have hlin := (Bᵀ * Aᵀ ^ k).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          s hexp
        refine hlin.congr_deriv ?_
        change (Bᵀ * Aᵀ ^ k) *ᵥ ((-1 : ℝ) • ((Aᵀ * NormedSpace.exp ((-s) • Aᵀ)) *ᵥ ξ)) = _
        simp only [neg_one_smul, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Aᵀ ^ k), ← pow_succ]
      exact neg_eq_zero.mp (hderiv1.unique hderiv0)
  have hs₀_mem : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  let y : Fin dx → ℝ := NormedSpace.exp ((-s₀) • Aᵀ) *ᵥ ξ
  have hy_ann : ∀ z ∈ Matrix.reachableSubmodule A B, y ⬝ᵥ z = 0 := by
    intro z hz
    have hmem : z ∈ ⨆ k : ℕ, LinearMap.range ((A ^ k * B).mulVecLin) := hz
    have hker : ∀ k : ℕ, ∀ w : Fin du → ℝ, y ⬝ᵥ ((A ^ k * B) *ᵥ w) = 0 := fun k w ↦ by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
        Matrix.transpose_pow, hiter k s₀ hs₀_mem, zero_dotProduct]
    have hle : Matrix.reachableSubmodule A B ≤
        LinearMap.ker (LinearMap.mk₂ ℝ (fun u v : Fin dx → ℝ ↦ u ⬝ᵥ v)
          (fun _ _ _ ↦ add_dotProduct _ _ _)
          (fun _ _ _ ↦ smul_dotProduct _ _ _)
          (fun _ _ _ ↦ dotProduct_add _ _ _)
          (fun _ _ _ ↦ dotProduct_smul _ _ _) y) := by
      refine iSup_le fun k ↦ ?_
      rintro _ ⟨w, rfl⟩
      exact hker k w
    exact hle hz
  obtain ⟨z, hz_mem, hqz_ne⟩ := hq_nontriv
  apply hqz_ne
  have hq_eq : q = NormedSpace.exp ((s₀ - T) • Aᵀ) *ᵥ y := by
    dsimp [y, ξ]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, exp_add_mul_exp, exp_add_mul_exp]
    rw [show s₀ - T + -s₀ + T = 0 by ring, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  have htrans : (NormedSpace.exp ((s₀ - T) • Aᵀ))ᵀ = NormedSpace.exp ((s₀ - T) • A) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_transpose]
  calc
    q ⬝ᵥ z = (NormedSpace.exp ((s₀ - T) • Aᵀ) *ᵥ y) ⬝ᵥ z := by rw [hq_eq]
    _ = y ⬝ᵥ (NormedSpace.exp ((s₀ - T) • A) *ᵥ z) := by
      rw [dotProduct_comm _ z, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htrans,
        dotProduct_comm]
    _ = 0 := hy_ann _ (exp_smul_mulVec_mem_reachableSubmodule A B (s₀ - T) hz_mem)

private lemma cF_sub_eq_neg_mul_gramian_friend {dx du dr m : ℕ}
    {P : AnnularLinearOCP dx du dr m} (hT : 0 < P.T) (G : Matrix (Fin du) (Fin du) ℝ)
    (x0 : EuclideanSpace ℝ (Fin dx)) {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    (hu_pc : IsPiecewiseContinuousOn u_star 0 P.T) {a b η : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ P.T) {S : ℝ → ℝ} (hS_cont : Continuous S) :
    let q : Fin dx → ℝ := fun i ↦ P.cF.linear (EuclideanSpace.single i 1)
    let ξ : Fin dx → ℝ := NormedSpace.exp (P.T • P.Aᵀ) *ᵥ q
    let w_dir : ℝ → EuclideanSpace ℝ (Fin du) := fun s ↦
      WithLp.toLp 2 (S s • (G *ᵥ ((P.B * G)ᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ))))
    let δu : ℝ → EuclideanSpace ℝ (Fin du) := (Icc a b).indicator fun s ↦ (-η) • w_dir s
    Continuous w_dir ∧ IsPiecewiseContinuousOn δu 0 P.T ∧
      (∀ t ∈ Icc 0 P.T,
        P.stateTrajectory x0 (fun s ↦ u_star s + δu s) t - P.stateTrajectory x0 u_star t ∈
          Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
            (Matrix.reachableSubmodule P.A (P.B * G))) ∧
      P.cF (P.stateTrajectory x0 (fun s ↦ u_star s + δu s) P.T) -
        P.cF (P.stateTrajectory x0 u_star P.T) =
      (-η) * (ξ ⬝ᵥ (Matrix.weightedControllabilityGramian P.A (P.B * G) S a b *ᵥ ξ)) := by
  intro q ξ w_dir δu
  let v_dir : ℝ → Fin du → ℝ := fun s ↦
    S s • ((P.B * G)ᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ))
  have hv_cont : Continuous v_dir :=
    hS_cont.smul (continuous_matrix_mulVec_pair.comp (continuous_const.prodMk
      (continuous_matrix_mulVec_pair.comp (((continuous_exp_smul_local P.Aᵀ).comp
        continuous_neg).prodMk continuous_const))))
  have hw_cont : Continuous w_dir := by
    have hw_fn : w_dir = fun s ↦ WithLp.toLp 2 (G *ᵥ v_dir s) := by
      ext s i
      simp [w_dir, v_dir, Matrix.mulVec_smul]
    rw [hw_fn]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin du ↦ ℝ)).comp
      (continuous_matrix_mulVec_pair.comp ((continuous_const (y := G)).prodMk hv_cont))
  have hδu_pc : IsPiecewiseContinuousOn δu 0 P.T := by
    have hcont_w : ContinuousOn (fun s ↦ (-η) • w_dir s) (Icc a b) :=
      (hw_cont.const_smul (-η)).continuousOn
    simpa only [zero_add] using
      (isPiecewiseContinuousOn_const (0 : EuclideanSpace ℝ (Fin du)) 0 P.T).add_indicator hcont_w
  have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((P.T - s) • P.A) :=
    (continuous_exp_smul_local P.A).comp (continuous_const.sub continuous_id)
  have hB_cont : Continuous fun s : ℝ ↦ P.B *ᵥ ((-η) • (w_dir s).ofLp) :=
    continuous_matrix_mulVec_pair.comp (continuous_const.prodMk
      ((continuous_const (y := -η)).smul
        ((PiLp.continuous_ofLp 2 (fun _ : Fin du ↦ ℝ)).comp hw_cont)))
  have h_subspace : ∀ t ∈ Icc 0 P.T,
      P.stateTrajectory x0 (fun s ↦ u_star s + δu s) t - P.stateTrajectory x0 u_star t ∈
        Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
          (Matrix.reachableSubmodule P.A (P.B * G)) := by
    intro t ht
    have hdiff := P.stateTrajectory_add_sub_eq x0 hT.le hu_pc hδu_pc t ht
    let Ft : ℝ → Fin dx → ℝ := fun s ↦ NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp)
    have hFt_ind : Ft = (Icc a b).indicator fun s ↦
        NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ ((-η) • (w_dir s).ofLp)) := by
      ext s i; by_cases hs : s ∈ Icc a b <;> simp [Ft, δu, hs, WithLp.ofLp_smul]
    have hexpt_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • P.A) :=
      (continuous_exp_smul_local P.A).comp (continuous_const.sub continuous_id)
    have hFt_int : IntervalIntegrable Ft volume 0 t := by
      rw [hFt_ind, intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact ((continuous_matrix_mulVec_pair.comp
        (hexpt_cont.prodMk hB_cont)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).indicator measurableSet_Icc
    have hFt_mem : ∀ s, WithLp.toLp 2 (Ft s) ∈
        Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
          (Matrix.reachableSubmodule P.A (P.B * G)) := fun s ↦ by
      refine ⟨Ft s, ?_, rfl⟩
      by_cases hs : s ∈ Icc a b
      · have hδu_s : (δu s).ofLp = G *ᵥ ((-η) • v_dir s) := by
          simp only [δu, indicator_of_mem hs, w_dir, v_dir, WithLp.ofLp_smul,
            Matrix.mulVec_smul]
        change NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp) ∈
          Matrix.reachableSubmodule P.A (P.B * G)
        rw [hδu_s, Matrix.mulVec_mulVec _ P.B G]
        exact exp_smul_mulVec_mem_reachableSubmodule P.A (P.B * G) (t - s)
          (Matrix.mulVec_mem_reachableSubmodule P.A (P.B * G) _)
      · have hδu_s : (δu s).ofLp = 0 := by simp [δu, hs]
        change NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp) ∈
          Matrix.reachableSubmodule P.A (P.B * G)
        rw [hδu_s, Matrix.mulVec_zero, Matrix.mulVec_zero]
        exact Submodule.zero_mem _
    have hint_mem := integral_mem_euclideanSubmodule
      (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
        (Matrix.reachableSubmodule P.A (P.B * G))) hFt_int hFt_mem
    have h_eq_toLp :
        P.stateTrajectory x0 (fun s ↦ u_star s + δu s) t - P.stateTrajectory x0 u_star t =
          WithLp.toLp 2 (∫ s in (0 : ℝ)..t, Ft s) := by
      apply (WithLp.equiv 2 (Fin dx → ℝ)).injective
      exact hdiff
    rw [h_eq_toLp]
    exact hint_mem
  refine ⟨hw_cont, hδu_pc, h_subspace, ?_⟩
  have hsub := P.stateTrajectory_add_sub_eq x0 hT.le hu_pc hδu_pc P.T (right_mem_Icc.mpr hT.le)
  let F : ℝ → Fin dx → ℝ := fun s ↦ NormedSpace.exp ((P.T - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp)
  have hF_ind : F = (Icc a b).indicator fun s ↦
      NormedSpace.exp ((P.T - s) • P.A) *ᵥ (P.B *ᵥ ((-η) • (w_dir s).ofLp)) := by
    ext s i; by_cases hs : s ∈ Icc a b <;> simp [F, δu, hs, WithLp.ofLp_smul]
  have hF_int : IntervalIntegrable F volume 0 P.T := by
    rw [hF_ind, intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact ((continuous_matrix_mulVec_pair.comp
      (hexp_cont.prodMk hB_cont)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).indicator measurableSet_Icc
  let L_q : (Fin dx → ℝ) →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ q ⬝ᵥ y, map_add' := fun _ _ ↦ dotProduct_add _ _ _,
      map_smul' := fun _ _ ↦ dotProduct_smul _ _ _ })
  have hcF_diff : P.cF (P.stateTrajectory x0 (fun s ↦ u_star s + δu s) P.T) -
      P.cF (P.stateTrajectory x0 u_star P.T) =
      q ⬝ᵥ (P.stateTrajectory x0 (fun s ↦ u_star s + δu s) P.T -
        P.stateTrajectory x0 u_star P.T).ofLp := by
    rw [← vsub_eq_sub, ← vsub_eq_sub, ← P.cF.linear_apply_vsub, vsub_eq_sub,
      linearMap_apply_eq_dotProduct]
  have h_integrand : (fun s ↦ q ⬝ᵥ F s) = (Icc a b).indicator fun s ↦
      (-η) * (S s * (((P.B * G)ᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ)) ⬝ᵥ
        ((P.B * G)ᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ)))) := by
    ext s; by_cases hs : s ∈ Icc a b
    · have hδu_s : (δu s).ofLp = G *ᵥ ((-η * S s) •
          ((P.B * G)ᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ))) := by
        simp only [δu, indicator_of_mem hs, w_dir, WithLp.ofLp_smul,
          Matrix.mulVec_smul, smul_smul]
      change q ⬝ᵥ (NormedSpace.exp ((P.T - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp)) = _
      rw [hδu_s, Matrix.mulVec_mulVec _ P.B G]
      simp only [indicator_of_mem hs, dotProduct_exp_mulVec_B, dotProduct_smul, smul_eq_mul]
      ring
    · simp [F, δu, hs]
  rw [hcF_diff, hsub]; change L_q (∫ s in (0 : ℝ)..P.T, F s) = _
  rw [← L_q.intervalIntegral_comp_comm hF_int]; change (∫ s in (0 : ℝ)..P.T, q ⬝ᵥ F s) = _
  rw [h_integrand, integral_Icc_indicator_eq_intervalIntegral ha hab hb,
    intervalIntegral.integral_const_mul,
    Matrix.dotProduct_weightedControllabilityGramian_mulVec P.A (P.B * G) hab
      hS_cont.continuousOn ξ]

/-- **Repaired Theorem 2.2 (Friend-Subspace Generalization, `Problem_Setup.tex`):**
for an arbitrary linear state subspace `P.stateSubspace` containing the controllable friend
subspace `R = reachableSubmoduleEuclidean P.A (P.B * G)`, trivial terminal equality `P.rF = 0`,
nontrivial terminal cost gradient on `R` (`∃ x ∈ R, P.cF.linear x ≠ 0`), and either
output-nulling precompensator `P.C * G = 0` or strict polyhedral slack at `t₀`
(`∀ j, (P.C *ᵥ (u_star t₀).ofLp) j < P.d j`), every relaxed-optimal pair `(u_star, s_star)`
saturates `P.kappa (u_star t₀) = s_star t₀` at each interior joint continuity point
`t₀ ∈ Ioo 0 P.T`. -/
theorem lossless_convexification_of_friend
    {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (G : Matrix (Fin du) (Fin du) ℝ)
    (hsub : Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * G)) ≤ P.stateSubspace)
    (hrF : P.rF = 0)
    (hcF_nontriv : ∃ x ∈ Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * G)), P.cF.linear x ≠ 0)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} (hopt : P.IsRelaxedOptimal x0 u_star s_star)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 P.T)
    (hu_cont : ContinuousAt u_star t₀) (hs_cont : ContinuousAt s_star t₀)
    (hCG : P.C * G = 0 ∨ ∀ j : Fin m, (P.C *ᵥ (u_star t₀).ofLp) j < P.d j) :
    P.kappa (u_star t₀) = s_star t₀ := by
  by_contra h_ne
  have hfeas := hopt.1
  rw [AnnularLinearOCP.isRelaxedFeasible_iff] at hfeas
  have hle_t₀ : P.kappa (u_star t₀) ≤ s_star t₀ :=
    (hfeas.2.2.2.2 t₀ (Ioo_subset_Icc_self ht₀)).2.2
  have hgap_pos : 0 < s_star t₀ - P.kappa (u_star t₀) := sub_pos.mpr (lt_of_le_of_ne hle_t₀ h_ne)
  let gap : ℝ := s_star t₀ - P.kappa (u_star t₀)
  have hnhds_gap : (fun t ↦ s_star t - P.kappa (u_star t)) ⁻¹' Ioi (gap / 2) ∩ Ioo 0 P.T ∈ 𝓝 t₀ :=
    Filter.inter_mem
      ((hs_cont.sub (hP.continuous_kappa.continuousAt.comp hu_cont)).preimage_mem_nhds
        (Ioi_mem_nhds (half_lt_self hgap_pos)))
      (isOpen_Ioo.mem_nhds ht₀)
  have hnhds : ∃ εC > 0, ∃ r > 0, ∀ t ∈ Metric.ball t₀ r,
      gap / 2 < s_star t - P.kappa (u_star t) ∧ t ∈ Ioo 0 P.T ∧
        (P.C * G = 0 ∨ ∀ j : Fin m, (P.C *ᵥ (u_star t).ofLp) j ≤ P.d j - εC) := by
    rcases hCG with hCG0 | hC_strict
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds_gap
      exact ⟨1, zero_lt_one, r, hr_pos, fun t ht ↦
        ⟨(hr_sub ht).1, (hr_sub ht).2, Or.inl hCG0⟩⟩
    · have hm_pos : 0 < m := hP.dims_pos.2.2.2
      have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      let epsC : ℝ := (Finset.univ.inf' Finset.univ_nonempty
        fun j : Fin m ↦ P.d j - (P.C *ᵥ (u_star t₀).ofLp) j) / 2
      have hepsC_pos : 0 < epsC := by
        dsimp [epsC]
        refine half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ ?_)
        exact sub_pos.mpr (hC_strict j)
      have hC_cont : ContinuousAt (fun t ↦ P.C *ᵥ (u_star t).ofLp) t₀ := by
        have hlin : Continuous fun u : EuclideanSpace ℝ (Fin du) ↦ P.C *ᵥ u.ofLp := by
          refine continuous_pi fun j ↦ ?_
          change Continuous fun u : EuclideanSpace ℝ (Fin du) ↦ ∑ i : Fin du, P.C j i * u.ofLp i
          fun_prop
        exact hlin.continuousAt.comp hu_cont
      have hC_ev : ∀ᶠ t in 𝓝 t₀, ∀ j : Fin m, (P.C *ᵥ (u_star t).ofLp) j ≤ P.d j - epsC := by
        rw [Filter.eventually_all]
        intro j
        have hlt_j : (P.C *ᵥ (u_star t₀).ofLp) j < P.d j - epsC := by
          have hinf : 2 * epsC ≤ P.d j - (P.C *ᵥ (u_star t₀).ofLp) j := by
            dsimp [epsC]
            rw [mul_div_cancel₀ _ two_ne_zero]
            exact Finset.inf'_le (fun k : Fin m ↦ P.d k - (P.C *ᵥ (u_star t₀).ofLp) k)
              (Finset.mem_univ j)
          linarith
        exact (((continuous_apply j).continuousAt.comp hC_cont).eventually
          (Iio_mem_nhds hlt_j)).mono fun _ h ↦ le_of_lt h
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds_gap hC_ev)
      exact ⟨epsC, hepsC_pos, r, hr_pos, fun t ht ↦
        ⟨(hr_sub ht).1.1, (hr_sub ht).1.2, Or.inr (hr_sub ht).2⟩⟩
  obtain ⟨εC, hεC_pos, r, hr_pos, hr_sub⟩ := hnhds
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_sub : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      gap / 2 < s_star t - P.kappa (u_star t) ∧ t ∈ Ioo 0 P.T ∧
        (P.C * G = 0 ∨ ∀ j : Fin m, (P.C *ᵥ (u_star t).ofLp) j ≤ P.d j - εC) :=
    fun t ht ↦ hr_sub t <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδ_eq : δ = r / 2 := rfl
      exact ⟨by linarith [ht.1, hδ_eq], by linarith [ht.2, hδ_eq]⟩
  have ha_pos : 0 < t₀ - δ := (hIcc_sub (t₀ - δ) ⟨le_rfl, by linarith⟩).2.1.1
  have hb_lt : t₀ + δ < P.T := (hIcc_sub (t₀ + δ) ⟨by linarith, le_rfl⟩).2.1.2
  have hab_lt : t₀ - δ < t₀ + δ := by linarith
  let q : Fin dx → ℝ := fun i ↦ P.cF.linear (EuclideanSpace.single i 1)
  have hq_nontriv : ∃ z ∈ Matrix.reachableSubmodule P.A (P.B * G), q ⬝ᵥ z ≠ 0 := by
    obtain ⟨x, hxR, hxne⟩ := hcF_nontriv
    obtain ⟨z, hzR, rfl⟩ := hxR
    refine ⟨z, hzR, ?_⟩
    rwa [← linearMap_apply_eq_dotProduct]
  let ξ : Fin dx → ℝ := NormedSpace.exp (P.T • P.Aᵀ) *ᵥ q
  let S : ℝ → ℝ := fun s ↦ max 0 (1 - |s - t₀| / δ)
  have hS_cont : Continuous S := continuous_const.max
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ))
  have hquad_pos : 0 < ξ ⬝ᵥ
      (Matrix.weightedControllabilityGramian P.A (P.B * G) S (t₀ - δ) (t₀ + δ) *ᵥ ξ) :=
    dotProduct_weightedControllabilityGramian_pos_of_nontrivial hab_lt hS_cont.continuousOn
      (fun s _ ↦ le_max_left 0 _)
      ⟨t₀, ⟨by linarith, by linarith⟩, by
        simp only [S, sub_self, abs_zero, zero_div, sub_zero]
        exact lt_of_lt_of_le zero_lt_one (le_max_right 0 1)⟩
      hq_nontriv
  let w_dir : ℝ → EuclideanSpace ℝ (Fin du) := fun s ↦
    WithLp.toLp 2 (S s • (G *ᵥ ((P.B * G)ᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ))))
  have hw_cont : Continuous w_dir :=
    (cF_sub_eq_neg_mul_gramian_friend (P := P) hP.T_pos G x0 hfeas.1 ha_pos hab_lt.le
      hb_lt.le hS_cont (η := 0)).1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw_cont.continuousOn (s := Icc (t₀ - δ) (t₀ + δ)))
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hCw_cont : Continuous fun s ↦ P.C *ᵥ (w_dir s).ofLp :=
    continuous_matrix_mulVec_pair.comp (continuous_const.prodMk
      ((PiLp.continuous_ofLp 2 (fun _ : Fin du ↦ ℝ)).comp hw_cont))
  obtain ⟨MC, hMC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hCw_cont.continuousOn (s := Icc (t₀ - δ) (t₀ + δ)))
  let MC₀ : ℝ := max MC 0
  have hMC₀_nonneg : 0 ≤ MC₀ := le_max_right MC 0
  obtain ⟨L_lip, hLip⟩ := hP.2.2.2.1
  let η : ℝ := min ((gap / 2) / ((L_lip : ℝ) * M₀ + 1)) (εC / (MC₀ + 1))
  have hη_pos : 0 < η := lt_min (div_pos (half_pos hgap_pos) (by positivity))
    (div_pos hεC_pos (by positivity))
  let δu : ℝ → EuclideanSpace ℝ (Fin du) :=
    (Icc (t₀ - δ) (t₀ + δ)).indicator fun s ↦ (-η) • w_dir s
  obtain ⟨_, hδu_pc, h_subspace, hcF_val⟩ :=
    cF_sub_eq_neg_mul_gramian_friend (P := P) hP.T_pos G x0 hfeas.1 ha_pos hab_lt.le
      hb_lt.le hS_cont (η := η)
  have hfeas_new : P.IsRelaxedFeasible x0 (fun s ↦ u_star s + δu s) s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff]
    refine ⟨hfeas.1.add hδu_pc, hfeas.2.1, by rw [hrF]; rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hdiff_mem := hsub (h_subspace t ht)
      have h_eq : P.stateTrajectory x0 (fun s ↦ u_star s + δu s) t =
          (P.stateTrajectory x0 (fun s ↦ u_star s + δu s) t - P.stateTrajectory x0 u_star t) +
            P.stateTrajectory x0 u_star t := by abel
      rw [h_eq]
      exact P.stateSubspace.add_mem hdiff_mem (hfeas.2.2.2.1 t ht)
    · refine ⟨(hfeas.2.2.2.2 t ht).1, fun j ↦ ?_, ?_⟩
      · by_cases ht_mem : t ∈ Icc (t₀ - δ) (t₀ + δ)
        · rcases (hIcc_sub t ht_mem).2.2 with hCG0 | hC_margin
          · have hCδu : (P.C *ᵥ (δu t).ofLp) j = 0 := by
              have hδu_t : (δu t).ofLp = G *ᵥ ((-η * S t) •
                  ((P.B * G)ᵀ *ᵥ (NormedSpace.exp ((-t) • P.Aᵀ) *ᵥ ξ))) := by
                simp only [δu, indicator_of_mem ht_mem, w_dir, WithLp.ofLp_smul,
                  Matrix.mulVec_smul, smul_smul]
              rw [hδu_t, Matrix.mulVec_mulVec, hCG0, Matrix.zero_mulVec, Pi.zero_apply]
            rw [WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply, hCδu, add_zero]
            exact (hfeas.2.2.2.2 t ht).2.1 j
          · have hC_norm : ‖P.C *ᵥ (δu t).ofLp‖ ≤ η * MC₀ := by
              rw [show (δu t).ofLp = (-η) • (w_dir t).ofLp from by
                  simp [δu, indicator_of_mem ht_mem, WithLp.ofLp_smul],
                Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
              exact mul_le_mul_of_nonneg_left ((hMC t ht_mem).trans (le_max_left MC 0)) hη_pos.le
            have hCj_abs : (P.C *ᵥ (δu t).ofLp) j ≤ ‖P.C *ᵥ (δu t).ofLp‖ :=
              (le_abs_self _).trans (norm_le_pi_norm (P.C *ᵥ (δu t).ofLp) j)
            have hηMC : η * MC₀ ≤ εC := calc
              η * MC₀ ≤ (εC / (MC₀ + 1)) * MC₀ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hMC₀_nonneg
              _ = εC * (MC₀ / (MC₀ + 1)) := by ring
              _ ≤ εC * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
              _ = εC := mul_one _
            rw [WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]
            linarith [hC_margin j, hCj_abs, hC_norm, hηMC]
        · dsimp only [δu]; rw [indicator_of_notMem ht_mem _, add_zero]
          exact (hfeas.2.2.2.2 t ht).2.1 j
      · by_cases ht_mem : t ∈ Icc (t₀ - δ) (t₀ + δ)
        · have hδu_norm : ‖δu t‖ ≤ η * M₀ := by
            rw [show δu t = (-η) • w_dir t from indicator_of_mem ht_mem _, norm_smul,
              Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
            exact mul_le_mul_of_nonneg_left ((hM t ht_mem).trans (le_max_left M 0)) hη_pos.le
          have hdist := ((le_abs_self _).trans_eq (Real.dist_eq _ _).symm).trans
            (hLip.dist_le_mul (u_star t + δu t) (u_star t))
          rw [dist_eq_norm, add_sub_cancel_left] at hdist
          have hLM : (L_lip : ℝ) * ‖δu t‖ ≤ gap / 2 := calc
            (L_lip : ℝ) * ‖δu t‖ ≤ (L_lip : ℝ) * (η * M₀) :=
              mul_le_mul_of_nonneg_left hδu_norm L_lip.coe_nonneg
            _ ≤ (L_lip : ℝ) * (((gap / 2) / ((L_lip : ℝ) * M₀ + 1)) * M₀) := by
              gcongr; exact min_le_left _ _
            _ = (gap / 2) * (((L_lip : ℝ) * M₀) / ((L_lip : ℝ) * M₀ + 1)) := by ring
            _ ≤ (gap / 2) * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
            _ = gap / 2 := mul_one _
          linarith [(hIcc_sub t ht_mem).1]
        · dsimp only [δu]; rw [indicator_of_notMem ht_mem _, add_zero]
          exact (hfeas.2.2.2.2 t ht).2.2
  have hcF_lt : P.cF (P.stateTrajectory x0 (fun s ↦ u_star s + δu s) P.T) <
      P.cF (P.stateTrajectory x0 u_star P.T) := by
    have hneg := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη_pos) hquad_pos
    linarith [hcF_val]
  have hcost_lt : P.relaxedCost x0 (fun s ↦ u_star s + δu s) s_star <
      P.relaxedCost x0 u_star s_star := by
    rw [AnnularLinearOCP.relaxedCost_def, AnnularLinearOCP.relaxedCost_def]; linarith
  exact (hcost_lt.not_ge (hopt.2 (fun s ↦ u_star s + δu s) s_star hfeas_new)).elim

/-- **Repaired Theorem 2.2 (Lossless Convexification, `Problem_Setup.tex`):** under Kalman
controllability `Matrix.IsControllable P.A P.B`, trivial state/output/terminal constraints
(`P.stateSubspace = ⊤`, `P.C = 0`, `P.rF = 0`), and nontrivial linear terminal cost
(`P.cF.linear ≠ 0`), any optimal pair `(u_star, s_star)` of the convex relaxation satisfies
`P.kappa (u_star t₀) = s_star t₀` at every interior joint continuity point `t₀ ∈ Ioo 0 P.T`. -/
theorem lossless_convexification_of_controllable
    {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (hx_top : P.stateSubspace = ⊤) (hC : P.C = 0) (hrF : P.rF = 0)
    (hcF_ne : P.cF.linear ≠ 0) (hctrl : Matrix.IsControllable P.A P.B)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} (hopt : P.IsRelaxedOptimal x0 u_star s_star)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 P.T)
    (hu_cont : ContinuousAt u_star t₀) (hs_cont : ContinuousAt s_star t₀) :
    P.kappa (u_star t₀) = s_star t₀ := by
  have hcF_nontriv : ∃ x ∈ Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * (1 : Matrix (Fin du) (Fin du) ℝ))),
      P.cF.linear x ≠ 0 := by
    have hne : ∃ x : EuclideanSpace ℝ (Fin dx), P.cF.linear x ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hcF_ne (LinearMap.ext h0)
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, ⟨x.ofLp, ?_, rfl⟩, hx⟩
    rw [Matrix.mul_one]
    exact hctrl ▸ Submodule.mem_top
  exact lossless_convexification_of_friend hP 1 (by rw [hx_top]; exact le_top) hrF hcF_nontriv
    hopt ht₀ hu_cont hs_cont (Or.inl (by simp [hC]))

private lemma paramControlFun_and_paramSlackFun_apply_same_index {du N : ℕ} (hN : 0 < N)
    (T : ℝ) (w : ParamSpace du N) (t : ℝ) :
    ∃ k : Fin N, paramControlFun T N w.1 t = w.1 k ∧ paramSlackFun T N w.2 t = w.2 k := by
  let idx := min ⌊(t - 0) / Dynamics.timeGridStep 0 T N⌋₊ (N - 1)
  have hidx : idx < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)
  refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
  · rw [paramControlFun_def, Dynamics.clampedPiecewiseConstFun_apply]
    exact dite_eq_left_of_eq_true (eq_true hidx)
  · rw [paramSlackFun_def, Dynamics.clampedPiecewiseConstFun_apply]
    exact dite_eq_left_of_eq_true (eq_true hidx)

/-- Piecewise-constant lossless convexification corollary for `lossless_convexification_of_friend`:
if `(paramControlFun P.T N w.1, paramSlackFun P.T N w.2)` (`0 < N`) is relaxed-optimal, then
`P.kappa (w.1 k) = w.2 k` for all `k : Fin N`, equality holds everywhere on `[0, P.T]`, and
`paramControlFun P.T N w.1` is optimal for the original nonconvex OCP. -/
theorem isOptimalControl_paramControlFun_of_friend
    {dx du dr m N : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (G : Matrix (Fin du) (Fin du) ℝ)
    (hsub : Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * G)) ≤ P.stateSubspace)
    (hrF : P.rF = 0)
    (hcF_nontriv : ∃ x ∈ Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * G)), P.cF.linear x ≠ 0)
    (hN : 0 < N) {x0 : EuclideanSpace ℝ (Fin dx)} {w : ParamSpace du N}
    (hopt : P.IsRelaxedOptimal x0 (paramControlFun P.T N w.1) (paramSlackFun P.T N w.2))
    (hCG : P.C * G = 0 ∨ ∀ k : Fin N, ∀ j : Fin m, (P.C *ᵥ (w.1 k).ofLp) j < P.d j) :
    (∀ k : Fin N, P.kappa (w.1 k) = w.2 k) ∧
    (∀ t ∈ Icc 0 P.T, P.kappa (paramControlFun P.T N w.1 t) = paramSlackFun P.T N w.2 t) ∧
    P.IsOptimalControl x0 (paramControlFun P.T N w.1) := by
  have hk_eq : ∀ k : Fin N, P.kappa (w.1 k) = w.2 k := fun k ↦ by
    let a := Dynamics.timeGridNode 0 P.T N k.1
    let b := Dynamics.timeGridNode 0 P.T N (k.1 + 1)
    let t₀ := (a + b) / 2
    have hab : a < b := Dynamics.strictMono_timeGridNode hP.T_pos hN (Nat.lt_succ_self k.1)
    have ha0 : 0 ≤ a := by
      have h0 := Dynamics.monotone_timeGridNode hP.T_pos.le N (Nat.zero_le k.1)
      rwa [Dynamics.timeGridNode_zero] at h0
    have hbT : b ≤ P.T := by
      have hT := Dynamics.monotone_timeGridNode hP.T_pos.le N k.2
      rwa [Dynamics.timeGridNode_eq_right 0 P.T hN.ne'] at hT
    have ht₀_Ioo : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have ht₀_PT : t₀ ∈ Ioo 0 P.T := ⟨by linarith [ha0, ht₀_Ioo.1], by linarith [hbT, ht₀_Ioo.2]⟩
    have hu_ev : paramControlFun P.T N w.1 =ᶠ[𝓝 t₀] fun _ ↦ w.1 k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_Ioo) fun _ hs ↦
        paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self hs)
    have hs_ev : paramSlackFun P.T N w.2 =ᶠ[𝓝 t₀] fun _ ↦ w.2 k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_Ioo) fun _ hs ↦
        paramSlackFun_eq_of_mem_Ico hP.T_pos hN k.2 w.2 (Ioo_subset_Ico_self hs)
    have hCG_t₀ : P.C * G = 0 ∨
        ∀ j : Fin m, (P.C *ᵥ (paramControlFun P.T N w.1 t₀).ofLp) j < P.d j := by
      rcases hCG with hCG0 | hC_lt
      · exact Or.inl hCG0
      · refine Or.inr fun j ↦ ?_
        rw [paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self ht₀_Ioo)]
        exact hC_lt k j
    have hloss := lossless_convexification_of_friend hP G hsub hrF hcF_nontriv hopt
      ht₀_PT (continuousAt_const.congr hu_ev.symm) (continuousAt_const.congr hs_ev.symm) hCG_t₀
    rwa [paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self ht₀_Ioo),
      paramSlackFun_eq_of_mem_Ico hP.T_pos hN k.2 w.2 (Ioo_subset_Ico_self ht₀_Ioo)] at hloss
  have h_all_eq : ∀ t : ℝ,
      P.kappa (paramControlFun P.T N w.1 t) = paramSlackFun P.T N w.2 t := fun t ↦ by
    obtain ⟨k, hk1, hk2⟩ := paramControlFun_and_paramSlackFun_apply_same_index hN P.T w t
    rw [hk1, hk2, hk_eq k]
  refine ⟨hk_eq, fun t _ ↦ h_all_eq t, P.isOptimalControl_of_isRelaxedOptimal_of_ae_eq hP hopt
    (fun t ht ↦ ?_) (ae_of_all _ h_all_eq)⟩
  rw [h_all_eq t]; exact ((AnnularLinearOCP.isRelaxedFeasible_iff.mp hopt.1).2.2.2.2 t ht).1.1

/-- Piecewise-constant lossless convexification corollary: under the hypotheses of
`lossless_convexification_of_controllable`, if
`(paramControlFun P.T N w.1, paramSlackFun P.T N w.2)` (`0 < N`) is relaxed-optimal, then
`P.kappa (w.1 k) = w.2 k` for all `k : Fin N`, equality holds everywhere on `[0, P.T]`, and
`paramControlFun P.T N w.1` is optimal for the original nonconvex OCP. -/
theorem isOptimalControl_paramControlFun_of_isRelaxedOptimal
    {dx du dr m N : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (hx_top : P.stateSubspace = ⊤) (hC : P.C = 0) (hrF : P.rF = 0)
    (hcF_ne : P.cF.linear ≠ 0) (hctrl : Matrix.IsControllable P.A P.B)
    (hN : 0 < N) {x0 : EuclideanSpace ℝ (Fin dx)} {w : ParamSpace du N}
    (hopt : P.IsRelaxedOptimal x0 (paramControlFun P.T N w.1) (paramSlackFun P.T N w.2)) :
    (∀ k : Fin N, P.kappa (w.1 k) = w.2 k) ∧
    (∀ t ∈ Icc 0 P.T, P.kappa (paramControlFun P.T N w.1 t) = paramSlackFun P.T N w.2 t) ∧
    P.IsOptimalControl x0 (paramControlFun P.T N w.1) := by
  have hcF_nontriv : ∃ x ∈ Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * (1 : Matrix (Fin du) (Fin du) ℝ))),
      P.cF.linear x ≠ 0 := by
    have hne : ∃ x : EuclideanSpace ℝ (Fin dx), P.cF.linear x ≠ 0 := by
      by_contra h0; push Not at h0; exact hcF_ne (LinearMap.ext h0)
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, ⟨x.ofLp, ?_, rfl⟩, hx⟩
    rw [Matrix.mul_one]
    exact hctrl ▸ Submodule.mem_top
  exact isOptimalControl_paramControlFun_of_friend hP 1 (by rw [hx_top]; exact le_top)
    hrF hcF_nontriv hN hopt (Or.inl (by simp [hC]))

/-- **Repaired Theorem 2.2 (Pontryagin Transversality Form for Arbitrary `P.rF`):**
for arbitrary affine terminal constraint `P.rF` (including fixed-endpoint constraints with
`cF = 0`), when `P.stateSubspace = ⊤`, `P.C = 0`, `P.kappa = norm`,
`Matrix.IsControllable P.A P.B`, and `(u_star, s_star)` is relaxed-feasible and explicitly minimizes
the Pontryagin control Hamiltonian `⟪Bᵀ exp((P.T - t) • Aᵀ) η, u⟫ + p₀ * P.c s` along a nontrivial
adjoint `η ≠ 0`, boundary saturation `P.kappa (u_star t) = s_star t` holds off a finite
switching-zero set `Z`, and modifying `u_star` on a finite subset of `[0, P.T]` yields a
piecewise-continuous feasible control `u_feas` with identical trajectory cost—and optimal for the
original nonconvex OCP whenever `(u_star, s_star)` is relaxed-optimal. -/
theorem lossless_convexification_of_pontryagin_transversality
    {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (hx_top : P.stateSubspace = ⊤) (hC : P.C = 0) (hkappa : P.kappa = norm)
    (hctrl : Matrix.IsControllable P.A P.B)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} (hfeas_star : P.IsRelaxedFeasible x0 u_star s_star)
    (p₀ : ℝ) {η : Fin dx → ℝ} (hη : η ≠ 0)
    (hmin : ∀ t ∈ Ioo 0 P.T,
      IsMinOn (fun q : EuclideanSpace ℝ (Fin du) × ℝ ↦
          inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η))) q.1 +
            p₀ * P.c q.2)
        { q : EuclideanSpace ℝ (Fin du) × ℝ |
          ‖q.1‖ ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 }
        (u_star t, s_star t)) :
    ({t ∈ Icc 0 P.T |
      P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η) = 0}).Finite ∧
    (∀ t ∈ Ioo 0 P.T,
      P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η) ≠ 0 →
      P.kappa (u_star t) = s_star t ∧ u_star t ∈ P.controlConstraintSet) ∧
    ∃ u_feas : ℝ → EuclideanSpace ℝ (Fin du),
      (∀ t ∈ Ioo 0 P.T,
        P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η) ≠ 0 →
        u_feas t = u_star t) ∧
      ({t ∈ Icc 0 P.T | u_feas t ≠ u_star t}).Finite ∧
      P.IsFeasibleControl x0 u_feas ∧
      (∀ t ∈ Icc 0 P.T, P.kappa (u_feas t) = s_star t) ∧
      P.ocpCost x0 u_feas = P.relaxedCost x0 u_star s_star ∧
      (P.IsRelaxedOptimal x0 u_star s_star → P.IsOptimalControl x0 u_feas) := by
  classical
  have hT_le : 0 ≤ P.T := hP.T_pos.le
  obtain ⟨hu_pc, hs_pc, hrF_star, _, hq_star⟩ :=
    AnnularLinearOCP.isRelaxedFeasible_iff.mp hfeas_star
  let Z : Set ℝ :=
    {t ∈ Icc 0 P.T | P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η) = 0}
  have hZ_fin : Z.Finite :=
    Dynamics.finite_zeros_adjoint_switching_of_isControllable hctrl hη 0 P.T
  have h0_le_d : ∀ j : Fin m, 0 ≤ P.d j := fun j ↦ by
    obtain ⟨u₀, hu₀⟩ := hP.nonempty_controlConstraintSet
    simpa [hC] using (AnnularLinearOCP.mem_controlConstraintSet_iff.mp hu₀).2.2 j
  have hsat' : ∀ t ∈ Ioo 0 P.T,
      P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η) ≠ 0 →
      P.kappa (u_star t) = s_star t ∧ u_star t ∈ P.controlConstraintSet := by
    intro t ht hw_ne
    have hpt := hq_star t (Ioo_subset_Icc_self ht)
    let w : EuclideanSpace ℝ (Fin du) :=
      WithLp.toLp 2 (P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η))
    have hw_ne' : w ≠ 0 := fun hw0 ↦ hw_ne (congrArg WithLp.ofLp hw0)
    have hmem_slice :
        (u_star t, s_star t) ∈
          Dynamics.liftedThrustCone (EuclideanSpace ℝ (Fin du)) (s_star t) (s_star t) := by
      rw [Dynamics.mem_liftedThrustCone_iff, ← hkappa]
      exact ⟨hpt.2.2, le_rfl, le_rfl⟩
    have hmin_slice :
        IsMinOn (fun q : EuclideanSpace ℝ (Fin du) × ℝ ↦ inner ℝ w q.1 + (0 : ℝ) * q.2)
          (Dynamics.liftedThrustCone (EuclideanSpace ℝ (Fin du)) (s_star t) (s_star t))
          (u_star t, s_star t) := by
      intro q hq
      rw [Dynamics.mem_liftedThrustCone_iff] at hq
      have hq2_eq : q.2 = s_star t := le_antisymm hq.2.2 hq.2.1
      have hq_mem : q ∈ { q' : EuclideanSpace ℝ (Fin du) × ℝ |
          ‖q'.1‖ ≤ q'.2 ∧ P.rho1 ≤ q'.2 ∧ q'.2 ≤ P.rho2 } :=
        ⟨hq.1, hq2_eq ▸ hpt.1.1, hq2_eq ▸ hpt.1.2⟩
      have hle := hmin t ht hq_mem
      change inner ℝ w (u_star t) + p₀ * P.c (s_star t) ≤
        inner ℝ w q.1 + p₀ * P.c q.2 at hle
      change inner ℝ w (u_star t) + (0 : ℝ) * s_star t ≤ inner ℝ w q.1 + (0 : ℝ) * q.2
      rw [hq2_eq] at hle
      linarith
    have hnorm : ‖u_star t‖ = s_star t :=
      (Dynamics.norm_eq_of_isMinOn_liftedThrustCone hw_ne' hmem_slice hmin_slice).1
    rw [← hkappa] at hnorm
    exact ⟨hnorm, AnnularLinearOCP.mem_controlConstraintSet_iff.mpr
      ⟨hnorm ▸ hpt.1.1, hnorm ▸ hpt.1.2, fun j ↦ by simp [hC, h0_le_d j]⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin du) := EuclideanSpace.single ⟨0, hP.dims_pos.2.1⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₀, EuclideanSpace.single]
  let S : Set ℝ := Z ∪ {0, P.T}
  have hS_fin : S.Finite := hZ_fin.union ((Set.finite_singleton P.T).insert 0)
  let u_feas : ℝ → EuclideanSpace ℝ (Fin du) :=
    fun t ↦ if t ∈ Ioo 0 P.T \ Z then u_star t else s_star t • e₀
  have hu_feas_eq : ∀ t ∈ Ioo 0 P.T,
      P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η) ≠ 0 →
      u_feas t = u_star t := by
    intro t ht hw
    have ht_notZ : t ∉ Z := fun hmem ↦ hw hmem.2
    simp only [u_feas, Set.mem_sdiff, ht, ht_notZ, not_false_eq_true, and_self, ↓reduceIte]
  have hu_feas_diff_sub : {t ∈ Icc 0 P.T | u_feas t ≠ u_star t} ⊆ S := by
    intro t ⟨ht_Icc, hne⟩
    by_contra ht_notS
    have hnotZ : t ∉ Z := fun h ↦ ht_notS (Or.inl h)
    have hne_0 : t ≠ 0 := fun h ↦ ht_notS (Or.inr (Or.inl h))
    have hne_T : t ≠ P.T := fun h ↦ ht_notS (Or.inr (Or.inr h))
    have ht_Ioo : t ∈ Ioo 0 P.T :=
      ⟨lt_of_le_of_ne ht_Icc.1 hne_0.symm, lt_of_le_of_ne ht_Icc.2 hne_T⟩
    exact hne (by simp only [u_feas, Set.mem_sdiff, ht_Ioo, hnotZ, not_false_eq_true, and_self,
      ↓reduceIte])
  have hu_feas_fin : ({t ∈ Icc 0 P.T | u_feas t ≠ u_star t}).Finite :=
    hS_fin.subset hu_feas_diff_sub
  have hu_feas_norm : ∀ t ∈ Icc 0 P.T, ‖u_feas t‖ = s_star t := by
    intro t ht
    have hpt := hq_star t ht
    have hs_nonneg : 0 ≤ s_star t := hP.rho1_pos.le.trans hpt.1.1
    by_cases hmem : t ∈ Ioo 0 P.T \ Z
    · have hw_ne : P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η) ≠ 0 :=
        fun h0 ↦ hmem.2 ⟨ht, h0⟩
      rw [show u_feas t = u_star t from by simp only [u_feas, hmem, ↓reduceIte], ← hkappa]
      exact (hsat' t hmem.1 hw_ne).1
    · rw [show u_feas t = s_star t • e₀ from by simp only [u_feas, hmem, ↓reduceIte],
        norm_smul, Real.norm_of_nonneg hs_nonneg, he₀, mul_one]
  obtain ⟨F_u, hFu_cont⟩ := hu_pc.2
  have hS_fin' : ({t ∈ Icc 0 P.T | u_feas t ≠ u_star t}).Finite := hu_feas_fin
  let F_diff : Finset ℝ := hS_fin'.toFinset
  have h_eq_off : ∀ t ∈ Icc 0 P.T \ (F_diff : Set ℝ), u_feas t = u_star t := by
    intro t ⟨ht_Icc, ht_nF⟩
    by_contra hne
    exact ht_nF (hS_fin'.mem_toFinset.mpr ⟨ht_Icc, hne⟩)
  have hu_feas_pc : IsPiecewiseContinuousOn u_feas 0 P.T := by
    rw [isPiecewiseContinuousOn_iff]
    refine ⟨?_, F_u ∪ F_diff, ?_⟩
    · rw [Metric.isBounded_iff]
      refine ⟨2 * P.rho2, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
      obtain ⟨t₁, ht₁, rfl⟩ := hy₁
      obtain ⟨t₂, ht₂, rfl⟩ := hy₂
      have hn₁ : ‖u_feas t₁‖ ≤ P.rho2 := by
        rw [hu_feas_norm t₁ ht₁]; exact (hq_star t₁ ht₁).1.2
      have hn₂ : ‖u_feas t₂‖ ≤ P.rho2 := by
        rw [hu_feas_norm t₂ ht₂]; exact (hq_star t₂ ht₂).1.2
      calc dist (u_feas t₁) (u_feas t₂) ≤ ‖u_feas t₁‖ + ‖u_feas t₂‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * P.rho2 := by linarith
    · refine (hFu_cont.mono (sdiff_le_sdiff_left (by simp [Finset.coe_union]))).congr
        fun t ⟨ht_Icc, ht_n⟩ ↦
          h_eq_off t ⟨ht_Icc, fun h ↦ ht_n (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩
  have hnot_F : ∀ᵐ s ∂volume, s ∉ (F_diff : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, ← Finset.mem_coe, ofPred_mem_eq] using
      F_diff.finite_toSet.measure_zero volume
  have htraj_eq :
      ∀ t ∈ Icc 0 P.T, P.stateTrajectory x0 u_feas t = P.stateTrajectory x0 u_star t := by
    intro t ht
    apply (WithLp.equiv 2 (Fin dx → ℝ)).injective
    simp only [WithLp.equiv_apply, AnnularLinearOCP.stateTrajectory_ofLp,
      Matrix.linearVariationOfConstants_def, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hnot_F] with s hsF hs_uIoc
    rw [uIoc_of_le ht.1] at hs_uIoc
    rw [h_eq_off s ⟨⟨hs_uIoc.1.le, hs_uIoc.2.trans ht.2⟩, hsF⟩]
  have hfeas_u : P.IsFeasibleControl x0 u_feas := by
    rw [AnnularLinearOCP.isFeasibleControl_iff, AnnularLinearOCP.isAdmissibleControl_iff]
    refine ⟨⟨hu_feas_pc, fun t ht ↦ ?_⟩, ?_, fun t ht ↦ ?_⟩
    · rw [AnnularLinearOCP.mem_controlConstraintSet_iff, hkappa, hu_feas_norm t ht]
      exact ⟨(hq_star t ht).1.1, (hq_star t ht).1.2, fun j ↦ by simp [hC, h0_le_d j]⟩
    · rw [htraj_eq P.T (right_mem_Icc.mpr hT_le)]
      exact hrF_star
    · rw [hx_top]; exact Submodule.mem_top
  have hcost_eq : P.ocpCost x0 u_feas = P.relaxedCost x0 u_star s_star := by
    rw [AnnularLinearOCP.ocpCost_def, AnnularLinearOCP.relaxedCost_def,
      htraj_eq P.T (right_mem_Icc.mpr hT_le)]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT_le] at ht
    rw [hkappa, hu_feas_norm t ht]
  refine ⟨hZ_fin, hsat', u_feas, hu_feas_eq, hu_feas_fin, hfeas_u,
    fun t ht ↦ by rw [hkappa, hu_feas_norm t ht], hcost_eq, fun hopt ↦ ⟨hfeas_u, fun u hu ↦ ?_⟩⟩
  obtain ⟨hrel, hrel_cost⟩ := P.isRelaxedFeasible_of_isFeasibleControl hP hu
  rw [hcost_eq, ← hrel_cost]
  exact hopt.2 u (P.kappa ∘ u) hrel

private def witnessFriendSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := { x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 = 0 }
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change (x + y).ofLp 0 = 0
    simp only [PiLp.add_apply]
    have hx0 : x.ofLp 0 = 0 := hx
    have hy0 : y.ofLp 0 = 0 := hy
    linarith
  smul_mem' c {x} hx := by
    change (c • x).ofLp 0 = 0
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hx, mul_zero]

private def witnessFriendG : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0

private def witnessFriendC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 1 else 0

private def witnessFriendCF : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  { toFun := fun x ↦ x.ofLp 1
    linear :=
      { toFun := fun x ↦ x.ofLp 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    map_vadd' := fun _ _ ↦ rfl }

private noncomputable def witnessFriendOCP : AnnularLinearOCP 2 2 1 1 where
  T := 1
  A := 0
  B := 1
  v := 0
  rF := 0
  stateSubspace := witnessFriendSubspace
  kappa := norm
  rho1 := 1
  rho2 := 2
  C := witnessFriendC
  d := fun _ ↦ 1
  c := id
  cF := witnessFriendCF

private lemma witnessFriendOCP_isRegular : witnessFriendOCP.IsRegular := by
  rw [AnnularLinearOCP.isRegular_iff]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, zero_lt_one,
    fun M ↦ ⟨M, fun _ hx ↦ hx⟩, ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    convexOn_norm convex_univ, norm_nonneg, fun _ hu ↦ norm_pos_iff.mpr hu,
    ⟨zero_lt_one, by norm_num [witnessFriendOCP]⟩, ?_, convexOn_id (convex_Ici 0),
    fun _ hs ↦ hs, fun _ hs ↦ hs, (LipschitzWith.id (α := ℝ)).locallyLipschitz.locallyLipschitzOn⟩
  · change |‖x‖ - ‖y‖| ≤ (1 : ℝ) * dist x y; rw [one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  · refine ⟨WithLp.toLp 2 ![0, 1], ?_⟩
    rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
    have hnorm1 : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    refine ⟨by change 1 ≤ ‖_‖; linarith, by change ‖_‖ ≤ 2; linarith, fun j ↦ ?_⟩
    fin_cases j
    simp [witnessFriendOCP, witnessFriendC, Matrix.mulVec, dotProduct]

/-- Non-degenerate `Fin 2` witness showing that all hypotheses of
`lossless_convexification_of_friend` are jointly inhabited on a proper state subspace
(`P.stateSubspace ≠ ⊤`) with nontrivial polyhedral output matrix (`P.C ≠ 0`). -/
theorem mainResults_lossless_friend_witness_fin_two :
    ∃ (P : AnnularLinearOCP 2 2 1 1) (G : Matrix (Fin 2) (Fin 2) ℝ)
      (x0 : EuclideanSpace ℝ (Fin 2)) (u_star : ℝ → EuclideanSpace ℝ (Fin 2))
      (s_star : ℝ → ℝ) (t₀ : ℝ),
      P.IsRegular ∧ P.stateSubspace ≠ ⊤ ∧ P.C ≠ 0 ∧
      Submodule.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
        (Matrix.reachableSubmodule P.A (P.B * G)) ≤ P.stateSubspace ∧
      P.rF = 0 ∧
      (∃ x ∈ Submodule.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
        (Matrix.reachableSubmodule P.A (P.B * G)), P.cF.linear x ≠ 0) ∧
      P.IsRelaxedOptimal x0 u_star s_star ∧ t₀ ∈ Ioo 0 P.T ∧
      ContinuousAt u_star t₀ ∧ ContinuousAt s_star t₀ ∧
      (P.C * G = 0 ∨ ∀ j : Fin 1, (P.C *ᵥ (u_star t₀).ofLp) j < P.d j) ∧
      P.kappa (u_star t₀) = s_star t₀ := by
  have hsub_ne : witnessFriendOCP.stateSubspace ≠ ⊤ := by
    intro htop
    have hmem : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ witnessFriendOCP.stateSubspace :=
      htop ▸ Submodule.mem_top
    have h0 : (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := hmem
    simp at h0
  have hC_ne : witnessFriendOCP.C ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [witnessFriendOCP, witnessFriendC] at h00
  have hsub : Submodule.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule witnessFriendOCP.A (witnessFriendOCP.B * witnessFriendG)) ≤
      witnessFriendOCP.stateSubspace := by
    rintro x ⟨z, hz, rfl⟩
    have hle : Matrix.reachableSubmodule witnessFriendOCP.A
        (witnessFriendOCP.B * witnessFriendG) ≤
        LinearMap.ker (LinearMap.proj (R := ℝ) (0 : Fin 2)) := by
      rw [Matrix.reachableSubmodule_def]
      refine iSup_le fun k ↦ ?_
      rintro _ ⟨w, rfl⟩
      rcases k with _ | k
      · simp [witnessFriendOCP, witnessFriendG, Matrix.mulVec, dotProduct]
      · simp [witnessFriendOCP, pow_succ]
    exact hle hz
  have hcF_nontriv : ∃ x ∈ Submodule.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule witnessFriendOCP.A (witnessFriendOCP.B * witnessFriendG)),
      witnessFriendOCP.cF.linear x ≠ 0 := by
    refine ⟨WithLp.toLp 2 ![0, 1], ⟨![0, 1], ?_, rfl⟩, ?_⟩
    · have heq : ![(0 : ℝ), 1] = ((witnessFriendOCP.A ^ 0 *
          (witnessFriendOCP.B * witnessFriendG)) *ᵥ ![0, 1]) := by
        ext i; fin_cases i <;>
          simp [witnessFriendOCP, witnessFriendG, Matrix.mulVec, dotProduct]
      rw [heq]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 _
    · change (WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)).ofLp 1 ≠ 0
      simp
  have hCG : witnessFriendOCP.C * witnessFriendG = 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [witnessFriendOCP, witnessFriendC, witnessFriendG, Matrix.mul_apply]
  let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(0 : ℝ), -1]
  let s_star : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hT1 : witnessFriendOCP.T = 1 := rfl
  have hfeas_star : witnessFriendOCP.IsRelaxedFeasible 0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff, hT1]
    refine ⟨isPiecewiseContinuousOn_const _ 0 1, isPiecewiseContinuousOn_const _ 0 1, rfl,
      fun t _ ↦ ?_, fun _ _ ↦ ⟨⟨le_rfl, by norm_num [witnessFriendOCP]⟩, fun j ↦ ?_, ?_⟩⟩
    · change (witnessFriendOCP.stateTrajectory 0 u_star t).ofLp 0 = 0
      rw [AnnularLinearOCP.stateTrajectory_ofLp, Matrix.linearVariationOfConstants_def]
      have hint_zero : (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • witnessFriendOCP.A) *ᵥ
          (witnessFriendOCP.B *ᵥ (u_star s).ofLp + witnessFriendOCP.v.ofLp)) 0 = 0 := by
        simp only [witnessFriendOCP, u_star, smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec,
          WithLp.ofLp_zero, add_zero]
        rw [intervalIntegral.integral_const]
        simp
      simpa [witnessFriendOCP] using hint_zero
    · fin_cases j
      simp [witnessFriendOCP, witnessFriendC, u_star, Matrix.mulVec, dotProduct]
    · change ‖WithLp.toLp 2 ![(0 : ℝ), -1]‖ ≤ 1
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
  have hcF_traj : ∀ u : ℝ → EuclideanSpace ℝ (Fin 2), IsPiecewiseContinuousOn u 0 1 →
      witnessFriendOCP.cF (witnessFriendOCP.stateTrajectory 0 u 1) =
        ∫ s in (0 : ℝ)..1, (u s).ofLp 1 := fun u hu ↦ by
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
    have hpc : IsPiecewiseContinuousOn (fun s ↦ (u s).ofLp) 0 1 :=
      hu.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousOn
    have hint : IntervalIntegrable (fun s ↦
        NormedSpace.exp ((1 - s) • witnessFriendOCP.A) *ᵥ
          (witnessFriendOCP.B *ᵥ (u s).ofLp + witnessFriendOCP.v.ofLp)) volume 0 1 := by
      simpa [witnessFriendOCP] using hpc.intervalIntegrable zero_le_one
    change p1 (witnessFriendOCP.stateTrajectory 0 u 1).ofLp = _
    rw [AnnularLinearOCP.stateTrajectory_ofLp, Matrix.linearVariationOfConstants_def]
    simp only [witnessFriendOCP, sub_zero, WithLp.ofLp_zero, zero_add, add_zero,
      Matrix.one_mulVec, smul_zero, NormedSpace.exp_zero] at hint ⊢
    rw [← p1.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [p1]
  have hstar_cost : witnessFriendOCP.relaxedCost 0 u_star s_star = 0 := by
    rw [AnnularLinearOCP.relaxedCost_def, hT1,
      hcF_traj u_star (isPiecewiseContinuousOn_const _ 0 1)]
    simp [witnessFriendOCP, u_star, s_star]
  have hlower : ∀ u s, witnessFriendOCP.IsRelaxedFeasible 0 u s →
      0 ≤ witnessFriendOCP.relaxedCost 0 u s := fun u s hfeas ↦ by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff, hT1] at hfeas
    have hpc1 : IsPiecewiseContinuousOn (fun t ↦ (u t).ofLp 1) 0 1 :=
      hfeas.1.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousOn
    have hint1 : IntervalIntegrable (fun t ↦ (u t).ofLp 1) volume 0 1 :=
      hpc1.intervalIntegrable zero_le_one
    have hint2 : IntervalIntegrable (fun t ↦ s t) volume 0 1 :=
      hfeas.2.1.intervalIntegrable zero_le_one
    rw [AnnularLinearOCP.relaxedCost_def, hT1, hcF_traj u hfeas.1]
    simp only [witnessFriendOCP, id_eq]
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    have hpt := hfeas.2.2.2.2 t ht
    have hku : ‖u t‖ ≤ s t := hpt.2.2
    have hn : ‖u t‖ ^ 2 = ((u t).ofLp 0) ^ 2 + ((u t).ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hs_nonneg : 0 ≤ s t := le_trans (norm_nonneg _) hku
    have hle_sq : ‖u t‖ ^ 2 ≤ (s t) ^ 2 := by nlinarith [norm_nonneg (u t), hs_nonneg]
    have hsq : ((u t).ofLp 1) ^ 2 ≤ (s t) ^ 2 := by nlinarith [sq_nonneg ((u t).ofLp 0)]
    nlinarith
  have hopt : witnessFriendOCP.IsRelaxedOptimal 0 u_star s_star :=
    ⟨hfeas_star, fun u s h ↦ by linarith [hstar_cost, hlower u s h]⟩
  have ht₀ : (1 / 2 : ℝ) ∈ Ioo 0 witnessFriendOCP.T :=
    ⟨by norm_num, by norm_num [witnessFriendOCP]⟩
  exact ⟨witnessFriendOCP, witnessFriendG, 0, u_star, s_star, 1 / 2,
    witnessFriendOCP_isRegular, hsub_ne, hC_ne, hsub, rfl, hcF_nontriv, hopt, ht₀,
    continuousAt_const, continuousAt_const, Or.inl hCG,
    lossless_convexification_of_friend witnessFriendOCP_isRegular witnessFriendG hsub rfl
      hcF_nontriv hopt ht₀ continuousAt_const continuousAt_const (Or.inl hCG)⟩

private def witnessShiftA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
private def witnessShiftB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
private def witnessShiftCF : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  { toFun := fun x ↦ x.ofLp 0
    linear := { toFun := fun x ↦ x.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    map_vadd' := fun _ _ ↦ rfl }
private noncomputable def witnessShiftOCP : AnnularLinearOCP 2 2 1 1 where
  T := 1; A := witnessShiftA; B := witnessShiftB; v := 0; rF := 0; stateSubspace := ⊤
  kappa := norm; rho1 := 1; rho2 := 2; C := 0; d := fun _ ↦ 1; c := id; cF := witnessShiftCF

private lemma witnessShiftOCP_isRegular : witnessShiftOCP.IsRegular := by
  rw [AnnularLinearOCP.isRegular_iff]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, zero_lt_one,
    fun M ↦ ⟨M, fun _ hx ↦ hx⟩, ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    convexOn_norm convex_univ, norm_nonneg, fun _ hu ↦ norm_pos_iff.mpr hu,
    ⟨zero_lt_one, by norm_num [witnessShiftOCP]⟩, ?_, convexOn_id (convex_Ici 0),
    fun _ hs ↦ hs, fun _ hs ↦ hs, (LipschitzWith.id (α := ℝ)).locallyLipschitz.locallyLipschitzOn⟩
  · change |‖x‖ - ‖y‖| ≤ (1 : ℝ) * dist x y; rw [one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  · refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩; rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
    have hnorm1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    refine ⟨by change 1 ≤ ‖_‖; linarith, by change ‖_‖ ≤ 2; linarith, fun _ ↦ by
      simp [witnessShiftOCP]⟩

private lemma witnessShiftOCP_exp (τ : ℝ) :
    NormedSpace.exp (τ • witnessShiftA) = 1 + τ • witnessShiftA := by
  have hA2 : witnessShiftA ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessShiftA, pow_two, Matrix.mul_apply]
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk; have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    rw [smul_pow, ← Nat.sub_add_cancel hk2, pow_add witnessShiftA, hA2, mul_zero, smul_zero,
      smul_zero]

private lemma witnessShiftOCP_cF_trajectory {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : IsPiecewiseContinuousOn u 0 1) :
    witnessShiftOCP.cF (witnessShiftOCP.stateTrajectory 0 u 1) =
      ∫ s in (0 : ℝ)..1, (1 - s) * (u s).ofLp 0 := by
  have hpc : IsPiecewiseContinuousOn (fun s ↦ witnessShiftB *ᵥ (u s).ofLp) 0 1 :=
    hu.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
      (continuous_matrix_mulVec_pair.comp (continuous_const.prodMk
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))).continuousOn
  have hfor : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ (witnessShiftB *ᵥ (u s).ofLp))
      volume 0 1 := by
    have hAB : IsPiecewiseContinuousOn
        (fun s ↦ witnessShiftA *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) 0 1 :=
      hpc.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        (continuous_matrix_mulVec_pair.comp (continuous_const.prodMk continuous_id)).continuousOn
    rw [show (fun s ↦ NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) =
        fun s ↦ (witnessShiftB *ᵥ (u s).ofLp) +
          (1 - s) • (witnessShiftA *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) by
      ext s i; rw [witnessShiftOCP_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec]]
    exact (hpc.intervalIntegrable zero_le_one).add
      ((hAB.intervalIntegrable zero_le_one).continuousOn_smul
        (continuous_const.sub continuous_id).continuousOn)
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  have hst : witnessShiftOCP.cF (witnessShiftOCP.stateTrajectory 0 u 1) =
      proj0 (∫ s in (0 : ℝ)..1,
        NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) := by
    change (witnessShiftOCP.stateTrajectory 0 u 1).ofLp 0 = _
    rw [AnnularLinearOCP.stateTrajectory_ofLp, Matrix.linearVariationOfConstants_def]
    simp [witnessShiftOCP, proj0]
  rw [hst, ← proj0.intervalIntegral_comp_comm hfor]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change (NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) 0 =
    (1 - s) * (u s).ofLp 0
  rw [witnessShiftOCP_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp [witnessShiftA, witnessShiftB, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Non-degenerate `Fin 2` intended-domain witness showing that all hypotheses of
`lossless_convexification_of_controllable` are jointly inhabited (`dx = du = 2`, `dr = m = 1`,
shift integrator `(A, B)`, `cF x = x₀`, `κ = norm`, `ρ₁ = 1 < ρ₂ = 2`, `C = 0`, `d = 1`,
`c = id`). -/
theorem mainResults_lossless_witness_fin_two :
    ∃ (P : AnnularLinearOCP 2 2 1 1) (x0 : EuclideanSpace ℝ (Fin 2))
      (u_star : ℝ → EuclideanSpace ℝ (Fin 2)) (s_star : ℝ → ℝ) (t₀ : ℝ),
      P.IsRegular ∧ P.stateSubspace = ⊤ ∧ P.C = 0 ∧ P.rF = 0 ∧
      P.cF.linear ≠ 0 ∧ Matrix.IsControllable P.A P.B ∧
      P.IsRelaxedOptimal x0 u_star s_star ∧ t₀ ∈ Ioo 0 P.T ∧
      ContinuousAt u_star t₀ ∧ ContinuousAt s_star t₀ ∧
      P.kappa (u_star t₀) = s_star t₀ := by
  have hcF_ne : witnessShiftOCP.cF.linear ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 (WithLp.toLp 2 ![1, 0])
    change (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 at h1
    simp at h1
  have hctrl : Matrix.IsControllable witnessShiftOCP.A witnessShiftOCP.B := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    intro y _
    have hy : y = y 0 • ((witnessShiftA ^ 1 * witnessShiftB) *ᵥ fun _ : Fin 2 ↦ 1) +
        y 1 • ((witnessShiftA ^ 0 * witnessShiftB) *ᵥ fun _ : Fin 2 ↦ 1) := by
      ext i; fin_cases i <;>
        simp [witnessShiftA, witnessShiftB, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    rw [hy]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 _))
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 _))
  let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ), 0]
  let s_star : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hT1 : witnessShiftOCP.T = 1 := rfl
  have hopt_feas : witnessShiftOCP.IsRelaxedFeasible 0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff, hT1]
    refine ⟨isPiecewiseContinuousOn_const _ 0 1, isPiecewiseContinuousOn_const _ 0 1, rfl,
      fun _ _ ↦ Submodule.mem_top, fun _ _ ↦
        ⟨⟨le_rfl, by norm_num [witnessShiftOCP]⟩, fun _ ↦ by simp [witnessShiftOCP], ?_⟩⟩
    change ‖WithLp.toLp 2 ![(-1 : ℝ), (0 : ℝ)]‖ ≤ 1
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hstar_cost : witnessShiftOCP.relaxedCost 0 u_star s_star = 1 / 2 := by
    rw [AnnularLinearOCP.relaxedCost_def, hT1,
      witnessShiftOCP_cF_trajectory (isPiecewiseContinuousOn_const _ 0 1)]
    have hfn : (fun s : ℝ ↦ (1 - s) * (u_star s).ofLp 0) = fun s : ℝ ↦ s - 1 := by
      ext s; simp [u_star]
    have hint_id : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [hfn, intervalIntegral.integral_sub hint_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const,
      show ∫ t in (0 : ℝ)..1, witnessShiftOCP.c (s_star t) = 1 by simp [witnessShiftOCP, s_star]]
    norm_num
  have hlower : ∀ u s, witnessShiftOCP.IsRelaxedFeasible 0 u s →
      1 / 2 ≤ witnessShiftOCP.relaxedCost 0 u s := fun u s hfeas ↦ by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff, hT1] at hfeas
    have hpc0 : IsPiecewiseContinuousOn (fun t ↦ (u t).ofLp 0) 0 1 :=
      hfeas.1.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn
    have hint1 : IntervalIntegrable (fun t ↦ (1 - t) * (u t).ofLp 0) volume 0 1 :=
      (hpc0.intervalIntegrable zero_le_one).continuousOn_smul
        (continuous_const.sub continuous_id).continuousOn
    have hint2 : IntervalIntegrable (fun t ↦ s t) volume 0 1 :=
      hfeas.2.1.intervalIntegrable zero_le_one
    rw [AnnularLinearOCP.relaxedCost_def, hT1, witnessShiftOCP_cF_trajectory hfeas.1,
      show (∫ t in (0 : ℝ)..1, (1 - t) * (u t).ofLp 0) +
          ∫ t in (0 : ℝ)..1, witnessShiftOCP.c (s t) =
        ∫ t in (0 : ℝ)..1, ((1 - t) * (u t).ofLp 0 + s t) from
        (intervalIntegral.integral_add hint1 hint2).symm,
      show (1 / 2 : ℝ) = ∫ t in (0 : ℝ)..1, (t : ℝ) by simp [integral_id]]
    refine intervalIntegral.integral_mono_on zero_le_one (continuous_id.intervalIntegrable 0 1)
      (hint1.add hint2) fun t ht ↦ ?_
    have hpt := hfeas.2.2.2.2 t ht
    have h1s : 1 ≤ s t := hpt.1.1
    have hs_nonneg : 0 ≤ s t := by linarith
    have hku : ‖u t‖ ≤ s t := hpt.2.2
    have hn : ‖u t‖ ^ 2 = ((u t).ofLp 0) ^ 2 + ((u t).ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hle_sq : ‖u t‖ ^ 2 ≤ (s t) ^ 2 := by nlinarith [norm_nonneg (u t), hs_nonneg]
    have hsq : ((u t).ofLp 0) ^ 2 ≤ (s t) ^ 2 := by nlinarith [sq_nonneg ((u t).ofLp 1)]
    have hu0_ge : -(s t) ≤ (u t).ofLp 0 := by nlinarith
    nlinarith [ht.1, ht.2, h1s]
  have ht₀ : (1 / 2 : ℝ) ∈ Ioo 0 witnessShiftOCP.T := ⟨by norm_num, by norm_num [witnessShiftOCP]⟩
  have hopt : witnessShiftOCP.IsRelaxedOptimal 0 u_star s_star :=
    ⟨hopt_feas, fun u s h ↦ by linarith [hstar_cost, hlower u s h]⟩
  exact ⟨witnessShiftOCP, 0, u_star, s_star, 1 / 2, witnessShiftOCP_isRegular, rfl, rfl, rfl,
    hcF_ne, hctrl, hopt, ht₀, continuousAt_const, continuousAt_const,
    lossless_convexification_of_controllable witnessShiftOCP_isRegular rfl rfl rfl hcF_ne hctrl
      hopt ht₀ continuousAt_const continuousAt_const⟩

private def witnessPontB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

private noncomputable def witnessPontRF :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![7 / 12, 5 / 4])

private noncomputable def witnessPontOCP : AnnularLinearOCP 2 1 2 1 where
  T := 1
  A := witnessShiftA
  B := witnessPontB
  v := 0
  rF := witnessPontRF
  stateSubspace := ⊤
  kappa := norm
  rho1 := 1
  rho2 := 2
  C := 0
  d := fun _ ↦ 1
  c := fun s ↦ s ^ 2
  cF := 0

private lemma locallyLipschitzOn_sq_local : LocallyLipschitzOn (Set.Ici 0) (fun x : ℝ ↦ x ^ 2) := by
  intro x _
  refine ⟨⟨2 * (|x| + 1), by positivity⟩, Metric.ball x 1,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x one_pos),
    lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy hz
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
  have h1 : |y| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub y x]
  have h2 : |z| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub z x]
  have hsum : |y + z| ≤ 2 * (|x| + 1) := (abs_add_le y z).trans (by linarith)
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

private lemma witnessPontOCP_isRegular : witnessPontOCP.IsRegular := by
  rw [AnnularLinearOCP.isRegular_iff]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, zero_lt_one,
    fun M ↦ ⟨M, fun _ hx ↦ hx⟩, ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    convexOn_norm convex_univ, norm_nonneg, fun _ hu ↦ norm_pos_iff.mpr hu,
    ⟨zero_lt_one, by norm_num [witnessPontOCP]⟩, ?_, convexOn_pow 2,
    fun _ _ ↦ sq_nonneg _, fun _ hs ↦ sq_pos_of_pos hs, locallyLipschitzOn_sq_local⟩
  · change |‖x‖ - ‖y‖| ≤ (1 : ℝ) * dist x y; rw [one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  · refine ⟨WithLp.toLp 2 ![1], ?_⟩; rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
    have hnorm1 : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp
    refine ⟨by change 1 ≤ ‖_‖; linarith, by change ‖_‖ ≤ 2; linarith, fun _ ↦ by
      simp [witnessPontOCP]⟩

/-- Non-degenerate `Fin 2` witness showing that all hypotheses of
`lossless_convexification_of_pontryagin_transversality` are jointly inhabited for a **nonlinear**
running cost `P.c s = s ^ 2`, nontrivial affine terminal constraint `P.rF ≠ 0`, zero terminal
cost `P.cF = 0`, and strictly interior non-constant optimal slack `s_star t = (2 + t) / 2`. -/
theorem mainResults_lossless_pontryagin_witness_fin_two :
    ∃ (P : AnnularLinearOCP 2 1 2 1) (x0 : EuclideanSpace ℝ (Fin 2))
      (u_star : ℝ → EuclideanSpace ℝ (Fin 1)) (s_star : ℝ → ℝ) (p₀ : ℝ) (η : Fin 2 → ℝ),
      P.IsRegular ∧ P.stateSubspace = ⊤ ∧ P.C = 0 ∧ P.kappa = norm ∧
      P.rF ≠ 0 ∧ P.cF = 0 ∧ (∃ s ∈ Ioo P.rho1 P.rho2, P.c s ≠ s) ∧
      Matrix.IsControllable P.A P.B ∧ P.IsRelaxedFeasible x0 u_star s_star ∧ η ≠ 0 ∧
      (∀ t ∈ Ioo 0 P.T,
        IsMinOn (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
            inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η))) q.1 +
              p₀ * P.c q.2)
          { q : EuclideanSpace ℝ (Fin 1) × ℝ |
            ‖q.1‖ ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 }
          (u_star t, s_star t)) ∧
      (∀ t ∈ Ioo 0 P.T, P.kappa (u_star t) = s_star t) := by
  have hrF_ne : witnessPontOCP.rF ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (f (WithLp.toLp 2 ![0, 0])).ofLp 1) h0
    simp [witnessPontOCP, witnessPontRF] at hval
  have hc_nl : ∃ s ∈ Ioo witnessPontOCP.rho1 witnessPontOCP.rho2, witnessPontOCP.c s ≠ s :=
    ⟨3 / 2, ⟨by norm_num [witnessPontOCP], by norm_num [witnessPontOCP]⟩, by
      norm_num [witnessPontOCP]⟩
  have hctrl : Matrix.IsControllable witnessPontOCP.A witnessPontOCP.B := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    intro y _
    have hy : y = y 0 • ((witnessShiftA ^ 1 * witnessPontB) *ᵥ fun _ : Fin 1 ↦ 1) +
        y 1 • ((witnessShiftA ^ 0 * witnessPontB) *ᵥ fun _ : Fin 1 ↦ 1) := by
      ext i; fin_cases i <;>
        simp [witnessShiftA, witnessPontB, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hy]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 _))
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 _))
  let u_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![(2 + t) / 2]
  let s_star : ℝ → ℝ := fun t ↦ (2 + t) / 2
  have hu_cont : Continuous u_star := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    exact (continuous_const.add continuous_id).div_const 2
  have hs_cont : Continuous s_star := (continuous_const.add continuous_id).div_const 2
  have hT1 : witnessPontOCP.T = 1 := rfl
  have htraj_end : witnessPontOCP.stateTrajectory 0 u_star 1 = WithLp.toLp 2 ![7 / 12, 5 / 4] := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    simp only [WithLp.equiv_apply]
    rw [AnnularLinearOCP.stateTrajectory_ofLp, Matrix.linearVariationOfConstants_def]
    have hpc : IsPiecewiseContinuousOn (fun s ↦ witnessPontB *ᵥ (u_star s).ofLp) 0 1 :=
      (IsPiecewiseContinuousOn.of_continuousOn hu_cont.continuousOn).comp_continuousOn
        (mapsTo_univ _ _) isClosed_univ (continuous_matrix_mulVec_pair.comp
          (continuous_const.prodMk (PiLp.continuous_ofLp 2 _))).continuousOn
    have hfor : IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ (witnessPontB *ᵥ (u_star s).ofLp))
        volume 0 1 := by
      have hAB : IsPiecewiseContinuousOn
          (fun s ↦ witnessShiftA *ᵥ (witnessPontB *ᵥ (u_star s).ofLp)) 0 1 :=
        hpc.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
          (continuous_matrix_mulVec_pair.comp (continuous_const.prodMk continuous_id)).continuousOn
      rw [show (fun s ↦ NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ
          (witnessPontB *ᵥ (u_star s).ofLp)) = fun s ↦ (witnessPontB *ᵥ (u_star s).ofLp) +
            (1 - s) • (witnessShiftA *ᵥ (witnessPontB *ᵥ (u_star s).ofLp)) by
        ext s i; rw [witnessShiftOCP_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec]]
      exact (hpc.intervalIntegrable zero_le_one).add
        ((hAB.intervalIntegrable zero_le_one).continuousOn_smul
          (continuous_const.sub continuous_id).continuousOn)
    simp only [witnessPontOCP, sub_zero, WithLp.ofLp_zero, zero_add, add_zero, Matrix.mulVec_zero]
      at hfor ⊢
    ext i
    have hi : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ
        (witnessPontB *ᵥ (u_star s).ofLp)) i =
        ∫ s in (0 : ℝ)..1, (NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ
          (witnessPontB *ᵥ (u_star s).ofLp)) i := by
      let pi : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
      exact (pi.intervalIntegral_comp_comm hfor).symm
    rw [hi]
    fin_cases i <;> dsimp
    · have hfn : (fun s : ℝ ↦ (NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ
          (witnessPontB *ᵥ (u_star s).ofLp)) 0) = fun s ↦ 1 - s / 2 - s ^ 2 / 2 := by
        ext s; rw [witnessShiftOCP_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec]
        simp [witnessShiftA, witnessPontB, u_star, Matrix.mulVec, dotProduct]
        ring
      rw [hfn]
      have h1 : IntervalIntegrable (fun s : ℝ ↦ 1 - s / 2) volume 0 1 :=
        (continuous_const.sub (continuous_id.div_const 2)).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 / 2) volume 0 1 :=
        ((continuous_pow 2).div_const 2).intervalIntegrable 0 1
      have hdiv : IntervalIntegrable (fun s : ℝ ↦ s / 2) volume 0 1 :=
        (continuous_id.div_const 2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_sub intervalIntegrable_const hdiv,
        intervalIntegral.integral_const, intervalIntegral.integral_div,
        intervalIntegral.integral_div, integral_id]
      simp only [integral_pow, zero_pow (by decide : 2 + 1 ≠ 0), one_pow]
      norm_num
    · have hfn : (fun s : ℝ ↦ (NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ
          (witnessPontB *ᵥ (u_star s).ofLp)) 1) = fun s ↦ 1 + s / 2 := by
        ext s; rw [witnessShiftOCP_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec]
        simp [witnessShiftA, witnessPontB, u_star, Matrix.mulVec, dotProduct]
        ring
      have hdiv : IntervalIntegrable (fun s : ℝ ↦ s / 2) volume 0 1 :=
        (continuous_id.div_const 2).intervalIntegrable 0 1
      rw [hfn, intervalIntegral.integral_add intervalIntegrable_const hdiv,
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
      norm_num
  have hfeas : witnessPontOCP.IsRelaxedFeasible 0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff, hT1]
    refine ⟨.of_continuousOn hu_cont.continuousOn, .of_continuousOn hs_cont.continuousOn, ?_,
      fun _ _ ↦ Submodule.mem_top, fun t ht ↦ ?_⟩
    · rw [htraj_end]; simp [witnessPontOCP, witnessPontRF]
    · have hs_nonneg : 0 ≤ s_star t := by dsimp [s_star]; linarith [ht.1]
      refine ⟨⟨by dsimp [witnessPontOCP, s_star]; linarith [ht.1],
        by dsimp [witnessPontOCP, s_star]; linarith [ht.2]⟩,
        fun _ ↦ by simp [witnessPontOCP], ?_⟩
      change ‖u_star t‖ ≤ s_star t
      rw [← sq_le_sq₀ (norm_nonneg _) hs_nonneg, EuclideanSpace.norm_sq_eq]
      simp [u_star, s_star, abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2 + t)]
  let η : Fin 2 → ℝ := ![1, -3]
  have hη : η ≠ 0 := by intro h0; have := congrFun h0 0; simp [η] at this
  have hsw : ∀ t : ℝ,
      witnessPontOCP.Bᵀ *ᵥ (NormedSpace.exp ((witnessPontOCP.T - t) • witnessPontOCP.Aᵀ) *ᵥ η) =
        ![-(2 + t)] := fun t ↦ by
    have hexpT : NormedSpace.exp ((1 - t) • witnessShiftAᵀ) = 1 + (1 - t) • witnessShiftAᵀ := by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose, witnessShiftOCP_exp (1 - t),
        Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    change witnessPontBᵀ *ᵥ (NormedSpace.exp ((1 - t) • witnessShiftAᵀ) *ᵥ η) = _
    rw [hexpT, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i; fin_cases i
    simp [witnessPontB, witnessShiftA, η, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vecHead, Matrix.vecTail]
    ring
  have hmin : ∀ t ∈ Ioo 0 witnessPontOCP.T,
      IsMinOn (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          inner ℝ (WithLp.toLp 2 (witnessPontOCP.Bᵀ *ᵥ
            (NormedSpace.exp ((witnessPontOCP.T - t) • witnessPontOCP.Aᵀ) *ᵥ η))) q.1 +
            (1 : ℝ) * witnessPontOCP.c q.2)
        { q : EuclideanSpace ℝ (Fin 1) × ℝ |
          ‖q.1‖ ≤ q.2 ∧ witnessPontOCP.rho1 ≤ q.2 ∧ q.2 ≤ witnessPontOCP.rho2 }
        (u_star t, s_star t) := by
    intro t ht q hq
    rw [hsw t]
    simp only [Set.mem_ofPred_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_one, Fin.isValue, witnessPontOCP, one_mul, Matrix.cons_val_zero]
    have hq_nonneg : 0 ≤ q.2 := (norm_nonneg _).trans hq.1
    have hq_norm : (q.1.ofLp 0) ^ 2 ≤ q.2 ^ 2 := by
      have h1 : ‖q.1‖ ≤ q.2 := hq.1
      rw [← sq_le_sq₀ (norm_nonneg _) hq_nonneg, EuclideanSpace.norm_sq_eq] at h1
      simpa using h1
    have hq1_le : q.1.ofLp 0 ≤ q.2 := by nlinarith [hq_norm, hq_nonneg]
    have h2t_pos : 0 ≤ 2 + t := by linarith [ht.1]
    have hmul : -(2 + t) * q.2 ≤ -(2 + t) * q.1.ofLp 0 := by nlinarith
    dsimp [u_star, s_star]
    nlinarith [sq_nonneg (q.2 - (2 + t) / 2)]
  obtain ⟨_, hsat, _⟩ := lossless_convexification_of_pontryagin_transversality
    witnessPontOCP_isRegular rfl rfl rfl hctrl hfeas 1 hη hmin
  refine ⟨witnessPontOCP, 0, u_star, s_star, 1, η, witnessPontOCP_isRegular, rfl, rfl, rfl,
    hrF_ne, rfl, hc_nl, hctrl, hfeas, hη, hmin, fun t ht ↦ ?_⟩
  refine (hsat t ht ?_).1
  rw [hsw t]
  intro h0
  have := congrFun h0 0
  simp at this
  linarith [ht.1]

end LosslessConvexification

end Papers.arxiv_2607_12109
