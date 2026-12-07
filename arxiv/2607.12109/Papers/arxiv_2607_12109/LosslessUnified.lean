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
public import Papers.arxiv_2607_12109.LosslessRecovery
public import Papers.arxiv_2607_12109.ProblemSetup

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derived Pontryagin Principle and Friend-Subspace Switching Nonvanishing

Derives Pontryagin's Maximum Principle directly from `P.IsRelaxedOptimal` (`Problem_Setup.tex`,
`arXiv:2607.12109v1`, Theorem 2.2), complementing `LosslessFeedback.lean` (unified lossless
recovery and feedback-friend `F ≠ 0` extensions):

1. `finite_zeros_friend_adjoint_switching`: real-analytic nonvanishing of the friend switching
   function `(P.B * G)ᵀ *ᵥ (exp((b - t) • Aᵀ) *ᵥ η)` under `∃ z ∈ R_G, η ⬝ᵥ z ≠ 0`.
2. `IsFriendControlSlackPair`: `G`-coset perturbation class around `(u_star, s_star)`.
3. `pontryagin_necessary_of_isRelaxedOptimal`: applies finite-dimensional convex separation in
   `(P.rF.linear '' R_G) × ℝ` to derive multipliers `0 ≤ p₀`, `ν ∈ P.rF.linear '' R_G`
   (`ν ≠ 0 ∨ 0 < p₀`), the integral Pontryagin variational inequality, pointwise `G`-coset
   Hamiltonian minimization, and the switching-zero condition at every unsaturated interior
   continuity point — for arbitrary linear `P.stateSubspace`, `G`, `P.rF`, `P.C`, `P.kappa`,
   `P.c`, and `P.cF`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_12109

section Helpers

private lemma linearMap_apply_eq_dotProduct' {dx : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) →ₗ[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin dx)) :
    f y = (fun i : Fin dx ↦ f (EuclideanSpace.single i 1)) ⬝ᵥ y.ofLp := by
  have hy : y = ∑ i : Fin dx, y.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hy, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, mul_comm]

private lemma exp_add_mul_exp' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp (t • A) = NormedSpace.exp ((s + t) • A) := by
  rw [add_smul]
  exact (Matrix.exp_add_of_commute (s • A) (t • A)
    (((Commute.refl A).smul_left s).smul_right t)).symm

private lemma dotProduct_exp_mulVec_B' {dx du : ℕ} (A : Matrix (Fin dx) (Fin dx) ℝ)
    (B : Matrix (Fin dx) (Fin du) ℝ) (q : Fin dx → ℝ) (T s : ℝ) (v : Fin du → ℝ) :
    q ⬝ᵥ (NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ v)) =
      (Bᵀ *ᵥ (NormedSpace.exp ((T - s) • Aᵀ) *ᵥ q)) ⬝ᵥ v := by
  have hexp_t : (NormedSpace.exp ((T - s) • A))ᵀ = NormedSpace.exp ((T - s) • Aᵀ) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hexp_t,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma continuous_exp_smul' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma continuous_matrix_mulVec_pair' {p q : ℕ} :
    Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ z.1 *ᵥ z.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ ∑ j : Fin q, z.1 i j * z.2 j
  fun_prop

private lemma pow_mulVec_mem_reachableSubmodule' {dx du : ℕ}
    (A : Matrix (Fin dx) (Fin dx) ℝ) (B : Matrix (Fin dx) (Fin du) ℝ)
    {z : Fin dx → ℝ} (hz : z ∈ Matrix.reachableSubmodule A B) :
    ∀ k : ℕ, (A ^ k) *ᵥ z ∈ Matrix.reachableSubmodule A B
  | 0 => by simpa using hz
  | k + 1 => by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact Matrix.map_mulVecLin_reachableSubmodule_le A B
        ⟨(A ^ k) *ᵥ z, pow_mulVec_mem_reachableSubmodule' A B hz k, rfl⟩

private lemma exp_smul_mulVec_mem_reachableSubmodule' {dx du : ℕ}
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
  exact R.smul_mem _ (R.smul_mem _ (pow_mulVec_mem_reachableSubmodule' A B hz k))

private lemma integral_mem_euclideanSubmodule' {dx : ℕ}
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

private lemma intervalIntegrable_exp_mulVec' {dx : ℕ} (A : Matrix (Fin dx) (Fin dx) ℝ)
    {f : ℝ → Fin dx → ℝ} {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hf : IntervalIntegrable f volume 0 T) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) volume 0 t := by
  have hf_sub := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  have hM : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) (uIcc 0 t) :=
    ((continuous_exp_smul' A).comp (continuous_const.sub continuous_id)).continuousOn
  classical
  have heq : (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) = ∑ r : Fin dx, ∑ c : Fin dx,
      fun s ↦ NormedSpace.exp ((t - s) • A) r c • Pi.single r (f s c) := by
    ext s r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun r _ ↦ IntervalIntegrable.sum Finset.univ
    fun c _ ↦ ?_
  let L : (Fin dx → ℝ) →L[ℝ] (Fin dx → ℝ) :=
    (LinearMap.single ℝ (fun _ : Fin dx ↦ ℝ) r).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) c)
  have hMrc : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • A) r c) (uIcc 0 t) :=
    ((continuous_apply c).comp
      (continuous_apply r : Continuous fun N : Matrix (Fin dx) (Fin dx) ℝ ↦ N r)).comp_continuousOn
        hM
  have hLint : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : Fin dx ↦ ℝ) r (f s c))
      volume 0 t := ⟨L.integrable_comp hf_sub.1, L.integrable_comp hf_sub.2⟩
  exact hLint.continuousOn_smul hMrc

private lemma isPiecewiseContinuousOn_smul_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {a b : ℝ} (c : ℝ) (hu : IsPiecewiseContinuousOn u a b) :
    IsPiecewiseContinuousOn (fun t ↦ c • u t) a b := by
  rw [isPiecewiseContinuousOn_iff] at hu ⊢
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hu.1
    refine Metric.isBounded_iff.mpr ⟨|c| * R, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    obtain ⟨t₁, ht₁, rfl⟩ := hy₁
    obtain ⟨t₂, ht₂, rfl⟩ := hy₂
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hR (mem_image_of_mem _ ht₁) (mem_image_of_mem _ ht₂))
      (abs_nonneg c)
  · obtain ⟨F, hF⟩ := hu.2
    exact ⟨F, continuousOn_const.smul hF⟩

private lemma isPiecewiseContinuousOn_sub_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : ℝ → E} {a b : ℝ}
    (hu : IsPiecewiseContinuousOn u a b) (hv : IsPiecewiseContinuousOn v a b) :
    IsPiecewiseContinuousOn (fun t ↦ u t - v t) a b := by
  have heq : (fun t ↦ u t - v t) = fun t ↦ u t + (-1 : ℝ) • v t := by
    ext t; simp [sub_eq_add_neg]
  rw [heq]
  exact hu.add (isPiecewiseContinuousOn_smul_local (-1 : ℝ) hv)

private lemma affineMap_affine_combo {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (x y : E) {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a • f x + b • f y := by
  have hb : b = 1 - a := by linarith
  have hline : a • x + b • y = AffineMap.lineMap y x a := by
    rw [AffineMap.lineMap_apply_module, hb]; abel
  rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hb]; abel

private lemma isPiecewiseContinuousOn_replace_Icc {E : Type*} [NormedAddCommGroup E]
    {u w : ℝ → E} {a b c d : ℝ} (hu : IsPiecewiseContinuousOn u a b)
    (hw : ContinuousOn w (Icc c d)) :
    IsPiecewiseContinuousOn (fun t ↦ if t ∈ Icc c d then w t else u t) a b := by
  classical
  have hbdd_w : Bornology.IsBounded (w '' Icc c d) :=
    (isCompact_Icc.image_of_continuousOn hw).isBounded
  obtain ⟨F, hF⟩ := hu.2
  refine ⟨(hbdd_w.union hu.1).subset ?_, F ∪ {c, d}, fun t ht ↦ ?_⟩
  · rintro _ ⟨t, ht_ab, rfl⟩
    by_cases hmem : t ∈ Icc c d
    · exact Or.inl ⟨t, hmem, (ite_eq_left hmem).symm⟩
    · exact Or.inr ⟨t, ht_ab, (ite_eq_right hmem).symm⟩
  · by_cases hmem : t ∈ Ioo c d
    · have hev : (fun s ↦ if s ∈ Icc c d then w s else u s) =ᶠ[𝓝 t] w := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
        exact ite_eq_left (Ioo_subset_Icc_self hs)
      exact ((hw.continuousAt (Icc_mem_nhds hmem.1 hmem.2)).congr hev.symm).continuousWithinAt
    · have hnot : t ∉ Icc c d := fun hcd ↦
        hmem ⟨lt_of_le_of_ne hcd.1 (fun h ↦ ht.2 (Finset.mem_coe.mpr (by simp [h]))),
          lt_of_le_of_ne hcd.2 (fun h ↦ ht.2 (Finset.mem_coe.mpr (by simp [h])))⟩
      have hev : (fun s ↦ if s ∈ Icc c d then w s else u s) =ᶠ[𝓝 t] u := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with s hs
        exact ite_eq_right hs
      have hF' : ContinuousOn u (Icc a b \ ((F ∪ {c, d} : Finset ℝ) : Set ℝ)) :=
        hF.mono (sdiff_le_sdiff_left fun x hx ↦
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hx)))
      exact (hF' t ht).congr_of_eventuallyEq (EventuallyEq.filter_mono hev nhdsWithin_le_nhds)
        (ite_eq_right hnot)

private lemma integral_Icc_indicator_eq_intervalIntegral' {a b T : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (f : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..T, (Icc a b).indicator f s = ∫ s in a..b, f s := by
  have hT : 0 ≤ T := (ha.le.trans hab).trans hb
  have hsub : Ioc (0 : ℝ) T ∩ Icc a b = Icc a b := by
    ext s; simp only [mem_inter_iff, mem_Ioc, mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ha.trans_le h.1, h.2.trans hb⟩, h⟩⟩
  rw [intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Icc,
    hsub, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]

private lemma nonneg_at_of_nonneg_integral_Icc {t₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) {g : ℝ → ℝ}
    (hg_cont : ContinuousAt g t₀)
    (hg_int : ∀ δ ∈ Ioo 0 δ₀, IntervalIntegrable g volume (t₀ - δ) (t₀ + δ))
    (h_nonneg : ∀ δ ∈ Ioo 0 δ₀, 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), g t) :
    0 ≤ g t₀ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ t in 𝓝 t₀, g t ≤ g t₀ + ε :=
    hg_cont.tendsto.eventually (Iic_mem_nhds (by linarith))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min (r / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hδ₀)
  have hδ_lt : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have hsub_r : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), g t ≤ g t₀ + ε := fun t ht ↦ by
    apply hr
    rw [Real.dist_eq, abs_lt]
    have h1 : δ ≤ r / 2 := min_le_left _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hle := intervalIntegral.integral_mono_on (by linarith : t₀ - δ ≤ t₀ + δ)
    (hg_int δ ⟨hδ_pos, hδ_lt⟩) intervalIntegrable_const hsub_r
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have h0 : 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), g t := h_nonneg δ ⟨hδ_pos, hδ_lt⟩
  have hdiff : t₀ + δ - (t₀ - δ) = 2 * δ := by ring
  rw [hdiff] at hle
  have hprod : 0 ≤ (2 * δ) * (g t₀ + ε) := h0.trans hle
  exact nonneg_of_mul_nonneg_right hprod (by linarith)

private lemma exists_ne_zero_inner_nonneg_of_not_mem_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (h0_not : (0 : E) ∉ K) (h0_clos : (0 : E) ∈ closure K) :
    ∃ ψ ∈ Submodule.span ℝ K, ψ ≠ 0 ∧ ∀ y ∈ K, 0 ≤ inner ℝ ψ y := by
  let S : Submodule ℝ E := Submodule.span ℝ K
  have haff_le : affineSpan ℝ K ≤ S.toAffineSubspace :=
    affineSpan_le.mpr Submodule.subset_span
  have haff_closed : IsClosed (affineSpan ℝ K : Set E) :=
    AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ K)
  have h0_aff : (0 : E) ∈ affineSpan ℝ K :=
    (haff_closed.closure_subset_iff.mpr (subset_affineSpan ℝ K)) h0_clos
  have hS_le_aff : (S : Set E) ⊆ (affineSpan ℝ K : Set E) := by
    have hdir : S ≤ (affineSpan ℝ K).direction := by
      refine Submodule.span_le.mpr fun y hy ↦ ?_
      simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hy) h0_aff
    intro x hx
    have hx' : x ∈ (affineSpan ℝ K).direction := hdir hx
    simpa using AffineSubspace.vadd_mem_of_mem_direction hx' h0_aff
  have hint_ne : (interior (((↑) : S → E) ⁻¹' K)).Nonempty := by
    obtain ⟨x, hx⟩ := hK_ne.intrinsicInterior hK_conv
    rw [mem_intrinsicInterior] at hx
    obtain ⟨y, hy_int, rfl⟩ := hx
    let e : affineSpan ℝ K ≃ₜ S :=
      { toFun := fun z ↦ ⟨z.1, haff_le z.2⟩
        invFun := fun z ↦ ⟨z.1, hS_le_aff z.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
        continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
    have hpre : e.symm ⁻¹' (((↑) : affineSpan ℝ K → E) ⁻¹' K) = (((↑) : S → E) ⁻¹' K) := by
      ext z; rfl
    refine ⟨e y, ?_⟩
    rw [← hpre, ← e.symm.preimage_interior]
    simpa [Set.mem_preimage] using hy_int
  let KS : Set S := ((↑) : S → E) ⁻¹' K
  have hKS_conv : Convex ℝ KS := hK_conv.linear_preimage S.subtype
  have h0_not_KS : (0 : S) ∉ KS := fun h ↦ h0_not h
  have h0_not_int : (0 : S) ∉ interior KS := fun h ↦ h0_not_KS (interior_subset h)
  obtain ⟨f, hf_ne, hf_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hKS_conv h0_not_int hint_ne
  let ψS : S := (InnerProductSpace.toDual ℝ S).symm (-f)
  have hψS_ne : ψS ≠ 0 := by
    intro h0
    apply hf_ne
    have : -f = 0 := by
      simpa [ψS] using congrArg (InnerProductSpace.toDual ℝ S) h0
    exact neg_eq_zero.mp this
  refine ⟨(ψS : E), ψS.2, fun h0 ↦ hψS_ne (Subtype.ext h0), fun y hy ↦ ?_⟩
  let yS : S := ⟨y, Submodule.subset_span hy⟩
  have hyS : yS ∈ KS := hy
  have hle0 : f yS ≤ f (0 : S) := hf_le yS hyS
  rw [map_zero] at hle0
  have hinner : inner ℝ (ψS : E) y = (-f) yS := by
    change inner ℝ ψS yS = (-f) yS
    have hdual := congrArg (fun g : StrongDual ℝ S ↦ g yS)
      ((InnerProductSpace.toDual ℝ S).apply_symm_apply (-f))
    simp [ψS]
  change 0 ≤ inner ℝ (ψS : E) y
  rw [hinner, neg_apply, neg_nonneg]
  exact hle0

end Helpers

section AnalyticNonvanishing

private lemma hasDerivAt_exp_smul_mulVec_transpose {dx : ℕ} (A : Matrix (Fin dx) (Fin dx) ℝ)
    (η : Fin dx → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Aᵀ) *ᵥ η)
      (Aᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ η)) s := by
  simpa [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec Aᵀ η s

private lemma pow_transpose_mulVec_eq_zero_of_exp_zero {dx du : ℕ}
    (A : Matrix (Fin dx) (Fin dx) ℝ) (B : Matrix (Fin dx) (Fin du) ℝ)
    (η : Fin dx → ℝ) (hzero : ∀ s : ℝ, Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ η) = 0) :
    ∀ k : ℕ, ∀ s : ℝ, Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ η)) = 0
  | 0, s => by simpa using hzero s
  | k + 1, s => by
      let g : ℝ → (Fin du → ℝ) := fun t ↦ Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ η))
      let L : (Fin dx → ℝ) →L[ℝ] (Fin du → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ v)
            map_add' := fun u v ↦ by simp [Matrix.mulVec_add]
            map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul] }
      have hderiv : HasDerivAt g (L (Aᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ η))) s :=
        L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_mulVec_transpose A η s)
      have hconst : g = 0 := funext (pow_transpose_mulVec_eq_zero_of_exp_zero A B η hzero k)
      have h0 : HasDerivAt g 0 s := by rw [hconst]; exact hasDerivAt_const s 0
      have heq := hderiv.unique h0
      have hmul : (Aᵀ ^ (k + 1)) *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ η) =
          (Aᵀ ^ k) *ᵥ (Aᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ η)) := by
        rw [pow_succ, ← Matrix.mulVec_mulVec]
      rw [hmul]
      exact heq

/-- **Friend-subspace real-analytic switching nonvanishing**: if `η` is non-orthogonal to
`Matrix.reachableSubmodule A B`, then `t ↦ Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η)` has
only finitely many zeros in `[a, b]`. -/
theorem finite_zeros_friend_adjoint_switching {dx du : ℕ}
    {A : Matrix (Fin dx) (Fin dx) ℝ} {B : Matrix (Fin dx) (Fin du) ℝ}
    {η : Fin dx → ℝ} (hη : ∃ z ∈ Matrix.reachableSubmodule A B, η ⬝ᵥ z ≠ 0) (a b : ℝ) :
    ({t ∈ Set.Icc a b | Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η) = 0}).Finite := by
  let f : ℝ → (Fin du → ℝ) := fun t ↦ Bᵀ *ᵥ (NormedSpace.exp ((b - t) • Aᵀ) *ᵥ η)
  let L : Matrix (Fin dx) (Fin dx) ℝ →L[ℝ] (Fin du → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ Bᵀ *ᵥ (X *ᵥ η)
        map_add' := fun X Y ↦ by simp [Matrix.add_mulVec, Matrix.mulVec_add]
        map_smul' := fun c X ↦ by simp [Matrix.smul_mulVec, Matrix.mulVec_smul] }
  have hf_an : AnalyticOnNhd ℝ f Set.univ := fun t _ ↦ by
    have harg : AnalyticAt ℝ (fun s : ℝ ↦ (b - s) • Aᵀ) t :=
      (analyticAt_const.sub analyticAt_id).smul analyticAt_const
    have hexp : AnalyticAt ℝ (NormedSpace.exp : Matrix (Fin dx) (Fin dx) ℝ →
        Matrix (Fin dx) (Fin dx) ℝ) ((b - t) • Aᵀ) :=
      NormedSpace.exp_analytic ((b - t) • Aᵀ)
    exact (L.analyticAt _).comp (hexp.comp (f := fun s : ℝ ↦ (b - s) • Aᵀ) harg)
  rcases hf_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hne
  · have hzero_s : ∀ s : ℝ, Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ η) = 0 := fun s ↦ by
      have hs := hzero (Set.mem_univ (b - s))
      simpa [f] using hs
    have hpow := pow_transpose_mulVec_eq_zero_of_exp_zero A B η hzero_s
    have hkill : ∀ k : ℕ, ∀ v : Fin du → ℝ, η ⬝ᵥ ((A ^ k * B) *ᵥ v) = 0 := fun k v ↦ by
      have hk := hpow k 0
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hk
      calc η ⬝ᵥ ((A ^ k * B) *ᵥ v) = (η ᵥ* (A ^ k * B)) ⬝ᵥ v := by
            rw [Matrix.dotProduct_mulVec]
        _ = ((A ^ k * B)ᵀ *ᵥ η) ⬝ᵥ v := by
            rw [← Matrix.mulVec_transpose]
        _ = (Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ η)) ⬝ᵥ v := by
            rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hk, zero_dotProduct]
    have hreach_zero : ∀ z ∈ Matrix.reachableSubmodule A B, η ⬝ᵥ z = 0 := by
      intro z hz
      have hle : Matrix.reachableSubmodule A B ≤
          LinearMap.ker (LinearMap.mk₂ ℝ (fun u v : Fin dx → ℝ ↦ u ⬝ᵥ v)
            (fun _ _ _ ↦ add_dotProduct _ _ _)
            (fun _ _ _ ↦ smul_dotProduct _ _ _)
            (fun _ _ _ ↦ dotProduct_add _ _ _)
            (fun _ _ _ ↦ dotProduct_smul _ _ _) η) := by
        refine iSup_le fun k ↦ ?_
        rintro _ ⟨w, rfl⟩
        exact hkill k w
      exact hle hz
    obtain ⟨z, hzR, hne_z⟩ := hη
    exact False.elim (hne_z (hreach_zero z hzR))
  · have hcod : {t : ℝ | f t ≠ 0} ∈ Filter.codiscreteWithin (Set.Icc a b) :=
      Filter.codiscreteWithin_mono (Set.subset_univ (Set.Icc a b)) hne
    have hfin : (Set.Icc a b \ {t : ℝ | f t ≠ 0}).Finite :=
      isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hcod
    have heq : {t ∈ Set.Icc a b | f t = 0} = Set.Icc a b \ {t : ℝ | f t ≠ 0} := by
      ext t; simp
    simpa only [f] using heq ▸ hfin

end AnalyticNonvanishing

section PontryaginDerived

/-- Friend-coset relaxed perturbation class around `u_star`: `(u, s)` is piecewise continuous on
`[0, P.T]`, takes values in the lifted convexified constraint set `Ω̂`, and satisfies
`u t - u_star t ∈ im(G)` everywhere on `[0, P.T]`. -/
@[expose]
def IsFriendControlSlackPair {dx du dr m : ℕ} (P : AnnularLinearOCP dx du dr m)
    (G : Matrix (Fin du) (Fin du) ℝ) (u_star : ℝ → EuclideanSpace ℝ (Fin du))
    (u : ℝ → EuclideanSpace ℝ (Fin du)) (s : ℝ → ℝ) : Prop :=
  IsPiecewiseContinuousOn u 0 P.T ∧ IsPiecewiseContinuousOn s 0 P.T ∧
    (∀ t ∈ Icc 0 P.T, s t ∈ Icc P.rho1 P.rho2 ∧
      (∀ j : Fin m, (P.C *ᵥ (u t).ofLp) j ≤ P.d j) ∧ P.kappa (u t) ≤ s t) ∧
    (∀ t ∈ Icc 0 P.T, ∃ v : Fin du → ℝ, u t - u_star t = WithLp.toLp 2 (G *ᵥ v))

private lemma isFriendControlSlackPair_self {dx du dr m : ℕ}
    {P : AnnularLinearOCP dx du dr m} (G : Matrix (Fin du) (Fin du) ℝ)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} (hfeas : P.IsRelaxedFeasible x0 u_star s_star) :
    IsFriendControlSlackPair P G u_star u_star s_star :=
  ⟨hfeas.1, hfeas.2.1, hfeas.2.2.2.2, fun _ _ ↦ ⟨0, by simp⟩⟩

private lemma isFriendControlSlackPair_convex_combo {dx du dr m : ℕ}
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) (G : Matrix (Fin du) (Fin du) ℝ)
    {u_star u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin du)} {s₁ s₂ : ℝ → ℝ}
    (h1 : IsFriendControlSlackPair P G u_star u₁ s₁)
    (h2 : IsFriendControlSlackPair P G u_star u₂ s₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFriendControlSlackPair P G u_star (fun t ↦ a • u₁ t + b • u₂ t)
      (fun t ↦ a • s₁ t + b • s₂ t) := by
  refine ⟨(isPiecewiseContinuousOn_smul_local a h1.1).add
      (isPiecewiseContinuousOn_smul_local b h2.1),
    (isPiecewiseContinuousOn_smul_local a h1.2.1).add
      (isPiecewiseContinuousOn_smul_local b h2.2.1),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1t := h1.2.2.1 t ht
    have h2t := h2.2.2.1 t ht
    refine ⟨⟨?_, ?_⟩, fun j ↦ ?_, ?_⟩
    · change P.rho1 ≤ a * s₁ t + b * s₂ t
      calc P.rho1 = (a + b) * P.rho1 := by rw [hab, one_mul]
        _ = a * P.rho1 + b * P.rho1 := by ring
        _ ≤ a * s₁ t + b * s₂ t := add_le_add
            (mul_le_mul_of_nonneg_left h1t.1.1 ha) (mul_le_mul_of_nonneg_left h2t.1.1 hb)
    · change a * s₁ t + b * s₂ t ≤ P.rho2
      calc a * s₁ t + b * s₂ t ≤ a * P.rho2 + b * P.rho2 := add_le_add
            (mul_le_mul_of_nonneg_left h1t.1.2 ha) (mul_le_mul_of_nonneg_left h2t.1.2 hb)
        _ = (a + b) * P.rho2 := by ring
        _ = P.rho2 := by rw [hab, one_mul]
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * (P.C *ᵥ (u₁ t).ofLp) j + b * (P.C *ᵥ (u₂ t).ofLp) j ≤
            a * P.d j + b * P.d j := add_le_add
              (mul_le_mul_of_nonneg_left (h1t.2.1 j) ha)
              (mul_le_mul_of_nonneg_left (h2t.2.1 j) hb)
        _ = (a + b) * P.d j := by ring
        _ = P.d j := by rw [hab, one_mul]
    · have hconv := hP.convexOn_kappa.2 (mem_univ (u₁ t)) (mem_univ (u₂ t)) ha hb hab
      change P.kappa (a • u₁ t + b • u₂ t) ≤ a * s₁ t + b * s₂ t
      simp only [smul_eq_mul] at hconv
      exact hconv.trans (add_le_add
        (mul_le_mul_of_nonneg_left h1t.2.2 ha) (mul_le_mul_of_nonneg_left h2t.2.2 hb))
  · obtain ⟨v₁, hv₁⟩ := h1.2.2.2 t ht
    obtain ⟨v₂, hv₂⟩ := h2.2.2.2 t ht
    refine ⟨a • v₁ + b • v₂, ?_⟩
    have hsub : (a • u₁ t + b • u₂ t) - u_star t =
        a • (u₁ t - u_star t) + b • (u₂ t - u_star t) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hu_eq : (a + b) * (u_star t).ofLp i = (u_star t).ofLp i := by rw [hab, one_mul]
      linarith
    rw [hsub, hv₁, hv₂, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext i; simp

private lemma stateTrajectory_sub_mem_reachable_of_friend {dx du dr m : ℕ}
    {P : AnnularLinearOCP dx du dr m} (hT : 0 ≤ P.T) (G : Matrix (Fin du) (Fin du) ℝ)
    (x0 : EuclideanSpace ℝ (Fin dx)) {u_star u : ℝ → EuclideanSpace ℝ (Fin du)}
    (hu_star : IsPiecewiseContinuousOn u_star 0 P.T) (hu : IsPiecewiseContinuousOn u 0 P.T)
    (hG : ∀ t ∈ Icc 0 P.T, ∃ v : Fin du → ℝ, u t - u_star t = WithLp.toLp 2 (G *ᵥ v))
    {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.stateTrajectory x0 u t - P.stateTrajectory x0 u_star t ∈
      Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
        (Matrix.reachableSubmodule P.A (P.B * G)) := by
  let δu : ℝ → EuclideanSpace ℝ (Fin du) := fun s ↦ u s - u_star s
  have hδu_pc : IsPiecewiseContinuousOn δu 0 P.T :=
    isPiecewiseContinuousOn_sub_local hu hu_star
  have hu_eq : (fun s ↦ u_star s + δu s) = u := by ext s i; simp [δu]
  have hdiff := P.stateTrajectory_add_sub_eq x0 hT hu_star hδu_pc t ht
  rw [hu_eq] at hdiff
  let Ft : ℝ → Fin dx → ℝ := fun s ↦ NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp)
  have hBδ_int : IntervalIntegrable (fun s ↦ P.B *ᵥ (δu s).ofLp) volume 0 P.T := by
    have hpcB : IsPiecewiseContinuousOn (fun s ↦ P.B *ᵥ (δu s).ofLp) 0 P.T :=
      hδu_pc.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        ((continuous_matrix_mulVec_pair'.comp (continuous_const.prodMk
          (PiLp.continuous_ofLp 2 _))).continuousOn)
    exact hpcB.intervalIntegrable hT
  have hFt_int : IntervalIntegrable Ft volume 0 t :=
    intervalIntegrable_exp_mulVec' P.A hT ht hBδ_int
  have hFt_mem : ∀ s, WithLp.toLp 2 (if s ∈ Icc 0 P.T then Ft s else 0) ∈
      Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
        (Matrix.reachableSubmodule P.A (P.B * G)) := fun s ↦ by
    by_cases hs : s ∈ Icc 0 P.T
    · simp only [ite_eq_left hs]
      obtain ⟨v, hv⟩ := hG s hs
      refine ⟨Ft s, ?_, rfl⟩
      change NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp) ∈
        Matrix.reachableSubmodule P.A (P.B * G)
      have hδv : (δu s).ofLp = G *ᵥ v := by simpa [δu] using congrArg WithLp.ofLp hv
      rw [hδv, Matrix.mulVec_mulVec _ P.B G]
      exact exp_smul_mulVec_mem_reachableSubmodule' P.A (P.B * G) (t - s)
        (Matrix.mulVec_mem_reachableSubmodule P.A (P.B * G) v)
    · simp only [ite_eq_right hs]
      exact Submodule.zero_mem _
  have hFt_ind_int : IntervalIntegrable (fun s ↦ if s ∈ Icc 0 P.T then Ft s else 0) volume 0 t :=
    hFt_int.congr (fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      exact (ite_eq_left ⟨hs.1.le, hs.2.trans ht.2⟩).symm)
  have h_eq_toLp :
      P.stateTrajectory x0 u t - P.stateTrajectory x0 u_star t =
        WithLp.toLp 2 (∫ s in (0 : ℝ)..t, if s ∈ Icc 0 P.T then Ft s else 0) := by
    apply WithLp.ofLp_injective
    rw [hdiff]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact (ite_eq_left ⟨hs.1, hs.2.trans ht.2⟩).symm
  rw [h_eq_toLp]
  exact integral_mem_euclideanSubmodule' _ hFt_ind_int hFt_mem

private lemma intervalIntegrable_c_comp_of_isPiecewiseContinuousOn {dx du dr m : ℕ}
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) {s : ℝ → ℝ}
    (hs_pc : IsPiecewiseContinuousOn s 0 P.T) (hs_nonneg : ∀ t ∈ Icc 0 P.T, 0 ≤ s t) :
    IntervalIntegrable (fun t ↦ P.c (s t)) volume 0 P.T := by
  have hc_pc : IsPiecewiseContinuousOn (P.c ∘ s) 0 P.T :=
    hs_pc.comp_continuousOn (fun t ht ↦ hs_nonneg t ht) isClosed_Ici hP.continuousOn_c
  exact hc_pc.intervalIntegrable hP.T_pos.le

/-- **Pontryagin Maximum Principle derived from `P.IsRelaxedOptimal`**: for any regular
`AnnularLinearOCP`, any friend matrix `G` whose reachable subspace lies in `P.stateSubspace`,
and any relaxed-optimal pair `(u_star, s_star)`, finite-dimensional convex separation in the
reachable terminal-constraint subspace produces multipliers `0 ≤ p₀` and
`ν ∈ P.rF.linear '' reachableSubmoduleEuclidean P.A (P.B * G)` with `ν ≠ 0 ∨ 0 < p₀` such that,
for the terminal adjoint
`η_vec i := inner ℝ ν (P.rF.linear (single i 1)) + p₀ * P.cF.linear (single i 1)`:
1. The **integral Pontryagin variational inequality** holds over all `G`-coset feasible `(u, s)`;
2. **Pointwise Hamiltonian minimization** holds at every joint interior continuity point `t₀`
   where either `Function.Surjective G.mulVec` (e.g. `G = 1` when `P.stateSubspace = ⊤`) or
   `u_star` is locally constant near `t₀` (e.g. piecewise-constant digital controls);
3. The **switching-zero condition** `(P.B * G)ᵀ *ᵥ (exp((P.T - t₀) • P.Aᵀ) *ᵥ η_vec) = 0` holds at
   every unsaturated interior continuity point `t₀` where `P.C * G = 0` or `C u_star t₀ < d`. -/
theorem pontryagin_necessary_of_isRelaxedOptimal
    {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (G : Matrix (Fin du) (Fin du) ℝ)
    (hsub : Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * G)) ≤ P.stateSubspace)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} (hopt : P.IsRelaxedOptimal x0 u_star s_star) :
    ∃ (p₀ : ℝ) (ν : EuclideanSpace ℝ (Fin dr)),
      0 ≤ p₀ ∧
      ν ∈ Submodule.map P.rF.linear
        (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
          (Matrix.reachableSubmodule P.A (P.B * G))) ∧
      (ν ≠ 0 ∨ 0 < p₀) ∧
      (let η_vec : Fin dx → ℝ := fun i ↦
         inner ℝ ν (P.rF.linear (EuclideanSpace.single i 1)) +
           p₀ * P.cF.linear (EuclideanSpace.single i 1)
       let adj : ℝ → EuclideanSpace ℝ (Fin du) := fun t ↦
         WithLp.toLp 2 (P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η_vec))
       (∀ u s, IsFriendControlSlackPair P G u_star u s →
         0 ≤ ∫ t in (0 : ℝ)..P.T,
           (inner ℝ (adj t) (u t - u_star t) + p₀ * (P.c (s t) - P.c (s_star t)))) ∧
       (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
         (Function.Surjective G.mulVec ∨ u_star =ᶠ[𝓝 t₀] fun _ ↦ u_star t₀) →
         IsMinOn (fun q : EuclideanSpace ℝ (Fin du) × ℝ ↦
             inner ℝ (adj t₀) q.1 + p₀ * P.c q.2)
           { q : EuclideanSpace ℝ (Fin du) × ℝ |
             (∃ v : Fin du → ℝ, q.1 = u_star t₀ + WithLp.toLp 2 (G *ᵥ v)) ∧
               P.kappa q.1 ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 ∧
               ∀ j : Fin m, (P.C *ᵥ q.1.ofLp) j ≤ P.d j }
           (u_star t₀, s_star t₀)) ∧
       (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
         P.kappa (u_star t₀) < s_star t₀ →
         (P.C * G = 0 ∨ ∀ j : Fin m, (P.C *ᵥ (u_star t₀).ofLp) j < P.d j) →
         (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec) = 0)) := by
  classical
  have hT_le : 0 ≤ P.T := hP.T_pos.le
  have hfeas := hopt.1
  let R_G : Submodule ℝ (EuclideanSpace ℝ (Fin dx)) :=
    Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * G))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin dr)) := Submodule.map P.rF.linear R_G
  let H := WithLp 2 (EuclideanSpace ℝ (Fin dr) × ℝ)
  let K : Set H :=
    { z : H | ∃ (u : ℝ → EuclideanSpace ℝ (Fin du)) (s : ℝ → ℝ) (ε : ℝ),
      IsFriendControlSlackPair P G u_star u s ∧ 0 < ε ∧
      z = WithLp.toLp 2 (P.rF (P.stateTrajectory x0 u P.T),
        P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star + ε) }
  have hK_conv : Convex ℝ K := by
    rintro z₁ ⟨u₁, s₁, ε₁, h1, hε₁, rfl⟩ z₂ ⟨u₂, s₂, ε₂, h2, hε₂, rfl⟩ a b ha hb hab
    let uθ := fun t ↦ a • u₁ t + b • u₂ t
    let sθ := fun t ↦ a • s₁ t + b • s₂ t
    have hθ := isFriendControlSlackPair_convex_combo hP G h1 h2 ha hb hab
    have htraj_aff : P.stateTrajectory x0 uθ P.T =
        a • P.stateTrajectory x0 u₁ P.T + b • P.stateTrajectory x0 u₂ P.T := by
      apply (WithLp.equiv 2 (Fin dx → ℝ)).injective
      simp only [WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        AnnularLinearOCP.stateTrajectory_ofLp, Matrix.linearVariationOfConstants_def, sub_zero]
      have hint_f : ∀ w : ℝ → EuclideanSpace ℝ (Fin du), IsPiecewiseContinuousOn w 0 P.T →
          IntervalIntegrable (fun s ↦ NormedSpace.exp ((P.T - s) • P.A) *ᵥ
            (P.B *ᵥ (w s).ofLp + P.v.ofLp)) volume 0 P.T := fun w hw ↦ by
        have hpc : IsPiecewiseContinuousOn (fun s ↦ P.B *ᵥ (w s).ofLp + P.v.ofLp) 0 P.T :=
          hw.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
            (((continuous_matrix_mulVec_pair'.comp (continuous_const.prodMk
              (PiLp.continuous_ofLp 2 _))).add continuous_const).continuousOn)
        exact intervalIntegrable_exp_mulVec' P.A hT_le (right_mem_Icc.mpr hT_le)
          (hpc.intervalIntegrable hT_le)
      have h1_int := hint_f u₁ h1.1
      have h2_int := hint_f u₂ h2.1
      have hsum_int :
          (∫ s in (0 : ℝ)..P.T, NormedSpace.exp ((P.T - s) • P.A) *ᵥ
            (P.B *ᵥ (uθ s).ofLp + P.v.ofLp)) =
          a • (∫ s in (0 : ℝ)..P.T, NormedSpace.exp ((P.T - s) • P.A) *ᵥ
            (P.B *ᵥ (u₁ s).ofLp + P.v.ofLp)) +
          b • (∫ s in (0 : ℝ)..P.T, NormedSpace.exp ((P.T - s) • P.A) *ᵥ
            (P.B *ᵥ (u₂ s).ofLp + P.v.ofLp)) := by
        have hs1 : a • (∫ s in (0 : ℝ)..P.T, NormedSpace.exp ((P.T - s) • P.A) *ᵥ
            (P.B *ᵥ (u₁ s).ofLp + P.v.ofLp)) =
            ∫ s in (0 : ℝ)..P.T, a • (NormedSpace.exp ((P.T - s) • P.A) *ᵥ
              (P.B *ᵥ (u₁ s).ofLp + P.v.ofLp)) :=
          (intervalIntegral.integral_smul a _).symm
        have hs2 : b • (∫ s in (0 : ℝ)..P.T, NormedSpace.exp ((P.T - s) • P.A) *ᵥ
            (P.B *ᵥ (u₂ s).ofLp + P.v.ofLp)) =
            ∫ s in (0 : ℝ)..P.T, b • (NormedSpace.exp ((P.T - s) • P.A) *ᵥ
              (P.B *ᵥ (u₂ s).ofLp + P.v.ofLp)) :=
          (intervalIntegral.integral_smul b _).symm
        have hadd : (∫ s in (0 : ℝ)..P.T, a • (NormedSpace.exp ((P.T - s) • P.A) *ᵥ
              (P.B *ᵥ (u₁ s).ofLp + P.v.ofLp))) +
            (∫ s in (0 : ℝ)..P.T, b • (NormedSpace.exp ((P.T - s) • P.A) *ᵥ
              (P.B *ᵥ (u₂ s).ofLp + P.v.ofLp))) =
            ∫ s in (0 : ℝ)..P.T, (a • (NormedSpace.exp ((P.T - s) • P.A) *ᵥ
              (P.B *ᵥ (u₁ s).ofLp + P.v.ofLp)) +
              b • (NormedSpace.exp ((P.T - s) • P.A) *ᵥ (P.B *ᵥ (u₂ s).ofLp + P.v.ofLp))) :=
          (intervalIntegral.integral_add (h1_int.smul a) (h2_int.smul b)).symm
        rw [hs1, hs2, hadd]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hinner : P.B *ᵥ (uθ s).ofLp + P.v.ofLp =
            a • (P.B *ᵥ (u₁ s).ofLp + P.v.ofLp) + b • (P.B *ᵥ (u₂ s).ofLp + P.v.ofLp) := by
          simp only [uθ, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have : P.v.ofLp i = (a + b) * P.v.ofLp i := by rw [hab, one_mul]
          linarith
        rw [hinner, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      rw [hsum_int]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hx0 : (NormedSpace.exp (P.T • P.A) *ᵥ x0.ofLp) i =
          (a + b) * (NormedSpace.exp (P.T • P.A) *ᵥ x0.ofLp) i := by rw [hab, one_mul]
      linarith
    have hrF_aff : P.rF (P.stateTrajectory x0 uθ P.T) =
        a • P.rF (P.stateTrajectory x0 u₁ P.T) + b • P.rF (P.stateTrajectory x0 u₂ P.T) := by
      rw [htraj_aff]
      exact affineMap_affine_combo P.rF _ _ hab
    have hcF_aff : P.cF (P.stateTrajectory x0 uθ P.T) =
        a * P.cF (P.stateTrajectory x0 u₁ P.T) + b * P.cF (P.stateTrajectory x0 u₂ P.T) := by
      rw [htraj_aff]
      simpa [smul_eq_mul] using affineMap_affine_combo P.cF _ _ hab
    have hc1_int := intervalIntegrable_c_comp_of_isPiecewiseContinuousOn hP h1.2.1
      (fun t ht ↦ hP.rho1_pos.le.trans (h1.2.2.1 t ht).1.1)
    have hc2_int := intervalIntegrable_c_comp_of_isPiecewiseContinuousOn hP h2.2.1
      (fun t ht ↦ hP.rho1_pos.le.trans (h2.2.2.1 t ht).1.1)
    have hcθ_int := intervalIntegrable_c_comp_of_isPiecewiseContinuousOn hP hθ.2.1
      (fun t ht ↦ hP.rho1_pos.le.trans (hθ.2.2.1 t ht).1.1)
    have hc_int_le : (∫ t in (0 : ℝ)..P.T, P.c (sθ t)) ≤
        a * (∫ t in (0 : ℝ)..P.T, P.c (s₁ t)) + b * (∫ t in (0 : ℝ)..P.T, P.c (s₂ t)) := by
      have hs1 : a * (∫ t in (0 : ℝ)..P.T, P.c (s₁ t)) =
          ∫ t in (0 : ℝ)..P.T, a • P.c (s₁ t) := by
        rw [← smul_eq_mul, intervalIntegral.integral_smul]
      have hs2 : b * (∫ t in (0 : ℝ)..P.T, P.c (s₂ t)) =
          ∫ t in (0 : ℝ)..P.T, b • P.c (s₂ t) := by
        rw [← smul_eq_mul, intervalIntegral.integral_smul]
      have hadd : (∫ t in (0 : ℝ)..P.T, a • P.c (s₁ t)) +
            (∫ t in (0 : ℝ)..P.T, b • P.c (s₂ t)) =
          ∫ t in (0 : ℝ)..P.T, (a • P.c (s₁ t) + b • P.c (s₂ t)) :=
        (intervalIntegral.integral_add (hc1_int.smul a) (hc2_int.smul b)).symm
      rw [hs1, hs2, hadd]
      refine intervalIntegral.integral_mono_on hT_le hcθ_int
        ((hc1_int.smul a).add (hc2_int.smul b)) fun t ht ↦ ?_
      have hs1_nn : 0 ≤ s₁ t := hP.rho1_pos.le.trans (h1.2.2.1 t ht).1.1
      have hs2_nn : 0 ≤ s₂ t := hP.rho1_pos.le.trans (h2.2.2.1 t ht).1.1
      exact hP.convexOn_c.2 hs1_nn hs2_nn ha hb hab
    let Δ : ℝ := a * (P.relaxedCost x0 u₁ s₁ - P.relaxedCost x0 u_star s_star + ε₁) +
        b * (P.relaxedCost x0 u₂ s₂ - P.relaxedCost x0 u_star s_star + ε₂) -
        (P.relaxedCost x0 uθ sθ - P.relaxedCost x0 u_star s_star)
    have hΔ_pos : 0 < Δ := by
      have hcost_le : P.relaxedCost x0 uθ sθ ≤
          a * P.relaxedCost x0 u₁ s₁ + b * P.relaxedCost x0 u₂ s₂ := by
        rw [AnnularLinearOCP.relaxedCost_def, AnnularLinearOCP.relaxedCost_def,
          AnnularLinearOCP.relaxedCost_def, hcF_aff]
        linarith
      have hε_pos : 0 < a * ε₁ + b * ε₂ := by
        rcases lt_or_eq_of_le ha with ha_pos | ha0
        · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hε₁) (mul_nonneg hb hε₂.le)
        · have hb1 : b = 1 := by linarith
          rw [← ha0, hb1, zero_mul, one_mul, zero_add]; exact hε₂
      have hstar : P.relaxedCost x0 u_star s_star =
          a * P.relaxedCost x0 u_star s_star + b * P.relaxedCost x0 u_star s_star := by
        rw [← add_mul, hab, one_mul]
      dsimp [Δ]; linarith
    refine ⟨uθ, sθ, Δ, hθ, hΔ_pos, ?_⟩
    refine WithLp.ofLp_injective 2 (Prod.ext hrF_aff.symm ?_)
    change a * (P.relaxedCost x0 u₁ s₁ - P.relaxedCost x0 u_star s_star + ε₁) +
        b * (P.relaxedCost x0 u₂ s₂ - P.relaxedCost x0 u_star s_star + ε₂) =
      P.relaxedCost x0 uθ sθ - P.relaxedCost x0 u_star s_star + Δ
    dsimp [Δ]; ring
  have hK_ne : K.Nonempty :=
    ⟨WithLp.toLp 2 (0, 1), u_star, s_star, 1, isFriendControlSlackPair_self G hfeas, zero_lt_one,
      congrArg (WithLp.toLp 2) (Prod.ext hfeas.2.2.1.symm (by ring))⟩
  have h0_not : (0 : H) ∉ K := by
    rintro ⟨u, s, ε, hus, hε, h0⟩
    have hrF0 : P.rF (P.stateTrajectory x0 u P.T) = 0 := by
      simpa using congrArg (fun z : H ↦ z.fst) h0.symm
    have hcost0 : P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star + ε = 0 := by
      simpa using congrArg (fun z : H ↦ z.snd) h0.symm
    have hfeas_us : P.IsRelaxedFeasible x0 u s := by
      refine ⟨hus.1, hus.2.1, hrF0, fun t ht ↦ ?_, hus.2.2.1⟩
      have hdiff_mem := hsub (stateTrajectory_sub_mem_reachable_of_friend hT_le G x0
        hfeas.1 hus.1 hus.2.2.2 ht)
      have heq : P.stateTrajectory x0 u t =
          (P.stateTrajectory x0 u t - P.stateTrajectory x0 u_star t) +
            P.stateTrajectory x0 u_star t := by abel
      rw [heq]
      exact P.stateSubspace.add_mem hdiff_mem (hfeas.2.2.2.1 t ht)
    linarith [hopt.2 u s hfeas_us]
  have h0_clos : (0 : H) ∈ closure K := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨WithLp.toLp 2 (0, (1 : ℝ) / ((n : ℝ) + 1)),
      ⟨u_star, s_star, 1 / ((n : ℝ) + 1), isFriendControlSlackPair_self G hfeas, by positivity,
        congrArg (WithLp.toLp 2) (Prod.ext hfeas.2.2.1.symm (by ring))⟩, ?_⟩
    rw [dist_zero_left]
    have hnorm : ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin dr)), (1 : ℝ) / ((n : ℝ) + 1))‖ =
        (1 : ℝ) / ((n : ℝ) + 1) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
      simp [sq_abs]
    rw [hnorm]
    exact hn
  obtain ⟨Ψ, hΨ_span, hΨ_ne, hΨ_nonneg⟩ :=
    exists_ne_zero_inner_nonneg_of_not_mem_convex hK_conv hK_ne h0_not h0_clos
  have hK_W : ∀ z ∈ K, z.fst ∈ W := by
    rintro z ⟨u, s, ε, hus, _, rfl⟩
    change P.rF (P.stateTrajectory x0 u P.T) ∈ W
    have hrF_eq : P.rF (P.stateTrajectory x0 u P.T) =
        P.rF.linear (P.stateTrajectory x0 u P.T - P.stateTrajectory x0 u_star P.T) := by
      rw [← vsub_eq_sub, P.rF.linear_apply_vsub, vsub_eq_sub, hfeas.2.2.1, sub_zero]
    rw [hrF_eq]
    exact Submodule.mem_map_of_mem (stateTrajectory_sub_mem_reachable_of_friend hT_le G x0
      hfeas.1 hus.1 hus.2.2.2 (right_mem_Icc.mpr hT_le))
  let W_prod : Submodule ℝ H :=
    { carrier := { z : H | z.fst ∈ W }
      zero_mem' := W.zero_mem
      add_mem' := fun hx hy ↦ W.add_mem hx hy
      smul_mem' := fun c {_} hx ↦ W.smul_mem c hx }
  have hΨ_W : Ψ.fst ∈ W := (Submodule.span_le.mpr hK_W : Submodule.span ℝ K ≤ W_prod) hΨ_span
  let ν : EuclideanSpace ℝ (Fin dr) := Ψ.fst
  let p₀ : ℝ := Ψ.snd
  have hp₀_nonneg : 0 ≤ p₀ := by
    have hmem : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin dr)), (1 : ℝ)) ∈ K :=
      ⟨u_star, s_star, 1, isFriendControlSlackPair_self G hfeas, zero_lt_one,
        congrArg (WithLp.toLp 2) (Prod.ext hfeas.2.2.1.symm (by ring))⟩
    have hle := hΨ_nonneg _ hmem
    rw [WithLp.prod_inner_apply] at hle
    simpa [ν, p₀] using hle
  have hntriv : ν ≠ 0 ∨ 0 < p₀ := by
    rcases eq_or_lt_of_le hp₀_nonneg with hp0 | hp_pos
    · refine Or.inl fun hν0 ↦ hΨ_ne ?_
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · exact hν0
      · exact hp0.symm
    · exact Or.inr hp_pos
  let η_vec : Fin dx → ℝ := fun i ↦
    inner ℝ ν (P.rF.linear (EuclideanSpace.single i 1)) +
      p₀ * P.cF.linear (EuclideanSpace.single i 1)
  let adj : ℝ → EuclideanSpace ℝ (Fin du) := fun t ↦
    WithLp.toLp 2 (P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η_vec))
  have hadj_cont : Continuous adj :=
    (PiLp.continuous_toLp 2 (fun _ : Fin du ↦ ℝ)).comp
      (continuous_matrix_mulVec_pair'.comp (continuous_const.prodMk
        (continuous_matrix_mulVec_pair'.comp (((continuous_exp_smul' P.Aᵀ).comp
          (continuous_const.sub continuous_id)).prodMk continuous_const))))
  have hpc_integrable : ∀ u s, IsPiecewiseContinuousOn u 0 P.T →
      IsPiecewiseContinuousOn s 0 P.T → (∀ t ∈ Icc 0 P.T, 0 ≤ s t) →
      IntervalIntegrable (fun t ↦ inner ℝ (adj t) (u t - u_star t) +
        p₀ * (P.c (s t) - P.c (s_star t))) volume 0 P.T := by
    intro u s hu_pc hs_pc hs_nn
    let δu := fun t ↦ u t - u_star t
    have hδu_pc : IsPiecewiseContinuousOn δu 0 P.T :=
      isPiecewiseContinuousOn_sub_local hu_pc hfeas.1
    have hcs_int : IntervalIntegrable (fun t ↦ P.c (s t)) volume 0 P.T :=
      intervalIntegrable_c_comp_of_isPiecewiseContinuousOn hP hs_pc hs_nn
    have hcstar_int : IntervalIntegrable (fun t ↦ P.c (s_star t)) volume 0 P.T :=
      intervalIntegrable_c_comp_of_isPiecewiseContinuousOn hP hfeas.2.1
        (fun t ht ↦ hP.rho1_pos.le.trans (hfeas.2.2.2.2 t ht).1.1)
    have hadj_int : IntervalIntegrable (fun t ↦ inner ℝ (adj t) (u t - u_star t)) volume 0 P.T := by
      have hpc_in : IsPiecewiseContinuousOn (fun t ↦ inner ℝ (adj t) (u t - u_star t)) 0 P.T := by
        have hpair : IsPiecewiseContinuousOn (fun t ↦ (adj t, δu t)) 0 P.T := by
          rw [isPiecewiseContinuousOn_iff]
          obtain ⟨F, hF⟩ := hδu_pc.2
          refine ⟨?_, F, (hadj_cont.continuousOn.mono Set.sdiff_subset).prodMk hF⟩
          obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hδu_pc.1
          have hR_nn : 0 ≤ R := dist_nonneg.trans
            (hR (mem_image_of_mem _ (left_mem_Icc.mpr hT_le))
              (mem_image_of_mem _ (left_mem_Icc.mpr hT_le)))
          obtain ⟨Ra, hRa⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (hadj_cont.continuousOn (s := Icc 0 P.T))
          refine Metric.isBounded_iff.mpr ⟨2 * Ra + R, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
          obtain ⟨t₁, ht₁, rfl⟩ := hy₁
          obtain ⟨t₂, ht₂, rfl⟩ := hy₂
          change max (dist (adj t₁) (adj t₂)) (dist (δu t₁) (δu t₂)) ≤ _
          refine max_le ?_ ?_
          · exact (dist_le_norm_add_norm _ _).trans (by
              have h1 := hRa t₁ ht₁; have h2 := hRa t₂ ht₂; linarith)
          · exact (hR (mem_image_of_mem _ ht₁) (mem_image_of_mem _ ht₂)).trans
              (le_add_of_nonneg_left (by
                obtain ⟨t₀, ht₀⟩ := (⟨0, left_mem_Icc.mpr hT_le⟩ : (Icc 0 P.T).Nonempty)
                linarith [norm_nonneg (adj t₀), hRa t₀ ht₀]))
        exact hpair.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
          ((continuous_fst.inner continuous_snd :
            Continuous fun z : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin du) ↦
              inner ℝ z.1 z.2).continuousOn)
      exact hpc_in.intervalIntegrable hT_le
    exact hadj_int.add ((hcs_int.sub hcstar_int).const_mul p₀)
  have hint_var : ∀ u s, IsFriendControlSlackPair P G u_star u s →
      0 ≤ ∫ t in (0 : ℝ)..P.T,
        (inner ℝ (adj t) (u t - u_star t) + p₀ * (P.c (s t) - P.c (s_star t))) := by
    intro u s hus
    have hbase : 0 ≤ inner ℝ ν (P.rF (P.stateTrajectory x0 u P.T)) +
        p₀ * (P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star) := by
      by_contra hlt
      push Not at hlt
      let val := inner ℝ ν (P.rF (P.stateTrajectory x0 u P.T)) +
        p₀ * (P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star)
      have hval_neg : val < 0 := hlt
      rcases eq_or_lt_of_le hp₀_nonneg with hp0 | hp_pos
      · have hmem : WithLp.toLp 2 (P.rF (P.stateTrajectory x0 u P.T),
            P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star + 1) ∈ K :=
          ⟨u, s, 1, hus, zero_lt_one, rfl⟩
        have hle := hΨ_nonneg _ hmem
        rw [WithLp.prod_inner_apply] at hle
        have hle' : 0 ≤ inner ℝ ν (P.rF (P.stateTrajectory x0 u P.T)) +
            p₀ * (P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star + 1) := by
          simpa [ν, p₀, mul_comm] using hle
        rw [← hp0, zero_mul, add_zero] at hle'
        dsimp [val] at hval_neg
        rw [← hp0, zero_mul, add_zero] at hval_neg
        linarith
      · let ε : ℝ := (-val) / (2 * p₀)
        have hε : 0 < ε := div_pos (neg_pos.mpr hval_neg) (by positivity)
        have hmem : WithLp.toLp 2 (P.rF (P.stateTrajectory x0 u P.T),
            P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star + ε) ∈ K :=
          ⟨u, s, ε, hus, hε, rfl⟩
        have hle := hΨ_nonneg _ hmem
        rw [WithLp.prod_inner_apply] at hle
        have hle' : 0 ≤ inner ℝ ν (P.rF (P.stateTrajectory x0 u P.T)) +
            p₀ * (P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star + ε) := by
          simpa [ν, p₀, mul_comm] using hle
        have hcalc : inner ℝ ν (P.rF (P.stateTrajectory x0 u P.T)) +
            p₀ * (P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star + ε) = val / 2 := by
          dsimp [val, ε]; field_simp; ring
        linarith
    have hdiff_id : inner ℝ ν (P.rF (P.stateTrajectory x0 u P.T)) +
        p₀ * (P.cF (P.stateTrajectory x0 u P.T) - P.cF (P.stateTrajectory x0 u_star P.T)) =
        η_vec ⬝ᵥ (P.stateTrajectory x0 u P.T - P.stateTrajectory x0 u_star P.T).ofLp := by
      have hrF_eq : P.rF (P.stateTrajectory x0 u P.T) =
          P.rF.linear (P.stateTrajectory x0 u P.T - P.stateTrajectory x0 u_star P.T) := by
        rw [← vsub_eq_sub, P.rF.linear_apply_vsub, vsub_eq_sub, hfeas.2.2.1, sub_zero]
      have hcF_eq : P.cF (P.stateTrajectory x0 u P.T) - P.cF (P.stateTrajectory x0 u_star P.T) =
          P.cF.linear (P.stateTrajectory x0 u P.T - P.stateTrajectory x0 u_star P.T) := by
        simp_rw [← vsub_eq_sub]
        exact (P.cF.linear_apply_vsub _ _).symm
      rw [hrF_eq, hcF_eq]
      let f_lin : EuclideanSpace ℝ (Fin dx) →ₗ[ℝ] ℝ :=
        { toFun := fun y ↦ inner ℝ ν (P.rF.linear y) + p₀ * P.cF.linear y
          map_add' := fun x y ↦ by simp [map_add, inner_add_right]; ring
          map_smul' := fun c x ↦ by simp [map_smul, inner_smul_right, smul_eq_mul]; ring }
      exact linearMap_apply_eq_dotProduct' f_lin
        (P.stateTrajectory x0 u P.T - P.stateTrajectory x0 u_star P.T)
    let δu := fun t ↦ u t - u_star t
    have hδu_pc : IsPiecewiseContinuousOn δu 0 P.T :=
      isPiecewiseContinuousOn_sub_local hus.1 hfeas.1
    have hu_add : (fun t ↦ u_star t + δu t) = u := by ext t i; simp [δu]
    have htraj_sub := P.stateTrajectory_add_sub_eq x0 hT_le hfeas.1 hδu_pc P.T
      (right_mem_Icc.mpr hT_le)
    rw [hu_add] at htraj_sub
    have hBδ_int : IntervalIntegrable (fun s ↦ P.B *ᵥ (δu s).ofLp) volume 0 P.T :=
      (hδu_pc.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        ((continuous_matrix_mulVec_pair'.comp (continuous_const.prodMk
          (PiLp.continuous_ofLp 2 _))).continuousOn)).intervalIntegrable hT_le
    have hF_int : IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((P.T - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp)) volume 0 P.T :=
      intervalIntegrable_exp_mulVec' P.A hT_le (right_mem_Icc.mpr hT_le) hBδ_int
    let Lη : (Fin dx → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ η_vec ⬝ᵥ y
          map_add' := fun _ _ ↦ dotProduct_add _ _ _
          map_smul' := fun _ _ ↦ dotProduct_smul _ _ _ }
    have hη_traj : η_vec ⬝ᵥ (P.stateTrajectory x0 u P.T - P.stateTrajectory x0 u_star P.T).ofLp =
        ∫ s in (0 : ℝ)..P.T, inner ℝ (adj s) (u s - u_star s) := by
      rw [htraj_sub]
      change Lη (∫ s in (0 : ℝ)..P.T, _) = _
      rw [← Lη.intervalIntegral_comp_comm hF_int]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change η_vec ⬝ᵥ (NormedSpace.exp ((P.T - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp)) = _
      rw [dotProduct_exp_mulVec_B']
      simp [adj, δu, PiLp.inner_apply, dotProduct, mul_comm]
    have hcs_int : IntervalIntegrable (fun t ↦ P.c (s t)) volume 0 P.T :=
      intervalIntegrable_c_comp_of_isPiecewiseContinuousOn hP hus.2.1
        (fun t ht ↦ hP.rho1_pos.le.trans (hus.2.2.1 t ht).1.1)
    have hcstar_int : IntervalIntegrable (fun t ↦ P.c (s_star t)) volume 0 P.T :=
      intervalIntegrable_c_comp_of_isPiecewiseContinuousOn hP hfeas.2.1
        (fun t ht ↦ hP.rho1_pos.le.trans (hfeas.2.2.2.2 t ht).1.1)
    have hadj_int : IntervalIntegrable (fun t ↦ inner ℝ (adj t) (u t - u_star t)) volume 0 P.T := by
      have htot := hpc_integrable u s hus.1 hus.2.1
        (fun t ht ↦ hP.rho1_pos.le.trans (hus.2.2.1 t ht).1.1)
      exact (htot.sub ((hcs_int.sub hcstar_int).const_mul p₀)).congr (fun t _ ↦ by ring)
    have htotal : inner ℝ ν (P.rF (P.stateTrajectory x0 u P.T)) +
        p₀ * (P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star) =
        ∫ t in (0 : ℝ)..P.T,
          (inner ℝ (adj t) (u t - u_star t) + p₀ * (P.c (s t) - P.c (s_star t))) := by
      have hcost_diff : P.relaxedCost x0 u s - P.relaxedCost x0 u_star s_star =
          (P.cF (P.stateTrajectory x0 u P.T) - P.cF (P.stateTrajectory x0 u_star P.T)) +
          ∫ t in (0 : ℝ)..P.T, (P.c (s t) - P.c (s_star t)) := by
        rw [AnnularLinearOCP.relaxedCost_def, AnnularLinearOCP.relaxedCost_def,
          intervalIntegral.integral_sub hcs_int hcstar_int]
        ring
      rw [hcost_diff, mul_add, ← add_assoc, hdiff_id, hη_traj,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hadj_int ((hcs_int.sub hcstar_int).const_mul p₀)]
    rwa [← htotal]
  have hmin_pt : ∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
      (Function.Surjective G.mulVec ∨ u_star =ᶠ[𝓝 t₀] fun _ ↦ u_star t₀) →
      IsMinOn (fun q : EuclideanSpace ℝ (Fin du) × ℝ ↦
          inner ℝ (adj t₀) q.1 + p₀ * P.c q.2)
        { q : EuclideanSpace ℝ (Fin du) × ℝ |
          (∃ v : Fin du → ℝ, q.1 = u_star t₀ + WithLp.toLp 2 (G *ᵥ v)) ∧
            P.kappa q.1 ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 ∧
            ∀ j : Fin m, (P.C *ᵥ q.1.ofLp) j ≤ P.d j }
        (u_star t₀, s_star t₀) := by
    intro t₀ ht₀ hu_cont hs_cont hmode q hq
    rcases hq with ⟨⟨vq, hq1⟩, hqκ, hq_rho1, hq_rho2, hqC⟩
    have ht₀_min : 0 < min t₀ (P.T - t₀) := lt_min ht₀.1 (sub_pos.mpr ht₀.2)
    have hδ₀_ex : ∃ δ₀ > 0, (∀ δ ∈ Ioo 0 δ₀, Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 P.T) ∧
        (Function.Surjective G.mulVec ∨ ∀ t, dist t t₀ < δ₀ → u_star t = u_star t₀) := by
      rcases hmode with hsurj | hev
      · refine ⟨min t₀ (P.T - t₀) / 2, by positivity, fun δ hδ t ht ↦ ?_, Or.inl hsurj⟩
        have h1 : δ < t₀ := hδ.2.trans_le (by linarith [min_le_left t₀ (P.T - t₀), ht₀_min])
        have h2 : δ < P.T - t₀ := hδ.2.trans_le (by linarith [min_le_right t₀ (P.T - t₀), ht₀_min])
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
        refine ⟨min (r / 2) (min t₀ (P.T - t₀) / 2), by positivity, fun δ hδ t ht ↦ ?_,
          Or.inr fun t hdt ↦ hr (hdt.trans_le ((min_le_left _ _).trans (by linarith)))⟩
        have hδ_le : δ ≤ min t₀ (P.T - t₀) / 2 := hδ.2.le.trans (min_le_right _ _)
        have h1 : δ < t₀ := hδ_le.trans_lt (by linarith [min_le_left t₀ (P.T - t₀), ht₀_min])
        have h2 : δ < P.T - t₀ := hδ_le.trans_lt (by linarith [min_le_right t₀ (P.T - t₀), ht₀_min])
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub, hδ₀_mode⟩ := hδ₀_ex
    let g : ℝ → ℝ := fun t ↦ inner ℝ (adj t) (q.1 - u_star t) + p₀ * (P.c q.2 - P.c (s_star t))
    have hc_at : ContinuousAt (fun t ↦ P.c (s_star t)) t₀ := by
      have hs0_pos : 0 < s_star t₀ :=
        lt_of_lt_of_le hP.rho1_pos (hfeas.2.2.2.2 t₀ (Ioo_subset_Icc_self ht₀)).1.1
      exact (hP.continuousOn_c.continuousAt (Ici_mem_nhds hs0_pos)).comp hs_cont
    have hg_cont : ContinuousAt g t₀ :=
      ((hadj_cont.continuousAt.inner (continuousAt_const.sub hu_cont))).add
        (continuousAt_const.mul (continuousAt_const.sub hc_at))
    have hg_int_full : IntervalIntegrable g volume 0 P.T :=
      hpc_integrable (fun _ ↦ q.1) (fun _ ↦ q.2)
        (isPiecewiseContinuousOn_const q.1 0 P.T) (isPiecewiseContinuousOn_const q.2 0 P.T)
        (fun _ _ ↦ hP.rho1_pos.le.trans hq_rho1)
    have hg_int : ∀ δ ∈ Ioo 0 δ₀, IntervalIntegrable g volume (t₀ - δ) (t₀ + δ) := fun δ hδ ↦ by
      refine hg_int_full.mono_set ?_
      rw [uIcc_of_le hT_le, uIcc_of_le (by linarith [hδ.1])]
      exact (hδ₀_sub δ hδ).trans Ioo_subset_Icc_self
    have hg_nonneg : ∀ δ ∈ Ioo 0 δ₀, 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), g t := fun δ hδ ↦ by
      let uδ : ℝ → EuclideanSpace ℝ (Fin du) :=
        fun t ↦ if t ∈ Icc (t₀ - δ) (t₀ + δ) then q.1 else u_star t
      let sδ : ℝ → ℝ := fun t ↦ if t ∈ Icc (t₀ - δ) (t₀ + δ) then q.2 else s_star t
      have huδ_pc : IsPiecewiseContinuousOn uδ 0 P.T :=
        isPiecewiseContinuousOn_replace_Icc hfeas.1 continuousOn_const
      have hsδ_pc : IsPiecewiseContinuousOn sδ 0 P.T :=
        isPiecewiseContinuousOn_replace_Icc hfeas.2.1 continuousOn_const
      have hus_pair : IsFriendControlSlackPair P G u_star uδ sδ := by
        refine ⟨huδ_pc, hsδ_pc, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · by_cases hmem : t ∈ Icc (t₀ - δ) (t₀ + δ)
          · simp only [uδ, sδ, ite_eq_left hmem]
            exact ⟨⟨hq_rho1, hq_rho2⟩, hqC, hqκ⟩
          · simp only [uδ, sδ, ite_eq_right hmem]
            exact hfeas.2.2.2.2 t ht
        · by_cases hmem : t ∈ Icc (t₀ - δ) (t₀ + δ)
          · simp only [uδ, ite_eq_left hmem]
            rcases hδ₀_mode with hsurj | hloc
            · obtain ⟨v_t, hv_t⟩ := hsurj (q.1 - u_star t).ofLp
              exact ⟨v_t, WithLp.ofLp_injective 2 hv_t.symm⟩
            · have hdist : dist t t₀ < δ₀ := by
                rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [hmem.1, hδ.2], by linarith [hmem.2, hδ.2]⟩
              have hu_eq_t₀ : u_star t = u_star t₀ := hloc t hdist
              refine ⟨vq, ?_⟩
              rw [hu_eq_t₀, hq1]
              abel
          · simp only [uδ, ite_eq_right hmem, sub_self]
            exact ⟨0, by simp⟩
      have hind := hint_var uδ sδ hus_pair
      have hind_eq : (fun t ↦ inner ℝ (adj t) (uδ t - u_star t) +
            p₀ * (P.c (sδ t) - P.c (s_star t))) =
          (Icc (t₀ - δ) (t₀ + δ)).indicator g := by
        ext t
        by_cases hmem : t ∈ Icc (t₀ - δ) (t₀ + δ)
        · have hu_t : uδ t = q.1 := ite_eq_left hmem
          have hs_t : sδ t = q.2 := ite_eq_left hmem
          rw [hu_t, hs_t, indicator_of_mem hmem]
        · have hu_t : uδ t = u_star t := ite_eq_right hmem
          have hs_t : sδ t = s_star t := ite_eq_right hmem
          rw [hu_t, hs_t, sub_self, sub_self, inner_zero_right, mul_zero, add_zero,
            indicator_of_notMem hmem]
      rw [hind_eq] at hind
      have ha_pos : 0 < t₀ - δ := (hδ₀_sub δ hδ (left_mem_Icc.mpr (by linarith [hδ.1]))).1
      have hab : t₀ - δ ≤ t₀ + δ := by linarith [hδ.1]
      have hb_le : t₀ + δ ≤ P.T :=
        (hδ₀_sub δ hδ (right_mem_Icc.mpr (by linarith [hδ.1]))).2.le
      rwa [integral_Icc_indicator_eq_intervalIntegral' ha_pos hab hb_le] at hind
    have hg0 : 0 ≤ g t₀ := nonneg_at_of_nonneg_integral_Icc hδ₀_pos hg_cont hg_int hg_nonneg
    change inner ℝ (adj t₀) (u_star t₀) + p₀ * P.c (s_star t₀) ≤ inner ℝ (adj t₀) q.1 + p₀ * P.c q.2
    dsimp [g] at hg0
    rw [inner_sub_right] at hg0
    linarith
  have hsw_zero : ∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
      P.kappa (u_star t₀) < s_star t₀ →
      (P.C * G = 0 ∨ ∀ j : Fin m, (P.C *ᵥ (u_star t₀).ofLp) j < P.d j) →
      (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec) = 0 := by
    intro t₀ ht₀ hu_cont hs_cont hstrict hCG_or
    have h_inner_ge : ∀ v : Fin du → ℝ, 0 ≤ inner ℝ (adj t₀) (WithLp.toLp 2 (G *ᵥ v)) := by
      intro v
      let g_vec : EuclideanSpace ℝ (Fin du) := WithLp.toLp 2 (G *ᵥ v)
      let Δκ : ℝ := s_star t₀ - P.kappa (u_star t₀)
      have hΔκ_pos : 0 < Δκ := sub_pos.mpr hstrict
      obtain ⟨Lκ, hLκ⟩ := hP.2.2.2.1
      have hdiff_cont : ContinuousAt (fun t ↦ s_star t - P.kappa (u_star t)) t₀ :=
        hs_cont.sub (hLκ.continuous.continuousAt.comp hu_cont)
      have hev_κ : ∀ᶠ t in 𝓝 t₀, Δκ / 2 ≤ s_star t - P.kappa (u_star t) :=
        hdiff_cont.tendsto.eventually (Ici_mem_nhds (by dsimp [Δκ]; linarith))
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hev_κ
      have hev_Cd : ∃ (r₃ : ℝ) (η_C : ℝ), 0 < r₃ ∧ 0 < η_C ∧
          (P.C * G = 0 ∨
            ∀ t, dist t t₀ < r₃ → ∀ j : Fin m, (P.C *ᵥ (u_star t).ofLp) j ≤ P.d j - η_C) := by
        rcases hCG_or with hCG0 | hC_lt
        · exact ⟨1, 1, one_pos, one_pos, Or.inl hCG0⟩
        · have hη_pos : ∃ η_C > 0,
              ∀ j : Fin m, (P.C *ᵥ (u_star t₀).ofLp) j + 2 * η_C ≤ P.d j := by
            have hmem_pos : ∃ η_C > 0,
                ∀ j : Fin m, η_C ≤ (P.d j - (P.C *ᵥ (u_star t₀).ofLp) j) / 2 := by
              let vals := Finset.univ.image
                (fun j : Fin m ↦ (P.d j - (P.C *ᵥ (u_star t₀).ofLp) j) / 2)
              have hvals_ne : vals.Nonempty :=
                ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hP.dims_pos.2.2.2⟩)⟩
              refine ⟨vals.min' hvals_ne, ?_, fun j ↦
                Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
              change 0 < vals.min' hvals_ne
              rw [Finset.lt_min'_iff]
              rintro y hy
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
              linarith [hC_lt j]
            obtain ⟨η_C, hη_pos, hη⟩ := hmem_pos
            exact ⟨η_C, hη_pos, fun j ↦ by linarith [hη j]⟩
          obtain ⟨η_C, hη_C, hη_le⟩ := hη_pos
          have hev_m : ∀ᶠ t in 𝓝 t₀, ∀ j : Fin m, (P.C *ᵥ (u_star t).ofLp) j ≤ P.d j - η_C := by
            rw [Filter.eventually_all]
            intro j
            have hCj_cont : ContinuousAt (fun t ↦ (P.C *ᵥ (u_star t).ofLp) j) t₀ :=
              ((continuous_apply j).comp (continuous_matrix_mulVec_pair'.comp
                (continuous_const.prodMk (PiLp.continuous_ofLp 2 _)))).continuousAt.comp hu_cont
            exact hCj_cont.tendsto.eventually (Iic_mem_nhds (by linarith [hη_le j, hη_C]))
          obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.eventually_nhds_iff.mp hev_m
          exact ⟨r₃, η_C, hr₃_pos, hη_C, Or.inr hr₃⟩
      obtain ⟨r₃, η_C, hr₃_pos, hη_C, hr₃⟩ := hev_Cd
      let cg : ℝ := ‖P.C *ᵥ g_vec.ofLp‖ + 1
      let ε : ℝ := min ((Δκ / 2) / ((Lκ : ℝ) * ‖g_vec‖ + 1)) (η_C / cg)
      have hε_pos : 0 < ε := by
        have h1 : 0 < (Δκ / 2) / ((Lκ : ℝ) * ‖g_vec‖ + 1) :=
          div_pos (half_pos hΔκ_pos) (by positivity)
        have h2 : 0 < η_C / cg := div_pos hη_C (by dsimp [cg]; positivity)
        exact lt_min h1 h2
      let δ₀ : ℝ := min (r₁ / 2) (min (r₃ / 2) (min t₀ (P.T - t₀) / 2))
      have ht₀_min : 0 < min t₀ (P.T - t₀) := lt_min ht₀.1 (sub_pos.mpr ht₀.2)
      have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
      have hδ₀_sub : ∀ δ ∈ Ioo 0 δ₀, Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 P.T := fun δ hδ t ht ↦ by
        have hδ_le : δ ≤ min t₀ (P.T - t₀) / 2 :=
          hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h1 : δ < t₀ := hδ_le.trans_lt (by linarith [min_le_left t₀ (P.T - t₀), ht₀_min])
        have h2 : δ < P.T - t₀ := hδ_le.trans_lt (by linarith [min_le_right t₀ (P.T - t₀), ht₀_min])
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h_int_nonneg : ∀ δ ∈ Ioo 0 δ₀, 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), inner ℝ (adj t) g_vec := by
        intro δ hδ
        let u_pert : ℝ → EuclideanSpace ℝ (Fin du) :=
          fun t ↦ u_star t + (if t ∈ Icc (t₀ - δ) (t₀ + δ) then ε • g_vec else 0)
        have hu_pert_pc : IsPiecewiseContinuousOn u_pert 0 P.T :=
          hfeas.1.add (isPiecewiseContinuousOn_replace_Icc (isPiecewiseContinuousOn_const 0 0 P.T)
            continuousOn_const)
        have hus_pair : IsFriendControlSlackPair P G u_star u_pert s_star := by
          refine ⟨hu_pert_pc, hfeas.2.1, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
          · by_cases hmem : t ∈ Icc (t₀ - δ) (t₀ + δ)
            · have hdist1 : dist t t₀ < r₁ := by
                have hδ_r1 : δ ≤ r₁ / 2 := hδ.2.le.trans (min_le_left _ _)
                rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
              have hκ_gap : Δκ / 2 ≤ s_star t - P.kappa (u_star t) := hr₁ hdist1
              have hκ_lip : P.kappa (u_star t + ε • g_vec) ≤
                  P.kappa (u_star t) + (Lκ : ℝ) * ‖ε • g_vec‖ := by
                have hdl := hLκ.dist_le_mul (u_star t + ε • g_vec) (u_star t)
                rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hdl
                linarith [le_abs_self (P.kappa (u_star t + ε • g_vec) - P.kappa (u_star t))]
              have hε_κ : (Lκ : ℝ) * ‖ε • g_vec‖ ≤ Δκ / 2 := by
                rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
                have hε_le : ε ≤ (Δκ / 2) / ((Lκ : ℝ) * ‖g_vec‖ + 1) := min_le_left _ _
                calc (Lκ : ℝ) * (ε * ‖g_vec‖) = ε * ((Lκ : ℝ) * ‖g_vec‖) := by ring
                  _ ≤ ((Δκ / 2) / ((Lκ : ℝ) * ‖g_vec‖ + 1)) * ((Lκ : ℝ) * ‖g_vec‖) :=
                    mul_le_mul_of_nonneg_right hε_le (by positivity)
                  _ ≤ ((Δκ / 2) / ((Lκ : ℝ) * ‖g_vec‖ + 1)) * ((Lκ : ℝ) * ‖g_vec‖ + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith)
                      (div_nonneg (half_pos hΔκ_pos).le (by positivity))
                  _ = Δκ / 2 := by field_simp
              have hu_eq_pert : u_pert t = u_star t + ε • g_vec := by
                change u_star t + (if t ∈ Icc (t₀ - δ) (t₀ + δ) then ε • g_vec else 0) = _
                rw [ite_eq_left hmem]
              have hC_pert : ∀ j : Fin m, (P.C *ᵥ (u_pert t).ofLp) j ≤ P.d j := fun j ↦ by
                rw [hu_eq_pert, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
                  Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rcases hr₃ with hCG0 | hr₃_fun
                · have hCg : P.C *ᵥ g_vec.ofLp = 0 := by
                    change P.C *ᵥ (G *ᵥ v) = 0
                    rw [Matrix.mulVec_mulVec, hCG0, Matrix.zero_mulVec]
                  rw [hCg]; simp [(hfeas.2.2.2.2 t ht).2.1 j]
                · have hdist3 : dist t t₀ < r₃ := by
                    have hδ_r3 : δ ≤ r₃ / 2 :=
                      hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
                    rw [Real.dist_eq, abs_lt]
                    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
                  have hCj_le : (P.C *ᵥ g_vec.ofLp) j ≤ cg := by
                    have h1 : |(P.C *ᵥ g_vec.ofLp) j| ≤ ‖P.C *ᵥ g_vec.ofLp‖ :=
                      norm_le_pi_norm (P.C *ᵥ g_vec.ofLp) j
                    linarith [le_abs_self ((P.C *ᵥ g_vec.ofLp) j)]
                  have hε_C : ε * (P.C *ᵥ g_vec.ofLp) j ≤ η_C := by
                    have hε_le : ε ≤ η_C / cg := min_le_right _ _
                    have hcg_ne : cg ≠ 0 := by dsimp [cg]; positivity
                    calc ε * (P.C *ᵥ g_vec.ofLp) j ≤ ε * cg :=
                          mul_le_mul_of_nonneg_left hCj_le hε_pos.le
                      _ ≤ (η_C / cg) * cg :=
                          mul_le_mul_of_nonneg_right hε_le (by dsimp [cg]; positivity)
                      _ = η_C := by field_simp [hcg_ne]
                  linarith [hr₃_fun t hdist3 j]
              refine ⟨(hfeas.2.2.2.2 t ht).1, hC_pert, ?_⟩
              rw [hu_eq_pert]; linarith
            · have hu_eq_pert : u_pert t = u_star t := by
                change u_star t + (if t ∈ Icc (t₀ - δ) (t₀ + δ) then ε • g_vec else 0) = u_star t
                rw [ite_eq_right hmem, add_zero]
              rw [hu_eq_pert]
              exact hfeas.2.2.2.2 t ht
          · by_cases hmem : t ∈ Icc (t₀ - δ) (t₀ + δ)
            · refine ⟨ε • v, ?_⟩
              change (u_star t + (if t ∈ Icc (t₀ - δ) (t₀ + δ) then ε • g_vec else 0)) -
                u_star t = _
              rw [ite_eq_left hmem, add_sub_cancel_left]
              ext i; simp [g_vec, Matrix.mulVec_smul]
            · refine ⟨0, ?_⟩
              change (u_star t + (if t ∈ Icc (t₀ - δ) (t₀ + δ) then ε • g_vec else 0)) -
                u_star t = _
              rw [ite_eq_right hmem, add_zero, sub_self, Matrix.mulVec_zero]
              rfl
        have hind := hint_var u_pert s_star hus_pair
        have hind_eq : (fun t ↦ inner ℝ (adj t) (u_pert t - u_star t) +
              p₀ * (P.c (s_star t) - P.c (s_star t))) =
            (Icc (t₀ - δ) (t₀ + δ)).indicator (fun t ↦ ε * inner ℝ (adj t) g_vec) := by
          ext t
          have hsub_t : u_pert t - u_star t =
              if t ∈ Icc (t₀ - δ) (t₀ + δ) then ε • g_vec else 0 := by
            change (u_star t + (if t ∈ Icc (t₀ - δ) (t₀ + δ) then ε • g_vec else 0)) - u_star t = _
            exact add_sub_cancel_left _ _
          rw [hsub_t, sub_self, mul_zero, add_zero]
          by_cases hmem : t ∈ Icc (t₀ - δ) (t₀ + δ)
          · rw [ite_eq_left hmem, indicator_of_mem hmem, inner_smul_right]
          · rw [ite_eq_right hmem, indicator_of_notMem hmem, inner_zero_right]
        rw [hind_eq] at hind
        have ha_pos : 0 < t₀ - δ := (hδ₀_sub δ hδ (left_mem_Icc.mpr (by linarith [hδ.1]))).1
        have hab : t₀ - δ ≤ t₀ + δ := by linarith [hδ.1]
        have hb_le : t₀ + δ ≤ P.T :=
          (hδ₀_sub δ hδ (right_mem_Icc.mpr (by linarith [hδ.1]))).2.le
        rw [integral_Icc_indicator_eq_intervalIntegral' ha_pos hab hb_le,
          intervalIntegral.integral_const_mul] at hind
        exact nonneg_of_mul_nonneg_right hind hε_pos
      exact nonneg_at_of_nonneg_integral_Icc hδ₀_pos
        (hadj_cont.continuousAt.inner continuousAt_const)
        (fun δ _ ↦ (hadj_cont.inner continuous_const).intervalIntegrable (t₀ - δ) (t₀ + δ))
        h_int_nonneg
    have h_inner_zero : ∀ v : Fin du → ℝ, inner ℝ (adj t₀) (WithLp.toLp 2 (G *ᵥ v)) = 0 :=
      fun v ↦ by
      have h1 := h_inner_ge v
      have h2 := h_inner_ge (-v)
      rw [Matrix.mulVec_neg] at h2
      have hneg : (WithLp.toLp 2 (-(G *ᵥ v)) : EuclideanSpace ℝ (Fin du)) =
          -(WithLp.toLp 2 (G *ᵥ v) : EuclideanSpace ℝ (Fin du)) := by
        ext i; simp
      rw [hneg, inner_neg_right] at h2
      linarith
    ext i
    have hdot := h_inner_zero (Pi.single i 1)
    have hid : ((P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec)) i =
        inner ℝ (adj t₀) (WithLp.toLp 2 (G *ᵥ Pi.single i 1)) := by
      let x : Fin du → ℝ := P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec)
      have hx_lhs : ((P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec)) i =
          (Gᵀ *ᵥ x) i := by
        rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      have hx_dot : (Gᵀ *ᵥ x) i = (Gᵀ *ᵥ x) ⬝ᵥ Pi.single i (1 : ℝ) := by
        simp [dotProduct, Pi.single_apply]
      have hx_adj : (Gᵀ *ᵥ x) ⬝ᵥ Pi.single i (1 : ℝ) = x ⬝ᵥ (G *ᵥ Pi.single i 1) := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      rw [hx_lhs, hx_dot, hx_adj]
      simp [x, adj, PiLp.inner_apply, dotProduct, mul_comm]
    rw [hid]
    exact hdot
  exact ⟨p₀, ν, hp₀_nonneg, hΨ_W, hntriv, hint_var, hmin_pt, hsw_zero⟩

end PontryaginDerived

end Papers.arxiv_2607_12109
