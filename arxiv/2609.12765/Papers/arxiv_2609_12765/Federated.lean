

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra
   Mitra, "High-Probability Convergence of SGD via Batched Updates", arXiv:2609.12765,
   https://arxiv.org/abs/2609.12765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.NormSubgaussianVector.SumConcentration
public import Papers.arxiv_2609_12765.Descent

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Federated High-Probability Convergence for `Batched FL`

High-probability noise concentration and convergence guarantees for `Batched FL` under strongly
convex and non-convex global objectives from Feng Zhu, Robert W. Heath Jr., and Aritra Mitra,
*High-Probability Convergence of SGD via Batched Updates* (`arXiv:2609.12765v1`,
`main_v4.tex`).

## Main declarations

* **Averaged noise and measurability**: `Optimization.batchedFlAvgNoise`,
  `Optimization.batchedFlAvgNoise_def`, `Optimization.batchedFlAvgNoise_zero`,
  `Optimization.batchedFlAvgNoise_eq_avg`, `Optimization.measurable_batchedFlAvgNoise`.
* **Probabilistic and differential measurability bridges**:
  `Optimization.iIndepFun_uncurry_of_indep_process`,
  `Optimization.measurable_of_forall_hasFDerivAt_euclidean`.
* **Noise concentration and federated convergence**:
  `Optimization.batchedFl_noise_sq_norm_high_prob`,
  `Optimization.batchedFl_stronglyConvex_convergence`,
  `Optimization.batchedFl_nonconvex_convergence`.

## Source correspondence

From `main_v4.tex` (`arXiv:2609.12765v1`):

* Eq. (41) (`main_v4.tex:687`): `Optimization.batchedFlAvgNoise`,
  `Optimization.batchedFlAvgNoise_eq_avg`, `Optimization.batchedFl_noise_sq_norm_high_prob`.
* Theorem 3 / Eq. (36) (`main_v4.tex:655–660`):
  `Optimization.batchedFl_stronglyConvex_convergence`.
* Theorem 4 (`main_v4.tex:713–718`):
  `Optimization.batchedFl_nonconvex_convergence`.

## Formalization notes

* Assumption 7 (`arXiv:2609.12765v1`, `main_v4.tex:606–608, 678–680`): Assumption 7 writes that
  `{ξ_{i,t}}` and `{ξ_{j,t}}` are independent for all `i ≠ j`, which read literally describes
  pairwise independence, whereas the proof of Theorem 3 (`main_v4.tex:678–680`) invokes joint
  independence of `{n_{i,k,ℓ}}_{i,ℓ}` conditioned on `F_{kH-1}` to apply Lemma 4. Mere pairwise
  independence across agents is insufficient for Theorem 3 (see
  `Optimization.not_batchedFl_stronglyConvex_pairwise_indep` in
  `Papers/arxiv_2609_12765/FederatedErrata.lean`), so Theorems 3 and 4 require mutual
  independence across agent processes (`iIndepFun (fun i ω t ↦ ξ i t ω) P`) together with
  per-agent i.i.d. sample streams (`main_v4.tex:282, 583`).

-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2609_12765.Optimization

/-! ### Averaged `Batched FL` gradient noise and measurability -/

section AvgNoise

/-- Averaged stochastic gradient noise of `Batched FL` at round `k`:
`M⁻¹ • ∑ i : Fin M, batchedFlLocalGrad M g ξ H i x_k k ω - gradF x_k` evaluated at
`x_k = batchedFlGlobalIter M g ξ α H x₀ k ω`. -/
@[expose] def batchedFlAvgNoise {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (gradF : E → E) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) : E :=
  (M : ℝ)⁻¹ • ∑ i : Fin M,
    batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω -
      gradF (batchedFlGlobalIter M g ξ α H x₀ k ω)

/-- Defining formula for `Optimization.batchedFlAvgNoise`. -/
theorem batchedFlAvgNoise_def {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (gradF : E → E) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedFlAvgNoise M gradF g ξ α H x₀ k ω =
      (M : ℝ)⁻¹ • ∑ i : Fin M,
        batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω -
          gradF (batchedFlGlobalIter M g ξ α H x₀ k ω) := rfl

/-- Initial round `k = 0` simplifies `batchedFlAvgNoise` to evaluation at `x₀`. -/
@[simp, grind =]
theorem batchedFlAvgNoise_zero {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (gradF : E → E) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (ω : Ω) :
    batchedFlAvgNoise M gradF g ξ α H x₀ 0 ω =
      (M : ℝ)⁻¹ • ∑ i : Fin M, batchedFlLocalGrad M g ξ H i x₀ 0 ω - gradF x₀ := rfl

/-- When `gradF = flGlobalGrad M gradFi` and `1 ≤ H`, the round-`k` averaged noise equals the
empirical average over `Fin M × Fin H` of the per-agent per-sample gradient noises at `x_k`. -/
theorem batchedFlAvgNoise_eq_avg {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    {M H : ℕ} (hH : 1 ≤ H) (gradFi : Fin M → E → E)
    (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedFlAvgNoise M (flGlobalGrad M gradFi) g ξ α H x₀ k ω =
      ((M * H : ℕ) : ℝ)⁻¹ • ∑ p : Fin M × Fin H,
        (g p.1 (batchedFlGlobalIter M g ξ α H x₀ k ω) (ξ p.1 (k * H + p.2) ω) -
          gradFi p.1 (batchedFlGlobalIter M g ξ α H x₀ k ω)) := by
  set xk := batchedFlGlobalIter M g ξ α H x₀ k ω
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgrad (i : Fin M) :
      gradFi i xk = (H : ℝ)⁻¹ • ∑ _ℓ : Fin H, gradFi i xk := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ H,
      inv_smul_smul₀ hH0]
  rw [batchedFlAvgNoise_def, flGlobalGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ i : Fin M, (batchedFlLocalGrad M g ξ H i xk k ω - gradFi i xk) =
        (H : ℝ)⁻¹ • ∑ p : Fin M × Fin H,
          (g p.1 xk (ξ p.1 (k * H + p.2) ω) - gradFi p.1 xk) := by
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [batchedFlLocalGrad_def, hgrad i, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hsum, smul_smul, ← mul_inv, ← Nat.cast_mul]

/-- Measurability of `batchedFlAvgNoise M gradF g ξ α H x₀ k` when `gradF`, every
`Function.uncurry (g i)`, and every `ξ i t` are measurable. -/
theorem measurable_batchedFlAvgNoise {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {M : ℕ} {gradF : E → E} {g : Fin M → E → Ξ → E} {ξ : Fin M → ℕ → Ω → Ξ}
    (α : ℝ) (H : ℕ) (x₀ : E) (hgradF : Measurable gradF)
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hξ : ∀ i t, Measurable (ξ i t)) (k : ℕ) :
    Measurable (batchedFlAvgNoise M gradF g ξ α H x₀ k) := by
  have hxk : Measurable (batchedFlGlobalIter M g ξ α H x₀ k) :=
    measurable_batchedFlGlobalIter α H x₀ hg hξ k
  have hfn : batchedFlAvgNoise M gradF g ξ α H x₀ k = fun ω ↦
      (M : ℝ)⁻¹ • ∑ i : Fin M, ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
        g i (batchedFlGlobalIter M g ξ α H x₀ k ω) (ξ i (k * H + ℓ) ω)) -
        gradF (batchedFlGlobalIter M g ξ α H x₀ k ω) := by
    funext ω
    rw [batchedFlAvgNoise_def]
    simp_rw [batchedFlLocalGrad_def]
  rw [hfn]
  have hsum : Measurable fun ω ↦ ∑ i : Fin M, ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
      g i (batchedFlGlobalIter M g ξ α H x₀ k ω) (ξ i (k * H + ℓ) ω)) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hloc : Measurable fun ω ↦ ∑ ℓ : Fin H,
        g i (batchedFlGlobalIter M g ξ α H x₀ k ω) (ξ i (k * H + ℓ) ω) :=
      Finset.measurable_sum Finset.univ fun ℓ _ ↦
        (hg i).comp (hxk.prodMk (hξ i (k * H + ℓ)))
    exact hloc.const_smul (H : ℝ)⁻¹
  exact (hsum.const_smul (M : ℝ)⁻¹).sub (hgradF.comp hxk)

end AvgNoise

/-! ### Independence and gradient measurability bridges -/

section Bridges

/-- Joint mutual independence over `ι × κ` deduced from mutual independence of the
`ι`-indexed processes `fun i ω t ↦ ξ i t ω` and within-process independence `ξ i` for each `i`. -/
theorem iIndepFun_uncurry_of_indep_process {ι κ Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → κ → Ω → Ξ} (h_proc : iIndepFun (fun i ω t ↦ ξ i t ω) P)
    (h_time : ∀ i, iIndepFun (ξ i) P) :
    iIndepFun (fun p : ι × κ ↦ ξ p.1 p.2) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let I : Finset ι := S.image Prod.fst
  let T : ι → Finset κ := fun i ↦ (S.filter (fun p ↦ p.1 = i)).image Prod.snd
  let E : ι → Set (κ → Ξ) := fun i ↦
    ⋂ t ∈ T i, (fun f : κ → Ξ ↦ f t) ⁻¹' sets (i, t)
  have hT_mem {i : ι} {t : κ} (ht : t ∈ T i) : (i, t) ∈ S := by
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpS, rfl⟩
    exact hpS
  have hE_meas : ∀ i ∈ I, MeasurableSet (E i) := fun i _ ↦
    Finset.measurableSet_biInter (T i) fun t ht ↦
      (hsets (i, t) (hT_mem ht)).preimage (measurable_pi_apply t)
  have h_inter_eq :
      (⋂ p ∈ S, (ξ p.1 p.2) ⁻¹' sets p) =
        ⋂ i ∈ I, (fun ω t ↦ ξ i t ω) ⁻¹' E i := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, E]
    constructor
    · intro hω i _ t ht
      exact hω (i, t) (hT_mem ht)
    · intro hω p hpS
      have hp1 : p.1 ∈ I := Finset.mem_image.mpr ⟨p, hpS, rfl⟩
      have hp2 : p.2 ∈ T p.1 :=
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, rfl⟩, rfl⟩
      exact hω p.1 hp1 p.2 hp2
  have h_pre_eq (i : ι) :
      ((fun ω t ↦ ξ i t ω) ⁻¹' E i) =
        ⋂ t ∈ T i, (ξ i t) ⁻¹' sets (i, t) := by
    ext ω
    simp [E]
  have h_prod_time (i : ι) :
      P ((fun ω t ↦ ξ i t ω) ⁻¹' E i) =
        ∏ t ∈ T i, P ((ξ i t) ⁻¹' sets (i, t)) := by
    rw [h_pre_eq i]
    exact (h_time i).measure_inter_preimage_eq_mul (T i)
      fun t ht ↦ hsets (i, t) (hT_mem ht)
  have h_prod_eq :
      (∏ i ∈ I, ∏ t ∈ T i, P ((ξ i t) ⁻¹' sets (i, t))) =
        ∏ p ∈ S, P ((ξ p.1 p.2) ⁻¹' sets p) := by
    have h_inner (i : ι) :
        (∏ t ∈ T i, P ((ξ i t) ⁻¹' sets (i, t))) =
          ∏ p ∈ S.filter (fun p ↦ p.1 = i), P ((ξ p.1 p.2) ⁻¹' sets p) := by
      rw [show T i = (S.filter (fun p ↦ p.1 = i)).image Prod.snd from rfl, Finset.prod_image]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        rcases Finset.mem_filter.mp hp with ⟨_, hp1⟩
        rcases p with ⟨p1, p2⟩
        dsimp only at hp1 ⊢
        subst hp1
        rfl
      · intro p hp q hq hpq
        rcases Finset.mem_filter.mp hp with ⟨_, hp1⟩
        rcases Finset.mem_filter.mp hq with ⟨_, hq1⟩
        exact Prod.ext (hp1.trans hq1.symm) hpq
    simp_rw [h_inner]
    exact Finset.prod_fiberwise_of_maps_to (s := S) (t := I) (g := Prod.fst)
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)
      (fun p ↦ P ((ξ p.1 p.2) ⁻¹' sets p))
  rw [h_inter_eq, h_proc.measure_inter_preimage_eq_mul I hE_meas]
  simp_rw [h_prod_time]
  exact h_prod_eq

/-- Any everywhere Fréchet-differentiable gradient field `g : EuclideanSpace ℝ (Fin d) →
EuclideanSpace ℝ (Fin d)` satisfying `∀ x, HasFDerivAt f (innerSL ℝ (g x)) x` is Borel
measurable, obtained as the pointwise limit of coordinate directional difference quotients. -/
theorem measurable_of_forall_hasFDerivAt_euclidean {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) :
    Measurable g := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hcoord : ∀ j : Fin d, Measurable (fun x ↦ g x j) := by
    intro j
    let D : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
      ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1) - f x)
    have hD_meas : ∀ n : ℕ, Measurable (D n) := fun n ↦
      (continuous_const.mul
        ((hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont)).measurable
    have hD_lim : ∀ x : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n ↦ D n x) atTop (𝓝 (g x j)) := by
      intro x
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • EuclideanSpace.single j 1
      have hγ : HasDerivAt γ (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa only [γ, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single j (1 : ℝ))).const_add x
      have hderiv0 : HasFDerivAt f (innerSL ℝ (g x)) (γ 0) := by
        simpa [γ] using hderiv x
      have hφ : HasDerivAt (f ∘ γ) (g x j) 0 := by
        have hcomp := hderiv0.comp_hasDerivAt 0 hγ
        simpa [γ, innerSL_apply_apply, EuclideanSpace.inner_single_right] using hcomp
      have hslope : Tendsto (slope (f ∘ γ) 0) (𝓝[≠] 0) (𝓝 (g x j)) :=
        hasDerivAt_iff_tendsto_slope.mp hφ
      have hu : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
            Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
      refine (hslope.comp hu).congr fun n ↦ ?_
      simp [D, γ, slope_def_field, mul_comm]
    exact measurable_of_tendsto_metrizable hD_meas (tendsto_pi_nhds.mpr hD_lim)
  have hg_eq : g = fun x ↦ WithLp.toLp 2 (fun j ↦ g x j) := rfl
  rw [hg_eq]
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr hcoord)

end Bridges

/-! ### High-probability noise concentration and convergence for `Batched FL` -/

section HighProbAndConvergence

private lemma batchedFl_round_slice_prob_le {Ξ Ω : Type*} {d M T K H : ℕ}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {gradFi : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin M → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin M → ℕ → Ω → Ξ} {σ δ : ℝ}
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hK : 1 ≤ K) (hH : 1 ≤ H) (hT : T = K * H)
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hξ : ∀ i t, Measurable (ξ i t))
    (h_all : iIndepFun (fun p : Fin M × ℕ ↦ ξ p.1 p.2) P)
    (h_id : ∀ i t, IdentDistrib (ξ i t) (ξ i 0) P P)
    (h_unbiased : ∀ i x, ∫ ω, g i x (ξ i 0 ω) ∂P = gradFi i x)
    (h_nsg : ∀ i x, HasNormSubgaussian (fun ω ↦ g i x (ξ i 0 ω) - gradFi i x) σ P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) (x_z : EuclideanSpace ℝ (Fin d)) :
    P.real {ω |
      (12 : ℝ) ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) <
        ‖((M * H : ℕ) : ℝ)⁻¹ • ∑ q : Fin M × Fin H,
          (g q.1 x_z (ξ q.1 (k * H + q.2) ω) - gradFi q.1 x_z)‖ ^ 2} ≤
      δ / (K : ℝ) := by
  let R : ℝ :=
    (12 : ℝ) ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
  let W : Fin M × Fin H → Ω → EuclideanSpace ℝ (Fin d) := fun q ω ↦
    g q.1 x_z (ξ q.1 (k * H + q.2) ω) - gradFi q.1 x_z
  have hidx_inj : Function.Injective (fun q : Fin M × Fin H ↦ (q.1, k * H + (q.2 : ℕ))) := by
    intro q₁ q₂ hq
    have h1 : q₁.1 = q₂.1 := congrArg (Prod.fst : Fin M × ℕ → Fin M) hq
    have h2 : k * H + (q₁.2 : ℕ) = k * H + (q₂.2 : ℕ) :=
      congrArg (Prod.snd : Fin M × ℕ → ℕ) hq
    exact Prod.ext h1 (Fin.ext (Nat.add_left_cancel h2))
  have hφ_meas (q : Fin M × Fin H) :
      Measurable (fun v : Ξ ↦ g q.1 x_z v - gradFi q.1 x_z) :=
    ((hg q.1).comp (measurable_const.prodMk measurable_id)).sub measurable_const
  have hW_indep : iIndepFun W P :=
    (h_all.precomp hidx_inj).comp (fun q v ↦ g q.1 x_z v - gradFi q.1 x_z) hφ_meas
  have hW_meas : ∀ q ∈ (Finset.univ : Finset (Fin M × Fin H)), AEStronglyMeasurable (W q) P :=
    fun q _ ↦ ((hφ_meas q).comp (hξ q.1 (k * H + q.2))).aestronglyMeasurable
  have hW_id (q : Fin M × Fin H) :
      IdentDistrib (W q) (fun ω ↦ g q.1 x_z (ξ q.1 0 ω) - gradFi q.1 x_z) P P :=
    (h_id q.1 (k * H + q.2)).comp (hφ_meas q)
  have hW_mean : ∀ q ∈ (Finset.univ : Finset (Fin M × Fin H)), ∫ ω, W q ω ∂P = 0 := by
    intro q _
    let Z₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ g q.1 x_z (ξ q.1 0 ω) - gradFi q.1 x_z
    have hZ₀_meas : AEStronglyMeasurable Z₀ P :=
      ((hφ_meas q).comp (hξ q.1 0)).aestronglyMeasurable
    have hZ₀_int : Integrable Z₀ P := (h_nsg q.1 x_z).integrable hZ₀_meas
    have hg0_int : Integrable (fun ω ↦ g q.1 x_z (ξ q.1 0 ω)) P := by
      have heq : (fun ω ↦ g q.1 x_z (ξ q.1 0 ω)) = fun ω ↦ Z₀ ω + gradFi q.1 x_z := by
        ext ω
        simp [Z₀]
      rw [heq]
      exact hZ₀_int.add (integrable_const _)
    have hZ₀_mean : ∫ ω, Z₀ ω ∂P = 0 := by
      have hsub := integral_sub hg0_int (integrable_const (gradFi q.1 x_z))
      simpa [Z₀, h_unbiased q.1 x_z] using hsub
    rw [(hW_id q).integral_eq, hZ₀_mean]
  have hW_nsg : ∀ q ∈ (Finset.univ : Finset (Fin M × Fin H)), HasNormSubgaussian (W q) σ P :=
    fun q _ ↦ (h_nsg q.1 x_z).identDistrib (hW_id q).symm
  have hcard_ge : 1 ≤ #(Finset.univ : Finset (Fin M × Fin H)) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos hM hH
  have hK_ge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := zero_lt_one.trans_le hK_ge
  have hδK0 : 0 < δ / (K : ℝ) := div_pos hδ0 hK_pos
  have hδK1 : δ / (K : ℝ) < 1 := by
    rw [div_lt_one hK_pos]
    exact hδ1.trans_le hK_ge
  have hconc := hW_indep.measureReal_norm_avg_le_euclidean_of_hasNormSubgaussian
    hW_meas hW_mean hW_nsg hd hcard_ge hδK0 hδK1
  have hcard_eq : (#(Finset.univ : Finset (Fin M × Fin H)) : ℝ) = (M : ℝ) * (H : ℝ) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  let GoodSlice : Set Ω := {ω |
    ‖((M * H : ℕ) : ℝ)⁻¹ • ∑ q : Fin M × Fin H, W q ω‖ ≤
      12 * Real.sqrt ((σ ^ 2 / ((M : ℝ) * (H : ℝ))) *
        Real.log (2 * (d : ℝ) / (δ / (K : ℝ))))}
  have hGood_meas : MeasurableSet GoodSlice := by
    have hnorm_meas : Measurable fun ω ↦
        ‖((M * H : ℕ) : ℝ)⁻¹ • ∑ q : Fin M × Fin H, W q ω‖ := by
      refine continuous_norm.measurable.comp ?_
      exact (Finset.measurable_sum Finset.univ fun q _ ↦
        ((hg q.1).comp (measurable_const.prodMk (hξ q.1 (k * H + q.2)))).sub
          measurable_const).const_smul ((M * H : ℕ) : ℝ)⁻¹
    exact measurableSet_Iic.preimage hnorm_meas
  have hGood_prob : 1 - δ / (K : ℝ) ≤ P.real GoodSlice := by
    simpa [GoodSlice, hcard_eq, Nat.cast_mul] using hconc
  have hsub : {ω | R < ‖((M * H : ℕ) : ℝ)⁻¹ • ∑ q : Fin M × Fin H, W q ω‖ ^ 2} ⊆
      GoodSliceᶜ := by
    intro ω hω hgood
    simp only [Set.mem_ofPred_eq] at hω
    simp only [GoodSlice, Set.mem_ofPred_eq] at hgood
    have hKT : (K : ℝ) ≤ (T : ℝ) := by
      have hKT_nat : K ≤ T := by
        rw [hT]
        exact Nat.le_mul_of_pos_right K hH
      exact_mod_cast hKT_nat
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hlog_pos1 : 0 < Real.log (2 * (d : ℝ) / (δ / (K : ℝ))) := by
      refine Real.log_pos ?_
      rw [one_lt_div hδK0]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hlog_le : Real.log (2 * (d : ℝ) / (δ / (K : ℝ))) ≤
        Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_div_eq_mul_div]
      gcongr
    have hsq :
        ‖((M * H : ℕ) : ℝ)⁻¹ • ∑ q : Fin M × Fin H, W q ω‖ ^ 2 ≤ R := by
      have hsq1 :
          ‖((M * H : ℕ) : ℝ)⁻¹ • ∑ q : Fin M × Fin H, W q ω‖ ^ 2 ≤
            (12 * Real.sqrt ((σ ^ 2 / ((M : ℝ) * (H : ℝ))) *
              Real.log (2 * (d : ℝ) / (δ / (K : ℝ))))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgood 2
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
      have h_rad_nn : 0 ≤ (σ ^ 2 / ((M : ℝ) * (H : ℝ))) *
          Real.log (2 * (d : ℝ) / (δ / (K : ℝ))) := by positivity
      rw [mul_pow, Real.sq_sqrt h_rad_nn] at hsq1
      have hR_le :
          (12 : ℝ) ^ 2 * ((σ ^ 2 / ((M : ℝ) * (H : ℝ))) *
            Real.log (2 * (d : ℝ) / (δ / (K : ℝ)))) ≤ R := by
        dsimp only [R]
        rw [show (12 : ℝ) ^ 2 * ((σ ^ 2 / ((M : ℝ) * (H : ℝ))) *
            Real.log (2 * (d : ℝ) / (δ / (K : ℝ)))) =
          (12 : ℝ) ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) *
            Real.log (2 * (d : ℝ) / (δ / (K : ℝ))) by ring]
        gcongr
      exact hsq1.trans hR_le
    linarith
  have hcompl : P.real GoodSliceᶜ ≤ δ / (K : ℝ) := by
    rw [probReal_compl_eq_one_sub hGood_meas]
    linarith
  exact (measureReal_mono hsub).trans hcompl

private lemma batchedFl_round_noise_prob_le {Ξ Ω : Type*} {d M T K H : ℕ}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {gradFi : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin M → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin M → ℕ → Ω → Ξ} {σ δ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hK : 1 ≤ K) (hH : 1 ≤ H) (hT : T = K * H)
    (hgradFi : ∀ i, Measurable (gradFi i))
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hξ : ∀ i t, Measurable (ξ i t))
    (h_all : iIndepFun (fun p : Fin M × ℕ ↦ ξ p.1 p.2) P)
    (h_id : ∀ i t, IdentDistrib (ξ i t) (ξ i 0) P P)
    (h_unbiased : ∀ i x, ∫ ω, g i x (ξ i 0 ω) ∂P = gradFi i x)
    (h_nsg : ∀ i x, HasNormSubgaussian (fun ω ↦ g i x (ξ i 0 ω) - gradFi i x) σ P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    P.real {ω |
      (12 : ℝ) ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) <
        ‖batchedFlAvgNoise M (flGlobalGrad M gradFi) g ξ α H x₀ k ω‖ ^ 2} ≤
      δ / (K : ℝ) := by
  let R : ℝ :=
    (12 : ℝ) ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
  let S_pref : Finset (Fin M × ℕ) := Finset.univ ×ˢ Finset.range (k * H)
  let S_round : Finset (Fin M × ℕ) := Finset.univ ×ˢ Finset.Ico (k * H) (k * H + H)
  have hdisj : Disjoint S_pref S_round := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product, Finset.mem_range] at hp1
    rw [Finset.mem_product, Finset.mem_Ico] at hp2
    omega
  have h_finset := h_all.indepFun_finset S_pref S_round hdisj (fun p ↦ hξ p.1 p.2)
  let toPref : (↥S_pref → Ξ) → (Fin M × Fin (k * H) → Ξ) := fun u p ↦
    u ⟨(p.1, (p.2 : ℕ)), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr p.2.isLt⟩⟩
  let toRound : (↥S_round → Ξ) → (Fin M × Fin H → Ξ) := fun v q ↦
    v ⟨(q.1, k * H + (q.2 : ℕ)), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left q.2.isLt _⟩⟩⟩
  have h_toPref_meas : Measurable toPref := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have h_toRound_meas : Measurable toRound := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  let X_pref : Ω → Fin M × Fin (k * H) → Ξ := fun ω p ↦ ξ p.1 p.2 ω
  let Y_round : Ω → Fin M × Fin H → Ξ := fun ω q ↦ ξ q.1 (k * H + q.2) ω
  have hXY : IndepFun X_pref Y_round P := h_finset.comp h_toPref_meas h_toRound_meas
  have hX_meas : Measurable X_pref := measurable_pi_iff.mpr fun p ↦ hξ p.1 p.2
  have hY_meas : Measurable Y_round := measurable_pi_iff.mpr fun q ↦ hξ q.1 (k * H + q.2)
  let errMap : (Fin M × Fin (k * H) → Ξ) → (Fin M × Fin H → Ξ) →
      EuclideanSpace ℝ (Fin d) := fun z w ↦
    ((M * H : ℕ) : ℝ)⁻¹ • ∑ q : Fin M × Fin H,
      (g q.1 (batchedFlGlobalTraj M g α H x₀ k z) (w q) -
        gradFi q.1 (batchedFlGlobalTraj M g α H x₀ k z))
  have herr_meas : Measurable (fun p : (Fin M × Fin (k * H) → Ξ) × (Fin M × Fin H → Ξ) ↦
      ‖errMap p.1 p.2‖ ^ 2) := by
    have htraj : Measurable (fun p : (Fin M × Fin (k * H) → Ξ) × (Fin M × Fin H → Ξ) ↦
        batchedFlGlobalTraj M g α H x₀ k p.1) :=
      (measurable_batchedFlGlobalTraj α H x₀ hg k).comp measurable_fst
    have hsum : Measurable (fun p : (Fin M × Fin (k * H) → Ξ) × (Fin M × Fin H → Ξ) ↦
        ∑ q : Fin M × Fin H,
          (g q.1 (batchedFlGlobalTraj M g α H x₀ k p.1) (p.2 q) -
            gradFi q.1 (batchedFlGlobalTraj M g α H x₀ k p.1))) := by
      refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
      have hgq : Measurable (fun p : (Fin M × Fin (k * H) → Ξ) × (Fin M × Fin H → Ξ) ↦
          g q.1 (batchedFlGlobalTraj M g α H x₀ k p.1) (p.2 q)) :=
        (hg q.1).comp (htraj.prodMk ((measurable_pi_apply q).comp measurable_snd))
      exact hgq.sub ((hgradFi q.1).comp htraj)
    exact ((continuous_norm.pow 2).measurable).comp (hsum.const_smul ((M * H : ℕ) : ℝ)⁻¹)
  let E : Set ((Fin M × Fin (k * H) → Ξ) × (Fin M × Fin H → Ξ)) :=
    {p | R < ‖errMap p.1 p.2‖ ^ 2}
  have hE_meas : MeasurableSet E := measurableSet_Ioi.preimage herr_meas
  have h_event_eq :
      {ω | R < ‖batchedFlAvgNoise M (flGlobalGrad M gradFi) g ξ α H x₀ k ω‖ ^ 2} =
        {ω | (X_pref ω, Y_round ω) ∈ E} := by
    ext ω
    simp only [Set.mem_ofPred_eq, E]
    rw [batchedFlAvgNoise_eq_avg hH]
    simp_rw [batchedFlGlobalIter_eq_traj]
    rfl
  rw [h_event_eq]
  refine hXY.measureReal_pair_mem_le hX_meas hY_meas hE_meas fun z ↦ ?_
  exact batchedFl_round_slice_prob_le hd hM hK hH hT hg hξ h_all h_id h_unbiased h_nsg hδ0 hδ1
    k (batchedFlGlobalTraj M g α H x₀ k z)

/-- High-probability bound on the squared norm of the averaged `Batched FL` gradient noise
simultaneously across all communication rounds `k < K` (`c = 12`). -/
theorem batchedFl_noise_sq_norm_high_prob :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ξ Ω : Type*} {d M T K H : ℕ} [MeasurableSpace Ξ] [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P]
      {gradFi : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {g : Fin M → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
      {ξ : Fin M → ℕ → Ω → Ξ} {σ δ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)},
      1 ≤ d → 1 ≤ M → 1 ≤ K → 1 ≤ H → T = K * H →
      (∀ i, Measurable (gradFi i)) →
      (∀ i, Measurable (Function.uncurry (g i))) →
      (∀ i t, Measurable (ξ i t)) →
      iIndepFun (fun i ω (t : ℕ) ↦ ξ i t ω) P →
      (∀ i, iIndepFun (ξ i) P) →
      (∀ i t, IdentDistrib (ξ i t) (ξ i 0) P P) →
      (∀ i x, ∫ ω, g i x (ξ i 0 ω) ∂P = gradFi i x) →
      (∀ i x, HasNormSubgaussian (fun ω ↦ g i x (ξ i 0 ω) - gradFi i x) σ P) →
      0 < δ → δ < 1 →
      1 - δ ≤ P.real {ω | ∀ k < K,
        ‖batchedFlAvgNoise M (flGlobalGrad M gradFi) g ξ α H x₀ k ω‖ ^ 2 ≤
          c ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)} := by
  refine ⟨12, by norm_num, ?_⟩
  intro Ξ Ω d M T K H _ _ P _ gradFi g ξ σ δ α x₀
    hd hM hK hH hT hgradFi hg hξ h_proc h_time h_id h_unbiased h_nsg hδ0 hδ1
  have h_all : iIndepFun (fun p : Fin M × ℕ ↦ ξ p.1 p.2) P :=
    iIndepFun_uncurry_of_indep_process h_proc h_time
  let R : ℝ := (12 : ℝ) ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
  let Good : Set Ω := {ω | ∀ k < K,
    ‖batchedFlAvgNoise M (flGlobalGrad M gradFi) g ξ α H x₀ k ω‖ ^ 2 ≤ R}
  let Bad : ℕ → Set Ω := fun k ↦ {ω |
    R < ‖batchedFlAvgNoise M (flGlobalGrad M gradFi) g ξ α H x₀ k ω‖ ^ 2}
  have hcompl : Goodᶜ = ⋃ k ∈ Finset.range K, Bad k := by
    ext ω
    simp only [Good, Bad, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_range, not_forall, not_le, exists_prop]
  have hbad_le : P.real Goodᶜ ≤ δ := by
    rw [hcompl]
    calc P.real (⋃ k ∈ Finset.range K, Bad k)
        ≤ ∑ k ∈ Finset.range K, P.real (Bad k) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range K, δ / (K : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact batchedFl_round_noise_prob_le hd hM hK hH hT hgradFi hg hξ h_all h_id
            h_unbiased h_nsg hδ0 hδ1 k
      _ = δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_div_cancel₀ δ hK0
  have huniv : (1 : ℝ) ≤ P.real Good + P.real Goodᶜ := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real (Good ∪ Goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ P.real Good + P.real Goodᶜ := measureReal_union_le Good Goodᶜ
  change 1 - δ ≤ P.real Good
  linarith

private lemma batchedFl_stronglyConvex_omega {Ξ Ω : Type*} {d M T K H : ℕ}
    {f : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradFi : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin M → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin M → ℕ → Ω → Ξ} {L μ σ δ α c : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hK : 1 ≤ K) (hH : 1 ≤ H) (hT : T = K * H)
    (hK_eq : (K : ℝ) = 4 * (L / μ) * Real.log ((M : ℝ) * (T : ℝ)))
    (hL : 0 < L) (hμ : 0 < μ)
    (hderiv : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (gradFi i x)) x)
    (hsmooth : TauCeti.HasLipschitzGrad L (flGlobalObj M f) (flGlobalGrad M gradFi))
    (hconv : StrongConvexOn Set.univ μ (flGlobalObj M f))
    (hmin : IsMinOn (flGlobalObj M f) Set.univ xStar)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : α = 1 / (2 * L)) {ω : Ω}
    (hω : ∀ k < K, ‖batchedFlAvgNoise M (flGlobalGrad M gradFi) g ξ α H x₀ k ω‖ ^ 2 ≤
      c ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)) :
    flGlobalObj M f (batchedFlGlobalIter M g ξ α H x₀ K ω) - flGlobalObj M f xStar ≤
      (flGlobalObj M f x₀ - flGlobalObj M f xStar) / ((M : ℝ) * (T : ℝ)) +
        16 * c ^ 2 * (L / μ) * σ ^ 2 / (μ * ((M : ℝ) * (T : ℝ))) *
          Real.log ((M : ℝ) * (T : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
  have hPL := isPolyakLojasiewicz_of_strongConvexOn hμ hconv
    (hasFDerivAt_flGlobalObj M f gradFi hderiv) hmin
  have hne : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
      simp at h0⟩⟩
  have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαL : α * L ≤ 1 / 2 := by
    rw [hα]
    have hL0 : L ≠ 0 := hL.ne'
    have heq : 1 / (2 * L) * L = 1 / 2 := by
      field_simp
    linarith
  have hαμ : α * μ ≤ 1 / 2 := by
    have hmul : α * μ ≤ α * L := mul_le_mul_of_nonneg_left hμL hα0
    linarith
  let B : ℝ := c ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
  have hB : 0 ≤ B := by
    have hlog : 0 ≤ Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hδ0]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by
        have : 1 ≤ T := hT ▸ Nat.mul_pos hK hH
        exact_mod_cast this
      nlinarith
    have hMH : 0 ≤ (M : ℝ) * (H : ℝ) := by positivity
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hMH) hlog
  let r : ℕ → ℝ := fun k ↦
    flGlobalObj M f (batchedFlGlobalIter M g ξ α H x₀ k ω) - flGlobalObj M f xStar
  have hr0 : 0 ≤ r 0 := hPL.sub_nonneg _
  have hrec : ∀ k < K, r (k + 1) ≤ (1 - α * μ / 2) * r k + 2 * α * B := by
    intro k hk
    have hdesc := batchedFl_one_step_descent hsmooth hM hα0 hαL g ξ H x₀ k ω xStar
    have hpl_k := hPL.two_mul_sub_le_norm_sq (batchedFlGlobalIter M g ξ α H x₀ k ω)
    have hnoise_k : ‖(M : ℝ)⁻¹ • ∑ i : Fin M,
        batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω -
        flGlobalGrad M gradFi (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2 ≤ B := by
      simpa [← batchedFlAvgNoise_def] using hω k hk
    have hgrad_term : (α / 4) * (2 * μ * r k) ≤
        (α / 4) * ‖flGlobalGrad M gradFi (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpl_k (by positivity)
    have hnoise_term : 2 * α * ‖(M : ℝ)⁻¹ • ∑ i : Fin M,
        batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω -
        flGlobalGrad M gradFi (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2 ≤ 2 * α * B :=
      mul_le_mul_of_nonneg_left hnoise_k (by positivity)
    dsimp only [r] at hgrad_term ⊢
    linarith
  have hexp := strongly_convex_inexact_recursion_exp_bound hr0 hμ hα0 hαμ hB hrec
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 1 ≤ T := hT ▸ Nat.mul_pos hK hH
    exact_mod_cast this
  have hT_eq : (T : ℝ) = (K : ℝ) * (H : ℝ) := by exact_mod_cast hT
  have hlogMT_ne : Real.log ((M : ℝ) * (T : ℝ)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hK_eq
    linarith
  have hexp_eq : Real.exp (-(α * μ / 2) * (K : ℝ)) = ((M : ℝ) * (T : ℝ))⁻¹ := by
    have h_arg : -(α * μ / 2) * (K : ℝ) = -Real.log ((M : ℝ) * (T : ℝ)) := by
      rw [hα, hK_eq]
      have hL0 : L ≠ 0 := hL.ne'
      have hμ0 : μ ≠ 0 := hμ.ne'
      field_simp
      ring
    rw [h_arg, Real.exp_neg, Real.exp_log (mul_pos hM_pos hT_pos)]
  have hB_eq : (4 / μ) * B =
      16 * c ^ 2 * (L / μ) * σ ^ 2 / (μ * ((M : ℝ) * (T : ℝ))) *
        Real.log ((M : ℝ) * (T : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
    dsimp only [B]
    have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hμ0 : μ ≠ 0 := hμ.ne'
    have hL0 : L ≠ 0 := hL.ne'
    have hT0 : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hMH_eq : (M : ℝ) * (H : ℝ) =
        (M : ℝ) * (T : ℝ) / (4 * (L / μ) * Real.log ((M : ℝ) * (T : ℝ))) := by
      have hdiv : (M : ℝ) * (T : ℝ) =
          (M : ℝ) * (H : ℝ) * (4 * (L / μ) * Real.log ((M : ℝ) * (T : ℝ))) := by
        calc (M : ℝ) * (T : ℝ) = (M : ℝ) * ((K : ℝ) * (H : ℝ)) := by rw [hT_eq]
          _ = (M : ℝ) * (H : ℝ) * (K : ℝ) := by ring
          _ = (M : ℝ) * (H : ℝ) * (4 * (L / μ) * Real.log ((M : ℝ) * (T : ℝ))) := by rw [hK_eq]
      exact (eq_div_iff (by rw [← hK_eq]; exact hK_pos.ne')).mpr hdiv.symm
    rw [hMH_eq]
    field_simp
    ring
  rw [hexp_eq, hB_eq] at hexp
  simpa [r, div_eq_mul_inv, mul_comm] using hexp

/-- High-probability last-iterate convergence rate for `Batched FL` on smooth strongly convex
global objectives (Theorem 3, `main_v4.tex:655–660`). Local objectives `f i` need only be Fréchet
differentiable (`HasFDerivAt (f i) (innerSL ℝ (gradFi i x)) x`), with no local smoothness or
convexity assumptions. -/
theorem batchedFl_stronglyConvex_convergence :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ξ Ω : Type*} {d M T K H : ℕ} [MeasurableSpace Ξ] [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P]
      {f : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
      {gradFi : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {g : Fin M → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
      {ξ : Fin M → ℕ → Ω → Ξ} {L μ σ δ α : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)},
      1 ≤ d → 1 ≤ M → 1 ≤ K → 1 ≤ H → T = K * H →
      (K : ℝ) = 4 * (L / μ) * Real.log ((M : ℝ) * (T : ℝ)) →
      0 < L → 0 < μ →
      (∀ i x, HasFDerivAt (f i) (innerSL ℝ (gradFi i x)) x) →
      TauCeti.HasLipschitzGrad L (flGlobalObj M f) (flGlobalGrad M gradFi) →
      StrongConvexOn Set.univ μ (flGlobalObj M f) →
      IsMinOn (flGlobalObj M f) Set.univ xStar →
      (∀ i, Measurable (Function.uncurry (g i))) →
      (∀ i t, Measurable (ξ i t)) →
      iIndepFun (fun i ω (t : ℕ) ↦ ξ i t ω) P →
      (∀ i, iIndepFun (ξ i) P) →
      (∀ i t, IdentDistrib (ξ i t) (ξ i 0) P P) →
      (∀ i x, ∫ ω, g i x (ξ i 0 ω) ∂P = gradFi i x) →
      (∀ i x, HasNormSubgaussian (fun ω ↦ g i x (ξ i 0 ω) - gradFi i x) σ P) →
      0 < δ → δ < 1 → α = 1 / (2 * L) →
      1 - δ ≤ P.real {ω |
        flGlobalObj M f (batchedFlGlobalIter M g ξ α H x₀ K ω) - flGlobalObj M f xStar ≤
          (flGlobalObj M f x₀ - flGlobalObj M f xStar) / ((M : ℝ) * (T : ℝ)) +
            16 * c ^ 2 * (L / μ) * σ ^ 2 / (μ * ((M : ℝ) * (T : ℝ))) *
              Real.log ((M : ℝ) * (T : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)} := by
  obtain ⟨c, hc0, hnoise⟩ := batchedFl_noise_sq_norm_high_prob
  refine ⟨c, hc0, ?_⟩
  intro Ξ Ω d M T K H _ _ P _ f gradFi g ξ L μ σ δ α x₀ xStar
    hd hM hK hH hT hK_eq hL hμ hderiv hsmooth hconv hmin
    hg hξ h_proc h_time h_id h_unbiased h_nsg hδ0 hδ1 hα
  have hgradFi : ∀ i, Measurable (gradFi i) :=
    fun i ↦ measurable_of_forall_hasFDerivAt_euclidean (hderiv i)
  have hprob := hnoise hd hM hK hH hT hgradFi hg hξ h_proc h_time h_id h_unbiased h_nsg hδ0 hδ1
    (α := α) (x₀ := x₀)
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  exact batchedFl_stronglyConvex_omega hd hM hK hH hT hK_eq hL hμ hderiv hsmooth hconv hmin
    hδ0 hδ1 hα hω

private lemma batchedFl_nonconvex_omega {Ξ Ω : Type*} {d M T K H : ℕ}
    {f : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradFi : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin M → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin M → ℕ → Ω → Ξ} {L σ δ α c : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hH : 1 ≤ H) (hT : T = K * H)
    (hK_eq : (K : ℝ) = Real.sqrt ((M : ℝ) * (T : ℝ))) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L (flGlobalObj M f) (flGlobalGrad M gradFi))
    (hmin : IsMinOn (flGlobalObj M f) Set.univ xStar)
    (hα : α = 1 / (2 * L)) {ω : Ω}
    (hω : ∀ k < K, ‖batchedFlAvgNoise M (flGlobalGrad M gradFi) g ξ α H x₀ k ω‖ ^ 2 ≤
      c ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)) :
    (K : ℝ)⁻¹ * ∑ k : Fin K,
        ‖flGlobalGrad M gradFi (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2 ≤
      8 * L * (flGlobalObj M f x₀ - flGlobalObj M f xStar) / Real.sqrt ((M : ℝ) * (T : ℝ)) +
        8 * c ^ 2 * σ ^ 2 / Real.sqrt ((M : ℝ) * (T : ℝ)) *
          Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hαL : α * L ≤ 1 / 2 := by
    rw [hα]
    have hL0 : L ≠ 0 := hL.ne'
    have heq : 1 / (2 * L) * L = 1 / 2 := by
      field_simp
    linarith
  let B : ℝ := c ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
  let r : ℕ → ℝ := fun k ↦
    flGlobalObj M f (batchedFlGlobalIter M g ξ α H x₀ k ω) - flGlobalObj M f xStar
  let gSq : ℕ → ℝ := fun k ↦
    ‖flGlobalGrad M gradFi (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2
  have hrK : 0 ≤ r K := sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hrec : ∀ k < K, r (k + 1) ≤ r k - (α / 4) * gSq k + 2 * α * B := by
    intro k hk
    have hdesc := batchedFl_one_step_descent hsmooth hM hα_pos.le hαL g ξ H x₀ k ω xStar
    have hnoise_k : ‖(M : ℝ)⁻¹ • ∑ i : Fin M,
        batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω -
        flGlobalGrad M gradFi (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2 ≤ B := by
      simpa [← batchedFlAvgNoise_def] using hω k hk
    have hnoise_term : 2 * α * ‖(M : ℝ)⁻¹ • ∑ i : Fin M,
        batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω -
        flGlobalGrad M gradFi (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2 ≤ 2 * α * B :=
      mul_le_mul_of_nonneg_left hnoise_k (by positivity)
    dsimp only [r, gSq]
    linarith
  have htel := nonconvex_inexact_telescoping_bound hK hα_pos hrK hrec
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 1 ≤ T := hT ▸ Nat.mul_pos hK hH
    exact_mod_cast this
  have hMT_pos : 0 < (M : ℝ) * (T : ℝ) := mul_pos hM_pos hT_pos
  have hsqrt_pos : 0 < Real.sqrt ((M : ℝ) * (T : ℝ)) := Real.sqrt_pos.mpr hMT_pos
  have hT_eq : (T : ℝ) = (K : ℝ) * (H : ℝ) := by exact_mod_cast hT
  have hMH_eq : (M : ℝ) * (H : ℝ) = Real.sqrt ((M : ℝ) * (T : ℝ)) := by
    refine mul_right_cancel₀ hsqrt_pos.ne' ?_
    calc ((M : ℝ) * (H : ℝ)) * Real.sqrt ((M : ℝ) * (T : ℝ))
        = (M : ℝ) * ((K : ℝ) * (H : ℝ)) := by rw [← hK_eq]; ring
      _ = (M : ℝ) * (T : ℝ) := by rw [hT_eq]
      _ = Real.sqrt ((M : ℝ) * (T : ℝ)) * Real.sqrt ((M : ℝ) * (T : ℝ)) :=
          (Real.mul_self_sqrt hMT_pos.le).symm
  have h1_eq : 4 * r 0 / (α * (K : ℝ)) =
      8 * L * (flGlobalObj M f x₀ - flGlobalObj M f xStar) / Real.sqrt ((M : ℝ) * (T : ℝ)) := by
    rw [hα, hK_eq]
    have hr0_eq : r 0 = flGlobalObj M f x₀ - flGlobalObj M f xStar := by simp [r]
    rw [hr0_eq]
    have hL0 : L ≠ 0 := hL.ne'
    have hsq0 : Real.sqrt ((M : ℝ) * (T : ℝ)) ≠ 0 := hsqrt_pos.ne'
    field_simp
    ring
  have h2_eq : 8 * B =
      8 * c ^ 2 * σ ^ 2 / Real.sqrt ((M : ℝ) * (T : ℝ)) *
        Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
    dsimp only [B]
    rw [hMH_eq]
    ring
  rw [h1_eq, h2_eq] at htel
  simpa [gSq] using htel

/-- High-probability gradient-norm convergence rate for `Batched FL` on smooth non-convex
global objectives (Theorem 4, `main_v4.tex:713–718`). -/
theorem batchedFl_nonconvex_convergence :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ξ Ω : Type*} {d M T K H : ℕ} [MeasurableSpace Ξ] [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P]
      {f : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
      {gradFi : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {g : Fin M → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
      {ξ : Fin M → ℕ → Ω → Ξ} {L σ δ α : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)},
      1 ≤ d → 1 ≤ M → 1 ≤ K → 1 ≤ H → T = K * H →
      (K : ℝ) = Real.sqrt ((M : ℝ) * (T : ℝ)) →
      0 < L →
      (∀ i x, HasFDerivAt (f i) (innerSL ℝ (gradFi i x)) x) →
      TauCeti.HasLipschitzGrad L (flGlobalObj M f) (flGlobalGrad M gradFi) →
      IsMinOn (flGlobalObj M f) Set.univ xStar →
      (∀ i, Measurable (Function.uncurry (g i))) →
      (∀ i t, Measurable (ξ i t)) →
      iIndepFun (fun i ω (t : ℕ) ↦ ξ i t ω) P →
      (∀ i, iIndepFun (ξ i) P) →
      (∀ i t, IdentDistrib (ξ i t) (ξ i 0) P P) →
      (∀ i x, ∫ ω, g i x (ξ i 0 ω) ∂P = gradFi i x) →
      (∀ i x, HasNormSubgaussian (fun ω ↦ g i x (ξ i 0 ω) - gradFi i x) σ P) →
      0 < δ → δ < 1 → α = 1 / (2 * L) →
      1 - δ ≤ P.real {ω |
        (K : ℝ)⁻¹ * ∑ k : Fin K,
          ‖flGlobalGrad M gradFi (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2 ≤
          8 * L * (flGlobalObj M f x₀ - flGlobalObj M f xStar) / Real.sqrt ((M : ℝ) * (T : ℝ)) +
            8 * c ^ 2 * σ ^ 2 / Real.sqrt ((M : ℝ) * (T : ℝ)) *
              Real.log (2 * (d : ℝ) * (T : ℝ) / δ)} := by
  obtain ⟨c, hc0, hnoise⟩ := batchedFl_noise_sq_norm_high_prob
  refine ⟨c, hc0, ?_⟩
  intro Ξ Ω d M T K H _ _ P _ f gradFi g ξ L σ δ α x₀ xStar
    hd hM hK hH hT hK_eq hL hderiv hsmooth hmin
    hg hξ h_proc h_time h_id h_unbiased h_nsg hδ0 hδ1 hα
  have hgradFi : ∀ i, Measurable (gradFi i) :=
    fun i ↦ measurable_of_forall_hasFDerivAt_euclidean (hderiv i)
  have hprob := hnoise hd hM hK hH hT hgradFi hg hξ h_proc h_time h_id h_unbiased h_nsg hδ0 hδ1
    (α := α) (x₀ := x₀)
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  exact batchedFl_nonconvex_omega hM hK hH hT hK_eq hL hsmooth hmin hα hω

end HighProbAndConvergence

end Papers.arxiv_2609_12765.Optimization

end

end
