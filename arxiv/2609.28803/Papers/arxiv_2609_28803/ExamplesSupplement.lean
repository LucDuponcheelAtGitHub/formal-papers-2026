module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Shahsavand and M. Abolghasemi,
   "New Generalized Dual Banach Frames", arXiv:2609.28803 (v1),
   https://arxiv.org/abs/2609.28803.
   Original paper copyright (c) 2026 S. Shahsavand and M. Abolghasemi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2609_28803.Examples

import Mathlib.Analysis.PSeries
import Papers.arxiv_2609_28803.Construction

/-!
# Dual-Space Examples, Example 2.19, and Boundary Counterexamples

This module complements `Papers.arxiv_2609_28803.Examples` by formalizing:

* **Section 3, Examples 3.2 & 3.3 (dual-space half)**: for `X = X_a = ℓ^2`, `x_i = e_i`, and
  `f_i = λ • e_i^*`, `{x_i}` is a dual-space pseudo-dual Banach frame for `{f_i}` whenever `λ ≠ 0`
  (`example3_2_isDualSpacePseudoDualBanachFrame`), a dual-space approximately dual Banach frame
  whenever `‖1 - λ‖ < 1` (`example3_2_isDualSpaceApproxDualBanachFrame`), simultaneously both at
  `λ = 1 / 2` (`example3_2_dualSpace_half`), and pseudo-dual without approximate duality at
  `λ = 2` (`example3_2_dualSpace_two`).
* **Section 2, Example 2.19 (`C([0, 1], ℝ)`)**: formalizes the impossibility of a `g`-dual Banach
  frame for the monomials `x_i(t) = t^i` on `C([0, 1], ℝ)`
  (`erratum_example2_19_power_series_not_gDual`) alongside the conditional scaling law under
  `ψ = 2 • id` with the corrected operator `(1 / 4) • A = ψ⁻¹ A ψ⁻¹`
  (`example2_19_scaling_conditional`).
* **Section 2, Example 2.2 (counterexamples)**: `{e_i}` is not synthesis `ℓ^∞`-Bessel in `ℓ^1`
  (`erratum_example2_2_not_synthesis_lp_infty`), and even over `X_a = ℓ^1`, `{e_i}` is not a dual
  Banach frame for `{e_i^*}` in `(ℓ^1)^*` (`erratum_example2_2_not_dualSpaceDualBanachFrame`).
* **Section 1 & Theorem 2.12 (nonlinear normalized duality map)**: explicit normalized duality
  mapping on `ℓ^3(ℕ, ℝ)` (`exampleL3DualityMap`, `example_l3_isNormalizedDualityMap`),
  nonlinearity of `xaFrameMap` (`erratum_sec1_nonlinear_duality_map`), and nonlinearity of `S_0`
  in Theorem 2.12(1) (`erratum_thm2_12_nonlinear_S0`).
* **Necessity of CB-, RCB-, and `X_a`-Bessel hypotheses**: non-CB counterexamples for Theorems 2.6
  and 2.7 (`erratum_thm2_6_non_cb_fails`, `erratum_thm2_7_non_cb_fails`), missing analysis-Bessel
  failure in Theorem 2.7 (`erratum_thm2_7_missing_analysisBessel`), and non-RCB counterexample
  for Theorem 3.4(6) (`erratum_thm3_4_6_non_rcb_fails`).
-/

public section

namespace Papers.arxiv_2609_28803

open Filter Function Set Topology
open SequenceSpace NormedSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty

/-! ### Private helpers -/

private theorem summable_norm_lp_one' {𝕜 : Type*} [RCLike 𝕜]
    (x : lp (fun _ : ℕ ↦ 𝕜) 1) : Summable fun i : ℕ ↦ ‖x i‖ := by
  have h := (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simpa using h

private theorem lp_one_norm_eq_tsum {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ‖x‖ = ∑' i : ℕ, ‖x i‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp

private noncomputable def lpOneSumFunctional : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  LinearMap.mkContinuous
    { toFun v := ∑' i : ℕ, v i
      map_add' u v := by
        have hu : Summable (fun i : ℕ ↦ u i) := (summable_norm_lp_one' u).of_norm
        have hv : Summable (fun i : ℕ ↦ v i) := (summable_norm_lp_one' v).of_norm
        simpa using hu.tsum_add hv
      map_smul' r v := by
        have hv : Summable (fun i : ℕ ↦ v i) := (summable_norm_lp_one' v).of_norm
        simpa [smul_eq_mul] using hv.tsum_mul_left r }
    1
    fun v ↦ by
      rw [one_mul, lp_one_norm_eq_tsum]
      have hv : Summable (fun i : ℕ ↦ ‖v i‖) := summable_norm_lp_one' v
      have htsum : ‖∑' i : ℕ, v i‖ ≤ ∑' i : ℕ, ‖v i‖ := norm_tsum_le_tsum_norm hv
      simpa [Real.norm_eq_abs] using htsum

private theorem lpOneSumFunctional_apply (v : lp (fun _ : ℕ ↦ ℝ) 1) :
    lpOneSumFunctional v = ∑' i : ℕ, v i := (rfl)

private theorem lpOneSumFunctional_single (i : ℕ) :
    lpOneSumFunctional (lp.single (E := fun _ : ℕ ↦ ℝ) 1 i 1) = 1 := by
  rw [lpOneSumFunctional_apply]
  have h0 (j : ℕ) : (lp.single (E := fun _ : ℕ ↦ ℝ) 1 i 1) j = if j = i then 1 else 0 := by
    by_cases hij : j = i <;> simp [lp.single_apply, hij]
  simp_rw [h0]
  exact tsum_ite_eq i 1

private theorem example3_2_dual_analysis_synthesis {𝕜 : Type*} [RCLike 𝕜] (lam : 𝕜) :
    ∃ (hf : IsAnalysisBessel (lpToSeqLM 𝕜 2)
        (fun i ↦ lam • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i))
      (hx : IsSynthesisBessel (lpToSeqLM 𝕜 2)
        (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)),
      (ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
          StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)).comp
        (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
          StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) =
        lam • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hf_eq :
      (fun i ↦ ((isBKSpace_lp 𝕜 2).coordCLM i).comp
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))) =
        fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i :=
    funext fun i ↦ by ext x; simp
  let hf0 : IsAnalysisBessel (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i) :=
    hf_eq ▸ isAnalysisBessel_of_isBKSpace_map (isBKSpace_lp 𝕜 2) (ContinuousLinearMap.id 𝕜 _)
  have hAK := isAKSpace_lp 𝕜 2 h2
  have hunit (i : ℕ) : hAK.unitVec i = lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1 := by
    apply (isBKSpace_lp 𝕜 2).injective
    ext j
    have h1 := congrFun (hAK.apply_unitVec i) j
    simpa [lp.single_apply, Pi.single_apply, unitSeq_apply] using h1
  have hx_eq :
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) =
        fun i ↦ (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) (hAK.unitVec i) :=
    funext fun i ↦ by rw [hunit i]; rfl
  have hx : IsSynthesisBessel (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) :=
    hx_eq ▸ isSynthesisBessel_of_isAKSpace_map hAK (ContinuousLinearMap.id 𝕜 _)
  have hU0 : analysisCLM hf0 = ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    analysisCLM_eq_of_apply (isBKSpace_lp 𝕜 2) hf0 fun _ ↦ by ext i; simp
  have hsyn : synthesisCLM hx = ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
    refine synthesisCLM_eq_of_tendsto hx fun c ↦ ?_
    refine (lp.hasSum_single h2 c).tendsto_sum_nat.congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [lpToSeqLM_apply] using lp.single_smul (E := fun _ : ℕ ↦ 𝕜) 2 i (c i) (1 : 𝕜)
  refine ⟨hf0.smul lam, hx, ?_⟩
  ext φ v
  simp [analysisCLM_smul (isBKSpace_lp 𝕜 2) hf0 lam, hU0, hsyn]

private theorem strongDual_lp_two_nontrivial {𝕜 : Type*} [RCLike 𝕜] :
    Nontrivial (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
  ⟨⟨lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 0, 0, fun h ↦ by
    have h0 := DFunLike.congr_fun h (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 1)
    simp at h0⟩⟩

/-! ### Section 3: Dual-space half of Examples 3.2 & 3.3 -/

section Examples3_2And3_3Dual

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Examples 3.2 & 3.3 (Dual-space pseudo-duality for `λ ≠ 0`)**: On `ℓ^2`, `{e_i}` is a
dual-space pseudo-dual Banach frame for `{λ e_i^*}` whenever `λ ≠ 0`. -/
theorem example3_2_isDualSpacePseudoDualBanachFrame {lam : 𝕜} (hlam : lam ≠ 0) :
    IsDualSpacePseudoDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)
      (fun i ↦ lam • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i) := by
  obtain ⟨hf, hx, hcomp⟩ := example3_2_dual_analysis_synthesis (𝕜 := 𝕜) lam
  rw [isDualSpacePseudoDualBanachFrame_def]
  refine ⟨hf, hx, ?_⟩
  rw [hcomp]
  refine ⟨⟨lam • ContinuousLinearMap.id 𝕜 _, lam⁻¹ • ContinuousLinearMap.id 𝕜 _, ?_, ?_⟩, rfl⟩
  · ext φ
    simp [inv_mul_cancel_left₀ hlam]
  · ext φ
    simp [mul_inv_cancel_left₀ hlam]

/-- **Examples 3.2 & 3.3 (Dual-space approximate duality for `‖1 - λ‖ < 1`)**: On `ℓ^2`, `{e_i}`
is a dual-space approximately dual Banach frame for `{λ e_i^*}` whenever `‖1 - λ‖ < 1`. -/
theorem example3_2_isDualSpaceApproxDualBanachFrame {lam : 𝕜} (hlam : ‖1 - lam‖ < 1) :
    IsDualSpaceApproxDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)
      (fun i ↦ lam • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i) := by
  have := strongDual_lp_two_nontrivial (𝕜 := 𝕜)
  obtain ⟨hf, hx, hcomp⟩ := example3_2_dual_analysis_synthesis (𝕜 := 𝕜) lam
  rw [isDualSpaceApproxDualBanachFrame_def]
  refine ⟨hf, hx, ?_⟩
  have hsub :
      ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) -
        lam • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) =
      (1 - lam) • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
    ext φ
    simp [sub_smul]
  rw [hcomp, hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  exact hlam

/-- **Examples 3.2 & 3.3 (Dual-space half at `λ = 1 / 2`)**: At `λ = 1 / 2`, `{e_i}` is
simultaneously a dual-space pseudo-dual and approximately dual Banach frame for `{(1/2) e_i^*}`. -/
theorem example3_2_dualSpace_half :
    IsDualSpacePseudoDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)
      (fun i ↦ (1 / 2 : 𝕜) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i) ∧
    IsDualSpaceApproxDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)
      (fun i ↦ (1 / 2 : 𝕜) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i) := by
  refine ⟨example3_2_isDualSpacePseudoDualBanachFrame (by norm_num),
    example3_2_isDualSpaceApproxDualBanachFrame ?_⟩
  have h1 : (1 : 𝕜) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  norm_num

/-- **Examples 3.2 & 3.3 (Dual-space half at `λ = 2`)**: At `λ = 2`, `{e_i}` is a dual-space
pseudo-dual Banach frame for `{2 e_i^*}` that is NOT a dual-space approximately dual Banach frame
(`‖id - U* V*‖ = 1`). -/
theorem example3_2_dualSpace_two :
    IsDualSpacePseudoDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)
      (fun i ↦ (2 : 𝕜) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i) ∧
    ¬ IsDualSpaceApproxDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)
      (fun i ↦ (2 : 𝕜) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i) := by
  have := strongDual_lp_two_nontrivial (𝕜 := 𝕜)
  refine ⟨example3_2_isDualSpacePseudoDualBanachFrame (by norm_num), ?_⟩
  intro happrox
  rw [isDualSpaceApproxDualBanachFrame_def] at happrox
  obtain ⟨hf', hx', hlt⟩ := happrox
  obtain ⟨hf, hx, hcomp⟩ := example3_2_dual_analysis_synthesis (𝕜 := 𝕜) (2 : 𝕜)
  have hU : analysisCLM hf' = analysisCLM hf :=
    analysisCLM_congr (isBKSpace_lp 𝕜 2) hf' hf rfl
  have hV : synthesisCLM hx' = synthesisCLM hx :=
    synthesisCLM_congr hx' hx rfl
  have hsub :
      ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) -
        (2 : 𝕜) • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) =
      ((1 : 𝕜) - 2) • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
    ext φ
    simp [sub_smul]
  rw [hU, hV, hcomp, hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one] at hlt
  have h1 : (1 : 𝕜) - 2 = -1 := by norm_num
  rw [h1, norm_neg, norm_one] at hlt
  linarith

end Examples3_2And3_3Dual

/-! ### Section 2: Example 2.19 on `C([0, 1], ℝ)` -/

section Example2_19

/-- The monomial sequence `x_i(t) = t^i` in `C([0, 1], ℝ)` from Example 2.19. -/
noncomputable def example219Monomial (i : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ (t : ℝ) ^ i, (continuous_subtype_val.pow i)⟩

@[simp] theorem example219Monomial_apply (i : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    example219Monomial i t = (t : ℝ) ^ i := (rfl)

/-- **Source Erratum (Example 2.19)**: On `X = C([0, 1], ℝ)`, the monomial sequence
`x_i(t) = t^i` cannot admit a `g`-dual Banach frame over any coefficient space `(X_a, ι)` and
any functional sequence `f : ℕ → StrongDual ℝ C([0, 1], ℝ)`: any uniformly convergent power series
`∑ c_i t^i` on `[0, 1]` has bounded coefficients and satisfies `|x(t) - x(0)| ≤ 2 B t` on
`[0, 1/2]`, which fails for `x(t) = √t`. -/
theorem erratum_example2_19_power_series_not_gDual {X_a : Type*}
    [NormedAddCommGroup X_a] [NormedSpace ℝ X_a] (ι : X_a →ₗ[ℝ] (ℕ → ℝ))
    (f : ℕ → StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ¬ IsGDualBanachFrame ι f example219Monomial := by
  rw [isGDualBanachFrame_def]
  rintro ⟨A, hA⟩
  have hrec := hA.tendsto_sum
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ Real.sqrt (t : ℝ), continuous_subtype_val.sqrt⟩
  have hlim := hrec g
  let c : ℕ → ℝ := fun i ↦ f i (A g)
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hev_eval (t : Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, c i * (t : ℝ) ^ i) atTop (𝓝 (g t)) := by
    have hcont : Continuous (fun h : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ h t) :=
      continuous_eval_const t
    have hcomp : Tendsto (fun n ↦ (∑ i ∈ Finset.range n, c i • example219Monomial i) t)
        atTop (𝓝 (g t)) := (hcont.tendsto g).comp hlim
    simpa [c, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul] using hcomp
  have h1_simp : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, c i) atTop (𝓝 1) := by
    simpa [t1, g] using hev_eval t1
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have hshift : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), c i) atTop (𝓝 1) :=
      h1_simp.comp (tendsto_add_atTop_nat 1)
    have hdiff := hshift.sub h1_simp
    simpa [Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hdiff
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc0 1 zero_lt_one
  let B : ℝ := 1 + ∑ i ∈ Finset.range N, |c i|
  have hB_pos : 1 ≤ B := by
    have : 0 ≤ ∑ i ∈ Finset.range N, |c i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [show B = 1 + ∑ i ∈ Finset.range N, |c i| from rfl]
  have hc_bdd (i : ℕ) : |c i| ≤ B := by
    by_cases hi : i < N
    · have hle : |c i| ≤ ∑ j ∈ Finset.range N, |c j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_range.2 hi)
      linarith [show B = 1 + ∑ j ∈ Finset.range N, |c j| from rfl]
    · have hlt : |c i| < 1 := by
        simpa [Real.dist_eq, sub_zero] using hN i (Nat.le_of_not_lt hi)
      linarith
  have hc0_val : c 0 = 0 := by
    have h0' : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, c i * (0 : ℝ) ^ i) atTop (𝓝 0) := by
      simpa [t0, g] using hev_eval t0
    have hconst : ∀ n ≥ 1, ∑ i ∈ Finset.range n, c i * (0 : ℝ) ^ i = c 0 := fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Finset.sum_range_succ']
      simp
    have hev1 : ∀ᶠ n in atTop, c 0 = ∑ i ∈ Finset.range n, c i * (0 : ℝ) ^ i :=
      (eventually_ge_atTop 1).mono fun n hn ↦ (hconst n hn).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev1) h0'
  let tval : ℝ := 1 / (16 * B ^ 2)
  have htval_pos : 0 < tval := by positivity
  have htval_le_half : tval ≤ 1 / 2 := by
    have h16 : (2 : ℝ) ≤ 16 * B ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) h16
  have htval_le_one : tval ≤ 1 := by linarith
  let t : Set.Icc (0 : ℝ) 1 := ⟨tval, htval_pos.le, htval_le_one⟩
  have hsum_bdd (n : ℕ) : |∑ i ∈ Finset.range n, c i * tval ^ i| ≤ 2 * B * tval := by
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
      positivity
    | succ m =>
      rw [Finset.sum_range_succ', hc0_val, zero_mul, add_zero]
      calc |∑ i ∈ Finset.range m, c (i + 1) * tval ^ (i + 1)|
          ≤ ∑ i ∈ Finset.range m, |c (i + 1) * tval ^ (i + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range m, B * (tval * tval ^ i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_pow, abs_of_nonneg htval_pos.le, pow_succ']
            exact mul_le_mul_of_nonneg_right (hc_bdd (i + 1)) (by positivity)
        _ = B * tval * ∑ i ∈ Finset.range m, tval ^ i := by
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum]
        _ ≤ B * tval * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hgeom : (∑ i ∈ Finset.range m, tval ^ i) * (1 - tval) = 1 - tval ^ m :=
              geom_sum_mul_neg tval m
            have h1mt : (1 / 2 : ℝ) ≤ 1 - tval := by linarith
            have hpow : 0 ≤ tval ^ m := pow_nonneg htval_pos.le m
            have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, tval ^ i :=
              Finset.sum_nonneg fun i _ ↦ pow_nonneg htval_pos.le i
            nlinarith
        _ = 2 * B * tval := by ring
  have hsqrt_le : Real.sqrt tval ≤ 2 * B * tval := by
    have htlim : Tendsto (fun n ↦ |∑ i ∈ Finset.range n, c i * tval ^ i|) atTop
        (𝓝 (Real.sqrt tval)) := by
      have hsub : g t = Real.sqrt tval := rfl
      have habs : |Real.sqrt tval| = Real.sqrt tval := abs_of_nonneg (Real.sqrt_nonneg _)
      simpa [t, hsub, habs] using (hev_eval t).abs
    exact le_of_tendsto htlim (Eventually.of_forall hsum_bdd)
  have hsqrt_eq : Real.sqrt tval = 1 / (4 * B) := by
    have ht_eq : tval = (1 / (4 * B)) ^ 2 := by
      dsimp [tval]
      rw [div_pow, one_pow, mul_pow]
      norm_num
    rw [ht_eq, Real.sqrt_sq (by positivity)]
  have h2bt_eq : 2 * B * tval = 1 / (8 * B) := by
    dsimp [tval]
    field_simp
    ring
  rw [hsqrt_eq, h2bt_eq] at hsqrt_le
  have hdiv_lt : 1 / (8 * B) < 1 / (4 * B) := by
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- **Example 2.19 (Conditional scaling law on `C([0, 1], ℝ)`)**: Whenever `(f, x)` satisfies the
premise `IsGDualBanachFrameWith ι f x A` on `X = C([0, 1], ℝ)`, transforming by `ψ = 2 • id` and
`φ = ψ* = 2 • id_{X*}` yields a `g`-dual Banach frame with the corrected operator
`ψ⁻¹ A ψ⁻¹ = (1 / 4) • A` (whereas `ψ A ψ⁻¹ = A` fails). -/
theorem example2_19_scaling_conditional {X_a : Type*}
    [NormedAddCommGroup X_a] [NormedSpace ℝ X_a] (ι : X_a →ₗ[ℝ] (ℕ → ℝ))
    (f : ℕ → StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ))
    (x : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (A : C(Set.Icc (0 : ℝ) 1, ℝ) ≃L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf : IsGDualBanachFrameWith ι f x A) :
    let ψ := smulCLE (H := C(Set.Icc (0 : ℝ) 1, ℝ)) (2 : ℝ) (by norm_num)
    IsGDualBanachFrameWith ι (fun i ↦ dualMap ψ (f i)) (fun i ↦ ψ (x i))
      (ψ.symm.trans (A.trans ψ.symm)) ∧
    ¬ IsGDualBanachFrameWith ι (fun i ↦ dualMap ψ (f i)) (fun i ↦ ψ (x i))
      (ψ.symm.trans (A.trans ψ)) := by
  intro ψ
  refine ⟨isGDualBanachFrameWith_map hf ψ, ?_⟩
  intro hbad
  let oneFn : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
  have h1 := hbad.tendsto_sum oneFn
  have h2 := hf.tendsto_sum oneFn
  have hsymm (v : C(Set.Icc (0 : ℝ) 1, ℝ)) : ψ.symm v = (1 / 2 : ℝ) • v := by
    apply ψ.injective
    rw [ψ.apply_symm_apply, smulCLE_apply, smul_smul]
    norm_num
  have hconj : (ψ.symm.trans (A.trans ψ)) oneFn = A oneFn := by
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
    dsimp only [ψ]
    rw [hsymm, map_smul, smulCLE_apply, smul_smul]
    norm_num
  have hterm (n : ℕ) :
      (∑ i ∈ Finset.range n, dualMap ψ (f i) ((ψ.symm.trans (A.trans ψ)) oneFn) • ψ (x i)) =
      (4 : ℝ) • ∑ i ∈ Finset.range n, f i (A oneFn) • x i := by
    rw [hconj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualMap_apply]
    dsimp only [ψ]
    rw [smulCLE_apply, smulCLE_apply, map_smul, smul_eq_mul, smul_smul, smul_smul]
    congr 1
    ring
  have hlim4 : Tendsto (fun n ↦ (4 : ℝ) • ∑ i ∈ Finset.range n, f i (A oneFn) • x i)
      atTop (𝓝 ((4 : ℝ) • oneFn)) :=
    (continuous_const_smul (4 : ℝ)).continuousAt.tendsto.comp h2
  have heq : (4 : ℝ) • oneFn = oneFn :=
    tendsto_nhds_unique hlim4 (h1.congr fun n ↦ hterm n)
  have hval := DFunLike.congr_fun heq ⟨0, by norm_num⟩
  simp [oneFn] at hval

end Example2_19

/-! ### Section 2: Example 2.2 counterexamples -/

section Example2_2Errata

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Source Erratum (Example 2.2, `ℓ^∞` coefficient space)**: On `X = ℓ^1`, the unit vectors
`x_i = e_i` do not satisfy `IsSynthesisBessel` with respect to `X_a = ℓ^∞`: for the constant
sequence `c = (1, 1, …) ∈ ℓ^∞`, the terms `c_i • e_i` have norm `1` and do not converge to `0`. -/
theorem erratum_example2_2_not_synthesis_lp_infty :
    ¬ IsSynthesisBessel (lpToSeqLM 𝕜 ∞)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) := by
  rw [isSynthesisBessel_def]
  rintro ⟨V, hV⟩
  let c : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ⟨fun _ ↦ 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun _ ↦ by simp⟩⟩
  have hlim := hV c
  have hshift := hlim.comp (tendsto_add_atTop_nat 1)
  have hdiff := hshift.sub hlim
  rw [sub_self] at hdiff
  have hzero : Tendsto (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) atTop (𝓝 0) := by
    refine hdiff.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    simp [c]
  have hnorm : Tendsto (fun n : ℕ ↦ ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1‖) atTop (𝓝 0) := by
    simpa using hzero.norm
  have hnorm1 : (fun n : ℕ ↦ ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1‖) = fun _ ↦ (1 : ℝ) := by
    ext n
    simp [lp.norm_single]
  rw [hnorm1] at hnorm
  have h10 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)) hnorm
  norm_num at h10

/-- **Source Erratum (Example 2.2, `(ℓ^1)^*` norm expansion)**: Even over the repaired coefficient
space `X_a = ℓ^1`, `{e_i}` is not a dual Banach frame for `{e_i^*}` in `(ℓ^1)^*`: for the
bounded functional `φ(v) = ∑' i, v_i`, `‖φ(e_n) • e_n^*‖ = 1 ↛ 0`, so `∑ φ(e_i) e_i^*` does not
converge in operator norm. -/
theorem erratum_example2_2_not_dualSpaceDualBanachFrame :
    ¬ IsDualSpaceDualBanachFrame (lpToSeqLM ℝ 1)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 i 1)
      (fun i ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i) := by
  intro h
  have hlim := h.tendsto_sum lpOneSumFunctional
  have hshift := hlim.comp (tendsto_add_atTop_nat 1)
  have hdiff := hshift.sub hlim
  rw [sub_self] at hdiff
  have hzero : Tendsto (fun n : ℕ ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) atTop (𝓝 0) := by
    refine hdiff.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [Finset.sum_range_succ, add_sub_cancel_left, lpOneSumFunctional_single, one_smul]
  have hnorm : Tendsto (fun n : ℕ ↦ ‖lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n‖) atTop (𝓝 0) := by
    simpa using hzero.norm
  have hge (n : ℕ) : 1 ≤ ‖lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n‖ := by
    have hle := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n).le_opNorm
      (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1)
    have hs1 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1‖ = 1 := by
      simp [lp.norm_single]
    have hev : lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) = 1 := by
      simp
    rw [hev, hs1, mul_one, norm_one] at hle
    exact hle
  have h01 : 1 ≤ (0 : ℝ) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hnorm (Eventually.of_forall hge)
  linarith

end Example2_2Errata

/-! ### Section 1 & Theorem 2.12: Nonlinear normalized duality map on `ℓ^3` -/

section NonlinearDualityMap

local instance instFactOneLeThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem l3_young_ineq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3 * a ^ 2 * b ≤ 2 * a ^ 3 + b ^ 3 := by
  nlinarith [sq_nonneg (a - b), mul_nonneg (sq_nonneg (a - b)) (by linarith : 0 ≤ 2 * a + b)]

private theorem l3_norm_cube (x : lp (fun _ : ℕ ↦ ℝ) 3) :
    ‖x‖ ^ 3 = ∑' i : ℕ, |x i| ^ 3 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (3 : ℝ≥0∞).toReal)]
  have h0 : 0 ≤ ∑' i : ℕ, ‖x i‖ ^ (3 : ℝ) := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have htoReal : (3 : ℝ≥0∞).toReal = 3 := by norm_num
  rw [htoReal, ← Real.rpow_natCast _ 3, ← Real.rpow_mul h0]
  norm_num

private theorem summable_l3_cube (x : lp (fun _ : ℕ ↦ ℝ) 3) :
    Summable fun i : ℕ ↦ |x i| ^ 3 := by
  have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (3 : ℝ≥0∞).toReal)
  simpa [Real.norm_eq_abs] using h

private theorem summable_l3_duality_term (c x : lp (fun _ : ℕ ↦ ℝ) 3) :
    Summable fun i : ℕ ↦ (|c i| * c i) * x i := by
  refine Summable.of_norm_bounded
    (g := fun i : ℕ ↦ (2 / 3 : ℝ) * |c i| ^ 3 + (1 / 3 : ℝ) * |x i| ^ 3)
    (((summable_l3_cube c).mul_left _).add ((summable_l3_cube x).mul_left _)) fun i ↦ ?_
  have h := l3_young_ineq |c i| |x i| (abs_nonneg _) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, ← sq]
  linarith

private theorem l3_holder_bound (c x : lp (fun _ : ℕ ↦ ℝ) 3) :
    |∑' i : ℕ, (|c i| * c i) * x i| ≤ ‖c‖ ^ 2 * ‖x‖ := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hx : x = 0
  · subst hx; simp
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  let c' : lp (fun _ : ℕ ↦ ℝ) 3 := (‖c‖⁻¹) • c
  let x' : lp (fun _ : ℕ ↦ ℝ) 3 := (‖x‖⁻¹) • x
  have hsum_term :
      Summable fun i : ℕ ↦ |c' i| ^ 2 * |x' i| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
      (((summable_l3_cube c').mul_left (2 / 3 : ℝ)).add
        ((summable_l3_cube x').mul_left (1 / 3 : ℝ)))
    linarith [l3_young_ineq |c' i| |x' i| (abs_nonneg _) (abs_nonneg _)]
  have hsum_unit :
      ∑' i : ℕ, |c' i| ^ 2 * |x' i| ≤ 1 := by
    have hle : ∑' i : ℕ, |c' i| ^ 2 * |x' i| ≤
        ∑' i : ℕ, ((2 / 3 : ℝ) * |c' i| ^ 3 + (1 / 3 : ℝ) * |x' i| ^ 3) :=
      Summable.tsum_le_tsum
        (fun i ↦ by linarith [l3_young_ineq |c' i| |x' i| (abs_nonneg _) (abs_nonneg _)])
        hsum_term (((summable_l3_cube c').mul_left _).add ((summable_l3_cube x').mul_left _))
    rw [Summable.tsum_add ((summable_l3_cube c').mul_left _) ((summable_l3_cube x').mul_left _),
      tsum_mul_left, tsum_mul_left, ← l3_norm_cube c', ← l3_norm_cube x'] at hle
    have hc'_norm : ‖c'‖ = 1 := by
      simp [c', norm_smul, inv_mul_cancel₀ hcn.ne']
    have hx'_norm : ‖x'‖ = 1 := by
      simp [x', norm_smul, inv_mul_cancel₀ hxn.ne']
    rw [hc'_norm, hx'_norm] at hle
    linarith
  have hscale :
      ∑' i : ℕ, |c' i| ^ 2 * |x' i| = (‖c‖ ^ 2 * ‖x‖)⁻¹ * ∑' i : ℕ, (|c i| ^ 2 * |x i|) := by
    have hsum_cx : Summable fun i : ℕ ↦ |c i| ^ 2 * |x i| := by
      have := (summable_l3_duality_term c x).abs
      refine this.congr fun i ↦ ?_
      rw [abs_mul, abs_mul, abs_abs, ← sq]
    rw [← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    simp only [c', x', lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.2 hcn.le), abs_of_nonneg (inv_nonneg.2 hxn.le)]
    ring
  rw [hscale] at hsum_unit
  have hpos : 0 < ‖c‖ ^ 2 * ‖x‖ := by positivity
  have hsum_le : ∑' i : ℕ, |c i| ^ 2 * |x i| ≤ ‖c‖ ^ 2 * ‖x‖ := by
    calc ∑' i : ℕ, |c i| ^ 2 * |x i|
        = (‖c‖ ^ 2 * ‖x‖) * ((‖c‖ ^ 2 * ‖x‖)⁻¹ * ∑' i : ℕ, |c i| ^ 2 * |x i|) := by
          field_simp [hpos.ne']
      _ ≤ (‖c‖ ^ 2 * ‖x‖) * 1 := mul_le_mul_of_nonneg_left hsum_unit hpos.le
      _ = ‖c‖ ^ 2 * ‖x‖ := mul_one _
  calc |∑' i : ℕ, (|c i| * c i) * x i|
      ≤ ∑' i : ℕ, ‖(|c i| * c i) * x i‖ :=
        norm_tsum_le_tsum_norm (summable_l3_duality_term c x).norm
    _ = ∑' i : ℕ, |c i| ^ 2 * |x i| := by
        refine tsum_congr fun i ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, ← sq]
    _ ≤ ‖c‖ ^ 2 * ‖x‖ := hsum_le

/-- Explicit single-valued normalized duality mapping on `ℓ^3(ℕ, ℝ)`:
`φ(c)(x) = ‖c‖⁻¹ ∑' i, |c_i| c_i x_i` for `c ≠ 0` and `0` for `c = 0`. -/
noncomputable def exampleL3DualityMap (c : lp (fun _ : ℕ ↦ ℝ) 3) :
    StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 3) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ‖c‖⁻¹ * ∑' i : ℕ, (|c i| * c i) * x i
      map_add' := fun x y ↦ by
        rw [← mul_add]
        congr 1
        have hx := summable_l3_duality_term c x
        have hy := summable_l3_duality_term c y
        simpa [mul_add] using hx.tsum_add hy
      map_smul' := fun r x ↦ by
        have hx := summable_l3_duality_term c x
        have hmul : (fun i : ℕ ↦ (|c i| * c i) * (r • x) i) =
            fun i : ℕ ↦ r * ((|c i| * c i) * x i) := funext fun i ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          ring
        change ‖c‖⁻¹ * ∑' i : ℕ, (|c i| * c i) * (r • x) i =
          r • (‖c‖⁻¹ * ∑' i : ℕ, (|c i| * c i) * x i)
        rw [hmul, hx.tsum_mul_left, smul_eq_mul]
        ring }
    ‖c‖
    fun x ↦ by
      classical
      by_cases hc : c = 0
      · subst hc; simp
      · have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.2 hcn.le)]
        calc ‖c‖⁻¹ * |∑' i : ℕ, (|c i| * c i) * x i|
            ≤ ‖c‖⁻¹ * (‖c‖ ^ 2 * ‖x‖) := mul_le_mul_of_nonneg_left (l3_holder_bound c x)
              (inv_nonneg.2 hcn.le)
          _ = ‖c‖ * ‖x‖ := by field_simp [hcn.ne']

/-- `exampleL3DualityMap` satisfies `IsNormalizedDualityMap`. -/
theorem example_l3_isNormalizedDualityMap :
    IsNormalizedDualityMap exampleL3DualityMap := by
  classical
  rw [isNormalizedDualityMap_def]
  intro c
  by_cases hc : c = 0
  · subst hc
    have hz : exampleL3DualityMap 0 = 0 := by
      ext x
      simp [exampleL3DualityMap]
    simp [hz]
  · have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hval : exampleL3DualityMap c c = ‖c‖ ^ 2 := by
      rw [exampleL3DualityMap]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]
      have hterm (i : ℕ) : (|c i| * c i) * c i = |c i| ^ 3 := by
        rcases le_total 0 (c i) with h | h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_nonpos h]; ring
      simp_rw [hterm, ← l3_norm_cube c]
      field_simp [hcn.ne']
    have hle : ‖exampleL3DualityMap c‖ ≤ ‖c‖ := by
      rw [exampleL3DualityMap]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _
    have hge : ‖c‖ ≤ ‖exampleL3DualityMap c‖ := by
      have h1 := (exampleL3DualityMap c).le_opNorm c
      rw [hval, Real.norm_of_nonneg (sq_nonneg ‖c‖)] at h1
      nlinarith
    exact ⟨le_antisymm hle hge, hval⟩

private theorem exampleL3DualityMap_apply {c : lp (fun _ : ℕ ↦ ℝ) 3} (_hc : c ≠ 0)
    (x : lp (fun _ : ℕ ↦ ℝ) 3) :
    exampleL3DualityMap c x = ‖c‖⁻¹ * ∑' i : ℕ, (|c i| * c i) * x i := (rfl)

/-- **Source Erratum (Section 1, nonlinear `X_a`-frame map)**: On `X = X_a = ℓ^3(ℕ, ℝ)` with
`U = id` and the single-valued normalized duality mapping `exampleL3DualityMap`,
`S_T = xaFrameMap id exampleL3DualityMap` is NOT additive
(`S_T (e_0 + e_1) ≠ S_T e_0 + S_T e_1`). -/
theorem erratum_sec1_nonlinear_duality_map :
    let e0 : lp (fun _ : ℕ ↦ ℝ) 3 := lp.single 3 0 1
    let e1 : lp (fun _ : ℕ ↦ ℝ) 3 := lp.single 3 1 1
    let S_T :=
      xaFrameMap (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 3)) exampleL3DualityMap
    S_T (e0 + e1) ≠ S_T e0 + S_T e1 := by
  intro e0 e1 S_T hEq
  have hval := DFunLike.congr_fun hEq e0
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    simpa [e0] using congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 3 ↦ z 0) h
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    simpa [e1] using congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 3 ↦ z 1) h
  have he01_ne : e0 + e1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 3 ↦ z 0) h
    simp [e0, e1] at h0
  have hn0 : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
  have hn01 : ‖e0 + e1‖ = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    have hcube : ‖e0 + e1‖ ^ 3 = 2 := by
      rw [l3_norm_cube]
      have hterm (i : ℕ) : |(e0 + e1) i| ^ 3 = (if i = 0 then (1 : ℝ) else 0) +
          (if i = 1 then 1 else 0) := by
        by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [e0, e1, h0, h1]
      simp_rw [hterm]
      rw [Summable.tsum_add (hasSum_ite_eq 0 (1 : ℝ)).summable
          (hasSum_ite_eq 1 (1 : ℝ)).summable,
        tsum_ite_eq, tsum_ite_eq]
      norm_num
    have hnonneg : 0 ≤ ‖e0 + e1‖ := norm_nonneg _
    rw [← Real.rpow_natCast ‖e0 + e1‖ 3] at hcube
    have := congrArg (fun r : ℝ ↦ r ^ (1 / 3 : ℝ)) hcube
    rw [← Real.rpow_mul hnonneg] at this
    simpa using this
  have hS0 : S_T e0 e0 = 1 := by
    dsimp only [S_T]
    rw [xaFrameMap_apply, ContinuousLinearMap.id_apply]
    rw [((isNormalizedDualityMap_def _).1 example_l3_isNormalizedDualityMap e0).2, hn0]
    norm_num
  have hS1 : S_T e1 e0 = 0 := by
    dsimp only [S_T]
    rw [xaFrameMap_apply, ContinuousLinearMap.id_apply, exampleL3DualityMap_apply he1_ne]
    have hterm (i : ℕ) : (|e1 i| * e1 i) * e0 i = 0 := by
      by_cases h0 : i = 0 <;> simp [e0, e1, h0]
    simp [hterm]
  have hS01 : S_T (e0 + e1) e0 = ‖e0 + e1‖⁻¹ := by
    dsimp only [S_T]
    rw [xaFrameMap_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      exampleL3DualityMap_apply he01_ne]
    have hterm (i : ℕ) : (|(e0 + e1) i| * (e0 + e1) i) * e0 i = if i = 0 then 1 else 0 := by
      by_cases h0 : i = 0 <;> simp [e0, e1, h0]
    rw [show (∑' i : ℕ, (|(e0 + e1) i| * (e0 + e1) i) * e0 i) =
      ∑' i : ℕ, if i = 0 then (1 : ℝ) else 0 from tsum_congr hterm, tsum_ite_eq]
    simp
  simp only [add_apply] at hval
  rw [hS01, hS0, hS1, hn01, add_zero] at hval
  have hgt : 1 < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlt1 : ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  linarith

/-- **Source Erratum (Theorem 2.12(1), nonlinear `S_0`)**: With `X = ℝ`, `X_a = ℓ^3(ℕ, ℝ)`,
`U r = r • (e_0 + e_1)`, and `φ = exampleL3DualityMap`, `S_Γ = xaFrameMap U φ` is a bijection
`ℝ ≃ StrongDual ℝ ℝ`, yet `S_0 = S_Γ⁻¹ ∘ U* ∘ φ` is nonlinear
(`S_0 (e_0 + e_1) ≠ S_0 e_0 + S_0 e_1`), so `S_0 + 0 ∘ (I - U ∘ S_0) = S_0` is not a bounded
linear left inverse. -/
theorem erratum_thm2_12_nonlinear_S0 :
    let e0 : lp (fun _ : ℕ ↦ ℝ) 3 := lp.single 3 0 1
    let e1 : lp (fun _ : ℕ ↦ ℝ) 3 := lp.single 3 1 1
    let U : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 3 :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (e0 + e1)
    let c2 : ℝ := ‖e0 + e1‖ ^ 2
    let S_Γ : ℝ ≃ StrongDual ℝ ℝ :=
      { toFun := fun r ↦ (c2 * r) • ContinuousLinearMap.id ℝ ℝ
        invFun := fun ψ ↦ ψ 1 / c2
        left_inv := fun r ↦ by
          have hc2 : c2 ≠ 0 := by
            have hne : e0 + e1 ≠ 0 := fun h ↦ by
              have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 3 ↦ z 0) h
              simp [e0, e1] at h0
            exact pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
          simp [hc2]
        right_inv := fun ψ ↦ by
          have hc2 : c2 ≠ 0 := by
            have hne : e0 + e1 ≠ 0 := fun h ↦ by
              have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 3 ↦ z 0) h
              simp [e0, e1] at h0
            exact pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
          refine ContinuousLinearMap.ext fun t ↦ ?_
          have hψ : ψ t = t * ψ 1 := by simpa [smul_eq_mul, mul_comm] using ψ.map_smul t 1
          change (c2 * (ψ 1 / c2)) * t = ψ t
          rw [hψ]
          field_simp [hc2] }
    let S_0 : lp (fun _ : ℕ ↦ ℝ) 3 → ℝ := fun c ↦
      S_Γ.symm ((ContinuousLinearMap.precomp ℝ U :
        StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 3) →L[ℝ] StrongDual ℝ ℝ) (exampleL3DualityMap c))
    (∀ r : ℝ, S_Γ r = xaFrameMap U exampleL3DualityMap r) ∧
      S_0 (e0 + e1) ≠ S_0 e0 + S_0 e1 := by
  intro e0 e1 U c2 S_Γ S_0
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    simpa [e0] using congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 3 ↦ z 0) h
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    simpa [e1] using congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 3 ↦ z 1) h
  have he01_ne : e0 + e1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 3 ↦ z 0) h
    simp [e0, e1] at h0
  have hc2_pos : 0 < c2 := sq_pos_of_pos (norm_pos_iff.2 he01_ne)
  refine ⟨fun r ↦ ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun t ↦ ?_
    change (c2 * r) * t = xaFrameMap U exampleL3DualityMap r t
    rw [xaFrameMap_apply]
    change (c2 * r) * t = exampleL3DualityMap (r • (e0 + e1)) (t • (e0 + e1))
    by_cases hr : r = 0
    · subst hr; simp [exampleL3DualityMap]
    · have hrs_ne : r • (e0 + e1) ≠ 0 := smul_ne_zero hr he01_ne
      rw [exampleL3DualityMap_apply hrs_ne]
      have hterm (i : ℕ) :
          (|r * (e0 + e1) i| * (r * (e0 + e1) i)) * (t * (e0 + e1) i) =
            (r * |r|) * t * |(e0 + e1) i| ^ 3 := by
        rcases le_total 0 ((e0 + e1) i) with h | h
        · rw [abs_mul, abs_of_nonneg h]; ring
        · rw [abs_mul, abs_of_nonpos h]; ring
      have hsum :
          ∑' i : ℕ, (|(r • (e0 + e1)) i| * (r • (e0 + e1)) i) * (t • (e0 + e1)) i =
            (r * |r|) * t * ‖e0 + e1‖ ^ 3 := by
        have h1 :
            (fun i : ℕ ↦ (|(r • (e0 + e1)) i| * (r • (e0 + e1)) i) * (t • (e0 + e1)) i) =
              fun i : ℕ ↦ (r * |r|) * t * |(e0 + e1) i| ^ 3 :=
          funext fun i ↦ by
            simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
            exact hterm i
        rw [h1, tsum_mul_left, ← l3_norm_cube]
      have hnorm_r : ‖r • (e0 + e1)‖ = |r| * ‖e0 + e1‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      rw [hsum, hnorm_r]
      have habs : |r| ≠ 0 := abs_ne_zero.2 hr
      have hn01_ne : ‖e0 + e1‖ ≠ 0 := norm_ne_zero_iff.2 he01_ne
      dsimp [c2]
      field_simp [habs, hn01_ne]
  · have hS0_01 : S_0 (e0 + e1) = 1 := by
      change exampleL3DualityMap (e0 + e1) (U 1) / c2 = 1
      have hU1 : U 1 = e0 + e1 := by simp [U]
      rw [hU1, ((isNormalizedDualityMap_def _).1 example_l3_isNormalizedDualityMap (e0 + e1)).2]
      exact div_self hc2_pos.ne'
    have hS0_0 : S_0 e0 = 1 / c2 := by
      change exampleL3DualityMap e0 (U 1) / c2 = 1 / c2
      have hU1 : U 1 = e0 + e1 := by simp [U]
      rw [hU1, exampleL3DualityMap_apply he0_ne]
      have hn0 : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
      have hterm (i : ℕ) : (|e0 i| * e0 i) * (e0 + e1) i = if i = 0 then 1 else 0 := by
        by_cases h0 : i = 0 <;> simp [e0, e1, h0]
      simp_rw [hterm, tsum_ite_eq]
      simp [hn0]
    have hS0_1 : S_0 e1 = 1 / c2 := by
      change exampleL3DualityMap e1 (U 1) / c2 = 1 / c2
      have hU1 : U 1 = e0 + e1 := by simp [U]
      rw [hU1, exampleL3DualityMap_apply he1_ne]
      have hn1 : ‖e1‖ = 1 := by simp [e1, lp.norm_single]
      have hterm (i : ℕ) : (|e1 i| * e1 i) * (e0 + e1) i = if i = 1 then 1 else 0 := by
        by_cases h1 : i = 1 <;> simp [e0, e1, h1]
      simp_rw [hterm, tsum_ite_eq]
      simp [hn1]
    intro hEq
    rw [hS0_01, hS0_0, hS0_1] at hEq
    have hc2_eq2 : c2 = 2 := by
      field_simp [hc2_pos.ne'] at hEq
      linarith
    have hcube2 : ‖e0 + e1‖ ^ 3 = 2 := by
      rw [l3_norm_cube]
      have hterm (i : ℕ) : |(e0 + e1) i| ^ 3 = (if i = 0 then (1 : ℝ) else 0) +
          (if i = 1 then 1 else 0) := by
        by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [e0, e1, h0, h1]
      simp_rw [hterm]
      rw [Summable.tsum_add (hasSum_ite_eq 0 (1 : ℝ)).summable
          (hasSum_ite_eq 1 (1 : ℝ)).summable,
        tsum_ite_eq, tsum_ite_eq]
      norm_num
    have hc2_def : c2 = ‖e0 + e1‖ ^ 2 := rfl
    rw [hc2_def] at hc2_eq2
    nlinarith [norm_nonneg (e0 + e1)]

end NonlinearDualityMap

/-! ### Necessity of CB-, RCB-, and `X_a`-Bessel hypotheses -/

section HypothesisNecessity

private theorem not_forall_tendsto_sum_lp_infty (s : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞) :
    ¬ ∀ v : lp (fun _ : ℕ ↦ ℝ) ∞,
        ∃ c : ℕ → ℝ, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, c i • s i) atTop (𝓝 v) := by
  intro hall
  obtain ⟨g, hg⟩ := exists_surjective_nat (Σ n : ℕ, Fin n → ℚ)
  let q : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun k ↦ ∑ i : Fin (g k).1, ((g k).2 i : ℝ) • s i
  let v : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨fun k ↦ if 0 ≤ q k k then -1 else 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun k ↦ by
      split_ifs <;> norm_num⟩⟩
  obtain ⟨c, hc⟩ := hall v
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hc (1 / 4) (by norm_num)
  have h1 : ‖v - ∑ i ∈ Finset.range n, c i • s i‖ < 1 / 4 := by
    simpa [dist_eq_norm, norm_sub_rev] using hn n le_rfl
  have hex_r (i : Fin n) : ∃ r : ℚ, |((r : ℝ) - c i)| * (‖s i‖ + 1) < 1 / (4 * (n + 1 : ℝ)) := by
    have hpos : 0 < 1 / (4 * (n + 1 : ℝ) * (‖s i‖ + 1)) := by positivity
    obtain ⟨r, hr1, hr2⟩ :=
      exists_rat_btwn (show c i - 1 / (4 * (n + 1 : ℝ) * (‖s i‖ + 1)) < c i by linarith)
    refine ⟨r, ?_⟩
    have hlt : |(r : ℝ) - c i| < 1 / (4 * (n + 1 : ℝ) * (‖s i‖ + 1)) := by
      rw [abs_lt]; constructor <;> linarith
    calc |((r : ℝ) - c i)| * (‖s i‖ + 1)
        < (1 / (4 * (n + 1 : ℝ) * (‖s i‖ + 1))) * (‖s i‖ + 1) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 1 / (4 * (n + 1 : ℝ)) := by
          have hs : ‖s i‖ + 1 ≠ 0 := by positivity
          field_simp [hs]
  choose r hr using hex_r
  obtain ⟨k, hk⟩ := hg ⟨n, r⟩
  have hqk : q k = ∑ i : Fin n, (r i : ℝ) • s i := by
    dsimp [q]
    rw [hk]
  have hdiff_qk : ‖∑ i ∈ Finset.range n, c i • s i - q k‖ < 1 / 4 := by
    rw [hqk, Finset.sum_range (fun i : ℕ ↦ c i • s i), ← Finset.sum_sub_distrib]
    have hsum_eq :
        ∑ i : Fin n, (c i • s i - (r i : ℝ) • s i) =
        ∑ i : Fin n, (c i - (r i : ℝ)) • s i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_smul]
    rw [hsum_eq]
    calc ‖∑ i : Fin n, (c i - (r i : ℝ)) • s i‖
        ≤ ∑ i : Fin n, ‖(c i - (r i : ℝ)) • s i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, |(r i : ℝ) - c i| * (‖s i‖ + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ ∑ _i : Fin n, (1 / (4 * (n + 1 : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ (hr i).le
      _ = (n : ℝ) / (4 * (n + 1 : ℝ)) := by simp [div_eq_mul_inv]
      _ < 1 / 4 := by
          have hn1 : (0 : ℝ) < n + 1 := by positivity
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
  have hvk : ‖v - q k‖ < 1 / 2 := by
    calc ‖v - q k‖ = ‖(v - ∑ i ∈ Finset.range n, c i • s i) +
          (∑ i ∈ Finset.range n, c i • s i - q k)‖ := by congr 1; abel
      _ ≤ ‖v - ∑ i ∈ Finset.range n, c i • s i‖ + ‖∑ i ∈ Finset.range n, c i • s i - q k‖ :=
          norm_add_le _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add h1 hdiff_qk
      _ = 1 / 2 := by norm_num
  have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero (v - q k) k
  have hge1 : 1 ≤ ‖(v - q k) k‖ := by
    simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, v]
    split_ifs with hq
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  linarith

/-- **Source Erratum (Theorem 2.6 over non-CB BK-space `ℓ^∞`)**: On `X = X_a = ℓ^∞(ℕ, ℝ)`, the
coordinate functionals `f_i = e_i^*` with `S_I = id` form a Banach frame, yet NO sequence
`x_tilde : ℕ → ℓ^∞` yields a `g`-dual Banach frame for `f` (proving `IsAKSpace` is strictly
necessary). -/
theorem erratum_thm2_6_non_cb_fails :
    let f : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
      fun i ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ i
    IsBanachFrame (lpToSeqLM ℝ ∞) f (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) ∧
      ∀ x_tilde : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞, ¬ IsGDualBanachFrame (lpToSeqLM ℝ ∞) f x_tilde := by
  intro f
  rw [isBanachFrame_def]
  refine ⟨⟨fun x ↦ ⟨x, by ext i; simp [f, lpToSeqLM_apply]⟩,
    ⟨1, one_pos, 1, one_pos, fun x c hc ↦ ?_⟩, fun x c hc ↦ ?_⟩, ?_⟩
  · have hcx : c = x :=
      (isBKSpace_lp ℝ ∞).injective (by ext i; simpa [f, lpToSeqLM_apply] using congrFun hc i)
    subst hcx
    simp
  · exact (isBKSpace_lp ℝ ∞).injective (by ext i; simpa [f, lpToSeqLM_apply] using congrFun hc i)
  · intro x_tilde hx_g
    rw [isGDualBanachFrame_def] at hx_g
    obtain ⟨A, hA⟩ := hx_g
    exact not_forall_tendsto_sum_lp_infty x_tilde fun v ↦ ⟨fun i ↦ f i (A v), hA.tendsto_sum v⟩

private theorem summable_lp_infty_mul_lp_one (c : lp (fun _ : ℕ ↦ ℝ) ∞)
    (v : lp (fun _ : ℕ ↦ ℝ) 1) : Summable fun i : ℕ ↦ c i * v i :=
  Summable.of_norm_bounded (g := fun i : ℕ ↦ ‖c‖ * ‖v i‖)
    ((summable_norm_lp_one' v).mul_left ‖c‖) fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (lp.norm_apply_le_norm ENNReal.top_ne_zero c i) (abs_nonneg _)

private theorem norm_tsum_lp_infty_mul_lp_one_le (c : lp (fun _ : ℕ ↦ ℝ) ∞)
    (v : lp (fun _ : ℕ ↦ ℝ) 1) : ‖∑' i : ℕ, c i * v i‖ ≤ ‖c‖ * ‖v‖ := by
  have hc : Summable fun i : ℕ ↦ ‖c i * v i‖ := (summable_lp_infty_mul_lp_one c v).norm
  calc ‖∑' i : ℕ, c i * v i‖
      ≤ ∑' i : ℕ, ‖c i * v i‖ := norm_tsum_le_tsum_norm hc
    _ ≤ ∑' i : ℕ, ‖c‖ * ‖v i‖ :=
        Summable.tsum_le_tsum (fun i ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (lp.norm_apply_le_norm ENNReal.top_ne_zero c i) (abs_nonneg _))
          hc ((summable_norm_lp_one' v).mul_left ‖c‖)
    _ = ‖c‖ * ‖v‖ := by rw [tsum_mul_left, ← lp_one_norm_eq_tsum v]

/-- Reconstruction operator `S_r : ℓ^∞ →L[ℝ] (ℓ^1)^*`, `S_r c v = ∑' i, c_i v_i`. -/
noncomputable def erratumThm27Sr :
    lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ LinearMap.mkContinuous
        { toFun := fun v ↦ ∑' i : ℕ, c i * v i
          map_add' := fun u v ↦ by
            simpa [mul_add] using
              (summable_lp_infty_mul_lp_one c u).tsum_add (summable_lp_infty_mul_lp_one c v)
          map_smul' := fun r v ↦ by
            simpa [smul_eq_mul, mul_left_comm] using
              (summable_lp_infty_mul_lp_one c v).tsum_mul_left r }
        ‖c‖
        (norm_tsum_lp_infty_mul_lp_one_le c)
      map_add' := fun c d ↦ by
        ext v
        simpa [add_mul] using
          (summable_lp_infty_mul_lp_one c v).tsum_add (summable_lp_infty_mul_lp_one d v)
      map_smul' := fun r c ↦ by
        ext v
        simpa [smul_eq_mul, mul_assoc] using
          (summable_lp_infty_mul_lp_one c v).tsum_mul_left r }
    1
    fun c ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg c) (norm_tsum_lp_infty_mul_lp_one_le c)

private theorem erratumThm27Sr_apply (c : lp (fun _ : ℕ ↦ ℝ) ∞)
    (v : lp (fun _ : ℕ ↦ ℝ) 1) : erratumThm27Sr c v = ∑' i : ℕ, c i * v i := rfl

private theorem erratumThm27Sr_norm_le : ‖erratumThm27Sr‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Source Erratum (Theorem 2.7 over non-CB BK-space)**: On `X = ℓ^1(ℕ, ℝ)` and
`X_a = ℓ^∞(ℕ, ℝ)` equipped with the weighted sequence embedding `ι c i = 2⁻¹ ^ i * c i`,
`(X_a, ι)` is a complete BK-space that is NOT a CB-space (`¬ IsAKSpace ι`), while
`x_i = 2⁻¹ ^ i • e_i` and `S_r c v = ∑' i, c_i v_i` satisfy BOTH `IsDualSpaceBanachFrame ι x S_r`
(with sharp bounds `A = B = 1`) and `IsSynthesisBessel ι x`, yet NO sequence
`f_tilde : ℕ → (ℓ^1)^*` and invertible `B : (ℓ^1)^* ≃L[ℝ] (ℓ^1)^*` yield norm-convergent
dual-space `g`-dual reconstruction `∑ i, (B φ)(x_i) f_tilde_i = φ` for all `φ ∈ (ℓ^1)^*` (nor
can `IsDualSpaceGDualBanachFrame ι x f_tilde` hold). -/
theorem erratum_thm2_7_non_cb_fails :
    let ι : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun c i ↦ (2⁻¹ : ℝ) ^ i * c i
        map_add' := fun c d ↦ by ext i; simp [mul_add]
        map_smul' := fun r c ↦ by ext i; simp [smul_eq_mul]; ring }
    let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 :=
      fun i ↦ (2⁻¹ : ℝ) ^ i • lp.single (E := fun _ : ℕ ↦ ℝ) 1 i 1
    let S_r := erratumThm27Sr
    SequenceSpace.IsBKSpace ι ∧ ¬ SequenceSpace.IsAKSpace ι ∧
      IsDualSpaceBanachFrame ι x S_r ∧ IsSynthesisBessel ι x ∧
      (∀ (f_tilde : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
        (B : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ≃L[ℝ]
          StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)),
        ¬ ∀ φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
          Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (B φ) (x i) • f_tilde i) atTop (𝓝 φ)) ∧
      (∀ f_tilde : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
        ¬ IsDualSpaceGDualBanachFrame ι x f_tilde) := by
  intro ι x S_r
  have hpow_ne (i : ℕ) : (2⁻¹ : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
  have hι_apply (c : lp (fun _ : ℕ ↦ ℝ) ∞) (i : ℕ) : ι c i = (2⁻¹ : ℝ) ^ i * c i := rfl
  have hBK : SequenceSpace.IsBKSpace ι :=
    { injective := fun c d hcd ↦ by
        ext i
        have hi := congrFun hcd i
        simp only [hι_apply] at hi
        exact mul_left_cancel₀ (hpow_ne i) hi
      continuous_coord := fun k ↦
        continuous_const.mul (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ k).continuous }
  have hnotAK : ¬ SequenceSpace.IsAKSpace ι := by
    intro hAK
    let c1 : lp (fun _ : ℕ ↦ ℝ) ∞ :=
      ⟨fun _ ↦ 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun _ ↦ by simp⟩⟩
    have hlim := hAK.tendsto_sum_unitVec c1
    have hsub0 : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (ι c1 k) • hAK.unitVec k - c1)
        atTop (𝓝 0) := by
      simpa using hlim.sub_const c1
    have hnorm : Tendsto (fun n ↦ ‖∑ k ∈ Finset.range n, (ι c1 k) • hAK.unitVec k - c1‖)
        atTop (𝓝 0) := by
      simpa using hsub0.norm
    have hcoord_zero (k n : ℕ) (hk : k < n) : (hAK.unitVec k) n = 0 := by
      have h1 := congrFun (hAK.apply_unitVec k) n
      simp only [hι_apply, unitSeq_apply, hk.ne', ↓reduceIte] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hpow_ne n)
    have hge1 (n : ℕ) : 1 ≤ ‖∑ k ∈ Finset.range n, (ι c1 k) • hAK.unitVec k - c1‖ := by
      have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (∑ k ∈ Finset.range n, (ι c1 k) • hAK.unitVec k - c1) n
      have hsum_n : (∑ k ∈ Finset.range n, (ι c1 k) • hAK.unitVec k) n = 0 := by
        rw [lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          hcoord_zero k n (Finset.mem_range.1 hk), mul_zero]
      have hc1n : c1 n = 1 := rfl
      have hval : ‖(∑ k ∈ Finset.range n, (ι c1 k) • hAK.unitVec k - c1) n‖ = 1 := by
        rw [lp.coeFn_sub, Pi.sub_apply, hsum_n, hc1n, zero_sub, norm_neg, norm_one]
      linarith
    have h01 : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hnorm (Eventually.of_forall hge1)
    norm_num at h01
  let e1 : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 i 1
  have he1_norm (i : ℕ) : ‖e1 i‖ = 1 := by simp [e1, lp.norm_single]
  have hmem (φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
      Memℓp (fun i : ℕ ↦ φ (e1 i)) ∞ := by
    refine memℓp_infty ⟨‖φ‖, Set.forall_mem_range.2 fun i ↦ ?_⟩
    simpa [he1_norm i] using φ.le_opNorm (e1 i)
  have hrec_eq (φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
      (c : lp (fun _ : ℕ ↦ ℝ) ∞) (hc : ι c = fun i ↦ φ (x i)) :
      S_r c = φ := by
    ext v
    have hci (i : ℕ) : c i = φ (e1 i) := by
      have hi := congrFun hc i
      simp only [hι_apply, x, map_smul, smul_eq_mul] at hi
      exact mul_left_cancel₀ (hpow_ne i) hi
    dsimp only [S_r]
    rw [erratumThm27Sr_apply]
    simp_rw [hci]
    have hv : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, v i • e1 i) atTop (𝓝 v) := by
      simpa [e1] using
        (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) ENNReal.one_ne_top).toSchauderBasis.tendsto_proj v
    have hφv : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, φ (e1 i) * v i) atTop (𝓝 (φ v)) := by
      have hcomp := (φ.continuous.tendsto v).comp hv
      refine hcomp.congr fun n ↦ ?_
      simp [map_sum, mul_comm]
    have hsumm : Summable fun i : ℕ ↦ φ (e1 i) * v i :=
      Summable.of_norm_bounded (g := fun i : ℕ ↦ ‖φ‖ * ‖v i‖)
        ((summable_norm_lp_one' v).mul_left ‖φ‖) fun i ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := φ.le_opNorm (e1 i)
          rw [he1_norm i, mul_one] at h1
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hφv
  have hDSBF : IsDualSpaceBanachFrame ι x S_r := by
    rw [isDualSpaceBanachFrame_def]
    refine ⟨fun φ ↦ ⟨⟨_, hmem φ⟩, by ext i; simp [hι_apply, x, e1, map_smul, smul_eq_mul]⟩,
      ⟨1, one_pos, 1, one_pos, fun φ c hc ↦ ?_⟩, hrec_eq⟩
    have hle : ‖c‖ ≤ ‖φ‖ := lp.norm_le_of_forall_le (norm_nonneg φ) fun i ↦ by
      have hci : c i = φ (e1 i) := by
        have hi := congrFun hc i
        simp only [hι_apply, x, map_smul, smul_eq_mul] at hi
        exact mul_left_cancel₀ (hpow_ne i) hi
      rw [hci]
      simpa [he1_norm i] using φ.le_opNorm (e1 i)
    have hge : ‖φ‖ ≤ ‖c‖ := by
      have h1 := S_r.le_opNorm c
      have hsr : ‖S_r‖ ≤ 1 := erratumThm27Sr_norm_le
      rw [hrec_eq φ c hc] at h1
      nlinarith [norm_nonneg c]
    constructor <;> linarith
  have hSyn : IsSynthesisBessel ι x := by
    have h4_summ : Summable fun i : ℕ ↦ (4⁻¹ : ℝ) ^ i :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h4_tsum : ∑' i : ℕ, (4⁻¹ : ℝ) ^ i = 4 / 3 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hV_mem (c : lp (fun _ : ℕ ↦ ℝ) ∞) : Memℓp (fun i : ℕ ↦ (4⁻¹ : ℝ) ^ i * c i) 1 := by
      rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one]
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        (h4_summ.mul_right ‖c‖)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero c i)
        (by positivity)
    let V : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
      LinearMap.mkContinuous
        { toFun := fun c ↦ ⟨fun i ↦ (4⁻¹ : ℝ) ^ i * c i, hV_mem c⟩
          map_add' := fun c d ↦ by
            ext i
            change (4⁻¹ : ℝ) ^ i * (c i + d i) = (4⁻¹ : ℝ) ^ i * c i + (4⁻¹ : ℝ) ^ i * d i
            ring
          map_smul' := fun r c ↦ by ext i; simp [smul_eq_mul]; ring }
        (4 / 3)
        fun c ↦ by
          rw [lp_one_norm_eq_tsum]
          have hle_term (i : ℕ) : ‖(4⁻¹ : ℝ) ^ i * c i‖ ≤ (4⁻¹ : ℝ) ^ i * ‖c‖ := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero c i)
              (by positivity)
          calc ∑' i : ℕ, ‖(4⁻¹ : ℝ) ^ i * c i‖
              ≤ ∑' i : ℕ, (4⁻¹ : ℝ) ^ i * ‖c‖ :=
                Summable.tsum_le_tsum hle_term (summable_norm_lp_one' ⟨_, hV_mem c⟩)
                  (h4_summ.mul_right ‖c‖)
            _ = (4 / 3 : ℝ) * ‖c‖ := by rw [tsum_mul_right, h4_tsum]
    rw [isSynthesisBessel_def]
    refine ⟨V, fun c ↦ ?_⟩
    have hproj : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (V c) i • e1 i) atTop (𝓝 (V c)) := by
      simpa [e1] using
        (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) ENNReal.one_ne_top).toSchauderBasis.tendsto_proj
          (V c)
    refine hproj.congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hVi : (V c) i = (4⁻¹ : ℝ) ^ i * c i := rfl
    rw [hVi, hι_apply]
    dsimp only [x]
    rw [smul_smul]
    congr 1
    have hpow : (2⁻¹ : ℝ) ^ i * (2⁻¹ : ℝ) ^ i = (4⁻¹ : ℝ) ^ i := by
      rw [← mul_pow]
      norm_num
    rw [← hpow]
    ring
  have hno :
      ∀ (f_tilde : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
        (B : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ≃L[ℝ]
          StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)),
        ¬ ∀ φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
          Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (B φ) (x i) • f_tilde i) atTop (𝓝 φ) := by
    intro f_tilde B hrec
    obtain ⟨g, hg⟩ := exists_surjective_nat (Σ n : ℕ, Fin n → ℚ)
    let q : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
      fun k ↦ ∑ i : Fin (g k).1, ((g k).2 i : ℝ) • f_tilde i
    let c_seq : lp (fun _ : ℕ ↦ ℝ) ∞ :=
      ⟨fun k ↦ if 0 ≤ q k (e1 k) then -1 else 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun k ↦ by
        split_ifs <;> norm_num⟩⟩
    obtain ⟨φ, hφ_eq⟩ : ∃ φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1), φ = S_r c_seq :=
      ⟨S_r c_seq, rfl⟩
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (hrec φ) (1 / 4) (by norm_num)
    have h1 : ‖φ - ∑ i ∈ Finset.range n, (B φ) (x i) • f_tilde i‖ < 1 / 4 := by
      have hn0 := hn n le_rfl
      rw [dist_eq_norm, norm_sub_rev] at hn0
      exact hn0
    have hex_r (i : Fin n) :
        ∃ r : ℚ, |((r : ℝ) - (B φ) (x i))| * (‖f_tilde i‖ + 1) < 1 / (4 * (n + 1 : ℝ)) := by
      have hpos : 0 < 1 / (4 * (n + 1 : ℝ) * (‖f_tilde i‖ + 1)) := by positivity
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (show (B φ) (x i) - 1 / (4 * (n + 1 : ℝ) * (‖f_tilde i‖ + 1)) < (B φ) (x i) by linarith)
      refine ⟨r, ?_⟩
      have hlt : |(r : ℝ) - (B φ) (x i)| < 1 / (4 * (n + 1 : ℝ) * (‖f_tilde i‖ + 1)) := by
        rw [abs_lt]; constructor <;> linarith
      calc |(r : ℝ) - (B φ) (x i)| * (‖f_tilde i‖ + 1)
          < (1 / (4 * (n + 1 : ℝ) * (‖f_tilde i‖ + 1))) * (‖f_tilde i‖ + 1) :=
            mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 1 / (4 * (n + 1 : ℝ)) := by
            have hs : ‖f_tilde i‖ + 1 ≠ 0 := by positivity
            field_simp [hs]
    choose r hr using hex_r
    obtain ⟨k, hk⟩ := hg ⟨n, r⟩
    have hqk : q k = ∑ i : Fin n, (r i : ℝ) • f_tilde i := by
      dsimp [q]; rw [hk]
    have hdiff_qk : ‖∑ i ∈ Finset.range n, (B φ) (x i) • f_tilde i - q k‖ < 1 / 4 := by
      rw [hqk, Finset.sum_range (fun i : ℕ ↦ (B φ) (x i) • f_tilde i), ← Finset.sum_sub_distrib]
      have hsum_eq :
          ∑ i : Fin n, ((B φ) (x i) • f_tilde i - (r i : ℝ) • f_tilde i) =
          ∑ i : Fin n, ((B φ) (x i) - (r i : ℝ)) • f_tilde i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sub_smul]
      rw [hsum_eq]
      calc ‖∑ i : Fin n, ((B φ) (x i) - (r i : ℝ)) • f_tilde i‖
          ≤ ∑ i : Fin n, ‖((B φ) (x i) - (r i : ℝ)) • f_tilde i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, |(r i : ℝ) - (B φ) (x i)| * (‖f_tilde i‖ + 1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ ≤ ∑ _i : Fin n, (1 / (4 * (n + 1 : ℝ))) := Finset.sum_le_sum fun i _ ↦ (hr i).le
        _ = (n : ℝ) / (4 * (n + 1 : ℝ)) := by simp [div_eq_mul_inv]
        _ < 1 / 4 := by
            have hn1 : (0 : ℝ) < n + 1 := by positivity
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hnorm_lt : ‖φ - q k‖ < 1 / 2 := by
      calc ‖φ - q k‖ = ‖(φ - ∑ i ∈ Finset.range n, (B φ) (x i) • f_tilde i) +
            (∑ i ∈ Finset.range n, (B φ) (x i) • f_tilde i - q k)‖ := by congr 1; abel
        _ ≤ ‖φ - ∑ i ∈ Finset.range n, (B φ) (x i) • f_tilde i‖ +
            ‖∑ i ∈ Finset.range n, (B φ) (x i) • f_tilde i - q k‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add h1 hdiff_qk
        _ = 1 / 2 := by norm_num
    have hφek : φ (e1 k) = c_seq k := by
      rw [hφ_eq]
      dsimp only [S_r]
      rw [erratumThm27Sr_apply]
      have hterm (i : ℕ) : c_seq i * (e1 k) i = if i = k then c_seq k else 0 := by
        by_cases hik : i = k <;> simp [e1, hik]
      simp_rw [hterm]
      exact tsum_ite_eq k (fun _ ↦ c_seq k)
    have hle := (φ - q k).le_opNorm (e1 k)
    have hge1 : 1 ≤ ‖(φ - q k) (e1 k)‖ := by
      simp only [sub_apply, Real.norm_eq_abs, hφek, c_seq]
      split_ifs with hq
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    rw [he1_norm k, mul_one] at hle
    linarith
  refine ⟨hBK, hnotAK, hDSBF, hSyn, hno, fun f_tilde hfg ↦ ?_⟩
  rw [isDualSpaceGDualBanachFrame_def] at hfg
  obtain ⟨B, hB⟩ := hfg
  exact hno f_tilde B hB.tendsto_sum

/-- **Source Erratum (Theorem 2.7, necessity of `IsAnalysisBessel` on `f_tilde`)**: In Example 1.4
over the CB-space `X_a = ℓ^1`, `(x_i = e_i, S_r)` is a dual-space Banach frame for `c_0*` and
`x` is synthesis `ℓ^1`-Bessel, yet `f_tilde i = S_r (e_i) = evalCLM i` fails `IsAnalysisBessel`
(`{f_tilde i v} = v ∉ ℓ^1` for `v(i) = 1 / (i + 1) ∈ c_0`). -/
theorem erratum_thm2_7_missing_analysisBessel :
    let x : ℕ → C₀(ℕ, ℝ) := fun i ↦ ZeroAtInftyContinuousMap.single i (1 : ℝ)
    let S_r := example14ReconstructCLM ℝ
    let hAK := isAKSpace_lp ℝ 1 ENNReal.one_ne_top
    let f_tilde : ℕ → StrongDual ℝ C₀(ℕ, ℝ) := fun i ↦ S_r (hAK.unitVec i)
    IsDualSpaceBanachFrame (lpToSeqLM ℝ 1) x S_r ∧
      IsSynthesisBessel (lpToSeqLM ℝ 1) x ∧
      ¬ IsAnalysisBessel (lpToSeqLM ℝ 1) f_tilde := by
  intro x S_r hAK f_tilde
  have hunit (i : ℕ) : hAK.unitVec i = lp.single (E := fun _ : ℕ ↦ ℝ) 1 i 1 := by
    apply (isBKSpace_lp ℝ 1).injective
    ext j
    have h1 := congrFun (hAK.apply_unitVec i) j
    simpa [lp.single_apply, Pi.single_apply, unitSeq_apply] using h1
  have hf_eval (i : ℕ) :
      f_tilde i = ZeroAtInftyContinuousMap.evalCLM (α := ℕ) (β := ℝ) ℝ i := by
    dsimp [f_tilde]
    rw [hunit i]
    change example14ReconstructCLM ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 i 1) =
      ZeroAtInftyContinuousMap.evalCLM (α := ℕ) (β := ℝ) ℝ i
    rw [example1_4_reconstructCLM_eq_tsum]
    have hterm (j : ℕ) :
        (lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (1 : ℝ)) j •
          ZeroAtInftyContinuousMap.evalCLM (α := ℕ) (β := ℝ) ℝ j =
          if j = i then ZeroAtInftyContinuousMap.evalCLM (α := ℕ) (β := ℝ) ℝ i else 0 := by
      by_cases hij : j = i
      · subst hij; simp [lp.single_apply]
      · simp [lp.single_apply, hij]
    simp_rw [hterm]
    exact tsum_ite_eq i (fun _ ↦ ZeroAtInftyContinuousMap.evalCLM (α := ℕ) (β := ℝ) ℝ i)
  refine ⟨example1_4_dualSpaceBanachFrame_lp_one ℝ, ?_, ?_⟩
  · let L : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] C₀(ℕ, ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun c ↦
            ⟨⟨fun j ↦ c j, continuous_of_discreteTopology⟩, by
              rw [Filter.cocompact_eq_cofinite]
              exact (summable_norm_lp_one' c).of_norm.tendsto_cofinite_zero⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1
        fun c ↦ by
          rw [one_mul]
          refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg c)).2 fun j ↦ ?_
          exact lp.norm_apply_le_norm one_ne_zero c j
    have hL (c : lp (fun _ : ℕ ↦ ℝ) 1) (j : ℕ) : L c j = c j := rfl
    have hx_eq : x = fun i ↦ L (hAK.unitVec i) := funext fun i ↦ by
      rw [hunit i]
      ext j
      by_cases hij : j = i <;>
        simp [hL, x, ZeroAtInftyContinuousMap.single_apply, lp.single_apply, hij]
    exact hx_eq ▸ isSynthesisBessel_of_isAKSpace_map hAK L
  · intro hAB
    rw [isAnalysisBessel_def] at hAB
    obtain ⟨U, hU⟩ := hAB
    let v : C₀(ℕ, ℝ) :=
      ⟨⟨fun i : ℕ ↦ 1 / (i + 1 : ℝ), continuous_of_discreteTopology⟩, by
        rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))⟩
    have hUv : ∀ i : ℕ, U v i = 1 / (i + 1 : ℝ) := fun i ↦ by
      have hi := congrFun (hU v) i
      rw [hf_eval i] at hi
      simpa [v] using hi
    have hnot : ¬ Summable fun i : ℕ ↦ ‖U v i‖ := by
      simp_rw [hUv]
      simp_rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((_ : ℕ) + 1 : ℝ))]
      intro hs
      have hs0 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) := by
        have := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1
          (by simpa [Nat.cast_add, Nat.cast_one] using hs)
        exact this
      exact Real.not_summable_one_div_natCast hs0
    exact hnot (summable_norm_lp_one' (U v))

/-- **Source Erratum (Theorem 3.4(6) over non-RCB CB-space `ℓ^1`)**: On `X = X_a = ℓ^1(ℕ, ℝ)`,
`x_i = e_i` and `f_i = e_i^*` satisfy `IsDualSpacePseudoDualBanachFrame (lpToSeqLM ℝ 1) x f`
(since `U* ∘ V* = id`), yet `¬ IsDualSpaceGDualBanachFrame (lpToSeqLM ℝ 1) x f` (showing that a
CB-space hypothesis alone is insufficient and a stronger condition such as an RCB-space is
needed). -/
theorem erratum_thm3_4_6_non_rcb_fails :
    let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 i 1
    let f : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
      fun i ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i
    IsDualSpacePseudoDualBanachFrame (lpToSeqLM ℝ 1) x f ∧
      ¬ IsDualSpaceGDualBanachFrame (lpToSeqLM ℝ 1) x f := by
  intro x f
  have hf_bessel : IsAnalysisBessel (lpToSeqLM ℝ 1) f := by
    rw [isAnalysisBessel_def]
    exact ⟨ContinuousLinearMap.id ℝ _, fun _ ↦ by ext i; simp [f]⟩
  have hx_bessel : IsSynthesisBessel (lpToSeqLM ℝ 1) x := by
    rw [isSynthesisBessel_def]
    exact ⟨ContinuousLinearMap.id ℝ _, fun c ↦ by
      simpa [x] using
        (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) ENNReal.one_ne_top).toSchauderBasis.tendsto_proj c⟩
  have hU : analysisCLM hf_bessel = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    analysisCLM_eq_of_apply (isBKSpace_lp ℝ 1) hf_bessel fun _ ↦ by ext i; simp [f]
  have hV : synthesisCLM hx_bessel = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
    refine synthesisCLM_eq_of_tendsto hx_bessel fun c ↦ ?_
    simpa [x] using
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) ENNReal.one_ne_top).toSchauderBasis.tendsto_proj c
  have hcomp :
      (ContinuousLinearMap.precomp ℝ (analysisCLM hf_bessel) :
          StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).comp
        (ContinuousLinearMap.precomp ℝ (synthesisCLM hx_bessel) :
          StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) =
        ContinuousLinearMap.id ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
    ext φ v
    simp [hU, hV]
  rw [isDualSpacePseudoDualBanachFrame_def]
  refine ⟨⟨hf_bessel, hx_bessel, by rw [hcomp]; exact isUnit_one⟩, ?_⟩
  intro hGD
  rw [isDualSpaceGDualBanachFrame_def] at hGD
  obtain ⟨B, hB⟩ := hGD
  have hrec := hB.tendsto_sum
  let φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := B.symm lpOneSumFunctional
  have hlim := hrec φ
  have hshift := hlim.comp (tendsto_add_atTop_nat 1)
  have hdiff := hshift.sub hlim
  rw [sub_self] at hdiff
  have hzero : Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 0) := by
    refine hdiff.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    have hBφ : (B φ) (x n) = 1 := by
      simp [φ, B.apply_symm_apply, lpOneSumFunctional_single, x]
    rw [hBφ, one_smul]
  have hnorm : Tendsto (fun n : ℕ ↦ ‖f n‖) atTop (𝓝 0) := by
    simpa using hzero.norm
  have hge (n : ℕ) : 1 ≤ ‖f n‖ := by
    have h1 := (f n).le_opNorm (x n)
    have hx1 : ‖x n‖ = 1 := by simp [x, lp.norm_single]
    have hev : f n (x n) = 1 := by simp [f, x]
    rw [hev, hx1, mul_one, norm_one] at h1
    exact h1
  have h01 : 1 ≤ (0 : ℝ) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hnorm (Eventually.of_forall hge)
  linarith

end HypothesisNecessity

end Papers.arxiv_2609_28803
