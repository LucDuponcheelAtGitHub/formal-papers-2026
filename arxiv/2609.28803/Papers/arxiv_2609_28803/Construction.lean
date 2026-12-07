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

public import Papers.arxiv_2609_28803.Defs

/-!
# Construction and Structural Properties of Generalized Dual Banach Frames

This module formalizes the existence, left- and right-inverse constructions, frame-operator
characterizations, affine combinations, sequence equivalences, similarity invariance, and sum
constructions for `g`-dual Banach frames from Section 2 of S. Shahsavand and M. Abolghasemi,
*New Generalized Dual Banach Frames* (`arXiv:2609.28803v1`).

## Main declarations

* **Existence from Banach frames in `X` and `X*`**:
  `isGDualBanachFrameWith_inv_reconstruct_unitVec`, `exists_gDualBanachFrame_of_isBanachFrame`,
  `tendsto_sum_dualSpace_inv_reconstruct_unitVec`,
  `isDualSpaceGDualBanachFrameWith_inv_reconstruct_unitVec`,
  `exists_dualSpaceGDualBanachFrame_of_isDualSpaceBanachFrame`.
* **Converse and left/right inverse constructions**:
  `isBanachFrame_of_isGDualBanachFrameWith`, `exists_isBanachFrame_of_isGDualBanachFrame`,
  `isGDualBanachFrameWith_of_leftInverse`, `isDualSpaceGDualBanachFrameWith_of_rightInverse`.
* **Characterization of all bounded left and right inverses**:
  `leftInverse_eq_add_comp_sub_id`, `isLeftInverse_iff_exists_add_comp_sub_id`,
  `isLeftInverse_iff_xaFrameOperator`, `isLeftInverse_iff_xaFrameMap`,
  `rightInverse_eq_add_sub_id_comp`, `isRightInverse_iff_exists_add_sub_id_comp`,
  `isRightInverse_iff_dualFrameOperator`, `isRightInverse_iff_dualFrameMap`.
* **Duality bridge, affine combinations, equivalence, invariance, and sums**:
  `IsGDualBanachFrameWith.isDualBanachFrame_comp`, `isGDualBanachFrameWith_affine_comb`,
  `isGDualBanachFrameWith_canonicalDual_affine_comb`, `AreEquivSeq`, `AreEquivDualSeq`,
  `isGDualBanachFrameWith_of_equiv_dual`, `exists_equiv_gDualBanachFrame_of_equiv_dual`,
  `isGDualBanachFrameWith_map`, `isGDualBanachFrameWith_map_iff`, `isGDualBanachFrame_map_iff`,
  `isGDualBanachFrameWith_add`, `isGDualBanachFrame_add`.

## Source correspondence

* Section 2 (`g-Dual Banach Frames`, `arXiv:2609.28803v1`):
  - Theorem 2.6: `isGDualBanachFrameWith_inv_reconstruct_unitVec`,
    `exists_gDualBanachFrame_of_isBanachFrame`.
  - Theorem 2.7: `tendsto_sum_dualSpace_inv_reconstruct_unitVec`,
    `isDualSpaceGDualBanachFrameWith_inv_reconstruct_unitVec`,
    `exists_dualSpaceGDualBanachFrame_of_isDualSpaceBanachFrame`.
  - Theorem 2.9: `isBanachFrame_of_isGDualBanachFrameWith`,
    `exists_isBanachFrame_of_isGDualBanachFrame`.
  - Theorem 2.10: `isGDualBanachFrameWith_of_leftInverse`.
  - Theorem 2.11: `isDualSpaceGDualBanachFrameWith_of_rightInverse`.
  - Theorem 2.12: `leftInverse_eq_add_comp_sub_id`, `isLeftInverse_iff_exists_add_comp_sub_id`,
    `isLeftInverse_iff_xaFrameOperator`, `isLeftInverse_iff_xaFrameMap`,
    `rightInverse_eq_add_sub_id_comp`, `isRightInverse_iff_exists_add_sub_id_comp`,
    `isRightInverse_iff_dualFrameOperator`, `isRightInverse_iff_dualFrameMap`.
  - Theorem 2.13: `IsGDualBanachFrameWith.isDualBanachFrame_comp`.
  - Theorem 2.15: `isGDualBanachFrameWith_affine_comb`,
    `isGDualBanachFrameWith_canonicalDual_affine_comb`.
  - Remark 2.16 and Theorem 2.17: `AreEquivSeq`, `AreEquivDualSeq`,
    `isGDualBanachFrameWith_of_equiv_dual`, `exists_equiv_gDualBanachFrame_of_equiv_dual`.
  - Theorem 2.18: `isGDualBanachFrameWith_map`, `isGDualBanachFrameWith_map_iff`,
    `isGDualBanachFrame_map_iff`.
  - Theorem 2.20: `isGDualBanachFrameWith_add`, `isGDualBanachFrame_add`.

## Formalization notes

* In Section 2, Theorem 2.7 establishes synthesis convergence of `A⁻¹ (S_r e_i)` on `X_a` rather
  than the analysis `X_a`-Bessel condition on `X`, so
  `isDualSpaceGDualBanachFrameWith_inv_reconstruct_unitVec` carries explicit synthesis and analysis
  `X_a`-Bessel hypotheses.
* In Theorem 2.12, the perturbation operator `W` belongs to `B(X_a, X)` for left inverses of
  `U : X → X_a` and to `B(X, X_a)` for right inverses of `V : X_a → X`; both the continuous linear
  duality-map case (`isLeftInverse_iff_xaFrameOperator`, `isRightInverse_iff_dualFrameOperator`) and
  the general possibly nonlinear duality-map case (`isLeftInverse_iff_xaFrameMap`,
  `isRightInverse_iff_dualFrameMap`) are formalized.
* In Theorem 2.17, when `g_i = R* f_i` and `y_i = R⁻¹ x_i`, the associated invertible operator for
  `(g, y)` is `R⁻¹ A R` (which reduces to `A` when `R` and `A` commute).
-/

public section

namespace Papers.arxiv_2609_28803

open Filter Function Set Topology
open SequenceSpace NormedSpace ContinuousLinearMap

/-! ### Existence of `g`-dual Banach frames from Banach frames in `X` and `X*` -/

section ExistenceFromBanachFrame

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- Given a Banach frame `(f, S_ι)` for `X` with respect to an AK-space `(X_a, ι)`, a bounded
left inverse `T_l : X_a →L[𝕜] X` of `banachFrameAnalysisCLM hAK.isBKSpace hf`, and a continuous
linear equivalence `A : X ≃L[𝕜] X`, the sequence `i ↦ A.symm (T_l (hAK.unitVec i))` forms a
`g`-dual Banach frame for `f` with associated operator `A`. -/
theorem isGDualBanachFrameWith_of_leftInverse {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_ι : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_ι) (T_l : X_a →L[𝕜] X)
    (hTl : T_l.comp (banachFrameAnalysisCLM hAK.isBKSpace hf) = ContinuousLinearMap.id 𝕜 X)
    (A : X ≃L[𝕜] X) :
    IsGDualBanachFrameWith ι f (fun i ↦ A.symm (T_l (hAK.unitVec i))) A := by
  have hf_bessel : IsAnalysisBessel ι f := hf.isAnalysisBessel hAK.isBKSpace
  have hx_bessel : IsSynthesisBessel ι (fun i ↦ A.symm (T_l (hAK.unitVec i))) :=
    isSynthesisBessel_of_isAKSpace_map hAK (A.symm.toContinuousLinearMap.comp T_l)
  refine (isGDualBanachFrameWith_iff_of_bessel hf_bessel hx_bessel A).2 ?_
  have hsyn : synthesisCLM hx_bessel = A.symm.toContinuousLinearMap.comp T_l :=
    synthesisCLM_of_isAKSpace_map hAK (A.symm.toContinuousLinearMap.comp T_l)
  rw [hsyn, ← banachFrameAnalysisCLM_def hAK.isBKSpace hf]
  ext v
  have hv := DFunLike.congr_fun hTl (A v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
  simp [hv]

/-- Given a Banach frame `(f, S_ι)` for `X` with respect to an AK-space `(X_a, ι)` and a continuous
linear equivalence `A : X ≃L[𝕜] X`, the sequence `i ↦ A.symm (S_ι (hAK.unitVec i))` forms a
`g`-dual Banach frame for `f` with associated operator `A`. -/
theorem isGDualBanachFrameWith_inv_reconstruct_unitVec {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_ι : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_ι) (A : X ≃L[𝕜] X) :
    IsGDualBanachFrameWith ι f (fun i ↦ A.symm (S_ι (hAK.unitVec i))) A :=
  isGDualBanachFrameWith_of_leftInverse hAK hf S_ι (comp_banachFrameAnalysisCLM hAK.isBKSpace hf) A

/-- Every Banach frame `(f, S_ι)` for `X` with respect to an AK-space `(X_a, ι)` admits an
`X_a`-Bessel sequence `x_tilde : ℕ → X` for which `f` is a `g`-dual Banach frame. -/
theorem exists_gDualBanachFrame_of_isBanachFrame {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_ι : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_ι) :
    ∃ x_tilde : ℕ → X, IsSynthesisBessel ι x_tilde ∧ IsGDualBanachFrame ι f x_tilde := by
  have h := isGDualBanachFrameWith_inv_reconstruct_unitVec hAK hf (ContinuousLinearEquiv.refl 𝕜 X)
  exact ⟨_, h.isSynthesisBessel, h.isGDualBanachFrame⟩

/-- Given a dual-space Banach frame `(x, S_r)` for `StrongDual 𝕜 X` with respect to an AK-space
`(X_a, ι)` and `A : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X`, the series
`∑ i, (A φ) (x i) • A.symm (S_r (hAK.unitVec i))` converges in norm to `φ` for every
`φ : StrongDual 𝕜 X`. -/
theorem tendsto_sum_dualSpace_inv_reconstruct_unitVec {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) (A : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X)
    (φ : StrongDual 𝕜 X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (A φ) (x i) • A.symm (S_r (hAK.unitVec i)))
      atTop (𝓝 φ) := by
  let U_r := dualSpaceBanachFrameAnalysisCLM hAK.isBKSpace hx
  let T : X_a →L[𝕜] StrongDual 𝕜 X := A.symm.toContinuousLinearMap.comp S_r
  have ht := (T.continuous.tendsto (U_r (A φ))).comp (hAK.tendsto_sum_unitVec (U_r (A φ)))
  have hlim : T (U_r (A φ)) = φ := by
    simp [T, U_r]
  rw [hlim] at ht
  refine ht.congr fun n ↦ ?_
  rw [Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, iota_dualSpaceBanachFrameAnalysisCLM_apply]
  rfl

/-- Given a dual-space Banach frame `(x, S_r)` for `StrongDual 𝕜 X` with respect to an AK-space
`(X_a, ι)` and `A : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X`, if `x` is synthesis `X_a`-Bessel and
`f_tilde := fun i ↦ A.symm (S_r (hAK.unitVec i))` is analysis `X_a`-Bessel, then `x` is a
dual-space `g`-dual Banach frame for `f_tilde` with associated operator `A`. -/
theorem isDualSpaceGDualBanachFrameWith_inv_reconstruct_unitVec {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) (hx_syn : IsSynthesisBessel ι x)
    (A : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X)
    (hf_bessel : IsAnalysisBessel ι (fun i ↦ A.symm (S_r (hAK.unitVec i)))) :
    IsDualSpaceGDualBanachFrameWith ι x (fun i ↦ A.symm (S_r (hAK.unitVec i))) A :=
  (isDualSpaceGDualBanachFrameWith_def _ _ _ _).2
    ⟨hf_bessel, hx_syn, tendsto_sum_dualSpace_inv_reconstruct_unitVec hAK hx A⟩

/-- Under the synthesis and unit-vector analysis `X_a`-Bessel conditions, every dual-space Banach
frame `(x, S_r)` for `StrongDual 𝕜 X` admits an `X_a`-Bessel functional sequence `f_tilde` for
which `x` is a dual-space `g`-dual Banach frame. -/
theorem exists_dualSpaceGDualBanachFrame_of_isDualSpaceBanachFrame {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) (hx_syn : IsSynthesisBessel ι x)
    (hf_bessel : IsAnalysisBessel ι (fun i ↦ S_r (hAK.unitVec i))) :
    ∃ f_tilde : ℕ → StrongDual 𝕜 X,
      IsAnalysisBessel ι f_tilde ∧ IsDualSpaceGDualBanachFrame ι x f_tilde := by
  have hf_refl :
      IsAnalysisBessel ι (fun i ↦ (ContinuousLinearEquiv.refl 𝕜 (StrongDual 𝕜 X)).symm
        (S_r (hAK.unitVec i))) := hf_bessel
  have h := isDualSpaceGDualBanachFrameWith_inv_reconstruct_unitVec hAK hx hx_syn
    (ContinuousLinearEquiv.refl 𝕜 (StrongDual 𝕜 X)) hf_refl
  exact ⟨_, h.isAnalysisBessel, h.isDualSpaceGDualBanachFrame⟩

end ExistenceFromBanachFrame

/-! ### Converse: `g`-dual Banach frames induce Banach frames -/

section ConverseBanachFrame

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- If `x_tilde : ℕ → X` is `X_a`-Bessel in the synthesis sense with respect to a BK-space
`(X_a, ι)` and `f : ℕ → StrongDual 𝕜 X` is a `g`-dual Banach frame for `x_tilde` with associated
invertible operator `A : X ≃L[𝕜] X`, then `(f, A ∘ synthesisCLM hx)` is a Banach frame for `X`
with respect to `(X_a, ι)`. -/
theorem isBanachFrame_of_isGDualBanachFrameWith {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {x_tilde : ℕ → X}
    {A : X ≃L[𝕜] X} (hx : IsSynthesisBessel ι x_tilde)
    (hg : IsGDualBanachFrameWith ι f x_tilde A) :
    IsBanachFrame ι f (A.toContinuousLinearMap.comp (synthesisCLM hx)) := by
  have hf : IsAnalysisBessel ι f := hg.isAnalysisBessel
  let U := analysisCLM hf
  let V := synthesisCLM hx
  have hVU : V.comp U = A.symm.toContinuousLinearMap := hg.comp_eq_symm hf hx
  rw [isBanachFrame_def]
  refine ⟨fun v ↦ ⟨U v, iota_analysisCLM hf v⟩, ?_, ?_⟩
  · let C₁ : ℝ := (max ‖A.toContinuousLinearMap‖ 1 * max ‖V‖ 1)⁻¹
    let C₂ : ℝ := max ‖U‖ 1
    refine ⟨C₁, by positivity, C₂, by positivity, fun v c hc ↦ ?_⟩
    have hcU : c = U v := hBK.injective (hc.trans (iota_analysisCLM hf v).symm)
    have hupper : ‖c‖ ≤ C₂ * ‖v‖ := by
      rw [hcU]
      exact (U.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
    have hv_eq : v = A (V c) := by
      have h1 := DFunLike.congr_fun hVU v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
      rw [hcU, h1, A.apply_symm_apply]
    have hv_bound : ‖v‖ ≤ (max ‖A.toContinuousLinearMap‖ 1 * max ‖V‖ 1) * ‖c‖ := by
      calc ‖v‖ = ‖A (V c)‖ := congrArg norm hv_eq
        _ ≤ ‖A.toContinuousLinearMap‖ * ‖V c‖ := A.toContinuousLinearMap.le_opNorm (V c)
        _ ≤ ‖A.toContinuousLinearMap‖ * (‖V‖ * ‖c‖) :=
            mul_le_mul_of_nonneg_left (V.le_opNorm c) (norm_nonneg _)
        _ = (‖A.toContinuousLinearMap‖ * ‖V‖) * ‖c‖ := (mul_assoc _ _ _).symm
        _ ≤ (max ‖A.toContinuousLinearMap‖ 1 * max ‖V‖ 1) * ‖c‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by positivity))
              (norm_nonneg c)
    have hlower : C₁ * ‖v‖ ≤ ‖c‖ := by
      dsimp only [C₁]
      rw [inv_mul_le_iff₀ (by positivity)]
      exact hv_bound
    exact ⟨hlower, hupper⟩
  · intro v c hc
    have hcU : c = U v := hBK.injective (hc.trans (iota_analysisCLM hf v).symm)
    have h1 := DFunLike.congr_fun hVU v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
    change A (V c) = v
    rw [hcU, h1, A.apply_symm_apply]

/-- Existential form of `isBanachFrame_of_isGDualBanachFrameWith`: any `g`-dual Banach frame for a
synthesis `X_a`-Bessel sequence over a BK-space admits a bounded linear reconstruction operator
making it a Banach frame for `X`. -/
theorem exists_isBanachFrame_of_isGDualBanachFrame {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {x_tilde : ℕ → X}
    (hx : IsSynthesisBessel ι x_tilde) (hg : IsGDualBanachFrame ι f x_tilde) :
    ∃ S_l : X_a →L[𝕜] X, IsBanachFrame ι f S_l := by
  rw [isGDualBanachFrame_def] at hg
  obtain ⟨A, hA⟩ := hg
  exact ⟨A.toContinuousLinearMap.comp (synthesisCLM hx),
    isBanachFrame_of_isGDualBanachFrameWith hBK hx hA⟩

end ConverseBanachFrame

/-! ### Dual-space `g`-dual Banach frames from bounded right inverses of synthesis -/

section RightInverseDualSpace

variable {𝕜 X X_a : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a] [CompleteSpace X_a]

/-- Given an RCB-space `(X_a, ι)`, a synthesis `X_a`-Bessel sequence `x : ℕ → X`, a bounded right
inverse `T_r : X →L[𝕜] X_a` of `synthesisCLM hx`, and an equivalence `A : X ≃L[𝕜] X`, the
functional sequence
`f i := (dualMap A).symm (ContinuousLinearMap.precomp 𝕜 T_r (hRCB.isBKSpace.coordCLM i))`
forms a dual-space `g`-dual Banach frame for `x` with associated operator `dualMap A`. -/
theorem isDualSpaceGDualBanachFrameWith_of_rightInverse {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hRCB : IsRCBSpace ι) {x : ℕ → X} (hx : IsSynthesisBessel ι x)
    (T_r : X →L[𝕜] X_a)
    (hTr : (synthesisCLM hx).comp T_r = ContinuousLinearMap.id 𝕜 X)
    (A : X ≃L[𝕜] X) :
    IsDualSpaceGDualBanachFrameWith ι x
      (fun i ↦ (dualMap A).symm
        (ContinuousLinearMap.precomp 𝕜 T_r (hRCB.isBKSpace.coordCLM i)))
      (dualMap A) := by
  let f : ℕ → StrongDual 𝕜 X :=
    fun i ↦ (dualMap A).symm (ContinuousLinearMap.precomp 𝕜 T_r (hRCB.isBKSpace.coordCLM i))
  have hf_eq :
      f = fun i ↦ (hRCB.isBKSpace.coordCLM i).comp (T_r.comp A.symm.toContinuousLinearMap) := by
    ext i v
    simp [f]
  have hf : IsAnalysisBessel ι f := by
    rw [hf_eq]
    exact isAnalysisBessel_of_isBKSpace_map hRCB.isBKSpace (T_r.comp A.symm.toContinuousLinearMap)
  have hU : analysisCLM hf = T_r.comp A.symm.toContinuousLinearMap :=
    analysisCLM_eq_of_apply hRCB.isBKSpace hf fun v ↦ by
      ext i
      simp [hf_eq]
  refine (isDualSpaceGDualBanachFrameWith_iff_comp_eq_symm_of_isRCBSpace hRCB x f (dualMap A)).2 ?_
  refine ⟨hf, hx, ?_⟩
  ext φ v
  have hv := DFunLike.congr_fun hTr (A.symm v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
  simp [hU, hv]

end RightInverseDualSpace

/-! ### Characterization of all bounded left and right inverses -/

section LeftRightInverses

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- Every continuous linear left inverse `T_l` of `U : X →L[𝕜] X_a` decomposes relative to any
continuous linear map `S_l : X_a →L[𝕜] X` as `T_l = S_l + T_l ∘ (id - U ∘ S_l)`. -/
theorem leftInverse_eq_add_comp_sub_id (U : X →L[𝕜] X_a) (S_l T_l : X_a →L[𝕜] X)
    (hTl : T_l.comp U = ContinuousLinearMap.id 𝕜 X) :
    T_l = S_l + T_l.comp (ContinuousLinearMap.id 𝕜 X_a - U.comp S_l) := by
  ext c
  have hc := DFunLike.congr_fun hTl (S_l c)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
  simp [hc]

/-- Given a continuous linear left inverse `S_l` of `U : X →L[𝕜] X_a`, a continuous linear map
`T_l : X_a →L[𝕜] X` is a left inverse of `U` if and only if `T_l = S_l + W ∘ (id - U ∘ S_l)` for
some `W : X_a →L[𝕜] X`. -/
theorem isLeftInverse_iff_exists_add_comp_sub_id (U : X →L[𝕜] X_a) {S_l : X_a →L[𝕜] X}
    (hSl : S_l.comp U = ContinuousLinearMap.id 𝕜 X) (T_l : X_a →L[𝕜] X) :
    T_l.comp U = ContinuousLinearMap.id 𝕜 X ↔
      ∃ W : X_a →L[𝕜] X, T_l = S_l + W.comp (ContinuousLinearMap.id 𝕜 X_a - U.comp S_l) := by
  refine ⟨fun hTl ↦ ⟨T_l, leftInverse_eq_add_comp_sub_id U S_l T_l hTl⟩, ?_⟩
  rintro ⟨W, rfl⟩
  ext v
  have hv := DFunLike.congr_fun hSl v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
  simp [hv]

/-- Every continuous linear right inverse `T_r` of `V : X_a →L[𝕜] X` decomposes relative to any
continuous linear map `S_r : X →L[𝕜] X_a` as `T_r = S_r + (id - S_r ∘ V) ∘ T_r`. -/
theorem rightInverse_eq_add_sub_id_comp (V : X_a →L[𝕜] X) (S_r T_r : X →L[𝕜] X_a)
    (hTr : V.comp T_r = ContinuousLinearMap.id 𝕜 X) :
    T_r = S_r + (ContinuousLinearMap.id 𝕜 X_a - S_r.comp V).comp T_r := by
  ext v
  have hv := DFunLike.congr_fun hTr v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
  simp [hv]

/-- Given a continuous linear right inverse `S_r` of `V : X_a →L[𝕜] X`, a continuous linear map
`T_r : X →L[𝕜] X_a` is a right inverse of `V` if and only if `T_r = S_r + (id - S_r ∘ V) ∘ W` for
some `W : X →L[𝕜] X_a`. -/
theorem isRightInverse_iff_exists_add_sub_id_comp (V : X_a →L[𝕜] X) {S_r : X →L[𝕜] X_a}
    (hSr : V.comp S_r = ContinuousLinearMap.id 𝕜 X) (T_r : X →L[𝕜] X_a) :
    V.comp T_r = ContinuousLinearMap.id 𝕜 X ↔
      ∃ W : X →L[𝕜] X_a, T_r = S_r + (ContinuousLinearMap.id 𝕜 X_a - S_r.comp V).comp W := by
  refine ⟨fun hTr ↦ ⟨T_r, rightInverse_eq_add_sub_id_comp V S_r T_r hTr⟩, ?_⟩
  rintro ⟨W, rfl⟩
  ext v
  have hv1 := DFunLike.congr_fun hSr v
  have hv2 := DFunLike.congr_fun hSr (V (W v))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv1 hv2
  simp [hv1, hv2]

/-- When `S_Γ : X ≃L[𝕜] StrongDual 𝕜 X` agrees with the `X_a`-frame operator
`xaFrameOperator U φ_Xa`, the canonical left inverse `S_0 := S_Γ⁻¹ ∘ U* ∘ φ_Xa` satisfies
`S_0 ∘ U = id_X`, and every bounded left inverse `T_l` of `U` has the form
`S_0 + W ∘ (id_{X_a} - U ∘ S_0)` for some `W : X_a →L[𝕜] X`. -/
theorem isLeftInverse_iff_xaFrameOperator (U : X →L[𝕜] X_a)
    (φ_Xa : X_a →L[𝕜] StrongDual 𝕜 X_a) (S_Γ : X ≃L[𝕜] StrongDual 𝕜 X)
    (hSΓ : (S_Γ : X →L[𝕜] StrongDual 𝕜 X) = xaFrameOperator U φ_Xa)
    (T_l : X_a →L[𝕜] X) :
    T_l.comp U = ContinuousLinearMap.id 𝕜 X ↔
      ∃ W : X_a →L[𝕜] X,
        let S_0 : X_a →L[𝕜] X :=
          S_Γ.symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.precomp 𝕜 U :
                StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp φ_Xa)
        T_l = S_0 + W.comp (ContinuousLinearMap.id 𝕜 X_a - U.comp S_0) := by
  let S_0 : X_a →L[𝕜] X :=
    S_Γ.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.precomp 𝕜 U :
          StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp φ_Xa)
  have hS0 : S_0.comp U = ContinuousLinearMap.id 𝕜 X := by
    ext v
    have hv := DFunLike.congr_fun hSΓ v
    rw [xaFrameOperator_def] at hv
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at hv
    change S_Γ.symm ((ContinuousLinearMap.precomp 𝕜 U :
      StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X) (φ_Xa (U v))) = v
    rw [← hv, S_Γ.symm_apply_apply]
  exact isLeftInverse_iff_exists_add_comp_sub_id U hS0 T_l

/-- When `S_Λ : StrongDual 𝕜 X ≃L[𝕜] X` agrees with the dual `X_a`-frame operator
`V ∘ φ_Xa ∘ V*`, the canonical right inverse `S_0 := φ_Xa ∘ V* ∘ S_Λ⁻¹` satisfies
`V ∘ S_0 = id_X`, and every bounded right inverse `T_r` of `V` has the form
`S_0 + (id_{X_a} - S_0 ∘ V) ∘ W` for some `W : X →L[𝕜] X_a`. -/
theorem isRightInverse_iff_dualFrameOperator (V : X_a →L[𝕜] X)
    (φ_Xa : StrongDual 𝕜 X_a →L[𝕜] X_a) (S_Λ : StrongDual 𝕜 X ≃L[𝕜] X)
    (hSΛ : (S_Λ : StrongDual 𝕜 X →L[𝕜] X) =
      V.comp (φ_Xa.comp (ContinuousLinearMap.precomp 𝕜 V)))
    (T_r : X →L[𝕜] X_a) :
    V.comp T_r = ContinuousLinearMap.id 𝕜 X ↔
      ∃ W : X →L[𝕜] X_a,
        let S_0 : X →L[𝕜] X_a :=
          (φ_Xa.comp (ContinuousLinearMap.precomp 𝕜 V)).comp
            S_Λ.symm.toContinuousLinearMap
        T_r = S_0 + (ContinuousLinearMap.id 𝕜 X_a - S_0.comp V).comp W := by
  let S_0 : X →L[𝕜] X_a :=
    (φ_Xa.comp (ContinuousLinearMap.precomp 𝕜 V)).comp
      S_Λ.symm.toContinuousLinearMap
  have hS0 : V.comp S_0 = ContinuousLinearMap.id 𝕜 X := by
    ext v
    have hv := DFunLike.congr_fun hSΛ (S_Λ.symm v)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
      S_Λ.apply_symm_apply] at hv
    change V (φ_Xa ((ContinuousLinearMap.precomp 𝕜 V) (S_Λ.symm v))) = v
    exact hv.symm
  exact isRightInverse_iff_exists_add_sub_id_comp V hS0 T_r

/-- General (possibly nonlinear) duality-map version of `isLeftInverse_iff_xaFrameOperator`: when
`φ_Xa : X_a → StrongDual 𝕜 X_a` is an arbitrary duality map and `S_Γ : X ≃ StrongDual 𝕜 X`
agrees with `xaFrameMap U φ_Xa`, `S_0 := S_Γ⁻¹ ∘ U* ∘ φ_Xa` is a (possibly nonlinear) left inverse
of `U`, and every bounded linear left inverse `T_l : X_a →L[𝕜] X` of `U` satisfies
`T_l c = S_0 c + W (c - U (S_0 c))` for some `W : X_a →L[𝕜] X`. -/
theorem isLeftInverse_iff_xaFrameMap (U : X →L[𝕜] X_a)
    (φ_Xa : X_a → StrongDual 𝕜 X_a) (S_Γ : X ≃ StrongDual 𝕜 X)
    (hSΓ : ∀ x : X, S_Γ x = xaFrameMap U φ_Xa x)
    (T_l : X_a →L[𝕜] X) :
    T_l.comp U = ContinuousLinearMap.id 𝕜 X ↔
      ∃ W : X_a →L[𝕜] X,
        let S_0 : X_a → X := fun c ↦
          S_Γ.symm ((ContinuousLinearMap.precomp 𝕜 U :
            StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X) (φ_Xa c))
        ∀ c : X_a, T_l c = S_0 c + W (c - U (S_0 c)) := by
  have hS0 : ∀ v : X,
      S_Γ.symm ((ContinuousLinearMap.precomp 𝕜 U :
        StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X) (φ_Xa (U v))) = v := fun v ↦ by
    rw [← xaFrameMap_def, ← hSΓ v, S_Γ.symm_apply_apply]
  refine ⟨fun hTl ↦ ⟨T_l, fun c ↦ ?_⟩, ?_⟩
  · dsimp only
    have hc := DFunLike.congr_fun hTl
      (S_Γ.symm ((ContinuousLinearMap.precomp 𝕜 U :
        StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X) (φ_Xa c)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
    rw [map_sub, hc]
    abel
  · rintro ⟨W, hW⟩
    ext v
    have hv := hW (U v)
    dsimp only at hv ⊢
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [hv, hS0 v, sub_self, map_zero, add_zero]

/-- General (possibly nonlinear) duality-map version of `isRightInverse_iff_dualFrameOperator`:
when `φ_Xa : StrongDual 𝕜 X_a → X_a` is an arbitrary duality map and
`S_Λ : StrongDual 𝕜 X ≃ X` agrees with `V ∘ φ_Xa ∘ V*`, `S_0 := φ_Xa ∘ V* ∘ S_Λ⁻¹` is a
(possibly nonlinear) right inverse of `V`, and every bounded linear right inverse
`T_r : X →L[𝕜] X_a` of `V` satisfies `T_r x = S_0 x + (W x - S_0 (V (W x)))` for some
`W : X →L[𝕜] X_a`. -/
theorem isRightInverse_iff_dualFrameMap (V : X_a →L[𝕜] X)
    (φ_Xa : StrongDual 𝕜 X_a → X_a) (S_Λ : StrongDual 𝕜 X ≃ X)
    (hSΛ : ∀ ψ : StrongDual 𝕜 X,
      S_Λ ψ = V (φ_Xa ((ContinuousLinearMap.precomp 𝕜 V :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a) ψ)))
    (T_r : X →L[𝕜] X_a) :
    V.comp T_r = ContinuousLinearMap.id 𝕜 X ↔
      ∃ W : X →L[𝕜] X_a,
        let S_0 : X → X_a := fun x ↦
          φ_Xa ((ContinuousLinearMap.precomp 𝕜 V :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a) (S_Λ.symm x))
        ∀ x : X, T_r x = S_0 x + (W x - S_0 (V (W x))) := by
  have hS0 : ∀ x : X,
      V (φ_Xa ((ContinuousLinearMap.precomp 𝕜 V :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a) (S_Λ.symm x))) = x := fun x ↦ by
    rw [← hSΛ (S_Λ.symm x), S_Λ.apply_symm_apply]
  refine ⟨fun hTr ↦ ⟨T_r, fun x ↦ ?_⟩, ?_⟩
  · dsimp only
    have hx := DFunLike.congr_fun hTr x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx
    rw [hx]
    abel
  · rintro ⟨W, hW⟩
    ext x
    have hx := hW x
    dsimp only at hx ⊢
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [hx, map_add, map_sub, hS0 x, hS0 (V (W x)), sub_self, add_zero]

end LeftRightInverses

/-! ### Duality bridge, affine combinations, equivalence, invariance, and sums -/

section StructuralProperties

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- If `f` is a `g`-dual Banach frame for `x` with associated invertible operator `A : X ≃L[𝕜] X`,
then the precomposed functional sequence `i ↦ (f i).comp A.toContinuousLinearMap` is a classical
dual Banach frame for `x`. -/
theorem IsGDualBanachFrameWith.isDualBanachFrame_comp {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X} {A : X ≃L[𝕜] X}
    (h : IsGDualBanachFrameWith ι f x A) :
    IsDualBanachFrame ι (fun i ↦ (f i).comp A.toContinuousLinearMap) x :=
  (isDualBanachFrame_def _ _ _).2
    ⟨h.isAnalysisBessel.comp A.toContinuousLinearMap, h.isSynthesisBessel, fun v ↦ h.tendsto_sum v⟩

/-- If `f` is a `g`-dual Banach frame for `x` with operator `A`, `h` is a dual Banach frame for `x`,
and `α + β = 1`, then the affine combination `i ↦ α • f i + β • (dualMap A).symm (h i)` is again
a `g`-dual Banach frame for `x` with operator `A`. -/
theorem isGDualBanachFrameWith_affine_comb {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f h : ℕ → StrongDual 𝕜 X} {x : ℕ → X} {A : X ≃L[𝕜] X}
    (hf : IsGDualBanachFrameWith ι f x A) (hh : IsDualBanachFrame ι h x)
    {α β : 𝕜} (hαβ : α + β = 1) :
    IsGDualBanachFrameWith ι (fun i ↦ α • f i + β • (dualMap A).symm (h i)) x A := by
  have hh_comp : IsAnalysisBessel ι (fun i ↦ (dualMap A).symm (h i)) := by
    have heq : (fun i ↦ (dualMap A).symm (h i)) = fun i ↦ (h i).comp A.symm.toContinuousLinearMap :=
      funext fun i ↦ by rw [dualMap_symm, dualMap_eq_comp]
    rw [heq]
    exact hh.isAnalysisBessel.comp A.symm.toContinuousLinearMap
  refine (isGDualBanachFrameWith_def _ _ _ _).2
    ⟨(hf.isAnalysisBessel.smul α).add (hh_comp.smul β), hf.isSynthesisBessel, fun v ↦ ?_⟩
  have ht := ((hf.tendsto_sum v).const_smul α).add ((hh.tendsto_sum v).const_smul β)
  have hlim : α • v + β • v = v := by
    rw [← add_smul, hαβ, one_smul]
  rw [hlim] at ht
  refine ht.congr fun n ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [add_smul, mul_smul]

/-- Specialization of `isGDualBanachFrameWith_affine_comb` using the canonical dual frame
`i ↦ S_Λ.symm (x i)` associated with an invertible frame operator `S_Λ : StrongDual 𝕜 X ≃L[𝕜] X`. -/
theorem isGDualBanachFrameWith_canonicalDual_affine_comb {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X} {A : X ≃L[𝕜] X}
    (hf : IsGDualBanachFrameWith ι f x A) (S_Λ : StrongDual 𝕜 X ≃L[𝕜] X)
    (hΛ : IsDualBanachFrame ι (fun i ↦ S_Λ.symm (x i)) x)
    {α β : 𝕜} (hαβ : α + β = 1) :
    IsGDualBanachFrameWith ι (fun i ↦ α • f i + β • (dualMap A).symm (S_Λ.symm (x i))) x A :=
  isGDualBanachFrameWith_affine_comb hf hΛ hαβ

end StructuralProperties

section Equivalence

variable (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Two vector sequences `x, y : ℕ → X` are `𝕜`-**equivalent** if `y i = Θ (x i)` for all `i : ℕ`
for some continuous linear equivalence `Θ : X ≃L[𝕜] X`. -/
def AreEquivSeq (x y : ℕ → X) : Prop :=
  ∃ Θ : X ≃L[𝕜] X, ∀ i : ℕ, y i = Θ (x i)

/-- Definitional unfolding of `AreEquivSeq`. -/
theorem areEquivSeq_def (x y : ℕ → X) :
    AreEquivSeq 𝕜 x y ↔ ∃ Θ : X ≃L[𝕜] X, ∀ i : ℕ, y i = Θ (x i) := Iff.rfl

/-- Simp/grind equivalence for `AreEquivSeq`. -/
@[simp, grind =] theorem areEquivSeq_iff (x y : ℕ → X) :
    AreEquivSeq 𝕜 x y ↔ ∃ Θ : X ≃L[𝕜] X, ∀ i : ℕ, y i = Θ (x i) := Iff.rfl

/-- Two functional sequences `f, g : ℕ → StrongDual 𝕜 X` are `𝕜`-**equivalent** (via an operator on
`X`) if `g i = dualMap R (f i)` for all `i : ℕ` for some `R : X ≃L[𝕜] X`. -/
def AreEquivDualSeq (f g : ℕ → StrongDual 𝕜 X) : Prop :=
  ∃ R : X ≃L[𝕜] X, ∀ i : ℕ, g i = dualMap R (f i)

/-- Definitional unfolding of `AreEquivDualSeq`. -/
theorem areEquivDualSeq_def (f g : ℕ → StrongDual 𝕜 X) :
    AreEquivDualSeq 𝕜 f g ↔ ∃ R : X ≃L[𝕜] X, ∀ i : ℕ, g i = dualMap R (f i) := Iff.rfl

/-- Simp/grind equivalence for `AreEquivDualSeq`. -/
@[simp, grind =] theorem areEquivDualSeq_iff (f g : ℕ → StrongDual 𝕜 X) :
    AreEquivDualSeq 𝕜 f g ↔ ∃ R : X ≃L[𝕜] X, ∀ i : ℕ, g i = dualMap R (f i) := Iff.rfl

end Equivalence

section EquivalenceAndInvariance

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- If `f` is a `g`-dual Banach frame for `x` with operator `A` and `g i = dualMap R (f i)` for
some `R : X ≃L[𝕜] X`, then `g` is a `g`-dual Banach frame for `fun i ↦ R.symm (x i)` with
associated operator `R.trans (A.trans R.symm)` (`R⁻¹ A R`). -/
theorem isGDualBanachFrameWith_of_equiv_dual {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f g : ℕ → StrongDual 𝕜 X} {x : ℕ → X} {A : X ≃L[𝕜] X}
    (hf : IsGDualBanachFrameWith ι f x A) (R : X ≃L[𝕜] X)
    (hg : ∀ i : ℕ, g i = dualMap R (f i)) :
    IsGDualBanachFrameWith ι g (fun i ↦ R.symm (x i)) (R.trans (A.trans R.symm)) := by
  have hg_bessel : IsAnalysisBessel ι g := by
    have heq : g = fun i ↦ (f i).comp R.toContinuousLinearMap :=
      funext fun i ↦ by rw [hg i, dualMap_eq_comp]
    rw [heq]
    exact hf.isAnalysisBessel.comp R.toContinuousLinearMap
  refine (isGDualBanachFrameWith_def _ _ _ _).2
    ⟨hg_bessel, hf.isSynthesisBessel.map R.symm.toContinuousLinearMap, fun v ↦ ?_⟩
  have ht := (R.symm.continuous.tendsto (R v)).comp (hf.tendsto_sum (R v))
  rw [R.symm_apply_apply] at ht
  refine ht.congr fun n ↦ ?_
  rw [Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hg i, dualMap_apply]
  simp

/-- If `f` is a `g`-dual Banach frame for `x` and `g` is equivalent to `f` via `AreEquivDualSeq`,
then there exists a sequence `y : ℕ → X` equivalent to `x` (`AreEquivSeq 𝕜 x y`) such that `g` is
a `g`-dual Banach frame for `y`. -/
theorem exists_equiv_gDualBanachFrame_of_equiv_dual {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f g : ℕ → StrongDual 𝕜 X} {x : ℕ → X}
    (hf : IsGDualBanachFrame ι f x) (hg : AreEquivDualSeq 𝕜 f g) :
    ∃ y : ℕ → X, AreEquivSeq 𝕜 x y ∧ IsGDualBanachFrame ι g y := by
  rw [isGDualBanachFrame_def] at hf
  obtain ⟨A, hA⟩ := hf
  obtain ⟨R, hR⟩ := hg
  refine ⟨fun i ↦ R.symm (x i), ⟨R.symm, fun _ ↦ rfl⟩,
    (isGDualBanachFrameWith_of_equiv_dual hA R hR).isGDualBanachFrame⟩

/-- Transforming `(f, x)` by an invertible operator `ψ : X ≃L[𝕜] X` maps a `g`-dual Banach frame
with operator `A` to a `g`-dual Banach frame for `(fun i ↦ dualMap ψ (f i), fun i ↦ ψ (x i))` with
conjugated operator `ψ.symm.trans (A.trans ψ.symm)`. -/
theorem isGDualBanachFrameWith_map {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X} {A : X ≃L[𝕜] X}
    (hf : IsGDualBanachFrameWith ι f x A) (ψ : X ≃L[𝕜] X) :
    IsGDualBanachFrameWith ι (fun i ↦ dualMap ψ (f i)) (fun i ↦ ψ (x i))
      (ψ.symm.trans (A.trans ψ.symm)) := by
  have hg_bessel : IsAnalysisBessel ι (fun i ↦ dualMap ψ (f i)) := by
    have heq : (fun i ↦ dualMap ψ (f i)) = fun i ↦ (f i).comp ψ.toContinuousLinearMap :=
      funext fun i ↦ dualMap_eq_comp ψ (f i)
    rw [heq]
    exact hf.isAnalysisBessel.comp ψ.toContinuousLinearMap
  refine (isGDualBanachFrameWith_def _ _ _ _).2
    ⟨hg_bessel, hf.isSynthesisBessel.map ψ.toContinuousLinearMap, fun v ↦ ?_⟩
  have ht := (ψ.continuous.tendsto (ψ.symm v)).comp (hf.tendsto_sum (ψ.symm v))
  rw [ψ.apply_symm_apply] at ht
  refine ht.congr fun n ↦ ?_
  rw [Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, dualMap_apply]
  simp

/-- Exact operator-level characterization of `g`-duality under a similarity transformation
`ψ : X ≃L[𝕜] X`. -/
theorem isGDualBanachFrameWith_map_iff {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) (ψ A : X ≃L[𝕜] X) :
    IsGDualBanachFrameWith ι (fun i ↦ dualMap ψ (f i)) (fun i ↦ ψ (x i)) A ↔
      IsGDualBanachFrameWith ι f x (ψ.trans (A.trans ψ)) := by
  constructor
  · intro h
    have h1 := isGDualBanachFrameWith_map h ψ.symm
    have hf_eq : (fun i ↦ dualMap ψ.symm (dualMap ψ (f i))) = f :=
      funext fun i ↦ by ext v; simp
    have hx_eq : (fun i ↦ ψ.symm (ψ (x i))) = x :=
      funext fun i ↦ ψ.symm_apply_apply (x i)
    have hA_eq : ψ.symm.symm.trans (A.trans ψ.symm.symm) = ψ.trans (A.trans ψ) := by
      ext v; simp
    rwa [hf_eq, hx_eq, hA_eq] at h1
  · intro h
    have h1 := isGDualBanachFrameWith_map h ψ
    have hA_eq : ψ.symm.trans ((ψ.trans (A.trans ψ)).trans ψ.symm) = A := by
      ext v; simp
    rwa [hA_eq] at h1

/-- Invariance of `g`-duality under a continuous linear equivalence `ψ : X ≃L[𝕜] X`: `f` is a
`g`-dual Banach frame for `x` if and only if `fun i ↦ dualMap ψ (f i)` is a `g`-dual Banach frame
for `fun i ↦ ψ (x i)`. -/
theorem isGDualBanachFrame_map_iff {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) (ψ : X ≃L[𝕜] X) :
    IsGDualBanachFrame ι f x ↔
      IsGDualBanachFrame ι (fun i ↦ dualMap ψ (f i)) (fun i ↦ ψ (x i)) := by
  rw [isGDualBanachFrame_def, isGDualBanachFrame_def]
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨_, isGDualBanachFrameWith_map hA ψ⟩, fun ⟨A, hA⟩ ↦ ?_⟩
  exact ⟨ψ.trans (A.trans ψ), (isGDualBanachFrameWith_map_iff f x ψ A).1 hA⟩

/-- If `f` is a `g`-dual Banach frame for `x` with operator `A` and for `y` with operator `B`, and
`A.symm + B.symm` is invertible, then `f` is a `g`-dual Banach frame for `fun i ↦ x i + y i`
with associated operator `(toContinuousLinearEquivOfIsUnit hT).symm`. -/
theorem isGDualBanachFrameWith_add {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x y : ℕ → X} {A B : X ≃L[𝕜] X}
    (hx : IsGDualBanachFrameWith ι f x A) (hy : IsGDualBanachFrameWith ι f y B)
    (hT : IsUnit (A.symm.toContinuousLinearMap + B.symm.toContinuousLinearMap)) :
    IsGDualBanachFrameWith ι f (fun i ↦ x i + y i) (toContinuousLinearEquivOfIsUnit hT).symm := by
  let T : X ≃L[𝕜] X := (toContinuousLinearEquivOfIsUnit hT).symm
  refine (isGDualBanachFrameWith_def _ _ _ _).2
    ⟨hx.isAnalysisBessel, hx.isSynthesisBessel.add hy.isSynthesisBessel, fun v ↦ ?_⟩
  have ht := (hx.tendsto_sum_symm (T v)).add (hy.tendsto_sum_symm (T v))
  have hlim : A.symm (T v) + B.symm (T v) = v := by
    have h1 := apply_toContinuousLinearEquivOfIsUnit_symm hT v
    simpa only [add_apply, ContinuousLinearEquiv.coe_coe] using h1
  rw [hlim] at ht
  refine ht.congr fun n ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ (smul_add _ _ _).symm

/-- If `f` is a `g`-dual Banach frame for `x` with operator `A` and for `y` with operator `B`, and
`A.symm + B.symm` is invertible, then `f` is a `g`-dual Banach frame for `fun i ↦ x i + y i`. -/
theorem isGDualBanachFrame_add {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x y : ℕ → X} {A B : X ≃L[𝕜] X}
    (hx : IsGDualBanachFrameWith ι f x A) (hy : IsGDualBanachFrameWith ι f y B)
    (hT : IsUnit (A.symm.toContinuousLinearMap + B.symm.toContinuousLinearMap)) :
    IsGDualBanachFrame ι f (fun i ↦ x i + y i) :=
  (isGDualBanachFrameWith_add hx hy hT).isGDualBanachFrame

end EquivalenceAndInvariance

end Papers.arxiv_2609_28803
