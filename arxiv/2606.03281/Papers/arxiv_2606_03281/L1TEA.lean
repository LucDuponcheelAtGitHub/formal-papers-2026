module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Linear maps in
   $\mathcal{L}(\ell_{\MakeLowercase{p}},\mathcal{Y}) $ preserving parallel and TEA pairs",
   arXiv:2606.03281, https://arxiv.org/abs/2606.03281. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03281.L1ToLInfty2

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# TEA Pair Preservers from $\ell_1^n$ and $\ell_1(J)$ (`arXiv:2606.03281v1`, Sec. 3)

This module formalizes the final part of Section 3 of Arpita Mal, *Linear
maps in $\mathcal{L}(\ell_p, \mathcal{Y})$ preserving parallel and TEA pairs*
(`arXiv:2606.03281v1`): the norm-attaining product-nonzero lemma, the
characterizations of nonzero TEA pair preservers into strictly convex targets and complex
$\ell_\infty^m$, the real $\ell_1^2 \to \ell_\infty^m$
characterization with signed-row-permutation correction and counterexample, and
the real $\ell_1^2 \to \mathcal{Y}$ strictly convex classification.

## Main declarations

* `Papers.arxiv_2606_03281.l1Two_to_lInftyFin_mul_ne_zero_of_norm_attain`: norm-attainment
  forces nonvanishing entry product `t_{r,0} * t_{r,1} ≠ 0`.
* `Papers.arxiv_2606_03281.piLpFin_to_strictConvex_preservesTEAPairs_iff`,
  `Papers.arxiv_2606_03281.piLpFin_complex_to_lInftyFin_preservesTEAPairs_iff`: singleton
  basis support characterization of nonzero TEA pair preservers on `ℓ₁^n`.
* `Papers.arxiv_2606_03281.lpOne_to_strictConvex_preservesTEAPairs_iff`,
  `Papers.arxiv_2606_03281.lpOne_complex_to_lInftyFin_preservesTEAPairs_iff`: extension to
  arbitrary index sets `ℓ₁(ι)`.
* `Papers.arxiv_2606_03281.l1Two_real_to_lInftyFin_preservesTEAPairs_iff`: repaired real
  `ℓ₁² → ℓ_∞^m` TEA pair preserver characterization allowing row sign flips.
* `Papers.arxiv_2606_03281.exists_counterexample_thTear_sign_flip`: explicit `2 × 2` real
  rank-2 TEA pair preserver showing row sign flips are necessary in `\label{th-tear}`.
* `Papers.arxiv_2606_03281.l1Two_real_to_strictConvex_preservesTEAPairs_iff`: coordinate
  functional characterization of nonzero TEA pair preservers `ℓ₁² → Y`.

## Source correspondence

- `\label{lem-tea}`: `l1Two_to_lInftyFin_mul_ne_zero_of_norm_attain`.
- `\label{th-tea}`: `piLpFin_to_strictConvex_preservesTEAPairs_iff`,
  `piLpFin_complex_to_lInftyFin_preservesTEAPairs_iff`.
- `\label{cor-teainf}`: `lpOne_to_strictConvex_preservesTEAPairs_iff`,
  `lpOne_complex_to_lInftyFin_preservesTEAPairs_iff`.
- `\label{th-tear}`: `l1Two_real_to_lInftyFin_preservesTEAPairs_iff`,
  `exists_counterexample_thTear_sign_flip`.
- `\label{th-ltea}`: `l1Two_real_to_strictConvex_preservesTEAPairs_iff`.

## Formalization Notes

`\label{th-tear}` (`TEA_preserver-v4.tex:1329–1343`) and Table 2 (`TEA_preserver-v4.tex:171–177`)
omit row sign flips (`±1`) in "upto permutation of rows"; the repaired theorem and explicit
`2 × 2` counterexample are formalized below.
-/

public section

namespace Papers.arxiv_2606_03281

open Filter NormedSpace Set Topology
open scoped ENNReal

/-! ### Private two-coordinate norm and rank-one helpers -/

section PrivateHelpers

private lemma complex_norm_sq_phase_apply {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ)) (φ : Fin m → ℝ)
    (h0 : ∀ i, T (PiLp.single 1 0 (1 : ℂ)) i = (‖T (PiLp.single 1 0 (1 : ℂ)) i‖ : ℂ))
    (hφ : ∀ i, T (PiLp.single 1 1 (1 : ℂ)) i =
      (‖T (PiLp.single 1 1 (1 : ℂ)) i‖ : ℂ) * rclikePhase ℂ (φ i))
    (a b θ : ℝ) (r : Fin m) :
    ‖T (WithLp.toLp 1 ![(a : ℂ), (b : ℂ) * rclikePhase ℂ θ]) r‖ ^ 2 =
      a ^ 2 * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 +
        2 * a * b * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ *
          Real.cos (θ + φ r) +
        b ^ 2 * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 := by
  let x : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 1 ![(a : ℂ), (b : ℂ) * rclikePhase ℂ θ]
  have hTx : T x r =
      ((a * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ : ℝ) : ℂ) +
        ((b * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ : ℝ) : ℂ) *
          Complex.exp (((θ + φ r : ℝ) : ℂ) * Complex.I) := by
    rw [piLp_clm_apply_eq_sum 1 T x, Fin.sum_univ_two]
    have hx0 : x 0 = (a : ℂ) := rfl
    have hx1 : x 1 = (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      change (b : ℂ) * rclikePhase ℂ θ = _; rw [rclikePhase_complex]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    conv_lhs => rw [hx0, hx1, h0 r, hφ r, rclikePhase_complex]
    calc
      (a : ℂ) * (‖T (PiLp.single 1 0 (1 : ℂ)) r‖ : ℂ) +
          (b : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
            ((‖T (PiLp.single 1 1 (1 : ℂ)) r‖ : ℂ) * Complex.exp ((φ r : ℂ) * Complex.I))
        = ((a * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ : ℝ) : ℂ) +
            ((b * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ : ℝ) : ℂ) *
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((φ r : ℂ) * Complex.I)) := by
          push_cast; ring
      _ = ((a * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ : ℝ) : ℂ) +
            ((b * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ : ℝ) : ℂ) *
              Complex.exp (((θ + φ r : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have hre_im : (T x r).re =
      a * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ +
        b * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ * Real.cos (θ + φ r) ∧
      (T x r).im = b * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ * Real.sin (θ + φ r) := by
    rw [hTx, Complex.exp_mul_I, ← Complex.ofReal_cos (θ + φ r), ← Complex.ofReal_sin (θ + φ r)]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre_im.1, hre_im.2]
  have htrig := Real.cos_sq_add_sin_sq (θ + φ r)
  calc
    (a * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ +
        b * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ * Real.cos (θ + φ r)) *
      (a * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ +
        b * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ * Real.cos (θ + φ r)) +
      (b * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ * Real.sin (θ + φ r)) *
      (b * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ * Real.sin (θ + φ r))
        = a ^ 2 * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 +
            2 * a * b * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ *
              Real.cos (θ + φ r) +
            b ^ 2 * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 *
              (Real.cos (θ + φ r) ^ 2 + Real.sin (θ + φ r) ^ 2) := by ring
    _ = a ^ 2 * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 +
          2 * a * b * ‖T (PiLp.single 1 0 (1 : ℂ)) r‖ * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ *
            Real.cos (θ + φ r) +
          b ^ 2 * ‖T (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 := by rw [htrig, mul_one]

private lemma piLpFin_singleton_of_rank_le_one_preservesTEAPairs
    {𝕜 Y : Type*} [RCLike 𝕜] {n : ℕ} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y} (hT0 : T ≠ 0) (hT : PreservesTEAPairs T)
    (hrank : T.toLinearMap.rank ≤ 1) :
    ∃ j₀ : Fin n, T (PiLp.single 1 j₀ (1 : 𝕜)) ≠ 0 ∧
      ∀ j : Fin n, j ≠ j₀ → T (PiLp.single 1 j (1 : 𝕜)) = 0 := by
  obtain ⟨f, z, hTf⟩ := rank_le_one_iff_exists_strongDual_smul.mp hrank
  have hz : z ≠ 0 := fun h0 ↦ hT0 (by ext x; rw [hTf x, h0, smul_zero]; rfl)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, T (PiLp.single 1 j₀ (1 : 𝕜)) ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hT0; ext x
    rw [piLp_clm_apply_eq_sum 1 T x]
    simp [hnone]
  have hfj0 : f (PiLp.single 1 j₀ (1 : 𝕜)) ≠ 0 := fun h0 ↦ by
    apply hj₀; rw [hTf, h0, zero_smul]
  refine ⟨j₀, hj₀, fun j hjj0 ↦ ?_⟩
  let a : 𝕜 := f (PiLp.single 1 j (1 : 𝕜)) / f (PiLp.single 1 j₀ (1 : 𝕜))
  have hTej : T (PiLp.single 1 j (1 : 𝕜)) = a • T (PiLp.single 1 j₀ (1 : 𝕜)) := by
    rw [hTf, hTf, smul_smul, div_mul_cancel₀ _ hfj0]
  by_contra hne
  have ha : a ≠ 0 := fun ha0 ↦ by apply hne; rw [hTej, ha0, zero_smul]
  let e₀ : PiLp 1 (fun _ : Fin n ↦ 𝕜) := PiLp.single 1 j₀ (1 : 𝕜)
  let e₁ : PiLp 1 (fun _ : Fin n ↦ 𝕜) := PiLp.single 1 j (1 : 𝕜)
  let x : PiLp 1 (fun _ : Fin n ↦ 𝕜) := a • e₀ - e₁
  have hTx : T x = 0 := by dsimp [x]; rw [map_sub, map_smul, hTej, sub_self]
  let w : PiLp 1 (fun _ : Fin n ↦ 𝕜) := ((1 / 2 : ℝ) : 𝕜) • (a • e₀)
  let u := x + w
  let v := x - w
  have huv : IsTEAPair u v := by
    rw [PiLp.isTEAPair_one_iff]; intro k
    by_cases hk0 : k = j₀
    · subst hk0
      have he0k : (e₀ : PiLp 1 (fun _ : Fin n ↦ 𝕜)) k = 1 := by simp [e₀]
      have he1k : (e₁ : PiLp 1 (fun _ : Fin n ↦ 𝕜)) k = 0 := by simp [e₁, hjj0.symm]
      have hu : u k = ((3 / 2 : ℝ) : 𝕜) * a := by
        simp only [u, x, w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          he0k, he1k, mul_one, sub_zero]
        push_cast; ring
      have hv : v k = ((1 / 2 : ℝ) : 𝕜) * a := by
        simp only [v, x, w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0k, he1k,
          mul_one, sub_zero]
        push_cast; ring
      change IsTEAPair (u k) (v k)
      rw [hu, hv, isTEAPair_def, ← add_mul,
        show ((3 / 2 : ℝ) : 𝕜) + ((1 / 2 : ℝ) : 𝕜) = ((2 : ℝ) : 𝕜) by push_cast; ring,
        norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal]
      norm_num; ring
    · by_cases hk1 : k = j
      · subst hk1
        have he0k : (e₀ : PiLp 1 (fun _ : Fin n ↦ 𝕜)) k = 0 := by simp [e₀, hjj0]
        have he1k : (e₁ : PiLp 1 (fun _ : Fin n ↦ 𝕜)) k = 1 := by simp [e₁]
        have hu : u k = -1 := by
          simp only [u, x, w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            he0k, he1k, mul_zero, zero_sub, add_zero]
        have hv : v k = -1 := by
          simp only [v, x, w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0k, he1k,
            mul_zero, zero_sub, sub_zero]
        rw [hu, hv]; simp
      · have hu : u k = 0 := by simp [u, x, w, e₀, e₁, hk0, hk1]
        have hv : v k = 0 := by simp [v, x, w, e₀, e₁, hk0, hk1]
        rw [hu, hv]; simp
  have hTuv := preservesTEAPairs_def.mp hT u v huv
  rw [show T u = T w by simp [u, map_add, hTx],
    show T v = -T w by simp [v, map_sub, hTx]] at hTuv
  have hTw0 : T w = 0 := norm_eq_zero.mp (norm_eq_zero_of_isTEAPair_neg hTuv)
  have h1 : (((1 / 2 : ℝ) : 𝕜) * a) • T e₀ = 0 := by
    simpa [w, map_smul, smul_smul] using hTw0
  exact absurd ((smul_eq_zero.mp h1).resolve_right hj₀)
    (mul_ne_zero (RCLike.ofReal_ne_zero.mpr (by norm_num)) ha)

private lemma exists_fin_support_restrict_two_isometry {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {j₁ j₂ : Fin n} (h₁₂ : j₁ ≠ j₂) :
    ∃ P : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →ₗᵢ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜),
      P (PiLp.single 1 0 (1 : 𝕜)) = PiLp.single 1 j₁ (1 : 𝕜) ∧
      P (PiLp.single 1 1 (1 : 𝕜)) = PiLp.single 1 j₂ (1 : 𝕜) := by
  let f : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜) :=
    { toFun := fun x ↦ x 0 • PiLp.single 1 j₁ (1 : 𝕜) + x 1 • PiLp.single 1 j₂ (1 : 𝕜)
      map_add' := fun x y ↦ by ext i; simp [add_smul, add_assoc, add_left_comm]
      map_smul' := fun c x ↦ by ext i; simp [smul_add, smul_smul] }
  refine ⟨
    { toLinearMap := f
      norm_map' := fun x ↦ by
        rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        have hf_j1 : ‖f x j₁‖ = ‖x 0‖ := by
          simp only [f, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          rw [PiLp.single_eq_same, PiLp.single_eq_of_ne 1 h₁₂, mul_one, mul_zero, add_zero]
        have hf_j2 : ‖f x j₂‖ = ‖x 1‖ := by
          simp only [f, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          rw [PiLp.single_eq_of_ne 1 h₁₂.symm, PiLp.single_eq_same, mul_zero, zero_add, mul_one]
        have hf_out : ∀ i : Fin n, i ∉ ({j₁, j₂} : Finset (Fin n)) → ‖f x i‖ = 0 := fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp only [f, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          rw [PiLp.single_eq_of_ne 1 hi.1, PiLp.single_eq_of_ne 1 hi.2,
            mul_zero, mul_zero, add_zero, norm_zero]
        rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin n)))
          fun i _ hi ↦ hf_out i hi,
          Finset.sum_pair h₁₂, hf_j1, hf_j2] }, ?_, ?_⟩
  · ext i; simp [f]
  · ext i; simp [f]

private lemma exists_sin_add_ne_zero {m : ℕ} (φ : Fin m → ℝ) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ r : Fin m, Real.sin (θ + φ r) ≠ 0 := by
  classical
  have hsub : ∀ r : Fin m,
      ({θ : ℝ | θ ∈ Set.Ico (0 : ℝ) 1 ∧ Real.sin (θ + φ r) = 0}).Subsingleton :=
    fun r θ₁ h₁ θ₂ h₂ ↦ by
      rcases Real.sin_eq_zero_iff.mp h₁.2 with ⟨k₁, hk₁⟩
      rcases Real.sin_eq_zero_iff.mp h₂.2 with ⟨k₂, hk₂⟩
      have hdiff : ((k₁ - k₂ : ℤ) : ℝ) * Real.pi = θ₁ - θ₂ := by push_cast; linarith
      have habs : |((k₁ - k₂ : ℤ) : ℝ) * Real.pi| < 1 := by
        rw [hdiff, abs_lt]; constructor <;> linarith [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2]
      have hk_zero : k₁ - k₂ = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
        have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
        rw [abs_mul, abs_of_pos Real.pi_pos] at habs
        nlinarith [Real.pi_pos]
      have hk_eq : k₁ = k₂ := sub_eq_zero.mp hk_zero
      rw [hk_eq] at hk₁; linarith
  have hfin : (⋃ r : Fin m, {θ : ℝ | θ ∈ Set.Ico (0 : ℝ) 1 ∧ Real.sin (θ + φ r) = 0}).Finite :=
    Set.finite_iUnion fun r ↦ (hsub r).finite
  have hinf : (Set.Ico (0 : ℝ) 1).Infinite := Set.Ico_infinite (by norm_num)
  obtain ⟨θ, hθ_mem, hθ_not⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨θ, hθ_mem, fun r hr ↦ hθ_not (Set.mem_iUnion.mpr ⟨r, hθ_mem, hr⟩)⟩

end PrivateHelpers

/-! ### Lemma `lem-tea`: norm attainment forces `t_{r,0} * t_{r,1} ≠ 0` -/

section LemTea

private lemma l1Two_to_lInftyFin_attain_col0_contra {m : ℕ} [NeZero m]
    (T' : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (hk0 : 0 < ‖T' (PiLp.single 1 0 (1 : ℂ))‖) (hk1 : 0 < ‖T' (PiLp.single 1 1 (1 : ℂ))‖)
    (φ : Fin m → ℝ) (hT' : PreservesParallelPairs ℂ T')
    (h0 : ∀ i, T' (PiLp.single 1 0 (1 : ℂ)) i = (‖T' (PiLp.single 1 0 (1 : ℂ)) i‖ : ℂ))
    (hφ : ∀ i, T' (PiLp.single 1 1 (1 : ℂ)) i =
      (‖T' (PiLp.single 1 1 (1 : ℂ)) i‖ : ℂ) * rclikePhase ℂ (φ i))
    (h_inter : (coordC11 T' ∩ coordC21 T').Nonempty) {α : ℝ} (hα : 0 < α) {β : ℂ} (hβ : β ≠ 0)
    (h_ne_22 : ∀ i ∈ coordC22 T',
      ‖β‖ ^ 2 ≠ ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * α ^ 2 /
        (‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 - ‖T' (PiLp.single 1 1 (1 : ℂ)) i‖ ^ 2))
    {θ : ℝ} (hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi)) {j r : Fin m}
    (hj_max : Real.cos (θ + φ j) = maxCosInter T' φ θ h_inter)
    (h_le_r : α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 +
        2 * α * ‖β‖ * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ *
          Real.cos (θ + φ j) +
        ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 ≤
      α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 +
        2 * α * ‖β‖ * ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ * ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ *
          Real.cos (θ + φ r) +
        ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2)
    (hr0' : ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ = 0) : False := by
  have ⟨hpart1, hpart2⟩ := (l1Two_to_lInftyFin_complex_preservesParallelPairs_iff
    T' hk0 hk1 h0 φ hφ).mp hT'
  have hr12 : r ∈ coordC12 T' := (mem_coordC12 T').mpr (by rw [hr0']; exact hk0)
  have hα_r0 : alphaCoeff T' r = 0 := by rw [alphaCoeff_def, hr0', zero_mul, zero_div]
  have hcos_nonneg_case : 0 ≤ Real.cos (θ + φ j) → False := fun hcos ↦ by
    have hle_j : α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 +
        ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 ≤
        ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 := by
      have hcross : 0 ≤ 2 * α * ‖β‖ * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ *
          ‖T' (PiLp.single 1 1 (1 : ℂ))‖ * Real.cos (θ + φ j) := by positivity
      rw [hr0'] at h_le_r; simp only [sq, zero_mul, mul_zero, zero_add] at h_le_r ⊢; linarith
    have h1 : ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 ≤ ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ r) 2
    have hβ2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hβ)
    have hα2 : 0 < α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 := by positivity
    nlinarith
  rcases mem_coordC21_or_mem_coordC22 T' r with hr21 | hr22
  · have hne : ((coordC11 T' ∩ coordC22 T') ∪ (coordC12 T' ∩ coordC21 T')).Nonempty :=
      ⟨r, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hr12, hr21⟩)⟩
    have hcos_le : alphaCoeff T' r * Real.cos (θ + φ r) ≤
        (coordC11 T' ∪ coordC21 T').sup' (coordC11_union_coordC21_nonempty T')
          (fun s ↦ alphaCoeff T' s * Real.cos (θ + φ s)) :=
      Finset.le_sup' (fun s ↦ alphaCoeff T' s * Real.cos (θ + φ s))
        (Finset.mem_union_right (coordC11 T') hr21)
    have hcos_le' := hcos_le.trans ((hpart1 hne).2.choose_spec θ hθ_mem)
    rw [hα_r0, zero_mul, ← hj_max] at hcos_le'
    exact hcos_nonneg_case hcos_le'
  · by_cases hrB : r ∈ coordBTheta T' φ θ h_inter
    · have hr1222 := Finset.mem_inter.mpr ⟨hr12, hr22⟩
      have hdisc := ((hpart2 ⟨r, hr1222⟩).choose_spec θ hθ_mem).resolve_left
        (fun hB0 ↦ absurd (hB0 ▸ hrB) (Finset.notMem_empty r)) r hrB
      have hβ_eq : betaCoeff T' φ θ h_inter r =
          ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ *
            Real.cos (θ + φ j) := by
        rw [betaCoeff_def, hj_max, hr0', zero_mul, zero_mul, sub_zero]
      have hζ_eq : zetaCoeff T' r = -‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 := by
        rw [zetaCoeff_def, hr0', zero_pow (by norm_num), zero_sub]
      have hη_eq : etaCoeff T' r =
          ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 - ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 := by
        rw [etaCoeff_def]
      rw [hβ_eq, hζ_eq, hη_eq] at hdisc
      have hk02 : 0 < ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 := sq_pos_iff.mpr hk0.ne'
      have hcos2 : ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 * Real.cos (θ + φ j) ^ 2 ≤
          ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 - ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 := by
        nlinarith
      have hr_le : ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 ≤
          ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 * (1 - Real.cos (θ + φ j) ^ 2) := by linarith
      have hsq_sum : (α * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ +
          ‖β‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ * Real.cos (θ + φ j)) ^ 2 ≤ 0 := by
        rw [hr0'] at h_le_r
        nlinarith [sq_nonneg ‖β‖]
      have hlin : α * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ +
          ‖β‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ * Real.cos (θ + φ j) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hsq_sum (sq_nonneg _))
      have hr_eq : ‖β‖ ^ 2 * (‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 -
          ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2) =
          ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * α ^ 2 := by
        have hc : ‖β‖ ^ 2 * (‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 *
            Real.cos (θ + φ j) ^ 2) = ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * α ^ 2 := by
          linear_combination (α * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ -
            ‖β‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ * Real.cos (θ + φ j)) * (-hlin)
        have hup : ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 ≤
            ‖β‖ ^ 2 * (‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 * (1 - Real.cos (θ + φ j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hr_le (sq_nonneg _)
        have hdn : α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 +
            2 * α * ‖β‖ * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ *
              Real.cos (θ + φ j) +
            ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 =
            ‖β‖ ^ 2 * (‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 * (1 - Real.cos (θ + φ j) ^ 2)) := by
          linear_combination (α * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ +
            ‖β‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ * Real.cos (θ + φ j)) * hlin
        rw [hr0'] at h_le_r
        linarith
      have hpos_den : ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 -
          ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2 ≠ 0 :=
        (sub_pos.mpr (pow_lt_pow_left₀ ((mem_coordC22 T').mp hr22)
          (norm_nonneg _) (by norm_num))).ne'
      exact h_ne_22 r hr22 (eq_div_of_mul_eq hpos_den hr_eq)
    · rw [mem_coordBTheta] at hrB; push Not at hrB
      have hcos_le := hrB (Finset.mem_inter.mpr ⟨hr12, hr22⟩)
      rw [hα_r0, zero_mul, ← hj_max] at hcos_le
      exact hcos_nonneg_case hcos_le

private lemma l1Two_to_lInftyFin_attain_col1_contra {m : ℕ} [NeZero m]
    (T' : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (hk0 : 0 < ‖T' (PiLp.single 1 0 (1 : ℂ))‖) (hk1 : 0 < ‖T' (PiLp.single 1 1 (1 : ℂ))‖)
    (φ : Fin m → ℝ) (hT' : PreservesParallelPairs ℂ T')
    (h0 : ∀ i, T' (PiLp.single 1 0 (1 : ℂ)) i = (‖T' (PiLp.single 1 0 (1 : ℂ)) i‖ : ℂ))
    (hφ : ∀ i, T' (PiLp.single 1 1 (1 : ℂ)) i =
      (‖T' (PiLp.single 1 1 (1 : ℂ)) i‖ : ℂ) * rclikePhase ℂ (φ i))
    (h_inter : (coordC11 T' ∩ coordC21 T').Nonempty) {α : ℝ} (hα : 0 < α) {β : ℂ} (hβ : β ≠ 0)
    (h_ne_12 : ∀ j ∈ coordC12 T',
      ‖β‖ ^ 2 ≠ α ^ 2 *
        (‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 - ‖T' (PiLp.single 1 0 (1 : ℂ)) j‖ ^ 2) /
          ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi)) {j r : Fin m}
    (hj_max : Real.cos (θ + φ j) = maxCosInter T' φ θ h_inter)
    (h_le_r : α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 +
        2 * α * ‖β‖ * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ *
          Real.cos (θ + φ j) +
        ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 ≤
      α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 +
        2 * α * ‖β‖ * ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ * ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ *
          Real.cos (θ + φ r) +
        ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ ^ 2)
    (hr1' : ‖T' (PiLp.single 1 1 (1 : ℂ)) r‖ = 0) : False := by
  have ⟨hpart1, hpart2⟩ := (l1Two_to_lInftyFin_complex_preservesParallelPairs_iff
    T' hk0 hk1 h0 φ hφ).mp hT'
  have hr22 : r ∈ coordC22 T' := (mem_coordC22 T').mpr (by rw [hr1']; exact hk1)
  have hα_r0 : alphaCoeff T' r = 0 := by rw [alphaCoeff_def, hr1', mul_zero, zero_div]
  have hcos_nonneg_case : 0 ≤ Real.cos (θ + φ j) → False := fun hcos ↦ by
    have hle_j : α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 +
        ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 ≤
        α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 := by
      have hcross : 0 ≤ 2 * α * ‖β‖ * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ *
          ‖T' (PiLp.single 1 1 (1 : ℂ))‖ * Real.cos (θ + φ j) := by positivity
      rw [hr1'] at h_le_r; simp only [sq, mul_zero, zero_mul, add_zero] at h_le_r ⊢; linarith
    have h0' : ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 ≤ ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ r) 2
    have hα2 := sq_pos_iff.mpr hα.ne'
    have hβ2 : 0 < ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 := by positivity
    nlinarith
  rcases mem_coordC11_or_mem_coordC12 T' r with hr11 | hr12
  · have hne : ((coordC11 T' ∩ coordC22 T') ∪ (coordC12 T' ∩ coordC21 T')).Nonempty :=
      ⟨r, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hr11, hr22⟩)⟩
    have hcos_le : alphaCoeff T' r * Real.cos (θ + φ r) ≤
        (coordC11 T' ∪ coordC21 T').sup' (coordC11_union_coordC21_nonempty T')
          (fun s ↦ alphaCoeff T' s * Real.cos (θ + φ s)) :=
      Finset.le_sup' (fun s ↦ alphaCoeff T' s * Real.cos (θ + φ s))
        (Finset.mem_union_left (coordC21 T') hr11)
    have hcos_le' := hcos_le.trans ((hpart1 hne).2.choose_spec θ hθ_mem)
    rw [hα_r0, zero_mul, ← hj_max] at hcos_le'
    exact hcos_nonneg_case hcos_le'
  · by_cases hrB : r ∈ coordBTheta T' φ θ h_inter
    · have hr1222 := Finset.mem_inter.mpr ⟨hr12, hr22⟩
      have hdisc := ((hpart2 ⟨r, hr1222⟩).choose_spec θ hθ_mem).resolve_left
        (fun hB0 ↦ absurd (hB0 ▸ hrB) (Finset.notMem_empty r)) r hrB
      have hβ_eq : betaCoeff T' φ θ h_inter r =
          ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ *
            Real.cos (θ + φ j) := by
        rw [betaCoeff_def, hj_max, hr1', mul_zero, zero_mul, sub_zero]
      have hζ_eq : zetaCoeff T' r =
          ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 - ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 := by
        rw [zetaCoeff_def]
      have hη_eq : etaCoeff T' r = -‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 := by
        rw [etaCoeff_def, hr1', zero_pow (by norm_num), zero_sub]
      rw [hβ_eq, hζ_eq, hη_eq] at hdisc
      have hk12 : 0 < ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 := sq_pos_iff.mpr hk1.ne'
      have hcos2 : ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * Real.cos (θ + φ j) ^ 2 ≤
          ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 - ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 := by
        nlinarith
      have hr_le : ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 ≤
          ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * (1 - Real.cos (θ + φ j) ^ 2) := by linarith
      have hsq_sum : (α * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * Real.cos (θ + φ j) +
          ‖β‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖) ^ 2 ≤ 0 := by
        rw [hr1'] at h_le_r
        nlinarith [sq_nonneg α]
      have hlin : α * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * Real.cos (θ + φ j) +
          ‖β‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hsq_sum (sq_nonneg _))
      have hr_eq : ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 =
          α ^ 2 * (‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 -
            ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2) := by
        have hc : α ^ 2 * (‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * Real.cos (θ + φ j) ^ 2) =
            ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 := by
          linear_combination (α * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * Real.cos (θ + φ j) -
            ‖β‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖) * hlin
        have hup : α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ)) r‖ ^ 2 ≤
            α ^ 2 * (‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * (1 - Real.cos (θ + φ j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hr_le (sq_nonneg _)
        have hdn : α ^ 2 * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 +
            2 * α * ‖β‖ * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ *
              Real.cos (θ + φ j) +
            ‖β‖ ^ 2 * ‖T' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 =
            α ^ 2 * (‖T' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * (1 - Real.cos (θ + φ j) ^ 2)) := by
          linear_combination (α * ‖T' (PiLp.single 1 0 (1 : ℂ))‖ * Real.cos (θ + φ j) +
            ‖β‖ * ‖T' (PiLp.single 1 1 (1 : ℂ))‖) * hlin
        rw [hr1'] at h_le_r
        linarith
      exact h_ne_12 r hr12 (eq_div_of_mul_eq hk12.ne' hr_eq)
    · rw [mem_coordBTheta] at hrB; push Not at hrB
      have hcos_le := hrB (Finset.mem_inter.mpr ⟨hr12, hr22⟩)
      rw [hα_r0, zero_mul, ← hj_max] at hcos_le
      exact hcos_nonneg_case hcos_le

/-- **Norm attainment nonvanishing**: over `ℂ`, if `T : ℓ₁² →L[ℂ] ℓ_∞^m`
preserves parallel pairs, has `rank T = 2`, and `T (α, β)` attains its norm at coordinate `r`
(for `α > 0`, `β ≠ 0` avoiding the two finite parameter families), then `t_{r,0} * t_{r,1} ≠ 0`.
Note that nonemptiness of `coordC T` is not required because every `r ∉ coordC T` lies in
`C₁₁ ∩ C₂₁`, where both column norms are positive (`rank T = 2`). -/
theorem l1Two_to_lInftyFin_mul_ne_zero_of_norm_attain {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (hT : PreservesParallelPairs ℂ T) (hrank : T.toLinearMap.rank = 2)
    {α : ℝ} (hα : 0 < α) {β : ℂ} (hβ : β ≠ 0)
    (h_ne_22 : ∀ i ∈ coordC22 T,
      ‖β‖ ^ 2 ≠ ‖T (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * α ^ 2 /
        (‖T (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 - ‖T (PiLp.single 1 1 (1 : ℂ)) i‖ ^ 2))
    (h_ne_12 : ∀ j ∈ coordC12 T,
      ‖β‖ ^ 2 ≠ α ^ 2 *
        (‖T (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 - ‖T (PiLp.single 1 0 (1 : ℂ)) j‖ ^ 2) /
          ‖T (PiLp.single 1 1 (1 : ℂ))‖ ^ 2)
    {r : Fin m}
    (hr : ‖T (WithLp.toLp 1 ![(α : ℂ), β]) r‖ = ‖T (WithLp.toLp 1 ![(α : ℂ), β])‖) :
    T (PiLp.single 1 0 (1 : ℂ)) r * T (PiLp.single 1 1 (1 : ℂ)) r ≠ 0 := by
  have hm_ne : m ≠ 0 := by
    intro hm0; subst hm0
    have hT0 : T = 0 := by ext x; exact Fin.elim0 r
    rw [hT0, ContinuousLinearMap.toLinearMap_zero, LinearMap.rank_zero] at hrank
    norm_num at hrank
  let : NeZero m := ⟨hm_ne⟩
  have hcol_ne : ∀ j : Fin 2, T (PiLp.single 1 j (1 : ℂ)) ≠ 0 := fun j hj ↦ by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · have hle : LinearMap.range T.toLinearMap ≤
          Submodule.span ℂ ({T (PiLp.single 1 1 (1 : ℂ))} : Set _) := by
        rintro _ ⟨x, rfl⟩; change T x ∈ Submodule.span ℂ _
        rw [piLp_clm_apply_eq_sum 1 T x, Fin.sum_univ_two, hj, smul_zero, zero_add]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hr1 : T.toLinearMap.rank ≤ 1 := (Submodule.rank_mono hle).trans
        ((rank_span_le (R := ℂ) ({T (PiLp.single 1 1 (1 : ℂ))} : Set _)).trans (by simp))
      rw [hrank] at hr1; norm_num at hr1
    · have hle : LinearMap.range T.toLinearMap ≤
          Submodule.span ℂ ({T (PiLp.single 1 0 (1 : ℂ))} : Set _) := by
        rintro _ ⟨x, rfl⟩; change T x ∈ Submodule.span ℂ _
        rw [piLp_clm_apply_eq_sum 1 T x, Fin.sum_univ_two, hj, smul_zero, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hr1 : T.toLinearMap.rank ≤ 1 := (Submodule.rank_mono hle).trans
        ((rank_span_le (R := ℂ) ({T (PiLp.single 1 0 (1 : ℂ))} : Set _)).trans (by simp))
      rw [hrank] at hr1; norm_num at hr1
  obtain ⟨w, hw, φ, _, hφ_c, h0, hφ, hnorm, hcol, hpar, _, _⟩ :=
    exists_rowScalePiLpTop_normalize_finTwo T
  let T' : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ) :=
    (rowScalePiLpTop w hw).toContinuousLinearMap.comp T
  have hnorm' : ∀ i j, ‖T' (PiLp.single 1 j (1 : ℂ)) i‖ =
      ‖T (PiLp.single 1 j (1 : ℂ)) i‖ := hnorm
  have hcol' : ∀ j, ‖T' (PiLp.single 1 j (1 : ℂ))‖ =
      ‖T (PiLp.single 1 j (1 : ℂ))‖ := hcol
  have hT' : PreservesParallelPairs ℂ T' := hpar.mpr hT
  have hk0 : 0 < ‖T' (PiLp.single 1 0 (1 : ℂ))‖ := by
    rw [hcol 0]; exact norm_pos_iff.mpr (hcol_ne 0)
  have hk1 : 0 < ‖T' (PiLp.single 1 1 (1 : ℂ))‖ := by
    rw [hcol 1]; exact norm_pos_iff.mpr (hcol_ne 1)
  have hC12 : coordC12 T' = coordC12 T := by
    ext i; simp only [mem_coordC12, hnorm' i 0, hcol' 0]
  have hC22 : coordC22 T' = coordC22 T := by
    ext i; simp only [mem_coordC22, hnorm' i 1, hcol' 1]
  have h_inter := coordC11_inter_coordC21_nonempty_of_preservesParallelPairs T' hT'
  let u : ℂ := β / (‖β‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg β),
      div_self (norm_ne_zero_iff.mpr hβ)]
  obtain ⟨θ, _, hθ_c, hθ_eq⟩ := exists_rclikePhase_of_norm_eq_one hu
  have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) := hθ_c Complex.I_ne_zero
  let x : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 1 ![(α : ℂ), (‖β‖ : ℂ) * rclikePhase ℂ θ]
  have hx_eq : x = WithLp.toLp 1 ![(α : ℂ), β] := by
    ext k; fin_cases k
    · rfl
    · change (‖β‖ : ℂ) * rclikePhase ℂ θ = β
      rw [← hθ_eq]; dsimp [u]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ))
  obtain ⟨j, hj⟩ := coordATheta_nonempty T' φ θ h_inter
  obtain ⟨hj_inter, hj_max⟩ := (mem_coordATheta T' φ θ h_inter).mp hj
  obtain ⟨hj11, hj21⟩ := Finset.mem_inter.mp hj_inter
  have hxr_norm : ‖T' x‖ = ‖T' x r‖ := by
    calc
      ‖T' x‖ = ‖T (WithLp.toLp 1 ![(α : ℂ), β])‖ := by
        rw [hx_eq]; exact (rowScalePiLpTop w hw).norm_map _
      _ = ‖T (WithLp.toLp 1 ![(α : ℂ), β]) r‖ := hr.symm
      _ = ‖T' x r‖ := by
        rw [hx_eq]
        have hT'_r : T' (WithLp.toLp 1 ![(α : ℂ), β]) r =
            w r * T (WithLp.toLp 1 ![(α : ℂ), β]) r :=
          rowScalePiLpTop_apply w hw (T (WithLp.toLp 1 ![(α : ℂ), β])) r
        rw [hT'_r, norm_mul, hw r, one_mul]
  have h_le_r : ‖T' x j‖ ^ 2 ≤ ‖T' x r‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hxr_norm ▸ PiLp.norm_apply_le (T' x) j) 2
  rw [complex_norm_sq_phase_apply T' φ h0 hφ α ‖β‖ θ j,
    complex_norm_sq_phase_apply T' φ h0 hφ α ‖β‖ θ r,
    (mem_coordC11 T').mp hj11, (mem_coordC21 T').mp hj21] at h_le_r
  intro hmul0
  rcases mul_eq_zero.mp hmul0 with hr0 | hr1
  · refine l1Two_to_lInftyFin_attain_col0_contra T' hk0 hk1 φ hT' h0 hφ h_inter hα hβ ?_
      hθ_mem hj_max h_le_r (by rw [hnorm r 0, hr0, norm_zero])
    intro i hi
    simpa only [hcol' 0, hcol' 1, hnorm' i 1] using h_ne_22 i (hC22 ▸ hi)
  · refine l1Two_to_lInftyFin_attain_col1_contra T' hk0 hk1 φ hT' h0 hφ h_inter hα hβ ?_
      hθ_mem hj_max h_le_r (by rw [hnorm r 1, hr1, norm_zero])
    intro i hi
    simpa only [hcol' 0, hcol' 1, hnorm' i 0] using h_ne_12 i (hC12 ▸ hi)

end LemTea

/-! ### Theorems `th-tea` and `cor-teainf`: nonzero TEA pair preservers on `ℓ₁^n` and `ℓ₁(ι)` -/

section ThTeaCorTeainf

private lemma mem_span_singleton_of_not_linearIndependent {𝕜 Y : Type*} [Field 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {u v : Y} (hu : u ≠ 0)
    (hdep : ¬ LinearIndependent 𝕜 ![u, v]) :
    v ∈ Submodule.span 𝕜 ({u} : Set Y) := by
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  obtain ⟨g, hg0, k, hk⟩ := hdep
  have hsum : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg0
  have hg1 : g 1 ≠ 0 := fun h1 ↦ by
    rw [h1, zero_smul, add_zero] at hsum
    have hg0z : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hu
    fin_cases k <;> exact hk ‹_›
  have h2 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
  rw [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_neg] at h2
  rw [h2]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_singleton _))))

private lemma piLpFin_preservesTEAPairs_of_singleton {𝕜 Y : Type*} [RCLike 𝕜] {n : ℕ}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y)
    {j₀ : Fin n} (hother : ∀ j : Fin n, j ≠ j₀ → T (PiLp.single 1 j (1 : 𝕜)) = 0) :
    PreservesTEAPairs T := by
  have hT_eq : ∀ x : PiLp 1 (fun _ : Fin n ↦ 𝕜), T x = x j₀ • T (PiLp.single 1 j₀ (1 : 𝕜)) :=
    fun x ↦ by
      rw [piLp_clm_apply_eq_sum 1 T x, Finset.sum_eq_single j₀]
      · intro j _ hne; rw [hother j hne, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  rw [preservesTEAPairs_def]; intro x y hxy
  have htea0 := (PiLp.isTEAPair_one_iff.mp hxy) j₀
  rw [isTEAPair_def, hT_eq x, hT_eq y, ← add_smul, norm_smul, norm_smul, norm_smul,
    isTEAPair_def.mp htea0, add_mul]

/-- **Characterization of nonzero TEA pair preservers into strictly convex spaces**: a nonzero
bounded linear map `T : ℓ₁^n →L[𝕜] Y` into a strictly convex space
`Y` preserves TEA pairs if and only if `{j | T e_j ≠ 0}` is a singleton. -/
theorem piLpFin_to_strictConvex_preservesTEAPairs_iff {𝕜 Y : Type*} [RCLike 𝕜] {n : ℕ}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [StrictConvexSpace ℝ Y] (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y) (hT0 : T ≠ 0) :
    PreservesTEAPairs T ↔
      ∃ j₀ : Fin n, T (PiLp.single 1 j₀ (1 : 𝕜)) ≠ 0 ∧
        ∀ j : Fin n, j ≠ j₀ → T (PiLp.single 1 j (1 : 𝕜)) = 0 := by
  refine ⟨fun hT ↦ ?_, fun ⟨_, _, hother⟩ ↦ piLpFin_preservesTEAPairs_of_singleton T hother⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, T (PiLp.single 1 j₀ (1 : 𝕜)) ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hT0; ext x; rw [piLp_clm_apply_eq_sum 1 T x]; simp [hnone]
  have hrank : T.toLinearMap.rank ≤ 1 := by
    have hle : LinearMap.range T.toLinearMap ≤
        Submodule.span 𝕜 ({T (PiLp.single 1 j₀ (1 : 𝕜))} : Set Y) := by
      rintro _ ⟨x, rfl⟩
      change T x ∈ Submodule.span 𝕜 _
      rw [piLp_clm_apply_eq_sum 1 T x]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      by_cases hjj0 : j = j₀
      · subst hjj0; exact Submodule.subset_span (Set.mem_singleton _)
      · have he_par : IsParallelPair 𝕜 (PiLp.single 1 j₀ (1 : 𝕜) : PiLp 1 (fun _ : Fin n ↦ 𝕜))
            (PiLp.single 1 j (1 : 𝕜)) := by
          rw [PiLp.isParallelPair_one_rclike_iff]
          refine ⟨1, norm_one, fun k ↦ by
            by_cases hk0 : k = j₀ <;> by_cases hk1 : k = j <;> simp [hk0, hk1, hjj0]⟩
        have hdep := isParallelPair_iff_not_linearIndependent.mp
          ((preservesParallelPairs_def 𝕜).mp (hT.preservesParallelPairs T.toLinearMap) _ _ he_par)
        exact mem_span_singleton_of_not_linearIndependent hj₀ hdep
    exact (Submodule.rank_mono hle).trans
      (by simpa using rank_span_le (R := 𝕜) ({T (PiLp.single 1 j₀ (1 : 𝕜))} : Set Y))
  exact piLpFin_singleton_of_rank_le_one_preservesTEAPairs hT0 hT hrank

/-- **Characterization of nonzero complex TEA pair preservers into `ℓ_∞^m`**:
a nonzero bounded linear map `T : ℓ₁^n →L[ℂ] ℓ_∞^m` preserves TEA pairs if and only if
`{j | T e_j ≠ 0}` is a singleton. -/
theorem piLpFin_complex_to_lInftyFin_preservesTEAPairs_iff {n m : ℕ}
    (T : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ)) (hT0 : T ≠ 0) :
    PreservesTEAPairs T ↔
      ∃ j₀ : Fin n, T (PiLp.single 1 j₀ (1 : ℂ)) ≠ 0 ∧
        ∀ j : Fin n, j ≠ j₀ → T (PiLp.single 1 j (1 : ℂ)) = 0 := by
  refine ⟨fun hT ↦ ?_, fun ⟨_, _, hother⟩ ↦ piLpFin_preservesTEAPairs_of_singleton T hother⟩
  have hrank_le : T.toLinearMap.rank ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨j₁, j₂, h₁₂, hli⟩ : ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧
        LinearIndependent ℂ ![T (PiLp.single 1 j₁ (1 : ℂ)), T (PiLp.single 1 j₂ (1 : ℂ))] := by
      obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin n, T (PiLp.single 1 j₁ (1 : ℂ)) ≠ 0 := by
        by_contra hnone; push Not at hnone
        apply hT0; ext x; rw [piLp_clm_apply_eq_sum 1 T x]; simp [hnone]
      by_contra hdep; push Not at hdep
      have hle : LinearMap.range T.toLinearMap ≤
          Submodule.span ℂ ({T (PiLp.single 1 j₁ (1 : ℂ))} : Set _) := by
        rintro _ ⟨x, rfl⟩
        change T x ∈ Submodule.span ℂ _
        rw [piLp_clm_apply_eq_sum 1 T x]
        refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
        by_cases hjj1 : j = j₁
        · subst hjj1; exact Submodule.subset_span (Set.mem_singleton _)
        · exact mem_span_singleton_of_not_linearIndependent hj₁ (hdep j₁ j (Ne.symm hjj1))
      exact absurd ((Submodule.rank_mono hle).trans (by
        simpa using rank_span_le (R := ℂ) ({T (PiLp.single 1 j₁ (1 : ℂ))} : Set _))) hgt.not_ge
    obtain ⟨P, hP0, hP1⟩ := exists_fin_support_restrict_two_isometry (𝕜 := ℂ) h₁₂
    let S : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ) :=
      T.comp P.toContinuousLinearMap
    have hS_tea : PreservesTEAPairs S := hT.comp P.preservesTEAPairs
    have hS_par : PreservesParallelPairs ℂ S := hS_tea.preservesParallelPairs S.toLinearMap
    have hS0 : S (PiLp.single 1 0 (1 : ℂ)) = T (PiLp.single 1 j₁ (1 : ℂ)) := by
      change T (P (PiLp.single 1 0 (1 : ℂ))) = _; rw [hP0]
    have hS1 : S (PiLp.single 1 1 (1 : ℂ)) = T (PiLp.single 1 j₂ (1 : ℂ)) := by
      change T (P (PiLp.single 1 1 (1 : ℂ))) = _; rw [hP1]
    have hS_rank : S.toLinearMap.rank = 2 := by
      have hinj : Function.Injective S.toLinearMap := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
        rw [LinearMap.mem_ker] at hv; change S v = 0 at hv
        rw [piLp_clm_apply_eq_sum 1 S v, Fin.sum_univ_two, hS0, hS1] at hv
        have hvc := (Fintype.linearIndependent_iff.mp hli) v (by simpa [Fin.sum_univ_two] using hv)
        ext k; fin_cases k <;> [exact hvc 0; exact hvc 1]
      have hdom : Module.rank ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) = 2 := by
        rw [(WithLp.linearEquiv 1 ℂ (Fin 2 → ℂ)).rank_eq, rank_fun']
        simp
      simpa [LinearMap.rank, hdom] using
        (LinearEquiv.ofInjective S.toLinearMap hinj).rank_eq.symm
    obtain ⟨w, hw, φ, _, _, h0, hφ, hnorm, hcol, hpar, htea, hrank'⟩ :=
      exists_rowScalePiLpTop_normalize_finTwo S
    let S' : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ) :=
      (rowScalePiLpTop w hw).toContinuousLinearMap.comp S
    have hS'_tea : PreservesTEAPairs S' := htea.mpr hS_tea
    have hS'_par : PreservesParallelPairs ℂ S' := hpar.mpr hS_par
    have hS'_rank : S'.toLinearMap.rank = 2 := hrank'.trans hS_rank
    have hm_ne : m ≠ 0 := by
      intro hm0; subst hm0
      have hSz : S' = 0 := by ext v i; exact Fin.elim0 i
      rw [hSz, ContinuousLinearMap.toLinearMap_zero, LinearMap.rank_zero] at hS'_rank
      norm_num at hS'_rank
    let : NeZero m := ⟨hm_ne⟩
    have hS'_col_ne : ∀ k : Fin 2, S' (PiLp.single 1 k (1 : ℂ)) ≠ 0 := fun k hk ↦ by
      have hk_norm : S (PiLp.single 1 k (1 : ℂ)) = 0 :=
        norm_eq_zero.mp (by rw [← hcol k, hk, norm_zero])
      have hS_li : LinearIndependent ℂ
          ![S (PiLp.single 1 0 (1 : ℂ)), S (PiLp.single 1 1 (1 : ℂ))] := by
        rwa [hS0, hS1]
      fin_cases k
      · exact (hS_li.ne_zero 0) hk_norm
      · exact (hS_li.ne_zero 1) hk_norm
    have hk0 : 0 < ‖S' (PiLp.single 1 0 (1 : ℂ))‖ := norm_pos_iff.mpr (hS'_col_ne 0)
    have hk1 : 0 < ‖S' (PiLp.single 1 1 (1 : ℂ))‖ := norm_pos_iff.mpr (hS'_col_ne 1)
    obtain ⟨θ, _, hsin_ne⟩ := exists_sin_add_ne_zero φ
    let R₁ : ℝ := ∑ i : Fin m, if i ∈ coordC22 S' then
      (‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 - ‖S' (PiLp.single 1 1 (1 : ℂ)) i‖ ^ 2) /
        ‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 else 0
    let R₂ : ℝ := ∑ j : Fin m, if j ∈ coordC12 S' then
      ‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 /
        (‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 - ‖S' (PiLp.single 1 0 (1 : ℂ)) j‖ ^ 2) else 0
    have hR1_nn : 0 ≤ R₁ := Finset.sum_nonneg fun i _ ↦ by
      split_ifs with hi
      · exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
          ((mem_coordC22 S').mp hi).le 2)) (sq_nonneg _)
      · exact le_rfl
    have hR2_nn : 0 ≤ R₂ := Finset.sum_nonneg fun j _ ↦ by
      split_ifs with hj
      · exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
          ((mem_coordC12 S').mp hj).le 2))
      · exact le_rfl
    let x₁ : ℝ := 2 + R₁ + R₂
    let y₁ : ℝ := 1
    have hx1_gt : y₁ < x₁ := by dsimp [x₁, y₁]; linarith
    have hx1_pos : 0 < x₁ := by dsimp [x₁]; linarith
    let β : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hβ_norm : ‖β‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hβ_ne : β ≠ 0 := norm_ne_zero_iff.mp (by rw [hβ_norm]; exact one_ne_zero)
    have h_ne_22 : ∀ i ∈ coordC22 S',
        ‖β‖ ^ 2 ≠ ‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 * x₁ ^ 2 /
          (‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 - ‖S' (PiLp.single 1 1 (1 : ℂ)) i‖ ^ 2) :=
      fun i hi ↦ by
        have hden : 0 < ‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 -
            ‖S' (PiLp.single 1 1 (1 : ℂ)) i‖ ^ 2 :=
          sub_pos.mpr (pow_lt_pow_left₀ ((mem_coordC22 S').mp hi) (norm_nonneg _) (by norm_num))
        have hle_R1 : (‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 -
            ‖S' (PiLp.single 1 1 (1 : ℂ)) i‖ ^ 2) / ‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 ≤ R₁ := by
          have hterm := Finset.single_le_sum (f := fun k : Fin m ↦ if k ∈ coordC22 S' then
            (‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 - ‖S' (PiLp.single 1 1 (1 : ℂ)) k‖ ^ 2) /
              ‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 else 0) (fun k _ ↦ by
            split_ifs with hk
            · exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
                ((mem_coordC22 S').mp hk).le 2)) (sq_nonneg _)
            · exact le_rfl) (Finset.mem_univ i)
          exact (ite_eq_left hi).symm.trans_le hterm
        have hlt_x1 : (‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 -
            ‖S' (PiLp.single 1 1 (1 : ℂ)) i‖ ^ 2) / ‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 < x₁ ^ 2 :=
          by have hx2 : x₁ < x₁ ^ 2 := by dsimp [x₁]; nlinarith
             dsimp [x₁] at *; linarith
        rw [hβ_norm, one_pow]
        apply ne_of_lt
        rw [lt_div_iff₀ hden, one_mul]
        have hmul := (div_lt_iff₀ (sq_pos_iff.mpr hk0.ne')).mp hlt_x1
        linarith
    have h_ne_12 : ∀ j ∈ coordC12 S',
        ‖β‖ ^ 2 ≠ x₁ ^ 2 *
          (‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 - ‖S' (PiLp.single 1 0 (1 : ℂ)) j‖ ^ 2) /
            ‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 :=
      fun j hj ↦ by
        have hden : 0 < ‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 -
            ‖S' (PiLp.single 1 0 (1 : ℂ)) j‖ ^ 2 :=
          sub_pos.mpr (pow_lt_pow_left₀ ((mem_coordC12 S').mp hj) (norm_nonneg _) (by norm_num))
        have hle_R2 : ‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 /
            (‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 - ‖S' (PiLp.single 1 0 (1 : ℂ)) j‖ ^ 2) ≤ R₂ := by
          have hterm := Finset.single_le_sum (f := fun k : Fin m ↦ if k ∈ coordC12 S' then
            ‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 /
              (‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 - ‖S' (PiLp.single 1 0 (1 : ℂ)) k‖ ^ 2) else 0)
            (fun k _ ↦ by
              split_ifs with hk
              · exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
                  ((mem_coordC12 S').mp hk).le 2))
              · exact le_rfl) (Finset.mem_univ j)
          exact (ite_eq_left hj).symm.trans_le hterm
        have hlt_x1 : ‖S' (PiLp.single 1 1 (1 : ℂ))‖ ^ 2 /
            (‖S' (PiLp.single 1 0 (1 : ℂ))‖ ^ 2 -
              ‖S' (PiLp.single 1 0 (1 : ℂ)) j‖ ^ 2) < x₁ ^ 2 := by
          have hx2 : x₁ < x₁ ^ 2 := by dsimp [x₁]; nlinarith
          dsimp [x₁] at *; linarith
        rw [hβ_norm, one_pow]
        apply ne_of_lt
        rw [lt_div_iff₀ (sq_pos_iff.mpr hk1.ne'), one_mul]
        have hmul := (div_lt_iff₀ hden).mp hlt_x1
        linarith
    let xv : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 1 ![(x₁ : ℂ), β]
    let yv : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 1 ![(y₁ : ℂ), β]
    have hxy_tea : IsTEAPair xv yv := by
      rw [PiLp.isTEAPair_one_iff]; intro k; fin_cases k
      · change IsTEAPair (x₁ : ℂ) (y₁ : ℂ)
        rw [isTEAPair_def, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg hx1_pos.le, Real.norm_of_nonneg (by norm_num [y₁])]
      · change IsTEAPair β β; exact isTEAPair_self β
    obtain ⟨r, hxr, hyr, hxy_r⟩ := PiLp.isTEAPair_top_iff.mp
      (preservesTEAPairs_def.mp hS'_tea xv yv hxy_tea)
    have hr_mul : S' (PiLp.single 1 0 (1 : ℂ)) r * S' (PiLp.single 1 1 (1 : ℂ)) r ≠ 0 :=
      l1Two_to_lInftyFin_mul_ne_zero_of_norm_attain S' hS'_par hS'_rank hx1_pos hβ_ne
        h_ne_22 h_ne_12 hxr
    have hSr0 : S' (PiLp.single 1 0 (1 : ℂ)) r ≠ 0 := left_ne_zero_of_mul hr_mul
    have hSr1 : S' (PiLp.single 1 1 (1 : ℂ)) r ≠ 0 := right_ne_zero_of_mul hr_mul
    let a₀ : ℝ := ‖S' (PiLp.single 1 0 (1 : ℂ)) r‖
    let a₁ : ℝ := ‖S' (PiLp.single 1 1 (1 : ℂ)) r‖
    have ha0 : 0 < a₀ := norm_pos_iff.mpr hSr0
    have ha1 : 0 < a₁ := norm_pos_iff.mpr hSr1
    have hS'0r : S' (PiLp.single 1 0 (1 : ℂ)) r =
        (‖S' (PiLp.single 1 0 (1 : ℂ)) r‖ : ℂ) := h0 r
    have hS'1r : S' (PiLp.single 1 1 (1 : ℂ)) r =
        (‖S' (PiLp.single 1 1 (1 : ℂ)) r‖ : ℂ) * rclikePhase ℂ (φ r) := hφ r
    have h_val : ∀ z : ℝ, S' (WithLp.toLp 1 ![(z : ℂ), β]) r =
        ((z * a₀ + a₁ * Real.cos (θ + φ r) : ℝ) : ℂ) +
          Complex.I * ((a₁ * Real.sin (θ + φ r) : ℝ) : ℂ) := fun z ↦ by
      rw [piLp_clm_apply_eq_sum 1 S']
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change (z : ℂ) * S' (PiLp.single 1 0 (1 : ℂ)) r +
          β * S' (PiLp.single 1 1 (1 : ℂ)) r = _
      rw [hS'0r, hS'1r, rclikePhase_complex]
      have hβ' : β = Complex.exp ((θ : ℂ) * Complex.I) := rfl
      calc
        (z : ℂ) * (‖S' (PiLp.single 1 0 (1 : ℂ)) r‖ : ℂ) +
            β * ((‖S' (PiLp.single 1 1 (1 : ℂ)) r‖ : ℂ) * Complex.exp ((φ r : ℂ) * Complex.I))
          = ((z * a₀ : ℝ) : ℂ) + ((a₁ : ℝ) : ℂ) *
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((φ r : ℂ) * Complex.I)) := by
            rw [hβ']; push_cast; dsimp [a₀, a₁]; ring
        _ = ((z * a₀ : ℝ) : ℂ) + ((a₁ : ℝ) : ℂ) *
              Complex.exp (((θ + φ r : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
        _ = ((z * a₀ + a₁ * Real.cos (θ + φ r) : ℝ) : ℂ) +
              Complex.I * ((a₁ * Real.sin (θ + φ r) : ℝ) : ℂ) := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos (θ + φ r), ← Complex.ofReal_sin (θ + φ r)]
            push_cast; ring
    have him0 : (star (S' xv r) * S' yv r).im = 0 := by
      rw [isTEAPair_rclike_iff.mp hxy_r]; simp
    have hx_eq' : S' xv r = ((x₁ * a₀ + a₁ * Real.cos (θ + φ r) : ℝ) : ℂ) +
        Complex.I * ((a₁ * Real.sin (θ + φ r) : ℝ) : ℂ) := h_val x₁
    have hy_eq' : S' yv r = ((y₁ * a₀ + a₁ * Real.cos (θ + φ r) : ℝ) : ℂ) +
        Complex.I * ((a₁ * Real.sin (θ + φ r) : ℝ) : ℂ) := h_val y₁
    have him_comp : (star (S' xv r) * S' yv r).im =
        a₀ * a₁ * (x₁ - y₁) * Real.sin (θ + φ r) := by
      rw [hx_eq', hy_eq', Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.conj_ofReal]
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [him_comp] at him0
    have hprod_ne : a₀ * a₁ * (x₁ - y₁) * Real.sin (θ + φ r) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero ha0.ne' ha1.ne') (sub_pos.mpr hx1_gt).ne')
        (hsin_ne r)
    exact hprod_ne him0
  exact piLpFin_singleton_of_rank_le_one_preservesTEAPairs hT0 hT hrank_le

private lemma lpOne_rank_le_one_preservesTEAPairs_singleton {𝕜 ι Y : Type*} [RCLike 𝕜]
    [DecidableEq ι] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (hT0 : T ≠ 0) (hT : PreservesTEAPairs T)
    (hrank : T.toLinearMap.rank ≤ 1) :
    ∃ j₀ : ι, T (lp.single 1 j₀ (1 : 𝕜)) ≠ 0 ∧
      ∀ j : ι, j ≠ j₀ → T (lp.single 1 j (1 : 𝕜)) = 0 := by
  obtain ⟨f, z, hTf⟩ := rank_le_one_iff_exists_strongDual_smul.mp hrank
  have hz : z ≠ 0 := fun h0 ↦ hT0 (by ext x; rw [hTf x, h0, smul_zero]; rfl)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, T (lp.single 1 j₀ (1 : 𝕜)) ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hT0; ext x
    have hhas : HasSum (fun i : ι ↦ T (lp.single 1 i (x i))) (T x) :=
      (lp.hasSum_single (p := 1) (by simp) x).map T.toLinearMap.toAddMonoidHom T.continuous
    have hhas0 : HasSum (fun i : ι ↦ T (lp.single 1 i (x i))) 0 := by
      have hfun : (fun i : ι ↦ T (lp.single 1 i (x i))) = 0 := by
        ext i
        have hs : (lp.single 1 i (x i) : lp (fun _ : ι ↦ 𝕜) 1) = x i • lp.single 1 i (1 : 𝕜) := by
          ext k; by_cases hk : k = i <;> simp [hk]
        rw [hs, map_smul, hnone i, smul_zero]; rfl
      rw [hfun]; exact hasSum_zero
    exact hhas.unique hhas0
  have hfj0 : f (lp.single 1 j₀ (1 : 𝕜)) ≠ 0 := fun h0 ↦ by
    apply hj₀; rw [hTf, h0, zero_smul]
  refine ⟨j₀, hj₀, fun j hjj0 ↦ ?_⟩
  let a : 𝕜 := f (lp.single 1 j (1 : 𝕜)) / f (lp.single 1 j₀ (1 : 𝕜))
  have hTej : T (lp.single 1 j (1 : 𝕜)) = a • T (lp.single 1 j₀ (1 : 𝕜)) := by
    rw [hTf, hTf, smul_smul, div_mul_cancel₀ _ hfj0]
  by_contra hne
  have ha : a ≠ 0 := fun ha0 ↦ by apply hne; rw [hTej, ha0, zero_smul]
  let e₀ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 j₀ (1 : 𝕜)
  let e₁ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 j (1 : 𝕜)
  let x : lp (fun _ : ι ↦ 𝕜) 1 := a • e₀ - e₁
  have hTx : T x = 0 := by dsimp [x]; rw [map_sub, map_smul, hTej, sub_self]
  let w : lp (fun _ : ι ↦ 𝕜) 1 := ((1 / 2 : ℝ) : 𝕜) • (a • e₀)
  let u := x + w
  let v := x - w
  have huv : IsTEAPair u v := by
    rw [lp.isTEAPair_one_iff]; intro k
    by_cases hk0 : k = j₀
    · subst hk0
      have he0k : e₀ k = 1 := lp.single_apply_self 1 k 1
      have he1k : e₁ k = 0 := lp.single_apply_ne 1 j 1 hjj0.symm
      have hu : u k = ((3 / 2 : ℝ) : 𝕜) * a := by
        change (a * e₀ k - e₁ k) + ((1 / 2 : ℝ) : 𝕜) * (a * e₀ k) = _
        rw [he0k, he1k]; push_cast; ring
      have hv : v k = ((1 / 2 : ℝ) : 𝕜) * a := by
        change (a * e₀ k - e₁ k) - ((1 / 2 : ℝ) : 𝕜) * (a * e₀ k) = _
        rw [he0k, he1k]; push_cast; ring
      change IsTEAPair (u k) (v k)
      rw [hu, hv, isTEAPair_def, ← add_mul,
        show ((3 / 2 : ℝ) : 𝕜) + ((1 / 2 : ℝ) : 𝕜) = ((2 : ℝ) : 𝕜) by push_cast; ring,
        norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal]
      norm_num; ring
    · by_cases hk1 : k = j
      · subst hk1
        have hu : u k = -1 := by
          change (a * e₀ k - e₁ k) + ((1 / 2 : ℝ) : 𝕜) * (a * e₀ k) = -1
          simp [e₀, e₁, hjj0]
        have hv : v k = -1 := by
          change (a * e₀ k - e₁ k) - ((1 / 2 : ℝ) : 𝕜) * (a * e₀ k) = -1
          simp [e₀, e₁, hjj0]
        change IsTEAPair (u k) (v k)
        rw [hu, hv]; exact isTEAPair_self (-1 : 𝕜)
      · have hu : u k = 0 := by
          change (a * e₀ k - e₁ k) + ((1 / 2 : ℝ) : 𝕜) * (a * e₀ k) = 0
          simp [e₀, e₁, hk0, hk1]
        have hv : v k = 0 := by
          change (a * e₀ k - e₁ k) - ((1 / 2 : ℝ) : 𝕜) * (a * e₀ k) = 0
          simp [e₀, e₁, hk0, hk1]
        rw [hu, hv]; simp
  have hTuv := preservesTEAPairs_def.mp hT u v huv
  rw [show T u = T w by simp [u, map_add, hTx],
    show T v = -T w by simp [v, map_sub, hTx]] at hTuv
  have hTw0 : T w = 0 := norm_eq_zero.mp (norm_eq_zero_of_isTEAPair_neg hTuv)
  have h1 : (((1 / 2 : ℝ) : 𝕜) * a) • T e₀ = 0 := by
    simpa [w, map_smul, smul_smul] using hTw0
  exact absurd ((smul_eq_zero.mp h1).resolve_right hj₀)
    (mul_ne_zero (RCLike.ofReal_ne_zero.mpr (by norm_num)) ha)

private lemma lpOne_preservesTEAPairs_of_singleton {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y) {j₀ : ι}
    (hother : ∀ j : ι, j ≠ j₀ → T (lp.single 1 j (1 : 𝕜)) = 0) : PreservesTEAPairs T := by
  have hT_eq : ∀ x : lp (fun _ : ι ↦ 𝕜) 1, T x = x j₀ • T (lp.single 1 j₀ (1 : 𝕜)) := fun x ↦ by
    have hhas : HasSum (fun i : ι ↦ T (lp.single 1 i (x i))) (T x) :=
      (lp.hasSum_single (p := 1) (by simp) x).map T.toLinearMap.toAddMonoidHom T.continuous
    have hfun : (fun i : ι ↦ T (lp.single 1 i (x i))) =
        fun i : ι ↦ if i = j₀ then x j₀ • T (lp.single 1 j₀ (1 : 𝕜)) else 0 := by
      ext i
      have hs : (lp.single 1 i (x i) : lp (fun _ : ι ↦ 𝕜) 1) = x i • lp.single 1 i (1 : 𝕜) := by
        ext k; by_cases hk : k = i <;> simp [hk]
      rw [hs, map_smul]
      by_cases hi : i = j₀
      · subst hi; simp
      · simp [hi, hother i hi]
    rw [hfun] at hhas
    exact hhas.unique (hasSum_ite_eq j₀ _)
  rw [preservesTEAPairs_def]; intro x y hxy
  have htea0 := (lp.isTEAPair_one_iff.mp hxy) j₀
  rw [isTEAPair_def, hT_eq x, hT_eq y, ← add_smul, norm_smul, norm_smul, norm_smul,
    isTEAPair_def.mp htea0, add_mul]

/-- **Characterization of nonzero TEA pair preservers from `ℓ₁(ι)` into strictly convex
spaces**: a nonzero bounded linear map `T : ℓ₁(ι) →L[𝕜] Y` into a strictly convex
space `Y` preserves TEA pairs if and only if `{j | T e_j ≠ 0}` is a singleton. -/
theorem lpOne_to_strictConvex_preservesTEAPairs_iff {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [StrictConvexSpace ℝ Y] (T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y) (hT0 : T ≠ 0) :
    PreservesTEAPairs T ↔
      ∃ j₀ : ι, T (lp.single 1 j₀ (1 : 𝕜)) ≠ 0 ∧
        ∀ j : ι, j ≠ j₀ → T (lp.single 1 j (1 : 𝕜)) = 0 := by
  refine ⟨fun hT ↦ ?_, fun ⟨_, _, hother⟩ ↦ lpOne_preservesTEAPairs_of_singleton T hother⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, T (lp.single 1 j₀ (1 : 𝕜)) ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hT0; ext x
    have hhas : HasSum (fun i : ι ↦ T (lp.single 1 i (x i))) (T x) :=
      (lp.hasSum_single (p := 1) (by simp) x).map T.toLinearMap.toAddMonoidHom T.continuous
    have hfun : (fun i : ι ↦ T (lp.single 1 i (x i))) = 0 := by
      ext i
      have hs : (lp.single 1 i (x i) : lp (fun _ : ι ↦ 𝕜) 1) = x i • lp.single 1 i (1 : 𝕜) := by
        ext k; by_cases hk : k = i <;> simp [hk]
      rw [hs, map_smul, hnone i, smul_zero]; rfl
    exact hhas.unique (hfun ▸ hasSum_zero)
  let S₁ : Submodule 𝕜 Y := Submodule.span 𝕜 ({T (lp.single 1 j₀ (1 : 𝕜))} : Set Y)
  have hmem_S1 : ∀ j : ι, T (lp.single 1 j (1 : 𝕜)) ∈ S₁ := fun j ↦ by
    by_cases hjj0 : j = j₀
    · subst hjj0; exact Submodule.subset_span (Set.mem_singleton _)
    · have he_par : IsParallelPair 𝕜 (lp.single 1 j₀ (1 : 𝕜) : lp (fun _ : ι ↦ 𝕜) 1)
          (lp.single 1 j (1 : 𝕜)) := by
        rw [lp.isParallelPair_one_rclike_iff]
        refine ⟨1, norm_one, fun k ↦ by
          by_cases hk0 : k = j₀ <;> by_cases hk1 : k = j <;> simp [hk0, hk1, hjj0]⟩
      have hdep := isParallelPair_iff_not_linearIndependent.mp
        ((preservesParallelPairs_def 𝕜).mp (hT.preservesParallelPairs T.toLinearMap) _ _ he_par)
      exact mem_span_singleton_of_not_linearIndependent hj₀ hdep
  have hS1_fin : FiniteDimensional 𝕜 S₁ :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton (T (lp.single 1 j₀ (1 : 𝕜))))
  have hrange_le : LinearMap.range T.toLinearMap ≤ S₁ := by
    rintro _ ⟨x, rfl⟩; change T x ∈ S₁
    have htend : Tendsto (fun s : Finset ι ↦ T (∑ i ∈ s, lp.single 1 i (x i))) atTop (𝓝 (T x)) :=
      (T.continuous.tendsto x).comp (lp.hasSum_single (p := 1) (by simp) x)
    refine S₁.isClosed_of_finiteDimensional.mem_of_tendsto htend (Eventually.of_forall fun s ↦ ?_)
    rw [map_sum]; refine Submodule.sum_mem S₁ fun i _ ↦ ?_
    have hs : (lp.single 1 i (x i) : lp (fun _ : ι ↦ 𝕜) 1) = x i • lp.single 1 i (1 : 𝕜) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    rw [hs, map_smul]; exact Submodule.smul_mem S₁ (x i) (hmem_S1 i)
  have hrank : T.toLinearMap.rank ≤ 1 := (Submodule.rank_mono hrange_le).trans
    (by simpa [S₁] using rank_span_le (R := 𝕜) ({T (lp.single 1 j₀ (1 : 𝕜))} : Set Y))
  exact lpOne_rank_le_one_preservesTEAPairs_singleton hT0 hT hrank

/-- **Characterization of nonzero complex TEA pair preservers `ℓ₁(ι) → ℓ_∞^m`**: a nonzero
bounded linear map `T : ℓ₁(ι) →L[ℂ] ℓ_∞^m` preserves TEA pairs
if and only if `{j | T e_j ≠ 0}` is a singleton. -/
theorem lpOne_complex_to_lInftyFin_preservesTEAPairs_iff {ι : Type*} [DecidableEq ι] {m : ℕ}
    (T : lp (fun _ : ι ↦ ℂ) 1 →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ)) (hT0 : T ≠ 0) :
    PreservesTEAPairs T ↔
      ∃ j₀ : ι, T (lp.single 1 j₀ (1 : ℂ)) ≠ 0 ∧
        ∀ j : ι, j ≠ j₀ → T (lp.single 1 j (1 : ℂ)) = 0 := by
  refine ⟨fun hT ↦ ?_, fun ⟨_, _, hother⟩ ↦ lpOne_preservesTEAPairs_of_singleton T hother⟩
  have hrank : T.toLinearMap.rank ≤ 1 := by
    by_contra hgt; push Not at hgt
    let : FiniteDimensional ℂ (PiLp ∞ (fun _ : Fin m ↦ ℂ)) :=
      (PiLp.continuousLinearEquiv ∞ ℂ (fun _ : Fin m ↦ ℂ)).toLinearEquiv.symm.finiteDimensional
    let r : ℕ := Module.finrank ℂ (LinearMap.range T.toLinearMap)
    have hr_eq : T.toLinearMap.rank = (r : Cardinal) := by
      change Module.rank ℂ (LinearMap.range T.toLinearMap) = _
      exact (Module.finrank_eq_rank ℂ (LinearMap.range T.toLinearMap)).symm
    have hr_gt : 1 < r := by rw [hr_eq] at hgt; exact_mod_cast hgt
    obtain ⟨hfin, hncard⟩ := lp_nonvanishing_basis_finite_and_ncard_eq
      (hT.preservesParallelPairs T.toLinearMap) hr_gt hr_eq
    obtain ⟨e, S, _, hS_ne, _, hS_tea, hS_rank⟩ := exists_piLp_restrict_of_finite_support T hfin
    have hS0 : S ≠ 0 := fun h0 ↦ by
      rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.rank_zero, hr_eq] at hS_rank
      have : r = 0 := Nat.cast_injective hS_rank.symm
      omega
    obtain ⟨j₀, _, hother⟩ :=
      (piLpFin_complex_to_lInftyFin_preservesTEAPairs_iff S hS0).mp (hS_tea.mpr hT)
    have hge2 : 2 ≤ ({i : ι | T (lp.single 1 i (1 : ℂ)) ≠ 0} : Set ι).ncard := by
      rw [hncard]; omega
    let j₁ : Fin ({i : ι | T (lp.single 1 i (1 : ℂ)) ≠ 0} : Set ι).ncard :=
      if j₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj₁_ne : j₁ ≠ j₀ := by
      dsimp [j₁]; split_ifs with h
      · rw [h]; simp
      · exact Ne.symm h
    exact hS_ne j₁ (hother j₁ hj₁_ne)
  exact lpOne_rank_le_one_preservesTEAPairs_singleton hT0 hT hrank

end ThTeaCorTeainf

/-! ### Theorems `th-tear` and `th-ltea`: real `ℓ₁² → ℓ_∞^m` and `ℓ₁² → Y` -/

section RealFinTwoTEA

private lemma exists_perm_zero_one_eq {m : ℕ} (hm : 2 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    ∃ τ : Equiv.Perm (Fin m), τ ⟨0, by omega⟩ = i ∧ τ ⟨1, by omega⟩ = j := by
  let f0 : Fin m := ⟨0, by omega⟩
  let f1 : Fin m := ⟨1, by omega⟩
  have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  let τ₁ : Equiv.Perm (Fin m) := Equiv.swap f0 i
  have hτ1_f0 : τ₁ f0 = i := Equiv.swap_apply_left f0 i
  have hne : f0 ≠ τ₁.symm j := fun h ↦ hij (by rw [← hτ1_f0, h, τ₁.apply_symm_apply])
  let τ₂ : Equiv.Perm (Fin m) := Equiv.swap f1 (τ₁.symm j)
  refine ⟨τ₁ * τ₂, ?_, ?_⟩
  · change τ₁ (τ₂ f0) = i
    rw [Equiv.swap_apply_of_ne_of_ne hf01 hne, hτ1_f0]
  · change τ₁ (τ₂ f1) = j
    rw [Equiv.swap_apply_left, τ₁.apply_symm_apply]

/-- **Repaired characterization of nonzero real TEA pair preservers in `ℒ(ℓ₁², ℓ_∞^m)`**: over
`ℝ`, a nonzero map `T : ℓ₁² →L[ℝ] ℓ_∞^m` preserves TEA pairs if and
only if either `rank T = 1` and only one standard basis vector has nonzero image, or `rank T = 2`
(`2 ≤ m`) and up to row permutation and row sign flips (`σ r ∈ {1, -1}`), the first two rows have
the form `(t_{0,0}, t_{0,1})` and `(t_{0,0}, -t_{0,1})` with `|t_{r,0}| ≤ |t_{0,0}|` and
`|t_{r,1}| ≤ |t_{0,1}|` for all rows `r`. -/
theorem l1Two_real_to_lInftyFin_preservesTEAPairs_iff {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin m ↦ ℝ)) (hT0 : T ≠ 0) :
    PreservesTEAPairs T ↔
      (T.toLinearMap.rank = 1 ∧
        ∃ j₀ : Fin 2, T (PiLp.single 1 j₀ (1 : ℝ)) ≠ 0 ∧
          ∀ j : Fin 2, j ≠ j₀ → T (PiLp.single 1 j (1 : ℝ)) = 0) ∨
      (T.toLinearMap.rank = 2 ∧
        ∃ (hm : 2 ≤ m) (σ : Fin m → ℝ) (τ : Equiv.Perm (Fin m)),
          (∀ r : Fin m, σ r = 1 ∨ σ r = -1) ∧
          let t : Fin m → Fin 2 → ℝ := fun r j ↦ σ (τ r) * T (PiLp.single 1 j (1 : ℝ)) (τ r)
          t ⟨1, hm⟩ 0 = t ⟨0, by omega⟩ 0 ∧ t ⟨1, hm⟩ 1 = -t ⟨0, by omega⟩ 1 ∧
          ∀ r : Fin m, |t r 0| ≤ |t ⟨0, by omega⟩ 0| ∧ |t r 1| ≤ |t ⟨0, by omega⟩ 1|) := by
  constructor
  · intro hT
    have hrank_fin : ∃ r : ℕ, T.toLinearMap.rank = (r : Cardinal) ∧ (r = 1 ∨ r = 2) := by
      let : FiniteDimensional ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
        (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).symm.finiteDimensional
      let : FiniteDimensional ℝ (LinearMap.range T.toLinearMap) :=
        LinearMap.finiteDimensional_range T.toLinearMap
      let r := Module.finrank ℝ (LinearMap.range T.toLinearMap)
      have hr : T.toLinearMap.rank = (r : Cardinal) :=
        (Module.finrank_eq_rank ℝ (LinearMap.range T.toLinearMap)).symm
      have hdom : Module.finrank ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) = 2 := by
        rw [(WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).finrank_eq, Module.finrank_fin_fun]
      have hsum := T.toLinearMap.finrank_range_add_finrank_ker
      rw [hdom] at hsum
      have hr2 : r ≤ 2 := by dsimp [r]; omega
      obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hT0 (ContinuousLinearMap.ext hnone)
      let : Nontrivial (LinearMap.range T.toLinearMap) :=
        ⟨⟨⟨T x, ⟨x, rfl⟩⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
      have hr1 : 1 ≤ r := Module.finrank_pos
      exact ⟨r, hr, by omega⟩
    obtain ⟨r, hr_eq, rfl | rfl⟩ := hrank_fin
    · refine Or.inl ⟨by simpa using hr_eq,
        piLpFin_singleton_of_rank_le_one_preservesTEAPairs hT0 hT (by simpa using hr_eq.le)⟩
    · refine Or.inr ⟨by simpa using hr_eq, ?_⟩
      have hrank2 : T.toLinearMap.rank = 2 := by simpa using hr_eq
      have hm_ne : m ≠ 0 := by
        intro hm0; subst hm0
        have hTz : T = 0 := by ext x i; exact Fin.elim0 i
        rw [hTz, ContinuousLinearMap.toLinearMap_zero, LinearMap.rank_zero] at hrank2
        norm_num at hrank2
      let : NeZero m := ⟨hm_ne⟩
      have hcol_ne : ∀ j : Fin 2, T (PiLp.single 1 j (1 : ℝ)) ≠ 0 := fun j hj ↦ by
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · have hle : LinearMap.range T.toLinearMap ≤
              Submodule.span ℝ ({T (PiLp.single 1 1 (1 : ℝ))} : Set _) := by
            rintro _ ⟨x, rfl⟩; change T x ∈ Submodule.span ℝ _
            rw [piLp_clm_apply_eq_sum 1 T x, Fin.sum_univ_two, hj, smul_zero, zero_add]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          have hr1 : T.toLinearMap.rank ≤ 1 := (Submodule.rank_mono hle).trans
            ((rank_span_le (R := ℝ) ({T (PiLp.single 1 1 (1 : ℝ))} : Set _)).trans (by simp))
          rw [hrank2] at hr1; norm_num at hr1
        · have hle : LinearMap.range T.toLinearMap ≤
              Submodule.span ℝ ({T (PiLp.single 1 0 (1 : ℝ))} : Set _) := by
            rintro _ ⟨x, rfl⟩; change T x ∈ Submodule.span ℝ _
            rw [piLp_clm_apply_eq_sum 1 T x, Fin.sum_univ_two, hj, smul_zero, add_zero]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          have hr1 : T.toLinearMap.rank ≤ 1 := (Submodule.rank_mono hle).trans
            ((rank_span_le (R := ℝ) ({T (PiLp.single 1 0 (1 : ℝ))} : Set _)).trans (by simp))
          rw [hrank2] at hr1; norm_num at hr1
      let σ : Fin m → ℝ := fun i ↦ if T (PiLp.single 1 0 (1 : ℝ)) i < 0 then -1 else 1
      have hσ : ∀ r : Fin m, σ r = 1 ∨ σ r = -1 := fun r ↦ by
        dsimp [σ]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hσ_norm : ∀ r : Fin m, ‖σ r‖ = 1 := fun r ↦ by
        rcases hσ r with h | h <;> rw [h] <;> norm_num
      let T' : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin m ↦ ℝ) :=
        (rowScalePiLpTop σ hσ_norm).toContinuousLinearMap.comp T
      have hT'_apply : ∀ x i, T' x i = σ i * T x i := fun x i ↦ by
        simp [T']
      have hT'_norm : ∀ x, ‖T' x‖ = ‖T x‖ := fun x ↦ by
        dsimp [T']
        exact (rowScalePiLpTop σ hσ_norm).norm_map (T x)
      have h0' : ∀ i : Fin m, T' (PiLp.single 1 0 (1 : ℝ)) i =
          ‖T' (PiLp.single 1 0 (1 : ℝ)) i‖ := fun i ↦ by
        rw [hT'_apply, norm_mul, hσ_norm i, one_mul, Real.norm_eq_abs]; dsimp [σ]
        split_ifs with hneg
        · rw [abs_of_neg hneg]; ring
        · rw [abs_of_nonneg (not_lt.mp hneg), one_mul]
      let φ : Fin m → ℝ := fun i ↦ if T' (PiLp.single 1 1 (1 : ℝ)) i < 0 then Real.pi else 0
      have hφ' : ∀ i : Fin m, T' (PiLp.single 1 1 (1 : ℝ)) i =
          ‖T' (PiLp.single 1 1 (1 : ℝ)) i‖ * Real.cos (φ i) := fun i ↦ by
        rw [Real.norm_eq_abs]; dsimp [φ]; split_ifs with hneg
        · rw [Real.cos_pi, abs_of_neg hneg]; ring
        · rw [Real.cos_zero, abs_of_nonneg (not_lt.mp hneg), mul_one]
      have hk0' : 0 < ‖T' (PiLp.single 1 0 (1 : ℝ))‖ := by
        rw [hT'_norm]; exact norm_pos_iff.mpr (hcol_ne 0)
      have hk1' : 0 < ‖T' (PiLp.single 1 1 (1 : ℝ))‖ := by
        rw [hT'_norm]; exact norm_pos_iff.mpr (hcol_ne 1)
      have hT'_par : PreservesParallelPairs ℝ T' :=
        ((preservesParallelPairs_rowScalePiLpTop_comp σ hσ_norm T).mpr
          (hT.preservesParallelPairs T.toLinearMap))
      have hT'_rank : T'.toLinearMap.rank = 2 := by
        rw [rank_rowScalePiLpTop_comp σ hσ_norm T]; exact hrank2
      rcases (l1Two_to_lInftyFin_real_preservesParallelPairs_iff
          T' hk0' hk1' h0' φ hφ').mp hT'_par with
        ⟨i, hi, j, hj, hci, hcj⟩ | ⟨hconst, hunion_empty, hC1222⟩
      · have hij : i ≠ j := fun h ↦ by subst h; linarith
        have hm : 2 ≤ m :=
          Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)
        obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_zero_one_eq hm hij
        refine ⟨hm, σ, τ, hσ, ?_, ?_, fun r ↦ ?_⟩
        · dsimp only
          rw [← hT'_apply (PiLp.single 1 0 (1 : ℝ)) (τ ⟨1, hm⟩),
            ← hT'_apply (PiLp.single 1 0 (1 : ℝ)) (τ ⟨0, by omega⟩), hτ0, hτ1, h0' i, h0' j,
            (mem_coordC11 T').mp (Finset.mem_inter.mp hi).1,
            (mem_coordC11 T').mp (Finset.mem_inter.mp hj).1]
        · dsimp only
          rw [← hT'_apply (PiLp.single 1 1 (1 : ℝ)) (τ ⟨1, hm⟩),
            ← hT'_apply (PiLp.single 1 1 (1 : ℝ)) (τ ⟨0, by omega⟩), hτ0, hτ1, hφ' i, hφ' j,
            hci, hcj, (mem_coordC21 T').mp (Finset.mem_inter.mp hi).2,
            (mem_coordC21 T').mp (Finset.mem_inter.mp hj).2]
          ring
        · dsimp only
          rw [← hT'_apply (PiLp.single 1 0 (1 : ℝ)) (τ r),
            ← hT'_apply (PiLp.single 1 0 (1 : ℝ)) (τ ⟨0, by omega⟩),
            ← hT'_apply (PiLp.single 1 1 (1 : ℝ)) (τ r),
            ← hT'_apply (PiLp.single 1 1 (1 : ℝ)) (τ ⟨0, by omega⟩),
            ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
            hτ0, (mem_coordC11 T').mp (Finset.mem_inter.mp hi).1,
            (mem_coordC21 T').mp (Finset.mem_inter.mp hi).2]
          exact ⟨PiLp.norm_apply_le _ (τ r), PiLp.norm_apply_le _ (τ r)⟩
      · exfalso
        obtain ⟨j₀, hj₀⟩ := coordC11_inter_coordC21_nonempty_of_union_eq_empty T' hunion_empty
        obtain ⟨hj0_11, hj0_21⟩ := Finset.mem_inter.mp hj₀
        let v : PiLp ∞ (fun _ : Fin m ↦ ℝ) := WithLp.toLp ∞ fun r ↦
          if r ∈ coordC11 T' ∩ coordC21 T' then (1 : ℝ)
          else ‖T' (PiLp.single 1 0 (1 : ℝ)) r‖ / ‖T' (PiLp.single 1 0 (1 : ℝ))‖
        have hcol_prop : ∀ r : Fin m,
            T' (PiLp.single 1 0 (1 : ℝ)) r = v r * T' (PiLp.single 1 0 (1 : ℝ)) j₀ ∧
            T' (PiLp.single 1 1 (1 : ℝ)) r = v r * T' (PiLp.single 1 1 (1 : ℝ)) j₀ := fun r ↦ by
          rcases mem_coordC11_or_mem_coordC12 T' r with hr11 | hr12 <;>
            rcases mem_coordC21_or_mem_coordC22 T' r with hr21 | hr22
          · have hr : r ∈ coordC11 T' ∩ coordC21 T' := Finset.mem_inter.mpr ⟨hr11, hr21⟩
            have hvr : v r = 1 := by simp [v, hr]
            rw [hvr, one_mul, one_mul]
            exact ⟨by rw [h0' r, h0' j₀, (mem_coordC11 T').mp hr11, (mem_coordC11 T').mp hj0_11],
              by rw [hφ' r, hφ' j₀, (mem_coordC21 T').mp hr21, (mem_coordC21 T').mp hj0_21,
                hconst r hr j₀ hj₀]⟩
          · exact absurd (hunion_empty ▸ Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hr11, hr22⟩)) (Finset.notMem_empty r)
          · exact absurd (hunion_empty ▸ Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hr12, hr21⟩)) (Finset.notMem_empty r)
          · have hnr : r ∉ coordC11 T' ∩ coordC21 T' := fun h ↦
              ((mem_coordC12 T').mp hr12).ne ((mem_coordC11 T').mp (Finset.mem_inter.mp h).1)
            have hvr : v r = ‖T' (PiLp.single 1 0 (1 : ℝ)) r‖ /
                ‖T' (PiLp.single 1 0 (1 : ℝ))‖ := by simp [v, hnr]
            rcases hC1222 r (Finset.mem_inter.mpr ⟨hr12, hr22⟩) with ⟨hzero0, hzero1⟩ |
                ⟨heq, i, hi, hcos⟩
            · have hvr0 : v r = 0 := by rw [hvr, hzero0, norm_zero, zero_div]
              rw [hvr0, zero_mul, zero_mul]; exact ⟨hzero0, hzero1⟩
            · rw [hvr]
              refine ⟨?_, ?_⟩
              · calc
                  T' (PiLp.single 1 0 (1 : ℝ)) r = ‖T' (PiLp.single 1 0 (1 : ℝ)) r‖ := h0' r
                  _ = (‖T' (PiLp.single 1 0 (1 : ℝ)) r‖ / ‖T' (PiLp.single 1 0 (1 : ℝ))‖) *
                      ‖T' (PiLp.single 1 0 (1 : ℝ))‖ := (div_mul_cancel₀ _ hk0'.ne').symm
                  _ = (‖T' (PiLp.single 1 0 (1 : ℝ)) r‖ / ‖T' (PiLp.single 1 0 (1 : ℝ))‖) *
                      T' (PiLp.single 1 0 (1 : ℝ)) j₀ := by
                    rw [h0' j₀, (mem_coordC11 T').mp hj0_11]
              · rw [hφ' r, hφ' j₀, (mem_coordC21 T').mp hj0_21, hcos, hconst i hi j₀ hj₀,
                  show ‖T' (PiLp.single 1 1 (1 : ℝ)) r‖ =
                    (‖T' (PiLp.single 1 0 (1 : ℝ)) r‖ / ‖T' (PiLp.single 1 0 (1 : ℝ))‖) *
                      ‖T' (PiLp.single 1 1 (1 : ℝ))‖ by
                    rw [div_mul_eq_mul_div, eq_comm, div_eq_iff hk0'.ne']; exact heq.symm,
                  mul_assoc]
        have hle_span : LinearMap.range T'.toLinearMap ≤ Submodule.span ℝ ({v} : Set _) := by
          rintro _ ⟨x, rfl⟩
          have hx_eq : T' x = (x 0 * T' (PiLp.single 1 0 (1 : ℝ)) j₀ +
              x 1 * T' (PiLp.single 1 1 (1 : ℝ)) j₀) • v := by
            ext r
            change (T' x) r = _
            rw [piLp_clm_apply_eq_sum 1 T' x, Fin.sum_univ_two]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              (hcol_prop r).1, (hcol_prop r).2]
            ring
          change T' x ∈ Submodule.span ℝ _
          rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        have hr1 : T'.toLinearMap.rank ≤ 1 := (Submodule.rank_mono hle_span).trans
          (by simpa using rank_span_le (R := ℝ) ({v} : Set _))
        rw [hT'_rank] at hr1; norm_num at hr1
  · rintro (⟨_, _, _, hother⟩ | ⟨_, hm, σ, τ, hσ, ht10, ht11, hbd⟩)
    · exact piLpFin_preservesTEAPairs_of_singleton T hother
    · let t : Fin m → Fin 2 → ℝ := fun r j ↦ σ (τ r) * T (PiLp.single 1 j (1 : ℝ)) (τ r)
      have hm_ne : m ≠ 0 := by omega
      let : NeZero m := ⟨hm_ne⟩
      have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      have hreal_tea : ∀ a b : ℝ, IsTEAPair a b ↔ 0 ≤ a * b := fun a b ↦ by
        have hmul_eq : a * b = |a| * |b| ↔ 0 ≤ a * b :=
          ⟨fun h ↦ h ▸ by positivity, fun h ↦ by rw [← abs_mul, abs_of_nonneg h]⟩
        rw [isTEAPair_rclike_iff (𝕜 := ℝ)]
        simpa [Real.norm_eq_abs] using hmul_eq
      have ht10' : t ⟨1, hm⟩ 0 = t ⟨0, by omega⟩ 0 := ht10
      have ht11' : t ⟨1, hm⟩ 1 = -t ⟨0, by omega⟩ 1 := ht11
      have hbd0 : ∀ r : Fin m, |t r 0| ≤ |t ⟨0, by omega⟩ 0| := fun r ↦ (hbd r).1
      have hbd1 : ∀ r : Fin m, |t r 1| ≤ |t ⟨0, by omega⟩ 1| := fun r ↦ (hbd r).2
      have h_norm_apply : ∀ (z : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (r : Fin m),
          ‖T z (τ r)‖ = |t r 0 * z 0 + t r 1 * z 1| := fun z r ↦ by
        have hsig_abs : |σ (τ r)| = 1 := by
          rcases hσ (τ r) with h | h <;> rw [h] <;> norm_num
        have hTz : σ (τ r) * T z (τ r) = t r 0 * z 0 + t r 1 * z 1 := by
          rw [piLp_clm_apply_eq_sum 1 T z, Fin.sum_univ_two]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]; ring
        rw [Real.norm_eq_abs, ← one_mul |T z (τ r)|, ← hsig_abs, ← abs_mul, hTz]
      have h_norm_le : ∀ (z : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (r : Fin m),
          ‖T z r‖ ≤ |t ⟨0, by omega⟩ 0| * |z 0| + |t ⟨0, by omega⟩ 1| * |z 1| := fun z r ↦ by
        rw [← τ.apply_symm_apply r, h_norm_apply z (τ.symm r)]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (t (τ.symm r) 0), abs_mul (t (τ.symm r) 1)]
        exact add_le_add (mul_le_mul_of_nonneg_right (hbd0 (τ.symm r)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hbd1 (τ.symm r)) (abs_nonneg _))
      have h_att0 : ∀ (z : PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
          0 ≤ (t ⟨0, by omega⟩ 0 * z 0) * (t ⟨0, by omega⟩ 1 * z 1) →
          ‖T z (τ ⟨0, by omega⟩)‖ = ‖T z‖ := fun z hprod ↦ by
        refine le_antisymm (PiLp.norm_apply_le _ _) ?_
        rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun r ↦ ?_
        refine (h_norm_le z r).trans_eq ?_
        have h_abs : |t ⟨0, by omega⟩ 0| * |z 0| + |t ⟨0, by omega⟩ 1| * |z 1| =
            |t ⟨0, by omega⟩ 0 * z 0 + t ⟨0, by omega⟩ 1 * z 1| := by
          have h' := (isTEAPair_def.mp ((hreal_tea _ _).mpr hprod)).symm
          rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul (t ⟨0, by omega⟩ 0) (z 0), abs_mul (t ⟨0, by omega⟩ 1) (z 1)] at h'
          exact h'
        rw [h_norm_apply z ⟨0, by omega⟩]
        exact h_abs
      have h_att1 : ∀ (z : PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
          (t ⟨0, by omega⟩ 0 * z 0) * (t ⟨0, by omega⟩ 1 * z 1) ≤ 0 →
          ‖T z (τ ⟨1, hm⟩)‖ = ‖T z‖ := fun z hprod ↦ by
        refine le_antisymm (PiLp.norm_apply_le _ _) ?_
        rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun r ↦ ?_
        refine (h_norm_le z r).trans_eq ?_
        have hprod' : 0 ≤ (t ⟨0, by omega⟩ 0 * z 0) * (-(t ⟨0, by omega⟩ 1 * z 1)) := by
          linarith
        have h_abs : |t ⟨0, by omega⟩ 0| * |z 0| + |t ⟨0, by omega⟩ 1| * |z 1| =
            |t ⟨0, by omega⟩ 0 * z 0 - t ⟨0, by omega⟩ 1 * z 1| := by
          have h' := (isTEAPair_def.mp ((hreal_tea _ _).mpr hprod')).symm
          rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_mul (t ⟨0, by omega⟩ 0) (z 0), abs_mul (t ⟨0, by omega⟩ 1) (z 1),
            ← sub_eq_add_neg] at h'
          exact h'
        rw [h_norm_apply z ⟨1, hm⟩, ht10', ht11', neg_mul, ← sub_eq_add_neg]
        exact h_abs
      have h_tea_coord : ∀ (x y : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (r : Fin m),
          0 ≤ (t r 0 * x 0 + t r 1 * x 1) * (t r 0 * y 0 + t r 1 * y 1) →
          IsTEAPair (T x (τ r)) (T y (τ r)) := fun x y r hprod ↦ by
        have hTz : ∀ z : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
            σ (τ r) * T z (τ r) = t r 0 * z 0 + t r 1 * z 1 := fun z ↦ by
          rw [piLp_clm_apply_eq_sum 1 T z, Fin.sum_univ_two]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]; ring
        have h_prod_T : 0 ≤ T x (τ r) * T y (τ r) := by
          have h1 : σ (τ r) ^ 2 = 1 := by
            rcases hσ (τ r) with h | h <;> rw [h] <;> norm_num
          have heq : T x (τ r) * T y (τ r) =
              σ (τ r) ^ 2 * (T x (τ r) * T y (τ r)) := by rw [h1, one_mul]
          rw [heq, show σ (τ r) ^ 2 * (T x (τ r) * T y (τ r)) =
            (σ (τ r) * T x (τ r)) * (σ (τ r) * T y (τ r)) by ring, hTz x, hTz y]
          exact hprod
        exact (hreal_tea _ _).mpr h_prod_T
      rw [preservesTEAPairs_def]; intro x y hxy
      have hx0y0 : 0 ≤ x 0 * y 0 := (hreal_tea _ _).mp ((PiLp.isTEAPair_one_iff.mp hxy) 0)
      have hx1y1 : 0 ≤ x 1 * y 1 := (hreal_tea _ _).mp ((PiLp.isTEAPair_one_iff.mp hxy) 1)
      let a : ℝ := t ⟨0, by omega⟩ 0 * x 0
      let b : ℝ := t ⟨0, by omega⟩ 1 * x 1
      let c : ℝ := t ⟨0, by omega⟩ 0 * y 0
      let d : ℝ := t ⟨0, by omega⟩ 1 * y 1
      have hac : 0 ≤ a * c := by
        have hmul : a * c = t ⟨0, by omega⟩ 0 ^ 2 * (x 0 * y 0) := by dsimp [a, c]; ring
        rw [hmul]; exact mul_nonneg (sq_nonneg _) hx0y0
      have hbd_nn : 0 ≤ b * d := by
        have hmul : b * d = t ⟨0, by omega⟩ 1 ^ 2 * (x 1 * y 1) := by dsimp [b, d]; ring
        rw [hmul]; exact mul_nonneg (sq_nonneg _) hx1y1
      rw [PiLp.isTEAPair_top_iff]
      rcases mul_nonneg_iff.mp hac with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
        rcases mul_nonneg_iff.mp hbd_nn with ⟨hb, hd⟩ | ⟨hb, hd⟩
      · exact ⟨τ ⟨0, by omega⟩, h_att0 x (mul_nonneg ha hb), h_att0 y (mul_nonneg hc hd),
          h_tea_coord x y ⟨0, by omega⟩ (mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd))⟩
      · exact ⟨τ ⟨1, hm⟩, h_att1 x (mul_nonpos_of_nonneg_of_nonpos ha hb),
          h_att1 y (mul_nonpos_of_nonneg_of_nonpos hc hd),
          h_tea_coord x y ⟨1, hm⟩ (by
            rw [ht10', ht11']
            exact mul_nonneg (by dsimp [a, b] at *; linarith)
              (by dsimp [c, d] at *; linarith))⟩
      · exact ⟨τ ⟨1, hm⟩, h_att1 x (mul_nonpos_of_nonpos_of_nonneg ha hb),
          h_att1 y (mul_nonpos_of_nonpos_of_nonneg hc hd),
          h_tea_coord x y ⟨1, hm⟩ (by
            rw [ht10', ht11']
            exact mul_nonneg_of_nonpos_of_nonpos (by dsimp [a, b] at *; linarith)
              (by dsimp [c, d] at *; linarith))⟩
      · exact ⟨τ ⟨0, by omega⟩, h_att0 x (mul_nonneg_of_nonpos_of_nonpos ha hb),
          h_att0 y (mul_nonneg_of_nonpos_of_nonpos hc hd),
          h_tea_coord x y ⟨0, by omega⟩
            (mul_nonneg_of_nonpos_of_nonpos (add_nonpos ha hb) (add_nonpos hc hd))⟩

/-- **Counterexample to the unsigned row-permutation claim in `\label{th-tear}`**: the `2 × 2`
real matrix `![![1, 1], ![-1, 1]]` has rank `2` and preserves TEA pairs, yet cannot be written in
the paper's `(t₁₁, t₁₂; t₁₁, -t₁₂)` form using row permutations alone (without row sign flips). -/
theorem exists_counterexample_thTear_sign_flip :
    ∃ T : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ),
      T ≠ 0 ∧ T.toLinearMap.rank = 2 ∧ PreservesTEAPairs T ∧
      ¬ ∃ τ : Equiv.Perm (Fin 2),
        T (PiLp.single 1 0 (1 : ℝ)) (τ 1) = T (PiLp.single 1 0 (1 : ℝ)) (τ 0) ∧
        T (PiLp.single 1 1 (1 : ℝ)) (τ 1) = -T (PiLp.single 1 1 (1 : ℝ)) (τ 0) := by
  let T : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ) :=
    LinearMap.mkContinuous
      ({ toFun := fun x ↦ WithLp.toLp ∞ ![x 0 + x 1, -x 0 + x 1]
         map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
         map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } :
          PiLp 1 (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ))
      2 fun x ↦ by
        rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        refine ciSup_le fun i ↦ ?_; rw [Real.norm_eq_abs]
        fin_cases i
        · simp; linarith [abs_add_le (x 0) (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
        · simp; linarith [abs_add_le (-x 0) (x 1), abs_neg (x 0),
            abs_nonneg (x 0), abs_nonneg (x 1)]
  have hTe00 : T (PiLp.single 1 0 (1 : ℝ)) 0 = 1 := by
    change (1 : ℝ) + 0 = 1; norm_num
  have hTe01 : T (PiLp.single 1 0 (1 : ℝ)) 1 = -1 := by
    change -(1 : ℝ) + 0 = -1; norm_num
  have hTe10 : T (PiLp.single 1 1 (1 : ℝ)) 0 = 1 := by
    change (0 : ℝ) + 1 = 1; norm_num
  have hTe11 : T (PiLp.single 1 1 (1 : ℝ)) 1 = 1 := by
    change -(0 : ℝ) + 1 = 1; norm_num
  have hT0 : T ≠ 0 := fun h ↦ by
    have := congrArg (fun f : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦
      f (PiLp.single 1 0 (1 : ℝ)) 0) h
    simp [hTe00] at this
  have hrank : T.toLinearMap.rank = 2 := by
    have hinj : Function.Injective T.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      rw [LinearMap.mem_ker] at hx; change T x = 0 at hx
      have h0 : x 0 + x 1 = 0 := congrArg (fun v : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦ v 0) hx
      have h1 : -x 0 + x 1 = 0 := congrArg (fun v : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦ v 1) hx
      have hx0 : x 0 = 0 := by linarith
      have hx1 : x 1 = 0 := by linarith
      ext i; simp only [PiLp.zero_apply]; fin_cases i <;> [exact hx0; exact hx1]
    have hdom : Module.rank ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) = 2 := by
      rw [(WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).rank_eq, rank_fun']; simp
    simpa [LinearMap.rank, hdom] using (LinearEquiv.ofInjective T.toLinearMap hinj).rank_eq.symm
  have htea : PreservesTEAPairs T := by
    refine (l1Two_real_to_lInftyFin_preservesTEAPairs_iff T hT0).mpr (Or.inr ⟨hrank, le_rfl,
      ![1, -1], Equiv.refl _, fun r ↦ by fin_cases r <;> simp, ?_, ?_, fun r ↦ ?_⟩)
    · simp [hTe00, hTe01]
    · simp [hTe10, hTe11]
    · fin_cases r <;> simp [hTe00, hTe01, hTe10, hTe11]
  refine ⟨T, hT0, hrank, htea, ?_⟩
  rintro ⟨τ, hcol0, _⟩
  have h0_ne_1 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  rcases hfin2 (τ 0) with h0 | h0 <;> rcases hfin2 (τ 1) with h1 | h1
  · exact h0_ne_1 (h0.trans h1.symm)
  · rw [h0, h1, hTe00, hTe01] at hcol0; norm_num at hcol0
  · rw [h0, h1, hTe00, hTe01] at hcol0; norm_num at hcol0
  · exact h0_ne_1 (h0.trans h1.symm)

/-- **Characterization of nonzero real TEA pair preservers `ℓ₁² → Y` into strictly convex
spaces**: over `ℝ`, a nonzero bounded linear map `T : ℓ₁² →L[ℝ] Y` into a strictly
convex space `Y` preserves TEA pairs if and only if there exists `y ≠ 0` in `Y` such that either
`∀ x, T x = x 0 • y` or `∀ x, T x = x 1 • y`. -/
theorem l1Two_real_to_strictConvex_preservesTEAPairs_iff {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [StrictConvexSpace ℝ Y] (T : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] Y)
    (hT0 : T ≠ 0) :
    PreservesTEAPairs T ↔
      ∃ y : Y, y ≠ 0 ∧ ((∀ x, T x = x 0 • y) ∨ (∀ x, T x = x 1 • y)) := by
  rw [piLpFin_to_strictConvex_preservesTEAPairs_iff T hT0]
  constructor
  · rintro ⟨j₀, hj₀, hother⟩
    refine ⟨T (PiLp.single 1 j₀ (1 : ℝ)), hj₀, ?_⟩
    rcases (by fin_cases j₀ <;> simp : j₀ = 0 ∨ j₀ = 1) with rfl | rfl
    · refine Or.inl fun x ↦ ?_
      rw [piLp_clm_apply_eq_sum 1 T x, Fin.sum_univ_two, hother 1 (by decide), smul_zero, add_zero]
    · refine Or.inr fun x ↦ ?_
      rw [piLp_clm_apply_eq_sum 1 T x, Fin.sum_univ_two, hother 0 (by decide), smul_zero, zero_add]
  · rintro ⟨y, hy, h0 | h1⟩
    · refine ⟨0, fun h ↦ hy ?_, fun j hj ↦ ?_⟩
      · simpa [h0, PiLp.single_eq_same] using h
      · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · exact absurd rfl hj
        · simp [h0]
    · refine ⟨1, fun h ↦ hy ?_, fun j hj ↦ ?_⟩
      · simpa [h1, PiLp.single_eq_same] using h
      · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · simp [h1]
        · exact absurd rfl hj

end RealFinTwoTEA

end Papers.arxiv_2606_03281
