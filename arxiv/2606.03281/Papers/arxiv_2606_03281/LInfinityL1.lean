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

public import Papers.arxiv_2606_03281.LInfinity

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Parallel Pair Preservers from $\ell_\infty^n$ and $\ell_\infty$ to $\ell_1^m$ and $\ell_1$

Formalization of the $\ell_1$-target parallel-pair preserver results from Section 2 of Arpita
Mal, *Linear maps in $\mathcal{L}(\ell_p, \mathcal{Y})$
preserving parallel and TEA pairs* (`arXiv:2606.03281v1`).

## Main declarations

* `\label{lem-ngen}`, `\label{th-inf}`: $\ell_1$-sum factorization and rank-one criteria for
  maps into $\ell_1^m$ and $\ell_1$ (for `3 ≤ n` or infinite-dimensional $\ell_\infty$).
* `\label{lem-ninv}`, `\label{th-ncomp}`: non-bijectivity (`m = 2`) and `rank ≤ 1`
  characterization for complex $\ell_\infty^2 \to \ell_1^m / \ell_1$ parallel pair preservers.

## Source correspondence

- `\label{lem-ngen}`: `preservesParallelPairs_withLp_one_projections`.
- `\label{th-inf}`: `piLpTop_to_piLpOne_decomp_of_preservesParallelPairs`,
  `piLpTop_to_lpOne_decomp_of_preservesParallelPairs`,
  `lpTop_to_piLpOne_decomp_of_preservesParallelPairs`,
  `lpTop_to_lpOne_decomp_of_preservesParallelPairs`,
  `piLpTop_to_piLpOne_preservesParallelPairs_iff`, `piLpTop_to_lpOne_preservesParallelPairs_iff`,
  `lpTop_to_piLpOne_preservesParallelPairs_iff`, `lpTop_to_lpOne_preservesParallelPairs_iff`.
- `\label{lem-ninv}`: `piLpTop_finTwo_to_piLpOne_finTwo_not_bijective_of_preservesParallelPairs`.
- `\label{th-ncomp}`: `piLpTop_finTwo_complex_to_piLpOne_preservesParallelPairs_iff`,
  `piLpTop_finTwo_complex_to_lpOne_preservesParallelPairs_iff`.

## Formalization Notes

None in the results formalized in this file.
-/

public section

open Filter NormedSpace Set Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2606_03281

/-! ### Private algebraic and subspace helpers -/

section PrivateHelpers

private lemma star_mul_self_eq_norm_sq' {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) :
    star a * a = ((‖a‖ ^ 2 : ℝ) : 𝕜) := by
  apply RCLike.ext <;> simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.mul_im,
    RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
  ring

private lemma isParallelPair_submodule' {𝕜 Y : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {M : Submodule 𝕜 Y}
    {u v : M} (h : IsParallelPair 𝕜 (u : Y) (v : Y)) : IsParallelPair 𝕜 u v := by
  rw [isParallelPair_def] at h ⊢; exact h

private lemma not_linearIndependent_two_of_rank_le_one' {𝕜 Y : Type*} [Ring 𝕜]
    [StrongRankCondition 𝕜] [AddCommGroup Y] [Module 𝕜 Y] (M : Submodule 𝕜 Y)
    (hrank : Module.rank 𝕜 M ≤ 1) {u v : Y} (hu : u ∈ M) (hv : v ∈ M) :
    ¬ LinearIndependent 𝕜 ![u, v] := fun hli ↦ by
  let w : Fin 2 → M := fun k ↦ ⟨![u, v] k, by fin_cases k <;> assumption⟩
  have hcomp : LinearIndependent 𝕜 (Submodule.subtype M ∘ w) := by
    convert hli using 1; ext k; fin_cases k <;> rfl
  exact not_le_of_gt ((by norm_num : (1 : Cardinal) < 2).trans_le
    (by simpa using (hcomp.of_comp (Submodule.subtype M)).cardinal_lift_le_rank)) hrank

end PrivateHelpers

/-! ### Lemma `lem-ngen` and Theorem `th-inf`: $\ell_1$-sum factorization -/

section LemNgenThInf

/-- If `T : X → WithLp 1 (Y × Z)` preserves parallel pairs, then both coordinate projections
preserve parallel pairs. -/
theorem preservesParallelPairs_withLp_one_projections {𝕜 X Y Z : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] {T : X → WithLp 1 (Y × Z)}
    (hT : PreservesParallelPairs 𝕜 T) :
    PreservesParallelPairs 𝕜 (fun x ↦ (T x).fst) ∧
      PreservesParallelPairs 𝕜 (fun x ↦ (T x).snd) := by
  rw [preservesParallelPairs_def] at hT
  refine ⟨(preservesParallelPairs_def 𝕜).mpr fun x w hxw ↦ ?_,
    (preservesParallelPairs_def 𝕜).mpr fun x w hxw ↦ ?_⟩ <;>
  · obtain ⟨μ, hμ, h₁, h₂⟩ := WithLp.isParallelPair_one_iff.mp (hT x w hxw)
    first | exact isParallelPair_def.mpr ⟨μ, hμ, h₁⟩ | exact isParallelPair_def.mpr ⟨μ, hμ, h₂⟩

private def l1SumInclusion {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (V W : Submodule 𝕜 Y) (hnorm : ∀ (v : V) (w : W), ‖(v : Y) + (w : Y)‖ = ‖v‖ + ‖w‖) :
    WithLp 1 (V × W) →ₗᵢ[𝕜] Y where
  toFun p := (p.fst : Y) + (p.snd : Y)
  map_add' p q := by simp [WithLp.add_fst, WithLp.add_snd]; abel
  map_smul' c p := by simp [WithLp.smul_fst, WithLp.smul_snd]
  norm_map' p := by rw [WithLp.prod_norm_eq_of_L1]; exact hnorm p.fst p.snd

private lemma l1_decomp_aux {𝕜 X Y κ : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (yCoord : Y →ₗ[𝕜] (κ → 𝕜))
    (h_y_inj : Function.Injective yCoord)
    (h_y_add : ∀ v w : Y, (∀ i : κ, yCoord v i = 0 ∨ yCoord w i = 0) → ‖v + w‖ = ‖v‖ + ‖w‖)
    (h_y_par : ∀ v w : Y, IsParallelPair 𝕜 v w → ∃ μ : 𝕜, ‖μ‖ = 1 ∧
      ∀ i : κ, μ * (star (yCoord v i) * yCoord w i) = ((‖yCoord v i‖ * ‖yCoord w i‖ : ℝ) : 𝕜))
    (evalY : κ → StrongDual 𝕜 Y) (h_eval : ∀ i y, evalY i y = yCoord y i)
    {T : X →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T) (x : X) (hx_ne : x ≠ 0)
    (hx_par : ∀ z : X, IsParallelPair 𝕜 x z)
    (h_ncom : ∀ (W : Submodule 𝕜 Y) (S : X →L[𝕜] W),
      LinearMap.ker S.toLinearMap ≠ ⊥ → PreservesParallelPairs 𝕜 S → S.toLinearMap.rank ≤ 1) :
    ∃ (V W : Submodule 𝕜 Y) (ι : WithLp 1 (V × W) →ₗᵢ[𝕜] Y)
      (T₁ : X →L[𝕜] V) (T₂ : X →L[𝕜] W),
      (∀ v w, ι (WithLp.toLp 1 (v, w)) = (v : Y) + (w : Y)) ∧
      (∀ z, T z = ι (WithLp.toLp 1 (T₁ z, T₂ z))) ∧
      T₁.toLinearMap.rank ≤ 1 ∧ T₂.toLinearMap.rank ≤ 1 := by
  by_cases hTx0 : T x = 0
  · let topInv : Y →L[𝕜] (⊤ : Submodule 𝕜 Y) :=
      { toFun := fun y ↦ ⟨y, trivial⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, cont := continuous_id.subtype_mk _ }
    let ι0 := l1SumInclusion (⊥ : Submodule 𝕜 Y) (⊤ : Submodule 𝕜 Y) fun v _ ↦ by
      have hv : (v : Y) = 0 := (Submodule.mem_bot 𝕜).mp v.2
      rw [hv, zero_add, norm_eq_zero.mpr (Subtype.ext hv), zero_add]; rfl
    exact ⟨⊥, ⊤, ι0, 0, topInv.comp T, (fun _ _ ↦ rfl),
      (fun z ↦ by change T z = 0 + (T z : Y); simp), by simp,
      h_ncom ⊤ (topInv.comp T)
        (fun hbot ↦ hx_ne ((Submodule.eq_bot_iff _).mp hbot x (Subtype.ext hTx0)))
        ((preservesParallelPairs_def 𝕜).mpr fun a b hab ↦
          isParallelPair_submodule' ((preservesParallelPairs_def 𝕜).mp hT a b hab))⟩
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : κ, yCoord (T x) j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hTx0 (h_y_inj (by ext i; simp [h0 i]))
    let V : Submodule 𝕜 Y := Submodule.span 𝕜 {T x}
    let W : Submodule 𝕜 Y :=
      { carrier := {y : Y | ∀ i : κ, yCoord (T x) i ≠ 0 → yCoord y i = 0}
        zero_mem' := fun _ _ ↦ by simp, add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
        smul_mem' := fun _ _ ha i hi ↦ by simp [ha i hi] }
    let ι := l1SumInclusion V W fun v w ↦ h_y_add v.1 w.1 fun i ↦
      if hi : yCoord (T x) i = 0 then Or.inl <| by
        rcases Submodule.mem_span_singleton.mp v.2 with ⟨c, hc⟩
        rw [← hc, map_smul, Pi.smul_apply, smul_eq_mul, hi, mul_zero]
      else Or.inr (w.2 i hi)
    let f₁ : StrongDual 𝕜 X := (yCoord (T x) j₀)⁻¹ • (evalY j₀).comp T
    have hf₁_x : f₁ x = 1 := by
      change (yCoord (T x) j₀)⁻¹ * evalY j₀ (T x) = 1; rw [h_eval j₀, inv_mul_cancel₀ hj₀]
    let a : κ → 𝕜 := fun i ↦ yCoord (T x) i
    have h_prop : ∀ z : X, ∀ k : κ, a k ≠ 0 → yCoord (T z) k = f₁ z * a k := fun z ↦ by
      let b : κ → 𝕜 := fun i ↦ yCoord (T z) i
      obtain ⟨μ, hμ, hpar_z⟩ :=
        h_y_par (T x) (T z) ((preservesParallelPairs_def 𝕜).mp hT x z (hx_par z))
      have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; exact one_ne_zero)
      have h_scale : ∀ (w : X) (ν : 𝕜), (∀ i, ν * (star (a i) * yCoord (T w) i) =
            ((‖a i‖ * ‖yCoord (T w) i‖ : ℝ) : 𝕜)) → ∀ i, a i ≠ 0 →
          ((‖a i‖ : ℝ) : 𝕜) * (ν * yCoord (T w) i) = ((‖yCoord (T w) i‖ : ℝ) : 𝕜) * a i :=
        fun w ν hpar_w i hi ↦
          mul_left_cancel₀ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)) <| by
            have h := congrArg (a i * ·) (hpar_w i)
            rw [show a i * (ν * (star (a i) * yCoord (T w) i)) =
              (star (a i) * a i) * (ν * yCoord (T w) i) by ring, star_mul_self_eq_norm_sq'] at h
            push_cast at h ⊢; linear_combination h
      have h_cross : ∀ j k : κ, a j ≠ 0 → a k ≠ 0 → ‖a k‖ * ‖b j‖ = ‖a j‖ * ‖b k‖ :=
        fun j k hj hk ↦ by
          let u : X := ((‖b j‖ + ‖b k‖ : ℝ) : 𝕜) • x - ((‖a j‖ + ‖a k‖ : ℝ) : 𝕜) • (μ • z)
          obtain ⟨ν, _, hpar_u⟩ :=
            h_y_par (T x) (T u) ((preservesParallelPairs_def 𝕜).mp hT x u (hx_par u))
          set ξ : ℝ := ‖a k‖ * ‖b j‖ - ‖a j‖ * ‖b k‖
          have h_par_nu : ∀ i : κ, a i ≠ 0 → ∀ s₁ : ℝ,
              ‖a i‖ * (‖b j‖ + ‖b k‖) - (‖a j‖ + ‖a k‖) * ‖b i‖ = s₁ →
              ν * (s₁ : 𝕜) = ((|s₁| : ℝ) : 𝕜) := fun i hi s₁ hdiff ↦ by
            have hmul : ((‖a i‖ : ℝ) : 𝕜) * yCoord (T u) i = (s₁ : 𝕜) * a i := by
              have hu_i : yCoord (T u) i = ((‖b j‖ + ‖b k‖ : ℝ) : 𝕜) * a i -
                  ((‖a j‖ + ‖a k‖ : ℝ) : 𝕜) * (μ * b i) := by
                simp only [u, a, b, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              have hsc := congrArg (((‖a j‖ + ‖a k‖ : ℝ) : 𝕜) * ·) (h_scale z μ hpar_z i hi)
              rw [hu_i, ← hdiff]; push_cast at hsc ⊢; linear_combination -hsc
            have hnorm_eq : ‖a i‖ * ‖yCoord (T u) i‖ = |s₁| * ‖a i‖ := by
              simpa [norm_mul, RCLike.norm_ofReal] using congrArg norm hmul
            have hpi := congrArg (((‖a i‖ : ℝ) : 𝕜) * ·) (hpar_u i)
            rw [show ((‖a i‖ : ℝ) : 𝕜) * (ν * (star (a i) * yCoord (T u) i)) =
                  (ν * (s₁ : 𝕜)) * (star (a i) * a i) by
                    linear_combination ν * star (a i) * hmul,
                star_mul_self_eq_norm_sq', ← RCLike.ofReal_mul, hnorm_eq] at hpi
            exact mul_right_cancel₀ (pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr
              (norm_ne_zero_iff.mpr hi))) (by push_cast at hpi ⊢; linear_combination hpi)
          have hadd := congrArg RCLike.re (congrArg₂ (· + ·)
            (h_par_nu j hj (-ξ) (by dsimp [ξ]; ring)) (h_par_nu k hk ξ (by dsimp [ξ]; ring)))
          rw [show ν * ((-ξ : ℝ) : 𝕜) + ν * ((ξ : ℝ) : 𝕜) = 0 by push_cast; ring, map_zero,
            ← RCLike.ofReal_add, RCLike.ofReal_re] at hadd
          exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg ξ, abs_neg ξ]))
      intro k hk
      have hcr := congrArg (fun r : ℝ ↦ (r : 𝕜)) (h_cross j₀ k hj₀ hk)
      rw [RCLike.ofReal_mul, RCLike.ofReal_mul] at hcr
      have h_rel_k : ((‖a j₀‖ : ℝ) : 𝕜) * (μ * b k) = ((‖b j₀‖ : ℝ) : 𝕜) * a k :=
        mul_left_cancel₀ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)) <| by
          linear_combination ((‖a j₀‖ : ℝ) : 𝕜) * h_scale z μ hpar_z k hk - a k * hcr
      have h_prop_0 : b k * a j₀ = b j₀ * a k := sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination a j₀ * h_rel_k - a k * h_scale z μ hpar_z j₀ hj₀)).resolve_left
        (mul_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj₀)) hμ_ne))
      have hf1z : f₁ z = b j₀ * (a j₀)⁻¹ := by
        change (a j₀)⁻¹ * evalY j₀ (T z) = _; rw [h_eval j₀, mul_comm]
      rw [hf1z]; change b k = b j₀ * (a j₀)⁻¹ * a k
      rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ hj₀]; exact h_prop_0
    let T₁ : X →L[𝕜] V :=
      f₁.smulRight (⟨T x, Submodule.subset_span (Set.mem_singleton (T x))⟩ : V)
    let T₂ : X →L[𝕜] W :=
      { toFun := fun z ↦ ⟨T z - (T₁ z : Y), fun i hi ↦ by
          change yCoord (T z - f₁ z • T x) i = 0
          rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          exact sub_eq_zero.mpr (h_prop z i hi)⟩
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun c a ↦ Subtype.ext (by simp [map_smul, smul_sub])
        cont := (T.continuous.sub (continuous_subtype_val.comp T₁.continuous)).subtype_mk _ }
    have hT_eq : ∀ z, T z = ι (WithLp.toLp 1 (T₁ z, T₂ z)) := fun z ↦ by
      change T z = (T₁ z : Y) + (T z - (T₁ z : Y)); abel
    have hT_pair : PreservesParallelPairs 𝕜 (fun z ↦ WithLp.toLp 1 (T₁ z, T₂ z)) :=
      (preservesParallelPairs_def 𝕜).mpr fun a b hab ↦ by
        rw [← ι.isParallelPair_iff, ← hT_eq a, ← hT_eq b]
        exact (preservesParallelPairs_def 𝕜).mp hT a b hab
    exact ⟨V, W, ι, T₁, T₂, (fun _ _ ↦ rfl), hT_eq,
      rank_le_one_iff_exists_strongDual_smul.mpr ⟨f₁, ⟨T x,
        Submodule.subset_span (Set.mem_singleton (T x))⟩, fun _ ↦ rfl⟩,
      h_ncom W T₂ (fun hbot ↦ hx_ne ((Submodule.eq_bot_iff _).mp hbot x (Subtype.ext (by
        change T x - f₁ x • T x = 0; rw [hf₁_x, one_smul, sub_self]))))
        (preservesParallelPairs_withLp_one_projections hT_pair).2⟩

private lemma rank_le_one_of_isometric_l1_decomp_of_rank_ge_three {𝕜 X Y : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (h3 : (3 : Cardinal) ≤ Module.rank 𝕜 X) {T : X →L[𝕜] Y}
    (hdecomp : ∃ (V W : Submodule 𝕜 Y) (ι : WithLp 1 (V × W) →ₗᵢ[𝕜] Y)
      (T₁ : X →L[𝕜] V) (T₂ : X →L[𝕜] W),
      (∀ v w, ι (WithLp.toLp 1 (v, w)) = (v : Y) + (w : Y)) ∧
      (∀ z, T z = ι (WithLp.toLp 1 (T₁ z, T₂ z))) ∧
      T₁.toLinearMap.rank ≤ 1 ∧ T₂.toLinearMap.rank ≤ 1)
    (h_ncom : LinearMap.ker T.toLinearMap ≠ ⊥ → T.toLinearMap.rank ≤ 1) :
    T.toLinearMap.rank ≤ 1 := by
  obtain ⟨V, W, ι, T₁, T₂, _, hT_eq, hr1, hr2⟩ := hdecomp
  obtain ⟨f₁, _, hT₁⟩ := rank_le_one_iff_exists_strongDual_smul.mp hr1
  obtain ⟨f₂, _, hT₂⟩ := rank_le_one_iff_exists_strongDual_smul.mp hr2
  let F : X →ₗ[𝕜] (𝕜 × 𝕜) := f₁.toLinearMap.prod f₂.toLinearMap
  have hkerF : LinearMap.ker F ≠ ⊥ := fun hbot ↦ by
    have hinj := F.lift_rank_le_of_injective (LinearMap.ker_eq_bot.mp hbot)
    have h2 : Module.rank 𝕜 (𝕜 × 𝕜) = 2 := by
      rw [← Module.finrank_eq_rank, Module.finrank_prod, Module.finrank_self]; norm_num
    have hle := (Cardinal.lift_le.mpr h3).trans hinj
    rw [h2, Cardinal.lift_ofNat, Cardinal.lift_ofNat] at hle; norm_num at hle
  refine h_ncom fun hbot ↦ hkerF ((Submodule.eq_bot_iff _).mpr fun x hx ↦
    (Submodule.eq_bot_iff _).mp hbot x ?_)
  have hmx : f₁ x = 0 ∧ f₂ x = 0 := Prod.ext_iff.mp (LinearMap.mem_ker.mp hx)
  change T x = 0; rw [hT_eq, hT₁ x, hT₂ x, hmx.1, hmx.2, zero_smul, zero_smul]; exact map_zero ι

private lemma piLpTop_ones_isParallelPair {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    let x₀ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := WithLp.toLp ∞ (fun _ ↦ 1)
    x₀ ≠ 0 ∧ ∀ z : PiLp ∞ (fun _ : Fin n ↦ 𝕜), IsParallelPair 𝕜 x₀ z := by
  let x₀ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := WithLp.toLp ∞ (fun _ ↦ 1)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun h ↦ by simpa [x₀] using congrArg (· ⟨0, hn⟩) h, fun z ↦ ?_⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j : Fin n ↦ ‖z j‖
  have h1 : ‖x₀‖ = 1 := by rw [PiLp.norm_eq_ciSup]; simp [x₀]
  exact PiLp.isParallelPair_top_rclike_iff.mpr ⟨i, by simp [x₀, h1],
    le_antisymm (PiLp.norm_apply_le z i) (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le hi)⟩

private lemma lpTop_ones_isParallelPair {𝕜 : Type*} [RCLike 𝕜] :
    let x₀ : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, fun _ ⟨_, h⟩ ↦ h ▸ by simp⟩⟩
    x₀ ≠ 0 ∧ ∀ z : lp (fun _ : ℕ ↦ 𝕜) ∞, IsParallelPair 𝕜 x₀ z := by
  let x₀ : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, fun _ ⟨_, h⟩ ↦ h ▸ by simp⟩⟩
  exact ⟨fun h ↦ by have := congrArg (fun u : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ u 0) h; simp at this,
    lp.isParallelPair_top_of_forall_norm_eq_one fun _ ↦ norm_one⟩

private def piLpOneCoord (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    PiLp 1 (fun _ : Fin m ↦ 𝕜) →ₗ[𝕜] (Fin m → 𝕜) :=
  ⟨⟨fun y i ↦ y i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def lpOneCoord (𝕜 : Type*) [RCLike 𝕜] : lp (fun _ : ℕ ↦ 𝕜) 1 →ₗ[𝕜] (ℕ → 𝕜) :=
  ⟨⟨fun y i ↦ y i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma piLpOne_disjoint_norm_add {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v w : PiLp 1 (fun _ : Fin m ↦ 𝕜)) (h : ∀ i : Fin m, v i = 0 ∨ w i = 0) :
    ‖v + w‖ = ‖v‖ + ‖w‖ := by
  rw [← isTEAPair_def, PiLp.isTEAPair_one_iff]; intro i; rcases h i with hi | hi <;> simp [hi]

private lemma lpOne_disjoint_norm_add {𝕜 : Type*} [RCLike 𝕜]
    (v w : lp (fun _ : ℕ ↦ 𝕜) 1) (h : ∀ i : ℕ, v i = 0 ∨ w i = 0) :
    ‖v + w‖ = ‖v‖ + ‖w‖ := by
  rw [← isTEAPair_def, lp.isTEAPair_one_iff]; intro i; rcases h i with hi | hi <;> simp [hi]

private def piLpOne_eval {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) (i : Fin m) :
    StrongDual 𝕜 (PiLp 1 (fun _ : Fin m ↦ 𝕜)) :=
  (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 1 𝕜 _).toContinuousLinearMap

private noncomputable def lpOne_eval {𝕜 : Type*} [RCLike 𝕜] (i : ℕ) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
  LinearMap.mkContinuous ⟨⟨fun y ↦ y i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun y ↦ by
    change ‖y i‖ ≤ 1 * ‖y‖; rw [one_mul]; exact lp.norm_apply_le_norm (by simp) y i

private lemma rank_piLp_ge_three {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 3 ≤ n) :
    (3 : Cardinal) ≤ Module.rank 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) := by
  have hfin : Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) = n := by
    simpa using (PiLp.continuousLinearEquiv ∞ 𝕜 (fun _ : Fin n ↦ 𝕜)).toLinearEquiv.finrank_eq
  rw [← Module.finrank_eq_rank, hfin]; exact_mod_cast hn

private lemma rank_lp_ge_three {𝕜 : Type*} [RCLike 𝕜] :
    (3 : Cardinal) ≤ Module.rank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  have hv : LinearIndependent 𝕜
      (fun i : Fin 3 ↦ (lp.single ∞ i.1 (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) ∞)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hi := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ f i.1) hg
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [lp.single_apply_ne ∞ (j : ℕ) 1 (fun h ↦ hji (Fin.ext h.symm)), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)] at hi
    simpa [lp.single_apply_self] using hi
  simpa using hv.cardinal_lift_le_rank

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every parallel pair preserver `T : ℓ_∞^n → ℓ₁^m` (`2 ≤ n`) factors isometrically through
`V ⊕₁ W` for subspaces `V, W` with rank-at-most-one projections (`\label{th-inf}(1)`). -/
theorem piLpTop_to_piLpOne_decomp_of_preservesParallelPairs {n m : ℕ} (hn : 2 ≤ n)
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜)}
    (hT : PreservesParallelPairs 𝕜 T) :
    ∃ (V W : Submodule 𝕜 (PiLp 1 (fun _ : Fin m ↦ 𝕜)))
      (ι : WithLp 1 (V × W) →ₗᵢ[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜))
      (T₁ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] V)
      (T₂ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] W),
      (∀ v w, ι (WithLp.toLp 1 (v, w)) = (v : PiLp 1 (fun _ : Fin m ↦ 𝕜)) + w) ∧
      (∀ z, T z = ι (WithLp.toLp 1 (T₁ z, T₂ z))) ∧
      T₁.toLinearMap.rank ≤ 1 ∧ T₂.toLinearMap.rank ≤ 1 := by
  obtain ⟨hx0, hxpar⟩ := piLpTop_ones_isParallelPair (𝕜 := 𝕜) (by omega : 1 ≤ n)
  exact l1_decomp_aux (piLpOneCoord 𝕜 m) (fun _ _ h ↦ PiLp.ext fun i ↦ congrFun h i)
    piLpOne_disjoint_norm_add (fun _ _ h ↦ PiLp.isParallelPair_one_rclike_iff.mp h)
    (piLpOne_eval m) (fun _ _ ↦ rfl) hT _ hx0 hxpar fun W S hker hS ↦
      (piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hn hker).mp hS

/-- Every parallel pair preserver `T : ℓ_∞^n → ℓ₁` (`2 ≤ n`) factors isometrically through
`V ⊕₁ W` for subspaces `V, W` with rank-at-most-one projections (`\label{th-inf}(1)`). -/
theorem piLpTop_to_lpOne_decomp_of_preservesParallelPairs {n : ℕ} (hn : 2 ≤ n)
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1}
    (hT : PreservesParallelPairs 𝕜 T) :
    ∃ (V W : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
      (ι : WithLp 1 (V × W) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1)
      (T₁ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] V)
      (T₂ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] W),
      (∀ v w, ι (WithLp.toLp 1 (v, w)) = (v : lp (fun _ : ℕ ↦ 𝕜) 1) + w) ∧
      (∀ z, T z = ι (WithLp.toLp 1 (T₁ z, T₂ z))) ∧
      T₁.toLinearMap.rank ≤ 1 ∧ T₂.toLinearMap.rank ≤ 1 := by
  obtain ⟨hx0, hxpar⟩ := piLpTop_ones_isParallelPair (𝕜 := 𝕜) (by omega : 1 ≤ n)
  exact l1_decomp_aux (lpOneCoord 𝕜) (fun _ _ h ↦ lp.ext h) lpOne_disjoint_norm_add
    (fun _ _ h ↦ lp.isParallelPair_one_rclike_iff.mp h) (lpOne_eval (𝕜 := 𝕜)) (fun _ _ ↦ rfl)
    hT _ hx0 hxpar fun W S hker hS ↦
      (piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hn hker).mp hS

/-- Every parallel pair preserver `T : ℓ_∞ → ℓ₁^m` factors isometrically through `V ⊕₁ W` for
subspaces `V, W` with rank-at-most-one projections (`\label{th-inf}(1)`). -/
theorem lpTop_to_piLpOne_decomp_of_preservesParallelPairs {m : ℕ}
    {T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜)}
    (hT : PreservesParallelPairs 𝕜 T) :
    ∃ (V W : Submodule 𝕜 (PiLp 1 (fun _ : Fin m ↦ 𝕜)))
      (ι : WithLp 1 (V × W) →ₗᵢ[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜))
      (T₁ : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] V)
      (T₂ : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] W),
      (∀ v w, ι (WithLp.toLp 1 (v, w)) = (v : PiLp 1 (fun _ : Fin m ↦ 𝕜)) + w) ∧
      (∀ z, T z = ι (WithLp.toLp 1 (T₁ z, T₂ z))) ∧
      T₁.toLinearMap.rank ≤ 1 ∧ T₂.toLinearMap.rank ≤ 1 := by
  obtain ⟨hx0, hxpar⟩ := lpTop_ones_isParallelPair (𝕜 := 𝕜)
  exact l1_decomp_aux (piLpOneCoord 𝕜 m) (fun _ _ h ↦ PiLp.ext fun i ↦ congrFun h i)
    piLpOne_disjoint_norm_add (fun _ _ h ↦ PiLp.isParallelPair_one_rclike_iff.mp h)
    (piLpOne_eval m) (fun _ _ ↦ rfl) hT _ hx0 hxpar fun W S hker hS ↦
      (lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hker).mp hS

/-- Every parallel pair preserver `T : ℓ_∞ → ℓ₁` factors isometrically through `V ⊕₁ W` for
subspaces `V, W` with rank-at-most-one projections (`\label{th-inf}(1)`). -/
theorem lpTop_to_lpOne_decomp_of_preservesParallelPairs
    {T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1}
    (hT : PreservesParallelPairs 𝕜 T) :
    ∃ (V W : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
      (ι : WithLp 1 (V × W) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1)
      (T₁ : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] V)
      (T₂ : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] W),
      (∀ v w, ι (WithLp.toLp 1 (v, w)) = (v : lp (fun _ : ℕ ↦ 𝕜) 1) + w) ∧
      (∀ z, T z = ι (WithLp.toLp 1 (T₁ z, T₂ z))) ∧
      T₁.toLinearMap.rank ≤ 1 ∧ T₂.toLinearMap.rank ≤ 1 := by
  obtain ⟨hx0, hxpar⟩ := lpTop_ones_isParallelPair (𝕜 := 𝕜)
  exact l1_decomp_aux (lpOneCoord 𝕜) (fun _ _ h ↦ lp.ext h) lpOne_disjoint_norm_add
    (fun _ _ h ↦ lp.isParallelPair_one_rclike_iff.mp h) (lpOne_eval (𝕜 := 𝕜)) (fun _ _ ↦ rfl)
    hT _ hx0 hxpar fun W S hker hS ↦
      (lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hker).mp hS

/-- A bounded linear map `T : ℓ_∞^n → ℓ₁^m` (`3 ≤ n`) preserves parallel pairs if and only if
`rank(T) ≤ 1` (`\label{th-inf}(2)`). -/
theorem piLpTop_to_piLpOne_preservesParallelPairs_iff {n m : ℕ} (hn : 3 ≤ n)
    (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜)) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 :=
  ⟨fun hT ↦ rank_le_one_of_isometric_l1_decomp_of_rank_ge_three (rank_piLp_ge_three hn)
    (piLpTop_to_piLpOne_decomp_of_preservesParallelPairs (by omega : 2 ≤ n) hT)
    fun hker ↦ (piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot
      (by omega : 2 ≤ n) hker).mp hT, preservesParallelPairs_of_rank_le_one⟩

/-- A bounded linear map `T : ℓ_∞^n → ℓ₁` (`3 ≤ n`) preserves parallel pairs if and only if
`rank(T) ≤ 1` (`\label{th-inf}(2)`). -/
theorem piLpTop_to_lpOne_preservesParallelPairs_iff {n : ℕ} (hn : 3 ≤ n)
    (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 :=
  ⟨fun hT ↦ rank_le_one_of_isometric_l1_decomp_of_rank_ge_three (rank_piLp_ge_three hn)
    (piLpTop_to_lpOne_decomp_of_preservesParallelPairs (by omega : 2 ≤ n) hT)
    fun hker ↦ (piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot
      (by omega : 2 ≤ n) hker).mp hT, preservesParallelPairs_of_rank_le_one⟩

/-- A bounded linear map `T : ℓ_∞ → ℓ₁^m` preserves parallel pairs if and only if `rank(T) ≤ 1`
(`\label{th-inf}(2)`). -/
theorem lpTop_to_piLpOne_preservesParallelPairs_iff {m : ℕ}
    (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜)) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 :=
  ⟨fun hT ↦ rank_le_one_of_isometric_l1_decomp_of_rank_ge_three rank_lp_ge_three
    (lpTop_to_piLpOne_decomp_of_preservesParallelPairs hT)
    fun hker ↦ (lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hker).mp hT,
    preservesParallelPairs_of_rank_le_one⟩

/-- A bounded linear map `T : ℓ_∞ → ℓ₁` preserves parallel pairs if and only if `rank(T) ≤ 1`
(`\label{th-inf}(2)`). -/
theorem lpTop_to_lpOne_preservesParallelPairs_iff
    (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 :=
  ⟨fun hT ↦ rank_le_one_of_isometric_l1_decomp_of_rank_ge_three rank_lp_ge_three
    (lpTop_to_lpOne_decomp_of_preservesParallelPairs hT)
    fun hker ↦ (lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hker).mp hT,
    preservesParallelPairs_of_rank_le_one⟩

end LemNgenThInf

/-! ### Lemma `lem-ninv` and Theorem `th-ncomp`: complex $\ell_\infty^2$ domain -/

section ComplexFinTwo

private lemma piLp_finTwo_li {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    LinearIndependent ℂ ![(WithLp.toLp ∞ ![a, b] : PiLp ∞ (fun _ : Fin 2 ↦ ℂ)),
      (WithLp.toLp ∞ ![c, d] : PiLp ∞ (fun _ : Fin 2 ↦ ℂ))] := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  have h0 := congrArg (fun z : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) ↦ z 0) hg
  have h1 := congrArg (fun z : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) ↦ z 1) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  have hg0 : g 0 = 0 := (mul_eq_zero.mp (by linear_combination d * h0 - c * h1)).resolve_left hdet
  have hg1 : g 1 = 0 := (mul_eq_zero.mp (by linear_combination a * h1 - b * h0)).resolve_left hdet
  fin_cases j <;> first | exact hg0 | exact hg1

private lemma isParallelPair_top_finTwo_of_unit {x : PiLp ∞ (fun _ : Fin 2 ↦ ℂ)}
    (hx : ∀ i, ‖x i‖ = 1) (y : PiLp ∞ (fun _ : Fin 2 ↦ ℂ)) : IsParallelPair ℂ x y := by
  have hx_norm : ‖x‖ = 1 := by rw [PiLp.norm_eq_ciSup]; simp [hx]
  obtain ⟨i, hi⟩ := Finite.exists_max fun j : Fin 2 ↦ ‖y j‖
  exact PiLp.isParallelPair_top_rclike_iff.mpr ⟨i, by rw [hx i, hx_norm],
    le_antisymm (PiLp.norm_apply_le y i) (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le hi)⟩

/-- Over `ℂ`, no parallel pair preserver `T : ℓ_∞^2 → ℓ₁^2` is invertible. -/
theorem piLpTop_finTwo_to_piLpOne_finTwo_not_bijective_of_preservesParallelPairs
    {T : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin 2 ↦ ℂ)}
    (hT : PreservesParallelPairs ℂ T) : ¬ Function.Bijective T := by
  intro hbij
  have h_extreme : ∀ x : PiLp ∞ (fun _ : Fin 2 ↦ ℂ), (∀ i, ‖x i‖ = 1) →
      T x 0 = 0 ∨ T x 1 = 0 := fun x hx ↦ by
    by_contra hnz; push Not at hnz
    obtain ⟨y, hy⟩ := hbij.2 (WithLp.toLp 1 ![T x 0, -T x 1])
    have hpar_xy : IsParallelPair ℂ (T x) (WithLp.toLp 1 ![T x 0, -T x 1]) := by
      rw [← hy]
      exact (preservesParallelPairs_def ℂ).mp hT x y (isParallelPair_top_finTwo_of_unit hx y)
    obtain ⟨μ, _, hμ⟩ := PiLp.isParallelPair_one_rclike_iff.mp hpar_xy
    have h0 : μ * (star (T x 0) * T x 0) = ((‖T x 0‖ * ‖T x 0‖ : ℝ) : ℂ) := by simpa using hμ 0
    have h1 : μ * (star (T x 1) * (-T x 1)) = ((‖T x 1‖ * ‖-T x 1‖ : ℝ) : ℂ) := by
      simpa using hμ 1
    rw [star_mul_self_eq_norm_sq', ← sq] at h0
    rw [mul_neg, star_mul_self_eq_norm_sq', norm_neg, ← sq] at h1
    have hμ_pos : μ = 1 := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hnz.1))) (by linear_combination h0)
    have hμ_neg : μ = -1 := neg_eq_iff_eq_neg.mp (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hnz.2))) (by linear_combination h1))
    exact absurd (hμ_pos.symm.trans hμ_neg) (by norm_num)
  let v₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp ∞ ![1, 1]
  let v₁ : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp ∞ ![1, -1]
  let v₂ : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp ∞ ![1, Complex.I]
  have h_dep : ∀ a b : PiLp ∞ (fun _ : Fin 2 ↦ ℂ), ∀ k : Fin 2,
      T a k = 0 → T b k = 0 → ¬ LinearIndependent ℂ ![a, b] := fun a b k ha hb hli ↦ by
    let M : Submodule ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) :=
      Submodule.span ℂ ({PiLp.single 1 (1 - k) 1} : Set _)
    have hmem : ∀ z, T z k = 0 → T z ∈ M := fun z hz ↦ by
      rw [show T z = T z (1 - k) • PiLp.single 1 (1 - k) 1 from by
        ext j; fin_cases k <;> fin_cases j <;> simp_all]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    exact not_linearIndependent_two_of_rank_le_one' M
      (by simpa [M] using rank_span_le (R := ℂ) ({PiLp.single 1 (1 - k) 1} : Set _))
      (hmem a ha) (hmem b hb) (by
        convert hli.map' T.toLinearMap (LinearMap.ker_eq_bot.mpr hbij.1)
        ext j; fin_cases j <;> rfl)
  have hli01 : LinearIndependent ℂ ![v₀, v₁] := piLp_finTwo_li (by norm_num)
  have hli02 : LinearIndependent ℂ ![v₀, v₂] :=
    piLp_finTwo_li fun h ↦ by simpa using congrArg Complex.im h
  have hli12 : LinearIndependent ℂ ![v₁, v₂] :=
    piLp_finTwo_li fun h ↦ by simpa using congrArg Complex.im h
  rcases h_extreme v₀ (fun i ↦ by fin_cases i <;> simp [v₀]) with h0 | h0 <;>
    rcases h_extreme v₁ (fun i ↦ by fin_cases i <;> simp [v₁]) with h1 | h1 <;>
    rcases h_extreme v₂ (fun i ↦ by fin_cases i <;> simp [v₂]) with h2 | h2
  · exact h_dep v₀ v₁ 0 h0 h1 hli01
  · exact h_dep v₀ v₁ 0 h0 h1 hli01
  · exact h_dep v₀ v₂ 0 h0 h2 hli02
  · exact h_dep v₁ v₂ 1 h1 h2 hli12
  · exact h_dep v₁ v₂ 0 h1 h2 hli12
  · exact h_dep v₀ v₂ 1 h0 h2 hli02
  · exact h_dep v₀ v₁ 1 h0 h1 hli01
  · exact h_dep v₀ v₁ 1 h0 h1 hli01

private lemma rank_le_one_of_finTwo_complex_l1_decomp {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] Y} (hT : PreservesParallelPairs ℂ T)
    (hdecomp : ∃ (V W : Submodule ℂ Y) (ι : WithLp 1 (V × W) →ₗᵢ[ℂ] Y)
      (T₁ : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] V)
      (T₂ : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] W),
      (∀ v w, ι (WithLp.toLp 1 (v, w)) = (v : Y) + w) ∧
      (∀ z, T z = ι (WithLp.toLp 1 (T₁ z, T₂ z))) ∧
      T₁.toLinearMap.rank ≤ 1 ∧ T₂.toLinearMap.rank ≤ 1) :
    T.toLinearMap.rank ≤ 1 := by
  obtain ⟨V, W, ι, T₁, T₂, hι, hT_eq, hr1, hr2⟩ := hdecomp
  obtain ⟨f₁, z₁, hT₁⟩ := rank_le_one_iff_exists_strongDual_smul.mp hr1
  obtain ⟨f₂, z₂, hT₂⟩ := rank_le_one_iff_exists_strongDual_smul.mp hr2
  have h_one_zero : (∀ y, T₁ y = 0) ∨ (∀ y, T₂ y = 0) → T.toLinearMap.rank ≤ 1 := fun h ↦
    h.elim (fun h0 ↦ rank_le_one_iff_exists_strongDual_smul.mpr ⟨f₂, ι (WithLp.toLp 1 (0, z₂)),
        fun y ↦ by rw [hT_eq y, h0 y, hT₂ y, hι, hι]; simp⟩)
      (fun h0 ↦ rank_le_one_iff_exists_strongDual_smul.mpr ⟨f₁, ι (WithLp.toLp 1 (z₁, 0)),
        fun y ↦ by rw [hT_eq y, hT₁ y, h0 y, hι, hι]; simp⟩)
  by_cases hz₁ : z₁ = 0; · exact h_one_zero (Or.inl fun y ↦ by simp [hT₁ y, hz₁])
  by_cases hz₂ : z₂ = 0; · exact h_one_zero (Or.inr fun y ↦ by simp [hT₂ y, hz₂])
  by_cases hf₁ : f₁ = 0; · exact h_one_zero (Or.inl fun y ↦ by simp [hT₁ y, hf₁])
  by_cases hf₂ : f₂ = 0; · exact h_one_zero (Or.inr fun y ↦ by simp [hT₂ y, hf₂])
  let e₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := PiLp.single ∞ 0 1
  let e₁ : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := PiLp.single ∞ 1 1
  let a := f₁ e₀; let b := f₁ e₁; let c := f₂ e₀; let d := f₂ e₁
  have hfeval : ∀ (f : StrongDual ℂ (PiLp ∞ (fun _ : Fin 2 ↦ ℂ)))
      (y : PiLp ∞ (fun _ : Fin 2 ↦ ℂ)), f y = y 0 * f e₀ + y 1 * f e₁ := fun f y ↦ by
    rw [piLp_clm_apply_eq_sum ∞ f y, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul,
      mul_comm (y 0), mul_comm (y 1)]
  have hnz : ∀ f : StrongDual ℂ _, f ≠ 0 → f e₀ ≠ 0 ∨ f e₁ ≠ 0 := fun f hf ↦ by
    by_contra h0; push Not at h0; exact hf (by ext y; simp [hfeval f y, h0.1, h0.2])
  have hab : a ≠ 0 ∨ b ≠ 0 := hnz f₁ hf₁
  have hcd : c ≠ 0 ∨ d ≠ 0 := hnz f₂ hf₂
  obtain ⟨t, ht_norm, hfx1, hfx2⟩ : ∃ t : ℂ, ‖t‖ = 1 ∧ a + t * b ≠ 0 ∧ c + t * d ≠ 0 := by
    have huniq : ∀ {p q t₁ t₂ : ℂ}, p ≠ 0 ∨ q ≠ 0 → t₁ ≠ t₂ →
        p + t₁ * q = 0 → p + t₂ * q = 0 → False := by
      intro p q t₁ t₂ hpq hne h1 h2
      have hq : q = 0 :=
        (mul_eq_zero.mp (by linear_combination h1 - h2)).resolve_left (sub_ne_zero.mpr hne)
      exact hpq.elim (· (by simpa [hq] using h1)) (· hq)
    by_contra hall; push Not at hall
    have hbad : ∀ t : ℂ, ‖t‖ = 1 → a + t * b = 0 ∨ c + t * d = 0 := fun t ht ↦
      if h1 : a + t * b = 0 then Or.inl h1 else Or.inr (hall t ht h1)
    have hI1 : (1 : ℂ) ≠ Complex.I := fun h ↦ by simpa using congrArg Complex.im h
    have hI2 : (-1 : ℂ) ≠ Complex.I := fun h ↦ by simpa using congrArg Complex.im h
    rcases hbad 1 norm_one with h1 | h1 <;> rcases hbad (-1) (by simp) with h2 | h2 <;>
      rcases hbad Complex.I Complex.norm_I with h3 | h3 <;>
      first
      | exact huniq hab (by norm_num) h1 h2
      | exact huniq hab hI1 h1 h3
      | exact huniq hab hI2 h2 h3
      | exact huniq hcd (by norm_num) h1 h2
      | exact huniq hcd hI1 h1 h3
      | exact huniq hcd hI2 h2 h3
  let x : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp ∞ ![1, t]
  have hfx1' : f₁ x ≠ 0 := by simpa [hfeval f₁ x, x, a, b, mul_comm] using hfx1
  have hfx2' : f₂ x ≠ 0 := by simpa [hfeval f₂ x, x, c, d, mul_comm] using hfx2
  let μ₀ : ℂ := star (f₁ x) * f₂ x
  have hμ₀ : μ₀ ≠ 0 := mul_ne_zero (star_ne_zero.mpr hfx1') hfx2'
  have h_real_prod : ∀ y : PiLp ∞ (fun _ : Fin 2 ↦ ℂ), (μ₀ * (f₁ y * star (f₂ y))).im = 0 := by
    intro y
    have hpar_xy : IsParallelPair ℂ
        (WithLp.toLp 1 (T₁ x, T₂ x)) (WithLp.toLp 1 (T₁ y, T₂ y)) := by
      rw [← ι.isParallelPair_iff, ← hT_eq x, ← hT_eq y]
      exact (preservesParallelPairs_def ℂ).mp hT x y
        (isParallelPair_top_finTwo_of_unit (fun i ↦ by fin_cases i <;> simp [x, ht_norm]) y)
    obtain ⟨lam, hlam, h1, h2⟩ := WithLp.isParallelPair_one_iff.mp hpar_xy
    simp only [WithLp.toLp_fst] at h1; simp only [WithLp.toLp_snd] at h2
    have htea : ∀ {M : Submodule ℂ Y} (f : StrongDual ℂ _) {z : M}, z ≠ 0 →
        ‖f x • z + lam • (f y • z)‖ = ‖f x • z‖ + ‖f y • z‖ →
        star (f x) * (lam * f y) = ((‖f x‖ * ‖lam * f y‖ : ℝ) : ℂ) := fun {M} f {z} hz heq ↦ by
      rw [smul_smul, ← add_smul, norm_smul, norm_smul, norm_smul] at heq
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have htea' : IsTEAPair (f x) (lam * f y) := isTEAPair_def.mpr (by
        rw [norm_mul, hlam, one_mul]; nlinarith)
      simpa using isTEAPair_rclike_iff.mp htea'
    have hlhs : μ₀ * (f₁ y * star (f₂ y)) =
        (star (f₁ x) * (lam * f₁ y)) * star (star (f₂ x) * (lam * f₂ y)) := by
      have hlam_mul : lam * star lam = 1 := by
        rw [mul_comm, star_mul_self_eq_norm_sq', hlam]; norm_num
      rw [← one_mul (μ₀ * (f₁ y * star (f₂ y))), ← hlam_mul]
      simp only [μ₀, star_mul, star_star]; ring
    rw [hlhs, htea f₁ hz₁ (by simpa [hT₁] using h1), htea f₂ hz₂ (by simpa [hT₂] using h2),
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
  have he0_im : (μ₀ * (a * star c)).im = 0 := by simpa [e₀, a, c] using h_real_prod e₀
  have he1_im : (μ₀ * (b * star d)).im = 0 := by simpa [e₁, b, d] using h_real_prod e₁
  have hsum_im : (μ₀ * (b * star c) + μ₀ * (a * star d)).im = 0 := by
    have h := h_real_prod (e₀ + e₁)
    have hexp : μ₀ * ((a + b) * star (c + d)) = μ₀ * (a * star c) + μ₀ * (b * star d) +
        (μ₀ * (b * star c) + μ₀ * (a * star d)) := by simp only [star_add]; ring
    rwa [show f₁ (e₀ + e₁) = a + b from map_add f₁ _ _, show f₂ (e₀ + e₁) = c + d from
        map_add f₂ _ _, hexp, Complex.add_im, Complex.add_im, he0_im, he1_im, zero_add,
      zero_add] at h
  have hI_re : (μ₀ * (b * star c) - μ₀ * (a * star d)).re = 0 := by
    have h := h_real_prod (e₀ + Complex.I • e₁)
    have hexp : μ₀ * ((a + Complex.I * b) * star (c + Complex.I * d)) = μ₀ * (a * star c) +
        μ₀ * (b * star d) + Complex.I * (μ₀ * (b * star c) - μ₀ * (a * star d)) := by
      simp only [star_add, star_mul, show star Complex.I = -Complex.I by simp]
      linear_combination -μ₀ * b * star d * Complex.I_sq
    rwa [show f₁ (e₀ + Complex.I • e₁) = a + Complex.I * b by rw [map_add, map_smul, smul_eq_mul],
      show f₂ (e₀ + Complex.I • e₁) = c + Complex.I * d by rw [map_add, map_smul, smul_eq_mul],
      hexp, Complex.add_im, Complex.add_im, he0_im, he1_im, zero_add, zero_add, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h
  have hstar_rel : μ₀ * (a * star d) = star (μ₀ * (b * star c)) := by
    simp only [Complex.star_def] at hsum_im hI_re ⊢
    exact Complex.ext (by rw [Complex.conj_re]; rw [Complex.sub_re] at hI_re; linarith)
      (by rw [Complex.conj_im]; rw [Complex.add_im] at hsum_im; linarith)
  have h_det : a * d = b * c := by
    by_cases ha : a = 0
    · have hbc := (mul_eq_zero.mp (star_eq_zero.mp
        (by rw [← hstar_rel, ha, zero_mul, mul_zero]))).resolve_left hμ₀
      rw [ha, zero_mul]
      exact (mul_eq_zero.mp hbc).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [star_eq_zero.mp h])
    · by_cases hc : c = 0
      · rw [hc, mul_zero, star_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
          (by rw [hstar_rel, hc]; simp : μ₀ * (a * star d) = 0)).resolve_left hμ₀)).resolve_left
          ha), mul_zero]
      · have h1' : d * (star a * star μ₀) = μ₀ * (b * star c) := by
          simpa [star_mul, star_star, mul_comm, mul_assoc, mul_left_comm] using
            congrArg star hstar_rel
        have h2' : c * (star a * star μ₀) = μ₀ * (a * star c) := by
          simpa [star_mul, star_star, mul_comm, mul_assoc, mul_left_comm] using
            (Complex.conj_eq_iff_im).mpr he0_im
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -a * d * h2' + a * c * h1' :
            (μ₀ * (a * star c)) * (a * d - b * c) = 0)).resolve_left
          (mul_ne_zero hμ₀ (mul_ne_zero ha (star_ne_zero.mpr hc))))
  obtain ⟨α, hαc, hαd⟩ : ∃ α : ℂ, c = α * a ∧ d = α * b :=
    if ha : a = 0 then
      let hb := hab.resolve_left (not_not.mpr ha)
      ⟨d / b, by rw [ha, mul_zero]; exact (mul_eq_zero.mp
        (by rw [← h_det, ha, zero_mul])).resolve_left hb, by rw [div_mul_cancel₀ _ hb]⟩
    else ⟨c / a, by rw [div_mul_cancel₀ _ ha],
      calc d = (a * d) / a := (mul_div_cancel_left₀ d ha).symm
        _ = (b * c) / a := by rw [h_det]
        _ = (c / a) * b := by ring⟩
  have hα : ∀ y, f₂ y = α * f₁ y := fun y ↦ by
    rw [hfeval f₂ y, hfeval f₁ y]; change y 0 * c + y 1 * d = α * (y 0 * a + y 1 * b)
    rw [hαc, hαd]; ring
  refine rank_le_one_iff_exists_strongDual_smul.mpr
    ⟨f₁, ι (WithLp.toLp 1 (z₁, α • z₂)), fun y ↦ ?_⟩
  rw [hT_eq y, hT₁ y, hT₂ y, hα y, mul_comm α (f₁ y), ← smul_smul, hι, hι,
    Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul, smul_add]

/-- Over `ℂ`, a map `T : ℓ_∞^2 → ℓ₁^m` preserves parallel pairs if and only if `rank(T) ≤ 1`. -/
theorem piLpTop_finTwo_complex_to_piLpOne_preservesParallelPairs_iff {m : ℕ}
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin m ↦ ℂ)) :
    PreservesParallelPairs ℂ T ↔ T.toLinearMap.rank ≤ 1 :=
  ⟨fun hT ↦ rank_le_one_of_finTwo_complex_l1_decomp hT
    (piLpTop_to_piLpOne_decomp_of_preservesParallelPairs (by norm_num : 2 ≤ 2) hT),
    preservesParallelPairs_of_rank_le_one⟩

/-- Over `ℂ`, a map `T : ℓ_∞^2 → ℓ₁` preserves parallel pairs if and only if `rank(T) ≤ 1`. -/
theorem piLpTop_finTwo_complex_to_lpOne_preservesParallelPairs_iff
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1) :
    PreservesParallelPairs ℂ T ↔ T.toLinearMap.rank ≤ 1 :=
  ⟨fun hT ↦ rank_le_one_of_finTwo_complex_l1_decomp hT
    (piLpTop_to_lpOne_decomp_of_preservesParallelPairs (by norm_num : 2 ≤ 2) hT),
    preservesParallelPairs_of_rank_le_one⟩

end ComplexFinTwo

end Papers.arxiv_2606_03281
