module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeyi Xu and Long Chen, "Adaptive Accelerated Gradient Descent Methods for Convex Optimization",
arXiv:2601.19013v2 (2026-02-08), https://arxiv.org/abs/2601.19013. Original paper copyright (c) 2026
Zeyi Xu and Long Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_19013.CompositeA2GD

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Nonsmooth 2D Composite `A²GD` Benchmarks

Non-degenerate two-dimensional nonsmooth composite benchmarks (`h = anisoQuad`, `g = ‖·‖` on
`EuclideanSpace ℝ (Fin 2)`) instantiating the executable proximal solver `compA2gdInnerRun`,
single-inner-stage convergence (`compA2gd_single_inner_iter_conv`), strongly convex linear
convergence (`compA2gd_strongly_convex_linear_rate`), and multi-stage strongly convex complexity
(`compA2gd_strongly_convex_multistage_complexity`) from `Papers.arxiv_2601_19013.CompositeA2GD`.

## Main declarations

- `strongConvexOn_anisoQuad_add_norm`, `isMinOn_anisoQuad_add_norm_zero`: `1`-strong convexity and
  global optimality of `0` for `anisoQuad + ‖·‖`.
- `compA2gd_nonsmooth_witness`: instantiates `compA2gdInnerRun`, `compA2gd_single_inner_iter_conv`,
  and `compA2gd_strongly_convex_linear_rate` on `anisoQuad + ‖·‖` (also verifying
  `¬ DifferentiableAt ℝ (‖·‖) 0` and exact closed-form `VariationalAnalysis.proximalOp`).
- `compA2gd_nonsmooth_multistage_witness`: joint non-vacuity witness for
  `compA2gd_strongly_convex_multistage_complexity` on `anisoQuad + ‖·‖` with `ε₀ = 2 > μ = 1`.

## Source correspondence

- Companion intended-domain non-vacuity witnesses for Appendix C (Algorithm 3 and Theorem 4.7) of
  `appendix_AGD_identity.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19013

open Set Optimization
open scoped InnerProductSpace NNReal Topology

section NonsmoothBenchmark

/-- `anisoQuad + ‖·‖` is `1`-strongly convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem strongConvexOn_anisoQuad_add_norm :
    StrongConvexOn univ (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ anisoQuad x + ‖x‖) :=
  ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
    have h1 := anisoQuad_adGdRun_witness.1.2 hx hy ha hb hab
    have h2 := (convexOn_univ_norm : ConvexOn ℝ univ
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)).2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢; linarith⟩

/-- `0` is a global minimizer of `anisoQuad + ‖·‖` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMinOn_anisoQuad_add_norm_zero :
    IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ anisoQuad x + ‖x‖) univ 0 := fun x _ ↦ by
  change anisoQuad 0 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ anisoQuad x + ‖x‖
  have h0 : anisoQuad 0 ≤ anisoQuad x := anisoQuad_adGdRun_witness.2.2.1 (mem_univ x)
  rw [norm_zero]; linarith [norm_nonneg x]

private lemma not_differentiableAt_norm_zero_fin2 :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 := by
  intro ⟨f', hf'⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 : ℝ →L[ℝ] ℝ).smulRight e₀
  have hL0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) f' (L 0) := by rwa [map_zero]
  have hcomp : HasDerivAt (fun t : ℝ ↦ ‖L t‖) (f' e₀) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, L,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using
      (hL0.comp (0 : ℝ) L.hasFDerivAt).hasDerivAt
  have habs : HasDerivAt (fun t : ℝ ↦ |t|) (f' e₀) 0 := by
    have heq : (fun t : ℝ ↦ ‖L t‖) = fun t : ℝ ↦ |t| := by ext t; simp [L, norm_smul, he₀]
    rwa [heq] at hcomp
  have h1 := tendsto_nhds_unique
    (by simpa only [zero_add, smul_eq_mul] using habs.tendsto_slope_zero_right)
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [abs_zero, sub_zero, abs_of_pos ht, inv_mul_cancel₀ ht.ne']))
  have h2 := tendsto_nhds_unique
    (by simpa only [zero_add, smul_eq_mul] using habs.tendsto_slope_zero_left)
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [abs_zero, sub_zero, abs_of_neg ht, mul_neg, inv_mul_cancel₀ ht.ne]))
  linarith

private lemma anisoQuadInit_norm_sq : ‖anisoQuadInit‖ ^ 2 = 5 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, anisoQuadInit_def]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; norm_num

private lemma nonsmooth_bootstrap_alg {E₁ E₂ a m x2 : ℝ}
    (ha : 0 < a) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (hE₁ : E₁ ≤ 25 / 2) (hx2 : x2 ≤ 2 * E₂)
    (hshift : (1 + a) * E₂ ≤ E₁ + (a * (m - 1) / 2) * (x2 - 25)) : E₂ ≤ 25 / 2 := by
  have hc_nn : 0 ≤ a * (m - 1) / 2 := by nlinarith
  have hpos : 0 < 1 + a * (2 - m) := by nlinarith
  have h1 : (1 + a) * E₂ ≤ 25 / 2 + (a * (m - 1) / 2) * (2 * E₂ - 25) := by nlinarith
  have h2 : (1 + a * (2 - m)) * E₂ ≤ (1 + a * (1 - m)) * (25 / 2) := by
    have hid1 : (1 + a) * E₂ - (a * (m - 1) / 2) * (2 * E₂) = (1 + a * (2 - m)) * E₂ := by ring
    have hid2 : 25 / 2 - (a * (m - 1) / 2) * 25 = (1 + a * (1 - m)) * (25 / 2) := by ring
    linarith
  have h3 : (1 + a * (1 - m)) * (25 / 2) ≤ (1 + a * (2 - m)) * (25 / 2) := by nlinarith
  nlinarith

private noncomputable def nonsmoothRun : ℕ → CompA2gdState (EuclideanSpace ℝ (Fin 2)) :=
  compA2gdInnerRun 2 1 5 1 2 anisoQuad (fun x ↦ ‖x‖) anisoQuadGrad anisoQuadInit anisoQuadInit

private lemma nonsmooth_run_bound (k : ℕ) :
    compositeLyapunov anisoQuad (fun x ↦ ‖x‖) 0 (nonsmoothRun k).muEst (nonsmoothRun k).x
        (nonsmoothRun k).y - (nonsmoothRun k).cumPert ≤ 25 / 2 ∧
      ‖(nonsmoothRun k).x‖ ≤ 5 := by
  have hconv_h : ConvexOn ℝ univ anisoQuad :=
    anisoQuad_adGdRun_witness.1.convexOn fun _ ↦ by positivity
  have hsmooth := anisoQuad_adGdRun_witness.2.1
  have hconv_g : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) := convexOn_univ_norm
  have hlsc_g : LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) :=
    continuous_norm.lowerSemicontinuous
  have hinv := fun n ↦ compA2gdInnerRun_invariants (L := 4) (r := 2) (ε := 1) (R := 5) (L₀ := 1)
    (μ₀ := 2) (g := fun x ↦ ‖x‖) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hconv_h hsmooth anisoQuadInit anisoQuadInit n
  induction k with
  | zero =>
    have hgap4 : anisoQuad anisoQuadInit - anisoQuad 0 = 4 := by
      simpa only [objGap_apply] using anisoQuad_adGdRun_witness.2.2.2.1
    have hnorm : ‖anisoQuadInit‖ = Real.sqrt 5 := by
      rw [← Real.sqrt_sq (norm_nonneg anisoQuadInit), anisoQuadInit_norm_sq]
    have hsqrt5 : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine ⟨?_, by simp only [nonsmoothRun, compA2gdInnerRun_zero]; linarith⟩
    simp only [nonsmoothRun, compA2gdInnerRun_zero]
    rw [sub_zero, compositeLyapunov_apply, sub_zero, norm_zero, anisoQuadInit_norm_sq, hnorm]
    linarith
  | succ k ih =>
    obtain ⟨_, _, _, _, _, hμu_le, hμ_le2, _, _, _⟩ := hinv k
    set L_k := (compA2gdBacktrack 2 1 5 anisoQuad (fun x ↦ ‖x‖) anisoQuadGrad (nonsmoothRun k)).1
    set μ_k := (compA2gdBacktrack 2 1 5 anisoQuad (fun x ↦ ‖x‖) anisoQuadGrad (nonsmoothRun k)).2
    have hLu_pos : 0 < L_k := (hinv k).2.2.1
    have hμu_ge : 1 ≤ μ_k := (hinv k).2.2.2.2.1
    have hp_next_le : (nonsmoothRun (k + 1)).cumPert ≤ 0 := (hinv (k + 1)).2.2.2.2.2.2.2.2.1
    set α := Real.sqrt (μ_k / L_k)
    have hμ_pos : 0 < μ_k := by linarith
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hμ_pos hLu_pos)
    have hx_eq : (nonsmoothRun (k + 1)).x =
        compositeStepX α L_k anisoQuadGrad (fun x ↦ ‖x‖) (nonsmoothRun k).x
          (nonsmoothRun k).y := by
      rw [show nonsmoothRun (k + 1) = compA2gdInnerStep 2 1 5 anisoQuad (fun x ↦ ‖x‖)
        anisoQuadGrad (nonsmoothRun k) from compA2gdInnerRun_succ .., compA2gdInnerStep_x]
    have hy_eq : (nonsmoothRun (k + 1)).y = compositeStepY α μ_k anisoQuadGrad
        (compositeSubgrad α L_k anisoQuadGrad (fun x ↦ ‖x‖) (nonsmoothRun k).x (nonsmoothRun k).y)
        (nonsmoothRun (k + 1)).x (nonsmoothRun k).y := by
      rw [show nonsmoothRun (k + 1) = compA2gdInnerStep 2 1 5 anisoQuad (fun x ↦ ‖x‖)
        anisoQuadGrad (nonsmoothRun k) from compA2gdInnerRun_succ .., compA2gdInnerStep_y]
    have hbase : (1 + α) * compositeLyapunov anisoQuad (fun x ↦ ‖x‖) 0 μ_k (nonsmoothRun (k + 1)).x
          (nonsmoothRun (k + 1)).y -
        compositeLyapunov anisoQuad (fun x ↦ ‖x‖) 0 μ_k (nonsmoothRun k).x (nonsmoothRun k).y ≤
        compA2gdPerturbOne L_k anisoQuad anisoQuadGrad (nonsmoothRun k).x (nonsmoothRun (k + 1)).x +
          (-(1 / (2 * L_k)) * ‖anisoQuadGrad (nonsmoothRun k).x +
              compositeSubgrad α L_k anisoQuadGrad (fun x ↦ ‖x‖) (nonsmoothRun k).x
                (nonsmoothRun k).y‖ ^ 2 +
            (α * μ_k / 2) * (‖(nonsmoothRun (k + 1)).x - 0‖ ^ 2 -
              (2 / μ_k) * (bregmanDivergence anisoQuad 0 (nonsmoothRun (k + 1)).x +
                subgradBregmanDiv (fun x ↦ ‖x‖)
                  (compositeSubgrad α L_k anisoQuadGrad (fun x ↦ ‖x‖) (nonsmoothRun k).x
                    (nonsmoothRun k).y) 0 (nonsmoothRun (k + 1)).x) -
              (1 + α) * ‖(nonsmoothRun (k + 1)).x - (nonsmoothRun (k + 1)).y‖ ^ 2)) := by
      have hb := composite_proximal_lyapunov_subgrad_le (h := anisoQuad)
        (g := fun x ↦ ‖x‖) (gh := anisoQuadGrad) (x := (nonsmoothRun k).x)
        (y := (nonsmoothRun k).y) (yNext := (nonsmoothRun (k + 1)).y) (α := α) (L_k := L_k)
        (μ_k := μ_k) 0 hα_pos hLu_pos hμ_pos hconv_g hlsc_g (by rw [← hx_eq]; exact hy_eq)
        (hsmooth.hasFDerivAt _)
      have hI : α ^ 2 / μ_k - 1 / L_k = 0 := by
        rw [show α = Real.sqrt (μ_k / L_k) from rfl, Real.sq_sqrt (div_nonneg hμ_pos.le hLu_pos.le)]
        field_simp [hLu_pos.ne', hμ_pos.ne']; ring
      dsimp only at hb; rw [← hx_eq, hI] at hb; rw [compA2gdPerturbOne_apply]; linarith
    have hsub_mem : compositeSubgrad α L_k anisoQuadGrad (fun x ↦ ‖x‖) (nonsmoothRun k).x
        (nonsmoothRun k).y ∈ hilbertSubdiff (fun x ↦ ‖x‖) (nonsmoothRun (k + 1)).x := by
      rw [hx_eq]
      exact compositeSubgrad_mem_hilbertSubdiff hα_pos.le hLu_pos hconv_g hlsc_g
        (nonsmoothRun k).x (nonsmoothRun k).y
    have hlow := half_mul_norm_sub_sq_le_bregman_add_subgradBregman
      strongConvexOn_anisoQuad_add_norm (hsmooth.hasFDerivAt (nonsmoothRun (k + 1)).x)
      hsub_mem 0
    rw [zero_sub, norm_neg] at hlow
    have hdiv2 : (1 / μ_k) * ‖(nonsmoothRun (k + 1)).x‖ ^ 2 ≤
        (2 / μ_k) * (bregmanDivergence anisoQuad 0 (nonsmoothRun (k + 1)).x +
          subgradBregmanDiv (fun x ↦ ‖x‖)
            (compositeSubgrad α L_k anisoQuadGrad (fun x ↦ ‖x‖)
              (nonsmoothRun k).x (nonsmoothRun k).y) 0 (nonsmoothRun (k + 1)).x) := by
      have hm := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 / μ_k)
      have hid : 2 / μ_k * (1 / 2 * ‖(nonsmoothRun (k + 1)).x‖ ^ 2) =
          1 / μ_k * ‖(nonsmoothRun (k + 1)).x‖ ^ 2 := by field_simp [hμ_pos.ne']
      linarith
    have hp_rel : (1 + α) * (nonsmoothRun (k + 1)).cumPert = (nonsmoothRun k).cumPert +
        compA2gdStepPerturb L_k μ_k 1 5 anisoQuad (fun x ↦ ‖x‖) anisoQuadGrad
          (nonsmoothRun k).x (nonsmoothRun k).y := by
      have hcp : (nonsmoothRun (k + 1)).cumPert = (1 + α)⁻¹ * ((nonsmoothRun k).cumPert +
          compA2gdStepPerturb L_k μ_k 1 5 anisoQuad (fun x ↦ ‖x‖) anisoQuadGrad
            (nonsmoothRun k).x (nonsmoothRun k).y) := by
        rw [show nonsmoothRun (k + 1) = compA2gdInnerStep 2 1 5 anisoQuad (fun x ↦ ‖x‖)
          anisoQuadGrad (nonsmoothRun k) from compA2gdInnerRun_succ .., compA2gdInnerStep_cumPert]
      rw [hcp, ← mul_assoc, mul_inv_cancel₀ (by linarith : 1 + α ≠ 0), one_mul]
    have hμ_next : (nonsmoothRun (k + 1)).muEst = μ_k := by
      rw [show nonsmoothRun (k + 1) = compA2gdInnerStep 2 1 5 anisoQuad (fun x ↦ ‖x‖)
        anisoQuadGrad (nonsmoothRun k) from compA2gdInnerRun_succ .., compA2gdInnerStep_muEst]
    set E_next := compositeLyapunov anisoQuad (fun x ↦ ‖x‖) 0 (nonsmoothRun (k + 1)).muEst
      (nonsmoothRun (k + 1)).x (nonsmoothRun (k + 1)).y - (nonsmoothRun (k + 1)).cumPert
    have hnorm_le_2E : ‖(nonsmoothRun (k + 1)).x‖ ^ 2 ≤ 2 * E_next := by
      have hquad : (1 / 2 : ℝ) * ‖(nonsmoothRun (k + 1)).x‖ ^ 2 ≤
          anisoQuad (nonsmoothRun (k + 1)).x := by
        rw [anisoQuad_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ((nonsmoothRun (k + 1)).x 1)]
      have hh0 : anisoQuad 0 = 0 := by simp [anisoQuad_apply]
      have hy_nn : 0 ≤ (nonsmoothRun (k + 1)).muEst / 2 * ‖(nonsmoothRun (k + 1)).y‖ ^ 2 := by
        rw [hμ_next]; positivity
      dsimp only [E_next]; rw [compositeLyapunov_apply, sub_zero, hh0, norm_zero]
      have hgn : 0 ≤ ‖(nonsmoothRun (k + 1)).x‖ := norm_nonneg _; linarith
    have hshift : (1 + α) * E_next ≤
        (compositeLyapunov anisoQuad (fun x ↦ ‖x‖) 0 (nonsmoothRun k).muEst (nonsmoothRun k).x
          (nonsmoothRun k).y - (nonsmoothRun k).cumPert) +
        (α * (μ_k - 1) / 2) * (‖(nonsmoothRun (k + 1)).x‖ ^ 2 - 25) := by
      have hident : (α * μ_k / 2) * ((1 - 1 / μ_k) * ‖(nonsmoothRun (k + 1)).x‖ ^ 2 -
          compA2gdRadiusSq 1 μ_k 5) =
          (α * (μ_k - 1) / 2) * (‖(nonsmoothRun (k + 1)).x‖ ^ 2 - 25) := by
        rw [compA2gdRadiusSq_apply]; field_simp [hμ_pos.ne']; ring
      have hmu_mono : compositeLyapunov anisoQuad (fun x ↦ ‖x‖) 0 μ_k (nonsmoothRun k).x
          (nonsmoothRun k).y ≤ compositeLyapunov anisoQuad (fun x ↦ ‖x‖) 0
            (nonsmoothRun k).muEst (nonsmoothRun k).x (nonsmoothRun k).y :=
        compositeLyapunov_mono_mu anisoQuad (fun x ↦ ‖x‖) 0 hμu_le _ _
      have hc : 0 ≤ α * μ_k / 2 := by positivity
      rw [compA2gdStepPerturb_def] at hp_rel; dsimp only at hp_rel
      rw [compA2gdPerturbTwo_apply, ← show α = Real.sqrt (μ_k / L_k) from rfl,
        ← hx_eq, ← hy_eq] at hp_rel; rw [sub_zero] at hbase
      dsimp only [E_next]; rw [hμ_next]; nlinarith
    have hE_le := nonsmooth_bootstrap_alg hα_pos hμu_ge (hμu_le.trans hμ_le2) ih.1
      hnorm_le_2E hshift
    exact ⟨hE_le, (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by linarith)⟩

private lemma nonsmooth_run_stepCond (i : ℕ) :
    let used := fun j ↦
      compA2gdBacktrack 2 1 5 anisoQuad (fun x ↦ ‖x‖) anisoQuadGrad (nonsmoothRun j)
    compA2gdStepCond 2 4 1 5 (fun x ↦ ‖x‖) anisoQuadGrad 0
      (fun j ↦ (nonsmoothRun j).x) (fun j ↦ (nonsmoothRun j).y)
      (fun j ↦ (used j).1) (fun j ↦ (used j).2) i := by
  have hconv_h : ConvexOn ℝ univ anisoQuad :=
    anisoQuad_adGdRun_witness.1.convexOn fun _ ↦ by positivity
  have hinv := fun k ↦ compA2gdInnerRun_invariants (L := 4) (r := 2) (ε := 1) (R := 5) (L₀ := 1)
    (μ₀ := 2) (g := fun x ↦ ‖x‖) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hconv_h anisoQuad_adGdRun_witness.2.1 anisoQuadInit anisoQuadInit k
  refine (compA2gdStepCond_iff ..).mpr ⟨(hinv i).2.2.1, ?_, (hinv i).2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · have hmax : max (1 : ℝ) (2 * 4) = 8 := by norm_num
    have hle : (compA2gdBacktrack 2 1 5 anisoQuad (fun x ↦ ‖x‖) anisoQuadGrad
        (nonsmoothRun i)).1 ≤ max (1 : ℝ) (2 * 4) := (hinv i).2.2.2.1
    linarith
  · refine (hinv (i + 1)).2.2.2.2.2.1.trans ?_
    rw [compA2gdInnerRun_succ, compA2gdInnerStep_muEst]; exact le_rfl
  · rw [sub_zero]; exact (nonsmooth_run_bound (i + 1)).2
  · rw [show nonsmoothRun (i + 1) = compA2gdInnerStep 2 1 5 anisoQuad (fun x ↦ ‖x‖)
      anisoQuadGrad (nonsmoothRun i) from compA2gdInnerRun_succ .., compA2gdInnerStep_x]
  · rw [show nonsmoothRun (i + 1) = compA2gdInnerStep 2 1 5 anisoQuad (fun x ↦ ‖x‖)
      anisoQuadGrad (nonsmoothRun i) from compA2gdInnerRun_succ .., compA2gdInnerStep_y]

/-- Concrete non-degenerate 2D nonsmooth composite benchmark (`h = anisoQuad`, `g = ‖·‖`). -/
theorem compA2gd_nonsmooth_witness :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := anisoQuad
    let gh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := anisoQuadGrad
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    let run := compA2gdInnerRun 2 1 5 1 2 h g gh anisoQuadInit anisoQuadInit
    let used := fun i ↦ compA2gdBacktrack 2 1 5 h g gh (run i)
    StrongConvexOn univ (1 : ℝ) (fun x ↦ h x + g x) ∧
      IsMinOn (fun x ↦ h x + g x) univ 0 ∧
      ¬ DifferentiableAt ℝ g 0 ∧
      VariationalAnalysis.proximalOp (fun z ↦ (g z : EReal)) 1 anisoQuadInit =
        (1 - 1 / Real.sqrt 5) • anisoQuadInit ∧
      (∀ k : ℕ, ‖(run k).x‖ ≤ 5 ∧ 0 < (used k).1 ∧ (used k).1 ≤ 8 ∧
        1 ≤ (used k).2 ∧ (used k).2 ≤ 2 ∧ (run k).cumPert ≤ 0) ∧
      (∀ k : ℕ, compositeLyapunov h g 0 (used k).2 (run k).x (run k).y ≤
        ((1 + Real.sqrt (1 / 8))⁻¹) ^ k *
          compositeLyapunov h g 0 2 anisoQuadInit anisoQuadInit + 25 / 2) ∧
      (∀ k : ℕ, compositeLyapunov h g 0 (used k).2 (run k).x (run k).y ≤
        (4 / 5 : ℝ) ^ k * compositeLyapunov h g 0 2 anisoQuadInit anisoQuadInit) ∧
      (∀ tol : ℝ, 0 < tol → tol < 1 →
        let K := Nat.ceil (Real.log (1 / tol) / Real.log (5 / 4))
        compositeLyapunov h g 0 (used K).2 (run K).x (run K).y ≤
          tol * compositeLyapunov h g 0 2 anisoQuadInit anisoQuadInit ∧
        (K : ℝ) ≤ 5 * Real.log (1 / tol) + 1) := by
  intro h gh g run used
  have hconv_h : ConvexOn ℝ univ h := anisoQuad_adGdRun_witness.1.convexOn fun _ ↦ by positivity
  have hsmooth := anisoQuad_adGdRun_witness.2.1
  have hinv := fun k ↦ compA2gdInnerRun_invariants (L := 4) (r := 2) (ε := 1) (R := 5) (L₀ := 1)
    (μ₀ := 2) (g := g) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hconv_h hsmooth anisoQuadInit anisoQuadInit k
  have hmax8 : max (1 : ℝ) (2 * 4) = 8 := by norm_num
  have hnorm_init : ‖anisoQuadInit‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg anisoQuadInit), anisoQuadInit_norm_sq]
  have hprox : VariationalAnalysis.proximalOp (fun z ↦ (g z : EReal)) 1 anisoQuadInit =
      (1 - 1 / Real.sqrt 5) • anisoQuadInit := by
    have hgt : ((1 : ℝ≥0) : ℝ) < ‖anisoQuadInit‖ := by
      rw [hnorm_init, NNReal.coe_one, Real.lt_sqrt (by norm_num)]; norm_num
    simpa only [NNReal.coe_one, hnorm_init] using
      VariationalAnalysis.proximalOp_norm_of_lt_norm (by norm_num : (0 : ℝ≥0) < 1) hgt
  have hp_all : ∀ k : ℕ, cumPerturbFrom (fun i ↦ (1 + Real.sqrt ((used i).2 / (used i).1))⁻¹)
      (fun i ↦ compA2gdStepPerturb (used i).1 (used i).2 1 5 h g gh (run i).x (run i).y)
      0 k ≤ 0 := fun k ↦ by
    rw [← (hinv k).2.2.2.2.2.2.2.2.2]; exact (hinv k).2.2.2.2.2.2.2.2.1
  have hsingle := fun k ↦ compA2gd_single_inner_iter_conv (L := 4) (r := 2) (ε := 1) (R := 5)
    (p₀ := 0) (k := k) (xStar := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl hconv_h hsmooth.hasFDerivAt convexOn_univ_norm continuous_norm.lowerSemicontinuous
    isMinOn_anisoQuad_add_norm_zero (fun i _ ↦ nonsmooth_run_stepCond i) (hp_all k)
  have hlin := compA2gd_strongly_convex_linear_rate (L := 4) (μ := 1) (r := 2) (ε := 1) (R := 5)
    (p₀ := 0) (xStar := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl strongConvexOn_anisoQuad_add_norm hsmooth.hasFDerivAt
    convexOn_univ_norm continuous_norm.lowerSemicontinuous isMinOn_anisoQuad_add_norm_zero
    nonsmooth_run_stepCond hp_all
  have hE0_mono : compositeLyapunov h g 0 (used 0).2 (run 0).x (run 0).y ≤
      compositeLyapunov h g 0 2 anisoQuadInit anisoQuadInit := by
    rw [show (run 0).x = anisoQuadInit by simp [run], show (run 0).y = anisoQuadInit by simp [run]]
    exact compositeLyapunov_mono_mu h g 0 ((hinv 0).2.2.2.2.2.1.trans (hinv 0).2.2.2.2.2.2.1) _ _
  have hsqrt16 : Real.sqrt ((1 : ℝ) / (2 * 2 * 4)) = 1 / 4 := by
    rw [show (1 : ℝ) / (2 * 2 * 4) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt16_inv : Real.sqrt (2 * 2 * 4 / (1 : ℝ)) = 4 := by
    rw [show (2 : ℝ) * 2 * 4 / 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨strongConvexOn_anisoQuad_add_norm, isMinOn_anisoQuad_add_norm_zero,
    not_differentiableAt_norm_zero_fin2, hprox, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun tol htol htol1 ↦ ?_⟩
  · obtain ⟨_, _, hLu_pos, hLu_le, hμu_ge, hμu_le, hμ_le2, _, hp_le, _⟩ := hinv k
    exact ⟨(nonsmooth_run_bound k).2, hLu_pos, hmax8 ▸ hLu_le, hμu_ge, hμu_le.trans hμ_le2, hp_le⟩
  · have hk := hsingle k
    change compositeLyapunov h g 0 (used k).2 (run k).x (run k).y ≤
      ((1 + Real.sqrt (1 / (2 * 4)))⁻¹) ^ k *
        (compositeLyapunov h g 0 (used 0).2 (run 0).x (run 0).y - 0) + 1 / 2 * 5 ^ 2 at hk
    rw [sub_zero, show (1 : ℝ) / (2 * 4) = 1 / 8 by norm_num] at hk
    have hpow_nn : 0 ≤ ((1 + Real.sqrt (1 / 8))⁻¹) ^ k := by positivity
    linarith [mul_le_mul_of_nonneg_left hE0_mono hpow_nn]
  · have hk := hlin.1 k
    change compositeLyapunov h g 0 (used k).2 (run k).x (run k).y ≤
      ((1 + Real.sqrt (1 / (2 * 2 * 4)))⁻¹) ^ k *
        (compositeLyapunov h g 0 (used 0).2 (run 0).x (run 0).y - 0) at hk
    rw [sub_zero, hsqrt16, show ((1 + (1 / 4 : ℝ))⁻¹) ^ k = (4 / 5 : ℝ) ^ k by norm_num] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left hE0_mono (by positivity))
  · obtain ⟨hE_K, hK_le⟩ := hlin.2 tol htol htol1
    set K := Nat.ceil (Real.log (1 / tol) / Real.log (5 / 4))
    have hK_eq :
        Nat.ceil (Real.log (1 / tol) / Real.log (1 + Real.sqrt (1 / (2 * 2 * 4)))) = K := by
      rw [hsqrt16, show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]
    change compositeLyapunov h g 0
        (used (Nat.ceil (Real.log (1 / tol) / Real.log (1 + Real.sqrt (1 / (2 * 2 * 4)))))).2
        (run (Nat.ceil (Real.log (1 / tol) / Real.log (1 + Real.sqrt (1 / (2 * 2 * 4)))))).x
        (run (Nat.ceil (Real.log (1 / tol) / Real.log (1 + Real.sqrt (1 / (2 * 2 * 4)))))).y ≤
      tol * (compositeLyapunov h g 0 (used 0).2 (run 0).x (run 0).y - 0) at hE_K
    rw [hK_eq, sub_zero] at hE_K
    rw [hK_eq, hsqrt16_inv, show (1 : ℝ) + 4 = 5 by norm_num] at hK_le
    exact ⟨hE_K.trans (mul_le_mul_of_nonneg_left hE0_mono htol.le), hK_le⟩

/-- Joint non-vacuity witness for `compA2gd_strongly_convex_multistage_complexity` on 2D nonsmooth
`anisoQuad + ‖·‖` with `ε₀ = 2 > μ = 1` (`sStar = 1`, `M = 26`). -/
theorem compA2gd_nonsmooth_multistage_witness {tol : ℝ} (htol : 0 < tol) (htol1 : tol < 1) :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := anisoQuad
    let gh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := anisoQuadGrad
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    let run := compA2gdInnerRun 2 1 5 1 2 h g gh anisoQuadInit anisoQuadInit
    let used := fun i ↦ compA2gdBacktrack 2 1 5 h g gh (run i)
    ∃ K : ℕ, compositeLyapunov h g 0 (used K).2 (run K).x (run K).y /
        compositeLyapunov h g 0 (used 0).2 (run 0).x (run 0).y ≤ tol ∧
      (K : ℝ) ≤ ((10 : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) * 2 +
        5 * Real.log (26 / tol) + 1 := by
  intro h gh g run used
  have hconv_h : ConvexOn ℝ univ h := anisoQuad_adGdRun_witness.1.convexOn fun _ ↦ by positivity
  have hsmooth := anisoQuad_adGdRun_witness.2.1
  have hinv := fun k ↦ compA2gdInnerRun_invariants (L := 4) (r := 2) (ε := 1) (R := 5) (L₀ := 1)
    (μ₀ := 2) (g := g) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hconv_h hsmooth anisoQuadInit anisoQuadInit k
  have hE₀_ge : (13 / 2 : ℝ) ≤ compositeLyapunov h g 0 (used 0).2 (run 0).x (run 0).y := by
    rw [compositeLyapunov_apply, show (run 0).x = anisoQuadInit by simp [run],
      show (run 0).y = anisoQuadInit by simp [run], sub_zero, anisoQuadInit_norm_sq]
    have hgap : anisoQuad anisoQuadInit - anisoQuad 0 = 4 := by
      rw [← objGap_apply]; exact anisoQuad_adGdRun_witness.2.2.2.1
    have h0 : g 0 = 0 := norm_zero; have hnn : 0 ≤ g anisoQuadInit := norm_nonneg _
    have hμ1 : (1 : ℝ) ≤ (used 0).2 := (hinv 0).2.2.2.2.1
    nlinarith
  have hm₀ : (1 + Real.sqrt ((2 : ℝ) * 4 / 2)) * Real.log 4 ≤ ((10 : ℕ) : ℝ) := by
    have hsq : Real.sqrt ((2 : ℝ) * 4 / 2) = 2 := by
      rw [show (2 : ℝ) * 4 / 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [hsq]; norm_num; linarith
  have hstage_eq : ∀ n : ℕ, (1 / 2 : ℝ) < stageEps 2 n → stageEps 2 n ≤ 1 → stageEps 2 n = 1 := by
    intro n hgt hle; cases n with
    | zero => rw [stageEps_zero] at hle; linarith
    | succ n' => cases n' with
      | zero => rw [stageEps_succ, stageEps_zero]; norm_num
      | succ n'' =>
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n'' := one_le_pow₀ (by norm_num)
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n'' * 2 ^ 2 := by nlinarith
        have hle2 : stageEps 2 (n'' + 2) ≤ 1 / 2 := by
          rw [stageEps_def, inv_pow, pow_add]
          linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4]
        linarith
  obtain ⟨sStar, K, _, _, hE, hsteps⟩ := compA2gd_strongly_convex_multistage_complexity
    (L := 4) (μ := 1) (r := 2) (ε₀ := 2) (R := 5) (m₀ := 10) (tol := tol)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) htol htol1
    strongConvexOn_anisoQuad_add_norm hsmooth.hasFDerivAt convexOn_univ_norm
    continuous_norm.lowerSemicontinuous isMinOn_anisoQuad_add_norm_zero hm₀
    (x := fun _ i ↦ (run i).x) (y := fun _ i ↦ (run i).y) (L_seq := fun _ i ↦ (used i).1)
    (μ_seq := fun _ i ↦ (used i).2) (nStage := fun _ ↦ 0) (by linarith)
    (fun j hj ↦ by
      have hj0 : j = 0 := by
        cases j with
        | zero => rfl
        | succ j' =>
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j' := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ j' * 2 := by linarith
          have hle1 : stageEps 2 (j' + 1) ≤ 1 := by
            rw [stageEps_def, inv_pow, pow_succ]
            linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2]
          linarith
      subst hj0
      refine ⟨(compA2gdStageCond_iff ..).mpr ⟨rfl, rfl, le_rfl, Nat.zero_le _,
        fun i hi ↦ (Nat.not_lt_zero i hi).elim, by simp [cumPerturbFrom_zero]⟩,
        Or.inl (by rw [div_self (by linarith), stageEps_succ, stageEps_zero]; norm_num)⟩)
    (fun idx hgt' hle' i ↦ by rw [hstage_eq idx hgt' hle']; exact nonsmooth_run_stepCond i)
    (fun idx hgt' hle' k ↦ by
      rw [hstage_eq idx hgt' hle', ← (hinv k).2.2.2.2.2.2.2.2.2]; exact (hinv k).2.2.2.2.2.2.2.2.1)
  have hM : max (1 : ℝ) (max (((5 : ℝ) ^ 2 + 1) * 1)
      ((2 * 5 ^ 2 / compositeLyapunov h g 0 (used 0).2 (run 0).x (run 0).y + 1 / 2) * 1)) = 26 := by
    have hdiv : 2 * (5 : ℝ) ^ 2 / compositeLyapunov h g 0 (used 0).2 (run 0).x (run 0).y ≤ 10 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    rw [max_eq_left (by linarith : ((2 * 5 ^ 2 / _ + 1 / 2) * 1) ≤ ((5 : ℝ) ^ 2 + 1) * 1)]
    norm_num
  have hsq4 : Real.sqrt (2 * (2 : ℝ) / 1) = 2 := by
    rw [show (2 : ℝ) * 2 / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq16 : Real.sqrt (2 * 2 * 4 / (1 : ℝ)) = 4 := by
    rw [show (2 : ℝ) * 2 * 4 / 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Finset.sum_const_zero, zero_add] at hsteps
  rw [hM, hsq4, hsq16] at hsteps
  exact ⟨K, hE, by norm_num at hsteps ⊢; linarith⟩

end NonsmoothBenchmark

end Papers.arxiv_2601_19013
