/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "Gradient
   estimates and Liouville-type theorems for the semilinear elliptic equation involving the
   nonlinear gradient source", arXiv:2609.13738 (v1), https://arxiv.org/abs/2609.13738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13738.Cutoff
public import Papers.arxiv_2609_13738.Defs
public import Papers.arxiv_2609_13738.SubcriticalG1

import PaperLib.Analysis.StokesOseenExterior.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Formalized Counterexamples and Errata Witnesses (`arXiv:2609.13738` v1)

This module collects machine-checked Lean counterexamples and witnesses establishing the source
errata documented in `README.md#formalization-notes` for `arXiv:2609.13738` (v1), together with
unconditional non-vacuity witnesses for the PDE frameworks:

## Main declarations

* `Papers.arxiv_2609_13738.erratum_lem_e1_gamma_one`: failure of the Young absorption step
  (TeX lines 748–752) in the proof of Lemma `lem:e1` at `γ = 1` across `C³` weak solutions
  (`N = 2, M = 1, p = 0, q = 0`) on `Ω = ball 0 2 ⊃ ball 0 (3 * (4 / 3) / 4)` and `η = etaCutoff
  0 (4 / 3) 4` (`∀ C : ℝ, ∃ u ...`).
* `Papers.arxiv_2609_13738.erratum_G1_C_zero_at_crit`: vanishing of the Riccati denominator
  `C(N, p, q) = 0` on `G_1` at `q = (N + 1) / N` (`N ≥ 2`), and membership of `q = 1` in `G_1`
  where `C_1(p, q)` divides by `1 - q = 0` (TeX lines 890–895, 916, 935).
* `Papers.arxiv_2609_13738.erratum_G1_abs_q_sub_one`: failure of `|q - 1| ≤ 1` for `q < 0`
  (TeX line 909) alongside the direct nonpositivity of `-M * α * (q - 1) * r` for `q ≤ 1`,
  `α < 0`, `M > 0`, `r ≥ 0`.
* `Papers.arxiv_2609_13738.erratum_cutoff_exp_neg_of_one_lt_lt_two`: negativity of the cut-off
  exponent `(q - 3)/2 + max 0 (2 - q)` from `a = max 0 (2 - q)` when `1 < q < 2` (TeX lines
  1057, 1190), realized inside both `G_2` and `G_4`.
* `Papers.arxiv_2609_13738.erratum_directional_assum_g_not_cocompact`: continuous `g` on `ℝ²`
  satisfying the directional ray limit `(assum-g)` for every `ξ ≠ 0` while diverging along
  `z_k = (k + 1) e_0 + (k + 1)⁻¹ e_1`, falsifying both the uniform `cocompact` limit `μ` and
  TeX line 1469's bound `≤ 2 μ`.
* `Papers.arxiv_2609_13738.erratum_them_fg_directional_counterexample`: direct counterexample to
  Theorem `them:f-g` (i) under the literal fixed-ray directional `(assum-g)` (`∀ C : ℝ`, there exist
  `Ω ≠ ⊤`, `u`, and `x ∈ Ω` solving `IsWeakSolutionFG 2 f g Ω u` while violating `(uni-f+g)`).
* `Papers.arxiv_2609_13738.nonvacuous_IsWeakSolutionEq1_G4` and
  `Papers.arxiv_2609_13738.nonvacuous_IsWeakSolutionFG_cocompact`: non-constant smooth weak
  solution witnesses showing non-vacuity of `IsWeakSolutionEq1` (in `G_4`) and
  `IsWeakSolutionFG` under the repaired uniform `cocompact` `(assum-g)` condition.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section OrthogonalFrameAndG1

private lemma hasGradientAt_two {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : HasFDerivAt F (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
      b • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x) :
    HasGradientAt F !₂[a, b] x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  change (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
      b • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) y = ⟪!₂[a, b], y⟫_ℝ
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma proj_hasFDerivAt (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt

private lemma basisFun_two_apply (i j : Fin 2) :
    (EuclideanSpace.basisFun (Fin 2) ℝ i) j = if i = j then 1 else 0 := by
  rw [← EuclideanSpace.inner_basisFun_real]
  split_ifs with h
  · subst h
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i, one_pow]
  · exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 h

/-- Failure of the Young absorption step in the proof of Lemma `lem:e1` (TeX lines 748–752) at
`γ = 1`: `γ - 1 = 0` annihilates `-(γ - 1) w⁻¹ ‖∇w‖² η`, so **no** constant `C : ℝ` makes
`-(γ - 1) w⁻¹ ‖∇w‖² η - 2 γ ⟪∇w, ∇η⟫ ≤ w² η + C η⁻³ ‖∇η‖⁴` hold across `C³` positive weak
solutions `u` of `-Δu = u⁰ + 1 * ‖∇u‖⁰ = 2` on `Ω = B₂(0) ⊃ B_{3R/4}(0)` (`R = 4/3`) with cut-off
`η = etaCutoff 0 (4/3) 4` at `x = !₂[0, 1/2]`. -/
theorem erratum_lem_e1_gamma_one : (
    let γ : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let R : ℝ := 4 / 3
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 2, isOpen_ball⟩
    let η := etaCutoff x₀ R 4
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 2]
    ball x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      x ∈ ball x₀ (3 * R / 4) ∧
      0 < η x ∧ η x ≤ 1 ∧
      ∀ C : ℝ, ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖∇ u y‖ ^ 2
        ContDiffOn ℝ 3 u Ω ∧
        IsWeakSolutionEq1 2 1 0 0 Ω u ∧
        0 < w x ∧
        w x ^ 2 * η x + C * (η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 <
          -(γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2 * η x - 2 * γ * ⟪∇ w x, ∇ η x⟫_ℝ) := by
  intro γ x₀ R Ω η x
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hsub : ball x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [x₀, R, Ω]
    rw [show 3 * (4 / 3 : ℝ) / 4 = 1 by norm_num]
    exact Metric.ball_subset_ball (by norm_num)
  have hx_norm_sq : ‖x‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
  have hx_norm : ‖x‖ = 1 / 2 := by
    nlinarith [norm_nonneg x, hx_norm_sq]
  have hx_ball : x ∈ ball x₀ (3 * R / 4) := by
    rw [mem_ball, dist_eq_norm, show x₀ = 0 from rfl, sub_zero, hx_norm]
    dsimp only [R]; norm_num
  have hη_loc : η =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - (y 0 ^ 2 + y 1 ^ 2)) ^ 4 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with y hy
    have hyx : ‖y - x‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hy
    have hy_norm : ‖y‖ < 3 / 4 := by
      calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 2 := by linarith [hyx, hx_norm]
        _ = 3 / 4 := by norm_num
    have hsq_le : ‖y - x₀‖ ^ 2 ≤ 1 := by
      rw [show x₀ = 0 from rfl, sub_zero]
      nlinarith [norm_nonneg y, hy_norm]
    have hnorm_eq : ‖y - x₀‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [show x₀ = 0 from rfl, sub_zero, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    dsimp only [η]
    change (max (1 - ((3 * R / 4)⁻¹) ^ 2 * ‖y - x₀‖ ^ 2) 0) ^ 4 =
      (1 - (y 0 ^ 2 + y 1 ^ 2)) ^ 4
    rw [show ((3 * R / 4 : ℝ)⁻¹) ^ 2 = 1 by dsimp only [R]; norm_num, one_mul,
      max_eq_left (sub_nonneg.2 hsq_le), hnorm_eq]
  have hηx : η x = 81 / 256 := by
    rw [hη_loc.self_of_nhds]; dsimp only [x]; simp; norm_num
  have hgrad_ηx : ∇ η x = !₂[0, -(27 / 16)] := by
    have hp0 := proj_hasFDerivAt 0 x
    have hp1 := proj_hasFDerivAt 1 x
    have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = 1 / 2 := rfl
    have hg_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y 0 ^ 2 + y 1 ^ 2))
        ((0 : ℝ) • p0 + (-1 : ℝ) • p1) x := by
      have hfd := (hasFDerivAt_const 1 x).sub ((hp0.pow 2).add (hp1.pow 2))
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [p0, p1, hx0, hx1]
    have hval : 1 - (x 0 ^ 2 + x 1 ^ 2) = 3 / 4 := by rw [hx0, hx1]; norm_num
    have hfd4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - (y 0 ^ 2 + y 1 ^ 2)) ^ 4)
        ((0 : ℝ) • p0 + (-(27 / 16) : ℝ) • p1) x := by
      refine (hg_fd.pow 4).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      change (((4 : ℕ) • (1 - (x 0 ^ 2 + x 1 ^ 2)) ^ (4 - 1)) •
        ((0 : ℝ) • p0 + (-1 : ℝ) • p1)) h = ((0 : ℝ) • p0 + (-(27 / 16) : ℝ) • p1) h
      rw [hval, nsmul_eq_mul]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      ring
    exact hη_loc.gradient_eq.trans (hasGradientAt_two hfd4).gradient
  have hnorm_ηx : ‖∇ η x‖ = 27 / 16 := by
    have hsq : ‖∇ η x‖ ^ 2 = (27 / 16 : ℝ) ^ 2 := by
      rw [hgrad_ηx, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (∇ η x)]
  have hηx_rpow : (η x) ^ (-3 : ℝ) = (256 / 81 : ℝ) ^ 3 := by
    rw [hηx, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  refine ⟨hsub, hx_ball, by linarith [hηx], by linarith [hηx], fun C ↦ ?_⟩
  let B : ℝ := max 1 (40 * |C| + 1)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_gt : 40 * |C| + 1 ≤ B := le_max_right _ _
  let A : ℝ := 20 + 5 * B
  let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ A + y 0 - y 0 ^ 2 / 2 - (y 1 - 1 / 2) ^ 2 / 2 + B * y 0 * (y 1 - 1 / 2)
  refine ⟨u, ?_⟩
  intro w
  have hgrad_u : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∇ u y = !₂[1 - y 0 + B * (y 1 - 1 / 2), -(y 1 - 1 / 2) + B * y 0] := fun y ↦ by
    have hp0 := proj_hasFDerivAt 0 y
    have hp1 := proj_hasFDerivAt 1 y
    have h0sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 / 2) (y 0 • p0) y :=
      (((hp0.pow 2).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by ring)).congr_fderiv
        (by ext h; simp [p0]; ring)
    have h1sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 - 1 / 2) ^ 2 / 2)
        ((y 1 - 1 / 2) • p1) y :=
      ((((hp1.sub_const (1 / 2)).pow 2).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by ring)).congr_fderiv
        (by ext h; simp [p1]; ring)
    have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ B * z 0 * (z 1 - 1 / 2))
        ((B * (y 1 - 1 / 2)) • p0 + (B * y 0) • p1) y :=
      ((hp0.const_mul B).mul (hp1.sub_const (1 / 2))).congr_fderiv (by ext h; simp [p0, p1]; ring)
    have hu_fd : HasFDerivAt u
        ((1 - y 0 + B * (y 1 - 1 / 2)) • p0 + (-(y 1 - 1 / 2) + B * y 0) • p1) y :=
      (((((hasFDerivAt_const A y).add hp0).sub h0sq).sub h1sq).add hmul).congr_fderiv
        (by ext h; simp [p0, p1]; ring)
    exact (hasGradientAt_two hu_fd).gradient
  have hu_cd : ContDiff ℝ ⊤ u := by
    have hc0 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := p0.contDiff
    have hc1 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := p1.contDiff
    exact ((((contDiff_const.add hc0).sub ((hc0.pow 2).div_const 2)).sub
      (((hc1.sub contDiff_const).pow 2).div_const 2)).add
      ((contDiff_const.mul hc0).mul (hc1.sub contDiff_const)))
  have hu_pos : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 < u y := fun y hy ↦ by
    have hyn : ‖y‖ < 2 := by simpa [Ω, mem_ball, dist_zero_right] using hy
    have h0 : |y 0| < 2 := (PiLp.norm_apply_le y 0).trans_lt hyn
    have h1 : |y 1| < 2 := (PiLp.norm_apply_le y 1).trans_lt hyn
    have hy0_lo : -(2 : ℝ) < y 0 := (abs_lt.1 h0).1
    have hy0_sq : y 0 ^ 2 < 4 := by nlinarith [abs_lt.1 h0]
    have hy1_abs : |y 1 - 1 / 2| < 5 / 2 := by
      have hsub_le := abs_sub (y 1) (1 / 2 : ℝ)
      linarith [h1, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hy1_sq : (y 1 - 1 / 2) ^ 2 < 25 / 4 := by nlinarith [abs_lt.1 hy1_abs]
    have hy01 : -(5 : ℝ) < y 0 * (y 1 - 1 / 2) := by
      have hab : |y 0 * (y 1 - 1 / 2)| < 5 := by
        rw [abs_mul]; nlinarith [abs_nonneg (y 0), abs_nonneg (y 1 - 1 / 2)]
      exact (abs_lt.1 hab).1
    have hB_prod : -(5 * B) < B * y 0 * (y 1 - 1 / 2) := by
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
      nlinarith
    dsimp only [u, A]; linarith
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-p0 + B • p1).smulRight (b 0) + (-p1 + B • p0).smulRight (b 1)
  have hL : ∀ z : EuclideanSpace ℝ (Fin 2),
      L z = !₂[-z 0 + B * z 1, -z 1 + B * z 0] := fun z ↦ by
    ext i; fin_cases i
    · change (-p0 z + B * p1 z) * (b 0) 0 + (-p1 z + B * p0 z) * (b 1) 0 =
        -z 0 + B * z 1
      rw [basisFun_two_apply 0 0, basisFun_two_apply 1 0]; simp [p0, p1]
    · change (-p0 z + B * p1 z) * (b 0) 1 + (-p1 z + B * p0 z) * (b 1) 1 =
        -z 1 + B * z 0
      rw [basisFun_two_apply 0 1, basisFun_two_apply 1 1]; simp [p0, p1]
  have hlap : ∀ y : EuclideanSpace ℝ (Fin 2), Δ u y = -2 := fun y ↦ by
    have hu1 : ContDiff ℝ 1 (fderiv ℝ u) :=
      (hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (by norm_num)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) y := (hu1.differentiable one_ne_zero) y
    have hfg_fd : HasFDerivAt (∇ u) L y := by
      have hlin : (∇ u) = (fun _ ↦ !₂[1 - B / 2, 1 / 2]) + ⇑L := by
        ext z i; rw [hgrad_u z, Pi.add_apply, hL z]; fin_cases i <;> simp <;> ring
      rw [hlin]
      exact ((hasFDerivAt_const !₂[1 - B / 2, 1 / 2] y).add L.hasFDerivAt).congr_fderiv
        (zero_add L)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
    have hsum : ∀ i : Fin 2, fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y (b i) =
        ⟪L (b i), b i⟫_ℝ := fun i ↦ by
      have hconst : fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y (b i) =
          fderiv ℝ (fderiv ℝ u) y (b i) (b i) := by
        rw [fderiv_clm_apply hdiff (differentiableAt_const (b i))]; simp
      exact hconst.trans ((TauCeti.PDE.inner_fderiv_gradient_eq u y (b i) (b i)).symm.trans
        (by rw [hfg_fd.fderiv]))
    simp_rw [hsum, Fin.sum_univ_two]
    rw [EuclideanSpace.inner_basisFun_real, EuclideanSpace.inner_basisFun_real, hL, hL]
    change -(b 0) 0 + B * (b 0) 1 + (-(b 1) 1 + B * (b 1) 0) = -2
    rw [basisFun_two_apply 0 0, basisFun_two_apply 0 1, basisFun_two_apply 1 0,
      basisFun_two_apply 1 1]
    norm_num
  have hweak : IsWeakSolutionEq1 2 1 0 0 Ω u :=
    { dim_ge_two := le_rfl
      M_pos := zero_lt_one
      contDiffOn := (hu_cd.of_le (by simp)).contDiffOn
      pos := hu_pos
      locInt := by
        have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ u y‖ ^ (0 : ℝ)) = fun _ ↦ 1 := by
          ext y; simp
        rw [h1]; exact (locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _
      null_gradZero := fun h ↦ absurd h (lt_irrefl 0)
      weak_eq := fun φ ↦ by
        have h1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
          (hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤))
          (φ.contDiff.of_le (by norm_num : (1 : ℕ∞) ≤ ∞)) φ.hasCompactSupport
        simp_rw [hlap, mul_neg, show ∀ y, (φ : _ → ℝ) y * (2 : ℝ) = 2 * (φ : _ → ℝ) y by
          intro y; ring] at h1
        rw [h1, integral_neg, neg_neg]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
        · simp [Real.rpow_zero]; norm_num
        · simp [image_eq_zero_of_notMem_tsupport hy] }
  have hw_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      w y = (1 - y 0 + B * (y 1 - 1 / 2)) ^ 2 + (-(y 1 - 1 / 2) + B * y 0) ^ 2 := fun y ↦ by
    dsimp only [w]; rw [hgrad_u y, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hwx : w x = 1 := by
    rw [hw_eq]; dsimp only [x]; simp
  have hgrad_wx : ∇ w x = !₂[-2, 2 * B] := by
    have hp0 := proj_hasFDerivAt 0 x
    have hp1 := proj_hasFDerivAt 1 x
    have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = 1 / 2 := rfl
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - y 0 + B * (y 1 - 1 / 2))
        ((-1 : ℝ) • p0 + B • p1) x :=
      (((hasFDerivAt_const 1 x).sub hp0).add ((hp1.sub_const (1 / 2)).const_mul B)).congr_fderiv
        (by ext h; simp [p0, p1])
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 1 - 1 / 2) + B * y 0)
        (B • p0 + (-1 : ℝ) • p1) x :=
      (((hp1.sub_const (1 / 2)).neg).add (hp0.const_mul B)).congr_fderiv
        (by ext h; simp [p0, p1]; ring)
    have hw_fd : HasFDerivAt w ((-2 : ℝ) • p0 + (2 * B) • p1) x := by
      refine (((h1.pow 2).add (h2.pow 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ hw_eq y)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [p0, p1, hx0, hx1]; ring
    exact (hasGradientAt_two hw_fd).gradient
  have hinner : ⟪∇ w x, ∇ η x⟫_ℝ = -(27 / 8) * B := by
    rw [hgrad_wx, hgrad_ηx, PiLp.inner_apply, Fin.sum_univ_two]
    simp; ring
  refine ⟨(hu_cd.of_le (by simp)).contDiffOn, hweak, by linarith [hwx], ?_⟩
  rw [hwx, hηx_rpow, hηx, hnorm_ηx, hinner]
  have hcalc_rhs : (1 : ℝ) ^ 2 * (81 / 256) + C * (256 / 81) ^ 3 * (27 / 16) ^ 4 =
      81 / 256 + 256 * C := by ring
  have hcalc_lhs : -(γ - 1) * (1 : ℝ)⁻¹ * ‖∇ w x‖ ^ 2 * (81 / 256) - 2 * γ * (-(27 / 8) * B) =
      (27 / 4) * B := by dsimp only [γ]; ring
  rw [hcalc_rhs, hcalc_lhs]
  linarith [abs_nonneg C, le_abs_self C, hB_gt]

/-- In `G_1` (TeX lines 890–895, 916, 935), `C(N, p, q) = χ_q C₁(p, q) + C₂(N, q)` vanishes
identically at `q = (N + 1) / N ∈ G_1` (`N ≥ 2`), causing division by zero in `β = 1 + 1 / C`;
moreover `(2, 5, 1) ∈ G_1` hits the `1 - q = 0` singularity of `C₁(p, q)`. -/
theorem erratum_G1_C_zero_at_crit :
    (∀ {N : ℕ}, 2 ≤ N → ∀ {p : ℝ}, ((N : ℝ) + 3) / ((N : ℝ) - 1) ≤ p →
      inG1 N p (((N : ℝ) + 1) / (N : ℝ)) ∧
        (if ((N : ℝ) + 1) / (N : ℝ) < 1 then g1C1 p (((N : ℝ) + 1) / (N : ℝ)) else 0) +
          g1C2 N (((N : ℝ) + 1) / (N : ℝ)) = 0) ∧
    (inG1 2 5 1 ∧ (1 : ℝ) - 1 = 0) := by
  refine ⟨fun {N} hN {p} hp ↦ ?_, ?_⟩
  · have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < N := by linarith
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hp1 : 0 < p + 1 := by
      have : (1 : ℝ) < ((N : ℝ) + 3) / ((N : ℝ) - 1) := by rw [lt_div_iff₀ hN1_pos]; linarith
      linarith
    have hq_lt : ((N : ℝ) + 1) / (N : ℝ) < 2 * p / (p + 1) := by
      rw [div_lt_div_iff₀ hN_pos hp1]
      have h1 : (N : ℝ) + 3 ≤ p * ((N : ℝ) - 1) := (div_le_iff₀ hN1_pos).1 hp
      nlinarith
    have hq_nlt : ¬(((N : ℝ) + 1) / (N : ℝ) < 1) := by
      rw [not_lt, le_div_iff₀ hN_pos]; linarith
    refine ⟨⟨hp, hq_lt⟩, ?_⟩
    simp only [hq_nlt, ↓reduceIte, zero_add]
    change 4 * (N : ℝ) * (((N : ℝ) + 1) / (N : ℝ) - ((N : ℝ) + 1) / (N : ℝ)) ^ 2 = 0
    ring
  · exact ⟨⟨by norm_num, by norm_num⟩, sub_self 1⟩

/-- For `q < 0`, TeX line 909's claim `|q - 1| ≤ 1` fails (`|q - 1| = 1 - q > 1`), whereas
`-M * α * (q - 1) * r ≤ 0` holds directly whenever `0 < M`, `α < 0`, `q ≤ 1`, and `0 ≤ r`. -/
theorem erratum_G1_abs_q_sub_one :
    (∀ {q : ℝ}, q < 0 → ¬(|q - 1| ≤ (1 : ℝ))) ∧
    (∀ {M α q r : ℝ}, 0 < M → α < 0 → q ≤ 1 → 0 ≤ r → -M * α * (q - 1) * r ≤ 0) := by
  refine ⟨fun {q} hq hle ↦ ?_, fun {M α q r} hM hα hq hr ↦ ?_⟩
  · have hle' : -(q - 1) ≤ 1 := by rwa [abs_of_neg (by linarith)] at hle
    linarith
  · have hma : 0 ≤ -M * α := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hma (sub_nonpos.2 hq)) hr

end OrthogonalFrameAndG1

section CutoffAndUniversalEstimate

/-- For `1 < q < 2` (which occurs in both `G_2` and `G_4`), the source cut-off exponent
`a = max 0 (2 - q)` leaves `(q - 3) / 2 + a = (1 - q) / 2 < 0` in TeX lines 1057 and 1190. -/
theorem erratum_cutoff_exp_neg_of_one_lt_lt_two :
    (∀ {q : ℝ}, 1 < q → q < 2 → (q - 3) / 2 + max (0 : ℝ) (2 - q) < 0) ∧
    inG2 4 (7 / 3) (3 / 2) ∧ inG4 4 0 (5 / 3) ∧
    inG2 5 2 (3 / 2) ∧ inG4 5 0 (3 / 2) := by
  refine ⟨fun {q} hq1 hq2 ↦ ?_,
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  · rw [max_eq_right (sub_nonneg.2 hq2.le)]
    linarith

/-- Counterexample to the directional formulation of `(assum-g)` (TeX line 505): for `p > 1`
and `μ > 0`, the continuous function `g(x) = μ ‖x‖^q + ‖x‖^{q+1} x₀² x₁² / (1 + (x₀ x₁ - 1)²
‖x‖⁴)` (`q = 2p / (p + 1)`) satisfies `‖s • ξ‖^{-q} g(s • ξ) → μ` (`s → ∞`) along every
fixed nonzero ray `ξ ≠ 0`, yet diverges to `+∞` along `z_k = (k + 1) e₀ + (k + 1)⁻¹ e₁`,
violating both the uniform `cocompact` limit `μ` and TeX line 1469's bound `≤ 2 μ`. -/
theorem erratum_directional_assum_g_not_cocompact {p μ : ℝ} (hp : 1 < p) (hμ : 0 < μ) :
    let q : ℝ := 2 * p / (p + 1)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      μ * ‖x‖ ^ q + ‖x‖ ^ (q + 1) * (x 0 ^ 2 * x 1 ^ 2) /
        (1 + (x 0 * x 1 - 1) ^ 2 * ‖x‖ ^ 4)
    let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[(k : ℝ) + 1, ((k : ℝ) + 1)⁻¹]
    Continuous g ∧ (∀ x, 0 ≤ g x) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 →
      Tendsto (fun s : ℝ ↦ ‖s • ξ‖ ^ (-q) * g (s • ξ)) atTop (𝓝 μ)) ∧
    Tendsto (fun k : ℕ ↦ ‖z k‖ ^ (-q) * g (z k)) atTop atTop ∧
    ¬ Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-q) * g x) (cocompact _) (𝓝 μ) := by
  intro q g z
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpp1 : 0 < p + 1 := by linarith
  have hq_pos : 0 < q := div_pos (by positivity) hpp1
  have hden_pos : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 < 1 + (x 0 * x 1 - 1) ^ 2 * ‖x‖ ^ 4 := fun x ↦ by positivity
  have hg_cont : Continuous g := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    have hq1_pos : 0 < q + 1 := by linarith
    refine (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le)).add ?_
    exact ((continuous_norm.rpow_const fun _ ↦ Or.inr hq1_pos.le).mul
      ((hc0.pow 2).mul (hc1.pow 2))).div
      (continuous_const.add (((((hc0.mul hc1).sub continuous_const).pow 2).mul
        (continuous_norm.pow 4)))) (fun x ↦ (hden_pos x).ne')
  have hray : ∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 →
      Tendsto (fun s : ℝ ↦ ‖s • ξ‖ ^ (-q) * g (s • ξ)) atTop (𝓝 μ) := fun ξ hξ ↦ by
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    by_cases h0 : ξ 0 * ξ 1 = 0
    · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
      have hsn_pos : 0 < ‖s • ξ‖ := (mul_pos hs hξ_pos).trans_eq (by
        rw [norm_smul, Real.norm_of_nonneg hs.le])
      have hprod0 : (s • ξ) 0 ^ 2 * (s • ξ) 1 ^ 2 = 0 := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        calc (s * ξ 0) ^ 2 * (s * ξ 1) ^ 2 = s ^ 4 * (ξ 0 * ξ 1) ^ 2 := by ring
          _ = 0 := by rw [h0]; ring
      dsimp only [g]
      rw [hprod0, mul_zero, zero_div, add_zero, mul_left_comm, ← Real.rpow_add hsn_pos,
        neg_add_cancel, Real.rpow_zero, mul_one]
    · have hc_pos : 0 < |ξ 0 * ξ 1| := abs_pos.2 h0
      let r : ℝ := ‖ξ‖
      let c : ℝ := ξ 0 * ξ 1
      have hc_ne : c ≠ 0 := h0
      have hrem : Tendsto (fun s : ℝ ↦ (4 / r ^ 3) * s ^ (-3 : ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3))
      have hev : ∀ᶠ s in atTop,
          ‖s • ξ‖ ^ (-q) * g (s • ξ) ∈ Set.Icc μ (μ + (4 / r ^ 3) * s ^ (-3 : ℝ)) := by
        have hs1 : ∀ᶠ s : ℝ in atTop, max 1 (√(2 / |c|)) < s := eventually_gt_atTop _
        refine hs1.mono fun s hs ↦ ?_
        have hs_pos : 0 < s := lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) hs
        have hsqrt_lt : √(2 / |c|) < s := lt_of_le_of_lt (le_max_right _ _) hs
        have hs2c : 2 ≤ s ^ 2 * |c| := by
          have h1 : 2 / |c| < s ^ 2 := by
            rw [← Real.sqrt_sq hs_pos.le] at hsqrt_lt
            have h2 := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
          linarith [(div_lt_iff₀ hc_pos).1 h1]
        have hsn_eq : ‖s • ξ‖ = s * r := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hsn_pos : 0 < ‖s • ξ‖ := by rw [hsn_eq]; positivity
        have hexpr : ‖s • ξ‖ ^ (-q) * g (s • ξ) =
            μ + (s * r) * (s ^ 4 * c ^ 2) / (1 + (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4) := by
          have hq_canc : ‖s • ξ‖ ^ (-q) * ‖s • ξ‖ ^ q = 1 := by
            rw [← Real.rpow_add hsn_pos, neg_add_cancel, Real.rpow_zero]
          have hq1_canc : ‖s • ξ‖ ^ (-q) * ‖s • ξ‖ ^ (q + 1) = s * r := by
            rw [← Real.rpow_add hsn_pos, show -q + (q + 1) = 1 by ring, Real.rpow_one, hsn_eq]
          dsimp only [g]
          rw [mul_add, mul_left_comm _ μ, hq_canc, mul_one, mul_div_assoc', ← mul_assoc, hq1_canc]
          congr 2 <;> simp only [PiLp.smul_apply, smul_eq_mul, c, hsn_eq] <;> ring
        have hden_ge : s ^ 2 * |c| / 2 ≤ |s ^ 2 * c - 1| := by
          have htri : s ^ 2 * |c| - 1 ≤ |s ^ 2 * c - 1| := by
            have := abs_sub_abs_le_abs_sub (s ^ 2 * c) 1
            rw [abs_mul, abs_of_nonneg (sq_nonneg s), abs_one] at this
            linarith
          linarith
        have hden_sq : (s ^ 2 * |c| / 2) ^ 2 ≤ (s ^ 2 * c - 1) ^ 2 := by
          rw [← sq_abs (s ^ 2 * c - 1)]
          exact pow_le_pow_left₀ (by positivity) hden_ge 2
        have hden_lb : (c ^ 2 * r ^ 4 / 4) * s ^ 8 ≤ 1 + (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4 := by
          have h1 : (s ^ 2 * |c| / 2) ^ 2 * (s * r) ^ 4 ≤ (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4 :=
            mul_le_mul_of_nonneg_right hden_sq (by positivity)
          have h2 : (s ^ 2 * |c| / 2) ^ 2 * (s * r) ^ 4 = (c ^ 2 * r ^ 4 / 4) * s ^ 8 := by
            rw [mul_pow, div_pow, mul_pow, sq_abs, mul_pow]; ring
          linarith [h2 ▸ h1]
        have hfrac_le : (s * r) * (s ^ 4 * c ^ 2) / (1 + (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4) ≤
            (4 / r ^ 3) * s ^ (-3 : ℝ) := by
          have h1 : (s * r) * (s ^ 4 * c ^ 2) / (1 + (s ^ 2 * c - 1) ^ 2 * (s * r) ^ 4) ≤
              (s * r) * (s ^ 4 * c ^ 2) / ((c ^ 2 * r ^ 4 / 4) * s ^ 8) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
          refine h1.trans_eq ?_
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
            Real.rpow_natCast]
          have hcsq : c ^ 2 ≠ 0 := pow_ne_zero 2 h0
          field_simp [hs_pos.ne', hξ_pos.ne', hcsq, hc_ne]
        rw [hexpr]
        exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [add_zero] using tendsto_const_nhds.add hrem)
        (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hz_norm_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖z k‖ := fun k ↦ by
    have h0 : z k 0 = (k : ℝ) + 1 := by simp [z]
    have h1 := PiLp.norm_apply_le (z k) 0
    rwa [h0, Real.norm_of_nonneg (by positivity)] at h1
  have hz_eq : ∀ k : ℕ, ‖z k‖ ^ (-q) * g (z k) = μ + ‖z k‖ := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hzn_pos : 0 < ‖z k‖ := lt_of_lt_of_le hk_pos (hz_norm_ge k)
    have hprod1 : z k 0 * z k 1 = 1 := by
      simp [z, mul_inv_cancel₀ hk_pos.ne']
    have hsq1 : z k 0 ^ 2 * z k 1 ^ 2 = 1 := by
      calc z k 0 ^ 2 * z k 1 ^ 2 = (z k 0 * z k 1) ^ 2 := by ring
        _ = 1 := by rw [hprod1, one_pow]
    dsimp only [g]
    rw [hprod1, hsq1, sub_self, zero_pow two_ne_zero, zero_mul, add_zero, div_one, mul_one,
      mul_add, mul_left_comm _ μ, ← Real.rpow_add hzn_pos, neg_add_cancel, Real.rpow_zero, mul_one,
      ← Real.rpow_add hzn_pos, show -q + (q + 1) = 1 by ring, Real.rpow_one]
  have hz_norm_atTop : Tendsto (fun k : ℕ ↦ ‖z k‖) atTop atTop :=
    tendsto_atTop_mono hz_norm_ge
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hz_atTop : Tendsto (fun k : ℕ ↦ ‖z k‖ ^ (-q) * g (z k)) atTop atTop := by
    simp_rw [hz_eq]
    exact tendsto_const_nhds.add_atTop hz_norm_atTop
  have hnot_cc :
      ¬ Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-q) * g x) (cocompact _) (𝓝 μ) := by
    intro hcc
    have hz_cc : Tendsto z atTop (cocompact (EuclideanSpace ℝ (Fin 2))) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact hz_norm_atTop
    have hcomp := hcc.comp hz_cc
    have hgt : ∀ᶠ k in atTop, μ + 1 < ‖z k‖ ^ (-q) * g (z k) :=
      hz_atTop.eventually_gt_atTop (μ + 1)
    have hlt : ∀ᶠ k in atTop, ‖z k‖ ^ (-q) * g (z k) < μ + 1 :=
      hcomp.eventually (isOpen_Iio.mem_nhds (Set.mem_Iio.2 (lt_add_one μ)))
    obtain ⟨k, hk1, hk2⟩ := (hgt.and hlt).exists
    linarith
  exact ⟨hg_cont, fun x ↦ by dsimp only [g]; positivity, hray, hz_atTop, hnot_cc⟩

private lemma unit_ball_ne_top :
    (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ : Opens _) ≠ ⊤ := by
  intro h
  have hmem : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    change (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      ((⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)
    rw [h]; trivial
  rw [mem_ball_zero_iff] at hmem
  have h0 : |(2 : ℝ)| ≤ ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ :=
    PiLp.norm_apply_le (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) 0
  norm_num at h0
  linarith

private lemma infDist_unit_ball_zero :
    infDist (0 : EuclideanSpace ℝ (Fin 2)) (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 1 := by
  refine le_antisymm ?_ ?_
  · have hmem : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      have h0 : |(1 : ℝ)| ≤ ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ :=
        PiLp.norm_apply_le (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0
      simpa using h0
    have hnsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hnorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      nlinarith [norm_nonneg (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), hnsq]
    calc infDist (0 : EuclideanSpace ℝ (Fin 2)) (ball 0 1)ᶜ
        ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] := Metric.infDist_le_dist_of_mem hmem
      _ = 1 := by rw [dist_zero_left, hnorm]
  · have hne : ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ).Nonempty :=
      ⟨(!₂[2, 0] : EuclideanSpace ℝ (Fin 2)), fun h ↦ by
        rw [mem_ball_zero_iff] at h
        have h0 := PiLp.norm_apply_le (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) 0
        norm_num at h0; linarith⟩
    refine (Metric.le_infDist hne).2 fun y hy ↦ ?_
    rw [mem_compl_iff, mem_ball_zero_iff] at hy
    simpa [dist_zero_left] using not_lt.1 hy

private lemma four_pow_ge (n : ℕ) : (n : ℝ) + 1 ≤ (4 : ℝ) ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
    calc (k : ℝ) + 1 + 1 ≤ (4 : ℝ) ^ (k + 2) + 1 := by linarith
      _ ≤ (4 : ℝ) ^ (k + 2) + 3 * (4 : ℝ) ^ (k + 2) := by linarith
      _ = (4 : ℝ) ^ (k + 1 + 2) := by ring

private lemma trace_smulRight_two (a : ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      ((a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = a := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two]
  have hb00 : (b 0) 0 = 1 := by
    rw [← EuclideanSpace.inner_basisFun_real, real_inner_self_eq_norm_sq, b.orthonormal.1 0,
      one_pow]
  have hb10 : (b 1) 0 = 0 := by
    rw [← EuclideanSpace.inner_basisFun_real]; exact b.orthonormal.2 (by decide)
  change ⟪b 0, (a * (b 0) 0) • b 0⟫_ℝ + ⟪b 1, (a * (b 1) 0) • b 0⟫_ℝ = a
  rw [hb00, hb10, mul_one, mul_zero, zero_smul, inner_zero_right, add_zero, real_inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, mul_one]

/-- Direct counterexample to Theorem `them:f-g` (i) (TeX lines 498–512) under the preprint's
literal fixed-ray directional `(assum-g)` (TeX line 505): for `N = 2, p = 2, l = 1, μ = 1`,
`f(s) = s^2`, and a continuous `g : ℝ² → ℝ` modified on disjoint tiny balls around
`c_n = (R_n, R_n⁻¹)` (`R_n = 4^{n+2}`), every fixed nonzero ray `s • ξ` (`ξ ≠ 0`) eventually
escapes all modified balls so `‖s • ξ‖^{-4/3} g(s • ξ) → 1`, yet the quadratic weak solutions
`u_n(x) = 2 R_n + R_n x₀ + R_n⁻¹ x₁ + (8 R_n²)⁻¹ (x₀² + x₁²)` on `Ω = B₁(0)` satisfy
`u_n(0) = 2 R_n → ∞`, violating `u(x) + ‖∇u(x)‖^{2/3} ≤ C (1 + dist(x, ∂Ω)^{-2})` for every
`C : ℝ`. -/
theorem erratum_them_fg_directional_counterexample :
    ∃ (p l μ : ℝ) (f : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      1 < p ∧ p < (((2 : ℕ) : ℝ) + 3) / (((2 : ℕ) : ℝ) - 1) ∧
      0 < l ∧ 0 < μ ∧
      ContinuousOn f (Set.Ici 0) ∧ Continuous g ∧
      Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 l) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 →
        Tendsto (fun s : ℝ ↦ ‖s • ξ‖ ^ (-(2 * p / (p + 1))) * g (s • ξ)) atTop (𝓝 μ)) ∧
      ∀ C : ℝ, ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
          (x : EuclideanSpace ℝ (Fin 2)),
        Ω ≠ ⊤ ∧ IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsWeakSolutionFG 2 f g Ω u ∧
        C * (1 + infDist x (Ω : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ^ (-(2 / (p - 1)))) <
          u x + ‖∇ u x‖ ^ (2 / (p + 1)) := by
  let R : ℕ → ℝ := fun n ↦ (4 : ℝ) ^ (n + 2)
  let c : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ !₂[R n, (R n)⁻¹]
  let r : ℕ → ℝ := fun n ↦ (4 * (R n) ^ 2)⁻¹
  let u_seq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x ↦
    2 * R n + R n * x 0 + (R n)⁻¹ * x 1 + (8 * (R n) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2)
  let x_inv : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun n z ↦
    (r n)⁻¹ • (z - c n)
  let h : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n z ↦
    -(2 * (R n) ^ 2)⁻¹ - (u_seq n (x_inv n z)) ^ 2
  let χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n z ↦
    max (0 : ℝ) (min 1 (2 - ‖z - c n‖ / r n))
  let q : ℝ := 4 / 3
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    ‖z‖ ^ q + ∑' n : ℕ, χ n z * (h n z - ‖z‖ ^ q)
  let f : ℝ → ℝ := fun s ↦ s ^ 2
  have hR_ge : ∀ n : ℕ, (16 : ℝ) ≤ R n := fun n ↦ by
    dsimp only [R]
    calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
      _ ≤ (4 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ lt_of_lt_of_le (by norm_num) (hR_ge n)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by dsimp only [r]; positivity
  have h2r_lt : ∀ n : ℕ, 2 * r n < (R n)⁻¹ := fun n ↦ by
    have hR1 : 1 < 2 * R n := by linarith [hR_ge n]
    dsimp only [r]
    rw [show 2 * (4 * (R n) ^ 2)⁻¹ = (2 * R n * R n)⁻¹ by ring]
    exact inv_strictAnti₀ (hR_pos n) (by nlinarith [hR_pos n])
  have h2r_lt_one : ∀ n : ℕ, 2 * r n < 1 / 16 := fun n ↦ by
    have hR16 : 16 ≤ R n := hR_ge n
    rw [one_div]
    exact (h2r_lt n).trans_le ((inv_le_inv₀ (hR_pos n) (by norm_num)).2 hR16)
  have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hu_cont : ∀ n : ℕ, Continuous (u_seq n) := fun n ↦
    (((continuous_const.add (continuous_const.mul hc0)).add
      (continuous_const.mul hc1)).add
      (continuous_const.mul ((hc0.pow 2).add (hc1.pow 2))))
  have hh_cont : ∀ n : ℕ, Continuous (h n) := fun n ↦ by
    have hxinv_cont : Continuous (x_inv n) := by
      dsimp only [x_inv]
      exact (continuous_id.sub continuous_const).const_smul (r n)⁻¹
    exact continuous_const.sub (((hu_cont n).comp hxinv_cont).pow 2)
  have hχ_cont : ∀ n : ℕ, Continuous (χ n) := fun n ↦
    continuous_const.max (continuous_const.min
      (continuous_const.sub (((continuous_id.sub continuous_const).norm).div_const (r n))))
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    let N₀ : ℕ := Nat.ceil (‖z‖ + 2)
    have hvan : ∀ z' ∈ ball z 1, ∀ n : ℕ, N₀ ≤ n → χ n z' = 0 := fun z' hz' n hn ↦ by
      have hnz' : ‖z'‖ < ‖z‖ + 1 := by
        calc ‖z'‖ = ‖(z' - z) + z‖ := by rw [sub_add_cancel]
          _ ≤ ‖z' - z‖ + ‖z‖ := norm_add_le _ _
          _ < 1 + ‖z‖ := by linarith [mem_ball.1 hz', dist_eq_norm z' z]
          _ = ‖z‖ + 1 := add_comm _ _
      have hRn_gt : ‖z‖ + 2 < R n := by
        have h1 : ‖z‖ + 2 ≤ (N₀ : ℝ) := Nat.le_ceil _
        have h2 : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
        have h3 : (n : ℝ) + 1 ≤ R n := four_pow_ge n
        linarith
      have h0_le : |z' 0 - R n| ≤ ‖z' - c n‖ := by
        simpa [c] using PiLp.norm_apply_le (z' - c n) 0
      have hz'0_le : z' 0 ≤ ‖z'‖ := le_trans (le_abs_self _) (by
        simpa using PiLp.norm_apply_le z' 0)
      have hdist : 2 * r n ≤ ‖z' - c n‖ := by
        have hlt1 : 1 < R n - z' 0 := by linarith
        have hlt2 : 1 < |z' 0 - R n| := by rw [abs_sub_comm]; exact hlt1.trans_le (le_abs_self _)
        linarith [h2r_lt_one n]
      dsimp only [χ]
      have hle0 : 2 - ‖z' - c n‖ / r n ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (hr_pos n)]
        exact hdist
      exact max_eq_left (min_le_right 1 _ |>.trans hle0)
    have heq : g =ᶠ[𝓝 z]
        fun z' ↦ ‖z'‖ ^ q + ∑ n ∈ Finset.range N₀, χ n z' * (h n z' - ‖z'‖ ^ q) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z' hz'
      dsimp only [g]
      congr 1
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [hvan z' hz' n hn, zero_mul]
    have hnorm_q : Continuous (fun z' : EuclideanSpace ℝ (Fin 2) ↦ ‖z'‖ ^ q) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num [q])
    have hfin_cont : ∀ k : ℕ, Continuous
        (fun z' ↦ ∑ n ∈ Finset.range k, χ n z' * (h n z' - ‖z'‖ ^ q)) := fun k ↦ by
      induction k with
      | zero => simpa using continuous_const
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((hχ_cont k).mul ((hh_cont k).sub hnorm_q))
    have hsum_cont : Continuous
        (fun z' ↦ ‖z'‖ ^ q + ∑ n ∈ Finset.range N₀, χ n z' * (h n z' - ‖z'‖ ^ q)) :=
      hnorm_q.add (hfin_cont N₀)
    exact (hsum_cont.continuousAt).congr heq.symm
  have hf_cont : ContinuousOn f (Set.Ici 0) := (continuous_pow 2).continuousOn
  have hf_lim : Tendsto (fun s : ℝ ↦ s ^ (-(2 : ℝ)) * f s) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    dsimp only [f]
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
    field_simp [hs.ne']
  have hray : ∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 →
      Tendsto (fun s : ℝ ↦ ‖s • ξ‖ ^ (-(2 * (2 : ℝ) / (2 + 1))) * g (s • ξ)) atTop (𝓝 1) := by
    intro ξ hξ
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hexp : -(2 * (2 : ℝ) / (2 + 1)) = -q := by norm_num [q]
    rw [hexp]
    have hnot_in : ∀ᶠ s : ℝ in atTop, ∀ n : ℕ, 2 * r n ≤ ‖s • ξ - c n‖ := by
      by_cases h1 : ξ 1 = 0
      · refine (eventually_gt_atTop (0 : ℝ)).mono fun s _ n ↦ ?_
        have hcomp : |((s • ξ - c n) 1)| = (R n)⁻¹ := by
          simp [c, h1, abs_of_pos (inv_pos.2 (hR_pos n))]
        have hnorm : |(s • ξ - c n) 1| ≤ ‖s • ξ - c n‖ := PiLp.norm_apply_le (s • ξ - c n) 1
        linarith [h2r_lt n]
      · have h1_pos : 0 < |ξ 1| := abs_pos.2 h1
        refine (eventually_gt_atTop (2 / |ξ 1|)).mono fun s hs n ↦ ?_
        have hs_pos : 0 < s := lt_trans (by positivity) hs
        have hsξ1 : 2 < |s * ξ 1| := by
          rw [abs_mul, abs_of_pos hs_pos]
          exact (div_lt_iff₀ h1_pos).1 hs
        have hRn_inv : (R n)⁻¹ < 1 := by
          rw [inv_lt_one_iff₀]; right; linarith [hR_ge n]
        have hcomp : 1 < |((s • ξ - c n) 1)| := by
          have htri := abs_sub_abs_le_abs_sub (s * ξ 1) (R n)⁻¹
          have hinv_abs : |(R n)⁻¹| = (R n)⁻¹ := abs_of_pos (inv_pos.2 (hR_pos n))
          change 1 < |s * ξ 1 - (R n)⁻¹|
          linarith
        have hnorm : |(s • ξ - c n) 1| ≤ ‖s • ξ - c n‖ := PiLp.norm_apply_le (s • ξ - c n) 1
        linarith [h2r_lt_one n]
    refine tendsto_const_nhds.congr'
      (((eventually_gt_atTop (0 : ℝ)).and hnot_in).mono fun s hs ↦ ?_)
    have hs_pos : 0 < s := hs.1
    have hsn_pos : 0 < ‖s • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]; exact mul_pos hs_pos hξ_pos
    have hg_eq : g (s • ξ) = ‖s • ξ‖ ^ q := by
      dsimp only [g]
      have hfn0 : ∀ n : ℕ, χ n (s • ξ) * (h n (s • ξ) - ‖s • ξ‖ ^ q) = 0 := fun n ↦ by
        have hle0 : 2 - ‖s • ξ - c n‖ / r n ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ (hr_pos n)]
          exact hs.2 n
        have hχ0 : χ n (s • ξ) = 0 := max_eq_left (min_le_right 1 _ |>.trans hle0)
        simp [hχ0]
      simp_rw [hfn0, tsum_zero, add_zero]
    dsimp only
    rw [hg_eq, ← Real.rpow_add hsn_pos, neg_add_cancel, Real.rpow_zero]
  refine ⟨2, 1, 1, f, g, one_lt_two, by norm_num, zero_lt_one, zero_lt_one,
    hf_cont, hg_cont, hf_lim, hray, fun C ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  have hRn_gt : max C 0 < R n := lt_of_lt_of_le hn (le_trans (by linarith) (four_pow_ge n))
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  refine ⟨Ω, u_seq n, 0, unit_ball_ne_top,
    (convex_ball 0 1).isConnected (nonempty_ball.mpr zero_lt_one),
    mem_ball_self zero_lt_one, ?_, ?_⟩
  · let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
    have hu_cd : ContDiff ℝ ⊤ (u_seq n) := by
      have hc0_cd : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := p0.contDiff
      have hc1_cd : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := p1.contDiff
      exact (((contDiff_const.add (contDiff_const.mul hc0_cd)).add
        (contDiff_const.mul hc1_cd)).add
        (contDiff_const.mul ((hc0_cd.pow 2).add (hc1_cd.pow 2))))
    have hgrad_u : ∀ x : EuclideanSpace ℝ (Fin 2),
        ∇ (u_seq n) x = c n + r n • x := fun x ↦ by
      have hp0 := proj_hasFDerivAt 0 x
      have hp1 := proj_hasFDerivAt 1 x
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (8 * (R n) ^ 2)⁻¹ * (y 0 ^ 2 + y 1 ^ 2))
          ((r n * x 0) • p0 + (r n * x 1) • p1) x := by
        have h1 := (((hp0.pow 2).add (hp1.pow 2)).const_mul (8 * (R n) ^ 2)⁻¹)
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [p0, p1, r]; ring
      have hfd : HasFDerivAt (u_seq n)
          ((R n + r n * x 0) • p0 + ((R n)⁻¹ + r n * x 1) • p1) x := by
        have h0 := (hasFDerivAt_const (2 * R n) x).add (hp0.const_mul (R n))
        have h1 := (h0.add (hp1.const_mul (R n)⁻¹)).add hsq
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [p0, p1]; ring
      refine (hasGradientAt_two hfd).gradient.trans ?_
      ext i; fin_cases i <;> simp [c]
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      r n • ContinuousLinearMap.id ℝ _
    have hlap : ∀ x : EuclideanSpace ℝ (Fin 2), Δ (u_seq n) x = (2 * (R n) ^ 2)⁻¹ := fun x ↦ by
      have hu1 : ContDiff ℝ 1 (fderiv ℝ (u_seq n)) :=
        (hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (by norm_num)
      have hdiff : DifferentiableAt ℝ (fderiv ℝ (u_seq n)) x := (hu1.differentiable one_ne_zero) x
      have hfg_fd : HasFDerivAt (∇ (u_seq n)) L x := by
        have hlin : (∇ (u_seq n)) = (fun _ ↦ c n) + ⇑L := by
          ext y i; rw [hgrad_u y, Pi.add_apply]; simp [L]
        rw [hlin]
        exact ((hasFDerivAt_const (c n) x).add L.hasFDerivAt).congr_fderiv (zero_add L)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
      have hsum : ∀ i : Fin 2, fderiv ℝ (fun z ↦ fderiv ℝ (u_seq n) z (b i)) x (b i) =
          ⟪L (b i), b i⟫_ℝ := fun i ↦ by
        have hconst : fderiv ℝ (fun z ↦ fderiv ℝ (u_seq n) z (b i)) x (b i) =
            fderiv ℝ (fderiv ℝ (u_seq n)) x (b i) (b i) := by
          rw [fderiv_clm_apply hdiff (differentiableAt_const (b i))]; simp
        exact hconst.trans
          ((TauCeti.PDE.inner_fderiv_gradient_eq (u_seq n) x (b i) (b i)).symm.trans
            (by rw [hfg_fd.fderiv]))
      simp_rw [hsum, Fin.sum_univ_two]
      change ⟪r n • b 0, b 0⟫_ℝ + ⟪r n • b 1, b 1⟫_ℝ = (2 * (R n) ^ 2)⁻¹
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, b.orthonormal.1 0, b.orthonormal.1 1, one_pow, mul_one]
      dsimp only [r]; ring
    have hg_eval : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        g (∇ (u_seq n) x) = -(2 * (R n) ^ 2)⁻¹ - (u_seq n x) ^ 2 := fun x hx ↦ by
      have hx_norm : ‖x‖ < 1 := by simpa [Ω, mem_ball_zero_iff] using hx
      have hz_in : ‖∇ (u_seq n) x - c n‖ < r n := by
        rw [hgrad_u x, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
        exact mul_lt_of_lt_one_right (hr_pos n) hx_norm
      have hχn : χ n (∇ (u_seq n) x) = 1 := by
        have hlt1 : ‖∇ (u_seq n) x - c n‖ / r n < 1 := (div_lt_one (hr_pos n)).2 hz_in
        dsimp only [χ]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hχm : ∀ m : ℕ, m ≠ n → χ m (∇ (u_seq n) x) = 0 := fun m hmn ↦ by
        have hdist_R : 48 ≤ |R n - R m| := by
          rcases lt_or_gt_of_ne hmn with hlt | hgt
          · have h1 : 4 * R m ≤ R n := by
              dsimp only [R]
              have hle : (4 : ℝ) ^ (m + 1 + 2) ≤ (4 : ℝ) ^ (n + 2) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              calc 4 * (4 : ℝ) ^ (m + 2) = (4 : ℝ) ^ (m + 1 + 2) := by ring
                _ ≤ (4 : ℝ) ^ (n + 2) := hle
            have h2 : 3 * R m ≤ R n - R m := by linarith
            have h3 : 48 ≤ 3 * R m := by linarith [hR_ge m]
            exact le_trans (by linarith) (le_abs_self _)
          · have h1 : 4 * R n ≤ R m := by
              dsimp only [R]
              have hle : (4 : ℝ) ^ (n + 1 + 2) ≤ (4 : ℝ) ^ (m + 2) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              calc 4 * (4 : ℝ) ^ (n + 2) = (4 : ℝ) ^ (n + 1 + 2) := by ring
                _ ≤ (4 : ℝ) ^ (m + 2) := hle
            have h2 : 48 ≤ R m - R n := by linarith [hR_ge n]
            rw [abs_sub_comm]
            exact h2.trans (le_abs_self _)
        have hdist_c : 48 ≤ ‖c n - c m‖ := by
          have h0 : |(c n - c m) 0| ≤ ‖c n - c m‖ := PiLp.norm_apply_le (c n - c m) 0
          simpa [c] using hdist_R.trans h0
        have hdist_m : 2 * r m ≤ ‖∇ (u_seq n) x - c m‖ := by
          have htri : ‖c n - c m‖ ≤ ‖c n - ∇ (u_seq n) x‖ + ‖∇ (u_seq n) x - c m‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have hsym : ‖c n - ∇ (u_seq n) x‖ = ‖∇ (u_seq n) x - c n‖ := norm_sub_rev _ _
          linarith [h2r_lt_one n, h2r_lt_one m]
        dsimp only [χ]
        have hle0 : 2 - ‖∇ (u_seq n) x - c m‖ / r m ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ (hr_pos m)]; exact hdist_m
        exact max_eq_left (min_le_right 1 _ |>.trans hle0)
      have hxinv : x_inv n (∇ (u_seq n) x) = x := by
        dsimp only [x_inv]
        rw [hgrad_u x, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hr_pos n).ne', one_smul]
      dsimp only [g]
      rw [tsum_eq_single n (fun m hm ↦ by rw [hχm m hm, zero_mul]), hχn, one_mul]
      dsimp only [h]
      rw [hxinv]
      ring
    refine
      { dim_ge_two := le_rfl
        f_cont := hf_cont
        g_cont := hg_cont
        contDiffOn := (hu_cd.of_le (by simp)).contDiffOn
        nonneg := fun x hx ↦ by
          have hyn : ‖x‖ < 1 := by simpa [Ω, mem_ball_zero_iff] using hx
          have h0 : |x 0| < 1 := (PiLp.norm_apply_le x 0).trans_lt hyn
          have h1 : |x 1| < 1 := (PiLp.norm_apply_le x 1).trans_lt hyn
          have h0_lo : -1 < x 0 := (abs_lt.1 h0).1
          have h1_lo : -1 < x 1 := (abs_lt.1 h1).1
          have hR_ge16 := hR_ge n
          have hinv_le : (R n)⁻¹ ≤ 1 := by
            rw [inv_le_one_iff₀]; right; linarith
          have hx0_mul : -R n ≤ R n * x 0 := by nlinarith [hR_pos n]
          have hx1_mul : -(R n)⁻¹ ≤ (R n)⁻¹ * x 1 := by
            have hinv_pos : 0 < (R n)⁻¹ := inv_pos.2 (hR_pos n)
            nlinarith
          have hsq_nn : 0 ≤ (8 * (R n) ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2) := by positivity
          dsimp only [u_seq]
          linarith
        weak_eq := fun φ ↦ by
          have h1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
            (hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤))
            (φ.contDiff.of_le (by norm_num : (1 : ℕ∞) ≤ ∞)) φ.hasCompactSupport
          rw [h1, ← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
          · have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := φ.tsupport_subset hx
            dsimp only
            rw [hlap x, hg_eval x hxΩ]
            dsimp only [f]
            ring
          · simp [image_eq_zero_of_notMem_tsupport hx] }
  · rw [Opens.coe_mk, infDist_unit_ball_zero, Real.one_rpow]
    have hu0 : u_seq n 0 = 2 * R n := by simp [u_seq]
    have hg0 : 0 ≤ ‖∇ (u_seq n) 0‖ ^ ((2 : ℝ) / (2 + 1)) := Real.rpow_nonneg (norm_nonneg _) _
    have hC_le : C * (1 + 1) ≤ 2 * max C 0 := by
      have h1 : C ≤ max C 0 := le_max_left _ _
      linarith
    rw [hu0]
    linarith

/-- Non-vacuity witness for `IsWeakSolutionEq1` in parameter region `G_4`: `u(x) = 2 (x₀ + 2)^{1/2}`
on `Ω = B₁(0) ⊂ ℝ²` is positive, smooth, non-constant, and solves `-Δu = u^{-3} + (3/8) |∇u|^3`
with `(2, -3, 3) ∈ G_4`. -/
theorem nonvacuous_IsWeakSolutionEq1_G4 :
    let N : ℕ := 2
    let M : ℝ := 3 / 8
    let p : ℝ := -3
    let q : ℝ := 3
    let Ω : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 1, isOpen_ball⟩
    let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 2 * (x 0 + 2) ^ ((1 : ℝ) / 2)
    2 ≤ N ∧ 0 < M ∧ inG4 N p q ∧ Ω ≠ ⊤ ∧
      (∃ x y, x ∈ (Ω : Set _) ∧ y ∈ (Ω : Set _) ∧ u x ≠ u y) ∧
      IsWeakSolutionEq1 N M p q Ω u := by
  intro N M p q Ω u
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have hx02_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 < x 0 + 2 := fun x hx ↦ by
    have hyn : ‖x‖ < 1 := by simpa [Ω, mem_ball_zero_iff] using hx
    have h0 := (abs_lt.1 ((PiLp.norm_apply_le x 0).trans_lt hyn)).1
    linarith
  have hu_cd2 : ContDiffOn ℝ 2 u Ω := by
    intro x hx
    have harg_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + 2) x :=
      p0.contDiff.contDiffAt.add contDiffAt_const
    have hrpow : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) (x 0 + 2) :=
      Real.contDiffAt_rpow_const_of_ne (hx02_pos x hx).ne'
    exact (contDiffAt_const.mul (hrpow.comp x harg_cd)).contDiffWithinAt
  have hgrad_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ∇ u x = !₂[(x 0 + 2) ^ (-(1 / 2 : ℝ)), 0] := fun x hx ↦ by
    have hpos := hx02_pos x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t + 2) ^ ((1 : ℝ) / 2))
        ((x 0 + 2) ^ (-(1 / 2 : ℝ))) (x 0) := by
      have hd := ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hpos.ne')).comp (x 0)
        ((hasDerivAt_id (x 0)).add_const 2)).const_mul 2
      have hd' : HasDerivAt (fun t : ℝ ↦ 2 * (t + 2) ^ ((1 : ℝ) / 2))
          (2 * ((1 : ℝ) / 2 * (x 0 + 2) ^ ((1 : ℝ) / 2 - 1) * 1)) (x 0) := hd
      convert hd' using 1
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]
      ring
    have hfd : HasFDerivAt u (((x 0 + 2) ^ (-(1 / 2 : ℝ))) • p0 + (0 : ℝ) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
      have hc := h1.comp_hasFDerivAt x (proj_hasFDerivAt 0 x)
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [p0]
    exact (hasGradientAt_two hfd).gradient
  have hgrad_cd1 : ContDiffOn ℝ 1 (∇ u) Ω := by
    have hp1 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (!₂[(x 0 + 2) ^ (-(1 / 2 : ℝ)), 0] : EuclideanSpace ℝ (Fin 2))) Ω := by
      intro x hx
      have harg_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + 2) x :=
        p0.contDiff.contDiffAt.add contDiffAt_const
      have hrpow : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (x 0 + 2) :=
        Real.contDiffAt_rpow_const_of_ne (hx02_pos x hx).ne'
      let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0 + 2) ^ (-(1 / 2 : ℝ))
      have hf0 : ContDiffAt ℝ 1 f0 x := by
        change ContDiffAt ℝ 1
          ((fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + 2) x
        exact hrpow.comp x harg_cd
      let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (!₂[1, 0])
      have hvec : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (!₂[(y 0 + 2) ^ (-(1 / 2 : ℝ)), 0] :
          EuclideanSpace ℝ (Fin 2))) = fun y ↦ L (f0 y) := by
        ext y i; fin_cases i <;> simp [L, f0]
      rw [hvec]
      exact (L.contDiff.contDiffAt.comp x hf0).contDiffWithinAt
    exact hp1.congr fun x hx ↦ hgrad_eq x hx
  have hgrad_fderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      HasFDerivAt (∇ u) (((-(1 / 2 : ℝ) * (x 0 + 2) ^ (-(3 / 2 : ℝ))) • p0).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)) x := fun x hx ↦ by
    have hpos := hx02_pos x hx
    have hloc : ∇ u =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 2) ↦
        (!₂[(y 0 + 2) ^ (-(1 / 2 : ℝ)), 0] : EuclideanSpace ℝ (Fin 2)) :=
      eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ hgrad_eq y hy
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + 2) ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * (x 0 + 2) ^ (-(3 / 2 : ℝ))) (x 0) := by
      have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp (x 0)
        ((hasDerivAt_id (x 0)).add_const 2)
      have hd' : HasDerivAt (fun t : ℝ ↦ (t + 2) ^ (-(1 / 2 : ℝ)))
          (-(1 / 2 : ℝ) * (x 0 + 2) ^ (-(1 / 2 : ℝ) - 1) * 1) (x 0) := hd
      convert hd' using 1
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, mul_one]
    have hc := h1.comp_hasFDerivAt x (proj_hasFDerivAt 0 x)
    have hvec : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (!₂[(y 0 + 2) ^ (-(1 / 2 : ℝ)), 0] : EuclideanSpace ℝ (Fin 2)))
        (((-(1 / 2 : ℝ) * (x 0 + 2) ^ (-(3 / 2 : ℝ))) • p0).smulRight
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) x := by
      let b0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
      have hb00 : b0 0 = 1 := by
        rw [← EuclideanSpace.inner_basisFun_real, real_inner_self_eq_norm_sq,
          (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, one_pow]
      have hb01 : b0 1 = 0 := by
        rw [← EuclideanSpace.inner_basisFun_real]
        exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (by decide)
      have hsm : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (!₂[(y 0 + 2) ^ (-(1 / 2 : ℝ)), 0] : EuclideanSpace ℝ (Fin 2))) =
          fun y ↦ ((y 0 + 2) ^ (-(1 / 2 : ℝ))) • b0 := by
        ext y i; fin_cases i <;> simp [hb00, hb01]
      rw [hsm]
      exact hc.smul_const b0
    exact hvec.congr_of_eventuallyEq hloc
  refine ⟨le_rfl, by norm_num, ⟨by norm_num, by norm_num⟩, unit_ball_ne_top, ?_, ?_⟩
  · refine ⟨0, !₂[1 / 2, 0], mem_ball_self zero_lt_one, ?_, ?_⟩
    · simp only [Ω, Opens.coe_mk, mem_ball_zero_iff]
      have hsq : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)), hsq]
    · dsimp only [u]
      intro heq
      simp only [PiLp.zero_apply, Matrix.cons_val_zero, zero_add] at heq
      have h1 : (2 : ℝ) ^ ((1 : ℝ) / 2) = (5 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by linarith
      have h2 := congr_arg (fun t : ℝ ↦ t ^ (2 : ℝ)) h1
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2
  · refine
      { dim_ge_two := le_rfl
        M_pos := by norm_num
        contDiffOn := hu_cd2.of_le (by norm_num)
        pos := fun x hx ↦ mul_pos zero_lt_two (Real.rpow_pos_of_pos (hx02_pos x hx) _)
        locInt := by
          have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ u x‖ ^ q) Ω :=
            ((hgrad_cd1.continuousOn).norm.rpow_const fun _ _ ↦ Or.inr (by norm_num [q]))
          exact hcont.locallyIntegrableOn Ω.isOpen.measurableSet
        null_gradZero := fun hq ↦ by norm_num [q] at hq
        weak_eq := fun φ ↦ by
          have hweak_g := hgrad_cd1.hasWeakFDerivOn_fderiv (μ := volume)
          have h1 := hweak_g.integral_inner_gradient_eq_neg_integral_smul_trace φ
          have hsym : ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
              ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x, ∇ u x⟫_ℝ :=
            integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
          rw [hsym, h1, ← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
          · have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := φ.tsupport_subset hx
            have hpos := hx02_pos x hxΩ
            dsimp only
            rw [(hgrad_fderiv x hxΩ).fderiv, smul_eq_mul,
              trace_smulRight_two (-(1 / 2 : ℝ) * (x 0 + 2) ^ (-(3 / 2 : ℝ)))]
            have hnorm_u : ‖∇ u x‖ = (x 0 + 2) ^ (-(1 / 2 : ℝ)) := by
              have hsq : ‖∇ u x‖ ^ 2 = ((x 0 + 2) ^ (-(1 / 2 : ℝ))) ^ 2 := by
                rw [hgrad_eq x hxΩ, EuclideanSpace.norm_sq_eq]
                simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
              have hnn : 0 ≤ (x 0 + 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
              nlinarith [norm_nonneg (∇ u x)]
            have hu_rpow : (u x) ^ (-3 : ℝ) = (1 / 8 : ℝ) * (x 0 + 2) ^ (-(3 / 2 : ℝ)) := by
              dsimp only [u]
              rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
                show ((1 : ℝ) / 2) * (-3 : ℝ) = -(3 / 2 : ℝ) by norm_num,
                show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
                Real.rpow_natCast]
              norm_num
            have hdu_rpow : ‖∇ u x‖ ^ (3 : ℝ) = (x 0 + 2) ^ (-(3 / 2 : ℝ)) := by
              rw [hnorm_u, ← Real.rpow_mul hpos.le,
                show (-(1 / 2 : ℝ)) * (3 : ℝ) = -(3 / 2 : ℝ) by norm_num]
            dsimp only [M, p, q]
            rw [hu_rpow, hdu_rpow]
            ring
          · simp [image_eq_zero_of_notMem_tsupport hx] }

/-- Non-vacuity witness for `IsWeakSolutionFG` under the repaired uniform `cocompact` `(assum-g)`
condition (`theorem_fg_i`): `u(x) = 2 + x₀ - x₀² / 2` on `Ω = B₁(0) ⊂ ℝ²` is positive, smooth,
non-constant, and satisfies all hypotheses of `theorem_fg_i` with `p = 2, l = 1, μ = 1`. -/
theorem nonvacuous_IsWeakSolutionFG_cocompact :
    let N : ℕ := 2
    let p : ℝ := 2
    let l : ℝ := 1
    let μ : ℝ := 1
    let Ω : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 1, isOpen_ball⟩
    let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 2 + x 0 - x 0 ^ 2 / 2
    let f : ℝ → ℝ := fun s ↦ s ^ 2
    let h : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun z ↦ 1 - (2 + (1 - z 0) - (1 - z 0) ^ 2 / 2) ^ 2
    let g : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
      ‖z‖ ^ ((4 : ℝ) / 3) + max (0 : ℝ) (min 1 (3 - ‖z‖)) * (h z - ‖z‖ ^ ((4 : ℝ) / 3))
    2 ≤ N ∧ 1 < p ∧ p < (((N : ℝ) + 3) / ((N : ℝ) - 1)) ∧ 0 < l ∧ 0 < μ ∧
      ContinuousOn f (Set.Ici 0) ∧ Continuous g ∧
      Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 l) ∧
      Tendsto (fun z : EuclideanSpace ℝ (Fin N) ↦
        ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 μ) ∧
      Ω ≠ ⊤ ∧ (∃ x y, x ∈ (Ω : Set _) ∧ y ∈ (Ω : Set _) ∧ u x ≠ u y) ∧
      IsWeakSolutionFG N f g Ω u := by
  intro N p l μ Ω u f h g
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := p0.continuous
  have hg_cont : Continuous g := by
    have hnorm_q : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ ((4 : ℝ) / 3)) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)
    have hh_cont : Continuous h :=
      continuous_const.sub ((((continuous_const.add (continuous_const.sub hc0)).sub
        (((continuous_const.sub hc0).pow 2).div_const 2))).pow 2)
    have hcut_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
        max (0 : ℝ) (min 1 (3 - ‖z‖))) :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
    exact hnorm_q.add (hcut_cont.mul (hh_cont.sub hnorm_q))
  have hf_lim : Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 l) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    dsimp only [f, p, l]
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
    field_simp [hs.ne']
  have hg_lim : Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 μ) := by
    have hexp : -(2 * p / (p + 1)) = -((4 : ℝ) / 3) := by dsimp only [p]; norm_num
    rw [hexp]
    refine tendsto_const_nhds.congr'
      ((tendsto_norm_cocompact_atTop.eventually_ge_atTop (3 : ℝ)).mono fun z hz ↦ ?_)
    have hz_pos : 0 < ‖z‖ := by linarith
    have hcut0 : max (0 : ℝ) (min 1 (3 - ‖z‖)) = 0 :=
      max_eq_left (min_le_right 1 _ |>.trans (by linarith))
    dsimp only [g, μ]
    rw [hcut0, zero_mul, add_zero, ← Real.rpow_add hz_pos, neg_add_cancel, Real.rpow_zero]
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    (continuous_pow 2).continuousOn, hg_cont, hf_lim, hg_lim, unit_ball_ne_top, ?_, ?_⟩
  · refine ⟨0, !₂[1 / 2, 0], mem_ball_self zero_lt_one, ?_, ?_⟩
    · simp only [Ω, Opens.coe_mk, mem_ball_zero_iff]
      have hsq : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)), hsq]
    · dsimp only [u]; norm_num
  · have hu_cd : ContDiff ℝ ⊤ u :=
      (contDiff_const.add p0.contDiff).sub ((p0.contDiff.pow 2).div_const 2)
    have hgrad_u : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ u x = !₂[1 - x 0, 0] := fun x ↦ by
      have hp0 := proj_hasFDerivAt 0 x
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 / 2) (x 0 • p0) x :=
        (((hp0.pow 2).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by ring)).congr_fderiv
          (by ext v; simp [p0]; ring)
      have hfd : HasFDerivAt u ((1 - x 0) • p0 + (0 : ℝ) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
        (((hasFDerivAt_const 2 x).add hp0).sub hsq).congr_fderiv (by ext v; simp [p0]; ring)
      exact (hasGradientAt_two hfd).gradient
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (-p0).smulRight (b 0)
    have hL : ∀ z : EuclideanSpace ℝ (Fin 2), L z = !₂[-z 0, 0] := fun z ↦ by
      ext i; fin_cases i
      · change (-p0 z) * (b 0) 0 = -z 0; rw [basisFun_two_apply 0 0]; simp [p0]
      · change (-p0 z) * (b 0) 1 = 0; rw [basisFun_two_apply 0 1]; simp
    have hlap : ∀ x : EuclideanSpace ℝ (Fin 2), Δ u x = -1 := fun x ↦ by
      have hu1 : ContDiff ℝ 1 (fderiv ℝ u) :=
        (hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (by norm_num)
      have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x := (hu1.differentiable one_ne_zero) x
      have hfg_fd : HasFDerivAt (∇ u) L x := by
        have hlin : (∇ u) = (fun _ ↦ !₂[1, 0]) + ⇑L := by
          ext z i; rw [hgrad_u z, Pi.add_apply, hL z]; fin_cases i <;> simp; ring
        rw [hlin]
        exact ((hasFDerivAt_const !₂[1, 0] x).add L.hasFDerivAt).congr_fderiv (zero_add L)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
      have hsum : ∀ i : Fin 2, fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x (b i) =
          ⟪L (b i), b i⟫_ℝ := fun i ↦ by
        have hconst : fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x (b i) =
            fderiv ℝ (fderiv ℝ u) x (b i) (b i) := by
          rw [fderiv_clm_apply hdiff (differentiableAt_const (b i))]; simp
        exact hconst.trans ((TauCeti.PDE.inner_fderiv_gradient_eq u x (b i) (b i)).symm.trans
          (by rw [hfg_fd.fderiv]))
      rw [Fin.sum_univ_two, hsum 0, hsum 1]
      rw [EuclideanSpace.inner_basisFun_real, EuclideanSpace.inner_basisFun_real, hL, hL]
      dsimp only [b]
      simp
    refine
      { dim_ge_two := le_rfl
        f_cont := (continuous_pow 2).continuousOn
        g_cont := hg_cont
        contDiffOn := (hu_cd.of_le (by simp)).contDiffOn
        nonneg := fun x hx ↦ by
          have hyn : ‖x‖ < 1 := by simpa [Ω, mem_ball_zero_iff] using hx
          have h0 := abs_lt.1 ((PiLp.norm_apply_le x 0).trans_lt hyn)
          have hsq : x 0 ^ 2 < 1 := by nlinarith
          dsimp only [u]; linarith
        weak_eq := fun φ ↦ by
          have h1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
            (hu_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤))
            (φ.contDiff.of_le (by norm_num : (1 : ℕ∞) ≤ ∞)) φ.hasCompactSupport
          rw [h1, ← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
          · have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := φ.tsupport_subset hx
            have hyn : ‖x‖ < 1 := by simpa [Ω, mem_ball_zero_iff] using hxΩ
            have h0 := abs_lt.1 ((PiLp.norm_apply_le x 0).trans_lt hyn)
            have hgnorm : ‖∇ u x‖ ≤ 2 := by
              have hsq : ‖∇ u x‖ ^ 2 = (1 - x 0) ^ 2 := by
                rw [hgrad_u x, EuclideanSpace.norm_sq_eq]
                simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg (∇ u x)]
            have hcut1 : max (0 : ℝ) (min 1 (3 - ‖∇ u x‖)) = 1 := by
              rw [min_eq_left (by linarith), max_eq_right zero_le_one]
            have hg_eq : g (∇ u x) = h (∇ u x) := by
              dsimp only [g]; rw [hcut1, one_mul]; ring
            have hh_eq : h (∇ u x) = 1 - (u x) ^ 2 := by
              dsimp only [h, u]; rw [hgrad_u x]; simp
            dsimp only
            rw [hlap x, hg_eq, hh_eq]
            dsimp only [f]
            ring
          · simp [image_eq_zero_of_notMem_tsupport hx] }

end CutoffAndUniversalEstimate

end Papers.arxiv_2609_13738
