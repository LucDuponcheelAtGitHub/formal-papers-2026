module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danil Akhtiamov, Reza Ghane, Omead
   Pooladzandi, Babak Hassibi, "Implicit Bias and Convergence of Matrix Stochastic Mirror
   Descent", arXiv:2602.18997 (v2), https://arxiv.org/abs/2602.18997. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18997.ConvergenceRate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2602_18997.Examples
import Papers.arxiv_2602_18997.ImplicitBias

/-!
# Proof-Step Counterexample for Matrix Stochastic Mirror Descent (`arXiv:2602.18997v2`)

Counterexample establishing that the intermediate inequality
`‖P‖_F^2 ≥ (1 / L) D_ψ(P + W_{t-1}, W_{t-1})` in the proof of Lemma 5
(`matrix_mirror_descent.tex:408`) can fail even when all standing
assumptions (`Assumptions1To6`, `IsOverparameterized`, and `‖∇²ψ(W)‖_{op} ≤ C` on `ℬ`) hold.

## Main declarations

- **Counterexample theorem**: `exists_assumptions1To6_bregman_proj_step_counterexample`.

## Source correspondence

- `matrix_mirror_descent.tex`:
  - Section IV-C (`L408`): `exists_assumptions1To6_bregman_proj_step_counterexample`.

## Formalization Notes

Constructs an explicit `2 × 1` overparameterized Matrix SMD instance (`p = 1 < 2`) satisfying all
standing assumptions where `W_{t-1} = W₀ ∈ ℬ` and `W_* ∈ ℬ`, yet `P + W_{t-1} ∉ ℬ` and
`D_ψ(P + W_{t-1}, W_{t-1}) = 150 > (101 / 2) * 1 ≥ L * ‖P‖_F^2`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2602_18997

private abbrev Mat21 := Matrix (Fin 2) (Fin 1) ℝ

private def toEuc21Linear : Mat21 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 1) where
  toFun W := WithLp.toLp 2 (fun ij : Fin 2 × Fin 1 ↦ W ij.1 ij.2)
  invFun x := Matrix.of fun i j ↦ x.ofLp (i, j)
  left_inv W := by ext i j; rfl
  right_inv x := by ext ⟨i, j⟩; rfl
  map_add' U V := by ext ⟨i, j⟩; rfl
  map_smul' r W := by ext ⟨i, j⟩; rfl

private lemma norm_toEuc21Linear (W : Mat21) : ‖toEuc21Linear W‖ = ‖W‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [toEuc21Linear, Real.norm_eq_abs, sq]

private def toEuc21CLE : Mat21 ≃L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 1) :=
  toEuc21Linear.toContinuousLinearEquiv

private lemma inner_toEuc21CLE (U V : Mat21) : ⟪toEuc21CLE U, toEuc21CLE V⟫_ℝ = ⟪U, V⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.frobenius_real_inner_eq_sum_mul,
    dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [toEuc21CLE, toEuc21Linear, mul_comm]

private lemma frobenius_smul_21 (r : ℝ) (A : Mat21) :
    @SMul.smul ℝ Mat21
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin 2) (n := Fin 1)).toModule.toSMul
      r A = r • A := by
  apply ext_inner_left ℝ
  intro B
  rw [real_inner_comm]
  exact (Matrix.frobeniusInnerProductSpace.smul_left A B r).trans
    ((Matrix.frobenius_inner_smul_left r A B).symm.trans (real_inner_comm (r • A) B).symm)

private lemma inner_gradient_eq_fderiv_21 (f : Mat21 → ℝ) (V H : Mat21) :
    ⟪gradient f V, H⟫_ℝ = fderiv ℝ f V H := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  congr 2 <;> exact Module.ext (funext fun r ↦ funext fun A ↦ frobenius_smul_21 r A)

private lemma mat21_norm_sq (W : Mat21) : ‖W‖ ^ 2 = W 0 0 ^ 2 + W 1 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [Fin.sum_univ_two]; ring

private lemma mat21_inner_eq (U V : Mat21) : ⟪U, V⟫_ℝ = U 0 0 * V 0 0 + U 1 0 * V 1 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp [Fin.sum_univ_two]

private lemma hasDerivAt_max_zero_cube (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ 3) (3 * (max t 0) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h0 : max t 0 = 0 := max_eq_right ht.le
    have hev : (fun x : ℝ ↦ (max x 0) ^ 3) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      rw [max_eq_right hx.le]; norm_num
    simpa [h0] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hc one_pos)] with s hs
    have hsb : |s| < min c 1 := by simpa [Real.dist_eq] using hs
    have hsc : |s| < c := hsb.trans_le (min_le_left _ _)
    have hs1 : |s| ≤ 1 := (hsb.trans_le (min_le_right _ _)).le
    rw [zero_add]
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      smul_eq_mul, mul_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (pow_nonneg (le_max_right _ _) 3)]
    rcases le_total s 0 with hsn | hsp
    · rw [max_eq_right hsn]; norm_num; positivity
    · rw [max_eq_left hsp, abs_of_nonneg hsp]
      have hsq : s ^ 2 ≤ c := by
        have h1 : s ^ 2 ≤ s := by nlinarith [hsp, show s ≤ 1 by rwa [abs_of_nonneg hsp] at hs1]
        have h2 : s < c := by rwa [abs_of_nonneg hsp] at hsc
        linarith
      nlinarith
  · have h0 : max t 0 = t := max_eq_left ht.le
    have hev : (fun x : ℝ ↦ (max x 0) ^ 3) =ᶠ[𝓝 t] fun x ↦ x ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      rw [max_eq_left hx.le]
    simpa [h0] using ((hasDerivAt_pow 3 t).congr_of_eventuallyEq hev)

private lemma convexOn_linear_sq {a b : ℝ} :
    ConvexOn ℝ Set.univ (fun W : Mat21 ↦ (a * W 0 0 + b * W 1 0) ^ 2) := by
  refine ⟨convex_univ, fun U _ V _ s t hs ht hst ↦ ?_⟩
  have haff : a * (s • U + t • V) 0 0 + b * (s • U + t • V) 1 0 =
      s * (a * U 0 0 + b * U 1 0) + t * (a * V 0 0 + b * V 1 0) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  dsimp only
  rw [haff, smul_eq_mul, smul_eq_mul]
  have hs' : s ^ 2 = s - s * t := by linear_combination s * hst
  have ht' : t ^ 2 = t - s * t := by linear_combination t * hst
  nlinarith [sq_nonneg ((a * U 0 0 + b * U 1 0) - (a * V 0 0 + b * V 1 0)), mul_nonneg hs ht]

private lemma convexOn_penalty :
    ConvexOn ℝ Set.univ (fun W : Mat21 ↦ (max (1 - (9 * W 0 0 + W 1 0)) 0) ^ 3) := by
  refine ⟨convex_univ, fun U _ V _ s t hs ht hst ↦ ?_⟩
  let u : ℝ := 1 - (9 * U 0 0 + U 1 0)
  let v : ℝ := 1 - (9 * V 0 0 + V 1 0)
  have haff : 1 - (9 * (s • U + t • V) 0 0 + (s • U + t • V) 1 0) = s * u + t * v := by
    calc 1 - (9 * (s • U + t • V) 0 0 + (s • U + t • V) 1 0)
        = (s + t) - (9 * (s * U 0 0 + t * V 0 0) + (s * U 1 0 + t * V 1 0)) := by
          rw [hst]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      _ = s * u + t * v := by dsimp [u, v]; ring
  have hm_nonneg : 0 ≤ max (s * u + t * v) 0 := le_max_right _ _
  have hm_le : max (s * u + t * v) 0 ≤ s * max u 0 + t * max v 0 := by
    refine max_le ?_ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
  have hcube : (max (s * u + t * v) 0) ^ 3 ≤ (s * max u 0 + t * max v 0) ^ 3 :=
    pow_le_pow_left₀ hm_nonneg hm_le 3
  have hconv := (convexOn_pow (n := 3) (𝕜 := ℝ)).2
    (show max u 0 ∈ Set.Ici (0 : ℝ) from le_max_right _ _)
    (show max v 0 ∈ Set.Ici (0 : ℝ) from le_max_right _ _) hs ht hst
  simp only [smul_eq_mul] at hconv ⊢
  rw [haff]
  exact hcube.trans hconv

private lemma strongConvexOn_norm_sq_21 :
    StrongConvexOn Set.univ (1 / 10 : ℝ) (fun W : Mat21 ↦ (1 / 20 : ℝ) * ‖W‖ ^ 2) := by
  refine ⟨convex_univ, fun U _ V _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • U + b • V‖ ^ 2 = a * ‖U‖ ^ 2 + b * ‖V‖ ^ 2 - a * b * ‖U - V‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← inner_toEuc21CLE,
      map_smul, map_smul, inner_smul_left, inner_smul_right, inner_toEuc21CLE, conj_trivial]
    have ha' : a ^ 2 = a - a * b := by linear_combination a * hab
    have hb' : b ^ 2 = b - a * b := by linear_combination b * hab
    linear_combination ‖U‖ ^ 2 * ha' + ‖V‖ ^ 2 * hb'
  have hmul : (1 / 20 : ℝ) * ‖a • U + b • V‖ ^ 2 =
      a * ((1 / 20 : ℝ) * ‖U‖ ^ 2) + b * ((1 / 20 : ℝ) * ‖V‖ ^ 2) -
        ((1 / 20 : ℝ) * (a * b * ‖U - V‖ ^ 2)) := by
    rw [hnorm]; ring
  dsimp only [smul_eq_mul] at *
  linarith

private lemma convexOn_add_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {m : ℝ} (hf : ConvexOn ℝ Set.univ f) (hg : StrongConvexOn Set.univ m g) :
    StrongConvexOn Set.univ m (fun x ↦ f x + g x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  dsimp only [smul_eq_mul] at *
  linarith

private def mat21_coord_clm (i : Fin 2) : Mat21 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun W ↦ W i 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun W ↦ by
      rw [one_mul]
      have hsq : |W i 0| ^ 2 ≤ ‖W‖ ^ 2 := by
        rw [sq_abs, mat21_norm_sq]
        fin_cases i
        · dsimp; nlinarith [sq_nonneg (W 1 0)]
        · dsimp; nlinarith [sq_nonneg (W 0 0)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- Counterexample showing that the intermediate inequality
`‖P‖_F^2 ≥ D_ψ(P + W_{t-1}, W_{t-1}) / L` used in the proof of Lemma 5
(`matrix_mirror_descent.tex:408`) fails under all standing
assumptions (`Assumptions1To6`, overparameterization `p < d * k`, unbiased batch loss, operator-norm
Hessian bound `‖∇²ψ(W) H‖_F ≤ C * ‖H‖_F` on `ℬ`, and Matrix SMD trajectory at `t = 1`). -/
theorem exists_assumptions1To6_bregman_proj_step_counterexample :
    ∃ (d k p B : ℕ) (S : LinearConstraintSystem d k p)
      (ψ : Matrix (Fin d) (Fin k) ℝ → ℝ) (ℓ : Fin p → ℝ → ℝ)
      (W₀ W_star : Matrix (Fin d) (Fin k) ℝ) (ν μ η C : ℝ)
      (batch : ℕ → Fin B → Fin p) (W_seq : ℕ → Matrix (Fin d) (Fin k) ℝ),
      0 < B ∧
      S.IsOverparameterized ∧
      Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C ∧
      (∀ W ∈ bregmanSublevel ψ W_star W₀,
        ∀ H : Matrix (Fin d) (Fin k) ℝ, ‖fderiv ℝ (gradient ψ) W H‖ ≤ C * ‖H‖) ∧
      (∀ t W, batchLoss S ℓ (batch t) W = trainingObjective S ℓ W) ∧
      IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t)) W₀ W_seq ∧
      0 < bregmanRatioConstant ψ W_star W₀ ∧
      let P := projRowSpan S (W_star - W_seq 0)
      ‖P‖ ^ 2 < bregmanDivergence ψ (P + W_seq 0) (W_seq 0) / bregmanRatioConstant ψ W_star W₀ ∧
      bregmanRatioConstant ψ W_star W₀ * ‖P‖ ^ 2 <
        bregmanDivergence ψ (P + W_seq 0) (W_seq 0) := by
  let coords : Fin 1 → Fin 2 × Fin 1 := fun _ ↦ (0, 0)
  let S : LinearConstraintSystem 2 1 1 := matrixCompletionSystem coords 0
  let Q : Mat21 → ℝ := fun W ↦
    (1 / 2 : ℝ) * (100 * W 0 0 ^ 2 + 18 * W 0 0 * W 1 0 + W 1 0 ^ 2)
  let R : Mat21 → ℝ := fun W ↦ 100 * (max (1 - (9 * W 0 0 + W 1 0)) 0) ^ 3
  let ψ : Mat21 → ℝ := fun W ↦ Q W + R W
  let ℓ : Fin 1 → ℝ → ℝ := fun _ r ↦ (1 / 2 : ℝ) * r ^ 2
  let W₀ : Mat21 := Matrix.of ![![1], ![0]]
  let W_star : Mat21 := Matrix.of ![![0], ![9]]
  let batch : ℕ → Fin 1 → Fin 1 := fun _ _ ↦ 0
  let W_seq : ℕ → Mat21 := fun t ↦
    Matrix.of ![![((18 / 19 : ℝ) ^ t)], ![9 - 9 * ((18 / 19 : ℝ) ^ t)]]
  have hQ_eq (W : Mat21) :
      Q W = (9 / 20 : ℝ) * (10 * W 0 0 + W 1 0) ^ 2 + (99 / 20 : ℝ) * W 0 0 ^ 2 +
        (1 / 20 : ℝ) * ‖W‖ ^ 2 := by
    simp only [Q, mat21_norm_sq]; ring
  have hQ_c2 : ContDiff ℝ (2 : ℕ∞) Q := by
    let c0 := mat21_coord_clm 0
    let c1 := mat21_coord_clm 1
    have hfun : Q = fun W ↦ (1 / 2 : ℝ) * (100 * c0 W ^ 2 + 18 * c0 W * c1 W + c1 W ^ 2) := by
      ext W; rfl
    rw [hfun]
    exact contDiff_const.mul ((((contDiff_const.mul (c0.contDiff.pow 2)).add
      ((contDiff_const.mul c0.contDiff).mul c1.contDiff))).add (c1.contDiff.pow 2))
  have hQ_diff : Differentiable ℝ Q := hQ_c2.differentiable two_ne_zero
  have hQ_fderiv (W : Mat21) :
      HasFDerivAt Q ((100 * W 0 0 + 9 * W 1 0) • mat21_coord_clm 0 +
        (9 * W 0 0 + W 1 0) • mat21_coord_clm 1) W := by
    let c0 := mat21_coord_clm 0
    let c1 := mat21_coord_clm 1
    have hc0 : HasFDerivAt c0 c0 W := c0.hasFDerivAt
    have hc1 : HasFDerivAt c1 c1 W := c1.hasFDerivAt
    have h1 : HasFDerivAt (fun X : Mat21 ↦ c0 X ^ 2) ((2 * c0 W) • c0) W :=
      (HasDerivAt.comp_hasFDerivAt W (hasDerivAt_pow 2 (c0 W)) hc0).congr_fderiv
        (ContinuousLinearMap.ext fun H ↦ by
          change ((2 : ℕ) : ℝ) * c0 W ^ (2 - 1) * c0 H = (2 * c0 W) * c0 H
          norm_num)
    have h2 : HasFDerivAt (fun X : Mat21 ↦ c0 X * c1 X) (c0 W • c1 + c1 W • c0) W :=
      hc0.mul hc1
    have h3 : HasFDerivAt (fun X : Mat21 ↦ c1 X ^ 2) ((2 * c1 W) • c1) W :=
      (HasDerivAt.comp_hasFDerivAt W (hasDerivAt_pow 2 (c1 W)) hc1).congr_fderiv
        (ContinuousLinearMap.ext fun H ↦ by
          change ((2 : ℕ) : ℝ) * c1 W ^ (2 - 1) * c1 H = (2 * c1 W) * c1 H
          norm_num)
    have htot := (((h1.const_mul 100).fun_add (h2.const_mul 18)).fun_add h3).const_mul (1 / 2 : ℝ)
    refine (htot.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X ↦ by
        change Q X = (1 / 2 : ℝ) * (100 * X 0 0 ^ 2 + 18 * (X 0 0 * X 1 0) + X 1 0 ^ 2)
        dsimp only [Q]; ring)
    change (1 / 2 : ℝ) * (100 * ((2 * c0 W) * c0 H) + 18 * (c0 W * c1 H + c1 W * c0 H) +
      (2 * c1 W) * c1 H) = (100 * W 0 0 + 9 * W 1 0) * c0 H + (9 * W 0 0 + W 1 0) * c1 H
    have hw0 : c0 W = W 0 0 := rfl
    have hw1 : c1 W = W 1 0 := rfl
    rw [hw0, hw1]; ring
  have hgradQ (W : Mat21) :
      gradient Q W = Matrix.of ![![100 * W 0 0 + 9 * W 1 0], ![9 * W 0 0 + W 1 0]] := by
    apply ext_inner_right ℝ; intro H
    rw [inner_gradient_eq_fderiv_21, (hQ_fderiv W).fderiv, mat21_inner_eq]
    simp only [add_apply, smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hc0H : mat21_coord_clm 0 H = H 0 0 := rfl
    have hc1H : mat21_coord_clm 1 H = H 1 0 := rfl
    rw [hc0H, hc1H]
  have hQ_conv : ConvexOn ℝ Set.univ Q := by
    have hc1 : ConvexOn ℝ Set.univ (fun W : Mat21 ↦ (9 / 20 : ℝ) * (10 * W 0 0 + W 1 0) ^ 2) := by
      simpa using (convexOn_linear_sq (a := 10) (b := 1)).smul (by norm_num : (0 : ℝ) ≤ 9 / 20)
    have hc2 : ConvexOn ℝ Set.univ (fun W : Mat21 ↦ (99 / 20 : ℝ) * W 0 0 ^ 2) := by
      simpa using (convexOn_linear_sq (a := 1) (b := 0)).smul (by norm_num : (0 : ℝ) ≤ 99 / 20)
    have hc3 : ConvexOn ℝ Set.univ (fun W : Mat21 ↦ (1 / 20 : ℝ) * ‖W‖ ^ 2) :=
      strongConvexOn_norm_sq_21.convexOn (fun _ ↦ by positivity)
    convert (hc1.add hc2).add hc3 using 1
    ext W; rw [Pi.add_apply, Pi.add_apply, hQ_eq]
  have hR_conv : ConvexOn ℝ Set.univ R := by
    simpa [R] using convexOn_penalty.smul (by norm_num : (0 : ℝ) ≤ 100)
  let r_lin : Mat21 →L[ℝ] ℝ := -((9 : ℝ) • mat21_coord_clm 0 + mat21_coord_clm 1)
  have hR_fderiv (W : Mat21) :
      HasFDerivAt R ((100 * (3 * max (1 - (9 * W 0 0 + W 1 0)) 0 ^ 2)) • r_lin) W := by
    have haff : (fun X : Mat21 ↦ 1 - (9 * X 0 0 + X 1 0)) = fun X ↦ 1 + r_lin X := by
      ext X
      have h0 : mat21_coord_clm 0 X = X 0 0 := rfl
      have h1 : mat21_coord_clm 1 X = X 1 0 := rfl
      simp only [r_lin, neg_apply, add_apply, smul_apply, smul_eq_mul, h0, h1]
      ring
    have hlin : HasFDerivAt (fun X : Mat21 ↦ 1 - (9 * X 0 0 + X 1 0)) r_lin W := by
      rw [haff]
      exact r_lin.hasFDerivAt.const_add 1
    refine (((hasDerivAt_max_zero_cube (1 - (9 * W 0 0 + W 1 0))).comp_hasFDerivAt W
      hlin).const_mul 100).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    change (100 : ℝ) * (3 * max (1 - (9 * W 0 0 + W 1 0)) 0 ^ 2 * r_lin H) =
      (100 * (3 * max (1 - (9 * W 0 0 + W 1 0)) 0 ^ 2)) * r_lin H
    ring
  have hR_diff : Differentiable ℝ R := fun W ↦ (hR_fderiv W).differentiableAt
  have hψ_diff : Differentiable ℝ ψ := hQ_diff.add hR_diff
  have hψ_sc : StrongConvexOn Set.univ (1 / 10 : ℝ) ψ := by
    have hc1 : ConvexOn ℝ Set.univ (fun W : Mat21 ↦ (9 / 20 : ℝ) * (10 * W 0 0 + W 1 0) ^ 2) := by
      simpa using (convexOn_linear_sq (a := 10) (b := 1)).smul (by norm_num : (0 : ℝ) ≤ 9 / 20)
    have hc2 : ConvexOn ℝ Set.univ (fun W : Mat21 ↦ (99 / 20 : ℝ) * W 0 0 ^ 2) := by
      simpa using (convexOn_linear_sq (a := 1) (b := 0)).smul (by norm_num : (0 : ℝ) ≤ 99 / 20)
    have heq : ψ = fun W ↦ ((9 / 20 : ℝ) * (10 * W 0 0 + W 1 0) ^ 2 +
        (99 / 20 : ℝ) * W 0 0 ^ 2 + R W) + (1 / 20 : ℝ) * ‖W‖ ^ 2 := by
      ext W; dsimp only [ψ]; rw [hQ_eq]; ring
    rw [heq]
    exact convexOn_add_strongConvexOn ((hc1.add hc2).add hR_conv) strongConvexOn_norm_sq_21
  let U_open : Set Mat21 := {W : Mat21 | 1 < 9 * W 0 0 + W 1 0}
  have hU_open : IsOpen U_open := by
    have hcont : Continuous (fun W : Mat21 ↦ 9 * W 0 0 + W 1 0) :=
      ((mat21_coord_clm 0).continuous.const_mul 9).add (mat21_coord_clm 1).continuous
    exact isOpen_lt continuous_const hcont
  have hψ_eq_Q : ∀ W ∈ U_open, ψ W = Q W := fun W (hW : 1 < 9 * W 0 0 + W 1 0) ↦ by
    have hneg : 1 - (9 * W 0 0 + W 1 0) ≤ 0 := by linarith
    simp [ψ, R, max_eq_right hneg]
  have hψ_ev (W : Mat21) (hW : W ∈ U_open) : ψ =ᶠ[𝓝 W] Q :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hW) hψ_eq_Q
  have hgrad_eq_U : ∀ X ∈ U_open, gradient ψ X = gradient Q X := fun X hX ↦ by
    have hψ_fd : HasFDerivAt ψ ((100 * X 0 0 + 9 * X 1 0) • mat21_coord_clm 0 +
        (9 * X 0 0 + X 1 0) • mat21_coord_clm 1) X :=
      (hQ_fderiv X).congr_of_eventuallyEq (hψ_ev X hX)
    apply ext_inner_right ℝ; intro V
    rw [inner_gradient_eq_fderiv_21, inner_gradient_eq_fderiv_21, hψ_fd.fderiv,
      (hQ_fderiv X).fderiv]
  have hgrad_ev (W : Mat21) (hW : W ∈ U_open) : gradient ψ =ᶠ[𝓝 W] gradient Q :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hW) hgrad_eq_U
  let HQ : Mat21 →L[ℝ] Mat21 :=
    LinearMap.mkContinuous
      { toFun := fun H ↦ Matrix.of ![![100 * H 0 0 + 9 * H 1 0], ![9 * H 0 0 + H 1 0]]
        map_add' := fun A B ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
        map_smul' := fun r A ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring }
      101 fun H ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow, mat21_norm_sq, mat21_norm_sq]
        change (100 * H 0 0 + 9 * H 1 0) ^ 2 + (9 * H 0 0 + H 1 0) ^ 2 ≤
          101 ^ 2 * (H 0 0 ^ 2 + H 1 0 ^ 2)
        nlinarith [sq_nonneg (12 * H 0 0 - 75.75 * H 1 0), sq_nonneg (H 1 0), sq_nonneg (H 0 0)]
  have hHQ_apply (H : Mat21) :
      HQ H = Matrix.of ![![100 * H 0 0 + 9 * H 1 0], ![9 * H 0 0 + H 1 0]] := rfl
  have hgradQ_eq : gradient Q = HQ := by
    ext W i j; rw [hgradQ W, hHQ_apply]
  have hW₀_U : W₀ ∈ U_open := by
    change 1 < 9 * W₀ 0 0 + W₀ 1 0
    simp [W₀]
  have hW_star_U : W_star ∈ U_open := by
    change 1 < 9 * W_star 0 0 + W_star 1 0
    simp [W_star]
  have hψ_W₀ : ψ W₀ = 50 := by
    rw [hψ_eq_Q W₀ hW₀_U]; simp [Q, W₀]; norm_num
  have hψ_W_star : ψ W_star = 81 / 2 := by
    rw [hψ_eq_Q W_star hW_star_U]; simp [Q, W_star]; norm_num
  have hgrad_W₀ : gradient ψ W₀ = Matrix.of ![![100], ![9]] := by
    rw [hgrad_eq_U W₀ hW₀_U, hgradQ W₀]
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₀]
  have hgrad_W_star : gradient ψ W_star = Matrix.of ![![81], ![9]] := by
    rw [hgrad_eq_U W_star hW_star_U, hgradQ W_star]
    ext i j; fin_cases i <;> fin_cases j <;> simp [W_star]; norm_num
  have hD_Q_formula (U V : Mat21) :
      bregmanDivergence Q U V =
        (1 / 2 : ℝ) * ((9 * (U 0 0 - V 0 0) + (U 1 0 - V 1 0)) ^ 2 +
          19 * (U 0 0 - V 0 0) ^ 2) := by
    rw [bregmanDivergence_matrix_eq_trace (hQ_diff V) U,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hgradQ V, mat21_inner_eq]
    simp only [Q, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hD_sub_ge_Q (U V : Mat21) : bregmanDivergence Q U V ≤ bregmanDivergence ψ U V := by
    have hlin : bregmanDivergence ψ U V = bregmanDivergence Q U V + bregmanDivergence R U V :=
      bregmanDivergence_add (hQ_diff V) (hR_diff V) U
    have hRnn : 0 ≤ bregmanDivergence R U V :=
      (convexOn_univ_iff_bregmanDivergence_nonneg hR_diff).1 hR_conv U V
    linarith
  have hD_Ws_W₀ : bregmanDivergence ψ W_star W₀ = 19 / 2 := by
    rw [bregmanDivergence_matrix_eq_trace (hψ_diff W₀) W_star]
    have htr : ((gradient ψ W₀)ᵀ * (W_star - W₀)).trace = ⟪gradient ψ W₀, W_star - W₀⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [htr, hgrad_W₀, mat21_inner_eq, hψ_W_star, hψ_W₀]
    simp [W_star, W₀]; norm_num
  have hsub_U : ∀ W ∈ bregmanSublevel ψ W_star W₀, W ∈ U_open := by
    intro W hW
    rw [mem_bregmanSublevel_iff, hD_Ws_W₀] at hW
    have hq := (hD_sub_ge_Q W_star W).trans hW
    rw [hD_Q_formula W_star W] at hq
    have hWs0 : W_star 0 0 = 0 := rfl
    have hWs1 : W_star 1 0 = 9 := rfl
    rw [hWs0, hWs1] at hq
    have hsq_lt : (9 - (9 * W 0 0 + W 1 0)) ^ 2 < 25 := by
      nlinarith [sq_nonneg (W 0 0)]
    change 1 < 9 * W 0 0 + W 1 0
    nlinarith
  have hA4 : Assumptions1To4 S ψ ℓ (1 / 10) 1 1 :=
    { nu_pos := by norm_num
      psi_differentiable := hψ_diff
      psi_strongConvex := hψ_sc
      loss :=
        { mu_pos := by norm_num
          nonneg := fun _ x ↦ by positivity
          zero_at_zero := fun _ ↦ by norm_num
          differentiable := fun _ ↦ by fun_prop
          continuousAt_deriv_zero := fun _ ↦ by
            have hd : deriv (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) = fun x : ℝ ↦ x := by
              ext x
              have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖ ^ 2) =
                  fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 := by
                ext t; simp [Real.norm_eq_abs, sq_abs]
              have h1 := HasFDerivAt.hasDerivAt (hasFDerivAt_half_norm_sq x)
              rw [hfun] at h1
              simpa using HasDerivAt.deriv h1
            rw [hd]; exact continuous_id.continuousAt
          strongConvex := fun _ ↦ by
            refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
            dsimp only [ℓ, smul_eq_mul]
            rw [Real.norm_eq_abs, sq_abs]
            have ha' : a ^ 2 = a - a * b := by linear_combination a * hab
            have hb' : b ^ 2 = b - a * b := by linear_combination b * hab
            nlinarith [sq_nonneg (x - y), mul_nonneg ha hb] }
      feasible := ⟨W_star, (matrixCompletionSystem_isFeasible_iff coords 0 W_star).mpr fun _ ↦ rfl⟩
      eta_pos := by norm_num
      step_convex := fun {B'} hB' batch' ↦ by
        have hbl (W : Mat21) : batchLoss S ℓ batch' W = (1 / 2 : ℝ) * W 0 0 ^ 2 := by
          rw [batchLoss_apply]
          have hBpos : (0 : ℝ) < B' := Nat.cast_pos.mpr hB'
          have hsum : ∑ j : Fin B', ℓ (batch' j) (S.op W (batch' j) - S.rhs (batch' j)) =
              (B' : ℝ) * ((1 / 2 : ℝ) * W 0 0 ^ 2) := by
            have hterm (j : Fin B') :
                ℓ (batch' j) (S.op W (batch' j) - S.rhs (batch' j)) = (1 / 2 : ℝ) * W 0 0 ^ 2 := by
              rw [matrixCompletionSystem_op_apply]
              simp [ℓ, S, matrixCompletionSystem_def, coords]
            simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rw [hsum]; field_simp [hBpos.ne']
        have hc1 : ConvexOn ℝ Set.univ (fun W : Mat21 ↦ (1 / 2 : ℝ) * (9 * W 0 0 + W 1 0) ^ 2) := by
          simpa using (convexOn_linear_sq (a := 9) (b := 1)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hc2 : ConvexOn ℝ Set.univ (fun W : Mat21 ↦ (9 : ℝ) * W 0 0 ^ 2) := by
          simpa using (convexOn_linear_sq (a := 1) (b := 0)).smul (by norm_num : (0 : ℝ) ≤ 9)
        have hstep_eq : (fun W : Mat21 ↦ ψ W - 1 * batchLoss S ℓ batch' W) =
            fun W ↦ (1 / 2 : ℝ) * (9 * W 0 0 + W 1 0) ^ 2 + 9 * W 0 0 ^ 2 + R W := by
          ext W; rw [one_mul, hbl]; simp only [ψ, Q]; ring
        rw [hstep_eq]
        exact (hc1.add hc2).add hR_conv }
  have hw_star_min :
      S.IsFeasible W_star ∧
        ∀ W : Mat21, S.IsFeasible W → bregmanDivergence ψ W_star W₀ ≤ bregmanDivergence ψ W W₀ :=
    (isKKTPoint_iff_isMinOn_bregmanDivergence hA4 W₀ W_star).mp <| by
      rw [isKKTPoint_iff]
      refine ⟨(matrixCompletionSystem_isFeasible_iff coords 0 W_star).mpr fun _ ↦ rfl,
        fun _ ↦ -19, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hgrad_W_star, hgrad_W₀, S, matrixCompletionSystem_def, coords]; norm_num
  have hA5 : Assumptions1To5 S ψ ℓ (1 / 10) 1 1 :=
    { hA4 with
      p_pos := by norm_num
      sigma_p_pos := matrixCompletionSystem_sigma_p_pos coords
        (fun a b _ ↦ Subsingleton.elim a b) (by norm_num) 0 }
  have hA6 : Assumptions1To6 S ψ ℓ W₀ W_star (1 / 10) 1 1 101 :=
    { hA5 with
      w_star_min := hw_star_min
      psi_contDiffAt := fun W hW ↦
        (hQ_c2.contDiffAt (x := W)).congr_of_eventuallyEq (hψ_ev W (hsub_U W hW))
      hessian_bound_pos := by norm_num
      hessian_bound := fun W hW H ↦ by
        have hf : fderiv ℝ (gradient ψ) W = HQ := by
          rw [(hgrad_ev W (hsub_U W hW)).fderiv_eq, hgradQ_eq, HQ.fderiv]
        rw [hf, mat21_inner_eq, hHQ_apply, mat21_norm_sq]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg (H 0 0 - 9 * H 1 0), sq_nonneg (H 1 0)] }
  have hOpBound : ∀ W ∈ bregmanSublevel ψ W_star W₀,
      ∀ H : Mat21, ‖fderiv ℝ (gradient ψ) W H‖ ≤ 101 * ‖H‖ :=
    fun W hW H ↦ by
      rw [(hgrad_ev W (hsub_U W hW)).fderiv_eq, hgradQ_eq, HQ.fderiv]
      exact (HQ.le_opNorm H).trans
        (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _)
          (norm_nonneg H))
  have hunb (t : ℕ) (W : Mat21) : batchLoss S ℓ (batch t) W = trainingObjective S ℓ W := by
    simp [batchLoss_apply, trainingObjective_apply, batch]
  have htraj : IsMatrixSMDTrajectory ψ 1 (fun t ↦ batchLoss S ℓ (batch t)) W₀ W_seq := by
    rw [isMatrixSMDTrajectory_iff]
    refine ⟨?_, fun t ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [W_seq, W₀]
    · have hWt_U (s : ℕ) : W_seq s ∈ U_open := by
        change 1 < 9 * W_seq s 0 0 + W_seq s 1 0
        have heq : 9 * W_seq s 0 0 + W_seq s 1 0 = 9 := by simp [W_seq]
        rw [heq]; norm_num
      have hgrad_W (s : ℕ) :
          gradient ψ (W_seq s) =
            Matrix.of ![![19 * ((18 / 19 : ℝ) ^ s) + 81], ![9]] := by
        rw [hgrad_eq_U (W_seq s) (hWt_U s), hgradQ (W_seq s)]
        ext i j; fin_cases i <;> fin_cases j <;> simp [W_seq]; ring
      have hgrad_loss :
          gradient (batchLoss S ℓ (batch t)) (W_seq t) =
            Matrix.of ![![((18 / 19 : ℝ) ^ t)], ![0]] := by
        have hbl : batchLoss S ℓ (batch t) = fun W : Mat21 ↦ (1 / 2 : ℝ) * W 0 0 ^ 2 := by
          ext W
          rw [batchLoss_apply, Fin.sum_univ_one, matrixCompletionSystem_op_apply]
          simp [ℓ, S, matrixCompletionSystem_def, coords]
        have hfd : HasFDerivAt (fun W : Mat21 ↦ (1 / 2 : ℝ) * W 0 0 ^ 2)
            ((W_seq t 0 0) • mat21_coord_clm 0) (W_seq t) := by
          have h1 := ((hasDerivAt_pow 2 (mat21_coord_clm 0 (W_seq t))).comp_hasFDerivAt (W_seq t)
            (mat21_coord_clm 0).hasFDerivAt).const_mul (1 / 2 : ℝ)
          refine (h1.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun W ↦ by rfl)
          change (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * mat21_coord_clm 0 (W_seq t) ^ (2 - 1) *
            mat21_coord_clm 0 H) = W_seq t 0 0 * mat21_coord_clm 0 H
          have hw0 : mat21_coord_clm 0 (W_seq t) = W_seq t 0 0 := rfl
          rw [hw0]; norm_num; ring
        apply ext_inner_right ℝ; intro H
        rw [inner_gradient_eq_fderiv_21, hbl, hfd.fderiv, mat21_inner_eq]
        have hc0H : mat21_coord_clm 0 H = H 0 0 := rfl
        simp only [smul_apply, smul_eq_mul, hc0H, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, zero_mul, add_zero]
        simp [W_seq]
      rw [isMatrixSMDStep_iff, hgrad_W (t + 1), hgrad_W t, hgrad_loss, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have hL_pos : 0 < bregmanRatioConstant ψ W_star W₀ :=
    bregmanRatioConstant_pos_of_ne hA6 fun heq ↦ by
      have h0 : W₀ 0 0 = W_star 0 0 := congrArg (fun M : Mat21 ↦ M 0 0) heq
      norm_num [W₀, W_star] at h0
  have hL_le : bregmanRatioConstant ψ W_star W₀ ≤ 101 / 2 := by
    rw [bregmanRatioConstant_def]
    refine Real.sSup_le (fun r ⟨U, hU, V, hV, hUV, hr⟩ ↦ ?_) (by norm_num)
    have hUV_ne : 0 < ‖U - V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hUV))
    rw [hr, div_le_iff₀ hUV_ne]
    have hDUV : bregmanDivergence ψ U V = bregmanDivergence Q U V := by
      rw [bregmanDivergence_matrix_eq_trace (hψ_diff V) U,
        bregmanDivergence_matrix_eq_trace (hQ_diff V) U,
        hψ_eq_Q U (hsub_U U hU), hψ_eq_Q V (hsub_U V hV), hgrad_eq_U V (hsub_U V hV)]
    rw [hDUV, hD_Q_formula U V, mat21_norm_sq]
    simp only [Matrix.sub_apply]
    nlinarith [sq_nonneg ((U 0 0 - V 0 0) - 9 * (U 1 0 - V 1 0)), sq_nonneg (U 1 0 - V 1 0)]
  have hP_eq : projRowSpan S (W_star - W_seq 0) = Matrix.of ![![(-1 : ℝ)], ![0]] := by
    let P_proj := projRowSpan S (W_star - W_seq 0)
    let P_target : Mat21 := Matrix.of ![![(-1 : ℝ)], ![0]]
    have hW0_eq : W_seq 0 = W₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W_seq, W₀]
    have hPt_span : P_target ∈ Submodule.span ℝ (Set.range S.row) := by
      rw [show P_target = (-1 : ℝ) • S.row 0 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P_target, S, matrixCompletionSystem_def, coords]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    have hPt_orth :
        ∀ T ∈ Submodule.span ℝ (Set.range S.row), ⟪T, (W_star - W_seq 0) - P_target⟫_ℝ = 0 := by
      intro T hT
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hT
      rw [← hc, S.inner_sum_smul_row]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Fin.eq_zero i, S.op_apply, mat21_inner_eq, hW0_eq]
      simp [S, matrixCompletionSystem_def, coords, W_star, W₀, P_target]
    have hsub_span : P_proj - P_target ∈ Submodule.span ℝ (Set.range S.row) :=
      Submodule.sub_mem _ (projRowSpan_mem_span S _) hPt_span
    have h1 := hPt_orth _ hsub_span
    have h2 := projRowSpan_orthogonal_span S (W_star - W_seq 0) _ hsub_span
    have hzero : ‖P_proj - P_target‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [show P_proj - P_target = ((W_star - W_seq 0) - P_target) -
        ((W_star - W_seq 0) - P_proj) by abel]
      rw [inner_sub_right, h1, h2, sub_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  have hP_norm_sq : ‖projRowSpan S (W_star - W_seq 0)‖ ^ 2 = 1 := by
    rw [hP_eq, mat21_norm_sq]; norm_num
  have hPW0_div :
      bregmanDivergence ψ (projRowSpan S (W_star - W_seq 0) + W_seq 0) (W_seq 0) = 150 := by
    have hW0_eq : W_seq 0 = W₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W_seq, W₀]
    have hzero_mat : projRowSpan S (W_star - W_seq 0) + W_seq 0 = 0 := by
      rw [hP_eq, hW0_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [W₀]
    rw [hzero_mat, hW0_eq, bregmanDivergence_matrix_eq_trace (hψ_diff W₀) 0]
    have htr : ((gradient ψ W₀)ᵀ * (0 - W₀)).trace = ⟪gradient ψ W₀, 0 - W₀⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    have hψ0 : ψ 0 = 100 := by simp [ψ, Q, R]
    rw [htr, hψ0, hψ_W₀, hgrad_W₀, mat21_inner_eq]
    simp [W₀]; norm_num
  refine ⟨2, 1, 1, 1, S, ψ, ℓ, W₀, W_star, 1 / 10, 1, 1, 101, batch, W_seq,
    by norm_num, by rw [LinearConstraintSystem.isOverparameterized_iff]; norm_num,
    hA6, hOpBound, hunb, htraj, hL_pos, ?_⟩
  dsimp only
  rw [hP_norm_sq, hPW0_div, mul_one, lt_div_iff₀ hL_pos, one_mul]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2602_18997
