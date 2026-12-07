module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Iman Shames, "Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
   Variance-Free Gradient Estimation", arXiv:2610.24373v1, https://arxiv.org/abs/2610.24373v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_24373.ConvergenceAnalysis

import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Quadratic and Quartic Objective Examples (`\label{ex:so}`, `\eqref{eq:quartic}`)

Formalization of Sections 6.1–6.2 of `arXiv:2610.24373v1`:
1. Smoothness (`ContDiff ℝ ⊤`), explicit gradient (`hasGradientAt_quarticObj`), coercivity,
   lower boundedness, and automatic `HasFiniteDerivBounds` for `quarticObj A α`.
2. Zero-bias quadratic exactness at `α = 0` (`quarticObj_quadratic_exact`), vanishing fifth-order
   Fréchet derivative (`iteratedFDeriv_five_quarticObj_eq_zero`), and exactness of the four-node
   order-`5` stencil for `α ≥ 0` (`higherOrderOracle_example3_quarticObj_eq_gradient`).
3. Existence of a global minimizer (`exists_isMinOn_quarticObj`), non-vanishing third derivative at
   stationary points for `α > 0`, and concrete `d = 2` joint ISS witnesses
   (`quarticObj_quadratic_iss_nonvacuous`, `quarticObj_ho_iss_nonvacuous`).
-/

public section

noncomputable section

open Filter Metric Set TauCeti
open scoped ContDiff Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

section QuarticObjective

/-- Quartic-quadratic objective `f(x) = \frac{1}{2} x^\top A x +
\frac{\alpha}{4} \sum_{i=1}^d (x_i - 1)^4`. -/
def quarticObj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x.ofLp (A *ᵥ x.ofLp) + (α / 4) * ∑ i : Fin d, (x i - 1) ^ 4

theorem quarticObj_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    quarticObj A α = fun x ↦
      (1 / 2 : ℝ) * dotProduct x.ofLp (A *ᵥ x.ofLp) + (α / 4) * ∑ i : Fin d, (x i - 1) ^ 4 := by
  rfl

@[simp]
theorem quarticObj_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : quarticObj A α x =
      (1 / 2 : ℝ) * dotProduct x.ofLp (A *ᵥ x.ofLp) + (α / 4) * ∑ i : Fin d, (x i - 1) ^ 4 := by
  rfl

private lemma toEuclideanLin_coord {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Matrix.toEuclideanLin A x) i = (A *ᵥ x.ofLp) i := rfl

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin A y, x⟫ = dotProduct x.ofLp (A *ᵥ y.ofLp) := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [toEuclideanLin_coord]; rfl

private lemma contDiff_quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * dotProduct x.ofLp (A *ᵥ x.ofLp)) := by
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * dotProduct x.ofLp (A *ᵥ x.ofLp)) = fun x ↦ (1 / 2 : ℝ) * ⟪L x, x⟫ :=
    funext fun x ↦ by
      dsimp only [L]
      rw [LinearMap.coe_toContinuousLinearMap', inner_toEuclideanLin_eq_dotProduct]
  rw [heq]; exact contDiff_const.mul (contDiff_inner.comp (L.contDiff.prodMk contDiff_id))

/-- `quarticObj A α` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_quarticObj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    ContDiff ℝ ⊤ (quarticObj A α) := by
  rw [quarticObj_def]
  exact (contDiff_quadForm A).add (contDiff_const.mul (ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).pow 4))

/-- Explicit gradient certificate for `quarticObj A α` when `A` is symmetric. -/
theorem hasGradientAt_quarticObj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quarticObj A α)
      (Matrix.toEuclideanLin A x +
        α • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (x i - 1) ^ 3)) x := by
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL_apply (v : EuclideanSpace ℝ (Fin d)) : L v = Matrix.toEuclideanLin A v := rfl
  have hL_symm (a b : EuclideanSpace ℝ (Fin d)) : ⟪L a, b⟫ = ⟪a, L b⟫ := by
    conv_rhs => rw [real_inner_comm]
    rw [hL_apply, hL_apply, inner_toEuclideanLin_eq_dotProduct,
      inner_toEuclideanLin_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hA.apply j i]; ring
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * dotProduct y.ofLp (A *ᵥ y.ofLp))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (Matrix.toEuclideanLin A x)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * dotProduct y.ofLp (A *ᵥ y.ofLp)) = fun y ↦ (1 / 2 : ℝ) * ⟪L y, y⟫ :=
      funext fun y ↦ by rw [hL_apply, inner_toEuclideanLin_eq_dotProduct]
    rw [heq]
    refine ((HasFDerivAt.inner ℝ (L.hasFDerivAt (x := x)) (hasFDerivAt_id x)).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    rw [hL_symm h x, hL_apply, real_inner_comm h]; ring
  have hterm (i : Fin d) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i - 1) ^ 4)
      ((4 * (x i - 1) ^ 3) • (EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
    refine (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fun_sub (hasFDerivAt_const 1 x)).pow
      4).congr_fderiv ?_
    ext h
    simp only [smul_apply, sub_zero, smul_eq_mul, Nat.add_one_sub_one, PiLp.proj_apply]
    ring
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (α / 4) * ∑ i : Fin d, (y i - 1) ^ 4)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (α • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (x i - 1) ^ 3))) x := by
    refine ((HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (α / 4)).congr_fderiv ?_
    ext h
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    rw [PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
    simp only [RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (α / 4) * (4 * (x i - 1) ^ 3 * h i) = α * (h i * (x i - 1) ^ 3); ring
  rw [hasGradientAt_iff_hasFDerivAt, quarticObj_def, map_add]; exact hquad.fun_add hsum

/-- Exact gradient formula for `quarticObj A α` when `A.IsSymm`. -/
theorem gradient_quarticObj_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (quarticObj A α) x =
      Matrix.toEuclideanLin A x +
        α • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (x i - 1) ^ 3) :=
  (hasGradientAt_quarticObj hA α x).gradient

/-- At `α = 0`, `quarticObj A 0` is quadratic, so every spherical `t`-design (`t ≥ 2`) recovers
`∇(quarticObj A 0)` with zero bias and `zoGDSeq` matches exact `gdMap` iterates. -/
theorem quarticObj_quadratic_exact {d N t : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    {μ : ℝ} (hμ : μ ≠ 0) (η : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    designOracle u (quarticObj A 0) μ x = gradient (quarticObj A 0) x ∧
      zoGDSeq (designOracle u (quarticObj A 0) μ) η x₀ k =
        (gdMap (quarticObj A 0) η)^[k] x₀ := by
  let q : MvPolynomial (Fin d) ℝ := MvPolynomial.C (1 / 2 : ℝ) *
    ∑ i : Fin d, ∑ j : Fin d, MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.X j
  have hq_deg : q.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
        (add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X i).le))
          (MvPolynomial.totalDegree_X j).le)
  have hq_eval : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun j ↦ y j) q) =
      quarticObj A 0 := by
    funext y
    simp only [q, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, quarticObj_apply,
      zero_div, zero_mul, add_zero, dotProduct, Matrix.mulVec]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hexact : ∀ y : EuclideanSpace ℝ (Fin d),
      designOracle u (quarticObj A 0) μ y = gradient (quarticObj A 0) y := fun y ↦ by
    rw [← hq_eval]; exact designOracle_eq_gradient_of_totalDegree_le_two hu ht q hq_deg hμ y
  refine ⟨hexact x, ?_⟩; rw [zoGDSeq_def]
  have hstep : (fun y ↦ y - η • designOracle u (quarticObj A 0) μ y) =
      gdMap (quarticObj A 0) η := by ext y; rw [gdMap_apply, hexact y]
  rw [hstep]

/-- Coercivity of `quarticObj A α` for `d ≥ 1`, `A.PosDef`, `α ≥ 0`. -/
theorem quarticObj_posDef_coercive {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    ∃ lamMin > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      (lamMin / 2) * ‖x‖ ^ 2 ≤ quarticObj A α x := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ dotProduct v.ofLp (A *ᵥ v.ofLp)
  have hφ_cont : Continuous φ := by
    have heq : φ = fun v ↦ ⟪L v, v⟫ := funext fun v ↦ by
      dsimp only [φ, L]
      rw [LinearMap.coe_toContinuousLinearMap', inner_toEuclideanLin_eq_dotProduct]
    rw [heq]; exact L.continuous.inner continuous_id
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩ hφ_cont.continuousOn
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
    have hn : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem
    have hv0 : v₀ = 0 := by ext i; exact congrFun h0 i
    rw [hv0, norm_zero] at hn; norm_num at hn
  refine ⟨φ v₀, by simpa only [φ, star_trivial] using hA.dotProduct_mulVec_pos hv₀_ne, fun x ↦ ?_⟩
  have hquart_nn : 0 ≤ (α / 4) * ∑ i : Fin d, (x i - 1) ^ 4 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ by
      rw [show (x i - 1) ^ 4 = ((x i - 1) ^ 2) ^ 2 by ring]; exact sq_nonneg _)
  have hquad_ge : φ v₀ * ‖x‖ ^ 2 ≤ φ x := by
    by_cases hx : x = 0
    · subst hx; simp [φ]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hv_mem : (‖x‖)⁻¹ • x ∈ S := by
        dsimp only [S]
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnx_pos.ne']
      have hscale : φ ((‖x‖)⁻¹ • x) = (‖x‖ ^ 2)⁻¹ * φ x := by
        dsimp only [φ]
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]; ring
      have hmul := mul_le_mul_of_nonneg_left ((hv₀_min hv_mem).trans_eq hscale) (sq_nonneg ‖x‖)
      rwa [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hnx_pos).ne', one_mul,
        mul_comm (‖x‖ ^ 2) (φ v₀)] at hmul
  rw [quarticObj_apply]
  change (φ v₀ / 2) * ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) * φ x + (α / 4) * ∑ i : Fin d, (x i - 1) ^ 4; linarith

/-- Lower boundedness of `quarticObj A α` for `d ≥ 1`, `A.PosDef`, `α ≥ 0`. -/
theorem bddBelow_quarticObj {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α) : BddBelow (Set.range (quarticObj A α)) := by
  obtain ⟨lamMin, hlam_pos, hcoerc⟩ := quarticObj_posDef_coercive hd hA hα
  exact ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ (mul_nonneg (by linarith) (sq_nonneg ‖x‖)).trans (hcoerc x)⟩

/-- Coercive growth `Tendsto (quarticObj A α) cocompact atTop`. -/
theorem tendsto_quarticObj_cocompact {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    Filter.Tendsto (quarticObj A α) (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  obtain ⟨lamMin, hlam_pos, hcoerc⟩ := quarticObj_posDef_coercive hd hA hα
  exact tendsto_atTop_mono hcoerc (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
    (by linarith)).comp tendsto_norm_cocompact_atTop)

/-- Automatic finiteness of derivative bounds (`HasFiniteDerivBounds`) for `quarticObj A α`. -/
theorem hasFiniteDerivBounds_quarticObj {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α) (x₀ : EuclideanSpace ℝ (Fin d))
    {Δ₀ : ℝ} (hΔ : 0 ≤ Δ₀) (r : ℝ) : HasFiniteDerivBounds (quarticObj A α) x₀ Δ₀ r 5 :=
  hasFiniteDerivBounds_of_tendsto_cocompact ((contDiff_quarticObj A α).of_le le_top)
    (tendsto_quarticObj_cocompact hd hA hα) x₀ hΔ r

private lemma iteratedFDeriv_five_quad_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 5 (fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * dotProduct y.ofLp (A *ᵥ y.ofLp)) x = 0 := by
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let L' := (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 2 : ℝ) * ⟪L y, y⟫
  have hq_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * dotProduct y.ofLp (A *ᵥ y.ofLp)) = q := funext fun y ↦ by
    dsimp only [q, L]
    rw [LinearMap.coe_toContinuousLinearMap', inner_toEuclideanLin_eq_dotProduct]
  rw [hq_eq]
  have hinner_t (y h : EuclideanSpace ℝ (Fin d)) : ⟪L h, y⟫ = ⟪L' y, h⟫ := by
    dsimp only [L, L']
    rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap',
      inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let B := (1 / 2 : ℝ) • ((innerSL ℝ).comp L + (innerSL ℝ).comp L')
  have hfderiv_q : fderiv ℝ q = B := funext fun y ↦ by
    refine (((HasFDerivAt.inner ℝ (L.hasFDerivAt (x := y)) (hasFDerivAt_id y)).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_).fderiv
    ext h
    simp only [B, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, add_apply, innerSL_apply_apply,
      smul_eq_mul]
    rw [hinner_t y h]
  let Φ := (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
    |>.toContinuousLinearMap.comp B
  have h1 : iteratedFDeriv ℝ 1 q = Φ := funext fun y ↦ by
    ext v; simp [iteratedFDeriv_one_apply, hfderiv_q, Φ]
  let C2 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))
    ℝ).symm Φ
  have h2 : iteratedFDeriv ℝ 2 q = fun _ ↦ C2 := funext fun y ↦ by
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1, Φ.fderiv]
  have h3 : iteratedFDeriv ℝ 3 q = 0 := funext fun y ↦ by
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h2, fderiv_const_apply]
    ext v; simp
  have h4 : iteratedFDeriv ℝ 4 q = 0 := funext fun y ↦ by
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h3, fderiv_zero]; ext v; simp
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h4, fderiv_zero]; ext v; simp

private lemma iteratedDeriv_five_sub_one_pow_four (s : ℝ) :
    iteratedDeriv 5 (fun t : ℝ ↦ (t - 1) ^ 4) s = 0 := by
  have heq : (fun t : ℝ ↦ (t - 1) ^ 4) = fun t ↦ (fun u : ℝ ↦ u ^ 4) (t + (-1)) := by
    funext t; ring_nf
  rw [heq, iteratedDeriv_comp_add_const 5 (fun u : ℝ ↦ u ^ 4) (-1)]; dsimp only
  rw [iteratedDeriv_pow 4 5, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero,
    zero_mul]

/-- The fifth-order Fréchet derivative of `quarticObj A α` vanishes identically everywhere. -/
theorem iteratedFDeriv_five_quarticObj_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : iteratedFDeriv ℝ 5 (quarticObj A α) x = 0 := by
  have hquad_cd : ContDiff ℝ 5 (fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * dotProduct y.ofLp (A *ᵥ y.ofLp)) := (contDiff_quadForm A).of_le le_top
  have hterm_cd (i : Fin d) : ContDiff ℝ 5 (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i - 1) ^ 4) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).pow 4
  have hquart_cd : ContDiff ℝ 5 (fun y : EuclideanSpace ℝ (Fin d) ↦
      (α / 4) * ∑ i : Fin d, (y i - 1) ^ 4) :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ hterm_cd i)
  have hterm_zero (i : Fin d) :
      iteratedFDeriv ℝ 5 (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i - 1) ^ 4) x = 0 := by
    have hf1 : ContDiff ℝ 5 (fun t : ℝ ↦ (t - 1) ^ 4) :=
      ((contDiff_id (E := ℝ)).sub (contDiff_const (c := (1 : ℝ)))).pow 4
    have hle := (EuclideanSpace.proj (𝕜 := ℝ) i).norm_iteratedFDeriv_comp_right_le hf1 x le_rfl
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_five_sub_one_pow_four,
      norm_zero, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  rw [quarticObj_def, fun_iteratedFDeriv_add_apply hquad_cd.contDiffAt hquart_cd.contDiffAt,
    iteratedFDeriv_five_quad_eq_zero, zero_add,
    show (fun y : EuclideanSpace ℝ (Fin d) ↦ (α / 4) * ∑ i : Fin d, (y i - 1) ^ 4) =
      fun y ↦ (α / 4) • ∑ i : Fin d, (y i - 1) ^ 4 from rfl,
    iteratedFDeriv_const_smul_apply' (ContDiff.sum fun i _ ↦ hterm_cd i).contDiffAt,
    iteratedFDeriv_fun_sum_apply fun i _ ↦ (hterm_cd i).contDiffAt]
  simp [hterm_zero]

/-- On every region `\mathcal{M}(x₀, Δ₀, r)`, `derivBound (quarticObj A α) x₀ Δ₀ r 5 = 0`. -/
theorem derivBound_five_quarticObj_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ) : derivBound (quarticObj A α) x₀ Δ₀ r 5 = 0 := by
  refine le_antisymm ?_ (derivBound_nonneg _ _ _ _ _); rw [derivBound_def]
  exact Real.sSup_nonpos fun y ⟨x, _, hx⟩ ↦ by
    dsimp only at hx; rw [← hx, iteratedFDeriv_five_quarticObj_eq_zero, norm_zero]

/-- Zero-bias exactness of the four-node order-`5` symmetric stencil
`(±1, ±2)` with weights `(±2/3, ∓1/12)` on `quarticObj A α`. -/
theorem higherOrderOracle_example3_quarticObj_eq_gradient {d N t : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    higherOrderOracle u ![1, -1, 2, -2] ![2 / 3, -2 / 3, -1 / 12, 1 / 12]
        (quarticObj A α) μ x = gradient (quarticObj A α) x := by
  have hfin := hasFiniteDerivBounds_quarticObj hu.one_le_dim hA hα x le_rfl (0 + 2 * μ)
  have hx := mem_smoothRegion_self x (f := quarticObj A α) le_rfl le_rfl
  have hbd :=
    example3_stencil_bias_of_region ((contDiff_quarticObj A α).of_le le_top) hu ht hμ hx hfin
  dsimp only at hbd; rw [derivBound_five_quarticObj_eq_zero, mul_zero] at hbd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbd)

/-- Under `higherOrderOracle_example3_quarticObj_eq_gradient`, `zoGDSeq` driven by the four-node
order-`5` stencil matches exact `gdMap` iterates on `quarticObj A α` for every `k : ℕ`. -/
theorem zoGDSeq_example3_quarticObj_eq {d N t : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    zoGDSeq (higherOrderOracle u ![1, -1, 2, -2] ![2 / 3, -2 / 3, -1 / 12, 1 / 12]
        (quarticObj A α) μ) η x₀ k = (gdMap (quarticObj A α) η)^[k] x₀ := by
  rw [zoGDSeq_def]
  have hstep : (fun y ↦ y - η • higherOrderOracle u ![1, -1, 2, -2]
      ![2 / 3, -2 / 3, -1 / 12, 1 / 12] (quarticObj A α) μ y) = gdMap (quarticObj A α) η := by
    ext y; rw [gdMap_apply, higherOrderOracle_example3_quarticObj_eq_gradient hA hα hu ht hμ y]
  rw [hstep]

/-- For `d ≥ 1`, `A.PosDef`, and `α ≥ 0`, `quarticObj A α` attains a global minimum at some
`xStar : EuclideanSpace ℝ (Fin d)` with `gradient (quarticObj A α) xStar = 0`. -/
theorem exists_isMinOn_quarticObj {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    ∃ xStar : EuclideanSpace ℝ (Fin d),
      IsMinOn (quarticObj A α) Set.univ xStar ∧ gradient (quarticObj A α) xStar = 0 := by
  obtain ⟨K, hK_cpt, hK_mem⟩ := (hasBasis_cocompact.tendsto_iff atTop_basis).mp
    (tendsto_quarticObj_cocompact hd hA hα) (quarticObj A α 0 + 1) trivial
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hR₀_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  obtain ⟨xStar, _, hxStar_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR₀_pos.le⟩ (contDiff_quarticObj A α).continuous.continuousOn
  have hxStar_univ : IsMinOn (quarticObj A α) Set.univ xStar := fun y _ ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1)
    · exact hxStar_ball hy
    · exact (hxStar_ball (Metric.mem_closedBall_self hR₀_pos.le)).trans
        ((by linarith : quarticObj A α 0 ≤ quarticObj A α 0 + 1).trans
          (Set.mem_Ici.mp (hK_mem y fun hyk ↦
            hy (Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hyk)))))
  refine ⟨xStar, hxStar_univ, ?_⟩
  rw [gradient, (hxStar_univ.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]

/-- When `d ≥ 1`, `A.PosDef`, and `α > 0`, every stationary point `xStar` of `quarticObj A α`
has non-vanishing third Fréchet derivative `iteratedFDeriv ℝ 3 (quarticObj A α) xStar ≠ 0`. -/
theorem iteratedFDeriv_three_quarticObj_ne_zero_of_grad_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 < α)
    {xStar : EuclideanSpace ℝ (Fin d)} (hgrad : gradient (quarticObj A α) xStar = 0) :
    iteratedFDeriv ℝ 3 (quarticObj A α) xStar ≠ 0 := by
  have hex : ∃ i : Fin d, xStar i ≠ 1 := by
    by_contra! hall
    have hA_symm : A.IsSymm := by
      simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hgrad_eq := gradient_quarticObj_eq hA_symm α xStar
    rw [hgrad, show (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i : Fin d ↦ (xStar i - 1) ^ 3) =
      0 from by ext i; simp [hall i], smul_zero, add_zero] at hgrad_eq
    have hdot : dotProduct xStar.ofLp (A *ᵥ xStar.ofLp) = 0 := by
      rw [← inner_toEuclideanLin_eq_dotProduct, ← hgrad_eq, inner_zero_left]
    linarith [show 0 < dotProduct xStar.ofLp (A *ᵥ xStar.ofLp) from by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos
        fun h0 ↦ by simpa [h0] using hall ⟨0, hd⟩]
  obtain ⟨i, hi⟩ := hex
  intro hzero
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have happ : iteratedFDeriv ℝ 3 (quarticObj A α) xStar (fun _ ↦ e) = 0 := by rw [hzero]; simp
  have hline : iteratedFDeriv ℝ 3 (quarticObj A α) xStar (fun _ ↦ e) =
      iteratedDeriv 3 (fun t : ℝ ↦ quarticObj A α (xStar + t • e)) 0 := by
    simpa using (iteratedDeriv_line_eq_iteratedFDeriv (n := 3) (k := 3) le_rfl
      ((contDiff_quarticObj A α).of_le le_top) xStar e 0).symm
  let q0 := (1 / 2 : ℝ) * dotProduct xStar.ofLp (A *ᵥ xStar.ofLp)
  let q1 := (1 / 2 : ℝ) *
    (dotProduct xStar.ofLp (A *ᵥ e.ofLp) + dotProduct e.ofLp (A *ᵥ xStar.ofLp))
  let q2 := (1 / 2 : ℝ) * dotProduct e.ofLp (A *ᵥ e.ofLp)
  let r0 := (α / 4) * ∑ j ∈ Finset.univ.erase i, (xStar j - 1) ^ 4
  have hquad_eq (t : ℝ) :
      (1 / 2 : ℝ) * dotProduct (xStar + t • e).ofLp (A *ᵥ (xStar + t • e).ofLp) =
        q0 + q1 * t + q2 * t ^ 2 := by
    simp only [q0, q1, q2, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]; ring
  have hquart_eq (t : ℝ) :
      (α / 4) * ∑ j : Fin d, ((xStar + t • e) j - 1) ^ 4 =
        (α / 4) * (t + (xStar i - 1)) ^ 4 + r0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hother : ∑ j ∈ Finset.univ.erase i, ((xStar + t • e) j - 1) ^ 4 =
        ∑ j ∈ Finset.univ.erase i, (xStar j - 1) ^ 4 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [e, (Finset.mem_erase.mp hj).1]
    rw [hother]; simp only [e, r0, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul]; ring
  let g₁ : ℝ → ℝ := fun t ↦ (α / 4) * (t + (xStar i - 1)) ^ 4
  let g₂ : ℝ → ℝ := fun t ↦ (q0 + r0) + q1 * t
  let g₃ : ℝ → ℝ := fun t ↦ q2 * t ^ 2
  have hfun_eq : (fun t : ℝ ↦ quarticObj A α (xStar + t • e)) = g₁ + (g₂ + g₃) := by
    funext t; simp only [Pi.add_apply, g₁, g₂, g₃, quarticObj_apply, hquad_eq t, hquart_eq t]; ring
  have hadd : iteratedDeriv 3 (g₁ + (g₂ + g₃)) 0 =
      iteratedDeriv 3 g₁ 0 + (iteratedDeriv 3 g₂ 0 + iteratedDeriv 3 g₃ 0) :=
    (iteratedDeriv_add (by fun_prop)
      (show ContDiffAt ℝ 3 (fun t ↦ g₂ t + g₃ t) 0 by fun_prop)).trans
      (congrArg _ (iteratedDeriv_add (by fun_prop) (by fun_prop)))
  have hdg₁ : iteratedDeriv 3 g₁ 0 = (α / 4) * (24 * (xStar i - 1)) := by
    rw [iteratedDeriv_const_mul (α / 4) (by fun_prop),
      iteratedDeriv_comp_add_const 3 (fun u : ℝ ↦ u ^ 4) (xStar i - 1)]
    dsimp only; rw [iteratedDeriv_pow 4 3]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.reduceSub, pow_one, zero_add]
    ring
  have hdg₂ : iteratedDeriv 3 g₂ 0 = 0 := by
    rw [iteratedDeriv_const_add (by norm_num) (q0 + r0),
      iteratedDeriv_const_mul q1 (by fun_prop)]
    change q1 * iteratedDeriv 3 id 0 = 0; simp [iteratedDeriv_id]
  have hdg₃ : iteratedDeriv 3 g₃ 0 = 0 := by
    rw [iteratedDeriv_const_mul q2 (by fun_prop), iteratedDeriv_pow 2 3]; simp
  rw [hline, hfun_eq, hadd, hdg₁, hdg₂, hdg₃, add_zero, add_zero] at happ
  exact mul_ne_zero (div_ne_zero hα.ne' (by norm_num))
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hi)) happ

/-- Concrete joint non-vacuity witness: the `d = 2` positive-definite quadratic
`f(x) = \frac{1}{2} x^\top \mathrm{diag}(1, 3) x` (`κ = 3`, `L = 3`, `η = 1/3`, `V(x) = ‖x‖^2`,
`c = 5/9`, `u = crossPolytopeVec 2`) jointly satisfies all hypotheses of
`thm_structured_design_exponential`. -/
theorem quarticObj_quadratic_iss_nonvacuous :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quarticObj A 0
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    ∃ (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) (μBar rBar : ℝ) (γ : ℝ → ℝ),
      A.PosDef ∧ IsSmoothObjective 3 3 f ∧
      HasLocalQuadLyapunovCert (gdMap f (1 / 3)) 0 1 V 1 1 (5 / 9) ∧
      LocallyLipschitz V ∧ IsSphericalDesignVec 3 u ∧
      0 < μBar ∧ μBar ≤ 1 ∧ 0 < rBar ∧ rBar ≤ 1 ∧ ODE.IsClassK γ ∧
      (∀ x₀ ∈ Metric.closedBall 0 rBar, ∀ k : ℕ,
        (gdMap f (1 / 3))^[k] x₀ ∈ Metric.closedBall 0 1 ∧
        ‖(gdMap f (1 / 3))^[k] x₀ - 0‖ ≤ expDecayKL 1 1 (5 / 9) ‖x₀ - 0‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall 0 rBar, ∀ k : ℕ,
        zoGDSeq (designOracle u f μ) (1 / 3) x₀ k ∈ Metric.closedBall 0 1 ∧
        ‖zoGDSeq (designOracle u f μ) (1 / 3) x₀ k - 0‖ ≤
          expDecayKL 1 1 (5 / 9) ‖x₀ - 0‖ (k : ℝ) +
            γ ((1 / 3 : ℝ) * (((2 : ℝ) / 6) * μ ^ 2 * derivBound f 0 (3 / 2) (0 + μ) 3))) ∧
      Filter.Tendsto
        (fun μ ↦ γ ((1 / 3 : ℝ) * (((2 : ℝ) / 6) * μ ^ 2 * derivBound f 0 (3 / 2) (0 + μ) 3)))
        (𝓝[>] 0) (𝓝 0) := by
  intro A f V
  have hA_pos : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) : gradient f x = Matrix.toEuclideanLin A x := by
    simpa [f] using gradient_quarticObj_eq (Matrix.isSymm_diagonal ![1, 3]) 0 x
  have hgrad0 (x : EuclideanSpace ℝ (Fin 2)) : gradient f x 0 = x 0 := by
    rw [hgrad x, toEuclideanLin_coord]; simp [A, Matrix.mulVec_diagonal]
  have hgrad1 (x : EuclideanSpace ℝ (Fin 2)) : gradient f x 1 = 3 * x 1 := by
    rw [hgrad x, toEuclideanLin_coord]; simp [A, Matrix.mulVec_diagonal]
  have hzEq : gradient f 0 = 0 := by ext i; fin_cases i <;> simp [hgrad0, hgrad1]
  have hf_smooth : IsSmoothObjective 3 3 f := by
    refine isSmoothObjective_of_lipschitz_grad (by norm_num)
      ((contDiff_quarticObj A 0).of_le le_top) (bddBelow_quarticObj (by norm_num) hA_pos le_rfl)
      (by norm_num) fun x y ↦ ?_
    have hsq : ‖gradient f x - gradient f y‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hgrad0, hgrad1, Real.norm_eq_abs, sq_abs]; nlinarith
    nlinarith [norm_nonneg (gradient f x - gradient f y), norm_nonneg (x - y)]
  have hV_cert : HasLocalQuadLyapunovCert (gdMap f (1 / 3)) 0 1 V 1 1 (5 / 9) := by
    rw [hasLocalQuadLyapunovCert_iff]
    refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
      fun x ↦ sq_nonneg ‖x‖, fun x _ ↦ ⟨by simp [V], by simp [V], ?_⟩⟩
    simp only [V, gdMap_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hgrad0, hgrad1, Real.norm_eq_abs, sq_abs]; nlinarith
  have hV_lip : LocallyLipschitz V := (contDiff_norm_sq ℝ).locallyLipschitz
  have hu := isSphericalDesignVec_crossPolytopeVec (by norm_num : 1 ≤ 2)
  have hball :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ smoothRegion f 0 (3 / 2) 0 := by
    refine Set.Subset.trans (fun x hx ↦ ?_) (sublevelSet_subset_smoothRegion le_rfl)
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hnorm : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using hsq
    have hf0 : f 0 = 0 := by simp [f, quarticObj_apply]
    have hfx : f x = (1 / 2 : ℝ) * (x 0 ^ 2 + 3 * x 1 ^ 2) := by
      simp [f, quarticObj_apply, dotProduct, Matrix.mulVec, A, Fin.sum_univ_two]; ring
    rw [mem_sublevelSet_iff, hf0, hfx]; nlinarith
  have hfin : HasFiniteDerivBounds f 0 (3 / 2) (0 + 1) 3 :=
    (hasFiniteDerivBounds_quarticObj (by norm_num) hA_pos le_rfl 0 (by norm_num)
      (0 + 1)).of_le_order (by norm_num)
  obtain ⟨μBar, hμBar_pos, rBar, hrBar_pos, γ, hμBar_le, hrBar_le, _, hγ, hunp, hpert, hlim⟩ :=
    thm_structured_design_exponential (by norm_num) hf_smooth (by norm_num) hzEq
      hV_cert hV_lip (by norm_num) hu zero_lt_one hball hfin
  exact ⟨4, crossPolytopeVec 2, μBar, rBar, γ, hA_pos, hf_smooth, hV_cert, hV_lip, hu,
    hμBar_pos, hμBar_le, hrBar_pos, hrBar_le, hγ, hunp, hpert, hlim⟩

/-- Concrete joint non-vacuity witness for `thm_structured_ho_exponential`: the `d = 2`
positive-definite quadratic `f(x) = \frac{1}{2} x^\top \mathrm{diag}(1, 3) x` with
`u = crossPolytopeVec 2` and the central-difference stencil `ρ = ![1, -1]`, `c = ![2⁻¹, -2⁻¹]`
(`p = 3`) jointly satisfies all hypotheses of `thm_structured_ho_exponential`. -/
theorem quarticObj_ho_iss_nonvacuous :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quarticObj A 0
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    ∃ (N R_st : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) (ρ c_st : Fin R_st → ℝ)
      (inv : Equiv.Perm (Fin R_st)) (ρMax μBar rBar : ℝ) (γ : ℝ → ℝ),
      let κ_p := ((2 : ℝ) / (Nat.factorial 3 : ℝ)) * ∑ r : Fin R_st, |c_st r| * |ρ r| ^ 3
      A.PosDef ∧ IsSmoothObjective 3 3 f ∧
      HasLocalQuadLyapunovCert (gdMap f (1 / 3)) 0 1 V 1 1 (5 / 9) ∧
      LocallyLipschitz V ∧ IsSphericalDesignVec 3 u ∧
      (∀ r : Fin R_st, ρ (inv r) = -ρ r) ∧ (∀ r : Fin R_st, c_st (inv r) = -c_st r) ∧
      (∑ r : Fin R_st, c_st r * ρ r = 1) ∧
      (∀ k : ℕ, Odd k → 3 ≤ k → k ≤ 3 - 1 → ∑ r : Fin R_st, c_st r * ρ r ^ k = 0) ∧
      0 ≤ ρMax ∧ (∀ r : Fin R_st, |ρ r| ≤ ρMax) ∧
      0 < μBar ∧ μBar ≤ 1 ∧ 0 < rBar ∧ rBar ≤ 1 ∧ ODE.IsClassK γ ∧
      (∀ x₀ ∈ Metric.closedBall 0 rBar, ∀ k : ℕ,
        (gdMap f (1 / 3))^[k] x₀ ∈ Metric.closedBall 0 1 ∧
        ‖(gdMap f (1 / 3))^[k] x₀ - 0‖ ≤ expDecayKL 1 1 (5 / 9) ‖x₀ - 0‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall 0 rBar, ∀ k : ℕ,
        zoGDSeq (higherOrderOracle u ρ c_st f μ) (1 / 3) x₀ k ∈ Metric.closedBall 0 1 ∧
        ‖zoGDSeq (higherOrderOracle u ρ c_st f μ) (1 / 3) x₀ k - 0‖ ≤
          expDecayKL 1 1 (5 / 9) ‖x₀ - 0‖ (k : ℝ) +
            γ ((1 / 3 : ℝ) * (κ_p * μ ^ (3 - 1) * derivBound f 0 (3 / 2) (0 + μ * ρMax) 3))) ∧
      Filter.Tendsto
        (fun μ ↦
          γ ((1 / 3 : ℝ) * (κ_p * μ ^ (3 - 1) * derivBound f 0 (3 / 2) (0 + μ * ρMax) 3)))
        (𝓝[>] 0) (𝓝 0) := by
  intro A f V
  obtain ⟨N, u, μBar, rBar, γ, hA_pos, hf_smooth, hV_cert, hV_lip, hu,
    hμBar_pos, hμBar_le, hrBar_pos, hrBar_le, hγ, hunp, hpert, hlim⟩ :=
    quarticObj_quadratic_iss_nonvacuous
  let ρ : Fin 2 → ℝ := ![1, -1]
  let c_st : Fin 2 → ℝ := ![2⁻¹, -2⁻¹]
  let inv : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hρ_neg : ∀ r : Fin 2, ρ (inv r) = -ρ r := fun r ↦ by
    fin_cases r <;> simp [ρ, inv]
  have hc_neg : ∀ r : Fin 2, c_st (inv r) = -c_st r := fun r ↦ by
    fin_cases r <;> simp [c_st, inv]
  have hord₁ : ∑ r : Fin 2, c_st r * ρ r = 1 := by
    simp [ρ, c_st, Fin.sum_univ_two]; norm_num
  have hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ 3 - 1 → ∑ r : Fin 2, c_st r * ρ r ^ k = 0 :=
    fun k _ hk3 hk2 ↦ by omega
  have hρ_bd : ∀ r : Fin 2, |ρ r| ≤ 1 := fun r ↦ by
    fin_cases r <;> norm_num [ρ]
  have hκ : ((2 : ℝ) / (Nat.factorial 3 : ℝ)) * ∑ r : Fin 2, |c_st r| * |ρ r| ^ 3 =
      (2 : ℝ) / 6 := by
    simp only [Fin.sum_univ_two, c_st, ρ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Nat.factorial]
  have hho_eq (μ : ℝ) : higherOrderOracle u ρ c_st f μ = designOracle u f μ := by
    funext x; exact higherOrderOracle_centralDiff_eq u f μ x
  refine ⟨N, 2, u, ρ, c_st, inv, 1, μBar, rBar, γ, hA_pos, hf_smooth, hV_cert, hV_lip, hu,
    hρ_neg, hc_neg, hord₁, hord_odd, zero_le_one, hρ_bd,
    hμBar_pos, hμBar_le, hrBar_pos, hrBar_le, hγ, hunp, ?_, ?_⟩
  · intro μ hμ x₀ hx₀ k
    simpa only [hκ, hho_eq μ, mul_one, show (3 - 1 : ℕ) = 2 by rfl] using hpert μ hμ x₀ hx₀ k
  · simpa only [hκ, mul_one, show (3 - 1 : ℕ) = 2 by rfl] using hlim

end QuarticObjective

end Papers.arxiv_2610_24373
end
