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

public import Papers.arxiv_2610_24373.SphericalDesigns
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Deterministic Spherical-Design Oracles: Exactness, Bias Bounds, and Higher-Order Stencils

Formalization of Sections 3.2 and 3.3 (`\label{subsec:central-difference}` and
`\label{subsec:higher-order}`) of `arXiv:2610.24373v1`: cross-polytope reduction, exactness
(`thm:exact`), smoothing bias (`lem:bias`), `C^{1,1}` and forward-difference remarks
(`rem:c11-bias`, `rem:central-vs-forward`), and higher-order radial stencils (`thm:ho`, Example 3).

## Formalization notes

Lemma 4 and Theorem 5 are proved over the exact probe
neighborhood `r + μ` (resp. `r + μ ρ_max`) with `r = 0` (`sublevelSet`) and `r = μ` (`2 * μ`)
corollaries; see `Papers/arxiv_2610_24373/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

open Finset InnerProductSpace Laplacian MeasureTheory Metric MvPolynomial Set TauCeti
open TauCeti.Probability
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

/-! ### Shared Private Helpers -/

private lemma norm_design_avg_smul_le {d N : ℕ} (hN : 1 ≤ N) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, ‖u i‖ = 1) {a : Fin N → ℝ} {C : ℝ} (ha : ∀ i, |a i| ≤ C) :
    ‖((d : ℝ) / (N : ℝ)) • ∑ i : Fin N, a i • u i‖ ≤ (d : ℝ) * C := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
    simpa [norm_smul, Real.norm_eq_abs, hu i] using ha i)) (by positivity)).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']

private lemma abs_iteratedFDeriv_line_le {d p k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x v : EuclideanSpace ℝ (Fin d)} {Δ₀ r R s : ℝ} (hx : x ∈ smoothRegion f x₀ Δ₀ r)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + R) p) (hk₂ : 2 ≤ k) (hkp : k ≤ p) (hv : ‖v‖ = 1)
    (hs : |s| ≤ R) :
    |iteratedFDeriv ℝ k f (x + s • v) (fun _ ↦ v)| ≤ derivBound f x₀ Δ₀ (r + R) k := by
  have hsv : ‖s • v‖ ≤ R := by rwa [norm_smul, Real.norm_eq_abs, hv, mul_one]
  have hM := norm_iteratedFDeriv_le_derivBound hfin hk₂ hkp (add_mem_smoothRegion_add hx hsv)
  rw [← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ k f _).le_opNorm _).trans (by simpa [hv] using hM)

private lemma inner_gradient_eq_fderiv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient f x, u⟫ = fderiv ℝ f x u := by
  have h : fderiv ℝ f x = innerSL ℝ (gradient f x) :=
    (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv
  rw [h, innerSL_apply_apply]

private lemma lipschitz_step_inner_le {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlip : TauCeti.HasLipschitzGrad L f (gradient f)) (x v : EuclideanSpace ℝ (Fin d))
    (hv : ‖v‖ = 1) (s : ℝ) : |f (x + s • v) - f x - s * ⟪gradient f x, v⟫| ≤ L / 2 * s ^ 2 := by
  simpa [norm_smul, Real.norm_eq_abs, hv, inner_smul_right, sq_abs] using
    hlip.abs_sub_sub_inner_le x (x + s • v)

private lemma differentiable_mvPolynomial_eval {d : ℕ} (q : MvPolynomial (Fin d) ℝ) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun j ↦ y j) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [differentiable_const]
  | add _ _ hp hq => simpa [map_add] using hp.fun_add hq
  | mul_X _ j hp =>
    simpa [map_mul, eval_X] using hp.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable

private lemma cmm_map_sum_fin {d k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : M (fun _ ↦ v) = ∑ r : Fin k → Fin d,
      (∏ i : Fin k, v (r i)) * M (fun i ↦ EuclideanSpace.single (r i) 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv : v = ∑ a : Fin d, v a • b a := by
    simpa only [b, EuclideanSpace.basisFun_inner] using (b.sum_repr' v).symm
  rw [show (fun _ : Fin k ↦ v) = fun _ ↦ ∑ a ∈ Finset.univ, v a • b a from funext fun _ ↦ hv,
    M.map_sum_finset, show (∑ r ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.univ),
      M (fun i ↦ v (r i) • b (r i))) = ∑ r : Fin k → Fin d, M (fun i ↦ v (r i) • b (r i))
    from sum_congr (by ext r; simp) fun _ _ ↦ rfl]
  exact sum_congr rfl fun r _ ↦ by
    rw [M.map_smul_univ, smul_eq_mul]; simp [b, EuclideanSpace.basisFun_apply]

private lemma design_avg_cmm_mul_coord_eq {d N t k : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (hk : k + 1 ≤ t)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ) (j : Fin d) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, M (fun _ ↦ u i) * u i j =
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        M (fun _ ↦ v.1) * v.1 j ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let P_j : MvPolynomial (Fin d) ℝ := ∑ r : Fin k → Fin d, MvPolynomial.C
    (M (fun i ↦ EuclideanSpace.single (r i) 1)) * ((∏ i : Fin k, MvPolynomial.X (r i)) * X j)
  have hP_deg : P_j.totalDegree ≤ t := totalDegree_finsetSum_le fun r _ ↦
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact ((totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_finsetProd _ _).trans (by simp)) (totalDegree_X j).le)).trans hk)
  have hP_eval (v : EuclideanSpace ℝ (Fin d)) : eval (fun a ↦ v a) P_j = M (fun _ ↦ v) * v j := by
    simp only [P_j, map_sum, map_mul, map_prod, eval_C, eval_X]
    rw [cmm_map_sum_fin M v, sum_mul]; exact sum_congr rfl fun r _ ↦ by ring
  simpa only [hP_eval] using (hu.integral_eq_avg P_j hP_deg).symm

private lemma piLp_smul_sum_apply {d N : ℕ} (c : ℝ) (a : Fin N → ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (c • ∑ i : Fin N, a i • u i) j = c * ∑ i : Fin N, a i * u i j := by
  simp [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]

/-! ### 1. Cross-Polytope Reduction -/

/-- For the cross-polytope directions `\{\pm e_i\}_{i=1}^d`, the central-difference
design oracle reduces to coordinate-wise central differences. -/
theorem designOracle_crossPolytopeVec_eq {d : ℕ} (hd : 1 ≤ d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : designOracle (crossPolytopeVec d) f μ x =
    ∑ i : Fin d, centralDiff f μ x (EuclideanSpace.single i 1) • EuclideanSpace.single i 1 := by
  rw [designOracle_def]
  let e : Fin (2 * d) ≃ Fin d ⊕ Fin d := (finCongr (two_mul d)).trans finSumFinEquiv.symm
  rw [Fintype.sum_equiv e _ (fun s ↦ Sum.elim
      (fun i ↦ centralDiff f μ x (EuclideanSpace.single i 1) • EuclideanSpace.single i 1)
      (fun i ↦ centralDiff f μ x (-EuclideanSpace.single i 1) • (-EuclideanSpace.single i 1)) s)
      fun k ↦ by
    simp only [e, Equiv.trans_apply, finCongr_apply, crossPolytopeVec_def]
    cases (finSumFinEquiv (m := d) (n := d)).symm (Fin.cast (two_mul d) k) <;> rfl,
    Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]; rw [← sum_add_distrib]
  simp_rw [centralDiff_neg_dir, neg_smul_neg, ← two_smul ℝ, ← smul_sum, smul_smul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((d : ℝ) / ((2 * d : ℕ) : ℝ)) * 2 = 1 by push_cast; field_simp [hd_ne], one_smul]

/-! ### 2. Exactness Properties of the Central-Difference Oracle -/

private lemma totalDegree_aeval_linear_le {σ R : Type*} [CommRing R]
    (h : σ → MvPolynomial σ R) (hh : ∀ j : σ, (h j).totalDegree ≤ 1) (q : MvPolynomial σ R) :
    (aeval h q).totalDegree ≤ q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod, aeval_C, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun j _ ↦ ?_).trans (le_totalDegree hs))
  rw [map_pow, aeval_X]
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hh j)).trans_eq (Nat.mul_one _))

private lemma natDegree_aeval_linear_le {σ : Type*} (h : σ → Polynomial ℝ)
    (hh : ∀ j : σ, (h j).natDegree ≤ 1) (q : MvPolynomial σ ℝ) :
    (aeval h q).natDegree ≤ q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod, aeval_C, Polynomial.algebraMap_eq]
  have hpow (j : σ) : (h j ^ s j).natDegree ≤ s j :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hh j)).trans_eq (Nat.mul_one _))
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans
    ((sum_le_sum fun j _ ↦ by rw [map_pow, aeval_X]; exact hpow j).trans (le_totalDegree hs)))

/-- Any spherical `t`-design with `t ≥ 2` satisfies the isotropic outer-product identity
`\frac{1}{N} \sum_{i=1}^N u_i u_i^\top = \frac{1}{d} I_d`. -/
theorem thm_exact_i_matrix {d N t : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (h : IsSphericalDesignVec t u) (ht : 2 ≤ t) :
    (N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.of (fun a b : Fin d ↦ u i a * u i b) =
      (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ((isSphericalDesignVec_two_iff_matrix h.one_le_dim h.one_le_card h.norm_eq_one).mp (h.mono ht)).2

/-- For any spherical `t`-design with `t ≥ 2` and `f` differentiable
at `x`, `\frac{d}{N}\sum_{i=1}^N \langle \nabla f(x), u_i\rangle u_i = \nabla f(x)`. -/
theorem thm_exact_i {d N t : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (h : IsSphericalDesignVec t u) (ht : 2 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N, ⟪gradient f x, u i⟫ • u i = gradient f x := by
  have hcov := ((isSphericalDesignVec_two_iff h.one_le_dim h.one_le_card h.norm_eq_one).mp
    (h.mono ht)).2
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [real_inner_smul_left, sum_inner]
  simp_rw [real_inner_smul_left, fun i ↦ real_inner_comm w (u i), inner_gradient_eq_fderiv hf]
  have hrec := hcov (gradient f x) w; simp_rw [inner_gradient_eq_fderiv hf] at hrec
  rw [div_eq_mul_inv, mul_assoc, hrec]
  field_simp [Nat.cast_ne_zero.mpr (by have := h.one_le_dim; omega : d ≠ 0)]

private lemma norm_design_avg_sub_grad_le {d N t : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (g : Fin N → ℝ) {C : ℝ}
    (hg : ∀ i, |g i - ⟪gradient f x, u i⟫| ≤ C) :
    ‖((d : ℝ) / (N : ℝ)) • ∑ i : Fin N, g i • u i - gradient f x‖ ≤ (d : ℝ) * C := by
  rw [← thm_exact_i hu ht hf, ← smul_sub, ← sum_sub_distrib]; simp_rw [← sub_smul]
  exact norm_design_avg_smul_le hu.one_le_card hu.norm_eq_one hg

/-- For a spherical `t`-design (`t ≥ 2`) and any polynomial `q`
with `\deg q ≤ 2 \lfloor t/2\rfloor`, the central-difference design oracle equals the
unit-sphere smoothed central-difference expectation for every `x` and `μ`. -/
theorem thm_exact_ii {d N t : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (h : IsSphericalDesignVec t u) (ht : 2 ≤ t) (q : MvPolynomial (Fin d) ℝ)
    (hq : q.totalDegree ≤ 2 * (t / 2)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    designOracle u (fun y ↦ MvPolynomial.eval (fun j ↦ y j) q) μ x =
      (d : ℝ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        centralDiff (fun y ↦ MvPolynomial.eval (fun j ↦ y j) q) μ x v.1 • v.1
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let qFun : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ eval (fun j ↦ y j) q
  by_cases hμ : μ = 0
  · subst hμ; simp [designOracle_zero_radius, centralDiff_zero_radius]
  · let σ := aeval (R := ℝ) fun j : Fin d ↦ C (x j) + C μ * MvPolynomial.X j
    let negS : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ := aeval fun j ↦ -X j
    let Qplus := σ q; let Qodd := Qplus - negS Qplus
    have hQplus_deg : Qplus.totalDegree ≤ 2 * (t / 2) := (totalDegree_aeval_linear_le _ (fun j ↦
      (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp))))
      q).trans hq
    have hQplus_eval (v : EuclideanSpace ℝ (Fin d)) :
        eval (fun j ↦ v j) Qplus = qFun (x + μ • v) := by
      change aeval (fun j ↦ v j) (σ q) = aeval (fun j ↦ (x + μ • v) j) q
      rw [← AlgHom.comp_apply]; congr 1; ext j; simp [σ, PiLp.add_apply, PiLp.smul_apply]
    have hQodd_eval (v : EuclideanSpace ℝ (Fin d)) :
        eval (fun j ↦ v j) Qodd = qFun (x + μ • v) - qFun (x - μ • v) := by
      have hneg : eval (fun j ↦ v j) (negS Qplus) = eval (fun j ↦ (-v) j) Qplus := by
        change aeval (fun j ↦ v j) (negS Qplus) = aeval (fun j ↦ (-v) j) Qplus
        rw [← AlgHom.comp_apply]; congr 1; ext j; simp [negS]
      rw [show Qodd = Qplus - negS Qplus from rfl, map_sub, hQplus_eval v, hneg,
        hQplus_eval (-v), smul_neg, ← sub_eq_add_neg]
    have hQodd_deg : Qodd.totalDegree ≤ 2 * (t / 2) - 1 := by
      conv_lhs => rw [show Qodd = Qplus - negS Qplus from rfl, Qplus.as_sum, map_sum,
        ← sum_sub_distrib]
      refine totalDegree_finsetSum_le fun s hs ↦ ?_
      have hs_deg : ∑ j : Fin d, s j ≤ 2 * (t / 2) := by
        simpa [Finsupp.sum_fintype] using (le_totalDegree hs).trans hQplus_deg
      have hneg_mon : negS (monomial s (Qplus.coeff s)) =
          (-1 : MvPolynomial (Fin d) ℝ) ^ (∑ j : Fin d, s j) * monomial s (Qplus.coeff s) := by
        have hterm (j : Fin d) : (-MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ s j =
            (-1 : MvPolynomial (Fin d) ℝ) ^ s j * MvPolynomial.X j ^ s j := by
          rw [neg_eq_neg_one_mul, mul_pow]
        rw [monomial_eq, Finsupp.prod, map_mul, map_prod, aeval_C, algebraMap_eq]
        simp only [negS, map_pow, aeval_X]; simp_rw [hterm, prod_mul_distrib, prod_pow_eq_pow_sum]
        rw [sum_subset (subset_univ _) fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj]; ring
      rcases Nat.even_or_odd (∑ j : Fin d, s j) with hk | hk
      · simp [hneg_mon, hk.neg_one_pow]
      · rw [hneg_mon, hk.neg_one_pow, neg_one_mul, sub_neg_eq_add, ← two_smul ℝ]
        exact (totalDegree_smul_le (2 : ℝ) _).trans ((totalDegree_monomial_le _ _).trans (by
          simpa [Finsupp.sum_fintype] using
            (by rcases hk with ⟨_, hk⟩; omega : ∑ j : Fin d, s j ≤ 2 * (t / 2) - 1)))
    have hcont_q : Continuous qFun := (differentiable_mvPolynomial_eval q).continuous
    have hint_vec : Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        centralDiff qFun μ x v.1 • v.1) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      (by simp only [centralDiff_def]; fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    ext k; let P_k : MvPolynomial (Fin d) ℝ := C (2 * μ)⁻¹ * Qodd * MvPolynomial.X k
    have hP_left : (C (2 * μ)⁻¹ * Qodd).totalDegree ≤ 2 * (t / 2) - 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hQodd_deg)
    have hP_deg : P_k.totalDegree ≤ t := ((totalDegree_mul _ _).trans
      (add_le_add hP_left (totalDegree_X (σ := Fin d) k).le)).trans (by omega)
    have hdes := (h.integral_eq_avg P_k hP_deg).symm
    simp_rw [show ∀ v : EuclideanSpace ℝ (Fin d), eval (fun j ↦ v j) P_k = centralDiff qFun μ x v *
      v k from fun v ↦ by simp only [P_k, map_mul, eval_C, hQodd_eval v, eval_X, centralDiff_def,
        div_eq_inv_mul]] at hdes
    rw [designOracle_def, piLp_smul_sum_apply, div_eq_mul_inv, mul_assoc, hdes]
    congr 1; simpa [EuclideanSpace.proj] using
      ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) k) hint_vec

/-- For any spherical `t`-design (`t ≥ 2`) and any quadratic polynomial `q` (`\deg q ≤ 2`), the
central-difference design oracle with nonzero radius `μ ≠ 0` recovers `\nabla q(x)` exactly. -/
theorem designOracle_eq_gradient_of_totalDegree_le_two {d N t : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (h : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    (q : MvPolynomial (Fin d) ℝ) (hq : q.totalDegree ≤ 2) {μ : ℝ} (hμ : μ ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    designOracle u (fun y ↦ MvPolynomial.eval (fun j ↦ y j) q) μ x =
      gradient (fun y ↦ MvPolynomial.eval (fun j ↦ y j) q) x := by
  let qFun : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ eval (fun j ↦ y j) q
  change designOracle u qFun μ x = gradient qFun x
  have hqFun_diff : Differentiable ℝ qFun := differentiable_mvPolynomial_eval q
  have hcd (v : EuclideanSpace ℝ (Fin d)) : centralDiff qFun μ x v = ⟪gradient qFun x, v⟫ := by
    let p : Polynomial ℝ := aeval (fun j ↦ Polynomial.C (x j) + Polynomial.C (v j) * .X) q
    have hp_eval (s : ℝ) : p.eval s = qFun (x + s • v) := by
      change (Polynomial.aeval s) p = aeval (fun j ↦ (x + s • v) j) q
      dsimp only [p]; rw [← AlgHom.comp_apply]; congr 1; ext j; simp [PiLp.add_apply]; ring
    have hp_val (s : ℝ) : p.eval s = p.coeff 0 + p.coeff 1 * s + p.coeff 2 * s ^ 2 := by
      have hp_deg : p.natDegree ≤ 2 := (natDegree_aeval_linear_le _ (fun j ↦
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          (Polynomial.natDegree_mul_le.trans (by simp)))) q).trans hq
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (by omega : p.natDegree < 3),
        sum_range_succ, sum_range_succ, sum_range_one]; simp
    have hderiv_p : HasDerivAt (fun s : ℝ ↦ qFun (x + s • v)) (p.coeff 1) 0 := by
      simp_rw [← hp_eval, hp_val]; simpa using ((hasDerivAt_const 0 (p.coeff 0)).fun_add
        ((hasDerivAt_id 0).const_mul (p.coeff 1))).fun_add ((hasDerivAt_pow 2 0).const_mul _)
    have hderiv_q : HasDerivAt (fun s : ℝ ↦ qFun (x + s • v)) ⟪gradient qFun x, v⟫ 0 := by
      simpa [Function.comp_def, inner_gradient_eq_fderiv (hqFun_diff x) v] using
        (by simpa using (hqFun_diff x).hasFDerivAt : HasFDerivAt qFun (fderiv ℝ qFun x)
          (x + (0 : ℝ) • v)).comp_hasDerivAt 0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    rw [hderiv_q.unique hderiv_p, centralDiff_def, ← hp_eval μ, ← (by
      simpa [neg_smul, ← sub_eq_add_neg] using hp_eval (-μ) : p.eval (-μ) = qFun (x - μ • v)),
      hp_val μ, hp_val (-μ)]; field_simp [hμ]; ring
  rw [designOracle_def]; simp_rw [hcd]; exact thm_exact_i h ht (hqFun_diff x)

/-! ### 3. Bias Bounds for the Central-Difference Oracle -/

private lemma inner_gradient_laplacian_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 3 f) (x w : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient (Δ f) x, w⟫ = ∑ a : Fin d, TauCeti.iteratedFDerivAlong ℝ
      [w, EuclideanSpace.single a 1, EuclideanSpace.single a 1] f x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hlap : Δ f = fun y ↦ ∑ a : Fin d, TauCeti.iteratedFDerivAlong ℝ [b a, b a] f y := by
    ext y; rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← show List.ofFn ![b a, b a] = [b a, b a] from rfl,
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hf.of_le (by norm_num))]
  rw [inner_gradient_eq_fderiv (((hf.laplacian (by norm_num) :
    ContDiff ℝ 1 (Δ f)).differentiable one_ne_zero) x) w, hlap,
    fderiv_fun_sum fun a _ ↦ ((hf.iteratedFDerivAlong [b a, b a]
      (by norm_num)).differentiable one_ne_zero) x, _root_.sum_apply]
  exact sum_congr rfl fun a _ ↦ by simp [b, EuclideanSpace.basisFun_apply]

/-- Pointwise gradient bound for the Laplacian: for `f ∈ C³(ℝ^d)`,
`\Vert \nabla (\Delta f)(x)\Vert \le d \Vert D^3 f(x)\Vert`. -/
theorem norm_gradient_laplacian_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 3 f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (Δ f) x‖ ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 3 f x‖ := by
  let g := gradient (Δ f) x
  have hterm (a : Fin d) : |TauCeti.iteratedFDerivAlong ℝ [g, EuclideanSpace.single a 1,
      EuclideanSpace.single a 1] f x| ≤ ‖iteratedFDeriv ℝ 3 f x‖ * ‖g‖ := by
    let m := ![g, EuclideanSpace.single a 1, EuclideanSpace.single a 1]
    rw [show [g, EuclideanSpace.single a 1, EuclideanSpace.single a 1] = List.ofFn m from rfl,
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf]
    simpa [m, Fin.prod_univ_three] using (iteratedFDeriv ℝ 3 f x).le_opNorm m
  have hsq : ‖g‖ ^ 2 ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 3 f x‖ * ‖g‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_gradient_laplacian_eq hf x g]
    exact (sum_le_sum fun _ _ ↦ Real.le_norm_self _).trans
      ((sum_le_sum fun a _ ↦ hterm a).trans_eq (by simp; ring))
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
  · rw [← hg0]; positivity
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hg_pos

/-- Region corollary of `norm_gradient_laplacian_le`. -/
theorem norm_gradient_laplacian_le_derivBound {d p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ r p) :
    ‖gradient (Δ f) x‖ ≤ (d : ℝ) * derivBound f x₀ Δ₀ r 3 :=
  (norm_gradient_laplacian_le (hf.of_le (by exact_mod_cast hp)) x).trans (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_le_derivBound hfin (by norm_num) hp hx) (Nat.cast_nonneg d))

/-- Central-difference design-oracle bias bound on `smoothRegion f x₀ Δ₀ r`: for a
spherical `t`-design (`t ≥ 2`), `f ∈ C^p`
(`p ≥ 3`), and `x ∈ \mathcal{M}(x_0, \Delta_0, r)`,
`\Vert \widehat{g}(x) - \nabla f(x)\Vert \le \frac{d}{6}\mu^2 M_3(x_0, \Delta_0, r + \mu)`. -/
theorem lem_bias_i_of_region {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f)
    (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) p) :
    ‖designOracle u f μ x - gradient f x‖ ≤
      ((d : ℝ) / 6) * μ ^ 2 * derivBound f x₀ Δ₀ (r + μ) 3 := by
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by exact_mod_cast hp); rw [designOracle_def]
  refine (norm_design_avg_sub_grad_le hu ht ((hf3.differentiable (by norm_num)) x) _
    (C := (μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3) fun i ↦ ?_).trans_eq (by ring)
  simpa [hu.norm_eq_one i] using centralDiff_sub_inner_le hf3 x (u i) hμ fun s hs ↦
    norm_iteratedFDeriv_le_derivBound hfin (by norm_num) hp (add_mem_smoothRegion_add hx (by
      rw [norm_smul, Real.norm_eq_abs, hu.norm_eq_one i, mul_one, abs_le]
      exact ⟨hs.1.le, hs.2.le⟩))

/-- Central-difference design-oracle bias bound on `sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem lem_bias_i_sublevel {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f)
    (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ} (hx : x ∈ sublevelSet f x₀ Δ₀)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ p) :
    ‖designOracle u f μ x - gradient f x‖ ≤ ((d : ℝ) / 6) * μ ^ 2 * derivBound f x₀ Δ₀ μ 3 := by
  simpa [zero_add] using lem_bias_i_of_region hf hp hu ht hμ
    (sublevelSet_subset_smoothRegion le_rfl hx) (by simpa [zero_add] using hfin)

/-- Central-difference design-oracle bias bound on `\mathcal{M}(x_0, \Delta_0, \mu)` using
`M_3(x_0, \Delta_0, 2 \mu)`. -/
theorem lem_bias_i {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f)
    (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ μ) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) p) :
    ‖designOracle u f μ x - gradient f x‖ ≤
      ((d : ℝ) / 6) * μ ^ 2 * derivBound f x₀ Δ₀ (2 * μ) 3 := by
  simpa [show μ + μ = 2 * μ by ring] using
    lem_bias_i_of_region hf hp hu ht hμ hx (by simpa [show μ + μ = 2 * μ by ring] using hfin)

private lemma sum_iteratedFDeriv3_fourth_moment_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf3 : ContDiff ℝ 3 f) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ a : Fin d, ∑ c : Fin d, ∑ e : Fin d, TauCeti.iteratedFDerivAlong ℝ
        [EuclideanSpace.single a 1, EuclideanSpace.single c 1, EuclideanSpace.single e 1] f x *
        (((if a = c then (1 : ℝ) else 0) * (if e = j then (1 : ℝ) else 0) +
          (if a = e then (1 : ℝ) else 0) * (if c = j then (1 : ℝ) else 0) +
          (if a = j then (1 : ℝ) else 0) * (if c = e then (1 : ℝ) else 0)) /
            ((d : ℝ) * ((d : ℝ) + 2)))) =
      (3 / ((d : ℝ) * ((d : ℝ) + 2))) * gradient (Δ f) x j := by
  let A (a c e : Fin d) := TauCeti.iteratedFDerivAlong ℝ
    [EuclideanSpace.single a 1, EuclideanSpace.single c 1, EuclideanSpace.single e 1] f x
  let δ (x y : Fin d) : ℝ := if x = y then 1 else 0
  have hδ (g : Fin d → ℝ) (y : Fin d) : ∑ z : Fin d, g z * δ z y = g y := by simp [δ, mul_ite]
  have hδ' (g : Fin d → ℝ) (y : Fin d) : ∑ z : Fin d, g z * δ y z = g y := by simp [δ, mul_ite]
  change ∑ a : Fin d, ∑ c : Fin d, ∑ e : Fin d, A a c e *
    ((δ a c * δ e j + δ a e * δ c j + δ a j * δ c e) / ((d : ℝ) * ((d : ℝ) + 2))) = _
  simp_rw [mul_div_assoc', ← sum_div, mul_add, sum_add_distrib]
  have hS1 : (∑ a : Fin d, ∑ c : Fin d, ∑ e : Fin d, A a c e * (δ a c * δ e j)) =
      ∑ a : Fin d, A j a a := sum_congr rfl fun a _ ↦ by
    simp_rw [← mul_assoc, hδ, hδ']; exact congrFun (List.Perm.iteratedFDerivAlong_eq
      ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)) hf3 (by simp)) x
  have hS2 : (∑ a : Fin d, ∑ c : Fin d, ∑ e : Fin d, A a c e * (δ a e * δ c j)) =
      ∑ a : Fin d, A j a a := sum_congr rfl fun a _ ↦ by
    simp_rw [mul_left_comm (A a _ _) (δ a _) (δ _ j), ← mul_assoc]; rw [sum_comm]
    simp_rw [hδ, mul_comm (δ a _) (A a j _), hδ']
    exact congrFun (List.Perm.iteratedFDerivAlong_eq (List.Perm.swap _ _ _) hf3 (by simp)) x
  have hS3 : (∑ a : Fin d, ∑ c : Fin d, ∑ e : Fin d, A a c e * (δ a j * δ c e)) =
      ∑ c : Fin d, A j c c := by
    rw [Fintype.sum_eq_single j fun a ha ↦ by simp [δ, ha]]; simp [δ, mul_ite]
  have hgrad_j := inner_gradient_laplacian_eq hf3 x (EuclideanSpace.single j 1)
  rw [real_inner_comm, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    at hgrad_j; rw [hS1, hS2, hS3, ← hgrad_j]; ring

private lemma design_avg_iteratedFDeriv3_eq {d N t : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf3 : ContDiff ℝ 3 f) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u)
    (ht : 4 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N, (iteratedFDeriv ℝ 3 f x (fun _ ↦ u i)) • u i =
      (3 / ((d : ℝ) + 2)) • gradient (Δ f) x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hu.one_le_dim
  ext j; let T (r : Fin 3 → Fin d) :=
    iteratedFDeriv ℝ 3 f x (fun i ↦ EuclideanSpace.single (r i) 1)
  have hrewrite : (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        iteratedFDeriv ℝ 3 f x (fun _ ↦ v.1) * v.1 j) = fun v ↦ ∑ r : Fin 3 → Fin d,
        T r * (v.1 (r 0) * v.1 (r 1) * v.1 (r 2) * v.1 j) := by
    ext v; rw [cmm_map_sum_fin (iteratedFDeriv ℝ 3 f x) v.1, sum_mul]
    exact sum_congr rfl fun r _ ↦ by simp [T, Fin.prod_univ_three]; ring
  let equiv : (Fin 3 → Fin d) ≃ Fin d × Fin d × Fin d := ⟨fun r ↦ (r 0, r 1, r 2),
    fun p ↦ ![p.1, p.2.1, p.2.2], fun r ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [piLp_smul_sum_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc,
    design_avg_cmm_mul_coord_eq hu ht (iteratedFDeriv ℝ 3 f x) j, hrewrite,
    MeasureTheory.integral_finsetSum _ fun r _ ↦ (by fun_prop :
      Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_const_mul]
  rw [Fintype.sum_equiv equiv _ (fun p ↦ TauCeti.iteratedFDerivAlong ℝ [EuclideanSpace.single p.1 1,
        EuclideanSpace.single p.2.1 1, EuclideanSpace.single p.2.2 1] f x *
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        v.1 p.1 * v.1 p.2.1 * v.1 p.2.2 * v.1 j ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    fun r ↦ by congr 1; dsimp only [T]; rw [← show List.ofFn (fun i : Fin 3 ↦
      EuclideanSpace.single (r i) (1 : ℝ)) = [EuclideanSpace.single (equiv r).1 1,
        EuclideanSpace.single (equiv r).2.1 1, EuclideanSpace.single (equiv r).2.2 1] from rfl,
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf3]]
  simp_rw [Fintype.sum_prod_type, integral_four_uniformSphereMeasure_eq]
  rw [sum_iteratedFDeriv3_fourth_moment_eq hf3 x j]
  field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 2 ≠ 0)]

/-- Exact leading-bias decomposition for a `t`-design (`t ≥ 4`),
`f ∈ C^p` (`p ≥ 5`), and `x ∈ \mathcal{M}(x_0, \Delta_0, r)`,
`\widehat{g}(x) - \nabla f(x) = \frac{\mu^2}{2(d+2)} \nabla(\Delta f)(x) + r(x)` with
`\Vert r(x)\Vert \le \frac{d}{120} \mu^4 M_5(x_0, \Delta_0, r + \mu)`. -/
theorem lem_bias_ii_exact_of_region {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 5 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 4 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ} (hx : x ∈ smoothRegion f x₀ Δ₀ r)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) p) :
    ∃ rem : EuclideanSpace ℝ (Fin d), designOracle u f μ x - gradient f x =
        (μ ^ 2 / (2 * ((d : ℝ) + 2))) • gradient (Δ f) x + rem ∧
      ‖rem‖ ≤ ((d : ℝ) / 120) * μ ^ 4 * derivBound f x₀ Δ₀ (r + μ) 5 := by
  have hf5 : ContDiff ℝ 5 f := hf.of_le (by exact_mod_cast hp)
  choose θ hθ_mem hθ_eq using fun i : Fin N ↦ centralDiff_taylor_fifth hf5 x (u i) hμ
  let rem : EuclideanSpace ℝ (Fin d) := ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N,
    ((μ ^ 4 / 120) * iteratedFDeriv ℝ 5 f (x + θ i • u i) (fun _ ↦ u i)) • u i
  refine ⟨rem, ?_, (norm_design_avg_smul_le hu.one_le_card hu.norm_eq_one
      (C := (μ ^ 4 / 120) * derivBound f x₀ Δ₀ (r + μ) 5) fun i ↦ ?_).trans_eq (by ring)⟩
  · have hsum_eq : ∑ i : Fin N, centralDiff f μ x (u i) • u i = (∑ i : Fin N,
        ⟪gradient f x, u i⟫ • u i) + (μ ^ 2 / 6) • (∑ i : Fin N, iteratedFDeriv ℝ 3 f x
        (fun _ ↦ u i) • u i) + ∑ i : Fin N, ((μ ^ 4 / 120) * iteratedFDeriv ℝ 5 f
        (x + θ i • u i) (fun _ ↦ u i)) • u i := by
      simp_rw [hθ_eq, add_smul, sum_add_distrib, mul_smul, ← smul_sum]
    rw [designOracle_def, hsum_eq, smul_add, smul_add, thm_exact_i hu (by omega)
      ((hf5.differentiable (by norm_num)) x), smul_comm, design_avg_iteratedFDeriv3_eq
      (hf.of_le (by exact_mod_cast (by omega : 3 ≤ p))) hu ht x, smul_smul, show
      (μ ^ 2 / 6) * (3 / ((d : ℝ) + 2)) = μ ^ 2 / (2 * ((d : ℝ) + 2)) by
        have := hu.one_le_dim; field_simp; ring]
    change _ + rem - _ = _; abel
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_iteratedFDeriv_line_le hx hfin (by norm_num) hp
      (hu.norm_eq_one i) (abs_le.mpr ⟨(hθ_mem i).1.le, (hθ_mem i).2.le⟩)) (by positivity)

/-- Fourth-order central-difference bias bound on `smoothRegion f x₀ Δ₀ r`: for a
`t`-design (`t ≥ 4`), `f ∈ C^p`
(`p ≥ 5`), and `x ∈ \mathcal{M}(x_0, \Delta_0, r)`,
`\Vert \widehat{g}(x) - \nabla f(x)\Vert \le \frac{d\mu^2 M_3(x_0, \Delta_0, r + \mu)}{2(d+2)}
+ \frac{d}{120} \mu^4 M_5(x_0, \Delta_0, r + \mu)`. -/
theorem lem_bias_ii_of_region {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f)
    (hp : 5 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 4 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) p) :
    ‖designOracle u f μ x - gradient f x‖ ≤
      ((d : ℝ) * μ ^ 2 * derivBound f x₀ Δ₀ (r + μ) 3) / (2 * ((d : ℝ) + 2)) +
        ((d : ℝ) / 120) * μ ^ 4 * derivBound f x₀ Δ₀ (r + μ) 5 := by
  obtain ⟨rem, hdecomp, hrem⟩ := lem_bias_ii_exact_of_region hf hp hu ht hμ hx hfin
  have hlap := norm_gradient_laplacian_le_derivBound hf (by omega)
    (smoothRegion_mono_radius (by linarith) hx) hfin
  rw [hdecomp, show ((d : ℝ) * μ ^ 2 * derivBound f x₀ Δ₀ (r + μ) 3) / (2 * ((d : ℝ) + 2)) =
    (μ ^ 2 / (2 * ((d : ℝ) + 2))) * ((d : ℝ) * derivBound f x₀ Δ₀ (r + μ) 3) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ hrem)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hlap (by positivity)

/-- Fourth-order central-difference bias bound on `sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem lem_bias_ii_sublevel {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f)
    (hp : 5 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 4 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ} (hx : x ∈ sublevelSet f x₀ Δ₀)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ p) : ‖designOracle u f μ x - gradient f x‖ ≤
    ((d : ℝ) * μ ^ 2 * derivBound f x₀ Δ₀ μ 3) / (2 * ((d : ℝ) + 2)) +
      ((d : ℝ) / 120) * μ ^ 4 * derivBound f x₀ Δ₀ μ 5 := by
  simpa [zero_add] using lem_bias_ii_of_region hf hp hu ht hμ
    (sublevelSet_subset_smoothRegion le_rfl hx) (by simpa [zero_add] using hfin)

/-- Fourth-order central-difference bias bound for `x ∈ \mathcal{M}(x_0, \Delta_0, \mu)`
with derivative bounds over `\mathcal{M}(x_0, \Delta_0, 2 \mu)`. -/
theorem lem_bias_ii {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f)
    (hp : 5 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 4 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ μ) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) p) :
    ‖designOracle u f μ x - gradient f x‖ ≤
      ((d : ℝ) * μ ^ 2 * derivBound f x₀ Δ₀ (2 * μ) 3) / (2 * ((d : ℝ) + 2)) +
        ((d : ℝ) / 120) * μ ^ 4 * derivBound f x₀ Δ₀ (2 * μ) 5 := by
  simpa [show μ + μ = 2 * μ by ring] using
    lem_bias_ii_of_region hf hp hu ht hμ hx (by simpa [show μ + μ = 2 * μ by ring] using hfin)

/-! ### 4. `C^{1,1}` Bias and Central vs. Forward Differences (`rem:c11-bias`,
`rem:central-vs-forward`) -/

/-- For any `C^{1,1}` function with `L`-Lipschitz gradient and any
spherical `t`-design (`t ≥ 2`), the central-difference oracle satisfies
`\Vert \widehat{g}(x) - \nabla f(x)\Vert \le \frac{d}{2}\mu L`. -/
theorem rem_c11_bias {d N t : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlip : TauCeti.HasLipschitzGrad L f (gradient f)) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖designOracle u f μ x - gradient f x‖ ≤ ((d : ℝ) / 2) * μ * L := by
  rw [designOracle_def]; refine (norm_design_avg_sub_grad_le hu ht
    (hlip.hasFDerivAt x).differentiableAt _ (C := μ * L / 2) fun i ↦ ?_).trans_eq (by ring)
  have hp := lipschitz_step_inner_le hlip x (u i) (hu.norm_eq_one i) μ
  have hm := lipschitz_step_inner_le hlip x (u i) (hu.norm_eq_one i) (-μ)
  rw [neg_smul, ← sub_eq_add_neg, neg_mul, sub_neg_eq_add, neg_sq] at hm
  rw [centralDiff_def, show (f (x + μ • u i) - f (x - μ • u i)) / (2 * μ) - ⟪gradient f x, u i⟫ =
      ((f (x + μ • u i) - f x - μ * ⟪gradient f x, u i⟫) - (f (x - μ • u i) - f x +
        μ * ⟪gradient f x, u i⟫)) / (2 * μ) by field_simp [hμ.ne']; ring,
    abs_div, abs_of_pos (by positivity : 0 < 2 * μ)]
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith : _ ≤ L * μ ^ 2))
    (by positivity)).trans_eq (by field_simp [hμ.ne'])

/-- Corollary of `rem_c11_bias` under `IsSmoothObjective`. -/
theorem rem_c11_bias_of_isSmoothObjective {d N t p : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothObjective p L f) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖designOracle u f μ x - gradient f x‖ ≤ ((d : ℝ) / 2) * μ * L :=
  rem_c11_bias hf.hasLipschitzGrad hu ht hμ x

/-- Second-order Taylor decomposition of the forward-difference spherical-design oracle:
for `f ∈ C^3` and a `t`-design (`t ≥ 2`), the forward-difference oracle splits into
`(I) + (II) + (III)` with `(I) = \nabla f(x)`. -/
theorem forwardDesignOracle_taylor_decomp {d N t : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 3 f) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u)
    (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ ξ : Fin N → ℝ, (∀ i : Fin N, ξ i ∈ Set.Ioo (0 : ℝ) μ) ∧ forwardDesignOracle u f μ x =
      gradient f x + ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N,
        ((μ / 2) * iteratedFDeriv ℝ 2 f x (fun _ ↦ u i)) • u i +
      ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N,
        ((μ ^ 2 / 6) * iteratedFDeriv ℝ 3 f (x + ξ i • u i) (fun _ ↦ u i)) • u i := by
  choose ξ hξ_mem hξ_eq using fun i : Fin N ↦ forwardDiff_taylor_second hf x (u i) hμ
  refine ⟨ξ, hξ_mem, ?_⟩; rw [forwardDesignOracle_def]
  simp_rw [hξ_eq, add_smul, sum_add_distrib, smul_add,
    thm_exact_i hu ht ((hf.differentiable (by norm_num)) x)]

/-- Forward-difference bias bound for `3`-designs on `smoothRegion f x₀ Δ₀ r`: when `t ≥ 3`, the
quadratic Hessian term `(II)` vanishes by odd symmetry and `\Vert \widehat{g}_{\mathrm{fwd}}(x) -
\nabla f(x)\Vert \le \frac{d}{6}\mu^2 M_3(x_0, \Delta_0, r + \mu)`. -/
theorem rem_central_vs_forward_three_design_of_region {d N t p : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f) (hp : 3 ≤ p)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 3 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) p) :
    ‖forwardDesignOracle u f μ x - gradient f x‖ ≤
      ((d : ℝ) / 6) * μ ^ 2 * derivBound f x₀ Δ₀ (r + μ) 3 := by
  obtain ⟨ξ, hξ_mem, hdecomp⟩ := forwardDesignOracle_taylor_decomp
    (hf.of_le (by exact_mod_cast hp)) hu (by omega) hμ x
  have hII_zero : ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N,
      ((μ / 2) * iteratedFDeriv ℝ 2 f x (fun _ ↦ u i)) • u i = 0 := by
    ext j
    have hint : (∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        iteratedFDeriv ℝ 2 f x (fun _ ↦ v.1) * v.1 j
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) = 0 :=
      integral_odd_uniformSphereMeasure (g := fun v ↦ iteratedFDeriv ℝ 2 f x (fun _ ↦ v) * v j)
        (((iteratedFDeriv ℝ 2 f x).cont.comp (continuous_pi fun _ ↦ continuous_id)).mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous) fun v ↦ by
        rw [show (fun _ : Fin 2 ↦ -v) = fun _ : Fin 2 ↦ (-1 : ℝ) • v from funext fun _ ↦ by simp,
          (iteratedFDeriv ℝ 2 f x).map_smul_univ]; simp [PiLp.neg_apply]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hu.one_le_card; omega)
    rw [piLp_smul_sum_apply, PiLp.zero_apply]; simp_rw [mul_assoc, ← mul_sum]
    rw [← mul_inv_cancel_left₀ hN (∑ i : Fin N, iteratedFDeriv ℝ 2 f x (fun _ ↦ u i) * u i j),
      (design_avg_cmm_mul_coord_eq hu ht (iteratedFDeriv ℝ 2 f x) j).trans hint]; simp
  rw [hdecomp, hII_zero, add_zero, add_sub_cancel_left]
  refine (norm_design_avg_smul_le hu.one_le_card hu.norm_eq_one
    (C := (μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3) fun i ↦ ?_).trans_eq (by ring)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_iteratedFDeriv_line_le hx hfin (by norm_num) hp
    (hu.norm_eq_one i) (abs_le.mpr ⟨by linarith [(hξ_mem i).1], (hξ_mem i).2.le⟩)) (by positivity)

/-- Forward-difference bias bound for `3`-designs on `sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem rem_central_vs_forward_three_design_sublevel {d N t p : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f) (hp : 3 ≤ p)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 3 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ} (hx : x ∈ sublevelSet f x₀ Δ₀)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ p) : ‖forwardDesignOracle u f μ x - gradient f x‖ ≤
    ((d : ℝ) / 6) * μ ^ 2 * derivBound f x₀ Δ₀ μ 3 := by
  simpa [zero_add] using rem_central_vs_forward_three_design_of_region hf hp hu ht hμ
    (sublevelSet_subset_smoothRegion le_rfl hx) (by simpa [zero_add] using hfin)

/-- Forward-difference bias bound for `3`-designs on `smoothRegion f x₀ Δ₀ μ`. -/
theorem rem_central_vs_forward_three_design {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 3 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ} (hx : x ∈ smoothRegion f x₀ Δ₀ μ)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) p) :
    ‖forwardDesignOracle u f μ x - gradient f x‖ ≤
      ((d : ℝ) / 6) * μ ^ 2 * derivBound f x₀ Δ₀ (2 * μ) 3 := by
  simpa [show μ + μ = 2 * μ by ring] using rem_central_vs_forward_three_design_of_region hf hp hu ht
    hμ hx (by simpa [show μ + μ = 2 * μ by ring] using hfin)

/-- Forward-difference bias bound for `2`-designs: for `t ≥ 2` and `f` with
`L`-Lipschitz gradient, the forward-difference oracle bias satisfies
`\Vert \widehat{g}_{\mathrm{fwd}}(x) - \nabla f(x)\Vert \le \frac{d}{2}\mu L`. -/
theorem rem_central_vs_forward_two_design {d N t : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlip : TauCeti.HasLipschitzGrad L f (gradient f)) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖forwardDesignOracle u f μ x - gradient f x‖ ≤ ((d : ℝ) / 2) * μ * L := by
  rw [forwardDesignOracle_def]; refine (norm_design_avg_sub_grad_le hu ht
    (hlip.hasFDerivAt x).differentiableAt _ (C := μ * L / 2) fun i ↦ ?_).trans_eq (by ring)
  have hdesc := lipschitz_step_inner_le hlip x (u i) (hu.norm_eq_one i) μ
  rw [forwardDiff_def, show (f (x + μ • u i) - f x) / μ - ⟪gradient f x, u i⟫ =
      (f (x + μ • u i) - f x - μ * ⟪gradient f x, u i⟫) / μ by field_simp [hμ.ne'],
    abs_div, abs_of_pos hμ]
  exact (div_le_div_of_nonneg_right hdesc hμ.le).trans_eq (by field_simp [hμ.ne'])

/-- Corollary of `rem_central_vs_forward_two_design` under `IsSmoothObjective`. -/
theorem rem_central_vs_forward_two_design_of_isSmoothObjective {d N t p : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖forwardDesignOracle u f μ x - gradient f x‖ ≤ ((d : ℝ) / 2) * μ * L :=
  rem_central_vs_forward_two_design hf.hasLipschitzGrad hu ht hμ x

/-! ### 5. Higher-Order Radial-Stencil Oracle and Example 3 -/

/-- Symmetric node vector `\{\pm \mathrm{pos}_j\}_{j=0}^{m-1}` of length `2m`. -/
def symmNodes {m : ℕ} (pos : Fin m → ℝ) (r : Fin (2 * m)) : ℝ :=
  match (finSumFinEquiv (m := m) (n := m)).symm (Fin.cast (two_mul m) r) with
  | Sum.inl j => pos j | Sum.inr j => -pos j

/-- Definitional unfolding lemma for `symmNodes`. -/
theorem symmNodes_def {m : ℕ} (pos : Fin m → ℝ) (r : Fin (2 * m)) :
    symmNodes pos r = match (finSumFinEquiv (m := m) (n := m)).symm (Fin.cast (two_mul m) r)
      with | Sum.inl j => pos j | Sum.inr j => -pos j := by rfl

/-- Antisymmetric weight vector `\{\pm w_j\}_{j=0}^{m-1}` of length `2m`. -/
def antisymmWeights {m : ℕ} (w : Fin m → ℝ) (r : Fin (2 * m)) : ℝ :=
  match (finSumFinEquiv (m := m) (n := m)).symm (Fin.cast (two_mul m) r) with
  | Sum.inl j => w j | Sum.inr j => -w j

/-- Definitional unfolding lemma for `antisymmWeights`. -/
theorem antisymmWeights_def {m : ℕ} (w : Fin m → ℝ) (r : Fin (2 * m)) :
    antisymmWeights w r = match (finSumFinEquiv (m := m) (n := m)).symm (Fin.cast (two_mul m) r)
      with | Sum.inl j => w j | Sum.inr j => -w j := by rfl

private lemma sum_even_eq_zero_of_antisymm {R : ℕ} {ρ c : Fin R → ℝ} (inv : Equiv.Perm (Fin R))
    (hρ_neg : ∀ r : Fin R, ρ (inv r) = -ρ r) (hc_neg : ∀ r : Fin R, c (inv r) = -c r) {k : ℕ}
    (hk : Even k) : ∑ r : Fin R, c r * ρ r ^ k = 0 := by
  have hS : ∑ r : Fin R, c r * ρ r ^ k = -∑ r : Fin R, c r * ρ r ^ k := (Fintype.sum_equiv inv
    _ _ fun _ ↦ rfl).symm.trans (by simp [hc_neg, hρ_neg, hk.neg_pow, sum_neg_distrib])
  linarith

private lemma taylor_lagrange_line_any {d p : ℕ} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (x u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, f (x + t • u) =
      (∑ k ∈ range p, (t ^ k / (Nat.factorial k : ℝ)) * iteratedFDeriv ℝ k f x (fun _ ↦ u)) +
      (t ^ p / (Nat.factorial p : ℝ)) * iteratedFDeriv ℝ p f (x + (θ * t) • u) (fun _ ↦ u) := by
  by_cases ht : t = 0
  · subst ht; refine ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [zero_smul, add_zero, zero_pow (by omega : p ≠ 0), zero_div, zero_mul, add_zero,
      sum_eq_single (s := range p) 0 (fun k _ hk0 ↦ by simp [zero_pow hk0])
        (fun h ↦ False.elim (h (mem_range.mpr (by omega))))]; simp [iteratedFDeriv_zero_apply]
  · exact taylor_lagrange_line hp hf x u ht

/-- Higher-order radial-stencil bias bound on `smoothRegion f x₀ Δ₀ r`: for any spherical
`t`-design (`t ≥ 2`), `f ∈ C^p` (`p ≥ 2`), and involution-paired symmetric radial stencil
`(ρ, c)` satisfying the order conditions, the bias on `\mathcal{M}(x_0, \Delta_0, r)`
is bounded by `\frac{d}{p!} (\sum_r |c_r| |\rho_r|^p) \mu^{p-1}
M_p(x_0, \Delta_0, r + \mu\rho_{\max})`. -/
theorem thm_ho_bias_of_region {d N t R p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 2 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {ρ c : Fin R → ℝ} (inv : Equiv.Perm (Fin R))
    (hρ_neg : ∀ r : Fin R, ρ (inv r) = -ρ r) (hc_neg : ∀ r : Fin R, c (inv r) = -c r)
    (hord₁ : ∑ r : Fin R, c r * ρ r = 1) (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 →
      ∑ r : Fin R, c r * ρ r ^ k = 0) {μ ρ_max : ℝ} (hμ : 0 < μ)
    (hρ_bound : ∀ r : Fin R, |ρ r| ≤ ρ_max) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ regionR : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ regionR)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (regionR + μ * ρ_max) p) :
    ‖higherOrderOracle u ρ c f μ x - gradient f x‖ ≤ (((d : ℝ) / (Nat.factorial p : ℝ)) *
      ∑ r : Fin R, |c r| * |ρ r| ^ p) * μ ^ (p - 1) *
      derivBound f x₀ Δ₀ (regionR + μ * ρ_max) p := by
  have hp1 : 1 ≤ p := by omega
  have hf_diff := (hf.differentiable (by exact_mod_cast (by omega : p ≠ 0))) x
  choose θ hθ_mem hθ_eq using fun i r ↦ taylor_lagrange_line_any hp1 hf x (u i) (μ * ρ r)
  have hline (i : Fin N) : ∑ r : Fin R, c r * f (x + (μ * ρ r) • u i) = μ *
      (⟪gradient f x, u i⟫ + (μ ^ (p - 1) / (Nat.factorial p : ℝ)) * ∑ r : Fin R, c r * ρ r ^ p *
        iteratedFDeriv ℝ p f (x + (θ i r * (μ * ρ r)) • u i) (fun _ ↦ u i)) := by
    have hsum_r : ∑ r : Fin R, c r * f (x + (μ * ρ r) • u i) = (∑ k ∈ range p, ((μ ^ k /
        (Nat.factorial k : ℝ)) * iteratedFDeriv ℝ k f x (fun _ ↦ u i)) * (∑ r : Fin R, c r *
        ρ r ^ k)) + (μ ^ p / (Nat.factorial p : ℝ)) * ∑ r : Fin R, c r * ρ r ^ p *
        iteratedFDeriv ℝ p f (x + (θ i r * (μ * ρ r)) • u i) (fun _ ↦ u i) := by
      simp_rw [hθ_eq i, mul_add, mul_sum, sum_add_distrib]; congr 1
      · rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ (by rw [mul_pow]; ring)
      · exact sum_congr rfl fun _ _ ↦ (by rw [mul_pow]; ring)
    have hpoly_k : ∑ k ∈ range p, ((μ ^ k / (Nat.factorial k : ℝ)) * iteratedFDeriv ℝ k f x
        (fun _ ↦ u i)) * (∑ r : Fin R, c r * ρ r ^ k) = μ * ⟪gradient f x, u i⟫ := by
      rw [sum_eq_single (s := range p) 1 (fun k hk _ ↦ by
        rcases Nat.even_or_odd k with hk_even | ⟨q, rfl⟩
        · rw [sum_even_eq_zero_of_antisymm inv hρ_neg hc_neg hk_even, mul_zero]
        · rw [hord_odd _ ⟨q, rfl⟩ (by omega) (by have := mem_range.mp hk; omega), mul_zero])
        (fun h ↦ False.elim (h (mem_range.mpr hp))), iteratedFDeriv_one_apply,
        ← inner_gradient_eq_fderiv hf_diff (u i)]
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, hord₁, mul_one]
    rw [hsum_r, hpoly_k, show μ ^ p = μ * μ ^ (p - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ']]; ring
  have hho_eq : higherOrderOracle u ρ c f μ x - gradient f x = ((d : ℝ) / (N : ℝ)) • ∑ i :
      Fin N, ((μ ^ (p - 1) / (Nat.factorial p : ℝ)) * ∑ r : Fin R, c r * ρ r ^ p *
        iteratedFDeriv ℝ p f (x + (θ i r * (μ * ρ r)) • u i) (fun _ ↦ u i)) • u i := by
    have hinner (i : Fin N) : ∑ r : Fin R, (c r * f (x + (μ * ρ r) • u i)) • u i =
        μ • (⟪gradient f x, u i⟫ • u i + ((μ ^ (p - 1) / (Nat.factorial p : ℝ)) *
          ∑ r : Fin R, c r * ρ r ^ p * iteratedFDeriv ℝ p f (x + (θ i r * (μ * ρ r)) • u i)
            (fun _ ↦ u i)) • u i) := by rw [← sum_smul, hline, mul_smul, add_smul]
    rw [higherOrderOracle_def]; simp_rw [hinner]
    rw [← smul_sum, smul_smul, show ((d : ℝ) / ((N : ℝ) * μ)) * μ = (d : ℝ) / (N : ℝ) by
        field_simp [hμ.ne'],
      sum_add_distrib, smul_add, thm_exact_i hu ht hf_diff, add_sub_cancel_left]
  rw [hho_eq]; refine (norm_design_avg_smul_le hu.one_le_card hu.norm_eq_one (C := (μ ^ (p - 1) /
    (Nat.factorial p : ℝ)) * (∑ r : Fin R, |c r| * |ρ r| ^ p) *
    derivBound f x₀ Δ₀ (regionR + μ * ρ_max) p) fun i ↦ ?_).trans_eq (by ring)
  rw [abs_mul, abs_of_nonneg (by positivity), ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_sum fun r _ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have hs : |θ i r * (μ * ρ r)| ≤ μ * ρ_max := by
      rw [abs_mul, abs_mul, abs_of_pos (hθ_mem i r).1, abs_of_pos hμ]
      exact (mul_le_mul (hθ_mem i r).2.le (mul_le_mul_of_nonneg_left (hρ_bound r) hμ.le)
        (by positivity) zero_le_one).trans_eq (one_mul _)
    exact mul_le_mul_of_nonneg_left (abs_iteratedFDeriv_line_le hx hfin hp le_rfl
      (hu.norm_eq_one i) hs) (by positivity)).trans_eq (sum_mul _ _ _).symm))
    (by positivity)).trans_eq (by ring)

/-- Higher-order radial-stencil bias bound on `sublevelSet f x₀ Δ₀` (`regionR = 0`). -/
theorem thm_ho_bias_sublevel {d N t R p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 2 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {ρ c : Fin R → ℝ} (inv : Equiv.Perm (Fin R))
    (hρ_neg : ∀ r : Fin R, ρ (inv r) = -ρ r) (hc_neg : ∀ r : Fin R, c (inv r) = -c r)
    (hord₁ : ∑ r : Fin R, c r * ρ r = 1) (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 →
      ∑ r : Fin R, c r * ρ r ^ k = 0) {μ ρ_max : ℝ} (hμ : 0 < μ)
    (hρ_bound : ∀ r : Fin R, |ρ r| ≤ ρ_max) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ}
    (hx : x ∈ sublevelSet f x₀ Δ₀) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (μ * ρ_max) p) :
    ‖higherOrderOracle u ρ c f μ x - gradient f x‖ ≤ (((d : ℝ) / (Nat.factorial p : ℝ)) *
      ∑ r : Fin R, |c r| * |ρ r| ^ p) * μ ^ (p - 1) * derivBound f x₀ Δ₀ (μ * ρ_max) p := by
  simpa [zero_add] using thm_ho_bias_of_region hf hp hu ht inv hρ_neg hc_neg hord₁ hord_odd hμ
    hρ_bound (sublevelSet_subset_smoothRegion le_rfl hx) (by simpa [zero_add] using hfin)

/-- Higher-order radial-stencil bias bound on `smoothRegion f x₀ Δ₀ (μ * ρ_max)`. -/
theorem thm_ho_bias {d N t R p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f)
    (hp : 2 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    {ρ c : Fin R → ℝ} (inv : Equiv.Perm (Fin R)) (hρ_neg : ∀ r : Fin R, ρ (inv r) = -ρ r)
    (hc_neg : ∀ r : Fin R, c (inv r) = -c r) (hord₁ : ∑ r : Fin R, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R, c r * ρ r ^ k = 0)
    {μ ρ_max : ℝ} (hμ : 0 < μ) (hρ_bound : ∀ r : Fin R, |ρ r| ≤ ρ_max)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ} (hx : x ∈ smoothRegion f x₀ Δ₀ (μ * ρ_max))
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * (μ * ρ_max)) p) :
    ‖higherOrderOracle u ρ c f μ x - gradient f x‖ ≤ (((d : ℝ) / (Nat.factorial p : ℝ)) *
      ∑ r : Fin R, |c r| * |ρ r| ^ p) * μ ^ (p - 1) * derivBound f x₀ Δ₀ (2 * (μ * ρ_max)) p := by
  have h2 : μ * ρ_max + μ * ρ_max = 2 * (μ * ρ_max) := by ring
  simpa [h2] using thm_ho_bias_of_region hf hp hu ht inv hρ_neg hc_neg hord₁ hord_odd hμ hρ_bound hx
    (by simpa [h2] using hfin)

/-- Higher-order radial-stencil bias bound on `smoothRegion f x₀ Δ₀ regionR` for an injective
symmetric stencil `(ρ, c)` indexed by `Fin (2 * (p / 2))`, without pre-constructing an explicit
involution permutation. -/
theorem thm_ho_bias_of_injective {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 2 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {ρ c : Fin (2 * (p / 2)) → ℝ}
    (hinj : Function.Injective ρ) (hsymm : ∀ r, ∃ r', ρ r' = -ρ r)
    (hc_anti : ∀ r r', ρ r' = -ρ r → c r' = -c r) (hord₁ : ∑ r, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r, c r * ρ r ^ k = 0)
    {μ ρ_max : ℝ} (hμ : 0 < μ) (hρ_bound : ∀ r, |ρ r| ≤ ρ_max)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ regionR : ℝ} (hx : x ∈ smoothRegion f x₀ Δ₀ regionR)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (regionR + μ * ρ_max) p) :
    ‖higherOrderOracle u ρ c f μ x - gradient f x‖ ≤ (((d : ℝ) / (Nat.factorial p : ℝ)) *
      ∑ r, |c r| * |ρ r| ^ p) * μ ^ (p - 1) * derivBound f x₀ Δ₀ (regionR + μ * ρ_max) p := by
  let invFun : Fin (2 * (p / 2)) → Fin (2 * (p / 2)) := fun r ↦ Classical.choose (hsymm r)
  have hρ_neg : ∀ r, ρ (invFun r) = -ρ r := fun r ↦ Classical.choose_spec (hsymm r)
  have hinv : Function.Involutive invFun := fun r ↦
    hinj (by rw [hρ_neg, hρ_neg, neg_neg])
  let inv : Equiv.Perm (Fin (2 * (p / 2))) := Function.Involutive.toPerm invFun hinv
  have hρ_inv : ∀ r, ρ (inv r) = -ρ r := hρ_neg
  have hc_inv : ∀ r, c (inv r) = -c r := fun r ↦ hc_anti r (inv r) (hρ_inv r)
  exact thm_ho_bias_of_region hf hp hu ht inv hρ_inv hc_inv hord₁ hord_odd hμ hρ_bound hx hfin

/-- Higher-order radial-stencil bias bound on `sublevelSet f x₀ Δ₀` (`regionR = 0`) for an
injective symmetric stencil `(ρ, c)` indexed by `Fin (2 * (p / 2))`. -/
theorem thm_ho_bias_sublevel_of_injective {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 2 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {ρ c : Fin (2 * (p / 2)) → ℝ}
    (hinj : Function.Injective ρ) (hsymm : ∀ r, ∃ r', ρ r' = -ρ r)
    (hc_anti : ∀ r r', ρ r' = -ρ r → c r' = -c r) (hord₁ : ∑ r, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r, c r * ρ r ^ k = 0)
    {μ ρ_max : ℝ} (hμ : 0 < μ) (hρ_bound : ∀ r, |ρ r| ≤ ρ_max)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ} (hx : x ∈ sublevelSet f x₀ Δ₀)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (μ * ρ_max) p) :
    ‖higherOrderOracle u ρ c f μ x - gradient f x‖ ≤ (((d : ℝ) / (Nat.factorial p : ℝ)) *
      ∑ r, |c r| * |ρ r| ^ p) * μ ^ (p - 1) * derivBound f x₀ Δ₀ (μ * ρ_max) p := by
  let invFun : Fin (2 * (p / 2)) → Fin (2 * (p / 2)) := fun r ↦ Classical.choose (hsymm r)
  have hρ_neg : ∀ r, ρ (invFun r) = -ρ r := fun r ↦ Classical.choose_spec (hsymm r)
  have hinv : Function.Involutive invFun := fun r ↦
    hinj (by rw [hρ_neg, hρ_neg, neg_neg])
  let inv : Equiv.Perm (Fin (2 * (p / 2))) := Function.Involutive.toPerm invFun hinv
  have hρ_inv : ∀ r, ρ (inv r) = -ρ r := hρ_neg
  have hc_inv : ∀ r, c (inv r) = -c r := fun r ↦ hc_anti r (inv r) (hρ_inv r)
  exact thm_ho_bias_sublevel hf hp hu ht inv hρ_inv hc_inv hord₁ hord_odd hμ hρ_bound hx hfin

/-- Any solution `w` of the Vandermonde system induces a symmetric stencil
`(symmNodes pos, antisymmWeights w)` satisfying the radial order conditions. -/
theorem symmNodes_antisymmWeights_order_conditions {p : ℕ} (hp : 2 ≤ p) (pos w : Fin (p / 2) → ℝ)
    (hw : ∀ k : Fin (p / 2), 2 * ∑ j : Fin (p / 2), (w j * pos j) * (pos j ^ 2) ^ (k : ℕ) =
      if (k : ℕ) = 0 then 1 else 0) :
    (∑ r : Fin (2 * (p / 2)), antisymmWeights w r * symmNodes pos r = 1) ∧
    (∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 →
      ∑ r : Fin (2 * (p / 2)), antisymmWeights w r * symmNodes pos r ^ k = 0) := by
  let m := p / 2; have hm_pos : 0 < m := Nat.div_pos hp (by norm_num)
  have hsum_odd (q : ℕ) : ∑ r : Fin (2 * m), antisymmWeights w r * symmNodes pos r ^
      (2 * q + 1) = 2 * ∑ j : Fin m, (w j * pos j) * (pos j ^ 2) ^ q := by
    let equiv : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
    rw [Fintype.sum_equiv equiv _ (fun s ↦ Sum.elim (fun j ↦ w j * pos j ^ (2 * q + 1))
        (fun j ↦ (-w j) * (-pos j) ^ (2 * q + 1)) s) fun r ↦ by
      simp only [equiv, Equiv.trans_apply, finCongr_apply, antisymmWeights_def, symmNodes_def]
      cases (finSumFinEquiv (m := m) (n := m)).symm (Fin.cast (two_mul m) r) <;> rfl,
      Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]; simp only [Sum.elim_inl, Sum.elim_inr]
    exact sum_congr rfl fun j _ ↦ by rw [Odd.neg_pow ⟨q, rfl⟩]; ring
  refine ⟨?_, fun k ⟨q, hq⟩ hk3 hkp ↦ ?_⟩
  · have h0 := hsum_odd 0; simp only [mul_zero, zero_add, pow_one, pow_zero] at h0
    exact h0.trans ((hw ⟨0, hm_pos⟩).trans (by simp))
  · subst hq; rw [hsum_odd q]; exact (hw ⟨q, by omega⟩).trans (by simp [show q ≠ 0 by omega])

/-- Vandermonde existence and uniqueness of radial stencil weights: for `2 ≤ p`, `m = p / 2`,
and any distinct positive nodes `pos : Fin m → ℝ`, there exists a unique weight vector
`w : Fin m → ℝ` solving the Vandermonde system and inducing a stencil
`(symmNodes pos, antisymmWeights w)` satisfying the order conditions. -/
theorem thm_ho_exists_unique_weights {p : ℕ} (hp : 2 ≤ p) (pos : Fin (p / 2) → ℝ)
    (hpos : ∀ j : Fin (p / 2), 0 < pos j) (hinj : Function.Injective pos) :
    ∃! w : Fin (p / 2) → ℝ,
      (∀ k : Fin (p / 2), 2 * ∑ j : Fin (p / 2), (w j * pos j) * (pos j ^ 2) ^ (k : ℕ) =
          if (k : ℕ) = 0 then 1 else 0) ∧
      (∑ r : Fin (2 * (p / 2)), antisymmWeights w r * symmNodes pos r = 1) ∧
      (∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 →
        ∑ r : Fin (2 * (p / 2)), antisymmWeights w r * symmNodes pos r ^ k = 0) := by
  let m := p / 2
  have hinj_sq : Function.Injective (fun j : Fin m ↦ pos j ^ 2) := fun j₁ j₂ heq ↦
    hinj ((sq_eq_sq₀ (hpos j₁).le (hpos j₂).le).mp heq)
  let V : Matrix (Fin m) (Fin m) ℝ := (Matrix.vandermonde fun j : Fin m ↦ pos j ^ 2)ᵀ
  have hdet : V.det ≠ 0 := by simpa [V] using Matrix.det_vandermonde_ne_zero_iff.mpr hinj_sq
  let rhs : Fin m → ℝ := fun k ↦ if (k : ℕ) = 0 then (2⁻¹ : ℝ) else 0
  let w : Fin m → ℝ := fun j ↦ (V⁻¹ *ᵥ rhs) j / pos j
  have hw (k : Fin m) : 2 * ∑ j : Fin m, (w j * pos j) * (pos j ^ 2) ^ (k : ℕ) =
      if (k : ℕ) = 0 then 1 else 0 := by
    have hVa : V *ᵥ (V⁻¹ *ᵥ rhs) = rhs := by rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    have hV_mul : (V *ᵥ (V⁻¹ *ᵥ rhs)) k = ∑ j : Fin m, (w j * pos j) * (pos j ^ 2) ^ (k : ℕ) := by
      simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.vandermonde_apply, w]
      exact sum_congr rfl fun j _ ↦ by rw [div_mul_cancel₀ _ (hpos j).ne', mul_comm]
    rw [← hV_mul, congrFun hVa k]; dsimp only [rhs]; split_ifs <;> norm_num
  refine ⟨w, ⟨hw, symmNodes_antisymmWeights_order_conditions hp pos w hw⟩, fun w' hw' ↦ ?_⟩
  have hzero (k : Fin m) : ∑ j : Fin m, (w' j * pos j - w j * pos j) * (pos j ^ 2) ^ (k : ℕ) = 0 :=
    by simp_rw [sub_mul, sum_sub_distrib]; linarith [hw k, hw'.1 k]
  ext j; exact mul_right_cancel₀ (hpos j).ne'
    (sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj_sq hzero) j))

private def halfEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
  (finCongr (two_mul m)).trans finSumFinEquiv.symm

private def halfSwap (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  (halfEquiv m).trans ((Equiv.sumComm (Fin m) (Fin m)).trans (halfEquiv m).symm)

private lemma halfEquiv_halfSwap {m : ℕ} (r : Fin (2 * m)) :
    halfEquiv m (halfSwap m r) = Equiv.sumComm (Fin m) (Fin m) (halfEquiv m r) := by
  simp [halfSwap]

private lemma symmNodes_eq_elim {m : ℕ} (pos : Fin m → ℝ) (r : Fin (2 * m)) :
    symmNodes pos r = Sum.elim pos (fun j ↦ -pos j) (halfEquiv m r) := by
  rw [symmNodes_def]
  cases h : (finSumFinEquiv (m := m) (n := m)).symm (Fin.cast (two_mul m) r) <;>
    simp [halfEquiv, h]

private lemma antisymmWeights_eq_elim {m : ℕ} (w : Fin m → ℝ) (r : Fin (2 * m)) :
    antisymmWeights w r = Sum.elim w (fun j ↦ -w j) (halfEquiv m r) := by
  rw [antisymmWeights_def]
  cases h : (finSumFinEquiv (m := m) (n := m)).symm (Fin.cast (two_mul m) r) <;>
    simp [halfEquiv, h]

private lemma symmNodes_halfSwap {m : ℕ} (pos : Fin m → ℝ) (r : Fin (2 * m)) :
    symmNodes pos (halfSwap m r) = -symmNodes pos r := by
  rw [symmNodes_eq_elim, symmNodes_eq_elim, halfEquiv_halfSwap]
  cases halfEquiv m r <;> simp

private lemma antisymmWeights_halfSwap {m : ℕ} (w : Fin m → ℝ) (r : Fin (2 * m)) :
    antisymmWeights w (halfSwap m r) = -antisymmWeights w r := by
  rw [antisymmWeights_eq_elim, antisymmWeights_eq_elim, halfEquiv_halfSwap]
  cases halfEquiv m r <;> simp

private lemma halfSwap_eq_of_symmNodes_neg {m : ℕ} {pos : Fin m → ℝ}
    (hpos : ∀ j, 0 < pos j) (hinj : Function.Injective pos) {s s' : Fin (2 * m)}
    (h : symmNodes pos s' = -symmNodes pos s) : s' = halfSwap m s := by
  rw [symmNodes_eq_elim, symmNodes_eq_elim] at h
  apply (halfEquiv m).injective
  rw [halfEquiv_halfSwap]
  cases hs : halfEquiv m s with
  | inl j =>
    cases hs' : halfEquiv m s' with
    | inl j' =>
      simp only [hs, hs', Sum.elim_inl] at h
      linarith [hpos j, hpos j']
    | inr j' =>
      simp only [hs, hs', Sum.elim_inl, Sum.elim_inr, neg_inj] at h
      rw [hinj h, Equiv.sumComm_apply, Sum.swap_inl]
  | inr j =>
    cases hs' : halfEquiv m s' with
    | inl j' =>
      simp only [hs, hs', Sum.elim_inr, Sum.elim_inl, neg_neg] at h
      rw [hinj h, Equiv.sumComm_apply, Sum.swap_inr]
    | inr j' =>
      simp only [hs, hs', Sum.elim_inr] at h
      linarith [hpos j, hpos j']

private lemma sum_antisymmWeights_mul_symmNodes_pow_odd {m : ℕ} (pos w : Fin m → ℝ) (q : ℕ) :
    ∑ r : Fin (2 * m), antisymmWeights w r * symmNodes pos r ^ (2 * q + 1) =
      2 * ∑ j : Fin m, (w j * pos j) * (pos j ^ 2) ^ q := by
  rw [Fintype.sum_equiv (halfEquiv m) _ (fun s ↦ Sum.elim (fun j ↦ w j * pos j ^ (2 * q + 1))
      (fun j ↦ (-w j) * (-pos j) ^ (2 * q + 1)) s) fun r ↦ by
    rw [antisymmWeights_eq_elim, symmNodes_eq_elim]
    cases halfEquiv m r <;> rfl, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun j _ ↦ by rw [Odd.neg_pow ⟨q, rfl⟩]; ring

/-- Existence of symmetric radial stencils: for every `p ≥ 2`, there exist nonzero nodes
`ρ : Fin (2 * (p / 2)) → ℝ`, weights `c : Fin (2 * (p / 2)) → ℝ`, and a pairing permutation `inv`
such that `ρ` and `c` are antisymmetric under `inv` and satisfy the radial order conditions. -/
theorem thm_ho_exists_stencil {p : ℕ} (hp : 2 ≤ p) :
    ∃ (ρ c : Fin (2 * (p / 2)) → ℝ) (inv : Equiv.Perm (Fin (2 * (p / 2)))),
      (∀ r, ρ r ≠ 0) ∧
      (∀ r, ρ (inv r) = -ρ r) ∧
      (∀ r, c (inv r) = -c r) ∧
      (∑ r, c r * ρ r = 1) ∧
      (∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r, c r * ρ r ^ k = 0) := by
  let pos : Fin (p / 2) → ℝ := fun j ↦ (j : ℝ) + 1
  have hpos : ∀ j : Fin (p / 2), 0 < pos j := fun j ↦ by positivity
  have hinj : Function.Injective pos := fun j₁ j₂ h ↦
    Fin.ext (Nat.cast_injective (add_right_cancel h))
  obtain ⟨w, ⟨_, hord₁, hord_odd⟩, _⟩ := thm_ho_exists_unique_weights hp pos hpos hinj
  refine ⟨symmNodes pos, antisymmWeights w, halfSwap (p / 2), fun r ↦ ?_,
    symmNodes_halfSwap pos, antisymmWeights_halfSwap w, hord₁, hord_odd⟩
  rw [symmNodes_eq_elim]
  cases halfEquiv (p / 2) r with
  | inl j => exact (hpos j).ne'
  | inr j => exact neg_ne_zero.mpr (hpos j).ne'

/-- Existence and uniqueness of antisymmetric radial stencil weights for any fixed symmetric
injective nonzero node vector `ρ : Fin (2 * (p / 2)) → ℝ` (`p ≥ 2`). -/
theorem thm_ho_exists_unique_antisymm_weights {p : ℕ} (hp : 2 ≤ p)
    {ρ : Fin (2 * (p / 2)) → ℝ} (hinj : Function.Injective ρ)
    (hne : ∀ r, ρ r ≠ 0) (hsymm : ∀ r, ∃ r', ρ r' = -ρ r) :
    ∃! c : Fin (2 * (p / 2)) → ℝ,
      (∀ r r', ρ r' = -ρ r → c r' = -c r) ∧
      (∑ r, c r * ρ r = 1) ∧
      (∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r, c r * ρ r ^ k = 0) := by
  let m := p / 2
  choose negMap hnegMap using hsymm
  let posSet : Finset (Fin (2 * m)) := Finset.univ.filter fun r ↦ 0 < ρ r
  let negSet : Finset (Fin (2 * m)) := Finset.univ.filter fun r ↦ ρ r < 0
  have hdisj : Disjoint posSet negSet := Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ by linarith
  have hunion : posSet ∪ negSet = Finset.univ := by
    ext r
    simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy (ρ r) 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact False.elim (hne r heq)
    · exact Or.inl hgt
  have hcard_eq : posSet.card = negSet.card := by
    refine Finset.card_bij (fun r _ ↦ negMap r)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun r₁ _ r₂ _ h ↦ hinj (neg_inj.mp (by rw [← hnegMap r₁, ← hnegMap r₂, h])))
      (fun r' hr' ↦ ⟨negMap r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        hinj (by rw [hnegMap, hnegMap, neg_neg])⟩)
    · rw [hnegMap]; linarith [(Finset.mem_filter.mp hr).2]
    · rw [hnegMap]; linarith [(Finset.mem_filter.mp hr').2]
  have hpos_card : posSet.card = m := by
    have hsum : posSet.card + negSet.card = 2 * m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let ePos : posSet ≃ Fin m := posSet.equivFinOfCardEq hpos_card
  let pos : Fin m → ℝ := fun j ↦ ρ (ePos.symm j).1
  have hpos : ∀ j : Fin m, 0 < pos j := fun j ↦ (Finset.mem_filter.mp (ePos.symm j).2).2
  have hinj_pos : Function.Injective pos := fun j₁ j₂ h ↦
    ePos.symm.injective (Subtype.ext (hinj h))
  let toFin : Fin m ⊕ Fin m → Fin (2 * m) :=
    Sum.elim (fun j ↦ (ePos.symm j).1) (fun j ↦ negMap (ePos.symm j).1)
  have htoFin_inj : Function.Injective toFin := by
    rintro (j₁ | j₁) (j₂ | j₂) h
    · exact congrArg Sum.inl (ePos.symm.injective (Subtype.ext h))
    · exfalso
      have h1 : 0 < ρ (ePos.symm j₁).1 := hpos j₁
      have h2 : 0 < ρ (ePos.symm j₂).1 := hpos j₂
      have hρ : ρ (ePos.symm j₁).1 = ρ (negMap (ePos.symm j₂).1) := congrArg ρ h
      rw [hnegMap] at hρ
      linarith
    · exfalso
      have h1 : 0 < ρ (ePos.symm j₁).1 := hpos j₁
      have h2 : 0 < ρ (ePos.symm j₂).1 := hpos j₂
      have hρ : ρ (negMap (ePos.symm j₁).1) = ρ (ePos.symm j₂).1 := congrArg ρ h
      rw [hnegMap] at hρ
      linarith
    · have hρ : ρ (negMap (ePos.symm j₁).1) = ρ (negMap (ePos.symm j₂).1) := congrArg ρ h
      rw [hnegMap, hnegMap, neg_inj] at hρ
      exact congrArg Sum.inr (ePos.symm.injective (Subtype.ext (hinj hρ)))
  have htoFin_bij : Function.Bijective toFin :=
    (Fintype.bijective_iff_injective_and_card toFin).mpr
      ⟨htoFin_inj, by simp [Fintype.card_sum, two_mul]⟩
  let π : Equiv.Perm (Fin (2 * m)) := (halfEquiv m).trans (Equiv.ofBijective toFin htoFin_bij)
  have hρ_π (s : Fin (2 * m)) : ρ (π s) = symmNodes pos s := by
    rw [symmNodes_eq_elim]
    simp only [π, Equiv.trans_apply, Equiv.ofBijective_apply]
    cases halfEquiv m s with
    | inl j => rfl
    | inr j => simp [toFin, hnegMap, pos]
  obtain ⟨w, ⟨_, hord₁, hord_odd⟩, hw_uniq⟩ := thm_ho_exists_unique_weights hp pos hpos hinj_pos
  let c : Fin (2 * m) → ℝ := fun r ↦ antisymmWeights w (π.symm r)
  refine ⟨c, ⟨fun r r' hrr' ↦ ?_, ?_, fun k hk hk3 hkp ↦ ?_⟩, fun c' ⟨hc'_anti, hc'_1,
    hc'_odd⟩ ↦ ?_⟩
  · have hsymm_s : symmNodes pos (π.symm r') = -symmNodes pos (π.symm r) := by
      rw [← hρ_π, ← hρ_π, π.apply_symm_apply, π.apply_symm_apply, hrr']
    rw [show c r' = antisymmWeights w (π.symm r') from rfl,
      halfSwap_eq_of_symmNodes_neg hpos hinj_pos hsymm_s, antisymmWeights_halfSwap]
  · rw [← Fintype.sum_equiv π (fun s ↦ antisymmWeights w s * symmNodes pos s) (fun r ↦ c r * ρ r)
      fun s ↦ by simp [c, hρ_π]]
    exact hord₁
  · rw [← Fintype.sum_equiv π (fun s ↦ antisymmWeights w s * symmNodes pos s ^ k)
      (fun r ↦ c r * ρ r ^ k) fun s ↦ by simp [c, hρ_π]]
    exact hord_odd k hk hk3 hkp
  · let w' : Fin m → ℝ := fun j ↦ c' (π ((halfEquiv m).symm (Sum.inl j)))
    have hc'_eq (s : Fin (2 * m)) : c' (π s) = antisymmWeights w' s := by
      rw [antisymmWeights_eq_elim]
      cases hs : halfEquiv m s with
      | inl j =>
        have hs_eq : s = (halfEquiv m).symm (Sum.inl j) :=
          (halfEquiv m).injective (by simpa using hs)
        simp [w', hs_eq]
      | inr j =>
        let s₀ : Fin (2 * m) := (halfEquiv m).symm (Sum.inl j)
        have hswap_eq : halfSwap m s₀ = s := (halfEquiv m).injective (by
          rw [halfEquiv_halfSwap, Equiv.apply_symm_apply, Equiv.sumComm_apply, Sum.swap_inl, hs])
        have hρ_neg : ρ (π s) = -ρ (π s₀) := by
          rw [hρ_π, hρ_π, ← hswap_eq, symmNodes_halfSwap]
        simpa [w', s₀] using hc'_anti (π s₀) (π s) hρ_neg
    have hw'_1 : ∑ s : Fin (2 * m), antisymmWeights w' s * symmNodes pos s = 1 := by
      rw [Fintype.sum_equiv π _ (fun r ↦ c' r * ρ r) fun s ↦ by rw [hc'_eq s, hρ_π s]]
      exact hc'_1
    have hw'_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 →
        ∑ s : Fin (2 * m), antisymmWeights w' s * symmNodes pos s ^ k = 0 := by
      intro k hk hk3 hkp
      rw [Fintype.sum_equiv π _ (fun r ↦ c' r * ρ r ^ k) fun s ↦ by rw [hc'_eq s, hρ_π s]]
      exact hc'_odd k hk hk3 hkp
    have hw'_vand : ∀ k : Fin m,
        2 * ∑ j : Fin m, (w' j * pos j) * (pos j ^ 2) ^ (k : ℕ) =
          if (k : ℕ) = 0 then 1 else 0 := by
      intro k
      rw [← sum_antisymmWeights_mul_symmNodes_pow_odd pos w' (k : ℕ)]
      split_ifs with hk0
      · simpa [hk0] using hw'_1
      · have hk_lt : (k : ℕ) < p / 2 := k.isLt
        exact hw'_odd (2 * (k : ℕ) + 1) ⟨k, rfl⟩ (by omega) (by omega)
    have hw'_eq : w' = w := hw_uniq w' ⟨hw'_vand, hw'_1, hw'_odd⟩
    ext r
    have hr := hc'_eq (π.symm r)
    rw [π.apply_symm_apply, hw'_eq] at hr
    exact hr

/-- Order-condition verification for the explicit 4-node stencil `\rho = ![1, -1, 2, -2]`,
`c = ![2/3, -2/3, -1/12, 1/12]` at order `p = 5`. -/
theorem example3_stencil_order_conditions :
    let ρ : Fin 4 → ℝ := ![1, -1, 2, -2]; let c : Fin 4 → ℝ := ![2 / 3, -2 / 3, -1 / 12, 1 / 12]
    (∑ r : Fin 4, c r * ρ r = 1) ∧
    (∀ k : ℕ, Odd k → 3 ≤ k → k ≤ 4 → ∑ r : Fin 4, c r * ρ r ^ k = 0) := by
  intro ρ c; refine ⟨by simp [ρ, c, Fin.sum_univ_four]; norm_num, fun k ⟨q, hq⟩ hk3 hk4 ↦ ?_⟩
  have hk3_eq : k = 3 := (by omega); subst hk3_eq; simp [ρ, c, Fin.sum_univ_four]; norm_num

/-- Fifth-order bias bound on `smoothRegion f x₀ Δ₀ r`: with the 4-node stencil
`\rho = ![1, -1, 2, -2]` and `c = ![2/3, -2/3, -1/12, 1/12]`, the higher-order oracle achieves
`O(\mu^4)` bias `\frac{d}{18}\mu^4 M_5(x_0, \Delta_0, r + 2\mu)`. -/
theorem example3_stencil_bias_of_region {d N t : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 5 f) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u)
    (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + 2 * μ) 5) :
    let ρ : Fin 4 → ℝ := ![1, -1, 2, -2]; let c : Fin 4 → ℝ := ![2 / 3, -2 / 3, -1 / 12, 1 / 12]
    ‖higherOrderOracle u ρ c f μ x - gradient f x‖ ≤
      ((d : ℝ) / 18) * μ ^ 4 * derivBound f x₀ Δ₀ (r + 2 * μ) 5 := by
  intro ρ c; let inv : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3
  have hρ_neg : ∀ k : Fin 4, ρ (inv k) = -ρ k := fun k ↦ by
    fin_cases k <;> simp [ρ, inv, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hc_neg : ∀ k : Fin 4, c (inv k) = -c k := fun k ↦ by
    fin_cases k <;> simp [c, inv, Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;> norm_num
  have hord := example3_stencil_order_conditions; have hμ2 : μ * 2 = 2 * μ := mul_comm μ 2
  have hmain := thm_ho_bias_of_region (ρ_max := 2) hf (by norm_num) hu ht inv hρ_neg hc_neg
    hord.1 hord.2 hμ (fun k ↦ by fin_cases k <;> norm_num [ρ]) hx (by simpa [hμ2] using hfin)
  rw [show (((d : ℝ) / (Nat.factorial 5 : ℝ)) * ∑ k : Fin 4, |c k| * |ρ k| ^ 5) = (d : ℝ) / 18
    by simp only [Fin.sum_univ_four, c, ρ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num [Nat.factorial]; ring, hμ2] at hmain
  simpa using hmain

/-- Fifth-order bias bound for the 4-node stencil on `sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem example3_stencil_bias_sublevel {d N t : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 5 f) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u)
    (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ}
    (hx : x ∈ sublevelSet f x₀ Δ₀) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) 5) :
    let ρ : Fin 4 → ℝ := ![1, -1, 2, -2]; let c : Fin 4 → ℝ := ![2 / 3, -2 / 3, -1 / 12, 1 / 12]
    ‖higherOrderOracle u ρ c f μ x - gradient f x‖ ≤
      ((d : ℝ) / 18) * μ ^ 4 * derivBound f x₀ Δ₀ (2 * μ) 5 := by
  simpa [zero_add] using example3_stencil_bias_of_region hf hu ht hμ
    (sublevelSet_subset_smoothRegion le_rfl hx) (by simpa [zero_add] using hfin)

/-- Fifth-order bias bound for the 4-node stencil on `\mathcal{M}(x_0, \Delta_0, 2\mu)`:
`\Vert \widehat{g}^{(5)}(x) - \nabla f(x)\Vert \le \frac{d}{18}\mu^4 M_5(x_0, \Delta_0, 4\mu)`. -/
theorem example3_stencil_bias {d N t : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 5 f) {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u)
    (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ (2 * μ)) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (4 * μ) 5) :
    let ρ : Fin 4 → ℝ := ![1, -1, 2, -2]; let c : Fin 4 → ℝ := ![2 / 3, -2 / 3, -1 / 12, 1 / 12]
    ‖higherOrderOracle u ρ c f μ x - gradient f x‖ ≤
      ((d : ℝ) / 18) * μ ^ 4 * derivBound f x₀ Δ₀ (4 * μ) 5 := by
  simpa [show 2 * μ + 2 * μ = 4 * μ by ring] using example3_stencil_bias_of_region hf hu ht hμ hx
    (by simpa [show 2 * μ + 2 * μ = 4 * μ by ring] using hfin)

end Papers.arxiv_2610_24373
end
