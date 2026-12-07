module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15328.NetworkWitnesses
public import Papers.arxiv_2602_15328.ResistanceMetric

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Strict Positive Definiteness of Resistance Kernels and Geodesic Counterexample

Contrasts the resistance and geodesic metrics on finite connected planar linear networks:

1. **Strict positive definiteness of non-constant completely monotone resistance kernels:** for
   `t > 0`, `(s, t) ↦ exp(-t * d_R(s, t))` is strictly positive definite (`Matrix.PosDef`) on
   `L.Point`, whence `(s, t) ↦ φ(d_R(s, t))` (and every distinct-point submatrix) is strictly
   positive definite for every non-constant completely monotone `φ` on `[0, ∞)`.
2. **Three-path geodesic exponential counterexample on `thetaNetwork`:** `geodesicDist` fails
   `TauCeti.IsConditionallyNegDef` on five points of `thetaNetwork`, so
   `(s, t) ↦ exp(-c * d_G(s, t))` fails positive semidefiniteness for some `c > 0`.

## Main declarations

* `LinearNetwork.posDef_exp_neg_mul_resistanceMetric`,
  `LinearNetwork.posDef_exp_neg_mul_resistanceMetric_submatrix`,
  `LinearNetwork.posDef_comp_resistanceMetric_of_nonconstant`,
  `LinearNetwork.posDef_comp_resistanceMetric_submatrix_of_nonconstant`.
* `LinearNetwork.dist_le_walkLen`, `LinearNetwork.dist_le_geodesicVertexDist`,
  `LinearNetwork.geodesicVertexDist_of_adj`.
* `LinearNetwork.thetaPtVL`, `LinearNetwork.thetaPtVR`, `LinearNetwork.thetaPtMid`,
  `LinearNetwork.thetaPtVT`, `LinearNetwork.thetaPtVB`, `LinearNetwork.thetaCounterexamplePts`,
  `LinearNetwork.thetaCounterexampleWeights`.
* `LinearNetwork.thetaNetwork_geodesicDist_quadraticForm_eq`,
  `LinearNetwork.thetaNetwork_geodesicDist_quadraticForm_pos`,
  `LinearNetwork.not_isConditionallyNegDef_thetaNetwork_geodesicDist`,
  `LinearNetwork.exists_pos_not_posSemidef_exp_thetaNetwork_geodesicDist_fin5`,
  `LinearNetwork.exists_pos_not_posSemidef_exp_thetaNetwork_geodesicDist`,
  `LinearNetwork.exists_cm_posDef_resistance_not_posSemidef_geodesic`.

## Source correspondence

Section 2 (`\label{sec:preliminaries}`, lines 288–291) of Alfredo Alegría,
*Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2602_15328

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace LinearNetwork

namespace LinearNetwork

/-! ### 1. Strict Positive Definiteness of Non-Constant Completely Monotone Resistance Kernels -/

private lemma integral_cos_sub_eq_exp_neg_mul_resistanceMetric_vertex (L : LinearNetwork)
    (vStar a b : L.vertices) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : EuclideanSpace ℝ L.vertices,
      Real.cos (Real.sqrt (2 * t) * x a - Real.sqrt (2 * t) * x b)
        ∂multivariateGaussian 0 (L.modifiedLaplacianInv vStar) =
      Real.exp (-(t * L.resistanceMetric (L.vertex a) (L.vertex b))) := by
  set S := L.modifiedLaplacianInv vStar
  set P : Measure (EuclideanSpace ℝ L.vertices) := multivariateGaussian 0 S
  set u := Real.sqrt (2 * t)
  let d : L.vertices → ℝ := L.interpWeight (L.vertex a) - L.interpWeight (L.vertex b)
  let z : EuclideanSpace ℝ L.vertices := WithLp.toLp 2 (u • d)
  have hd_sum : ∑ w : L.vertices, d w = 0 := by
    simp_rw [d, Pi.sub_apply]
    rw [Finset.sum_sub_distrib, L.sum_interpWeight, L.sum_interpWeight, sub_self]
  have hd_res : d ⬝ᵥ S.mulVec d = L.resistanceMetric (L.vertex a) (L.vertex b) := by
    rw [L.dotProduct_modifiedLaplacianInv_mulVec_of_sum_eq_zero vStar hd_sum, L.resistanceMetric_eq]
    simp [d]
  have hquad : z.ofLp ⬝ᵥ S *ᵥ z.ofLp = 2 * (t * L.resistanceMetric (L.vertex a) (L.vertex b)) := by
    change (u • d) ⬝ᵥ S *ᵥ (u • d) = _
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, Real.sq_sqrt (mul_nonneg zero_le_two ht), hd_res, mul_assoc]
  have hinner : ∀ x : EuclideanSpace ℝ L.vertices, ⟪x, z⟫ = u * x a - u * x b := fun x ↦ by
    rw [PiLp.inner_apply]
    have hterm : ∀ w : L.vertices, ⟪x.ofLp w, z.ofLp w⟫ =
        (if w = a then u * x w else 0) - (if w = b then u * x w else 0) := fun w ↦ by
      simp only [RCLike.inner_apply, conj_trivial, z, d, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, L.interpWeight_vertex, Pi.single_apply]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]; simp
  have hint : Integrable (fun x : EuclideanSpace ℝ L.vertices ↦
      Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)) P :=
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hcf1 : (charFun P z).re = ∫ x, Real.cos (u * x a - u * x b) ∂P := by
    rw [MeasureTheory.charFun_apply, ← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [RCLike.re_eq_complex_re, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, hinner x]
  have hcf2 : (charFun P z).re =
      Real.exp (-(t * L.resistanceMetric (L.vertex a) (L.vertex b))) := by
    rw [ProbabilityTheory.charFun_multivariateGaussian
      (L.posDef_modifiedLaplacianInv vStar).posSemidef z, inner_zero_right, Complex.ofReal_zero,
      zero_mul, zero_sub, hquad]
    have hexp : -(((2 * (t * L.resistanceMetric (L.vertex a) (L.vertex b)) : ℝ) : ℂ) / 2) =
        ((-(t * L.resistanceMetric (L.vertex a) (L.vertex b)) : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, Complex.exp_ofReal_re]
  exact hcf1.symm.trans hcf2

private lemma posDef_exp_neg_mul_resistanceMetric_finite (L : LinearNetwork) {t : ℝ} (ht : 0 < t)
    {ι : Type*} [Finite ι] {s : ι → L.Point} (hs : Function.Injective s) :
    (Matrix.of fun i j : ι ↦ Real.exp (-(t * L.resistanceMetric (s i) (s j)))).PosDef := by
  classical
  cases nonempty_fintype ι
  set M : Matrix ι ι ℝ := Matrix.of fun i j : ι ↦ Real.exp (-(t * L.resistanceMetric (s i) (s j)))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; simp [M, L.resistanceMetric_symm (s j) (s i)]) fun c hc ↦ ?_
  obtain ⟨L', _, _, hS_mem, _, hres⟩ := L.exists_subdivision_finset (Finset.univ.image s)
  let v : ι → L'.vertices := fun i ↦
    ⟨(s i).1, hS_mem (s i) (Finset.mem_image_of_mem s (Finset.mem_univ i))⟩
  have hv : Function.Injective v := fun i j hij ↦
    hs (Subtype.ext (congrArg (fun z : L'.vertices ↦ z.1) hij))
  let vStar : L'.vertices := L'.connected.nonempty.some
  set S := L'.modifiedLaplacianInv vStar
  have hS : S.PosDef := L'.posDef_modifiedLaplacianInv vStar
  set P : Measure (EuclideanSpace ℝ L'.vertices) := multivariateGaussian 0 S
  set u := Real.sqrt (2 * t)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hterm_int : ∀ i j : ι, Integrable (fun x : EuclideanSpace ℝ L'.vertices ↦
      c i * c j * Real.cos (u * x (v i) - u * x (v j))) P := fun i j ↦
    (integrable_const (|c i * c j|)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  let F : EuclideanSpace ℝ L'.vertices → ℝ := fun x ↦
    (∑ i : ι, c i * Real.cos (u * x (v i))) ^ 2 + (∑ i : ι, c i * Real.sin (u * x (v i))) ^ 2
  have hF_eq : ∀ x : EuclideanSpace ℝ L'.vertices,
      (∑ i : ι, ∑ j : ι, c i * c j * Real.cos (u * x (v i) - u * x (v j))) = F x := fun x ↦ by
    dsimp only [F]; simp_rw [Real.cos_sub, mul_add, Finset.sum_add_distrib, sq, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
      rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hF_nonneg : 0 ≤ F := fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hF_int : Integrable F P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j).congr (ae_of_all _ hF_eq)
  have hquad_eq : star c ⬝ᵥ M *ᵥ c = ∫ x, F x ∂P := by
    simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, star_trivial, Finset.mul_sum]
    have hexp_term : ∀ i j : ι, c i * (Real.exp (-(t * L.resistanceMetric (s i) (s j))) * c j) =
        ∫ x, c i * c j * Real.cos (u * x (v i) - u * x (v j)) ∂P := fun i j ↦ by
      have hd_ij : L.resistanceMetric (s i) (s j) =
          L'.resistanceMetric (L'.vertex (v i)) (L'.vertex (v j)) := (hres (s i) (s j)).symm
      rw [hd_ij, mul_comm (Real.exp _), ← mul_assoc,
        ← integral_cos_sub_eq_exp_neg_mul_resistanceMetric_vertex L' vStar (v i) (v j) ht.le,
        ← integral_const_mul]
    simp_rw [hexp_term, ← integral_finsetSum Finset.univ fun j _ ↦ hterm_int _ j]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    exact integral_congr_ae (ae_of_all _ hF_eq)
  rw [hquad_eq]
  rcases eq_or_lt_of_le (integral_nonneg hF_nonneg) with hzero | hpos
  · exfalso
    have hae_wd : ∀ᵐ x ∂volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S),
        F x = 0 := by
      rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
      exact (MeasureTheory.integral_eq_zero_iff_of_nonneg hF_nonneg hF_int).mp hzero.symm
    rw [MeasureTheory.ae_withDensity_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)] at hae_wd
    have hF_zero : F = 0 := ((by fun_prop : Continuous F).ae_eq_iff_eq volume continuous_zero).mp
      (by filter_upwards [hae_wd] with x hx
          exact hx (TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos 0 x).ne')
    obtain ⟨k, hck⟩ := Function.ne_iff.mp hc
    let x₀ : EuclideanSpace ℝ L'.vertices := WithLp.toLp 2 (Pi.single (v k) (Real.pi / (2 * u)))
    have hsin_sum : ∑ i : ι, c i * Real.sin (u * x₀ (v i)) = c k := by
      rw [Finset.sum_eq_single k]
      · have hval : u * x₀ (v k) = Real.pi / 2 := by
          simp only [x₀, Pi.single_eq_same]; field_simp [hu_pos.ne']
        rw [hval, Real.sin_pi_div_two, mul_one]
      · intro i _ hik; simp [x₀, Pi.single_eq_of_ne (hv.ne hik)]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hFx₀ : F x₀ = 0 := congrFun hF_zero x₀
    dsimp only [F] at hFx₀; rw [hsin_sum] at hFx₀
    exact hck (sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg (∑ i : ι, c i * Real.cos (u * x₀ (v i)))]) (sq_nonneg _)))
  · exact hpos

/-- **Strict positive definiteness of the exponential resistance kernel on `L.Point`:** for any
`t > 0`, the kernel `(s, s') ↦ exp(-t * L.resistanceMetric s s')` is strictly positive definite. -/
theorem posDef_exp_neg_mul_resistanceMetric (L : LinearNetwork) {t : ℝ} (ht : 0 < t) :
    Matrix.PosDef (fun s s' : L.Point ↦ Real.exp (-(t * L.resistanceMetric s s'))) := by
  refine ⟨(L.isConditionallyNegDef_resistanceMetric.posSemidef_real_exp_of_nonneg ht.le).1,
    fun x hx ↦ ?_⟩
  let c : x.support → ℝ := fun i ↦ x i.1
  have hc : c ≠ 0 := by
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hx
    exact fun h0 ↦ (Finsupp.mem_support_iff.mp hp) (congrFun h0 ⟨p, hp⟩)
  have hpos := (posDef_exp_neg_mul_resistanceMetric_finite L ht
    (s := (Subtype.val : x.support → L.Point)) Subtype.val_injective).dotProduct_mulVec_pos hc
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum, c] at hpos
  have hsum_eq : (x.sum fun a xa ↦ x.sum fun b xb ↦
        star xa * Real.exp (-(t * L.resistanceMetric a b)) * xb) =
      ∑ p : x.support, ∑ q : x.support, x p.1 *
        (Real.exp (-(t * L.resistanceMetric p.1 q.1)) * x q.1) := by
    rw [Finsupp.sum, ← Finset.sum_attach]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [star_trivial]; ring
  exact hsum_eq.symm ▸ hpos

/-- **Finite-submatrix form of `posDef_exp_neg_mul_resistanceMetric`:** for `t > 0` and injective
`s : ι → L.Point`, `(i, j) ↦ exp(-t * L.resistanceMetric (s i) (s j))` is strictly PD. -/
theorem posDef_exp_neg_mul_resistanceMetric_submatrix (L : LinearNetwork) {t : ℝ} (ht : 0 < t)
    {ι : Type*} {s : ι → L.Point} (hs : Function.Injective s) :
    (Matrix.of fun i j : ι ↦ Real.exp (-(t * L.resistanceMetric (s i) (s j)))).PosDef :=
  (L.posDef_exp_neg_mul_resistanceMetric ht).submatrix hs

private lemma bernsteinMeasure_Ioi_zero_ne_zero {φ : ℝ → ℝ}
    (hφ : TauCeti.IsContinuousCompletelyMonotoneOnIoi φ) (hnc : ∃ x ≥ 0, φ x ≠ φ 0) :
    TauCeti.bernsteinMeasure φ (Set.Ioi 0) ≠ 0 := by
  intro hnull; obtain ⟨x, hx, hne⟩ := hnc; apply hne
  have hae_zero : ∀ᵐ p : ℝ≥0 ∂TauCeti.bernsteinMeasure φ, p = 0 := by
    rw [ae_iff, show {p : ℝ≥0 | ¬ p = 0} = Set.Ioi 0 by ext p; simp [pos_iff_ne_zero]]; exact hnull
  rw [← TauCeti.laplaceTransform_bernsteinMeasure hφ hx,
    ← TauCeti.laplaceTransform_bernsteinMeasure hφ le_rfl,
    TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply]
  exact integral_congr_ae (by filter_upwards [hae_zero] with p hp; simp [hp])

/-- **Strict positive definiteness of non-constant completely monotone resistance kernels**
(Anderes–Møller–Rasmussen 2020): for any completely monotone `φ : ℝ → ℝ` on `[0, ∞)` with
`∃ x ≥ 0, φ x ≠ φ 0`, `(s, t) ↦ φ (L.resistanceMetric s t)` is strictly PD on `L.Point`. -/
theorem posDef_comp_resistanceMetric_of_nonconstant (L : LinearNetwork) {φ : ℝ → ℝ}
    (hφ : TauCeti.IsContinuousCompletelyMonotoneOnIoi φ) (hnc : ∃ x ≥ 0, φ x ≠ φ 0) :
    Matrix.PosDef (fun s t : L.Point ↦ φ (L.resistanceMetric s t)) := by
  refine ⟨(L.posSemidef_comp_resistanceMetric hφ).isHermitian, fun x hx ↦ ?_⟩
  set μ : Measure ℝ≥0 := TauCeti.bernsteinMeasure φ
  have : IsFiniteMeasure μ := (TauCeti.representsLaplace_bernsteinMeasure hφ).isFiniteMeasure
  have hμ_pos : μ (Set.Ioi 0) ≠ 0 := bernsteinMeasure_Ioi_zero_ne_zero hφ hnc
  have hexp_int : ∀ a b : L.Point, Integrable
      (fun p : ℝ≥0 ↦ star (x a) * Real.exp (-((p : ℝ) * L.resistanceMetric a b)) * x b) μ :=
    fun a b ↦ (integrable_const (|star (x a) * x b|)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, mul_right_comm, abs_mul, Real.abs_exp]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg p.coe_nonneg (L.resistanceMetric_nonneg a b)))))
  let Q : ℝ≥0 → ℝ := fun p ↦
    x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * Real.exp (-((p : ℝ) * L.resistanceMetric a b)) * xb
  have hQ_int : Integrable Q μ :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hexp_int a b
  have hQ_nonneg : 0 ≤ Q := fun p ↦
    (L.isConditionallyNegDef_resistanceMetric.posSemidef_real_exp_of_nonneg p.coe_nonneg).2 x
  have hQ_pos : ∀ p ∈ Set.Ioi (0 : ℝ≥0), 0 < Q p := fun p hp ↦
    (L.posDef_exp_neg_mul_resistanceMetric (NNReal.coe_pos.mpr hp)).2 hx
  have hquad_eq : (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * φ (L.resistanceMetric a b) * xb) =
      ∫ p, Q p ∂μ := by
    dsimp only [Q, Finsupp.sum]
    have hterm : ∀ a b : L.Point, star (x a) * φ (L.resistanceMetric a b) * x b =
        ∫ p : ℝ≥0, star (x a) * Real.exp (-((p : ℝ) * L.resistanceMetric a b)) * x b ∂μ :=
      fun a b ↦ by
        rw [mul_right_comm, ← TauCeti.laplaceTransform_bernsteinMeasure hφ
          (L.resistanceMetric_nonneg a b), TauCeti.laplaceTransform_apply, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun p ↦ by
          simp only [mul_comm (L.resistanceMetric a b) (p : ℝ)]; ring)
    simp_rw [hterm, ← integral_finsetSum x.support fun b _ ↦ hexp_int _ b]
    rw [← integral_finsetSum x.support fun a _ ↦
      integrable_finsetSum x.support fun b _ ↦ hexp_int a b]
  rw [hquad_eq]
  rcases eq_or_lt_of_le (integral_nonneg hQ_nonneg) with hzero | hpos
  · exfalso
    have hQ_ae : Q =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg hQ_nonneg hQ_int).mp hzero.symm
    exact hμ_pos (measure_mono_null (fun p hp ↦ (hQ_pos p hp).ne') (ae_iff.mp hQ_ae))
  · exact hpos

/-- **Finite-submatrix form of `posDef_comp_resistanceMetric_of_nonconstant`:** for non-constant
completely monotone `φ` on `[0, ∞)` and injective `s : ι → L.Point`, the matrix
`(i, j) ↦ φ (L.resistanceMetric (s i) (s j))` is strictly positive definite. -/
theorem posDef_comp_resistanceMetric_submatrix_of_nonconstant (L : LinearNetwork) {φ : ℝ → ℝ}
    (hφ : TauCeti.IsContinuousCompletelyMonotoneOnIoi φ) (hnc : ∃ x ≥ 0, φ x ≠ φ 0)
    {ι : Type*} {s : ι → L.Point} (hs : Function.Injective s) :
    (Matrix.of fun i j : ι ↦ φ (L.resistanceMetric (s i) (s j))).PosDef :=
  (L.posDef_comp_resistanceMetric_of_nonconstant hφ hnc).submatrix hs

/-! ### 2. Euclidean Walk-Length Lower Bounds and Adjacent-Vertex Geodesic Distance -/

/-- The Euclidean distance between endpoints of any graph walk is bounded above by `L.walkLen w`. -/
theorem dist_le_walkLen (L : LinearNetwork) {u v : L.vertices} (w : L.graph.Walk u v) :
    dist u.1 v.1 ≤ L.walkLen w := by
  induction w with
  | nil => simp
  | @cons a b c _ _ ih => rw [L.walkLen_cons]; linarith [dist_triangle a.1 b.1 c.1]

/-- Euclidean distance between vertices `u, v` is bounded above by `L.geodesicVertexDist u v`. -/
theorem dist_le_geodesicVertexDist (L : LinearNetwork) (u v : L.vertices) :
    dist u.1 v.1 ≤ L.geodesicVertexDist u v := by
  obtain ⟨w₀⟩ := L.connected.preconnected u v
  rw [L.geodesicVertexDist_def]
  exact le_csInf ⟨_, Set.mem_range_self w₀⟩ fun _ ⟨w, hw⟩ ↦ hw ▸ L.dist_le_walkLen w

/-- Between adjacent vertices `u, v`, `L.geodesicVertexDist u v` equals `dist u.1 v.1`. -/
theorem geodesicVertexDist_of_adj (L : LinearNetwork) {u v : L.vertices}
    (hab : L.graph.Adj u v) : L.geodesicVertexDist u v = dist u.1 v.1 :=
  le_antisymm (by simpa [SimpleGraph.Adj.toWalk] using L.geodesicVertexDist_le_walkLen hab.toWalk)
    (L.dist_le_geodesicVertexDist u v)

private lemma geodesicVertexDist_eq_of_first_step (M : LinearNetwork) {u v : M.vertices}
    (huv : u ≠ v) {B : ℝ} (w₀ : M.graph.Walk u v) (hw₀ : M.walkLen w₀ = B)
    (hstep : ∀ mid : M.vertices, M.graph.Adj u mid → B ≤ dist u.1 mid.1 + dist mid.1 v.1) :
    M.geodesicVertexDist u v = B := by
  refine le_antisymm (hw₀ ▸ M.geodesicVertexDist_le_walkLen w₀) ?_
  rw [M.geodesicVertexDist_def]; refine le_csInf ⟨_, Set.mem_range_self w₀⟩ ?_
  rintro _ ⟨w, rfl⟩; cases w with
  | nil => exact absurd rfl huv
  | @cons _ mid _ hadj rest =>
    rw [M.walkLen_cons]; linarith [hstep mid hadj, M.dist_le_walkLen rest]

/-! ### 3. Five-Point Configuration and Geodesic Distances on `thetaNetwork` -/

private lemma dist_pt2_eq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) : dist (pt2 x₁ y₁) (pt2 x₂ y₂) = r := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs, h, Real.sqrt_sq hr]

private lemma dist_pt2_sqrt2 {x₁ y₁ x₂ y₂ : ℝ} (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = 2) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = Real.sqrt 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs, h]

private def thetaVL : thetaNetwork.vertices := ⟨pt2 0 0, by simp [thetaNetwork_vertices]⟩
private def thetaVR : thetaNetwork.vertices := ⟨pt2 2 0, by simp [thetaNetwork_vertices]⟩
private def thetaVT : thetaNetwork.vertices := ⟨pt2 1 1, by simp [thetaNetwork_vertices]⟩
private def thetaVB : thetaNetwork.vertices := ⟨pt2 1 (-1), by simp [thetaNetwork_vertices]⟩

private lemma thetaAdj_of_x0_ne {x y : thetaNetwork.vertices} (hx : x.1 0 ≠ y.1 0)
    (h1 : x.1 0 ≠ 1 ∨ y.1 0 ≠ 1) : thetaNetwork.graph.Adj x y :=
  ⟨fun h ↦ hx (congrArg (fun p : thetaNetwork.vertices ↦ p.1 0) h),
    fun ⟨a, b⟩ ↦ by rcases h1 with h | h <;> [rw [a] at h; rw [b] at h] <;> simp at h,
    fun ⟨a, b⟩ ↦ by rcases h1 with h | h <;> [rw [a] at h; rw [b] at h] <;> simp at h⟩

private lemma thetaAdj_LR : thetaNetwork.graph.Adj thetaVL thetaVR :=
  thetaAdj_of_x0_ne (by simp [thetaVL, thetaVR]) (Or.inl (by simp [thetaVL]))
private lemma thetaAdj_LT : thetaNetwork.graph.Adj thetaVL thetaVT :=
  thetaAdj_of_x0_ne (by simp [thetaVL, thetaVT]) (Or.inl (by simp [thetaVL]))
private lemma thetaAdj_RT : thetaNetwork.graph.Adj thetaVR thetaVT :=
  thetaAdj_of_x0_ne (by simp [thetaVR, thetaVT]) (Or.inl (by simp [thetaVR]))
private lemma thetaAdj_LB : thetaNetwork.graph.Adj thetaVL thetaVB :=
  thetaAdj_of_x0_ne (by simp [thetaVL, thetaVB]) (Or.inl (by simp [thetaVL]))
private lemma thetaAdj_RB : thetaNetwork.graph.Adj thetaVR thetaVB :=
  thetaAdj_of_x0_ne (by simp [thetaVR, thetaVB]) (Or.inl (by simp [thetaVR]))

private lemma pt2_mid_mem_openSegment : pt2 1 0 ∈ openSegment ℝ (pt2 0 0) (pt2 2 0) := by
  have heq : pt2 1 0 = AffineMap.lineMap (pt2 0 0) (pt2 2 0) (1 / 2 : ℝ) := by
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module]
  rw [heq]; exact lineMap_mem_openSegment ℝ (pt2 0 0) (pt2 2 0) ⟨by norm_num, by norm_num⟩

/-- Left vertex point `(0, 0)` on `thetaNetwork.Point`. -/
def thetaPtVL : thetaNetwork.Point := thetaNetwork.vertex thetaVL
/-- Definitional expansion of `thetaPtVL`. -/
theorem thetaPtVL_def :
    thetaPtVL = thetaNetwork.vertex ⟨pt2 0 0, by simp [thetaNetwork_vertices]⟩ := by rfl
@[simp, grind =] theorem thetaPtVL_coe : thetaPtVL.1 = pt2 0 0 := by rfl

/-- Right vertex point `(2, 0)` on `thetaNetwork.Point`. -/
def thetaPtVR : thetaNetwork.Point := thetaNetwork.vertex thetaVR
/-- Definitional expansion of `thetaPtVR`. -/
theorem thetaPtVR_def :
    thetaPtVR = thetaNetwork.vertex ⟨pt2 2 0, by simp [thetaNetwork_vertices]⟩ := by rfl
@[simp, grind =] theorem thetaPtVR_coe : thetaPtVR.1 = pt2 2 0 := by rfl

/-- Midpoint `(1, 0)` of the horizontal edge joining `(0, 0)` and `(2, 0)` on `thetaNetwork.Point`.
-/
def thetaPtMid : thetaNetwork.Point :=
  ⟨pt2 1 0, thetaNetwork.segment_subset_carrier thetaAdj_LR
    (openSegment_subset_segment ℝ _ _ pt2_mid_mem_openSegment)⟩
/-- Definitional coordinate expansion of `thetaPtMid`. -/
theorem thetaPtMid_def : thetaPtMid.1 = pt2 1 0 := by rfl
@[simp, grind =] theorem thetaPtMid_coe : thetaPtMid.1 = pt2 1 0 := by rfl

/-- The midpoint `(1, 0)` is an interior edge point, not a vertex of `thetaNetwork`. -/
theorem thetaPtMid_notMem_vertices :
    thetaPtMid.1 ∉ (thetaNetwork.vertices : Set (EuclideanSpace ℝ (Fin 2))) := by
  simp only [thetaPtMid_coe, thetaNetwork_vertices, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, pt2_inj]; norm_num

/-- Top vertex point `(1, 1)` on `thetaNetwork.Point`. -/
def thetaPtVT : thetaNetwork.Point := thetaNetwork.vertex thetaVT
/-- Definitional expansion of `thetaPtVT`. -/
theorem thetaPtVT_def :
    thetaPtVT = thetaNetwork.vertex ⟨pt2 1 1, by simp [thetaNetwork_vertices]⟩ := by rfl
@[simp, grind =] theorem thetaPtVT_coe : thetaPtVT.1 = pt2 1 1 := by rfl

/-- Bottom vertex point `(1, -1)` on `thetaNetwork.Point`. -/
def thetaPtVB : thetaNetwork.Point := thetaNetwork.vertex thetaVB
/-- Definitional expansion of `thetaPtVB`. -/
theorem thetaPtVB_def :
    thetaPtVB = thetaNetwork.vertex ⟨pt2 1 (-1), by simp [thetaNetwork_vertices]⟩ := by rfl
@[simp, grind =] theorem thetaPtVB_coe : thetaPtVB.1 = pt2 1 (-1) := by rfl

/-- Geodesic distance `d_G((0, 0), (2, 0)) = 2` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_vL_vR : thetaNetwork.geodesicDist thetaPtVL thetaPtVR = 2 := by
  rw [thetaPtVL, thetaPtVR, thetaNetwork.geodesicDist_vertex,
    thetaNetwork.geodesicVertexDist_of_adj thetaAdj_LR]; exact dist_pt2_eq zero_le_two (by norm_num)

/-- Geodesic distance `d_G((0, 0), (1, 1)) = √2` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_vL_vT :
    thetaNetwork.geodesicDist thetaPtVL thetaPtVT = Real.sqrt 2 := by
  rw [thetaPtVL, thetaPtVT, thetaNetwork.geodesicDist_vertex,
    thetaNetwork.geodesicVertexDist_of_adj thetaAdj_LT]; exact dist_pt2_sqrt2 (by norm_num)

/-- Geodesic distance `d_G((2, 0), (1, 1)) = √2` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_vR_vT :
    thetaNetwork.geodesicDist thetaPtVR thetaPtVT = Real.sqrt 2 := by
  rw [thetaPtVR, thetaPtVT, thetaNetwork.geodesicDist_vertex,
    thetaNetwork.geodesicVertexDist_of_adj thetaAdj_RT]; exact dist_pt2_sqrt2 (by norm_num)

/-- Geodesic distance `d_G((0, 0), (1, -1)) = √2` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_vL_vB :
    thetaNetwork.geodesicDist thetaPtVL thetaPtVB = Real.sqrt 2 := by
  rw [thetaPtVL, thetaPtVB, thetaNetwork.geodesicDist_vertex,
    thetaNetwork.geodesicVertexDist_of_adj thetaAdj_LB]; exact dist_pt2_sqrt2 (by norm_num)

/-- Geodesic distance `d_G((2, 0), (1, -1)) = √2` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_vR_vB :
    thetaNetwork.geodesicDist thetaPtVR thetaPtVB = Real.sqrt 2 := by
  rw [thetaPtVR, thetaPtVB, thetaNetwork.geodesicDist_vertex,
    thetaNetwork.geodesicVertexDist_of_adj thetaAdj_RB]; exact dist_pt2_sqrt2 (by norm_num)

/-- Geodesic distance `d_G((1, 1), (1, -1)) = 2 √2` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_vT_vB :
    thetaNetwork.geodesicDist thetaPtVT thetaPtVB = 2 * Real.sqrt 2 := by
  rw [thetaPtVT, thetaPtVB, thetaNetwork.geodesicDist_vertex]
  have hTL : dist thetaVT.1 thetaVL.1 = Real.sqrt 2 := dist_pt2_sqrt2 (by norm_num)
  have hTR : dist thetaVT.1 thetaVR.1 = Real.sqrt 2 := dist_pt2_sqrt2 (by norm_num)
  have hLB : dist thetaVL.1 thetaVB.1 = Real.sqrt 2 := dist_pt2_sqrt2 (by norm_num)
  have hRB : dist thetaVR.1 thetaVB.1 = Real.sqrt 2 := dist_pt2_sqrt2 (by norm_num)
  refine geodesicVertexDist_eq_of_first_step thetaNetwork
    (fun h ↦ by have hp := pt2_inj.mp (congrArg Subtype.val h); norm_num at hp)
    (.cons thetaAdj_LT.symm (.cons thetaAdj_LB .nil))
    (by simp only [walkLen_cons, walkLen_nil, add_zero, hTL, hLB]; ring) fun mid hadj ↦ ?_
  have hm := mid.2
  simp only [thetaNetwork_vertices, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h
  · rw [show mid = thetaVL from Subtype.ext h, hTL, hLB]; linarith
  · rw [show mid = thetaVR from Subtype.ext h, hTR, hRB]; linarith
  · exact absurd (Subtype.ext h).symm hadj.1
  · exact absurd ⟨rfl, h⟩ ((thetaGraph_adj thetaVT mid).mp hadj).2.1

private abbrev thetaMidSub := thetaNetwork.subdivide thetaPtMid thetaPtMid_notMem_vertices
private abbrev thetaMidEdge := subdivEdge thetaNetwork thetaPtMid thetaPtMid_notMem_vertices
private abbrev thetaMidNew := subdivNewVertex thetaNetwork thetaPtMid thetaPtMid_notMem_vertices
private abbrev thetaMidLift := subdivLiftVertex thetaNetwork thetaPtMid thetaPtMid_notMem_vertices

private lemma subdivEdge_thetaPtMid_src_tgt :
    thetaNetwork.edgeSrc thetaMidEdge = thetaVL ∧ thetaNetwork.edgeTgt thetaMidEdge = thetaVR := by
  classical
  let eLR : thetaNetwork.graph.edgeFinset := ⟨s(thetaVL, thetaVR),
    SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr thetaAdj_LR)⟩
  have hlex : lexLT thetaVL.1 thetaVR.1 := Or.inl (by simp [thetaVL, thetaVR])
  have hsrc : thetaNetwork.edgeSrc eLR = thetaVL := by rw [edgeSrc_def]; exact ite_eq_left hlex
  have htgt : thetaNetwork.edgeTgt eLR = thetaVR := by rw [edgeTgt_def]; exact ite_eq_left hlex
  have heq : eLR = thetaMidEdge := by
    refine (subdivEdge_spec thetaNetwork thetaPtMid thetaPtMid_notMem_vertices).2 eLR ?_
    rw [hsrc, htgt]; exact pt2_mid_mem_openSegment
  exact ⟨heq ▸ hsrc, heq ▸ htgt⟩

private lemma subdiv_thetaPtMid_adj_LR :
    thetaMidSub.graph.Adj thetaMidNew (thetaMidLift thetaVL) ∧
    thetaMidSub.graph.Adj thetaMidNew (thetaMidLift thetaVR) := by
  refine ⟨Or.inl (Or.inl ?_), Or.inl (Or.inr ?_)⟩
  · rw [subdivEdge_thetaPtMid_src_tgt.1, subdivNewVertex_coe, subdivLiftVertex_coe, Sym2.eq_swap]
  · rw [subdivEdge_thetaPtMid_src_tgt.2, subdivNewVertex_coe, subdivLiftVertex_coe]

/-- Geodesic distance `d_G((1, 0), (0, 0)) = 1` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_mid_vL : thetaNetwork.geodesicDist thetaPtMid thetaPtVL = 1 := by
  rw [thetaPtVL, thetaNetwork.geodesicDist_notMem_vertex thetaPtMid thetaPtMid_notMem_vertices,
    thetaMidSub.geodesicVertexDist_of_adj subdiv_thetaPtMid_adj_LR.1,
    subdivNewVertex_coe, subdivLiftVertex_coe, thetaPtMid_coe]
  exact dist_pt2_eq zero_le_one (by norm_num)

/-- Geodesic distance `d_G((1, 0), (2, 0)) = 1` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_mid_vR : thetaNetwork.geodesicDist thetaPtMid thetaPtVR = 1 := by
  rw [thetaPtVR, thetaNetwork.geodesicDist_notMem_vertex thetaPtMid thetaPtMid_notMem_vertices,
    thetaMidSub.geodesicVertexDist_of_adj subdiv_thetaPtMid_adj_LR.2,
    subdivNewVertex_coe, subdivLiftVertex_coe, thetaPtMid_coe]
  exact dist_pt2_eq zero_le_one (by norm_num)

private lemma thetaNetwork_geodesicDist_mid_apex {v : thetaNetwork.vertices}
    (hadj_Lv : thetaNetwork.graph.Adj thetaVL v) (hvr : v ≠ thetaVR)
    (hdL : dist thetaVL.1 v.1 = Real.sqrt 2) (hdR : dist thetaVR.1 v.1 = Real.sqrt 2) :
    thetaNetwork.geodesicDist thetaPtMid (thetaNetwork.vertex v) = 1 + Real.sqrt 2 := by
  rw [thetaNetwork.geodesicDist_notMem_vertex thetaPtMid thetaPtMid_notMem_vertices v]
  obtain ⟨hsrc, htgt⟩ := subdivEdge_thetaPtMid_src_tgt
  have hne_e : s(thetaVL, v) ≠ thetaMidEdge.1 := fun h ↦ by
    have h' : s(thetaVL, v) = s(thetaVL, thetaVR) := by
      rw [h, ← thetaNetwork.sym2_edgeSrc_edgeTgt, hsrc, htgt]
    rcases Sym2.eq_iff.mp h' with ⟨_, rfl⟩ | ⟨hLv, rfl⟩
    · exact hvr rfl
    · have hp := pt2_inj.mp (congrArg Subtype.val hLv); norm_num at hp
  have hadj_Lv' : thetaMidSub.graph.Adj (thetaMidLift thetaVL) (thetaMidLift v) :=
    Or.inr ⟨thetaVL.2, v.2, hadj_Lv, hne_e⟩
  have hdist_mL : dist thetaMidNew.1 thetaVL.1 = 1 := by
    rw [subdivNewVertex_coe, thetaPtMid_coe]; exact dist_pt2_eq zero_le_one (by norm_num)
  have hdist_mR : dist thetaMidNew.1 thetaVR.1 = 1 := by
    rw [subdivNewVertex_coe, thetaPtMid_coe]; exact dist_pt2_eq zero_le_one (by norm_num)
  refine geodesicVertexDist_eq_of_first_step thetaMidSub
    (subdivLiftVertex_ne_subdivNewVertex thetaNetwork thetaPtMid thetaPtMid_notMem_vertices v).symm
    (.cons subdiv_thetaPtMid_adj_LR.1 (.cons hadj_Lv' .nil))
    (by simp only [walkLen_cons, walkLen_nil, add_zero, subdivLiftVertex_coe, hdist_mL, hdL])
    fun mid hadj ↦ ?_
  rcases (subdivideGraph_adj thetaNetwork thetaPtMid thetaPtMid_notMem_vertices _ mid).mp hadj with
    (h | h) | ⟨hpv, _⟩
  · rw [hsrc] at h; rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact absurd ((subdivNewVertex_coe _ _ _ ▸ ha) ▸ thetaVL.2) thetaPtMid_notMem_vertices
    · rw [show mid = thetaMidLift thetaVL from Subtype.ext hb, subdivLiftVertex_coe,
        subdivLiftVertex_coe, hdist_mL, hdL]
  · rw [htgt] at h; rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
    · rw [show mid = thetaMidLift thetaVR from Subtype.ext hb, subdivLiftVertex_coe,
        subdivLiftVertex_coe, hdist_mR, hdR]
    · exact absurd ((subdivNewVertex_coe _ _ _ ▸ ha) ▸ thetaVR.2) thetaPtMid_notMem_vertices
  · exact absurd hpv thetaPtMid_notMem_vertices

/-- Geodesic distance `d_G((1, 0), (1, 1)) = 1 + √2` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_mid_vT :
    thetaNetwork.geodesicDist thetaPtMid thetaPtVT = 1 + Real.sqrt 2 :=
  thetaNetwork_geodesicDist_mid_apex thetaAdj_LT
    (fun h ↦ by have hp := pt2_inj.mp (congrArg Subtype.val h); norm_num at hp)
    (dist_pt2_sqrt2 (by norm_num)) (dist_pt2_sqrt2 (by norm_num))

/-- Geodesic distance `d_G((1, 0), (1, -1)) = 1 + √2` on `thetaNetwork`. -/
theorem thetaNetwork_geodesicDist_mid_vB :
    thetaNetwork.geodesicDist thetaPtMid thetaPtVB = 1 + Real.sqrt 2 :=
  thetaNetwork_geodesicDist_mid_apex thetaAdj_LB
    (fun h ↦ by have hp := pt2_inj.mp (congrArg Subtype.val h); norm_num at hp)
    (dist_pt2_sqrt2 (by norm_num)) (dist_pt2_sqrt2 (by norm_num))

/-! ### 4. Geodesic Exponential Counterexample on `thetaNetwork` -/

/-- The five counterexample points `(vL, vR, m₀, vT, vB)` on `thetaNetwork.Point`. -/
def thetaCounterexamplePts : Fin 5 → thetaNetwork.Point :=
  ![thetaPtVL, thetaPtVR, thetaPtMid, thetaPtVT, thetaPtVB]
/-- Definitional expansion of `thetaCounterexamplePts`. -/
theorem thetaCounterexamplePts_def :
    thetaCounterexamplePts = ![thetaPtVL, thetaPtVR, thetaPtMid, thetaPtVT, thetaPtVB] := by rfl

/-- The five counterexample points `thetaCounterexamplePts` on `thetaNetwork` are pairwise distinct.
-/
theorem thetaCounterexamplePts_injective : Function.Injective thetaCounterexamplePts := by
  intro i j; fin_cases i <;> fin_cases j <;> intro hij
  all_goals
    first
    | rfl
    | (exfalso
       have hp := pt2_inj.mp (by simpa [thetaCounterexamplePts_def] using congrArg Subtype.val hij)
       norm_num at hp)

/-- Zero-sum weight vector `(-3/2, -3/2, 1, 1, 1)` for the `thetaNetwork` geodesic counterexample.
-/
def thetaCounterexampleWeights : Fin 5 → ℝ := ![-3 / 2, -3 / 2, 1, 1, 1]
/-- Definitional expansion of `thetaCounterexampleWeights`. -/
theorem thetaCounterexampleWeights_def :
    thetaCounterexampleWeights = ![-3 / 2, -3 / 2, 1, 1, 1] := by rfl

@[simp, grind =]
theorem thetaCounterexampleWeights_sum : ∑ i : Fin 5, thetaCounterexampleWeights i = 0 := by
  rw [Fin.sum_univ_five]; simp [thetaCounterexampleWeights_def]; ring

private lemma geodesicDist_vertex_symm (L : LinearNetwork) (u v : L.vertices) :
    L.geodesicDist (L.vertex u) (L.vertex v) = L.geodesicDist (L.vertex v) (L.vertex u) := by
  rw [L.geodesicDist_vertex, L.geodesicDist_vertex, L.geodesicVertexDist_symm]

private lemma geodesicDist_vertex_notMem_symm (L : LinearNetwork) (v : L.vertices) (s : L.Point)
    (hs : s.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    L.geodesicDist (L.vertex v) s = L.geodesicDist s (L.vertex v) := by
  rw [L.geodesicDist_vertex_notMem v s hs, L.geodesicDist_notMem_vertex s hs v,
    (L.subdivide s hs).geodesicVertexDist_symm]

/-- Exact evaluation of the zero-sum `geodesicDist` quadratic form on `thetaNetwork`:
`∑_{i, j} c_i c_j d_G(x_i, x_j) = 7 - 4 √2`. -/
theorem thetaNetwork_geodesicDist_quadraticForm_eq :
    (∑ i : Fin 5, ∑ j : Fin 5,
      thetaCounterexampleWeights i * thetaCounterexampleWeights j *
        thetaNetwork.geodesicDist (thetaCounterexamplePts i) (thetaCounterexamplePts j)) =
      7 - 4 * Real.sqrt 2 := by
  have vSymm {u v : thetaNetwork.vertices} :
      thetaNetwork.geodesicDist (thetaNetwork.vertex u) (thetaNetwork.vertex v) =
        thetaNetwork.geodesicDist (thetaNetwork.vertex v) (thetaNetwork.vertex u) :=
    geodesicDist_vertex_symm _ u v
  have mSymm {v : thetaNetwork.vertices} :
      thetaNetwork.geodesicDist (thetaNetwork.vertex v) thetaPtMid =
        thetaNetwork.geodesicDist thetaPtMid (thetaNetwork.vertex v) :=
    geodesicDist_vertex_notMem_symm _ v _ thetaPtMid_notMem_vertices
  have h1 := vSymm (u := thetaVR) (v := thetaVL); rw [← thetaPtVR, ← thetaPtVL] at h1
  have h2 := vSymm (u := thetaVT) (v := thetaVL); rw [← thetaPtVT, ← thetaPtVL] at h2
  have h3 := vSymm (u := thetaVT) (v := thetaVR); rw [← thetaPtVT, ← thetaPtVR] at h3
  have h4 := vSymm (u := thetaVB) (v := thetaVL); rw [← thetaPtVB, ← thetaPtVL] at h4
  have h5 := vSymm (u := thetaVB) (v := thetaVR); rw [← thetaPtVB, ← thetaPtVR] at h5
  have h6 := vSymm (u := thetaVB) (v := thetaVT); rw [← thetaPtVB, ← thetaPtVT] at h6
  have h7 := mSymm (v := thetaVL); rw [← thetaPtVL] at h7
  have h8 := mSymm (v := thetaVR); rw [← thetaPtVR] at h8
  have h9 := mSymm (v := thetaVT); rw [← thetaPtVT] at h9
  have h10 := mSymm (v := thetaVB); rw [← thetaPtVB] at h10
  simp only [Fin.sum_univ_five, thetaCounterexamplePts_def, thetaCounterexampleWeights_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, geodesicDist_self,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    thetaNetwork_geodesicDist_vL_vR, thetaNetwork_geodesicDist_vL_vT,
    thetaNetwork_geodesicDist_vR_vT, thetaNetwork_geodesicDist_vL_vB,
    thetaNetwork_geodesicDist_vR_vB, thetaNetwork_geodesicDist_vT_vB,
    thetaNetwork_geodesicDist_mid_vL, thetaNetwork_geodesicDist_mid_vR,
    thetaNetwork_geodesicDist_mid_vT, thetaNetwork_geodesicDist_mid_vB]
  ring

/-- The zero-sum `geodesicDist` quadratic form on `thetaNetwork` is strictly positive
(`7 - 4 √2 > 0`). -/
theorem thetaNetwork_geodesicDist_quadraticForm_pos :
    0 < ∑ i : Fin 5, ∑ j : Fin 5,
      thetaCounterexampleWeights i * thetaCounterexampleWeights j *
        thetaNetwork.geodesicDist (thetaCounterexamplePts i) (thetaCounterexamplePts j) := by
  rw [thetaNetwork_geodesicDist_quadraticForm_eq]
  have hsq : (4 * Real.sqrt 2) ^ 2 < 7 ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- **Failure of conditional negative definiteness of `geodesicDist` on `thetaNetwork`:** because
`thetaNetwork` has three internally disjoint paths between `(0, 0)` and `(2, 0)`, its geodesic
metric is not conditionally negative definite. -/
theorem not_isConditionallyNegDef_thetaNetwork_geodesicDist :
    ¬ TauCeti.IsConditionallyNegDef thetaNetwork.geodesicDist := fun hK ↦ by
  linarith [hK.fin_sum_nonpos thetaCounterexamplePts thetaCounterexampleWeights_sum,
    thetaNetwork_geodesicDist_quadraticForm_pos]

/-- **Finite `5 × 5` failure of positive semidefiniteness for the exponential geodesic kernel on
`thetaNetwork`:** there exists `c > 0` such that the `5 × 5` exponential geodesic covariance matrix
on `thetaCounterexamplePts` is not positive semidefinite. -/
theorem exists_pos_not_posSemidef_exp_thetaNetwork_geodesicDist_fin5 :
    ∃ c : ℝ, 0 < c ∧ ¬ (Matrix.of fun i j : Fin 5 ↦
      Real.exp (-(c * thetaNetwork.geodesicDist (thetaCounterexamplePts i)
        (thetaCounterexamplePts j)))).PosSemidef := by
  let K₅ : Fin 5 → Fin 5 → ℝ := fun i j ↦
    thetaNetwork.geodesicDist (thetaCounterexamplePts i) (thetaCounterexamplePts j)
  have hnot_cnd : ¬ TauCeti.IsConditionallyNegDef K₅ := fun hK₅ ↦ by
    have hle := hK₅.fin_sum_nonpos id thetaCounterexampleWeights_sum
    dsimp only [K₅, id] at hle; linarith [thetaNetwork_geodesicDist_quadraticForm_pos]
  rw [TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_pos] at hnot_cnd
  push Not at hnot_cnd; exact hnot_cnd

/-- **Failure of positive semidefiniteness for the exponential geodesic covariance kernel on
`thetaNetwork`:** there exists `c > 0` such that `(s, t) ↦ exp(-c * d_G(s, t))` is not positive
semidefinite on `thetaNetwork.Point`. -/
theorem exists_pos_not_posSemidef_exp_thetaNetwork_geodesicDist :
    ∃ c : ℝ, 0 < c ∧ ¬ Matrix.PosSemidef
      (fun s t : thetaNetwork.Point ↦ Real.exp (-(c * thetaNetwork.geodesicDist s t))) := by
  obtain ⟨c, hc, hnot⟩ := exists_pos_not_posSemidef_exp_thetaNetwork_geodesicDist_fin5
  exact ⟨c, hc, fun hpsd ↦ hnot (hpsd.submatrix thetaCounterexamplePts)⟩

/-- **Sharp contrast between resistance and geodesic metrics for completely monotone kernels on
`thetaNetwork`:** there exists a non-constant completely monotone function `φ : ℝ → ℝ` on `[0, ∞)`
such that `(s, t) ↦ φ(d_R(s, t))` and its `5 × 5` submatrix on `thetaCounterexamplePts` are strictly
positive definite, whereas `(s, t) ↦ φ(d_G(s, t))` and its `5 × 5` submatrix fail even to be
positive semidefinite. -/
theorem exists_cm_posDef_resistance_not_posSemidef_geodesic :
    ∃ φ : ℝ → ℝ, TauCeti.IsContinuousCompletelyMonotoneOnIoi φ ∧ (∃ x ≥ 0, φ x ≠ φ 0) ∧
      Matrix.PosDef (fun s t : thetaNetwork.Point ↦ φ (thetaNetwork.resistanceMetric s t)) ∧
      (Matrix.of fun i j : Fin 5 ↦
        φ (thetaNetwork.resistanceMetric (thetaCounterexamplePts i)
          (thetaCounterexamplePts j))).PosDef ∧
      ¬ (Matrix.of fun i j : Fin 5 ↦
        φ (thetaNetwork.geodesicDist (thetaCounterexamplePts i)
          (thetaCounterexamplePts j))).PosSemidef ∧
      ¬ Matrix.PosSemidef
        (fun s t : thetaNetwork.Point ↦ φ (thetaNetwork.geodesicDist s t)) := by
  obtain ⟨c, hc, hnot5⟩ := exists_pos_not_posSemidef_exp_thetaNetwork_geodesicDist_fin5
  let c₀ : ℝ≥0 := ⟨c, hc.le⟩
  let φ : ℝ → ℝ := fun z ↦ Real.exp (-(c * z))
  have hlap : φ = TauCeti.laplaceTransform (Measure.dirac c₀) := by
    ext z; rw [TauCeti.laplaceTransform_dirac]
    change Real.exp (-(c * z)) = Real.exp (-(z * c)); congr 1; ring
  have hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi φ :=
    hlap ▸ TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform (Measure.dirac c₀)
  have hnc : ∃ x ≥ 0, φ x ≠ φ 0 := ⟨1, zero_le_one, by
    simp only [φ, mul_one, mul_zero, neg_zero, Real.exp_zero, ne_eq, Real.exp_eq_one_iff]; linarith⟩
  exact ⟨φ, hcm, hnc, thetaNetwork.posDef_comp_resistanceMetric_of_nonconstant hcm hnc,
    thetaNetwork.posDef_comp_resistanceMetric_submatrix_of_nonconstant hcm hnc
      thetaCounterexamplePts_injective,
    hnot5, fun hpsd ↦ hnot5 (hpsd.submatrix thetaCounterexamplePts)⟩

end LinearNetwork

end Papers.arxiv_2602_15328

end
