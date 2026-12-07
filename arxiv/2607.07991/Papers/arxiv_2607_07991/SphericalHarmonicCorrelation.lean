module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhab Ghosal, Dmitry Tsarev, "On the
   largest size of sum-free sets in symmetric regions", arXiv:2607.07991v1,
   https://arxiv.org/abs/2607.07991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07991.GegenbauerBound

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Spherical Harmonic Projection Norms and Bilinear Haar Correlation Expansion

This module formalizes the $L^2(\mu_{\mathbb{S}^{d-1}})$ spherical harmonic decomposition and
orthogonal Haar bilinear correlation identity used in Section 2.5 of Ghosal–Tsarev
(`arXiv:2607.07991`):

1. **Pure-degree spherical harmonic squared norms (`sphericalHarmonicProjNormSq`)**:
   definition, nonnegativity, summability, Parseval's identity
   $\sum_{i = 0}^\infty \|f^{=i}\|_2^2 = \|f\|_{L^2(\mu_{\mathbb{S}^{d-1}})}^2$
   (`tsum_sphericalHarmonicProjNormSq_eq_norm_sq`), and the degree-zero mean-square formula
   $\|f^{=0}\|_2^2 = (\int_{\mathbb{S}^{d-1}} f\,d\mu)^2$
   (`sphericalHarmonicProjNormSq_zero_eq_sq_integral`).
2. **Bilinear orthogonal Haar correlation expansion**
   (`integral_orthogonalHaarMeasure_mul_eq_tsum`): for `2 ≤ d`, any unit vectors
   $u_0, v_0 \in \mathbb{S}^{d-1}$, and any $f \in \mathcal{L}^2(\mu_{\mathbb{S}^{d-1}})$,
   $$\int_{O(\mathbb{R}^d)} f(\rho u_0) f(\rho v_0)\,d\rho
     = \sum_{i = 0}^\infty P_{d, i}(\langle u_0, v_0 \rangle)\,\|f^{=i}\|_2^2.$$

## Main declarations

* `sphericalHarmonicProjNormSq`, `sphericalHarmonicProjNormSq_def`,
  `sphericalHarmonicProjNormSq_nonneg`, `summable_sphericalHarmonicProjNormSq`,
  `tsum_sphericalHarmonicProjNormSq_eq_norm_sq`,
  `sphericalHarmonicProjNormSq_zero_eq_sq_integral`,
  `summable_sphericalGegenbauerPoly_mul_sphericalHarmonicProjNormSq`,
  `integral_orthogonalHaarMeasure_mul_eq_tsum`

## Source correspondence

* `main.tex` (`arXiv:2607.07991`), Subsection 2.5 ("Harmonic
  analysis on the sphere", lines 381–410):
  - Equation `\label{eq: E expanded}` (line 397) and Parseval's identity (line 410):
    `sphericalHarmonicProjNormSq`, `tsum_sphericalHarmonicProjNormSq_eq_norm_sq`,
    `sphericalHarmonicProjNormSq_zero_eq_sq_integral`,
    `integral_orthogonalHaarMeasure_mul_eq_tsum`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_07991

open MeasureTheory ProbabilityTheory Metric Set Finset TauCeti.Probability
open scoped Convex Convex.IsClosedOrthogonalSubgroup ENNReal InnerProductSpace Matrix
  Polynomial RealInnerProductSpace Topology

/-- Squared $L^2(\mu_{\mathbb{S}^{d-1}})$ norm $\|f^{=i}\|_2^2$ of the orthogonal projection of
`f` onto the space of degree-`i` spherical harmonics on $\mathbb{S}^{d-1}$. -/
def sphericalHarmonicProjNormSq (d : ℕ) [NeZero d]
    (f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
    (i : ℕ) : ℝ :=
  ∑ m : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i)),
    ⟪MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d) ⟨i, m⟩, f⟫_ℝ ^ 2

/-- Definitional unfolding of `sphericalHarmonicProjNormSq`. -/
theorem sphericalHarmonicProjNormSq_def (d : ℕ) [NeZero d]
    (f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
    (i : ℕ) :
    sphericalHarmonicProjNormSq d f i =
      ∑ m : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i)),
        ⟪MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d) ⟨i, m⟩, f⟫_ℝ ^ 2 := by
  rw [sphericalHarmonicProjNormSq]

/-- Nonnegativity of the pure-degree spherical harmonic squared norm `sphericalHarmonicProjNormSq`.
-/
theorem sphericalHarmonicProjNormSq_nonneg {d : ℕ} [NeZero d]
    (f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
    (i : ℕ) :
    0 ≤ sphericalHarmonicProjNormSq d f i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma hasSum_sphericalHarmonicProjNormSq {d : ℕ} [NeZero d]
    (f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    HasSum (sphericalHarmonicProjNormSq d f) (‖f‖ ^ 2) := by
  let B := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d)
  have hB := B.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at hB
  have hfun : (fun idx ↦ ⟪f, B idx⟫_ℝ * ⟪B idx, f⟫_ℝ) = fun idx ↦ ⟪B idx, f⟫_ℝ ^ 2 :=
    funext fun idx ↦ by rw [real_inner_comm f (B idx), sq]
  rw [hfun] at hB
  exact hB.sigma fun _ ↦ hasSum_fintype _

/-- Summability over harmonic degree `i : ℕ` of `sphericalHarmonicProjNormSq d f i`. -/
theorem summable_sphericalHarmonicProjNormSq {d : ℕ} [NeZero d]
    (f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    Summable (sphericalHarmonicProjNormSq d f) :=
  (hasSum_sphericalHarmonicProjNormSq f).summable

/-- Parseval's identity for spherical harmonic projections:
$\sum_{i = 0}^\infty \|f^{=i}\|_2^2 = \|f\|_{L^2(\mu_{\mathbb{S}^{d-1}})}^2$. -/
theorem tsum_sphericalHarmonicProjNormSq_eq_norm_sq {d : ℕ} [NeZero d]
    (f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    ∑' i : ℕ, sphericalHarmonicProjNormSq d f i = ‖f‖ ^ 2 :=
  (hasSum_sphericalHarmonicProjNormSq f).tsum_eq

/-- Degree-zero spherical harmonic projection squared norm equals the squared uniform sphere mean:
$\|f^{=0}\|_2^2 = \left(\int_{\mathbb{S}^{d-1}} f(u)\,d\mu_{\mathbb{S}^{d-1}}(u)\right)^2$. -/
theorem sphericalHarmonicProjNormSq_zero_eq_sq_integral {d : ℕ} [NeZero d]
    (f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    sphericalHarmonicProjNormSq d f 0 =
      (∫ u, f u ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hfin_harm : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ 0) = 1 := by
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega : 0 ≤ 1)]
    simp
  have hfin : Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0) = 1 := by
    rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule, hfin_harm]
  have hcard : (Finset.univ : Finset
      (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)))).card = 1 := by
    simp [hfin]
  obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hcard
  rw [sphericalHarmonicProjNormSq_def]
  change ∑ m ∈ (Finset.univ : Finset
      (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0)))),
    ⟪MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d) ⟨0, m⟩, f⟫_ℝ ^ 2 = _
  rw [hm₀, Finset.sum_singleton]
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, by simp⟩
  set oneW : MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0 :=
    MvPolynomial.sphericalHarmonicEquivLp 0 (MvPolynomial.zonalHarmonic 0 u₀)
  have hone_coe : (oneW : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) =
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ 1 := by
    rw [MvPolynomial.coe_sphericalHarmonicEquivLp_apply, MvPolynomial.zonalHarmonic_zero]
  have hone_norm : ‖oneW‖ = 1 := by
    rw [MvPolynomial.norm_sphericalHarmonicEquivLp_zonalHarmonic, hfin_harm, Nat.cast_one,
      Real.sqrt_one]
  have hone_ne : oneW ≠ 0 := fun h ↦ by simp [h] at hone_norm
  have hspan : (ℝ ∙ oneW) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hone_ne, hfin])
  let b₀ : MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) 0 :=
    ⟨MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d) ⟨0, m₀⟩,
      MvPolynomial.sphericalHarmonicHilbertBasis_mem ⟨0, m₀⟩⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : b₀ ∈ ℝ ∙ oneW)
  have hc_coe : MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d) ⟨0, m₀⟩ =
      c • (oneW : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :=
    congrArg Subtype.val hc.symm
  have hc_abs : |c| = 1 := by
    have hn := (MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d)).orthonormal.1 ⟨0, m₀⟩
    rw [hc_coe, norm_smul, Real.norm_eq_abs, Submodule.norm_coe, hone_norm, mul_one] at hn
    exact hn
  have hinner_one :
      ⟪(oneW : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))), f⟫_ℝ =
        ∫ u, f u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    rw [hone_coe, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)).coeFn_toAEEqFun
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))] with u hu
    change f u * ((ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ 1 :
      Metric.sphere _ 1 → ℝ) u) = f u
    rw [show (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ 1 :
        Metric.sphere _ 1 → ℝ) u =
      ((1 : C(_, ℝ)).toAEEqFun (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) u from rfl,
      hu, ContinuousMap.one_apply, mul_one]
  rw [hc_coe, inner_smul_left, RCLike.conj_to_real, mul_pow, ← sq_abs c, hc_abs, one_pow, one_mul,
    hinner_one]

/-- Summability of `(sphericalGegenbauerPoly ℝ d i).eval t * sphericalHarmonicProjNormSq d f i` for
`2 ≤ d` and `t ∈ [-1, 1]`. -/
theorem summable_sphericalGegenbauerPoly_mul_sphericalHarmonicProjNormSq {d : ℕ} [NeZero d]
    (hd : 2 ≤ d)
    (f : Lp ℝ 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun i : ℕ ↦
      (Polynomial.sphericalGegenbauerPoly ℝ d i).eval t * sphericalHarmonicProjNormSq d f i) := by
  refine (summable_sphericalHarmonicProjNormSq f).of_norm_bounded fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphericalHarmonicProjNormSq_nonneg f i)]
  exact mul_le_of_le_one_left (sphericalHarmonicProjNormSq_nonneg f i)
    (Polynomial.abs_eval_sphericalGegenbauerPoly_le_one hd i ht)

section CorrelationHelpers

private lemma finrank_harmonicSubmodule_pos {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    0 < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ k) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rcases k with _ | _ | e
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega)]; simp
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega)]; simp; omega
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    have h1 := Nat.multichoose_succ_succ (m + 1) (e + 1)
    have h2 := Nat.multichoose_succ_succ (m + 1) e
    rw [show e + 1 + 1 = e + 2 by omega] at h1
    rw [show m + 1 + 1 = m + 2 by omega] at h1 h2
    have hpos : 0 < (m + 1).multichoose (e + 2) := by
      rw [Nat.multichoose_eq]
      exact Nat.choose_pos (by omega)
    omega

private lemma comp_toHomeomorphSphere_mem_sphericalHarmonicSubmodule {d : ℕ}
    (ρ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (i : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) i) :
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)).comp
        ⟨Convex.toHomeomorphSphere ρ, (Convex.toHomeomorphSphere ρ).continuous⟩ ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin d) i := by
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2 with ⟨p, hp, hYp⟩
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r j ↦ (ρ (EuclideanSpace.single j 1)) r
  have hMx (x : EuclideanSpace ℝ (Fin d)) : M *ᵥ x.ofLp = (ρ x).ofLp := by
    have hx : x = ∑ j, x j • EuclideanSpace.single j 1 := by ext r; simp [Pi.single_apply]
    ext r
    have hrhs : (ρ x).ofLp r = ∑ j, x j * (ρ (EuclideanSpace.single j 1)).ofLp r := by
      conv_lhs => rw [hx, map_sum]; simp
    rw [hrhs]
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hMM : M * Mᵀ = 1 := by
    ext r k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply]
    have hc (a j : Fin d) : (ρ (EuclideanSpace.single j 1)).ofLp a =
        ⟪EuclideanSpace.single j 1, ρ.symm (EuclideanSpace.single a 1)⟫ := by
      rw [← ρ.inner_map_map _ (ρ.symm _), ρ.apply_symm_apply, EuclideanSpace.inner_single_right]
      simp
    simp_rw [hc r, hc k]
    have hb := (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner
      (ρ.symm (EuclideanSpace.single r 1)) (ρ.symm (EuclideanSpace.single k 1))
    simp only [EuclideanSpace.basisFun_apply] at hb
    have hsum : ∑ x, ⟪EuclideanSpace.single x 1, ρ.symm (EuclideanSpace.single r 1)⟫ *
          ⟪EuclideanSpace.single x 1, ρ.symm (EuclideanSpace.single k 1)⟫ =
        ∑ x, ⟪ρ.symm (EuclideanSpace.single r 1), EuclideanSpace.single x 1⟫ *
          ⟪EuclideanSpace.single x 1, ρ.symm (EuclideanSpace.single k 1)⟫ :=
      Finset.sum_congr rfl fun x _ ↦ by rw [real_inner_comm]
    rw [hsum, hb, ρ.symm.inner_map_map, EuclideanSpace.inner_single_left]
    simp
  refine MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr
    ⟨MvPolynomial.linearSubst M p, MvPolynomial.linearSubst_mem_harmonicSubmodule hMM hp, ?_⟩
  rw [← hYp]
  ext u
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, MvPolynomial.sphereEval_apply,
    Convex.toHomeomorphSphere_apply]
  exact (MvPolynomial.eval_linearSubst M u.val.ofLp p).trans
    (congrArg (MvPolynomial.eval · p) (hMx u.val))

private def goodQA (z : QuadraticAlgebra ℝ[X] (1 - Polynomial.X ^ 2) 0) (m : ℕ) : Prop :=
  z.re.natDegree ≤ m ∧ (z.im = 0 ∨ z.im.natDegree + 1 ≤ m)

private lemma goodQA_add {z w : QuadraticAlgebra ℝ[X] (1 - Polynomial.X ^ 2) 0} {m : ℕ}
    (hz : goodQA z m) (hw : goodQA w m) : goodQA (z + w) m := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le hz.1 hw.1), ?_⟩
  change z.im + w.im = 0 ∨ (z.im + w.im).natDegree + 1 ≤ m
  rcases hz.2 with hzim | hzim <;> rcases hw.2 with hwim | hwim
  · left; simp [hzim, hwim]
  · right; simpa [hzim] using hwim
  · right; simpa [hwim] using hzim
  · right
    have hle := Polynomial.natDegree_add_le z.im w.im
    omega

private lemma goodQA_mul {z w : QuadraticAlgebra ℝ[X] (1 - Polynomial.X ^ 2) 0} {m₁ m₂ : ℕ}
    (hz : goodQA z m₁) (hw : goodQA w m₂) : goodQA (z * w) (m₁ + m₂) := by
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hw1, hw2⟩ := hw
  have h1x2 : ((1 : ℝ[X]) - Polynomial.X ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  refine ⟨?_, ?_⟩
  · change (z.re * w.re + (1 - Polynomial.X ^ 2) * z.im * w.im).natDegree ≤ m₁ + m₂
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (add_le_add hz1 hw1)
    · rcases hz2 with hzim | hzim
      · simp [hzim]
      · rcases hw2 with hwim | hwim
        · simp [hwim]
        · have hm1 : ((1 - Polynomial.X ^ 2) * z.im).natDegree ≤ 2 + z.im.natDegree :=
            Polynomial.natDegree_mul_le.trans (add_le_add h1x2 le_rfl)
          have hm2 := Polynomial.natDegree_mul_le (p := (1 - Polynomial.X ^ 2) * z.im) (q := w.im)
          omega
  · change z.re * w.im + z.im * w.re + 0 * z.im * w.im = 0 ∨
      (z.re * w.im + z.im * w.re + 0 * z.im * w.im).natDegree + 1 ≤ m₁ + m₂
    rw [zero_mul, zero_mul, add_zero]
    have him1 : z.re * w.im = 0 ∨ (z.re * w.im).natDegree + 1 ≤ m₁ + m₂ := by
      rcases hw2 with hwim | hwim
      · left; simp [hwim]
      · right
        have := Polynomial.natDegree_mul_le (p := z.re) (q := w.im)
        omega
    have him2 : z.im * w.re = 0 ∨ (z.im * w.re).natDegree + 1 ≤ m₁ + m₂ := by
      rcases hz2 with hzim | hzim
      · left; simp [hzim]
      · right
        have := Polynomial.natDegree_mul_le (p := z.im) (q := w.re)
        omega
    rcases him1 with h1 | h1 <;> rcases him2 with h2 | h2
    · left; simp [h1, h2]
    · right; simpa [h1] using h2
    · right; simpa [h2] using h1
    · right
      have := Polynomial.natDegree_add_le (z.re * w.im) (z.im * w.re)
      omega

private lemma exists_poly_of_inner_invariant {d : ℕ} (hd : 2 ≤ d) (l : ℕ)
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (K : MvPolynomial.sphericalHarmonicSubmodule (Fin d) l)
    (hK_inv : ∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪x.1, u₀.1⟫ = ⟪y.1, u₀.1⟫ → (K : C(_, ℝ)) x = (K : C(_, ℝ)) y) :
    ∃ Q : ℝ[X], Q.natDegree ≤ l ∧
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (K : C(_, ℝ)) x = Q.eval ⟪x.1, u₀.1⟫ := by
  have he_ex : ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧ ⟪e, u₀.1⟫ = 0 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀.1)
    rw [finrank_euclideanSpace_fin,
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u₀]; norm_num))]
      at hsum
    obtain ⟨⟨v, hv⟩, hvnz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℝ (ℝ ∙ u₀.1)ᗮ by omega)
    refine ⟨‖v‖⁻¹ • v,
      by rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hvnz (Subtype.ext h))], ?_⟩
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      (Submodule.mem_orthogonal _ v).mp hv u₀.1 (Submodule.mem_span_singleton_self _), mul_zero]
  obtain ⟨e, he_norm, he_orth⟩ := he_ex
  obtain ⟨p, hp, hpeq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp K.2
  have hphom : p.IsHomogeneous l := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  let Φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] QuadraticAlgebra ℝ[X] (1 - Polynomial.X ^ 2) 0 :=
    MvPolynomial.aeval fun r : Fin d ↦
      (⟨Polynomial.C (u₀.1 r) * Polynomial.X, Polynomial.C (e r)⟩ :
        QuadraticAlgebra ℝ[X] (1 - Polynomial.X ^ 2) 0)
  have hg_const (c : ℝ) : goodQA (algebraMap ℝ _ c) 0 :=
    ⟨by change (Polynomial.C c).natDegree ≤ 0; simp, Or.inl rfl⟩
  have hg_gen (r : Fin d) : goodQA (Φ (MvPolynomial.X r)) 1 := by
    dsimp only [Φ]
    rw [MvPolynomial.aeval_X]
    exact ⟨Polynomial.natDegree_mul_le.trans (by simp), Or.inr (by simp)⟩
  have hg_pow {z : QuadraticAlgebra ℝ[X] (1 - Polynomial.X ^ 2) 0} {m : ℕ}
      (hz : goodQA z m) (n : ℕ) : goodQA (z ^ n) (n * m) := by
    induction n with
    | zero => simpa using hg_const 1
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact goodQA_mul ih hz
  have hΦp : goodQA (Φ p) l := by
    rw [show Φ p = ∑ s ∈ p.support, Φ (MvPolynomial.monomial s (p.coeff s)) by
      conv_lhs => rw [p.as_sum]; rw [map_sum]]
    refine Finset.sum_induction _ (fun z ↦ goodQA z l) (fun _ _ ↦ goodQA_add)
      ⟨by simp, Or.inl rfl⟩ fun s hs ↦ ?_
    have hsl : ∑ r ∈ s.support, s r = l := by
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using
        hphom (MvPolynomial.mem_support_iff.mp hs)
    have hprod : ∀ u : Finset (Fin d),
        goodQA (∏ r ∈ u, Φ (MvPolynomial.X r) ^ s r) (∑ r ∈ u, s r) := fun u ↦ by
      classical
      induction u using Finset.induction_on with
      | empty => simpa using hg_const 1
      | insert a u ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        simpa [mul_one] using goodQA_mul (hg_pow (hg_gen a) (s a)) ih
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
    have hprod_l : goodQA (s.prod fun r n ↦ Φ (MvPolynomial.X r ^ n)) l := by
      simpa [Finsupp.prod, map_pow, hsl] using hprod s.support
    simpa [zero_add] using goodQA_mul (hg_const (p.coeff s)) hprod_l
  let evalQA (t s : ℝ) (hs2 : s ^ 2 = 1 - t ^ 2) :
      QuadraticAlgebra ℝ[X] (1 - Polynomial.X ^ 2) 0 →+* ℝ :=
    { toFun z := z.re.eval t + s * z.im.eval t
      map_one' := by change (1 : ℝ[X]).eval t + s * (0 : ℝ[X]).eval t = 1; simp
      map_zero' := by change (0 : ℝ[X]).eval t + s * (0 : ℝ[X]).eval t = 0; simp
      map_add' z w := by
        change (z.re + w.re).eval t + s * (z.im + w.im).eval t = _
        simp only [Polynomial.eval_add]; ring
      map_mul' z w := by
        change (z.re * w.re + (1 - Polynomial.X ^ 2) * z.im * w.im).eval t +
          s * (z.re * w.im + z.im * w.re + 0 * z.im * w.im).eval t = _
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
        linear_combination -(z.im.eval t * w.im.eval t) * hs2 }
  have hevalQA (t s : ℝ) (hs2 : s ^ 2 = 1 - t ^ 2) :
      evalQA t s hs2 (Φ p) = MvPolynomial.eval (t • u₀.1 + s • e) p := by
    change ((evalQA t s hs2).comp Φ.toRingHom) p = (MvPolynomial.eval (t • u₀.1 + s • e)) p
    congr 1
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun r ↦ ?_)
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_C]
      dsimp only [Φ]
      rw [MvPolynomial.aeval_C]
      change (Polynomial.C c).eval t + s * (0 : ℝ[X]).eval t = c
      simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Φ,
        MvPolynomial.aeval_X, MvPolynomial.eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (Polynomial.C (u₀.1 r) * Polynomial.X).eval t + s * (Polynomial.C (e r)).eval t = _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  refine ⟨(Φ p).re, hΦp.1, fun x ↦ ?_⟩
  set t : ℝ := ⟪x.1, u₀.1⟫
  have ht_le : t ^ 2 ≤ 1 := by
    have habs : |t| ≤ 1 := by
      simpa [t, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere u₀] using
        abs_real_inner_le_norm x.1 u₀.1
    nlinarith [sq_abs t, abs_nonneg t]
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hpm (ε : ℝ) (hε : ε ^ 2 = 1) :
      (K : C(_, ℝ)) x = MvPolynomial.eval (t • u₀.1 + (ε * s) • e) p := by
    have hsq : ‖t • u₀.1 + (ε * s) • e‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_comm, he_orth, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_of_mem_sphere u₀, he_norm, mul_one, mul_one,
        sq_abs, sq_abs, mul_pow, hε, one_mul, hs2]; ring
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨t • u₀.1 + (ε * s) • e, mem_sphere_zero_iff_norm.mpr
        (by nlinarith [norm_nonneg (t • u₀.1 + (ε * s) • e)])⟩
    rw [hK_inv x v (by simp [t, v, inner_add_left, inner_smul_left, he_orth,
      norm_eq_of_mem_sphere u₀]), ← hpeq, MvPolynomial.sphereEval_apply]
  have hp1 := hpm 1 (by norm_num)
  have hp2 := hpm (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at hp1 hp2
  have he1 := hevalQA t s hs2
  have he2 := hevalQA t (-s) (by rw [neg_sq, hs2])
  change (K : C(_, ℝ)) x = ((Φ p).re).eval t
  have hsum_eval : evalQA t s hs2 (Φ p) + evalQA t (-s) (by rw [neg_sq, hs2]) (Φ p) =
      2 * ((Φ p).re).eval t := by
    change (((Φ p).re).eval t + s * ((Φ p).im).eval t) +
      (((Φ p).re).eval t + (-s) * ((Φ p).im).eval t) = _
    ring
  linarith

private lemma poly_eq_sum_sphericalGegenbauer {d : ℕ} (hd : 2 ≤ d) (l : ℕ) :
    ∀ Q : ℝ[X], Q.natDegree ≤ l →
      ∃ c : ℕ → ℝ,
        Q = ∑ k ∈ Finset.range (l + 1),
          Polynomial.C (c k) * Polynomial.sphericalGegenbauerPoly ℝ d k := by
  induction l with
  | zero =>
    intro Q hQ
    exact ⟨fun _ ↦ Q.coeff 0,
      by simpa using Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | succ m ih =>
    intro Q hQ
    have hlead : (Polynomial.sphericalGegenbauerPoly ℝ d (m + 1)).coeff (m + 1) ≠ 0 := by
      have hne : Polynomial.sphericalGegenbauerPoly ℝ d (m + 1) ≠ 0 := fun h ↦
        (one_ne_zero : (1 : ℝ) ≠ 0) <| by
          simpa [Polynomial.eval_one_sphericalGegenbauerPoly ℝ hd] using
            congrArg (Polynomial.eval (1 : ℝ)) h
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_sphericalGegenbauerPoly ℝ hd (m + 1)]
        at hlc
    set α : ℝ := Q.coeff (m + 1) / (Polynomial.sphericalGegenbauerPoly ℝ d (m + 1)).coeff (m + 1)
    set R : ℝ[X] := Q - Polynomial.C α * Polynomial.sphericalGegenbauerPoly ℝ d (m + 1)
    obtain ⟨c, hc⟩ := ih R (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkm : k = m + 1
      · subst hkm; dsimp only [α]; rw [div_mul_cancel₀ _ hlead, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ d (m + 1))
              (by omega)),
          mul_zero, sub_zero])
    refine ⟨fun k ↦ if k = m + 1 then α else c k, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    rw [show ∑ k ∈ Finset.range (m + 1), Polynomial.C (if k = m + 1 then α else c k) *
          Polynomial.sphericalGegenbauerPoly ℝ d k = R by
      rw [hc]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [show k ≠ m + 1 by have := Finset.mem_range.mp hk; omega]]
    dsimp only [R]; ring

private lemma eq_smul_zonalHarmonic_of_inner_invariant {d : ℕ} (hd : 2 ≤ d) (l : ℕ)
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (K : MvPolynomial.sphericalHarmonicSubmodule (Fin d) l)
    (hK_inv : ∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪x.1, u₀.1⟫ = ⟪y.1, u₀.1⟫ → (K : C(_, ℝ)) x = (K : C(_, ℝ)) y) :
    K = ((K : C(_, ℝ)) u₀ / (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ l) : ℝ)) •
      MvPolynomial.zonalHarmonic l u₀ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨Q, hQdeg, hQeval⟩ := exists_poly_of_inner_invariant hd l u₀ K hK_inv
  obtain ⟨c, hQsum⟩ := poly_eq_sum_sphericalGegenbauer hd l Q hQdeg
  have hfin_pos (k : ℕ) : (0 : ℝ) < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ k) :=
    Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos hd k)
  let a (k : ℕ) : ℝ := c k / (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ k) : ℝ)
  let zf (k : ℕ) : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
    (MvPolynomial.zonalHarmonic k u₀ : C(_, ℝ))
  have hzf_mem (k : ℕ) : zf k ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) k :=
    (MvPolynomial.zonalHarmonic k u₀).2
  let diff : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
    (K : C(_, ℝ)) - a l • zf l
  have hdiff_mem : diff ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) l :=
    Submodule.sub_mem _ K.2 (Submodule.smul_mem _ (a l) (hzf_mem l))
  have hdiff_eq : diff = ∑ k ∈ Finset.range l, a k • zf k := by
    ext x
    simp only [diff, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
      smul_eq_mul]
    have hK_x : (K : C(_, ℝ)) x = ∑ k ∈ Finset.range (l + 1), a k * zf k x := by
      rw [hQeval x, hQsum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      change c k * (Polynomial.sphericalGegenbauerPoly ℝ d k).eval ⟪x.1, u₀.1⟫ =
        a k * (MvPolynomial.zonalHarmonic k u₀ : C(_, ℝ)) x
      rw [InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hd k u₀ x]
      dsimp only [a]
      field_simp [(hfin_pos k).ne']
    rw [hK_x, Finset.sum_range_succ, add_sub_cancel_right]
  let toLpMap := ContinuousMap.toLp (E := ℝ) 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ
  have hinner_zero : ⟪toLpMap diff, toLpMap diff⟫ = 0 := by
    rw [show ⟪toLpMap diff, toLpMap diff⟫ =
      ⟪toLpMap diff, toLpMap (∑ k ∈ Finset.range l, a k • zf k)⟫ by rw [hdiff_eq],
      map_sum, inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [toLpMap.map_smul, inner_smul_right]
    have h0 : ⟪toLpMap diff, toLpMap (zf k)⟫ = 0 :=
      MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin d)
        (show l ≠ k by have := Finset.mem_range.mp hk; omega)
        ⟨toLpMap diff, MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr
          ⟨diff, hdiff_mem, rfl⟩⟩
        ⟨toLpMap (zf k), MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr
          ⟨zf k, hzf_mem k, rfl⟩⟩
    rw [h0, mul_zero]
  have hsub : MvPolynomial.sphericalHarmonicEquivLp l ⟨diff, hdiff_mem⟩ =
      MvPolynomial.sphericalHarmonicEquivLp l 0 := by
    rw [LinearEquiv.map_zero]
    ext1
    exact inner_self_eq_zero.mp hinner_zero
  have hK_al_coe : (K : C(_, ℝ)) = a l • zf l :=
    sub_eq_zero.mp (congrArg Subtype.val ((MvPolynomial.sphericalHarmonicEquivLp l).injective hsub))
  have hK_al : K = a l • MvPolynomial.zonalHarmonic l u₀ := Subtype.ext hK_al_coe
  have hKu0 : (K : C(_, ℝ)) u₀ =
      a l * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ l) : ℝ) := by
    have := congrArg (fun Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) l ↦
      (Y : C(_, ℝ)) u₀) hK_al
    simpa [MvPolynomial.zonalHarmonic_apply_self] using this
  have hal_eq : a l =
      (K : C(_, ℝ)) u₀ / (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ l) : ℝ) := by
    rw [hKu0, mul_div_cancel_right₀ _ (hfin_pos l).ne']
  rwa [← hal_eq]

private lemma apply_eq_of_sphereStabilizer_invariant {d : ℕ}
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (hf : ∀ τ : sphereStabilizer u₀, ∀ x, f (Convex.toHomeomorphSphere τ.1 x) = f x)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hxy : ⟪x.1, u₀.1⟫ = ⟪y.1, u₀.1⟫) : f x = f y := by
  set t : ℝ := ⟪x.1, u₀.1⟫
  set x' : EuclideanSpace ℝ (Fin d) := x.1 - t • u₀.1
  set y' : EuclideanSpace ℝ (Fin d) := y.1 - t • u₀.1
  have horth (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hw : ⟪w.1, u₀.1⟫ = t) :
      ⟪w.1 - t • u₀.1, u₀.1⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u₀, one_pow, mul_one, hw, sub_self]
  have hnorm_eq : ‖x'‖ = ‖y'‖ := by
    have hsq (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hw : ⟪w.1, u₀.1⟫ = t) :
        ‖w.1 - t • u₀.1‖ ^ 2 = 1 - t ^ 2 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere w, one_pow, inner_smul_right, hw, norm_smul,
        Real.norm_eq_abs, norm_eq_of_mem_sphere u₀, mul_one, sq_abs]; ring
    nlinarith [norm_nonneg x', norm_nonneg y', hsq x rfl, hsq y hxy.symm]
  let R := (ℝ ∙ (x' - y'))ᗮ.reflection
  have hRu0 : R u₀.1 = u₀.1 := Submodule.reflection_mem_subspace_eq_self <|
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [inner_sub_left, horth x rfl, horth y hxy.symm, sub_zero])
  have hRx : R x.1 = y.1 := by
    rw [show x.1 = t • u₀.1 + x' by dsimp only [x']; abel, map_add, map_smul, hRu0,
      Submodule.reflection_sub hnorm_eq]; dsimp only [y']; abel
  have hRx_sph : Convex.toHomeomorphSphere R x = y := Subtype.ext hRx
  rw [← hRx_sph]
  exact (hf ⟨R, (mem_sphereStabilizer_iff u₀).mpr hRu0⟩ x).symm

private noncomputable def zonalStabilizerAvg {d : ℕ} (i : ℕ)
    (b : OrthonormalBasis
      (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i))) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i))
    (u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hG : Convex.IsClosedOrthogonalSubgroup (sphereStabilizer u₀)) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin d) i :=
  ∑ j,
    (∫ g : sphereStabilizer u₀,
        ((MvPolynomial.sphericalHarmonicEquivLp i).symm (b j)).1
          (Convex.toHomeomorphSphere g.1 v₀) ∂hG.haarMeasure) •
      (MvPolynomial.sphericalHarmonicEquivLp i).symm (b j)

private lemma zonalStabilizerAvg_apply {d : ℕ} (i : ℕ)
    (b : OrthonormalBasis
      (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i))) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i))
    (u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hG : Convex.IsClosedOrthogonalSubgroup (sphereStabilizer u₀))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (zonalStabilizerAvg i b u₀ v₀ hG).1 x =
      ∫ g : sphereStabilizer u₀,
        (MvPolynomial.zonalHarmonic i (Convex.toHomeomorphSphere g.1 v₀)).1 x ∂hG.haarMeasure := by
  have : CompactSpace (sphereStabilizer u₀) := hG.compactSpace
  let Yb (j) : MvPolynomial.sphericalHarmonicSubmodule (Fin d) i :=
    (MvPolynomial.sphericalHarmonicEquivLp i).symm (b j)
  have hexp (g : sphereStabilizer u₀) :
      (MvPolynomial.zonalHarmonic i (Convex.toHomeomorphSphere g.1 v₀)).1 x =
        ∑ j, (Yb j).1 (Convex.toHomeomorphSphere g.1 v₀) * (Yb j).1 x := by
    rw [MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis i b
      (Convex.toHomeomorphSphere g.1 v₀) x]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [hexp]
  have hint_j (j) : Integrable
      (fun g : sphereStabilizer u₀ ↦
        (Yb j).1 (Convex.toHomeomorphSphere g.1 v₀) * (Yb j).1 x)
      hG.haarMeasure := by
    have hc : Continuous (fun g : sphereStabilizer u₀ ↦
        (Yb j).1 (Convex.toHomeomorphSphere g.1 v₀) * (Yb j).1 x) :=
      ((Yb j).1.continuous.comp
        (Convex.continuous_toHomeomorphSphere_prod.comp
          (continuous_subtype_val.prodMk continuous_const))).mul continuous_const
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  simp only [zonalStabilizerAvg, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Yb]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_mul_const _ _).symm

private lemma zonalStabilizerAvg_eq_smul {d : ℕ} (hd : 2 ≤ d) (i : ℕ)
    (b : OrthonormalBasis
      (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i))) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i))
    (u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hG : Convex.IsClosedOrthogonalSubgroup (sphereStabilizer u₀)) :
    zonalStabilizerAvg i b u₀ v₀ hG =
      (Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫ •
        MvPolynomial.zonalHarmonic i u₀ := by
  have : CompactSpace (sphereStabilizer u₀) := hG.compactSpace
  have hK_G_inv (τ : sphereStabilizer u₀)
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (zonalStabilizerAvg i b u₀ v₀ hG).1 (Convex.toHomeomorphSphere τ.1 x) =
        (zonalStabilizerAvg i b u₀ v₀ hG).1 x := by
    rw [zonalStabilizerAvg_apply, zonalStabilizerAvg_apply]
    have hstep (g : sphereStabilizer u₀) :
        (MvPolynomial.zonalHarmonic i (Convex.toHomeomorphSphere g.1 v₀)).1
            (Convex.toHomeomorphSphere τ.1 x) =
          (MvPolynomial.zonalHarmonic i
            (Convex.toHomeomorphSphere (τ⁻¹ * g).1 v₀)).1 x := by
      have h1 : Convex.toHomeomorphSphere τ.1 x = τ.1.unitSphereEquiv x := Subtype.ext (by simp)
      have h2 : Convex.toHomeomorphSphere g.1 v₀ =
          τ.1.unitSphereEquiv (Convex.toHomeomorphSphere (τ⁻¹ * g).1 v₀) :=
        Subtype.ext (by simp [← Convex.toHomeomorphSphere_symm])
      rw [h1, h2]
      exact MvPolynomial.zonalHarmonic_map_linearIsometryEquiv i τ.1 _ x
    simp_rw [hstep]
    exact integral_mul_left_eq_self (μ := hG.haarMeasure)
      (fun g : sphereStabilizer u₀ ↦
        (MvPolynomial.zonalHarmonic i (Convex.toHomeomorphSphere g.1 v₀)).1 x)
      τ⁻¹
  have hK_inner_inv :=
    apply_eq_of_sphereStabilizer_invariant u₀ (zonalStabilizerAvg i b u₀ v₀ hG).1 hK_G_inv
  have hKu0 : (zonalStabilizerAvg i b u₀ v₀ hG).1 u₀ =
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ i) : ℝ) *
        (Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫ := by
    rw [zonalStabilizerAvg_apply]
    have hconst (g : sphereStabilizer u₀) :
        (MvPolynomial.zonalHarmonic i (Convex.toHomeomorphSphere g.1 v₀)).1 u₀ =
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ i) : ℝ) *
            (Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫ := by
      rw [InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hd i
        (Convex.toHomeomorphSphere g.1 v₀) u₀]
      have hg_u0 : g.1 u₀.1 = u₀.1 := (mem_sphereStabilizer_iff u₀).mp g.2
      have hinner : ⟪u₀.1, (Convex.toHomeomorphSphere g.1 v₀).1⟫ = ⟪u₀.1, v₀.1⟫ := by
        change ⟪u₀.1, g.1 v₀.1⟫ = ⟪u₀.1, v₀.1⟫
        conv_lhs => rw [← hg_u0, g.1.inner_map_map]
      rw [hinner]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  have hK_eq :=
    eq_smul_zonalHarmonic_of_inner_invariant hd i u₀ (zonalStabilizerAvg i b u₀ v₀ hG) hK_inner_inv
  have hfin_ne : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_pos hd i).ne'
  change (zonalStabilizerAvg i b u₀ v₀ hG).1 u₀ = _ at hKu0
  rwa [hKu0, mul_div_cancel_left₀ _ hfin_ne] at hK_eq

private lemma integral_sphereStabilizer_sphericalHarmonic {d : ℕ} (hd : 2 ≤ d) (i : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) i)
    (u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hG : Convex.IsClosedOrthogonalSubgroup (sphereStabilizer u₀)) :
    ∫ g : sphereStabilizer u₀,
        (Y : C(_, ℝ)) (Convex.toHomeomorphSphere g.1 v₀) ∂hG.haarMeasure =
      (Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫ * (Y : C(_, ℝ)) u₀ := by
  have : CompactSpace (sphereStabilizer u₀) := hG.compactSpace
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis
      (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i))) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i)) :=
    ⟨stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) i)⟩
  let Yb (j) : MvPolynomial.sphericalHarmonicSubmodule (Fin d) i :=
    (MvPolynomial.sphericalHarmonicEquivLp i).symm (b j)
  have hKL2 : ∫ u, (zonalStabilizerAvg i b u₀ v₀ hG : C(_, ℝ)) u * (Y : C(_, ℝ)) u
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ∫ g : sphereStabilizer u₀,
        (Y : C(_, ℝ)) (Convex.toHomeomorphSphere g.1 v₀) ∂hG.haarMeasure := by
    rw [← MvPolynomial.inner_sphericalHarmonicEquivLp_eq_integral i
      (zonalStabilizerAvg i b u₀ v₀ hG) Y]
    have hK_lp : MvPolynomial.sphericalHarmonicEquivLp i (zonalStabilizerAvg i b u₀ v₀ hG) =
        ∑ j, (∫ g : sphereStabilizer u₀,
          (Yb j).1 (Convex.toHomeomorphSphere g.1 v₀) ∂hG.haarMeasure) • b j := by
      simp only [zonalStabilizerAvg, map_sum, map_smul, LinearEquiv.apply_symm_apply, Yb]
    have hY_exp : Y = ∑ j, ⟪b j, MvPolynomial.sphericalHarmonicEquivLp i Y⟫_ℝ • Yb j := by
      have h := congrArg (MvPolynomial.sphericalHarmonicEquivLp i).symm
        (b.sum_repr' (MvPolynomial.sphericalHarmonicEquivLp i Y))
      rw [LinearEquiv.symm_apply_apply, map_sum] at h
      simp only [map_smul] at h
      exact h.symm
    rw [hK_lp, sum_inner]
    conv_rhs => rw [hY_exp]
    have hsum_apply (g : sphereStabilizer u₀) :
        (∑ j, ⟪b j, MvPolynomial.sphericalHarmonicEquivLp i Y⟫_ℝ • Yb j :
            MvPolynomial.sphericalHarmonicSubmodule (Fin d) i).1
            (Convex.toHomeomorphSphere g.1 v₀) =
          ∑ j, ⟪b j, MvPolynomial.sphericalHarmonicEquivLp i Y⟫_ℝ *
            (Yb j).1 (Convex.toHomeomorphSphere g.1 v₀) := by
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ContinuousMap.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
    simp_rw [hsum_apply]
    have hint_j (j) : Integrable
        (fun g : sphereStabilizer u₀ ↦ ⟪b j, MvPolynomial.sphericalHarmonicEquivLp i Y⟫_ℝ *
          (Yb j).1 (Convex.toHomeomorphSphere g.1 v₀)) hG.haarMeasure := by
      have hc : Continuous (fun g : sphereStabilizer u₀ ↦
          ⟪b j, MvPolynomial.sphericalHarmonicEquivLp i Y⟫_ℝ *
            (Yb j).1 (Convex.toHomeomorphSphere g.1 v₀)) :=
        continuous_const.mul ((Yb j).1.continuous.comp
          (Convex.continuous_toHomeomorphSphere_prod.comp
            (continuous_subtype_val.prodMk continuous_const)))
      exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, integral_const_mul, mul_comm]
  rw [← hKL2, zonalStabilizerAvg_eq_smul hd i b u₀ v₀ hG]
  simp only [Submodule.coe_smul_of_tower, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul, MvPolynomial.integral_zonalHarmonic_mul]

private lemma integral_orthogonalHaarMeasure_sphericalHarmonic_mul_cont {d : ℕ}
    (hd : 2 ≤ d) (i : ℕ) (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) i)
    (ψ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ ρ, ψ (Convex.toHomeomorphSphere ρ u₀) * Y.1 (Convex.toHomeomorphSphere ρ v₀)
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) =
      (Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫ *
        ∫ u, ψ u * Y.1 u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have hG := isClosedOrthogonalSubgroup_sphereStabilizer u₀
  have : CompactSpace (sphereStabilizer u₀) := hG.compactSpace
  have hinvG (g : sphereStabilizer u₀) :
      ∫ ρ, ψ (Convex.toHomeomorphSphere ρ u₀) * Y.1 (Convex.toHomeomorphSphere ρ v₀)
          ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) =
        ∫ ρ, ψ (Convex.toHomeomorphSphere ρ u₀) *
          Y.1 (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀))
          ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) := by
    have hgu0 : Convex.toHomeomorphSphere g.1 u₀ = u₀ :=
      Subtype.ext ((mem_sphereStabilizer_iff u₀).mp g.2)
    have hmul_eq : (fun ρ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) ↦
        ψ (Convex.toHomeomorphSphere (ρ * g.1) u₀) * Y.1 (Convex.toHomeomorphSphere (ρ * g.1) v₀)) =
        fun ρ ↦ ψ (Convex.toHomeomorphSphere ρ u₀) *
          Y.1 (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀)) := by
      ext ρ; simp [hgu0]
    rw [← hmul_eq]
    exact (integral_mul_right_eq_self (μ := Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)))
      (fun ρ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) ↦
        ψ (Convex.toHomeomorphSphere ρ u₀) * Y.1 (Convex.toHomeomorphSphere ρ v₀)) g.1).symm
  have havg : ∫ ρ, ψ (Convex.toHomeomorphSphere ρ u₀) * Y.1 (Convex.toHomeomorphSphere ρ v₀)
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) =
      ∫ g : sphereStabilizer u₀, (∫ ρ, ψ (Convex.toHomeomorphSphere ρ u₀) *
        Y.1 (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀))
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))) ∂hG.haarMeasure := by
    simp_rw [← hinvG, integral_const, probReal_univ, one_smul]
  have hcont_joint : Continuous (Function.uncurry
      fun (g : sphereStabilizer u₀) (ρ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) ↦
        ψ (Convex.toHomeomorphSphere ρ u₀) *
          Y.1 (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀))) :=
    (ψ.continuous.comp (Convex.continuous_toHomeomorphSphere_prod.comp
      (continuous_snd.prodMk continuous_const))).mul
      (Y.1.continuous.comp (Convex.continuous_toHomeomorphSphere_prod.comp
        (continuous_snd.prodMk (Convex.continuous_toHomeomorphSphere_prod.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)))))
  rw [havg, integral_integral_swap_of_hasCompactSupport hcont_joint
    (HasCompactSupport.of_compactSpace _)]
  have hinner_rho (ρ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
      ∫ g : sphereStabilizer u₀, ψ (Convex.toHomeomorphSphere ρ u₀) *
          Y.1 (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀)) ∂hG.haarMeasure =
        (Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫ *
          (ψ (Convex.toHomeomorphSphere ρ u₀) * Y.1 (Convex.toHomeomorphSphere ρ u₀)) := by
    let Yρ : MvPolynomial.sphericalHarmonicSubmodule (Fin d) i :=
      ⟨Y.1.comp ⟨Convex.toHomeomorphSphere ρ, (Convex.toHomeomorphSphere ρ).continuous⟩,
        comp_toHomeomorphSphere_mem_sphericalHarmonicSubmodule ρ i Y⟩
    rw [integral_const_mul]
    change ψ (Convex.toHomeomorphSphere ρ u₀) *
      (∫ g : sphereStabilizer u₀, Yρ.1 (Convex.toHomeomorphSphere g.1 v₀) ∂hG.haarMeasure) = _
    rw [integral_sphereStabilizer_sphericalHarmonic hd i Yρ u₀ v₀ hG]
    change ψ (Convex.toHomeomorphSphere ρ u₀) *
      ((Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫ *
        Y.1 (Convex.toHomeomorphSphere ρ u₀)) = _
    ring
  simp_rw [hinner_rho, integral_const_mul]
  congr 1
  have hφ_meas : Measurable (fun ρ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) ↦
      Convex.toHomeomorphSphere ρ u₀) :=
    (Convex.continuous_toHomeomorphSphere_prod.comp
      (continuous_id.prodMk continuous_const)).measurable
  have hcont_prod : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ψ u * Y.1 u) := ψ.continuous.mul Y.1.continuous
  rw [← map_toHomeomorphSphere_orthogonalHaarMeasure (by omega) u₀,
    integral_map hφ_meas.aemeasurable hcont_prod.aestronglyMeasurable]

private lemma measurePreserving_sphereOrbit {d : ℕ} [NeZero d]
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    MeasurePreserving (fun ρ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) ↦
        Convex.toHomeomorphSphere ρ w)
      (Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  ⟨(Convex.continuous_toHomeomorphSphere_prod.comp
      (continuous_id.prodMk continuous_const)).measurable,
    map_toHomeomorphSphere_orthogonalHaarMeasure (NeZero.one_le) w⟩

private noncomputable def sphereOrbitPullbackLp {d : ℕ} [NeZero d]
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ 2 (Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sphereOrbit w)).toContinuousLinearMap

private lemma coeFn_sphereOrbitPullbackLp_toLp_cont {d : ℕ} [NeZero d]
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ψ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
    (sphereOrbitPullbackLp w
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ ψ) :
      (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) → ℝ) =ᵐ[
        Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))]
      fun ρ ↦ ψ (Convex.toHomeomorphSphere ρ w) :=
  (Lp.coeFn_compMeasurePreserving _ (measurePreserving_sphereOrbit w)).trans
    ((measurePreserving_sphereOrbit w).quasiMeasurePreserving.ae_eq_comp
      (ψ.coeFn_toAEEqFun (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))))

private lemma inner_sphereOrbitPullbackLp_sphericalHarmonic {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (i : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) i)
    (F : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    ⟪sphereOrbitPullbackLp u₀ F,
        sphereOrbitPullbackLp v₀
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ Y.1)⟫_ℝ =
      (Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫ *
        ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ Y.1, F⟫_ℝ := by
  set YLp : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ Y.1
  set L₁ : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) →L[ℝ] ℝ :=
    (innerSL ℝ (sphereOrbitPullbackLp v₀ YLp)).comp (sphereOrbitPullbackLp u₀) with hL₁_def
  set L₂ : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) →L[ℝ] ℝ :=
    ((Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫) • innerSL ℝ YLp with hL₂_def
  have hEq_on_cont (ψ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
      L₁ (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ ψ) =
        L₂ (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ ψ) := by
    rw [hL₁_def, hL₂_def]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hlhs :
        ⟪sphereOrbitPullbackLp v₀ YLp,
            sphereOrbitPullbackLp u₀
              (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ ψ)⟫_ℝ =
          ∫ ρ, ψ (Convex.toHomeomorphSphere ρ u₀) * Y.1 (Convex.toHomeomorphSphere ρ v₀)
            ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_sphereOrbitPullbackLp_toLp_cont v₀ Y.1,
        coeFn_sphereOrbitPullbackLp_toLp_cont u₀ ψ] with ρ hY hψ
      change (sphereOrbitPullbackLp u₀
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ ψ) :
        _ → ℝ) ρ * (sphereOrbitPullbackLp v₀ YLp : _ → ℝ) ρ = _
      rw [hψ, hY]
    have hrhs_inner :
        ⟪YLp, ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ ψ⟫_ℝ =
          ∫ u, ψ u * Y.1 u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Y.1.coeFn_toAEEqFun (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
        ψ.coeFn_toAEEqFun (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))] with u hY hψ
      change ψ.toAEEqFun (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) u *
        Y.1.toAEEqFun (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) u = _
      rw [hψ, hY]
    rw [hlhs, hrhs_inner]
    exact integral_orthogonalHaarMeasure_sphericalHarmonic_mul_cont hd i Y ψ u₀ v₀
  have hdense := ContinuousMap.toLp_denseRange ℝ
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (p := 2) ℝ ENNReal.ofNat_ne_top
  have hfun_eq : (L₁ : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) → ℝ) = L₂ :=
    hdense.equalizer L₁.continuous L₂.continuous (funext hEq_on_cont)
  rw [real_inner_comm]
  simpa [hL₁_def, hL₂_def] using congrFun hfun_eq F

private lemma coeFn_sphereOrbitPullbackLp_toLp {d : ℕ} [NeZero d]
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hf : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    (sphereOrbitPullbackLp w (hf.toLp f) :
        (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) → ℝ) =ᵐ[
        Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))]
      fun ρ ↦ f (Convex.toHomeomorphSphere ρ w) := by
  have h1 :
      (Lp.compMeasurePreserving _ (measurePreserving_sphereOrbit w) (hf.toLp f) :
        (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) → ℝ) =ᵐ[
          Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))]
      fun ρ ↦ f (Convex.toHomeomorphSphere ρ w) := by
    rw [Lp.toLp_compMeasurePreserving hf (measurePreserving_sphereOrbit w)]
    exact (hf.comp_measurePreserving (measurePreserving_sphereOrbit w)).coeFn_toLp
  exact h1

private lemma integral_orthogonalHaarMeasure_mul_eq_inner_pullback {d : ℕ} [NeZero d]
    (u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hf : MemLp f 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    ∫ ρ, f (Convex.toHomeomorphSphere ρ u₀) * f (Convex.toHomeomorphSphere ρ v₀)
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) =
      ⟪sphereOrbitPullbackLp u₀ (hf.toLp f), sphereOrbitPullbackLp v₀ (hf.toLp f)⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sphereOrbitPullbackLp_toLp u₀ hf,
    coeFn_sphereOrbitPullbackLp_toLp v₀ hf] with ρ hu hv
  change f (Convex.toHomeomorphSphere ρ u₀) * f (Convex.toHomeomorphSphere ρ v₀) =
    (sphereOrbitPullbackLp v₀ (hf.toLp f) : _ → ℝ) ρ *
      (sphereOrbitPullbackLp u₀ (hf.toLp f) : _ → ℝ) ρ
  rw [hu, hv, mul_comm]

private lemma hasSum_hilbertBasis_coeff_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : ℕ → Type*} [∀ i, Fintype (ι i)]
    (B : HilbertBasis (Σ i : ℕ, ι i) ℝ H) (F : H) (c : ℕ → ℝ) (g : H →L[ℝ] ℝ)
    (hg : ∀ i (m : ι i), g (B ⟨i, m⟩) = c i * ⟪B ⟨i, m⟩, F⟫_ℝ) :
    HasSum (fun i : ℕ ↦ c i * ∑ m : ι i, ⟪B ⟨i, m⟩, F⟫_ℝ ^ 2) (g F) := by
  have hrep := g.hasSum (B.hasSum_repr F)
  have hterm : (fun idx : Σ i : ℕ, ι i ↦ g ((B.repr F) idx • B idx)) =
      fun idx ↦ c idx.1 * ⟪B idx, F⟫_ℝ ^ 2 := by
    funext ⟨i, m⟩
    rw [map_smul, smul_eq_mul, B.repr_apply_apply, hg i m]
    ring
  rw [hterm] at hrep
  have hsigma := hrep.sigma fun i ↦ hasSum_fintype (fun m : ι i ↦ c i * ⟪B ⟨i, m⟩, F⟫_ℝ ^ 2)
  have hfiber : (fun i : ℕ ↦ ∑ m : ι i, c i * ⟪B ⟨i, m⟩, F⟫_ℝ ^ 2) =
      fun i : ℕ ↦ c i * ∑ m : ι i, ⟪B ⟨i, m⟩, F⟫_ℝ ^ 2 :=
    funext fun i ↦ (Finset.mul_sum _ _ _).symm
  rwa [hfiber] at hsigma

end CorrelationHelpers

/-- **Spherical harmonic bilinear correlation expansion**: for `2 ≤ d`, any unit vectors
$u_0, v_0 \in \mathbb{S}^{d-1}$, and any $f \in \mathcal{L}^2(\mu_{\mathbb{S}^{d-1}})$,
$$\int_{O(\mathbb{R}^d)} f(\rho u_0) f(\rho v_0)\,d\rho
  = \sum_{i = 0}^\infty P_{d, i}(\langle u_0, v_0 \rangle)\,\|f^{=i}\|_2^2.$$ -/
theorem integral_orthogonalHaarMeasure_mul_eq_tsum {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hf : MemLp f 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    ∫ ρ, f (Convex.toHomeomorphSphere ρ u₀) * f (Convex.toHomeomorphSphere ρ v₀)
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) =
      ∑' i : ℕ,
        (Polynomial.sphericalGegenbauerPoly ℝ d i).eval
            ⟪(u₀ : EuclideanSpace ℝ (Fin d)), (v₀ : EuclideanSpace ℝ (Fin d))⟫ *
          sphericalHarmonicProjNormSq d (hf.toLp f) i := by
  rw [integral_orthogonalHaarMeasure_mul_eq_inner_pullback u₀ v₀ hf]
  have hsum := hasSum_hilbertBasis_coeff_mul
    (MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin d)) (hf.toLp f)
    (fun i ↦ (Polynomial.sphericalGegenbauerPoly ℝ d i).eval ⟪u₀.1, v₀.1⟫)
    ((innerSL ℝ (sphereOrbitPullbackLp u₀ (hf.toLp f))).comp (sphereOrbitPullbackLp v₀))
    fun i m ↦ by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rcases MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mp
        (MvPolynomial.sphericalHarmonicHilbertBasis_mem ⟨i, m⟩) with ⟨Y, hY, hYeq⟩
      rw [← hYeq, inner_sphereOrbitPullbackLp_sphericalHarmonic hd u₀ v₀ i ⟨Y, hY⟩ (hf.toLp f)]
  have htsum := hsum.tsum_eq.symm
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at htsum
  simpa only [sphericalHarmonicProjNormSq_def] using htsum

end Papers.arxiv_2607_07991
