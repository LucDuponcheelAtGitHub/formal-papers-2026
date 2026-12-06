module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Alexa, "The Discrete Harmonic Center
   of a Quadrilateral", arXiv:2609.00917, https://arxiv.org/abs/2609.00917. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2609_00917.DataIndependence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Discrete Hopf Differential, Strict Convexity, and Uniqueness

Formalization of Section 5 of Marc Alexa's *"The Discrete Harmonic Center of a Quadrilateral"*
(`arXiv:2609.00917`), together with a non-vacuity benchmark quadrilateral (`unitDiamondQuad`):

* **Discrete Hopf differential and critical points**: the discrete Hopf differential
  `H(z) = ∑ k, τ_k (g_k + g_{k-1}) = i ∑ k, conj(e_k) g_k^2`, the real Fréchet derivative
  `D E_D^*(z; f)(v) = (1/2) Re(conj(H(z)) v)` (corresponding to `4 ∂_{z̄} E_D^* = H(z)`), and
  proportionality `∇E_D^*(z; f) = (nᵀ f)^2 ∇φ(z)`.
* **Convexity and uniqueness**: joint convexity of the unconstrained Dirichlet energy in `(z, u)`,
  convexity of `E_D^*(·; f)` and `φ` on `K`, and strict convexity of `E_D^*(·; f)` on `K` for all
  non-affine data `f`, yielding uniqueness of critical points and minimizers in `K`.
* **Concrete non-vacuity witness**: the unit diamond `(1, i, -1, -i)` with `0 ∈ K`, alternating
  `affineDep`, vanishing discrete Hopf differential at `0`, and global minimality at `0`.

## Main declarations

* `Papers.arxiv_2609_00917.hopfDiff`,
  `Papers.arxiv_2609_00917.sum_spokeCurrent_mul_add_triGrad`,
  `Papers.arxiv_2609_00917.hopfGradMap`,
  `Papers.arxiv_2609_00917.hasFDerivAt_dirichletEnergy`,
  `Papers.arxiv_2609_00917.hasFDerivAt_optEnergy_of_ne_zero`,
  `Papers.arxiv_2609_00917.hasFDerivAt_optEnergy`,
  `Papers.arxiv_2609_00917.wirtinger_optEnergy_eq_hopfDiff`,
  `Papers.arxiv_2609_00917.fderiv_optEnergy_eq_zero_iff_hopfDiff_eq_zero`,
  `Papers.arxiv_2609_00917.fderiv_optEnergy_eq_smul_fderiv_optScalarField`,
  `Papers.arxiv_2609_00917.hopfDiff_proportional`.
* `Papers.arxiv_2609_00917.convexOn_optEnergy`,
  `Papers.arxiv_2609_00917.convexOn_optScalarField`,
  `Papers.arxiv_2609_00917.convexOn_basePhi`,
  `Papers.arxiv_2609_00917.strictConvexOn_optEnergy`,
  `Papers.arxiv_2609_00917.strictConvexOn_optScalarField`,
  `Papers.arxiv_2609_00917.isMinOn_optEnergy_iff_hopfDiff_eq_zero`,
  `Papers.arxiv_2609_00917.unique_min_optEnergy_of_nonAffine`.
* `Papers.arxiv_2609_00917.unitDiamondQuad`,
  `Papers.arxiv_2609_00917.zero_mem_kernel_unitDiamondQuad`,
  `Papers.arxiv_2609_00917.affineDep_unitDiamondQuad`,
  `Papers.arxiv_2609_00917.hopfDiff_unitDiamondQuad_zero`,
  `Papers.arxiv_2609_00917.isMinOn_unitDiamondQuad_zero`.

## Source correspondence

* `rippa_insertion.tex` (Section 5):
  - `Proposition 2 / Eq. (19)`: `hopfDiff`, `sum_spokeCurrent_mul_add_triGrad`,
    `hasFDerivAt_optEnergy`, `wirtinger_optEnergy_eq_hopfDiff`,
    `fderiv_optEnergy_eq_zero_iff_hopfDiff_eq_zero`.
  - `Corollary 1`: `fderiv_optEnergy_eq_smul_fderiv_optScalarField`,
    `hopfDiff_proportional`, `hopfDiff_eq_zero_forall_of_nonAffine`.
  - `Proposition 3`: `convexOn_optEnergy`, `convexOn_optScalarField`, `convexOn_basePhi`,
    `strictConvexOn_optEnergy`, `strictConvexOn_optScalarField`,
    `isMinOn_optEnergy_iff_hopfDiff_eq_zero`, `unique_min_optEnergy_of_nonAffine`.

## Formalization Notes

None for Section 5.
-/

public section

open Complex Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2609_00917

private lemma im_conj_mul_det (u v : ℂ) :
    (star u * v).im = u.re * v.im - u.im * v.re := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma re_conj_mul_comm (u v : ℂ) : (star u * v).re = (star v * u).re := by
  rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star]

private lemma re_conj_mul_self_normSq (w : ℂ) : (star w * w).re = ‖w‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ### Section 5: Discrete Hopf Differential, Critical Points, Convexity, and Uniqueness -/

/-- The discrete Hopf differential `H(z) = ∑ k, τ_k (g_k + g_{k-1})` evaluated at `u = u^*(z; f)`.
-/
@[nolint defsWithUnderscore]
noncomputable def hopfDiff (Q : Polygon ℂ 4) (f : Fin 4 → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin 4, (spokeCurrent Q z (optValue Q z f) f k : ℂ) *
    (triGrad Q z (optValue Q z f) f k + triGrad Q z (optValue Q z f) f (k - 1))

/-- Definitional expansion of `hopfDiff`. -/
theorem hopfDiff_def (Q : Polygon ℂ 4) (f : Fin 4 → ℝ) (z : ℂ) :
    hopfDiff Q f z = ∑ k : Fin 4, (spokeCurrent Q z (optValue Q z f) f k : ℂ) *
      (triGrad Q z (optValue Q z f) f k + triGrad Q z (optValue Q z f) f (k - 1)) := by rfl

/-- Cyclic identity `∑ k, τ_k (g_k + g_{k-1}) = i ∑ k, conj(e_k) g_k^2`. -/
theorem sum_spokeCurrent_mul_add_triGrad (Q : Polygon ℂ 4) {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) :
    ∑ k : Fin 4, (spokeCurrent Q z u f k : ℂ) *
      (triGrad Q z u f k + triGrad Q z u f (k - 1)) =
      Complex.I * ∑ k : Fin 4, star (edgeVec Q k) * (triGrad Q z u f k) ^ 2 := by
  have hterm : ∀ k : Fin 4, (spokeCurrent Q z u f k : ℂ) *
      (triGrad Q z u f k + triGrad Q z u f (k - 1)) =
      -Complex.I * (star (spokeVec Q z k) * ((triGrad Q z u f k) ^ 2 -
        (triGrad Q z u f (k - 1)) ^ 2)) := fun k ↦ by
    have hτ := conj_spokeVec_mul_sub_triGrad u f (hA k) (hA (k - 1))
    have hτ' : (spokeCurrent Q z u f k : ℂ) =
        -Complex.I * (star (spokeVec Q z k) * (triGrad Q z u f k - triGrad Q z u f (k - 1))) := by
      rw [hτ]
      calc (spokeCurrent Q z u f k : ℂ)
          = (-Complex.I * Complex.I) * (spokeCurrent Q z u f k : ℂ) := by
            rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I * (Complex.I * (spokeCurrent Q z u f k : ℂ)) := by ring
    rw [hτ']; ring
  simp_rw [hterm, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have hshift : ∑ k : Fin 4, star (spokeVec Q z k) * (triGrad Q z u f (k - 1)) ^ 2 =
      ∑ k : Fin 4, star (spokeVec Q z (k + 1)) * (triGrad Q z u f k) ^ 2 :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin 4)) _ _ fun k ↦ by simp
  rw [hshift, ← Finset.sum_sub_distrib]
  have hdiff : ∑ k : Fin 4,
      (star (spokeVec Q z k) * (triGrad Q z u f k) ^ 2 -
        star (spokeVec Q z (k + 1)) * (triGrad Q z u f k) ^ 2) =
      -∑ k : Fin 4, star (edgeVec Q k) * (triGrad Q z u f k) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← spokeVec_succ_sub_spokeVec Q z k, star_sub]; ring
  rw [hdiff]; ring

/-- Edge-sum representation `H(z) = i ∑ k, conj(e_k) g_k^2` of the discrete Hopf differential. -/
theorem hopfDiff_eq_I_mul_sum_conj_edge_mul_sq {Q : Polygon ℂ 4} {z : ℂ} (f : Fin 4 → ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) :
    hopfDiff Q f z =
      Complex.I * ∑ k : Fin 4, star (edgeVec Q k) * (triGrad Q z (optValue Q z f) f k) ^ 2 :=
  sum_spokeCurrent_mul_add_triGrad Q (optValue Q z f) f hA

/-- Continuous `ℝ`-linear functional `v ↦ (1 / 2) Re(conj H * v)` dual to a complex vector `H`. -/
@[nolint defsWithUnderscore]
noncomputable def hopfGradMap (H : ℂ) : ℂ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star H))

/-- Evaluation of `hopfGradMap`. -/
@[simp]
theorem hopfGradMap_apply (H v : ℂ) :
    hopfGradMap H v = (1 / 2 : ℝ) * (star H * v).re := by rfl

private lemma hasFDerivAt_re_conj_mul (w z : ℂ) :
    HasFDerivAt (fun x : ℂ ↦ (star w * x).re)
      (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star w))) z :=
  (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star w))).hasFDerivAt

private lemma hasFDerivAt_normSq_comp {c : ℂ → ℂ} {c' : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hc : HasFDerivAt c c' z) :
    HasFDerivAt (fun x ↦ ‖c x‖ ^ 2)
      (2 • (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star (c z)))).comp c') z := by
  have hre := (Complex.reCLM.hasFDerivAt.comp z hc).fun_mul (Complex.reCLM.hasFDerivAt.comp z hc)
  have him := (Complex.imCLM.hasFDerivAt.comp z hc).fun_mul (Complex.imCLM.hasFDerivAt.comp z hc)
  have hfun : (fun x ↦ ‖c x‖ ^ 2) =
      fun x ↦ Complex.reCLM (c x) * Complex.reCLM (c x) +
        Complex.imCLM (c x) * Complex.imCLM (c x) := by
    ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
  rw [hfun]
  refine (hre.fun_add him).congr_fderiv (by
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Function.comp_apply]
    ring)

private lemma gradCoeff_hasFDerivAt (Q : Polygon ℂ 4) (u : ℝ) (f : Fin 4 → ℝ) (k : Fin 4)
    (z : ℂ) :
    HasFDerivAt (fun x ↦ gradCoeff Q x u f k)
      ((f k - f (k + 1)) • ContinuousLinearMap.id ℝ ℂ) z := by
  have hfun : (fun x ↦ gradCoeff Q x u f k) =
      fun x ↦ ((u : ℂ) * edgeVec Q k - (f k : ℂ) * Q (k + 1) + (f (k + 1) : ℂ) * Q k) +
        ((f k - f (k + 1)) • ContinuousLinearMap.id ℝ ℂ) x := by
    ext x
    simp only [gradCoeff_def, spokeVec_def, ContinuousLinearMap.id_apply, smul_apply,
      Complex.real_smul, Complex.ofReal_sub]
    ring
  rw [hfun]
  simpa using (hasFDerivAt_const
    ((u : ℂ) * edgeVec Q k - (f k : ℂ) * Q (k + 1) + (f (k + 1) : ℂ) * Q k) z).fun_add
    ((f k - f (k + 1)) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt

private lemma four_mul_triSignedArea_hasFDerivAt (Q : Polygon ℂ 4) (k : Fin 4) (z : ℂ) :
    HasFDerivAt (fun x ↦ 4 * triSignedArea Q x k)
      ((2 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star (Complex.I * edgeVec Q k))))
      z := by
  have hfun : (fun x ↦ 4 * triSignedArea Q x k) =
      fun x ↦ 2 * (star (Q k) * Q (k + 1)).im +
        2 * (star (Complex.I * edgeVec Q k) * x).re := by
    ext x
    have ha := two_mul_triSignedArea_affine Q x k
    have him : (star (edgeVec Q k) * x).im = (star (Complex.I * edgeVec Q k) * x).re := by
      simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      norm_num; ring
    linarith
  rw [hfun]
  simpa using (hasFDerivAt_const (2 * (star (Q k) * Q (k + 1)).im) z).fun_add
    ((hasFDerivAt_re_conj_mul (Complex.I * edgeVec Q k) z).const_mul 2)

/-- Complex Fréchet derivative of the unconstrained Dirichlet energy `z ↦ E_D(z, u; f)` for
fixed `u`. -/
theorem hasFDerivAt_dirichletEnergy {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) :
    HasFDerivAt (fun w ↦ dirichletEnergy Q w u f)
      (hopfGradMap (Complex.I * ∑ k : Fin 4, star (edgeVec Q k) * (triGrad Q z u f k) ^ 2)) z := by
  have hterm : ∀ k : Fin 4, HasFDerivAt
      (fun w ↦ ‖gradCoeff Q w u f k‖ ^ 2 / (4 * triSignedArea Q w k))
      (hopfGradMap (Complex.I * star (edgeVec Q k) * (triGrad Q z u f k) ^ 2)) z := fun k ↦ by
    have hc := hasFDerivAt_normSq_comp (gradCoeff_hasFDerivAt Q u f k z)
    have hd := four_mul_triSignedArea_hasFDerivAt Q k z
    have hDne : 4 * triSignedArea Q z k ≠ 0 := mul_ne_zero (by norm_num) (hA k)
    have hdiv := hc.fun_mul ((hasFDerivAt_inv hDne).comp z hd)
    have hfun : (fun w ↦ ‖gradCoeff Q w u f k‖ ^ 2 / (4 * triSignedArea Q w k)) =
        fun w ↦ ‖gradCoeff Q w u f k‖ ^ 2 * ((fun x ↦ x⁻¹) ∘ fun w ↦ 4 * triSignedArea Q w k) w :=
      funext fun w ↦ div_eq_mul_inv _ _
    rw [hfun]
    refine hdiv.congr_fderiv (by
      ext v
      simp only [hopfGradMap_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, Function.comp_apply]
      set A := triSignedArea Q z k; set c := gradCoeff Q z u f k
      set g := triGrad Q z u f k; set e := edgeVec Q k
      have hc_eq : c = -((2 * A : ℝ) : ℂ) * Complex.I * g := by
        have hg : g = Complex.I * c / (2 * (A : ℂ)) := triGrad_def Q z u f k
        have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hA k)
        rw [hg]
        calc c = (2 * (A : ℂ)) * (c / (2 * (A : ℂ))) := by field_simp [hAc]
          _ = -((2 * A : ℝ) : ℂ) * Complex.I * (Complex.I * c / (2 * (A : ℂ))) := by
              push_cast
              rw [show (2 * (A : ℂ)) * (c / (2 * (A : ℂ))) =
                (-(Complex.I * Complex.I)) * (2 * (A : ℂ)) * (c / (2 * (A : ℂ))) by
                rw [Complex.I_mul_I, neg_neg, one_mul]]
              ring
      have hnorm_c : ‖c‖ ^ 2 = 4 * A ^ 2 * ‖g‖ ^ 2 := by
        rw [hc_eq, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hfk : f k - f (k + 1) = -(star e * g).re := by
        linarith [re_conj_edgeVec_mul_triGrad (Q := Q) (z := z) u f (hA k)]
      have hre1 : (star c * ((f k - f (k + 1)) • v)).re =
          2 * A * (star e * g).re * (star (Complex.I * g) * v).re := by
        rw [Complex.real_smul, hc_eq]
        have hst : star (-((2 * A : ℝ) : ℂ) * Complex.I * g) =
            -((2 * A : ℝ) : ℂ) * star (Complex.I * g) := by
          simp only [mul_assoc, star_mul, Complex.star_def, map_neg, Complex.conj_ofReal]
          ring
        have hmul : -((2 * A : ℝ) : ℂ) * star (Complex.I * g) *
            (((f k - f (k + 1) : ℝ) : ℂ) * v) =
            (((-(2 * A * (f k - f (k + 1))) : ℝ) : ℂ)) * (star (Complex.I * g) * v) := by
          push_cast; ring
        rw [hst, hmul, Complex.re_ofReal_mul, hfk]; ring
      have halg : 2 * (star e * g).re * (star (Complex.I * g) * v).re -
          ‖g‖ ^ 2 * (star (Complex.I * e) * v).re =
          (star (Complex.I * star e * g ^ 2) * v).re := by
        rw [← re_conj_mul_self_normSq g]
        simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_conj,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, sq]
        ring
      rw [hnorm_c, hre1]
      have hAk : A ≠ 0 := hA k
      calc _ = (1 / 2 : ℝ) * (2 * (star e * g).re * (star (Complex.I * g) * v).re -
          ‖g‖ ^ 2 * (star (Complex.I * e) * v).re) := by field_simp [hAk]; ring
        _ = _ := congrArg ((1 / 2 : ℝ) * ·) halg)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k
  have hfun : (fun w ↦ dirichletEnergy Q w u f) =
      ∑ k : Fin 4, fun w ↦ ‖gradCoeff Q w u f k‖ ^ 2 / (4 * triSignedArea Q w k) := by
    ext w; simp [dirichletEnergy_def]
  rw [hfun]
  refine hsum.congr_fderiv (by
    ext v
    simp only [hopfGradMap_apply, sum_apply, Finset.mul_sum, star_sum, Finset.sum_mul,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring_nf)

/-- Differentiability of `z ↦ spokeWeight Q z k` whenever `A_k(z) ≠ 0` and `A_{k-1}(z) ≠ 0`. -/
theorem differentiableAt_spokeWeight {Q : Polygon ℂ 4} {z : ℂ} (k : Fin 4)
    (hAk : triSignedArea Q z k ≠ 0) (hAp : triSignedArea Q z (k - 1) ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ spokeWeight Q w k) z := by
  have hfun : (fun w ↦ spokeWeight Q w k) =
      fun w ↦ (star (edgeVec Q k) * spokeVec Q w (k + 1)).re * (4 * triSignedArea Q w k)⁻¹ +
        (star (-edgeVec Q (k - 1)) * spokeVec Q w (k - 1)).re *
          (4 * triSignedArea Q w (k - 1))⁻¹ := by
    ext w; rw [spokeWeight_def, div_eq_mul_inv, div_eq_mul_inv]
  rw [hfun]
  have hs : ∀ j, DifferentiableAt ℝ (fun w ↦ spokeVec Q w j) z := fun j ↦ by
    have : (fun w ↦ spokeVec Q w j) = fun w ↦ Q j - w := funext fun w ↦ spokeVec_def Q w j
    rw [this]; exact (differentiableAt_const _).sub differentiableAt_id
  have hnum1 : DifferentiableAt ℝ (fun w ↦ (star (edgeVec Q k) * spokeVec Q w (k + 1)).re) z :=
    (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ
      (star (edgeVec Q k)))).differentiableAt.comp z (hs (k + 1))
  have hnum2 : DifferentiableAt ℝ
      (fun w ↦ (star (-edgeVec Q (k - 1)) * spokeVec Q w (k - 1)).re) z :=
    (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ
      (star (-edgeVec Q (k - 1))))).differentiableAt.comp z (hs (k - 1))
  exact (hnum1.mul ((four_mul_triSignedArea_hasFDerivAt Q k z).differentiableAt.inv
      (mul_ne_zero (by norm_num) hAk))).add
    (hnum2.mul ((four_mul_triSignedArea_hasFDerivAt Q (k - 1) z).differentiableAt.inv
      (mul_ne_zero (by norm_num) hAp)))

/-- Differentiability of `z ↦ cotWeightSum Q z` when all triangle signed areas are nonzero. -/
theorem differentiableAt_cotWeightSum {Q : Polygon ℂ 4} {z : ℂ}
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ cotWeightSum Q w) z := by
  have hfun : (fun w ↦ cotWeightSum Q w) = fun w ↦ ∑ k : Fin 4, spokeWeight Q w k :=
    funext fun w ↦ cotWeightSum_def Q w
  rw [hfun]
  exact DifferentiableAt.fun_sum fun k _ ↦ differentiableAt_spokeWeight k (hA k) (hA (k - 1))

/-- Differentiability of `z ↦ optValue Q z f` when all triangle signed areas and `ℓ(z)` are
nonzero. -/
theorem differentiableAt_optValue {Q : Polygon ℂ 4} {z : ℂ} (f : Fin 4 → ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (hℓ : cotWeightSum Q z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ optValue Q w f) z := by
  have hfun : (fun w ↦ optValue Q w f) =
      fun w ↦ (∑ k : Fin 4, spokeWeight Q w k * f k) * (cotWeightSum Q w)⁻¹ :=
    funext fun w ↦ by rw [optValue_def, div_eq_mul_inv]
  rw [hfun]
  exact (DifferentiableAt.fun_sum fun k _ ↦
    (differentiableAt_spokeWeight k (hA k) (hA (k - 1))).mul (differentiableAt_const _)).mul
    ((differentiableAt_cotWeightSum hA).inv hℓ)

/-- Fréchet derivative of `z ↦ optEnergy Q z f` in terms of the discrete Hopf differential
`H(z)`: `D E_D^*(z; f)(v) = (1 / 2) Re(conj(H(z)) * v)`. -/
theorem hasFDerivAt_optEnergy_of_ne_zero {Q : Polygon ℂ 4} {z : ℂ} (f : Fin 4 → ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (hℓ : cotWeightSum Q z ≠ 0) :
    HasFDerivAt (fun w ↦ optEnergy Q w f) (hopfGradMap (hopfDiff Q f z)) z := by
  set u₀ := optValue Q z f
  have hopen_ell : {w : ℂ | cotWeightSum Q w ≠ 0} ∈ nhds z :=
    (differentiableAt_cotWeightSum hA).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hℓ)
  have hev : (fun w ↦ optEnergy Q w f) =ᶠ[nhds z]
      fun w ↦ dirichletEnergy Q w u₀ f - cotWeightSum Q w * (optValue Q w f - u₀) ^ 2 := by
    filter_upwards [hopen_ell] with w hw
    have hd := dirichletEnergy_eq_optEnergy_add (Q := Q) (z := w) u₀ f hw
    have hsq : (u₀ - optValue Q w f) ^ 2 = (optValue Q w f - u₀) ^ 2 := by ring
    linarith
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hd1 := hasFDerivAt_dirichletEnergy u₀ f hA
  rw [← hopfDiff_eq_I_mul_sum_conj_edge_mul_sq f hA] at hd1
  have hu_diff := differentiableAt_optValue f hA hℓ
  have hsq_deriv : HasFDerivAt (fun w ↦ (optValue Q w f - u₀) ^ 2) (0 : ℂ →L[ℝ] ℝ) z := by
    have hsub := hu_diff.hasFDerivAt.fun_sub (hasFDerivAt_const u₀ z)
    have hsq : (fun w ↦ (optValue Q w f - u₀) ^ 2) =
        fun w ↦ (optValue Q w f - u₀) * (optValue Q w f - u₀) := funext fun w ↦ sq _
    rw [hsq]
    exact (hsub.fun_mul hsub).congr_fderiv (by ext v; simp [u₀])
  have hprod_deriv : HasFDerivAt
      (fun w ↦ cotWeightSum Q w * (optValue Q w f - u₀) ^ 2) (0 : ℂ →L[ℝ] ℝ) z :=
    ((differentiableAt_cotWeightSum hA).hasFDerivAt.fun_mul hsq_deriv).congr_fderiv (by
      ext v; simp [u₀])
  exact (hd1.fun_sub hprod_deriv).congr_fderiv (by ext v; simp)

/-- Kernel specialization of `hasFDerivAt_optEnergy_of_ne_zero`. -/
theorem hasFDerivAt_optEnergy {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q) (f : Fin 4 → ℝ) :
    HasFDerivAt (fun w ↦ optEnergy Q w f) (hopfGradMap (hopfDiff Q f z)) z :=
  hasFDerivAt_optEnergy_of_ne_zero f (fun k ↦ (mem_kernel_iff.mp hz k).ne')
    (cotWeightSum_pos_of_mem_kernel hz).ne'

/-- Explicit formula for `fderiv ℝ (fun w ↦ optEnergy Q w f) z` on `kernel Q`. -/
theorem fderiv_optEnergy_eq {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q) (f : Fin 4 → ℝ) :
    fderiv ℝ (fun w ↦ optEnergy Q w f) z = hopfGradMap (hopfDiff Q f z) :=
  (hasFDerivAt_optEnergy hz f).fderiv

/-- Wirtinger identity `4 ∂_{z̄} E_D^*(z; f) = 2 (∂_x E_D^* + i ∂_y E_D^*) = H(z)` on `kernel Q`.
-/
theorem wirtinger_optEnergy_eq_hopfDiff {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q)
    (f : Fin 4 → ℝ) :
    2 * ((fderiv ℝ (fun w ↦ optEnergy Q w f) z 1 : ℂ) +
      Complex.I * (fderiv ℝ (fun w ↦ optEnergy Q w f) z Complex.I : ℂ)) = hopfDiff Q f z := by
  rw [fderiv_optEnergy_eq hz f, hopfGradMap_apply, hopfGradMap_apply]
  apply Complex.ext <;> simp

/-- Critical point characterization: for `z ∈ kernel Q`, `D E_D^*(z; f) = 0 ↔ H(z) = 0`. -/
theorem fderiv_optEnergy_eq_zero_iff_hopfDiff_eq_zero {Q : Polygon ℂ 4} {z : ℂ}
    (hz : z ∈ kernel Q) (f : Fin 4 → ℝ) :
    fderiv ℝ (fun w ↦ optEnergy Q w f) z = 0 ↔ hopfDiff Q f z = 0 := by
  rw [fderiv_optEnergy_eq hz f]
  constructor
  · intro h0
    have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (hopfDiff Q f z)) h0
    simp only [hopfGradMap_apply, re_conj_mul_self_normSq, zero_apply] at hv
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖hopfDiff Q f z‖, norm_nonneg (hopfDiff Q f z)])
  · intro hH; ext v; simp [hH]

/-- Differentiability of `optScalarField Q` at `z ∈ kernel Q`. -/
theorem hasFDerivAt_optScalarField {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q) :
    HasFDerivAt (optScalarField Q)
      (((dotProduct (affineDep Q) (affineDep Q)) ^ 2)⁻¹ •
        hopfGradMap (hopfDiff Q (affineDep Q) z)) z := by
  have hfun : optScalarField Q =
      fun w ↦ ((dotProduct (affineDep Q) (affineDep Q)) ^ 2)⁻¹ * optEnergy Q w (affineDep Q) :=
    funext fun w ↦ by rw [optScalarField_def, div_eq_inv_mul]
  rw [hfun]; exact (hasFDerivAt_optEnergy hz (affineDep Q)).const_mul _

/-- Differentiability of `basePhi Q w` at `z ∈ kernel Q`. -/
theorem hasFDerivAt_basePhi {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q) (w : ℂ) :
    HasFDerivAt (basePhi Q w)
      (((dotProduct (affineDep Q) (affineDep Q)) ^ 2)⁻¹ •
        hopfGradMap (hopfDiff Q (affineDep Q) z)) z := by
  have hfun : basePhi Q w = fun y ↦ optScalarField Q y - optScalarField Q w :=
    funext fun y ↦ basePhi_def Q w y
  rw [hfun]; exact (hasFDerivAt_optScalarField hz).sub_const (optScalarField Q w)

/-- Gradient proportionality: `∇E_D^*(z; f) = (nᵀ f)^2 ∇φ(z)` for every `z ∈ kernel Q` and
`f : Fin 4 → ℝ`. -/
theorem fderiv_optEnergy_eq_smul_fderiv_optScalarField {Q : Polygon ℂ 4} {z : ℂ}
    (hz : z ∈ kernel Q) (f : Fin 4 → ℝ) :
    fderiv ℝ (fun w ↦ optEnergy Q w f) z =
      (dotProduct (affineDep Q) f) ^ 2 • fderiv ℝ (optScalarField Q) z := by
  have hev : (fun w ↦ optEnergy Q w f) =ᶠ[nhds z]
      fun w ↦ dotProduct f (baseStiffnessMatrix Q z *ᵥ f) +
        (dotProduct (affineDep Q) f) ^ 2 * (optScalarField Q w - optScalarField Q z) := by
    filter_upwards [(isOpen_kernel Q).mem_nhds hz] with w hw
    rw [optEnergy_eq_baseQuadratic_add hw hz f, basePhi_def]; ring
  have hderiv : HasFDerivAt (fun w ↦ optEnergy Q w f)
      ((dotProduct (affineDep Q) f) ^ 2 • fderiv ℝ (optScalarField Q) z) z := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 := ((hasFDerivAt_optScalarField hz).sub_const (optScalarField Q z)).const_mul
      ((dotProduct (affineDep Q) f) ^ 2)
    have h2 := (hasFDerivAt_const (dotProduct f (baseStiffnessMatrix Q z *ᵥ f)) z).fun_add h1
    simpa [(hasFDerivAt_optScalarField hz).fderiv] using h2
  exact hderiv.fderiv

/-- Reference-point form of gradient proportionality: `∇E_D^*(z; f) = (nᵀ f)^2 ∇φ_w(z)`. -/
theorem fderiv_optEnergy_eq_smul_fderiv_basePhi {Q : Polygon ℂ 4} {z : ℂ}
    (hz : z ∈ kernel Q) (w : ℂ) (f : Fin 4 → ℝ) :
    fderiv ℝ (fun y ↦ optEnergy Q y f) z =
      (dotProduct (affineDep Q) f) ^ 2 • fderiv ℝ (basePhi Q w) z := by
  rw [fderiv_optEnergy_eq_smul_fderiv_optScalarField hz f,
    (hasFDerivAt_optScalarField hz).fderiv, (hasFDerivAt_basePhi hz w).fderiv]

/-- Proportionality of discrete Hopf differentials across corner data `f`:
`(nᵀ n)^2 H(z; f) = (nᵀ f)^2 H(z; n)` for `z ∈ kernel Q`. -/
theorem hopfDiff_proportional {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q) (f : Fin 4 → ℝ) :
    (dotProduct (affineDep Q) (affineDep Q)) ^ 2 • hopfDiff Q f z =
      (dotProduct (affineDep Q) f) ^ 2 • hopfDiff Q (affineDep Q) z := by
  have hf := wirtinger_optEnergy_eq_hopfDiff hz f
  rw [fderiv_optEnergy_eq_smul_fderiv_optScalarField hz f,
    (hasFDerivAt_optScalarField hz).fderiv] at hf
  rw [← hf]
  simp only [smul_apply, smul_eq_mul, hopfGradMap_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_inv]
  have hnn : dotProduct (affineDep Q) (affineDep Q) ≠ 0 :=
    (dotProduct_self_pos_of_ne_zero (affineDep_ne_zero_of_mem_kernel hz)).ne'
  have hnn_c : ((dotProduct (affineDep Q) (affineDep Q) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnn
  have hre : 2 * ((((dotProduct (affineDep Q) f) ^ 2 *
      (((dotProduct (affineDep Q) (affineDep Q)) ^ 2)⁻¹ *
        ((1 / 2 : ℝ) * (star (hopfDiff Q (affineDep Q) z) * 1).re))) : ℝ) : ℂ) +
      2 * Complex.I * ((((dotProduct (affineDep Q) f) ^ 2 *
      (((dotProduct (affineDep Q) (affineDep Q)) ^ 2)⁻¹ *
        ((1 / 2 : ℝ) * (star (hopfDiff Q (affineDep Q) z) * Complex.I).re))) : ℝ) : ℂ) =
      (((dotProduct (affineDep Q) (affineDep Q)) ^ 2 : ℝ) : ℂ)⁻¹ *
        (((dotProduct (affineDep Q) f ^ 2 : ℝ) : ℂ) * hopfDiff Q (affineDep Q) z) := by
    apply Complex.ext <;> simp <;> ring
  have hrewrite : ∀ x y : ℂ, 2 * (x + Complex.I * y) = 2 * x + 2 * Complex.I * y :=
    fun x y ↦ by ring
  push_cast at hre ⊢; rw [hrewrite, hre]; field_simp [hnn_c]

/-- For non-affine `f` and `z ∈ kernel Q`, `H(z; f) = 0 ↔ ∇φ(z) = 0`. -/
theorem hopfDiff_eq_zero_iff_fderiv_optScalarField_eq_zero {Q : Polygon ℂ 4} {z : ℂ}
    (hz : z ∈ kernel Q) {f : Fin 4 → ℝ} (hf : ¬ isAffineData Q f) :
    hopfDiff Q f z = 0 ↔ fderiv ℝ (optScalarField Q) z = 0 := by
  have hnf : dotProduct (affineDep Q) f ≠ 0 :=
    mt (isAffineData_iff_dotProduct_affineDep (affineDep_ne_zero_of_mem_kernel hz) f).mpr hf
  rw [← fderiv_optEnergy_eq_zero_iff_hopfDiff_eq_zero hz f,
    fderiv_optEnergy_eq_smul_fderiv_optScalarField hz f, smul_eq_zero,
    or_iff_right (pow_ne_zero 2 hnf)]

/-- If `H(z; f) = 0` at `z ∈ kernel Q` for one non-affine datum `f`, then `H(z; f') = 0` for
every datum `f' : Fin 4 → ℝ`. -/
theorem hopfDiff_eq_zero_forall_of_nonAffine {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q)
    {f : Fin 4 → ℝ} (hf : ¬ isAffineData Q f) (hH : hopfDiff Q f z = 0) (f' : Fin 4 → ℝ) :
    hopfDiff Q f' z = 0 := by
  have h0 : fderiv ℝ (optScalarField Q) z = 0 :=
    (hopfDiff_eq_zero_iff_fderiv_optScalarField_eq_zero hz hf).mp hH
  rw [← fderiv_optEnergy_eq_zero_iff_hopfDiff_eq_zero hz f',
    fderiv_optEnergy_eq_smul_fderiv_optScalarField hz f', h0, smul_zero]

/-- Elementary quadratic-over-linear convexity inequality and exact equality condition:
for `a, b > 0` and `s, t ≥ 0` with `s + t = 1`,
`‖s • v + t • w‖^2 / (s a + t b) ≤ s ‖v‖^2 / a + t ‖w‖^2 / b`, with difference
`s t ‖b • v - a • w‖^2 / (a b (s a + t b))`. -/
theorem div_normSq_convex_comb_sub (v w : ℂ) {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s * (‖v‖ ^ 2 / a) + t * (‖w‖ ^ 2 / b)) -
      ‖s • v + t • w‖ ^ 2 / (s * a + t * b) =
      s * t * ‖b • v - a • w‖ ^ 2 / (a * b * (s * a + t * b)) := by
  have hden : 0 < s * a + t * b := by
    rcases hs.eq_or_lt with rfl | hs'
    · simpa [show t = 1 by linarith] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' ha) (mul_nonneg ht hb.le)
  have hden2 : a * b * (s * a + t * b) ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hden.ne'
  have hlin : ∀ (α β : ℝ) (x y : ℂ), ‖α • x + β • y‖ ^ 2 =
      α ^ 2 * ‖x‖ ^ 2 + 2 * α * β * (star x * y).re + β ^ 2 * ‖y‖ ^ 2 := fun α β x y ↦ by
    have hsp : star (α • x + β • y) * (α • x + β • y) =
        ((α ^ 2 : ℝ) : ℂ) * (star x * x) + ((α * β : ℝ) : ℂ) * (star x * y + star y * x) +
          ((β ^ 2 : ℝ) : ℂ) * (star y * y) := by
      rw [star_add, Complex.real_smul, Complex.real_smul, star_mul', star_mul',
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]; push_cast; ring
    rw [← re_conj_mul_self_normSq, hsp, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_conj_mul_self_normSq,
      re_conj_mul_self_normSq, Complex.add_re, re_conj_mul_comm y x]; ring
  have hnorm2 : ‖b • v - a • w‖ ^ 2 =
      b ^ 2 * ‖v‖ ^ 2 - 2 * a * b * (star v * w).re + a ^ 2 * ‖w‖ ^ 2 := by
    rw [sub_eq_add_neg, ← neg_smul, hlin b (-a) v w]; ring
  field_simp [ha.ne', hb.ne', hden.ne', hden2]
  rw [hlin s t v w, hnorm2]
  have ht' : t = 1 - s := by linarith
  subst ht'; ring

private lemma term_convex_comb_le {Q : Polygon ℂ 4} {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ kernel Q)
    (hz₂ : z₂ ∈ kernel Q) (u₁ u₂ : ℝ) (f : Fin 4 → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (k : Fin 4) :
    ‖gradCoeff Q (s • z₁ + t • z₂) (s * u₁ + t * u₂) f k‖ ^ 2 /
        (4 * triSignedArea Q (s • z₁ + t • z₂) k) ≤
      s * (‖gradCoeff Q z₁ u₁ f k‖ ^ 2 / (4 * triSignedArea Q z₁ k)) +
        t * (‖gradCoeff Q z₂ u₂ f k‖ ^ 2 / (4 * triSignedArea Q z₂ k)) := by
  rw [gradCoeff_affine Q hst z₁ z₂ u₁ u₂ f k, triSignedArea_affine Q hst z₁ z₂ k]
  have ha : 0 < 4 * triSignedArea Q z₁ k := mul_pos (by norm_num) (mem_kernel_iff.mp hz₁ k)
  have hb : 0 < 4 * triSignedArea Q z₂ k := mul_pos (by norm_num) (mem_kernel_iff.mp hz₂ k)
  have hmul : 4 * (s * triSignedArea Q z₁ k + t * triSignedArea Q z₂ k) =
      s * (4 * triSignedArea Q z₁ k) + t * (4 * triSignedArea Q z₂ k) := by ring
  rw [hmul]
  have hdiff := div_normSq_convex_comb_sub (gradCoeff Q z₁ u₁ f k) (gradCoeff Q z₂ u₂ f k)
    ha hb hs ht hst
  have hden : 0 < s * (4 * triSignedArea Q z₁ k) + t * (4 * triSignedArea Q z₂ k) := by
    rcases hs.eq_or_lt with rfl | hs'
    · simpa [show t = 1 by linarith] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' ha) (mul_nonneg ht hb.le)
  have hnonneg : 0 ≤ s * t * ‖(4 * triSignedArea Q z₂ k) • gradCoeff Q z₁ u₁ f k -
      (4 * triSignedArea Q z₁ k) • gradCoeff Q z₂ u₂ f k‖ ^ 2 /
      (4 * triSignedArea Q z₁ k * (4 * triSignedArea Q z₂ k) *
        (s * (4 * triSignedArea Q z₁ k) + t * (4 * triSignedArea Q z₂ k))) := by positivity
  linarith

/-- Joint convexity of `dirichletEnergy Q · · f` on `kernel Q × ℝ`. -/
theorem dirichletEnergy_convex_comb {Q : Polygon ℂ 4} {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ kernel Q)
    (hz₂ : z₂ ∈ kernel Q) (u₁ u₂ : ℝ) (f : Fin 4 → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) :
    dirichletEnergy Q (s • z₁ + t • z₂) (s * u₁ + t * u₂) f ≤
      s * dirichletEnergy Q z₁ u₁ f + t * dirichletEnergy Q z₂ u₂ f := by
  rw [dirichletEnergy_def, dirichletEnergy_def, dirichletEnergy_def, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ term_convex_comb_le hz₁ hz₂ u₁ u₂ f hs ht hst k

/-- For every `f : Fin 4 → ℝ`, `z ↦ E_D^*(z; f)` is convex on `kernel Q`. -/
theorem convexOn_optEnergy (Q : Polygon ℂ 4) (f : Fin 4 → ℝ) :
    ConvexOn ℝ (kernel Q) (fun z ↦ optEnergy Q z f) := by
  refine ⟨convex_kernel Q, fun z₁ hz₁ z₂ hz₂ s t hs ht hst ↦ ?_⟩
  have hz := convex_kernel Q hz₁ hz₂ hs ht hst
  set u₁ := optValue Q z₁ f; set u₂ := optValue Q z₂ f
  have hmin := (optValue_unique_min f (cotWeightSum_pos_of_mem_kernel hz) (s * u₁ + t * u₂)).1
  simpa only [optEnergy_def, smul_eq_mul] using
    hmin.trans (dirichletEnergy_convex_comb hz₁ hz₂ u₁ u₂ f hs ht hst)

/-- `optScalarField Q` is convex on `kernel Q`. -/
theorem convexOn_optScalarField (Q : Polygon ℂ 4) :
    ConvexOn ℝ (kernel Q) (optScalarField Q) := by
  have hfun : optScalarField Q =
      fun z ↦ ((dotProduct (affineDep Q) (affineDep Q)) ^ 2)⁻¹ * optEnergy Q z (affineDep Q) :=
    funext fun z ↦ by rw [optScalarField_def, div_eq_inv_mul]
  rw [hfun]; exact (convexOn_optEnergy Q (affineDep Q)).smul (inv_nonneg.mpr (sq_nonneg _))

/-- For every reference point `w : ℂ`, `basePhi Q w` is convex on `kernel Q`. -/
theorem convexOn_basePhi (Q : Polygon ℂ 4) (w : ℂ) :
    ConvexOn ℝ (kernel Q) (basePhi Q w) := by
  have hfun : basePhi Q w = optScalarField Q - fun _ ↦ optScalarField Q w :=
    funext fun y ↦ basePhi_def Q w y
  rw [hfun]; exact (convexOn_optScalarField Q).sub (concaveOn_const _ (convex_kernel Q))

/-- Equivalence of convexity of `E_D^*(·; f)` for all `f` and convexity of `optScalarField Q`
on `kernel Q`. -/
theorem convexOn_optEnergy_iff_convexOn_optScalarField (Q : Polygon ℂ 4) :
    (∀ f : Fin 4 → ℝ, ConvexOn ℝ (kernel Q) (fun z ↦ optEnergy Q z f)) ↔
      ConvexOn ℝ (kernel Q) (optScalarField Q) :=
  ⟨fun _ ↦ convexOn_optScalarField Q, fun _ f ↦ convexOn_optEnergy Q f⟩

private lemma not_adjacent_collinear_on_line {Q : Polygon ℂ 4} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ kernel Q) (hne : z₁ ≠ z₂) (k : Fin 4)
    (hk : (star (z₂ - z₁) * (Q k - z₁)).im = 0)
    (hk1 : (star (z₂ - z₁) * (Q (k + 1) - z₁)).im = 0) : False := by
  set d := z₂ - z₁; set a := Q k - z₁; set b := Q (k + 1) - z₁
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd2 : d.re ^ 2 + d.im ^ 2 ≠ 0 := fun h0 ↦ hd (Complex.ext
    (by simp only [Complex.zero_re]; nlinarith [sq_nonneg d.re, sq_nonneg d.im])
    (by simp only [Complex.zero_im]; nlinarith [sq_nonneg d.re, sq_nonneg d.im]))
  have him_a : d.re * a.im - d.im * a.re = 0 := by rw [← im_conj_mul_det]; exact hk
  have him_b : d.re * b.im - d.im * b.re = 0 := by rw [← im_conj_mul_det]; exact hk1
  have hdet : (d.re ^ 2 + d.im ^ 2) * (a.re * b.im - a.im * b.re) = 0 := by
    linear_combination (d.re * a.re + d.im * a.im) * him_b -
      (d.re * b.re + d.im * b.im) * him_a
  have harea : triSignedArea Q z₁ k = 0 := by
    rw [triSignedArea_def, spokeVec_def, spokeVec_def, im_conj_mul_det]
    have hab : a.re * b.im - a.im * b.re = 0 := (mul_eq_zero.mp hdet).resolve_left hd2
    change (1 / 2 : ℝ) * (a.re * b.im - a.im * b.re) = 0; rw [hab, mul_zero]
  exact (mem_kernel_iff.mp hz₁ k).ne' harea

private lemma triGrad_eq_of_opposite_jumps {Q : Polygon ℂ 4} {z₁ : ℂ} (hz₁ : z₁ ∈ kernel Q)
    (u₁ : ℝ) (f : Fin 4 → ℝ) (hsum_τ : ∑ k : Fin 4, spokeCurrent Q z₁ u₁ f k = 0)
    (i₀ : Fin 4) (hQ : Q (i₀ + 2) - Q i₀ ≠ 0)
    (ha : triGrad Q z₁ u₁ f (i₀ + 1) = triGrad Q z₁ u₁ f i₀)
    (hb : triGrad Q z₁ u₁ f (i₀ + 3) = triGrad Q z₁ u₁ f (i₀ + 2)) :
    triGrad Q z₁ u₁ f i₀ = triGrad Q z₁ u₁ f (i₀ + 2) := by
  let g := triGrad Q z₁ u₁ f
  have hτ_zero : ∀ j : Fin 4, g j = g (j - 1) → spokeCurrent Q z₁ u₁ f j = 0 := fun j hj ↦ by
    rw [spokeCurrent_def]; change (star (spokeVec Q z₁ j) * (g j - g (j - 1))).im = 0
    rw [hj, sub_self, mul_zero, Complex.zero_im]
  have hi₃_prev : i₀ + 3 - 1 = i₀ + 2 := by fin_cases i₀ <;> rfl
  have hi₀_prev : i₀ - 1 = i₀ + 3 := by fin_cases i₀ <;> rfl
  have hi₂_prev : i₀ + 2 - 1 = i₀ + 1 := by fin_cases i₀ <;> rfl
  have hτ1 : spokeCurrent Q z₁ u₁ f (i₀ + 1) = 0 :=
    hτ_zero (i₀ + 1) (by simpa [add_sub_cancel_right] using ha)
  have hτ3 : spokeCurrent Q z₁ u₁ f (i₀ + 3) = 0 := hτ_zero (i₀ + 3) (by rw [hi₃_prev]; exact hb)
  have hsum_rot : ∑ k : Fin 4, spokeCurrent Q z₁ u₁ f k =
      spokeCurrent Q z₁ u₁ f i₀ + spokeCurrent Q z₁ u₁ f (i₀ + 1) +
        spokeCurrent Q z₁ u₁ f (i₀ + 2) + spokeCurrent Q z₁ u₁ f (i₀ + 3) := by
    rw [← Fintype.sum_equiv (Equiv.addRight i₀) _ _ fun _ ↦ rfl, Fin.sum_univ_four]
    simp [add_comm, add_assoc]
  rw [hsum_rot, hτ1, hτ3, add_zero, add_zero] at hsum_τ
  have hc0 := conj_spokeVec_mul_sub_triGrad (Q := Q) (z := z₁) u₁ f (k := i₀)
    (mem_kernel_iff.mp hz₁ i₀).ne' (mem_kernel_iff.mp hz₁ (i₀ - 1)).ne'
  have hc2 := conj_spokeVec_mul_sub_triGrad (Q := Q) (z := z₁) u₁ f (k := i₀ + 2)
    (mem_kernel_iff.mp hz₁ (i₀ + 2)).ne' (mem_kernel_iff.mp hz₁ (i₀ + 2 - 1)).ne'
  rw [spokeVec_def] at hc0 hc2
  rw [hi₀_prev, hb] at hc0; rw [hi₂_prev, ha] at hc2
  have hτ2_eq : spokeCurrent Q z₁ u₁ f (i₀ + 2) = -spokeCurrent Q z₁ u₁ f i₀ := by linarith
  rw [hτ2_eq, Complex.ofReal_neg, mul_neg] at hc2
  have hsub : star (Q (i₀ + 2) - Q i₀) * (g i₀ - g (i₀ + 2)) = 0 := by
    rw [show Q (i₀ + 2) - Q i₀ = (Q (i₀ + 2) - z₁) - (Q i₀ - z₁) by ring, star_sub, sub_mul]
    calc star (Q (i₀ + 2) - z₁) * (g i₀ - g (i₀ + 2)) - star (Q i₀ - z₁) * (g i₀ - g (i₀ + 2))
        = -(star (Q (i₀ + 2) - z₁) * (g (i₀ + 2) - g i₀)) -
            star (Q i₀ - z₁) * (g i₀ - g (i₀ + 2)) := by ring
      _ = 0 := by rw [hc2, hc0]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (star_ne_zero.mpr hQ))

private lemma triGrad_eq_of_optEnergy_comb_eq {Q : Polygon ℂ 4} {f : Fin 4 → ℝ}
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ kernel Q) (hz₂ : z₂ ∈ kernel Q) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (heq : optEnergy Q (s • z₁ + t • z₂) f = s * optEnergy Q z₁ f + t * optEnergy Q z₂ f) :
    ∀ k : Fin 4, triGrad Q z₁ (optValue Q z₁ f) f k = triGrad Q z₂ (optValue Q z₂ f) f k := by
  have hz := convex_kernel Q hz₁ hz₂ hs.le ht.le hst
  set u₁ := optValue Q z₁ f; set u₂ := optValue Q z₂ f
  have hmin := (optValue_unique_min f (cotWeightSum_pos_of_mem_kernel hz) (s * u₁ + t * u₂)).1
  have hconv := dirichletEnergy_convex_comb hz₁ hz₂ u₁ u₂ f hs.le ht.le hst
  have hcomb_eq : dirichletEnergy Q (s • z₁ + t • z₂) (s * u₁ + t * u₂) f =
      s * dirichletEnergy Q z₁ u₁ f + t * dirichletEnergy Q z₂ u₂ f := by
    have hE1 : dirichletEnergy Q z₁ u₁ f = optEnergy Q z₁ f := (optEnergy_def Q z₁ f).symm
    have hE2 : dirichletEnergy Q z₂ u₂ f = optEnergy Q z₂ f := (optEnergy_def Q z₂ f).symm
    exact le_antisymm hconv (by rw [hE1, hE2]; linarith)
  have hterm_eq : ∀ k : Fin 4,
      ‖gradCoeff Q (s • z₁ + t • z₂) (s * u₁ + t * u₂) f k‖ ^ 2 /
        (4 * triSignedArea Q (s • z₁ + t • z₂) k) =
      s * (‖gradCoeff Q z₁ u₁ f k‖ ^ 2 / (4 * triSignedArea Q z₁ k)) +
        t * (‖gradCoeff Q z₂ u₂ f k‖ ^ 2 / (4 * triSignedArea Q z₂ k)) := by
    have hsum_eq : ∑ k : Fin 4,
        (s * (‖gradCoeff Q z₁ u₁ f k‖ ^ 2 / (4 * triSignedArea Q z₁ k)) +
          t * (‖gradCoeff Q z₂ u₂ f k‖ ^ 2 / (4 * triSignedArea Q z₂ k)) -
        ‖gradCoeff Q (s • z₁ + t • z₂) (s * u₁ + t * u₂) f k‖ ^ 2 /
          (4 * triSignedArea Q (s • z₁ + t • z₂) k)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← dirichletEnergy_def, ← dirichletEnergy_def, ← dirichletEnergy_def, hcomb_eq, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (term_convex_comb_le hz₁ hz₂ u₁ u₂ f hs.le ht.le hst k)).mp hsum_eq
    intro k; exact (sub_eq_zero.mp (h0 k (Finset.mem_univ k))).symm
  intro k
  have ha : 0 < 4 * triSignedArea Q z₁ k := mul_pos (by norm_num) (mem_kernel_iff.mp hz₁ k)
  have hb : 0 < 4 * triSignedArea Q z₂ k := mul_pos (by norm_num) (mem_kernel_iff.mp hz₂ k)
  have hdiff := div_normSq_convex_comb_sub (gradCoeff Q z₁ u₁ f k) (gradCoeff Q z₂ u₂ f k)
    ha hb hs.le ht.le hst
  have hden : 0 < s * (4 * triSignedArea Q z₁ k) + t * (4 * triSignedArea Q z₂ k) :=
    add_pos (mul_pos hs ha) (mul_pos ht hb)
  have heq_k := hterm_eq k
  rw [gradCoeff_affine Q hst z₁ z₂ u₁ u₂ f k, triSignedArea_affine Q hst z₁ z₂ k] at heq_k
  rw [show 4 * (s * triSignedArea Q z₁ k + t * triSignedArea Q z₂ k) =
      s * (4 * triSignedArea Q z₁ k) + t * (4 * triSignedArea Q z₂ k) by ring] at heq_k
  rw [heq_k, sub_self] at hdiff
  have hdiv0 := div_eq_zero_iff.mp hdiff.symm
  have hnum_zero := hdiv0.resolve_right (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hden.ne')
  have hnorm0 : ‖(4 * triSignedArea Q z₂ k) • gradCoeff Q z₁ u₁ f k -
      (4 * triSignedArea Q z₁ k) • gradCoeff Q z₂ u₂ f k‖ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum_zero).resolve_left (mul_pos hs ht).ne')
  have hc_rel' : ((4 * triSignedArea Q z₂ k : ℝ) : ℂ) * gradCoeff Q z₁ u₁ f k =
      ((4 * triSignedArea Q z₁ k : ℝ) : ℂ) * gradCoeff Q z₂ u₂ f k := by
    simpa [Complex.real_smul] using sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  rw [triGrad_def, triGrad_def]
  have hA1' : (triSignedArea Q z₁ k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mem_kernel_iff.mp hz₁ k).ne'
  have hA2' : (triSignedArea Q z₂ k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mem_kernel_iff.mp hz₂ k).ne'
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hA1') (mul_ne_zero two_ne_zero hA2')]
  push_cast at hc_rel'
  linear_combination (Complex.I / 2) * hc_rel'

/-- Strict convexity of `z ↦ E_D^*(z; f)` on `kernel Q` whenever `f` is non-affine. -/
theorem strictConvexOn_optEnergy {Q : Polygon ℂ 4} {f : Fin 4 → ℝ} (hf : ¬ isAffineData Q f) :
    StrictConvexOn ℝ (kernel Q) (fun z ↦ optEnergy Q z f) := by
  refine ⟨convex_kernel Q, fun z₁ hz₁ z₂ hz₂ hne s t hs ht hst ↦ ?_⟩
  refine lt_of_le_of_ne ((convexOn_optEnergy Q f).2 hz₁ hz₂ hs.le ht.le hst) fun heq ↦ ?_
  simp only [smul_eq_mul] at heq
  have hgrad_eq := triGrad_eq_of_optEnergy_comb_eq hz₁ hz₂ hs ht hst heq
  set u₁ := optValue Q z₁ f; set u₂ := optValue Q z₂ f
  let g := triGrad Q z₁ u₁ f
  have hjump_eq_zero : ∀ k : Fin 4, (star (z₂ - z₁) * (Q k - z₁)).im ≠ 0 →
      g k = g (k - 1) := fun k hcol ↦ by
    have hre1 : (star (Q k - z₁) * (g k - g (k - 1))).re = 0 := by
      rw [mul_sub, Complex.sub_re]
      have a1 := re_conj_spokeVec_mul_triGrad (Q := Q) (z := z₁) u₁ f (mem_kernel_iff.mp hz₁ k).ne'
      have a2 := re_conj_spokeVec_mul_triGrad_prev (Q := Q) (z := z₁) u₁ f
        (mem_kernel_iff.mp hz₁ (k - 1)).ne'
      rw [spokeVec_def] at a1 a2
      change (star (Q k - z₁) * g k).re = f k - u₁ at a1
      change (star (Q k - z₁) * g (k - 1)).re = f k - u₁ at a2
      linarith
    have hre2 : (star (Q k - z₂) * (g k - g (k - 1))).re = 0 := by
      rw [mul_sub, Complex.sub_re]
      have a1 := re_conj_spokeVec_mul_triGrad (Q := Q) (z := z₂) u₂ f (mem_kernel_iff.mp hz₂ k).ne'
      have a2 := re_conj_spokeVec_mul_triGrad_prev (Q := Q) (z := z₂) u₂ f
        (mem_kernel_iff.mp hz₂ (k - 1)).ne'
      rw [spokeVec_def] at a1 a2
      change (star (Q k - z₂) * triGrad Q z₂ u₂ f k).re = f k - u₂ at a1
      change (star (Q k - z₂) * triGrad Q z₂ u₂ f (k - 1)).re = f k - u₂ at a2
      rw [← hgrad_eq k] at a1; rw [← hgrad_eq (k - 1)] at a2
      change (star (Q k - z₂) * g k).re = f k - u₂ at a1
      change (star (Q k - z₂) * g (k - 1)).re = f k - u₂ at a2
      linarith
    have hre_d : (star (z₂ - z₁) * (g k - g (k - 1))).re = 0 := by
      rw [show z₂ - z₁ = (Q k - z₁) - (Q k - z₂) by ring, star_sub, sub_mul, Complex.sub_re,
        hre1, hre2, sub_zero]
    exact sub_eq_zero.mp (eq_zero_of_re_conj_mul_eq_zero hcol hre_d hre1)
  have hQ20 : Q 2 - Q 0 ≠ 0 := fun h0 ↦ by
    have hp := quadSignedArea_pos_of_mem_kernel hz₁
    rw [quadSignedArea_def, h0, star_zero, zero_mul, Complex.zero_im, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hQ31 : Q 3 - Q 1 ≠ 0 := fun h0 ↦ by
    have hp := quadSignedArea_pos_of_mem_kernel hz₁
    rw [quadSignedArea_def, h0, mul_zero, Complex.zero_im, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hsum_τ := (sum_spokeCurrent_eq_zero_iff_of_mem_kernel hz₁ u₁ f).mpr rfl
  have hconst_g : ∀ k : Fin 4, g k = g 0 := by
    by_cases h0 : (star (z₂ - z₁) * (Q 0 - z₁)).im = 0
    · have hg1 := hjump_eq_zero 1 (fun h1 ↦ not_adjacent_collinear_on_line hz₁ hne 0 h0 h1)
      have hg3 := hjump_eq_zero 3 (fun h3 ↦ not_adjacent_collinear_on_line hz₁ hne 3 h3 h0)
      have hg02 : g 0 = g 2 := triGrad_eq_of_opposite_jumps hz₁ u₁ f hsum_τ 0 hQ20 hg1 hg3
      intro k; fin_cases k
      · rfl
      · exact hg1
      · exact hg02.symm
      · exact hg3.trans hg02.symm
    · have hg0 : g 0 = g 3 := hjump_eq_zero 0 h0
      by_cases h1 : (star (z₂ - z₁) * (Q 1 - z₁)).im = 0
      · have hg2 := hjump_eq_zero 2 (fun h2 ↦ not_adjacent_collinear_on_line hz₁ hne 1 h1 h2)
        have hg13 : g 1 = g 3 := triGrad_eq_of_opposite_jumps hz₁ u₁ f hsum_τ 1 hQ31 hg2 hg0
        intro k; fin_cases k
        · rfl
        · exact hg13.trans hg0.symm
        · exact hg2.trans (hg13.trans hg0.symm)
        · exact hg0.symm
      · have hg1 := hjump_eq_zero 1 h1
        by_cases h2 : (star (z₂ - z₁) * (Q 2 - z₁)).im = 0
        · have hg3 := hjump_eq_zero 3 (fun h3 ↦ not_adjacent_collinear_on_line hz₁ hne 2 h2 h3)
          have hg02 : g 0 = g 2 := triGrad_eq_of_opposite_jumps hz₁ u₁ f hsum_τ 0 hQ20 hg1 hg3
          intro k; fin_cases k
          · rfl
          · exact hg1
          · exact hg02.symm
          · exact hg0.symm
        · have hg2 := hjump_eq_zero 2 h2
          intro k; fin_cases k
          · rfl
          · exact hg1
          · exact hg2.trans hg1
          · exact hg0.symm
  apply hf
  refine isAffineData_iff.mpr ⟨g 0, u₁ - (star (g 0) * z₁).re, funext fun k ↦ ?_⟩
  have hre := re_conj_spokeVec_mul_triGrad (Q := Q) (z := z₁) u₁ f (mem_kernel_iff.mp hz₁ k).ne'
  rw [spokeVec_def] at hre
  change (star (Q k - z₁) * g k).re = f k - u₁ at hre
  rw [hconst_g k, re_conj_mul_comm, mul_sub, Complex.sub_re] at hre
  simp only [affineCornerData_apply]; linarith

/-- `optScalarField Q` is strictly convex on `kernel Q`. -/
theorem strictConvexOn_optScalarField (Q : Polygon ℂ 4) :
    StrictConvexOn ℝ (kernel Q) (optScalarField Q) := by
  refine ⟨convex_kernel Q, fun z₁ hz₁ z₂ hz₂ hne s t hs ht hst ↦ ?_⟩
  have hn := affineDep_ne_zero_of_mem_kernel hz₁
  have hnaff : ¬ isAffineData Q (affineDep Q) := by
    rw [isAffineData_iff_dotProduct_affineDep hn]
    exact (dotProduct_self_pos_of_ne_zero hn).ne'
  have hnn : 0 < (dotProduct (affineDep Q) (affineDep Q)) ^ 2 :=
    sq_pos_of_ne_zero (dotProduct_self_pos_of_ne_zero hn).ne'
  simpa only [optScalarField_def, smul_eq_mul, add_div, mul_div_assoc] using
    div_lt_div_of_pos_right ((strictConvexOn_optEnergy hnaff).2 hz₁ hz₂ hne hs ht hst) hnn

/-- For every reference point `w : ℂ`, `basePhi Q w` is strictly convex on `kernel Q`. -/
theorem strictConvexOn_basePhi (Q : Polygon ℂ 4) (w : ℂ) :
    StrictConvexOn ℝ (kernel Q) (basePhi Q w) := by
  refine ⟨convex_kernel Q, fun z₁ hz₁ z₂ hz₂ hne s t hs ht hst ↦ ?_⟩
  have hsc := (strictConvexOn_optScalarField Q).2 hz₁ hz₂ hne hs ht hst
  simp only [basePhi_def, smul_eq_mul] at hsc ⊢
  have hcw : optScalarField Q w = s * optScalarField Q w + t * optScalarField Q w := by
    linear_combination -optScalarField Q w * hst
  linarith

/-- On `kernel Q`, `z` minimizes `E_D^*(·; f)` over `kernel Q` iff `H(z) = 0`. -/
theorem isMinOn_optEnergy_iff_hopfDiff_eq_zero {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q)
    (f : Fin 4 → ℝ) :
    IsMinOn (fun w ↦ optEnergy Q w f) (kernel Q) z ↔ hopfDiff Q f z = 0 := by
  rw [← fderiv_optEnergy_eq_zero_iff_hopfDiff_eq_zero hz f]
  constructor
  · intro hmin; exact (hmin.isLocalMin ((isOpen_kernel Q).mem_nhds hz)).fderiv_eq_zero
  · intro hf0 w hw
    dsimp only
    by_cases hwz : w = z
    · subst hwz; exact le_rfl
    · have hconv := (convexOn_optEnergy Q f).2 hz hw
      have hderiv : HasDerivAt (fun t : ℝ ↦ optEnergy Q ((1 - t) • z + t • w) f) 0 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ (1 - t) • z + t • w) (w - z) 0 := by
          have hfun : (fun t : ℝ ↦ (1 - t) • z + t • w) = fun t ↦ z + t • (w - z) := by
            ext t; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          rw [hfun]
          simpa using (hasDerivAt_const (0 : ℝ) z).fun_add
            ((hasDerivAt_id (0 : ℝ)).smul_const (w - z))
        have hz0 : (1 - (0 : ℝ)) • z + (0 : ℝ) • w = z := by simp
        have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (by simpa [hz0] using hasFDerivAt_optEnergy hz f) hline
        dsimp only [Function.comp_def] at hcomp
        have hzero : (hopfGradMap (hopfDiff Q f z)) (w - z) = 0 := by
          rw [← fderiv_optEnergy_eq hz f, hf0, zero_apply]
        simpa [hzero] using hcomp
      have hlim : Filter.Tendsto
          (fun t : ℝ ↦ (optEnergy Q ((1 - t) • z + t • w) f - optEnergy Q z f) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : (fun t : ℝ ↦ (optEnergy Q ((1 - t) • z + t • w) f - optEnergy Q z f) / t) =
            slope (fun t : ℝ ↦ optEnergy Q ((1 - t) • z + t • w) f) 0 := by
          ext t; simp [slope_def_field]
        rw [h1]
        have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv.hasDerivWithinAt (s := Set.Ioi 0))
        have hset : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by
          ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
          exact fun hx ↦ hx.ne'
        rwa [hset] at hd
      have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (optEnergy Q ((1 - t) • z + t • w) f - optEnergy Q z f) / t ≤
            optEnergy Q w f - optEnergy Q z f := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
        have hc := hconv (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        rw [smul_eq_mul, smul_eq_mul] at hc; rw [div_le_iff₀ ht.1]; linarith
      exact sub_nonneg.mp (le_of_tendsto hlim hev)

/-- Uniqueness of the global minimizer and critical point of `E_D^*(·; f)` in `kernel Q` for
every non-affine `f : Fin 4 → ℝ`. -/
theorem unique_min_optEnergy_of_nonAffine {Q : Polygon ℂ 4} {f : Fin 4 → ℝ}
    (hf : ¬ isAffineData Q f) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ kernel Q) (hz₂ : z₂ ∈ kernel Q)
    (hmin₁ : IsMinOn (fun w ↦ optEnergy Q w f) (kernel Q) z₁)
    (hmin₂ : IsMinOn (fun w ↦ optEnergy Q w f) (kernel Q) z₂) : z₁ = z₂ := by
  by_contra hne
  have hm := convex_kernel Q hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsc := (strictConvexOn_optEnergy hf).2 hz₁ hz₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : optEnergy Q z₁ f ≤ optEnergy Q ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) f := hmin₁ hm
  have h2 : optEnergy Q z₁ f ≤ optEnergy Q z₂ f := hmin₁ hz₂
  have h3 : optEnergy Q z₂ f ≤ optEnergy Q z₁ f := hmin₂ hz₁
  simp only [smul_eq_mul] at hsc; linarith

/-- Uniqueness of zeros of `hopfDiff Q f` in `kernel Q` for non-affine `f`. -/
theorem unique_hopfDiff_eq_zero_of_nonAffine {Q : Polygon ℂ 4} {f : Fin 4 → ℝ}
    (hf : ¬ isAffineData Q f) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ kernel Q) (hz₂ : z₂ ∈ kernel Q)
    (hH₁ : hopfDiff Q f z₁ = 0) (hH₂ : hopfDiff Q f z₂ = 0) : z₁ = z₂ :=
  unique_min_optEnergy_of_nonAffine hf hz₁ hz₂
    ((isMinOn_optEnergy_iff_hopfDiff_eq_zero hz₁ f).mpr hH₁)
    ((isMinOn_optEnergy_iff_hopfDiff_eq_zero hz₂ f).mpr hH₂)

/-- Uniqueness of critical points and minimizers of `optScalarField Q` in `kernel Q`. -/
theorem unique_critical_optScalarField {Q : Polygon ℂ 4} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ kernel Q) (hz₂ : z₂ ∈ kernel Q)
    (hc₁ : fderiv ℝ (optScalarField Q) z₁ = 0)
    (hc₂ : fderiv ℝ (optScalarField Q) z₂ = 0) : z₁ = z₂ := by
  have hn := affineDep_ne_zero_of_mem_kernel hz₁
  have hnaff : ¬ isAffineData Q (affineDep Q) := by
    rw [isAffineData_iff_dotProduct_affineDep hn]
    exact (dotProduct_self_pos_of_ne_zero hn).ne'
  exact unique_hopfDiff_eq_zero_of_nonAffine hnaff hz₁ hz₂
    ((hopfDiff_eq_zero_iff_fderiv_optScalarField_eq_zero hz₁ hnaff).mpr hc₁)
    ((hopfDiff_eq_zero_iff_fderiv_optScalarField_eq_zero hz₂ hnaff).mpr hc₂)

/-! ### Non-Vacuity Witness: Unit Diamond Square `(1, i, -1, -i)` -/

/-- Benchmark quadrilateral with corners `(1, i, -1, -i)` and discrete harmonic center `0`. -/
@[nolint defsWithUnderscore]
noncomputable def unitDiamondQuad : Polygon ℂ 4 := ⟨![1, Complex.I, -1, -Complex.I]⟩

private lemma unitDiamondQuad_0 : unitDiamondQuad 0 = 1 := rfl
private lemma unitDiamondQuad_1 : unitDiamondQuad 1 = Complex.I := rfl
private lemma unitDiamondQuad_2 : unitDiamondQuad 2 = -1 := rfl
private lemma unitDiamondQuad_3 : unitDiamondQuad 3 = -Complex.I := rfl

/-- The origin `0` lies in `kernel unitDiamondQuad`. -/
theorem zero_mem_kernel_unitDiamondQuad : (0 : ℂ) ∈ kernel unitDiamondQuad := by
  rw [mem_kernel_iff]; intro k; rw [triSignedArea_def, spokeVec_def, spokeVec_def]
  fin_cases k <;> simp [unitDiamondQuad_0, unitDiamondQuad_1, unitDiamondQuad_2, unitDiamondQuad_3]

/-- The affine dependency vector of `unitDiamondQuad` alternates as `(-1)^k`. -/
theorem affineDep_unitDiamondQuad (k : Fin 4) :
    affineDep unitDiamondQuad k = (-1 : ℝ) ^ (k : ℕ) := by
  fin_cases k <;>
    simp [affineDep_apply, unitDiamondQuad_0, unitDiamondQuad_1, unitDiamondQuad_2,
      unitDiamondQuad_3, Complex.sub_re, Complex.sub_im] <;> norm_num

/-- The discrete Hopf differential of `unitDiamondQuad` vanishes at `0` for all data `f`. -/
theorem hopfDiff_unitDiamondQuad_zero (f : Fin 4 → ℝ) :
    hopfDiff unitDiamondQuad f 0 = 0 := by
  have h0 := zero_mem_kernel_unitDiamondQuad
  have hA : ∀ k : Fin 4, triSignedArea unitDiamondQuad 0 k ≠ 0 :=
    fun k ↦ (mem_kernel_iff.mp h0 k).ne'
  have hAk : ∀ k : Fin 4, triSignedArea unitDiamondQuad 0 k = 1 / 2 := fun k ↦ by
    rw [triSignedArea_def, spokeVec_def, spokeVec_def]
    fin_cases k <;> simp [unitDiamondQuad_0, unitDiamondQuad_1, unitDiamondQuad_2,
      unitDiamondQuad_3]
  have hω : ∀ k : Fin 4, spokeWeight unitDiamondQuad 0 k = 1 := fun k ↦ by
    simp_rw [spokeWeight_def, edgeVec_def, spokeVec_def]
    fin_cases k <;> simp [hAk, show (0 : Fin 4) - 1 = 3 by rfl,
      show (2 : Fin 4) - 1 = 1 by rfl, show (3 : Fin 4) - 1 = 2 by rfl,
      unitDiamondQuad_0, unitDiamondQuad_1, unitDiamondQuad_2, unitDiamondQuad_3] <;> norm_num
  have hℓ : cotWeightSum unitDiamondQuad 0 = 4 := by
    rw [cotWeightSum_def, Fin.sum_univ_four, hω 0, hω 1, hω 2, hω 3]; norm_num
  have hu : optValue unitDiamondQuad 0 f = (f 0 + f 1 + f 2 + f 3) / 4 := by
    rw [optValue_def, Fin.sum_univ_four, hω 0, hω 1, hω 2, hω 3, hℓ]; ring
  rw [hopfDiff_eq_I_mul_sum_conj_edge_mul_sq f hA, Fin.sum_univ_four]
  have hc : ∀ k : Fin 4, triGrad unitDiamondQuad 0 (optValue unitDiamondQuad 0 f) f k =
      Complex.I * gradCoeff unitDiamondQuad 0 ((f 0 + f 1 + f 2 + f 3) / 4) f k := fun k ↦ by
    rw [triGrad_def, hu, hAk k]; norm_num
  rw [hc 0, hc 1, hc 2, hc 3]
  simp only [gradCoeff_def, edgeVec_def, spokeVec_def,
    show (0 : Fin 4) + 1 = 1 by rfl, show (1 : Fin 4) + 1 = 2 by rfl,
    show (2 : Fin 4) + 1 = 3 by rfl, show (3 : Fin 4) + 1 = 0 by rfl,
    unitDiamondQuad_0, unitDiamondQuad_1, unitDiamondQuad_2, unitDiamondQuad_3]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, sq] <;>
    ring

/-- The origin `0` minimizes `E_D^*(·; f)` over `kernel unitDiamondQuad` for every `f`. -/
theorem isMinOn_unitDiamondQuad_zero (f : Fin 4 → ℝ) :
    IsMinOn (fun z ↦ optEnergy unitDiamondQuad z f) (kernel unitDiamondQuad) 0 :=
  (isMinOn_optEnergy_iff_hopfDiff_eq_zero zero_mem_kernel_unitDiamondQuad f).mpr
    (hopfDiff_unitDiamondQuad_zero f)

end Papers.arxiv_2609_00917
