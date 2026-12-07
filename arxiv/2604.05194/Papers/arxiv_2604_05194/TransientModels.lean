module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Koch, Akhilesh P. Nandan,
   "Generalized saddle-node ghosts and their composite structures in dynamical systems",
   arXiv:2604.05194 (v3), https://arxiv.org/abs/2604.05194v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.HyperbolicSpectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Supplementary Transient and Ghost Validation Dynamical System Models

Formalization of the seven validation dynamical-system models from Supplementary Section 1.4 of
D. Koch and A. P. Nandan (*Generalized saddle-node ghosts and their composite structures in
dynamical systems*, `arXiv:2604.05194v3`), contrasting long transients caused by saddle-node ghosts
against non-ghost transients from heteroclinic saddles and slow-fast manifolds:

1. **Stanoev et al. (2018, 2020) EGF-receptor signaling (`egfReceptorField`)**: real-analyticity
   (`egfReceptorField_contDiff_omega`) and inward flow along all four edges of the conserved
   receptor-phosphatase fraction square $[0, 1]^2$ (`egfReceptorField_unitSquare_boundary`).
2. **Strogatz et al. (1989) charge-density wave switching (`cdwField`)**: real-analyticity
   (`cdwField_contDiff_omega`), viscous-denominator-guarded trigonometric reduction and equilibrium
   characterization (`cdwField_trig_and_eq_iff`), and absence of equilibria under super-threshold
   electric driving $|E| > 1$ (`cdwField_no_eq_of_one_lt_abs`).
3. **Farjami et al. (2021) three-gene regulatory network (`farjamiGRNField`)**: strict positivity
   of all three Hill repression denominators and inward orthant-boundary flow on $[0, \infty)^3$
   (`farjamiGRNField_pos_denom_and_boundary`), together with the unique decoupled basal equilibrium
   in $[0, \infty)^3$ when $g = 0$ (`farjamiGRNField_symmetric_basal_eq`).
4. **May-Leonard (1975) cyclic competition (`mayLeonardField`)**: axial hyperbolic saddle with one
   unstable and two stable eigenvalues (`mayLeonardField_axial_hyperbolic_saddle`).
5. **Kuehn (2015) slow-fast toy system (`kuehnSlowFastField`)**: unique equilibrium on the slow
   manifold (`kuehnSlowFastField_eq_iff`, `kuehnSlowFastField_no_eq_of_pos`) and non-hyperbolicity
   (`kuehnSlowFastField_not_hyperbolic`).
6. **Michaelis-Menten slow-fast enzyme kinetics (`michaelisMentenField`)**: origin equilibrium and
   hyperbolic sink characterization (`michaelisMentenField_origin_eq`,
   `michaelisMentenField_origin_hyperbolic`).
7. **van der Pol relaxation oscillator (`vanDerPolField`)**: origin Jacobian trace/determinant and
   hyperbolic repeller characterization (`vanDerPolField_origin_trace_det`,
   `vanDerPolField_origin_hyperbolic`).

## Main declarations

* `egfReceptorField`, `cdwField`, `farjamiGRNField`, `mayLeonardField`, `kuehnSlowFastField`,
  `michaelisMentenField`, `vanDerPolField`, together with their `_def` and `_apply` APIs and
  qualitative dynamical theorems.

## Source correspondence

* D. Koch and A. P. Nandan, `arXiv:2604.05194v3` (2026), Supplementary Section 1.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05194

open Filter Metric Set Topology
open scoped ContDiff

/-! ### Private linear algebra and coordinate calculus helpers -/

section Helpers
private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
private lemma coordCLM_apply (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM n i x = x i := rfl
private lemma hasFDerivAt_pow_coord (n : ℕ) (i : Fin n) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i ^ k)
      (((k : ℝ) * x i ^ (k - 1)) • coordCLM n i) x :=
  (hasDerivAt_pow k (x i)).comp_hasFDerivAt x (coordCLM n i).hasFDerivAt
private lemma hasFDerivAt_lp2 {f0 f1 : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L0 L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf0 : HasFDerivAt f0 L0 x) (hf1 : HasFDerivAt f1 L1 x) :
    HasFDerivAt (fun y ↦ (WithLp.toLp 2 ![f0 y, f1 y] : EuclideanSpace ℝ (Fin 2)))
      (L0.smulRight (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        L1.smulRight (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) x := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h := (hf0.smul_const e0).fun_add (hf1.smul_const e1)
  rwa [show (fun y ↦ f0 y • e0 + f1 y • e1) = fun y ↦ (WithLp.toLp 2 ![f0 y, f1 y] :
    EuclideanSpace ℝ (Fin 2)) from by ext y i; fin_cases i <;> simp [e0, e1]] at h
private lemma hasFDerivAt_lp3 {f0 f1 f2 : EuclideanSpace ℝ (Fin 3) → ℝ}
    {L0 L1 L2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf0 : HasFDerivAt f0 L0 x) (hf1 : HasFDerivAt f1 L1 x) (hf2 : HasFDerivAt f2 L2 x) :
    HasFDerivAt (fun y ↦ (WithLp.toLp 2 ![f0 y, f1 y, f2 y] : EuclideanSpace ℝ (Fin 3)))
      (L0.smulRight (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        L1.smulRight (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
        L2.smulRight (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))) x := by
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have h := ((hf0.smul_const e0).fun_add (hf1.smul_const e1)).fun_add (hf2.smul_const e2)
  rwa [show (fun y ↦ f0 y • e0 + f1 y • e1 + f2 y • e2) =
    fun y ↦ (WithLp.toLp 2 ![f0 y, f1 y, f2 y] : EuclideanSpace ℝ (Fin 3)) from
    by ext y i; fin_cases i <;> simp [e0, e1, e2]] at h
private lemma hasFDerivAt_aff3 (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ a + b * y 0 + c * y 1 + d * y 2)
      (b • coordCLM 3 0 + c • coordCLM 3 1 + d • coordCLM 3 2) x :=
  (((hasFDerivAt_const a x).fun_add ((coordCLM 3 0).hasFDerivAt.const_mul b)).fun_add
    ((coordCLM 3 1).hasFDerivAt.const_mul c)).fun_add
    ((coordCLM 3 2).hasFDerivAt.const_mul d) |>.congr_fderiv (by ext v; simp [coordCLM_apply])
private noncomputable def mat2CLM (a b c d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
@[simp] private lemma mat2CLM_apply (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    mat2CLM a b c d v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1] := rfl
private noncomputable def mat2Of (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
private lemma mat2CLM_toMatrix (a b c d : ℝ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (mat2CLM a b c d).toLinearMap =
      mat2Of a b c d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, mat2Of]
private lemma charpoly_mat2CLM (a b c d : ℝ) :
    (mat2CLM a b c d).toLinearMap.charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C d) - Polynomial.C (b * c) := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.charpoly_toMatrix (mat2CLM a b c d).toLinearMap e, mat2CLM_toMatrix,
    Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix, mat2Of]
private lemma trace_mat2CLM (a b c d : ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (mat2CLM a b c d).toLinearMap = a + d := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    mat2CLM_toMatrix, Matrix.trace_fin_two]; simp [mat2Of]
private lemma det_mat2CLM (a b c d : ℝ) :
    LinearMap.det (mat2CLM a b c d).toLinearMap = a * d - b * c := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    mat2CLM_toMatrix, Matrix.det_fin_two]; simp [mat2Of]
private lemma complexifiedSpectrum_mat2CLM_of_mul_eq_zero {a b c d : ℝ} (hbc : b * c = 0) :
    Dynamics.complexifiedSpectrum (mat2CLM a b c d).toLinearMap = {(a : ℂ), (d : ℂ)} := by
  ext z; rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, charpoly_mat2CLM, hbc, map_zero,
    sub_zero, map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]; simp
private lemma isHyperbolicSingularity_of_mat2CLM
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {a b c d : ℝ}
    (hderiv : HasFDerivAt f (mat2CLM a b c d) x) (hf0 : f x = 0)
    (htr : a + d ≠ 0) (hdet : 0 < a * d - b * c) :
    Dynamics.IsHyperbolicSingularity f x := by
  refine ⟨hderiv.differentiableAt, hf0, fun z hz hz0 ↦ ?_⟩
  rw [hderiv.fderiv, Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, charpoly_mat2CLM] at hz
  have hpoly : z ^ 2 - ((a + d : ℝ) : ℂ) * z + ((a * d - b * c : ℝ) : ℂ) = 0 := by
    convert hz using 1; simp [sub_eq_add_neg]; ring
  have him : z.im * (2 * z.re - (a + d)) = 0 := by
    have h := congrArg Complex.im hpoly
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, sq] at h; ring_nf at h ⊢; exact h
  have hre : z.re ^ 2 - z.im ^ 2 - (a + d) * z.re + (a * d - b * c) = 0 := by
    have h := congrArg Complex.re hpoly
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
      Complex.ofReal_re, sq] at h; ring_nf at h ⊢; exact h
  rw [hz0] at him hre
  have him0 : z.im = 0 := (mul_eq_zero.mp him).resolve_right fun h ↦ htr (by linarith)
  rw [him0] at hre; linarith
private noncomputable def upperTri3CLM (d0 u01 u02 d1 u12 d2 : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        WithLp.toLp 2 ![d0 * v 0 + u01 * v 1 + u02 * v 2, d1 * v 1 + u12 * v 2, d2 * v 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
@[simp] private lemma upperTri3CLM_apply (d0 u01 u02 d1 u12 d2 : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    upperTri3CLM d0 u01 u02 d1 u12 d2 v =
      WithLp.toLp 2 ![d0 * v 0 + u01 * v 1 + u02 * v 2, d1 * v 1 + u12 * v 2, d2 * v 2] := rfl
private lemma complexifiedSpectrum_upperTri3CLM (d0 u01 u02 d1 u12 d2 : ℝ) :
    Dynamics.complexifiedSpectrum (upperTri3CLM d0 u01 u02 d1 u12 d2).toLinearMap =
      {(d0 : ℂ), (d1 : ℂ), (d2 : ℂ)} ∧
    (Dynamics.complexCharpoly (upperTri3CLM d0 u01 u02 d1 u12 d2).toLinearMap).roots =
      {(d0 : ℂ), (d1 : ℂ), (d2 : ℂ)} := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 0 then d0 else if j = 1 then u01 else u02)
    else if i = 1 then (if j = 0 then 0 else if j = 1 then d1 else u12)
    else (if j = 2 then d2 else 0)
  have hmat : LinearMap.toMatrix e e (upperTri3CLM d0 u01 u02 d1 u12 d2).toLinearMap = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, LinearMap.toMatrix_apply, M]
  have hcp : (upperTri3CLM d0 u01 u02 d1 u12 d2).toLinearMap.charpoly =
      (Polynomial.X - Polynomial.C d0) * (Polynomial.X - Polynomial.C d1) *
        (Polynomial.X - Polynomial.C d2) := by
    rw [← LinearMap.charpoly_toMatrix (upperTri3CLM d0 u01 u02 d1 u12 d2).toLinearMap e, hmat,
      Matrix.charpoly, Matrix.det_fin_three]; simp [M]
  have hroots : (Dynamics.complexCharpoly (upperTri3CLM d0 u01 u02 d1 u12 d2).toLinearMap).roots =
      {(d0 : ℂ), (d1 : ℂ), (d2 : ℂ)} := by
    simp only [Dynamics.complexCharpoly_def, hcp, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
    have h12 :
        (Polynomial.X - Polynomial.C (d0 : ℂ)) * (Polynomial.X - Polynomial.C (d1 : ℂ)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero h12 (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul h12, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    ext x; simp [Polynomial.roots_X_sub_C]
  refine ⟨?_, hroots⟩; ext z; rw [← Dynamics.mem_roots_complexCharpoly_iff, hroots]; simp
end Helpers

/-! ### Supplementary Section 1.4.1: Ghost validation dynamical system models -/

section GhostValidationModels

/-- EGF-receptor signaling dynamical system on `EuclideanSpace ℝ (Fin 2)` with active ligandless
receptor fraction $R_a = x_0$ and active phosphatase fraction $P_{\mathrm{DNF}, a} = x_1$. -/
noncomputable def egfReceptorField
    (kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let Ri := 1 - x 0; let PDNFi := 1 - x 1
  WithLp.toLp 2 ![kR * (Ri * (alpha1 * Ri + alpha2 * x 0 + alpha3 * LRa) - gammaDNF * x 1 * x 0),
    k1 * (PDNFi - k21 * x 1 - betaDNF * x 1 * (x 0 + LRa))]

/-- Unfolded function definition of `egfReceptorField`. -/
theorem egfReceptorField_def (kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 : ℝ) :
    egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 = fun x ↦
      WithLp.toLp 2
        ![kR * ((1 - x 0) * (alpha1 * (1 - x 0) + alpha2 * x 0 + alpha3 * LRa) -
          gammaDNF * x 1 * x 0),
          k1 * ((1 - x 1) - k21 * x 1 - betaDNF * x 1 * (x 0 + LRa))] := by
  rfl

/-- Coordinatewise evaluation of `egfReceptorField`. -/
@[simp, grind =] lemma egfReceptorField_apply
    (kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF
      betaDNF k21 x = WithLp.toLp 2
        ![kR * ((1 - x 0) * (alpha1 * (1 - x 0) + alpha2 * x 0 + alpha3 * LRa) -
          gammaDNF * x 1 * x 0),
          k1 * ((1 - x 1) - k21 * x 1 - betaDNF * x 1 * (x 0 + LRa))] := by rfl

/-- `egfReceptorField` is real-analytic ($C^\omega$) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem egfReceptorField_contDiff_omega
    (kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 : ℝ) :
    ContDiff ℝ ω (egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21) := by
  let c0 := (coordCLM 2 0).contDiff (n := ω)
  let c1 := (coordCLM 2 1).contDiff (n := ω)
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_); fin_cases i
  · exact contDiff_const.mul (((contDiff_const.sub c0).mul
      (((contDiff_const.mul (contDiff_const.sub c0)).add (contDiff_const.mul c0)).add
        contDiff_const)).sub ((contDiff_const.mul c1).mul c0))
  · exact contDiff_const.mul (((contDiff_const.sub c1).sub (contDiff_const.mul c1)).sub
      ((contDiff_const.mul c1).mul (c0.add contDiff_const)))

/-- Under positive kinetic rates $k_R, k_1, \alpha_1, k_{2/1} > 0$ and non-negative regulation
parameters $\alpha_3, LR_a, \hat{\gamma}_{\mathrm{DNF}}, \hat{\beta}_{\mathrm{DNF}} \ge 0$,
`egfReceptorField` points inward along all four edges of the conserved fraction square
$[0, 1]^2$. -/
theorem egfReceptorField_unitSquare_boundary
    {kR k1 alpha1 : ℝ} (alpha2 : ℝ) {alpha3 LRa gammaDNF betaDNF k21 : ℝ}
    (hkR : 0 < kR) (hk1 : 0 < k1) (halpha1 : 0 < alpha1) (halpha3 : 0 ≤ alpha3)
    (hLRa : 0 ≤ LRa) (hgamma : 0 ≤ gammaDNF) (hbeta : 0 ≤ betaDNF) (hk21 : 0 < k21)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (x 0 = 0 →
      0 < (egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 x) 0) ∧
    (x 0 = 1 → 0 ≤ x 1 →
      (egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 x) 0 ≤ 0) ∧
    (x 1 = 0 →
      0 < (egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 x) 1) ∧
    (x 1 = 1 → 0 ≤ x 0 →
      (egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 x) 1 < 0) := by
  refine ⟨fun hx0 ↦ ?_, fun hx0 hx1 ↦ ?_, fun hx1 ↦ ?_, fun hx1 hx0 ↦ ?_⟩
  · have hval : (egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 x) 0 =
        kR * (alpha1 + alpha3 * LRa) := by simp [egfReceptorField_apply, hx0]
    rw [hval]
    exact mul_pos hkR (add_pos_of_pos_of_nonneg halpha1 (mul_nonneg halpha3 hLRa))
  · have hval : (egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 x) 0 =
        -(kR * (gammaDNF * x 1)) := by simp [egfReceptorField_apply, hx0]
    rw [hval]
    exact neg_nonpos.mpr (mul_nonneg hkR.le (mul_nonneg hgamma hx1))
  · have hval : (egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 x) 1 =
        k1 := by simp [egfReceptorField_apply, hx1]
    rw [hval]; exact hk1
  · have hval : (egfReceptorField kR k1 alpha1 alpha2 alpha3 LRa gammaDNF betaDNF k21 x) 1 =
        -(k1 * (k21 + betaDNF * (x 0 + LRa))) := by simp [egfReceptorField_apply, hx1]; ring
    rw [hval]
    exact neg_lt_zero.mpr
      (mul_pos hk1 (add_pos_of_pos_of_nonneg hk21 (mul_nonneg hbeta (add_nonneg hx0 hLRa))))

/-- Charge-density wave (CDW) two-domain phase-difference model on `EuclideanSpace ℝ (Fin 2)` with
state $(\psi, \phi) = (x_0, x_1)$. -/
noncomputable def cdwField (E gamma K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![E + (1 / 2) * (Real.sin (x 0 + x 1) + Real.sin (x 0 - x 1)),
    (1 / (1 + 2 * gamma)) *
      (-2 * K * x 0 * x 1 + (1 / 2) * (Real.sin (x 0 + x 1) + Real.sin (x 0 - x 1)))]

/-- Unfolded function definition of `cdwField`. -/
theorem cdwField_def (E gamma K : ℝ) :
    cdwField E gamma K = fun x ↦
      WithLp.toLp 2 ![E + (1 / 2) * (Real.sin (x 0 + x 1) + Real.sin (x 0 - x 1)),
        (1 / (1 + 2 * gamma)) *
          (-2 * K * x 0 * x 1 + (1 / 2) * (Real.sin (x 0 + x 1) + Real.sin (x 0 - x 1)))] := by
  rfl

/-- Coordinatewise evaluation of `cdwField`. -/
@[simp, grind =] lemma cdwField_apply (E gamma K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cdwField E gamma K x =
      WithLp.toLp 2 ![E + (1 / 2) * (Real.sin (x 0 + x 1) + Real.sin (x 0 - x 1)),
        (1 / (1 + 2 * gamma)) * (-2 * K * x 0 * x 1 +
          (1 / 2) * (Real.sin (x 0 + x 1) + Real.sin (x 0 - x 1)))] := by rfl

/-- `cdwField E gamma K` is real-analytic ($C^\omega$) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem cdwField_contDiff_omega (E gamma K : ℝ) :
    ContDiff ℝ ω (cdwField E gamma K) := by
  let c0 := (coordCLM 2 0).contDiff (n := ω)
  let c1 := (coordCLM 2 1).contDiff (n := ω)
  have htrig : ContDiff ℝ ω
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (Real.sin (x 0 + x 1) + Real.sin (x 0 - x 1))) :=
    contDiff_const.mul ((Real.contDiff_sin.comp (c0.add c1)).add
      (Real.contDiff_sin.comp (c0.sub c1)))
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_); fin_cases i
  · exact contDiff_const.add htrig
  · exact contDiff_const.mul (((contDiff_const.mul c0).mul c1).add htrig)

/-- Under the viscous-denominator guard $1 + 2\gamma \neq 0$, `cdwField` simplifies via the
product-to-sum identity to $\sin x_0 \cos x_1$ coupling, and $x$ is an equilibrium if and only if
$\sin x_0 \cos x_1 = -E$ and $2 K x_0 x_1 = -E$. -/
theorem cdwField_trig_and_eq_iff (E : ℝ) {gamma : ℝ} (K : ℝ) (hgam : 1 + 2 * gamma ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (cdwField E gamma K x) 0 = E + Real.sin (x 0) * Real.cos (x 1) ∧
      (cdwField E gamma K x) 1 =
        (1 / (1 + 2 * gamma)) * (-2 * K * x 0 * x 1 + Real.sin (x 0) * Real.cos (x 1)) ∧
      (cdwField E gamma K x = 0 ↔
        Real.sin (x 0) * Real.cos (x 1) = -E ∧ 2 * K * x 0 * x 1 = -E) := by
  have h0 : (cdwField E gamma K x) 0 = E + Real.sin (x 0) * Real.cos (x 1) := by
    rw [cdwField_apply]
    simp only [Matrix.cons_val_zero, Real.sin_add, Real.sin_sub]
    ring
  have h1 : (cdwField E gamma K x) 1 =
      (1 / (1 + 2 * gamma)) * (-2 * K * x 0 * x 1 + Real.sin (x 0) * Real.cos (x 1)) := by
    rw [cdwField_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.sin_add, Real.sin_sub]
    ring
  refine ⟨h0, h1, ?_⟩
  rw [PiLp.ext_iff]
  simp only [Fin.forall_fin_two, PiLp.zero_apply, h0, h1, mul_eq_zero, one_div, inv_eq_zero,
    hgam, false_or]
  exact ⟨fun ⟨he0, he1⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨he0, he1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For super-threshold driving $|E| > 1$, `cdwField E gamma K` has no equilibria for any
viscous coupling $\gamma$ and elastic coupling $K$. -/
theorem cdwField_no_eq_of_one_lt_abs {E : ℝ} (hE : 1 < |E|) (gamma K : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    cdwField E gamma K x ≠ 0 := by
  intro heq
  have h0 : E + Real.sin (x 0) * Real.cos (x 1) = 0 := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [cdwField_apply] at hc
    simp only [Matrix.cons_val_zero, PiLp.zero_apply, Real.sin_add, Real.sin_sub] at hc
    linarith
  have habs : |Real.sin (x 0) * Real.cos (x 1)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [Real.abs_sin_le_one (x 0), Real.abs_cos_le_one (x 1),
      abs_nonneg (Real.sin (x 0)), abs_nonneg (Real.cos (x 1))]
  have hEeq : |E| = |Real.sin (x 0) * Real.cos (x 1)| := by
    rw [show E = -(Real.sin (x 0) * Real.cos (x 1)) by linarith, abs_neg]
  linarith

/-- Farjami et al. (2021) three-gene regulatory network model on `EuclideanSpace ℝ (Fin 3)` with
Hill cooperativity exponent $h \in \mathbb{R}$. -/
noncomputable def farjamiGRNField (b g alpha beta d : Fin 3 → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![b 0 + g 0 / ((1 + alpha 0 * x 1 ^ h) * (1 + beta 0 * x 2 ^ h)) - d 0 * x 0,
    b 1 + g 1 / ((1 + alpha 1 * x 2 ^ h) * (1 + beta 1 * x 0 ^ h)) - d 1 * x 1,
    b 2 + g 2 / ((1 + alpha 2 * x 0 ^ h) * (1 + beta 2 * x 1 ^ h)) - d 2 * x 2]

/-- Unfolded function definition of `farjamiGRNField`. -/
theorem farjamiGRNField_def (b g alpha beta d : Fin 3 → ℝ) (h : ℝ) :
    farjamiGRNField b g alpha beta d h = fun x ↦
      WithLp.toLp 2
        ![b 0 + g 0 / ((1 + alpha 0 * x 1 ^ h) * (1 + beta 0 * x 2 ^ h)) - d 0 * x 0,
          b 1 + g 1 / ((1 + alpha 1 * x 2 ^ h) * (1 + beta 1 * x 0 ^ h)) - d 1 * x 1,
          b 2 + g 2 / ((1 + alpha 2 * x 0 ^ h) * (1 + beta 2 * x 1 ^ h)) - d 2 * x 2] := by
  rfl

/-- Coordinatewise evaluation of `farjamiGRNField`. -/
@[simp, grind =] lemma farjamiGRNField_apply (b g alpha beta d : Fin 3 → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    farjamiGRNField b g alpha beta d h x = WithLp.toLp 2
      ![b 0 + g 0 / ((1 + alpha 0 * x 1 ^ h) * (1 + beta 0 * x 2 ^ h)) - d 0 * x 0,
        b 1 + g 1 / ((1 + alpha 1 * x 2 ^ h) * (1 + beta 1 * x 0 ^ h)) - d 1 * x 1,
        b 2 + g 2 / ((1 + alpha 2 * x 0 ^ h) * (1 + beta 2 * x 1 ^ h)) - d 2 * x 2] := by rfl

/-- On the non-negative orthant $x \in [0, \infty)^3$ under non-negative expression and DNA
association parameters $b_i, g_i, \alpha_i, \beta_i \ge 0$, all three Hill repression denominators
of `farjamiGRNField` are strictly positive, every boundary face $x_i = 0$ has non-negative inward
velocity, and positive basal transcription $b_i > 0$ yields strictly inward boundary flow. -/
theorem farjamiGRNField_pos_denom_and_boundary {b g alpha beta : Fin 3 → ℝ}
    (d : Fin 3 → ℝ) (h : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ j : Fin 3, 0 ≤ x j) (hb : ∀ i : Fin 3, 0 ≤ b i) (hg : ∀ i : Fin 3, 0 ≤ g i)
    (halpha : ∀ i : Fin 3, 0 ≤ alpha i) (hbeta : ∀ i : Fin 3, 0 ≤ beta i) :
    0 < (1 + alpha 0 * x 1 ^ h) * (1 + beta 0 * x 2 ^ h) ∧
      0 < (1 + alpha 1 * x 2 ^ h) * (1 + beta 1 * x 0 ^ h) ∧
      0 < (1 + alpha 2 * x 0 ^ h) * (1 + beta 2 * x 1 ^ h) ∧
      ∀ i : Fin 3,
        (x i = 0 → 0 ≤ farjamiGRNField b g alpha beta d h x i) ∧
          (x i = 0 → 0 < b i → 0 < farjamiGRNField b g alpha beta d h x i) := by
  have hfac : ∀ {c : ℝ} (hc : 0 ≤ c) (j : Fin 3), 0 < 1 + c * x j ^ h := fun hc j ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc (Real.rpow_nonneg (hx j) h))
  have hd0 : 0 < (1 + alpha 0 * x 1 ^ h) * (1 + beta 0 * x 2 ^ h) :=
    mul_pos (hfac (halpha 0) 1) (hfac (hbeta 0) 2)
  have hd1 : 0 < (1 + alpha 1 * x 2 ^ h) * (1 + beta 1 * x 0 ^ h) :=
    mul_pos (hfac (halpha 1) 2) (hfac (hbeta 1) 0)
  have hd2 : 0 < (1 + alpha 2 * x 0 ^ h) * (1 + beta 2 * x 1 ^ h) :=
    mul_pos (hfac (halpha 2) 0) (hfac (hbeta 2) 1)
  refine ⟨hd0, hd1, hd2, fun i ↦ ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · refine ⟨fun h0 ↦ ?_, fun h0 hb0 ↦ ?_⟩
    · change 0 ≤ b 0 + g 0 / ((1 + alpha 0 * x 1 ^ h) * (1 + beta 0 * x 2 ^ h)) - d 0 * x 0
      rw [h0, mul_zero, sub_zero]
      exact add_nonneg (hb 0) (div_nonneg (hg 0) hd0.le)
    · change 0 < b 0 + g 0 / ((1 + alpha 0 * x 1 ^ h) * (1 + beta 0 * x 2 ^ h)) - d 0 * x 0
      rw [h0, mul_zero, sub_zero]
      exact add_pos_of_pos_of_nonneg hb0 (div_nonneg (hg 0) hd0.le)
  · refine ⟨fun h1 ↦ ?_, fun h1 hb1 ↦ ?_⟩
    · change 0 ≤ b 1 + g 1 / ((1 + alpha 1 * x 2 ^ h) * (1 + beta 1 * x 0 ^ h)) - d 1 * x 1
      rw [h1, mul_zero, sub_zero]
      exact add_nonneg (hb 1) (div_nonneg (hg 1) hd1.le)
    · change 0 < b 1 + g 1 / ((1 + alpha 1 * x 2 ^ h) * (1 + beta 1 * x 0 ^ h)) - d 1 * x 1
      rw [h1, mul_zero, sub_zero]
      exact add_pos_of_pos_of_nonneg hb1 (div_nonneg (hg 1) hd1.le)
  · refine ⟨fun h2 ↦ ?_, fun h2 hb2 ↦ ?_⟩
    · change 0 ≤ b 2 + g 2 / ((1 + alpha 2 * x 0 ^ h) * (1 + beta 2 * x 1 ^ h)) - d 2 * x 2
      rw [h2, mul_zero, sub_zero]
      exact add_nonneg (hb 2) (div_nonneg (hg 2) hd2.le)
    · change 0 < b 2 + g 2 / ((1 + alpha 2 * x 0 ^ h) * (1 + beta 2 * x 1 ^ h)) - d 2 * x 2
      rw [h2, mul_zero, sub_zero]
      exact add_pos_of_pos_of_nonneg hb2 (div_nonneg (hg 2) hd2.le)

/-- When maximal regulated expression vanishes ($g = 0$), degradation rates are positive
($d_i > 0$), and basal transcription is non-negative ($b_i \ge 0$), the decoupled basal state
$x^* = (b_0 / d_0, b_1 / d_1, b_2 / d_2)$ lies in $[0, \infty)^3$ and is the unique equilibrium of
`farjamiGRNField b 0 alpha beta d h`. -/
theorem farjamiGRNField_symmetric_basal_eq {b d : Fin 3 → ℝ} (alpha beta : Fin 3 → ℝ) (h : ℝ)
    (hd : ∀ i : Fin 3, 0 < d i) (hb : ∀ i : Fin 3, 0 ≤ b i) :
    let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![b 0 / d 0, b 1 / d 1, b 2 / d 2]
    (∀ i : Fin 3, 0 ≤ xStar i) ∧
      farjamiGRNField b 0 alpha beta d h xStar = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        farjamiGRNField b 0 alpha beta d h x = 0 ↔ x = xStar := by
  let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![b 0 / d 0, b 1 / d 1, b 2 / d 2]
  have hnonneg : ∀ i : Fin 3, 0 ≤ xStar i := fun i ↦ by
    fin_cases i <;> exact div_nonneg (hb _) (hd _).le
  have hiff : ∀ x : EuclideanSpace ℝ (Fin 3),
      farjamiGRNField b 0 alpha beta d h x = 0 ↔ x = xStar := fun x ↦ by
    rw [PiLp.ext_iff, PiLp.ext_iff]
    refine forall_congr' fun i ↦ ?_
    fin_cases i <;> dsimp only
    · change b 0 + 0 / ((1 + alpha 0 * x 1 ^ h) * (1 + beta 0 * x 2 ^ h)) - d 0 * x 0 = 0 ↔
        x 0 = b 0 / d 0
      rw [zero_div, add_zero, sub_eq_zero]
      exact ⟨fun heq ↦ (eq_div_iff (hd 0).ne').mpr (by linarith),
        fun heq ↦ by rw [heq, mul_div_cancel₀ _ (hd 0).ne']⟩
    · change b 1 + 0 / ((1 + alpha 1 * x 2 ^ h) * (1 + beta 1 * x 0 ^ h)) - d 1 * x 1 = 0 ↔
        x 1 = b 1 / d 1
      rw [zero_div, add_zero, sub_eq_zero]
      exact ⟨fun heq ↦ (eq_div_iff (hd 1).ne').mpr (by linarith),
        fun heq ↦ by rw [heq, mul_div_cancel₀ _ (hd 1).ne']⟩
    · change b 2 + 0 / ((1 + alpha 2 * x 0 ^ h) * (1 + beta 2 * x 1 ^ h)) - d 2 * x 2 = 0 ↔
        x 2 = b 2 / d 2
      rw [zero_div, add_zero, sub_eq_zero]
      exact ⟨fun heq ↦ (eq_div_iff (hd 2).ne').mpr (by linarith),
        fun heq ↦ by rw [heq, mul_div_cancel₀ _ (hd 2).ne']⟩
  exact ⟨hnonneg, (hiff xStar).mpr rfl, hiff⟩

end GhostValidationModels

/-! ### Supplementary Sections 1.4.2 and 1.4.3: Non-ghost saddle and slow-fast models -/

section NonGhostValidationModels

/-- May-Leonard (1975) three-species cyclic competition model on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mayLeonardField (alpha beta : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 * (1 - x 0 - alpha * x 1 - beta * x 2),
    x 1 * (1 - beta * x 0 - x 1 - alpha * x 2), x 2 * (1 - alpha * x 0 - beta * x 1 - x 2)]

/-- Unfolded function definition of `mayLeonardField`. -/
theorem mayLeonardField_def (alpha beta : ℝ) :
    mayLeonardField alpha beta = fun x ↦
      WithLp.toLp 2 ![x 0 * (1 - x 0 - alpha * x 1 - beta * x 2),
        x 1 * (1 - beta * x 0 - x 1 - alpha * x 2),
        x 2 * (1 - alpha * x 0 - beta * x 1 - x 2)] := by
  rfl

/-- Coordinatewise evaluation of `mayLeonardField`. -/
@[simp, grind =] lemma mayLeonardField_apply (alpha beta : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    mayLeonardField alpha beta x = WithLp.toLp 2 ![x 0 * (1 - x 0 - alpha * x 1 - beta * x 2),
      x 1 * (1 - beta * x 0 - x 1 - alpha * x 2),
      x 2 * (1 - alpha * x 0 - beta * x 1 - x 2)] := by rfl

private lemma hasFDerivAt_mayLeonardField_axial (alpha beta : ℝ) :
    HasFDerivAt (mayLeonardField alpha beta)
      (upperTri3CLM (-1) (-alpha) (-beta) (1 - beta) 0 (1 - alpha))
      (WithLp.toLp 2 ![1, 0, 0]) := by
  let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hx0 : xStar 0 = 1 := rfl; have hx1 : xStar 1 = 0 := rfl; have hx2 : xStar 2 = 0 := rfl
  let c0 := coordCLM 3 0; let c1 := coordCLM 3 1; let c2 := coordCLM 3 2
  have hf0 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 * (1 + (-1) * y 0 + (-alpha) * y 1 + (-beta) * y 2))
      ((-1 : ℝ) • c0 + (-alpha) • c1 + (-beta) • c2) xStar :=
    (c0.hasFDerivAt.fun_mul (hasFDerivAt_aff3 1 (-1) (-alpha) (-beta) xStar)).congr_fderiv
      (by ext v; simp [xStar, c0, c1, c2, coordCLM_apply])
  have hf1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 * (1 + (-beta) * y 0 + (-1) * y 1 + (-alpha) * y 2))
      ((1 - beta) • c1) xStar := by
    refine (c1.hasFDerivAt.fun_mul (hasFDerivAt_aff3 1 (-beta) (-1) (-alpha) xStar)).congr_fderiv ?_
    ext v; simp only [hx0, hx1, hx2, c1, coordCLM_apply, neg_smul, one_smul, smul_add, smul_neg,
      neg_mul, one_mul, add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  have hf2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 * (1 + (-alpha) * y 0 + (-beta) * y 1 + (-1) * y 2))
      ((1 - alpha) • c2) xStar := by
    refine (c2.hasFDerivAt.fun_mul (hasFDerivAt_aff3 1 (-alpha) (-beta) (-1) xStar)).congr_fderiv ?_
    ext v; simp only [hx0, hx1, hx2, c2, coordCLM_apply, neg_smul, one_smul, smul_add, smul_neg,
      neg_mul, one_mul, add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  have hfull := (hasFDerivAt_lp3 hf0 hf1 hf2).congr_fderiv
    (g' := upperTri3CLM (-1) (-alpha) (-beta) (1 - beta) 0 (1 - alpha)) (by
      ext v i; fin_cases i <;>
        [simp [c0, c1, c2, coordCLM_apply]; simp [c1, coordCLM_apply]; simp [c2, coordCLM_apply]])
  have hfn : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (WithLp.toLp 2
      ![y 0 * (1 + (-1) * y 0 + (-alpha) * y 1 + (-beta) * y 2),
        y 1 * (1 + (-beta) * y 0 + (-1) * y 1 + (-alpha) * y 2),
        y 2 * (1 + (-alpha) * y 0 + (-beta) * y 1 + (-1) * y 2)] :
      EuclideanSpace ℝ (Fin 3))) = mayLeonardField alpha beta := by
    ext y i; fin_cases i <;> dsimp [mayLeonardField] <;> ring
  rwa [hfn] at hfull

/-- For $\alpha < 1 < \beta$, the axial equilibrium $(1, 0, 0)$ of `mayLeonardField alpha beta`
is a hyperbolic saddle with $1$ eigenvalue having $\mathrm{Re}(z) > 0$ and $2$ eigenvalues having
$\mathrm{Re}(z) < 0$. -/
theorem mayLeonardField_axial_hyperbolic_saddle {alpha beta : ℝ}
    (halpha1 : alpha < 1) (hbeta1 : 1 < beta) :
    let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    Dynamics.IsHyperbolicSingularity (mayLeonardField alpha beta) xStar ∧
      Dynamics.posRealPartEigenCount
        (fderiv ℝ (mayLeonardField alpha beta) xStar).toLinearMap = 1 ∧
      Dynamics.negRealPartEigenCount
        (fderiv ℝ (mayLeonardField alpha beta) xStar).toLinearMap = 2 := by
  classical
  let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hderiv := hasFDerivAt_mayLeonardField_axial alpha beta
  obtain ⟨hspec, hroots⟩ :=
    complexifiedSpectrum_upperTri3CLM (-1) (-alpha) (-beta) (1 - beta) 0 (1 - alpha)
  have hhyp : Dynamics.IsHyperbolicSingularity (mayLeonardField alpha beta) xStar := by
    refine ⟨hderiv.differentiableAt, by ext i; fin_cases i <;> simp [xStar], fun z hz ↦ ?_⟩
    rw [hderiv.fderiv, hspec] at hz
    rcases hz with rfl | rfl | rfl <;> [norm_num; (simp; linarith); (simp; linarith)]
  have hsing : ({((1 - alpha : ℝ) : ℂ)} : Multiset ℂ) = ((1 - alpha : ℝ) : ℂ) ::ₘ 0 := rfl
  refine ⟨hhyp, ?_, ?_⟩
  · change Dynamics.posRealPartEigenCount
      (fderiv ℝ (mayLeonardField alpha beta) xStar).toLinearMap = 1
    rw [Dynamics.posRealPartEigenCount_def, hderiv.fderiv, hroots]
    simp only [Multiset.insert_eq_cons, hsing, Multiset.countP_cons, Multiset.countP_zero,
      Complex.ofReal_re, show ¬ ((0 : ℝ) < -1) by norm_num, show ¬ (0 < 1 - beta) by linarith,
      show 0 < 1 - alpha by linarith, ↓reduceIte]
  · change Dynamics.negRealPartEigenCount
      (fderiv ℝ (mayLeonardField alpha beta) xStar).toLinearMap = 2
    rw [Dynamics.negRealPartEigenCount_def, hderiv.fderiv, hroots]
    simp only [Multiset.insert_eq_cons, hsing, Multiset.countP_cons, Multiset.countP_zero,
      Complex.ofReal_re, show (-1 : ℝ) < 0 by norm_num, show 1 - beta < 0 by linarith,
      show ¬ (1 - alpha < 0) by linarith, ↓reduceIte]

/-- Kuehn (2015) two-dimensional slow-fast toy system on `EuclideanSpace ℝ (Fin 2)` with fast
variable $x = x_0$ and slow variable $y = x_1$. -/
noncomputable def kuehnSlowFastField (eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![eps - x 0, eps * x 1 ^ 2]

/-- Unfolded function definition of `kuehnSlowFastField`. -/
theorem kuehnSlowFastField_def (eps : ℝ) :
    kuehnSlowFastField eps = fun x ↦ WithLp.toLp 2 ![eps - x 0, eps * x 1 ^ 2] := by
  rfl

/-- Coordinatewise evaluation of `kuehnSlowFastField`. -/
@[simp, grind =] lemma kuehnSlowFastField_apply (eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kuehnSlowFastField eps x = WithLp.toLp 2 ![eps - x 0, eps * x 1 ^ 2] := by rfl

/-- For $\epsilon > 0$, `kuehnSlowFastField eps` has a unique equilibrium at the saddle-node
$(\epsilon, 0)$ dividing the slow manifold $x_0 = \epsilon$ into two halves. -/
theorem kuehnSlowFastField_eq_iff {eps : ℝ} (heps : 0 < eps) (x : EuclideanSpace ℝ (Fin 2)) :
    kuehnSlowFastField eps x = 0 ↔ x = WithLp.toLp 2 ![eps, 0] := by
  rw [PiLp.ext_iff, PiLp.ext_iff]
  simp only [Fin.forall_fin_two, kuehnSlowFastField_apply, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero, mul_eq_zero, heps.ne',
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, false_or]
  exact and_congr_left fun _ ↦ eq_comm

/-- For $\epsilon > 0$, `kuehnSlowFastField eps` has no equilibria away from $(\epsilon, 0)$ (in
particular, none on either half $x_1 \neq 0$ of the slow manifold). -/
theorem kuehnSlowFastField_no_eq_of_pos {eps : ℝ} (heps : 0 < eps)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ WithLp.toLp 2 ![eps, 0]) :
    kuehnSlowFastField eps x ≠ 0 :=
  mt (kuehnSlowFastField_eq_iff heps x).mp hx

/-- The equilibrium $(\epsilon, 0)$ of `kuehnSlowFastField eps` is non-hyperbolic (a saddle-node
with eigenvalues $-1$ and $0$). -/
theorem kuehnSlowFastField_not_hyperbolic (eps : ℝ) :
    ¬ Dynamics.IsHyperbolicSingularity (kuehnSlowFastField eps) (WithLp.toLp 2 ![eps, 0]) := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![eps, 0]
  let c0 := coordCLM 2 0
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ eps - y 0) (-c0) xStar :=
    ((hasFDerivAt_const eps xStar).fun_sub c0.hasFDerivAt).congr_fderiv (by ext v; simp)
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ eps * y 1 ^ 2) 0 xStar :=
    ((hasFDerivAt_pow_coord 2 1 2 xStar).const_mul eps).congr_fderiv (by ext v; simp [xStar])
  have hderiv : HasFDerivAt (kuehnSlowFastField eps) (mat2CLM (-1) 0 0 0) xStar :=
    (hasFDerivAt_lp2 hf0 hf1).congr_fderiv
      (by ext v i; fin_cases i <;> [simp [c0, coordCLM_apply]; simp])
  rintro ⟨-, -, hspec⟩
  have hmem : (0 : ℂ) ∈
      Dynamics.complexifiedSpectrum (fderiv ℝ (kuehnSlowFastField eps) xStar).toLinearMap := by
    rw [hderiv.fderiv, complexifiedSpectrum_mat2CLM_of_mul_eq_zero (mul_zero _)]; simp
  exact hspec 0 hmem Complex.zero_re

/-- Dimensionless Michaelis-Menten enzyme kinetics slow-fast system on `EuclideanSpace ℝ (Fin 2)`
with substrate $s = x_0$ and enzyme-substrate complex $c = x_1$. -/
noncomputable def michaelisMentenField (alpha beta mu : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![beta * x 1 * (1 - alpha) - x 0 * (1 - alpha * x 1),
    (1 / mu) * (x 0 * (1 - alpha * x 1) - x 1 * (1 - alpha))]

/-- Unfolded function definition of `michaelisMentenField`. -/
theorem michaelisMentenField_def (alpha beta mu : ℝ) :
    michaelisMentenField alpha beta mu = fun x ↦
      WithLp.toLp 2 ![beta * x 1 * (1 - alpha) - x 0 * (1 - alpha * x 1),
        (1 / mu) * (x 0 * (1 - alpha * x 1) - x 1 * (1 - alpha))] := by
  rfl

/-- Coordinatewise evaluation of `michaelisMentenField`. -/
@[simp, grind =] lemma michaelisMentenField_apply (alpha beta mu : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    michaelisMentenField alpha beta mu x = WithLp.toLp 2 ![beta * x 1 * (1 - alpha) -
      x 0 * (1 - alpha * x 1),
      (1 / mu) * (x 0 * (1 - alpha * x 1) - x 1 * (1 - alpha))] := by rfl

/-- The origin $(0, 0)$ is an equilibrium of `michaelisMentenField` for all parameters. -/
theorem michaelisMentenField_origin_eq (alpha beta mu : ℝ) :
    michaelisMentenField alpha beta mu 0 = 0 := by ext i; fin_cases i <;> simp

private lemma hasFDerivAt_michaelisMentenField_zero (alpha beta mu : ℝ) :
    HasFDerivAt (michaelisMentenField alpha beta mu)
      (mat2CLM (-1) (beta * (1 - alpha)) (1 / mu) (-(1 - alpha) / mu)) 0 := by
  let c0 := coordCLM 2 0; let c1 := coordCLM 2 1
  have hprod : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * (1 - alpha * y 1)) c0 0 := by
    refine ((c0.hasFDerivAt (x := 0)).fun_mul
      ((hasFDerivAt_const (1 : ℝ) 0).fun_sub ((c1.hasFDerivAt (x := 0)).const_mul alpha)))
      |>.congr_fderiv ?_
    ext v; simp [c0, c1, coordCLM_apply]
  have hf0 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ beta * y 1 * (1 - alpha) - y 0 * (1 - alpha * y 1))
      ((-1 : ℝ) • c0 + (beta * (1 - alpha)) • c1) 0 := by
    have hsub : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (beta * (1 - alpha)) * y 1 - y 0 * (1 - alpha * y 1))
        ((-1 : ℝ) • c0 + (beta * (1 - alpha)) • c1) 0 :=
      (((c1.hasFDerivAt (x := 0)).const_mul (beta * (1 - alpha))).fun_sub hprod).congr_fderiv
        (by ext v; simp [c0, c1, coordCLM_apply]; ring)
    convert hsub using 1; ext y; ring
  have hf1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / mu) * (y 0 * (1 - alpha * y 1) - y 1 * (1 - alpha)))
      ((1 / mu) • c0 + (-(1 - alpha) / mu) • c1) 0 := by
    have hmul : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 / mu) * (y 0 * (1 - alpha * y 1) - (1 - alpha) * y 1))
        ((1 / mu) • c0 + (-(1 - alpha) / mu) • c1) 0 :=
      ((hprod.fun_sub ((c1.hasFDerivAt (x := 0)).const_mul (1 - alpha))).const_mul
        (1 / mu)).congr_fderiv (by ext v; simp [c0, c1, coordCLM_apply]; ring)
    convert hmul using 1; ext y; ring
  refine (hasFDerivAt_lp2 hf0 hf1).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [c0, c1, coordCLM_apply]

/-- Under $\mu > 0$, $\alpha < 1$, and $\beta < 1$, the origin $(0, 0)$ of `michaelisMentenField`
has negative Jacobian trace, positive Jacobian determinant, and is a hyperbolic singularity. -/
theorem michaelisMentenField_origin_hyperbolic {alpha beta mu : ℝ}
    (hmu : 0 < mu) (halpha : alpha < 1) (hbeta : beta < 1) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ (michaelisMentenField alpha beta mu) 0).toLinearMap < 0 ∧
      0 < LinearMap.det (fderiv ℝ (michaelisMentenField alpha beta mu) 0).toLinearMap ∧
      Dynamics.IsHyperbolicSingularity (michaelisMentenField alpha beta mu) 0 := by
  have hd := hasFDerivAt_michaelisMentenField_zero alpha beta mu
  have htr : -1 + -(1 - alpha) / mu < 0 := by
    rw [neg_div]; linarith [div_pos (sub_pos.mpr halpha) hmu]
  have hdet : 0 < (-1) * (-(1 - alpha) / mu) - beta * (1 - alpha) * (1 / mu) := by
    rw [show (-1) * (-(1 - alpha) / mu) - beta * (1 - alpha) * (1 / mu) =
      (1 - alpha) * (1 - beta) / mu by ring]
    exact div_pos (mul_pos (sub_pos.mpr halpha) (sub_pos.mpr hbeta)) hmu
  rw [hd.fderiv, trace_mat2CLM, det_mat2CLM]
  exact ⟨htr, hdet, isHyperbolicSingularity_of_mat2CLM hd
    (michaelisMentenField_origin_eq alpha beta mu) htr.ne hdet⟩

/-- Classical van der Pol relaxation oscillator in Liénard coordinates on
`EuclideanSpace ℝ (Fin 2)` with fast variable $x = x_0$ and slow variable $y = x_1$. -/
noncomputable def vanDerPolField (eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / eps) * (x 0 - x 0 ^ 3 / 3 + x 1), -x 0]

/-- Unfolded function definition of `vanDerPolField`. -/
theorem vanDerPolField_def (eps : ℝ) :
    vanDerPolField eps = fun x ↦ WithLp.toLp 2 ![(1 / eps) * (x 0 - x 0 ^ 3 / 3 + x 1), -x 0] := by
  rfl

/-- Coordinatewise evaluation of `vanDerPolField`. -/
@[simp, grind =] lemma vanDerPolField_apply (eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolField eps x = WithLp.toLp 2 ![(1 / eps) * (x 0 - x 0 ^ 3 / 3 + x 1), -x 0] := by rfl

private lemma hasFDerivAt_vanDerPolField_zero (eps : ℝ) :
    HasFDerivAt (vanDerPolField eps) (mat2CLM (1 / eps) (1 / eps) (-1) 0) 0 := by
  let c0 := coordCLM 2 0; let c1 := coordCLM 2 1
  have hf0 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / eps) * (y 0 - y 0 ^ 3 / 3 + y 1))
      ((1 / eps) • c0 + (1 / eps) • c1) 0 := by
    have hadd := ((c0.hasFDerivAt (x := 0)).fun_sub
      ((hasFDerivAt_pow_coord 2 0 3 0).const_mul (1 / 3 : ℝ))).fun_add (c1.hasFDerivAt (x := 0))
    have hmul : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / eps) * (y 0 - (1 / 3 : ℝ) * y 0 ^ 3 + y 1))
        ((1 / eps) • c0 + (1 / eps) • c1) 0 :=
      (hadd.const_mul (1 / eps)).congr_fderiv (by ext v; simp [c0, c1, coordCLM_apply])
    convert hmul using 1; ext y; ring
  refine (hasFDerivAt_lp2 hf0 (c0.hasFDerivAt (x := 0)).fun_neg).congr_fderiv ?_
  ext v i; fin_cases i <;> [simp [c0, c1, coordCLM_apply]; simp [c0, coordCLM_apply]]

/-- For $\epsilon > 0$, at the origin $(0, 0)$, the Jacobian of `vanDerPolField eps` has positive
trace $1/\epsilon > 0$ and positive determinant $1/\epsilon > 0$. -/
theorem vanDerPolField_origin_trace_det {eps : ℝ} (heps : 0 < eps) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ (vanDerPolField eps) 0).toLinearMap =
        1 / eps ∧
      LinearMap.det (fderiv ℝ (vanDerPolField eps) 0).toLinearMap = 1 / eps ∧
      0 < 1 / eps := by
  rw [(hasFDerivAt_vanDerPolField_zero eps).fderiv, trace_mat2CLM, det_mat2CLM]
  exact ⟨add_zero _, by ring, one_div_pos.mpr heps⟩

/-- For $\epsilon > 0$, the origin $(0, 0)$ is a hyperbolic singularity (repeller) of
`vanDerPolField eps`. -/
theorem vanDerPolField_origin_hyperbolic {eps : ℝ} (heps : 0 < eps) :
    Dynamics.IsHyperbolicSingularity (vanDerPolField eps) 0 := by
  have hpos : 0 < 1 / eps := one_div_pos.mpr heps
  exact isHyperbolicSingularity_of_mat2CLM (hasFDerivAt_vanDerPolField_zero eps)
    (by ext i; fin_cases i <;> simp) (by linarith) (by linarith)

end NonGhostValidationModels

end Papers.arxiv_2604_05194
