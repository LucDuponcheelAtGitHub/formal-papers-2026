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
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Applied Dynamical System Models for Ghost Identification and Composite Structures

Formalization of the five main-text applied dynamical-system models from Sections 2.3, 2.4.2, and
2.4.3 of D. Koch and A. P. Nandan (*Generalized saddle-node ghosts and their composite structures
in dynamical systems*, `arXiv:2604.05194v3`):

1. **Bieg et al. (2024) coral-macroalgae (`biegCoralField`)**: origin extinction
   (`biegCoralField_extinction_eq`) and macroalgae-dominated axial equilibrium with positive
   nutrient and cover denominators (`biegCoralField_macroalgae_eq`).
2. **Hastings et al. (2018) predator-prey (`hastingsField`)**: axial equilibrium $(K, 0)$
   (`hastingsField_axial_eq`) and hyperbolicity (`hastingsField_axial_hyperbolic`).
3. **FitzHugh-Nagumo (`fitzHughNagumoField`)**: real-analyticity
   (`fitzHughNagumoField_contDiff_omega`) and origin equilibrium (`fitzHughNagumoField_origin_eq`).
4. **Wunderling et al. (2021) climate tipping (`wunderlingTippingField`)**: timescale invariance
   (`wunderlingTippingField_equilibria_timescale_invariant`) and single-element saddle-node plus
   post-tipping positive drift (`wunderlingSingleElement_saddleNode_eq`).
5. **GRN Hill-equation (`grnHillField`)**: Hill denominator positivity and boundary non-negativity
   (`grnHillField_nonneg_on_zero_coord`) and single-gene saddle-node (`grnSingleGene_saddleNode`).

## Main declarations

* `biegCoralField`, `hastingsField`, `fitzHughNagumoField`, `wunderlingTippingField`,
  `grnHillField`, together with their `_def` and `_apply` APIs and dynamical properties.

## Source correspondence

* D. Koch and A. P. Nandan, `arXiv:2604.05194v3` (2026), Sections 2.3, 2.4.2, and 2.4.3.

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

private lemma fderiv_lp1_zero {f0 : EuclideanSpace ℝ (Fin 1) → ℝ}
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {x : EuclideanSpace ℝ (Fin 1)}
    (hf0 : HasFDerivAt f0 (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x)
    (hfn : ∀ y, f y 0 = f0 y) : fderiv ℝ f x = 0 := by
  have h := (hf0.smul_const (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))).congr_fderiv
    (g' := (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
    (by ext v i; fin_cases i; simp)
  have heq : (fun y ↦ f0 y • (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))) = f := by
    ext y i; fin_cases i; simp [hfn y]
  rw [heq] at h; exact h.fderiv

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

private lemma complexifiedSpectrum_mat2CLM_of_mul_eq_zero {a b c d : ℝ} (hbc : b * c = 0) :
    Dynamics.complexifiedSpectrum (mat2CLM a b c d).toLinearMap = {(a : ℂ), (d : ℂ)} := by
  ext z; rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, charpoly_mat2CLM, hbc, map_zero,
    sub_zero, map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]; simp

end Helpers

/-! ### Section 2.3: Bieg et al. (2024) coral-macroalgae model -/

section BiegCoralModel

/-- Bieg et al. (2024) planar coral-macroalgae dynamical system on `EuclideanSpace ℝ (Fin 2)` with
state $(C, M) = (x_0, x_1)$ and benthic r-strategist cover $B = 1 - C - M$. -/
noncomputable def biegCoralField (a g m r gamma N0 Nt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let B := 1 - x 0 - x 1
  WithLp.toLp 2 ![x 0 * (r * (1 - x 0 * Nt) * B - m - a * x 1 * (Nt / (N0 + Nt))),
    x 1 * (a * x 0 * (Nt / (N0 + Nt)) - g / (x 1 + B) + gamma * B)]

/-- Unfolded function definition of `biegCoralField`. -/
theorem biegCoralField_def (a g m r gamma N0 Nt : ℝ) :
    biegCoralField a g m r gamma N0 Nt = fun x ↦
      WithLp.toLp 2 ![x 0 * (r * (1 - x 0 * Nt) * (1 - x 0 - x 1) - m -
        a * x 1 * (Nt / (N0 + Nt))),
        x 1 * (a * x 0 * (Nt / (N0 + Nt)) - g / (x 1 + (1 - x 0 - x 1)) +
          gamma * (1 - x 0 - x 1))] := by
  rfl

/-- Coordinatewise evaluation of `biegCoralField`. -/
@[simp, grind =] lemma biegCoralField_apply (a g m r gamma N0 Nt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    biegCoralField a g m r gamma N0 Nt x = WithLp.toLp 2 ![x 0 * (r * (1 - x 0 * Nt) *
      (1 - x 0 - x 1) - m - a * x 1 * (Nt / (N0 + Nt))), x 1 * (a * x 0 * (Nt / (N0 + Nt)) -
      g / (x 1 + (1 - x 0 - x 1)) + gamma * (1 - x 0 - x 1))] := by rfl

/-- The extinction state $(0, 0)$ is an equilibrium of `biegCoralField` for all parameters. -/
theorem biegCoralField_extinction_eq (a g m r gamma N0 Nt : ℝ) :
    biegCoralField a g m r gamma N0 Nt 0 = 0 := by ext i; fin_cases i <;> simp

/-- Under $N_0 > 0$, $N_t \ge 0$, and $0 < g < \gamma$, the nutrient ratio lies in $[0, 1)$ with
positive denominator $N_0 + N_t > 0$, the macroalgae-dominated axial state
$x^* = (0, 1 - g / \gamma)$ lies in $\{0\} \times (0, 1)$ with total non-coral cover
$x^*_1 + (1 - x^*_0 - x^*_1) = 1 > 0$, and `biegCoralField` vanishes at $x^*$. -/
theorem biegCoralField_macroalgae_eq (a m r : ℝ) {g gamma N0 Nt : ℝ}
    (hN0 : 0 < N0) (hNt : 0 ≤ Nt) (hg : 0 < g) (hgamma : g < gamma) :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 - g / gamma]
    0 < N0 + Nt ∧ 0 ≤ Nt / (N0 + Nt) ∧ Nt / (N0 + Nt) < 1 ∧
      0 < xStar 1 ∧ xStar 1 < 1 ∧ xStar 1 + (1 - xStar 0 - xStar 1) = 1 ∧
      biegCoralField a g m r gamma N0 Nt xStar = 0 := by
  have hgam_pos : 0 < gamma := hg.trans hgamma
  have hN_pos : 0 < N0 + Nt := by linarith
  refine ⟨hN_pos, div_nonneg hNt hN_pos.le, (div_lt_one hN_pos).mpr (by linarith),
    sub_pos.mpr ((div_lt_one hgam_pos).mpr hgamma), sub_lt_self 1 (div_pos hg hgam_pos),
    by simp, ?_⟩
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, biegCoralField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply]
  · ring
  · field_simp [hgam_pos.ne']; ring

end BiegCoralModel

/-! ### Section 2.3: Hastings et al. (2018) predator-prey model -/

section HastingsPredatorPreyModel

/-- Hastings et al. (2018) planar predator-prey dynamical system on `EuclideanSpace ℝ (Fin 2)`
with prey density $N = x_0$ and predator density $P = x_1$. -/
noncomputable def hastingsField (alpha K gamma h v m eps : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![alpha * x 0 * (1 - x 0 / K) - gamma * (x 0 * x 1) / (x 0 + h),
    eps * (v * gamma * (x 0 * x 1) / (x 0 + h) - m * x 1)]

/-- Unfolded function definition of `hastingsField`. -/
theorem hastingsField_def (alpha K gamma h v m eps : ℝ) :
    hastingsField alpha K gamma h v m eps = fun x ↦
      WithLp.toLp 2 ![alpha * x 0 * (1 - x 0 / K) - gamma * (x 0 * x 1) / (x 0 + h),
        eps * (v * gamma * (x 0 * x 1) / (x 0 + h) - m * x 1)] := by
  rfl

/-- Coordinatewise evaluation of `hastingsField`. -/
@[simp, grind =] lemma hastingsField_apply (alpha K gamma h v m eps : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hastingsField alpha K gamma h v m eps x = WithLp.toLp 2 ![alpha * x 0 * (1 - x 0 / K) -
      gamma * (x 0 * x 1) / (x 0 + h),
      eps * (v * gamma * (x 0 * x 1) / (x 0 + h) - m * x 1)] := by rfl

/-- Whenever $K \neq 0$ and $K + h \neq 0$, the prey-only state $(K, 0)$ is an equilibrium of
`hastingsField`. -/
theorem hastingsField_axial_eq {alpha K gamma h v m eps : ℝ} (hK : K ≠ 0) (hKh : K + h ≠ 0) :
    hastingsField alpha K gamma h v m eps (WithLp.toLp 2 ![K, 0]) = 0 := by
  have hzero : (0 : ℝ) / (K + h) = 0 := (div_eq_iff hKh).mpr (zero_mul (K + h)).symm
  ext i; fin_cases i
  · simp [div_self hK]
  · change eps * (v * gamma * (K * 0) / (K + h) - m * 0) = 0
    rw [mul_zero, mul_zero, hzero, mul_zero, sub_self, mul_zero]

private lemma hasFDerivAt_hastingsField_axial (alpha K gamma h v m eps : ℝ)
    (hK : 0 < K) (hh : 0 < h) :
    HasFDerivAt (hastingsField alpha K gamma h v m eps)
      (mat2CLM (-alpha) (-gamma * (K / (K + h))) 0 (eps * (v * gamma * (K / (K + h)) - m)))
      (WithLp.toLp 2 ![K, 0]) := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![K, 0]
  let c0 := coordCLM 2 0; let c1 := coordCLM 2 1
  have hden : xStar 0 + h ≠ 0 := by change K + h ≠ 0; linarith
  have hinv := (hasDerivAt_inv hden).comp_hasFDerivAt xStar
    (c0.hasFDerivAt.fun_add (hasFDerivAt_const h xStar))
  have hsat : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 * y 1) / (y 0 + h))
      ((K / (K + h)) • c1) xStar := by
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 * (y 0 * (y 0 + h)⁻¹))
        ((K / (K + h)) • c1) xStar := by
      refine (c1.hasFDerivAt.fun_mul (c0.hasFDerivAt.fun_mul hinv)).congr_fderiv ?_
      ext v'; simp only [xStar, c0, c1, coordCLM_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_zero, neg_smul, smul_neg, Function.comp_apply, smul_add,
        add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
    convert hmul using 1; ext y; ring
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      alpha * y 0 * (1 - y 0 / K) - gamma * (y 0 * y 1) / (y 0 + h))
      ((-alpha) • c0 + (-gamma * (K / (K + h))) • c1) xStar := by
    have hprey := (c0.hasFDerivAt.const_mul alpha).fun_sub
      ((hasFDerivAt_pow_coord 2 0 2 xStar).const_mul (alpha / K))
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (alpha * y 0 - (alpha / K) * y 0 ^ 2) - gamma * ((y 0 * y 1) / (y 0 + h)))
        ((-alpha) • c0 + (-gamma * (K / (K + h))) • c1) xStar := by
      refine (hprey.fun_sub (hsat.const_mul gamma)).congr_fderiv ?_
      ext v'; simp [xStar, c0, c1, coordCLM_apply]; field_simp [hK.ne']; ring
    convert hsub using 1; ext y; ring
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      eps * (v * gamma * (y 0 * y 1) / (y 0 + h) - m * y 1))
      ((eps * (v * gamma * (K / (K + h)) - m)) • c1) xStar := by
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        eps * ((v * gamma) * ((y 0 * y 1) / (y 0 + h)) - m * y 1))
        ((eps * (v * gamma * (K / (K + h)) - m)) • c1) xStar :=
      (((hsat.const_mul (v * gamma)).fun_sub (c1.hasFDerivAt.const_mul m)).const_mul
        eps).congr_fderiv (by ext v'; simp [c1, coordCLM_apply]; ring)
    convert hmul using 1; ext y; ring
  refine (hasFDerivAt_lp2 hf0 hf1).congr_fderiv ?_
  ext v' i; fin_cases i <;> [simp [c0, c1, coordCLM_apply]; simp [c1, coordCLM_apply]]

/-- Under positive carrying capacity $K > 0$, prey growth rate $\alpha > 0$, timescale separation
$\epsilon > 0$, half-saturation $h > 0$, and non-resonant predator mortality
$v \gamma \frac{K}{K + h} \neq m$, the axial equilibrium $(K, 0)$ of `hastingsField` is a
hyperbolic singularity (`Dynamics.IsHyperbolicSingularity`). -/
theorem hastingsField_axial_hyperbolic {alpha K gamma h v m eps : ℝ}
    (hK : 0 < K) (halpha : 0 < alpha) (heps : 0 < eps) (hh : 0 < h)
    (hm : v * gamma * (K / (K + h)) ≠ m) :
    Dynamics.IsHyperbolicSingularity (hastingsField alpha K gamma h v m eps)
      (WithLp.toLp 2 ![K, 0]) := by
  have hderiv := hasFDerivAt_hastingsField_axial alpha K gamma h v m eps hK hh
  refine ⟨hderiv.differentiableAt, hastingsField_axial_eq hK.ne' (by linarith), fun z hz ↦ ?_⟩
  rw [hderiv.fderiv, complexifiedSpectrum_mat2CLM_of_mul_eq_zero (mul_zero _)] at hz
  rcases hz with rfl | rfl
  · simp [halpha.ne']
  · simp only [Complex.ofReal_re, ne_eq, mul_eq_zero, heps.ne', sub_eq_zero, false_or]; exact hm

end HastingsPredatorPreyModel

/-! ### Section 2.3: FitzHugh-Nagumo slow-fast model -/

section FitzHughNagumoModel

/-- Dimensionless FitzHugh-Nagumo slow-fast planar system on `EuclideanSpace ℝ (Fin 2)` with fast
membrane voltage $u = x_0$ and slow recovery variable $v = x_1$. -/
noncomputable def fitzHughNagumoField (a b eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - x 0 ^ 3 - x 1, eps * (x 0 - b * x 1 + a)]

/-- Unfolded function definition of `fitzHughNagumoField`. -/
theorem fitzHughNagumoField_def (a b eps : ℝ) :
    fitzHughNagumoField a b eps = fun x ↦
      WithLp.toLp 2 ![x 0 - x 0 ^ 3 - x 1, eps * (x 0 - b * x 1 + a)] := by
  rfl

/-- Coordinatewise evaluation of `fitzHughNagumoField`. -/
@[simp, grind =] lemma fitzHughNagumoField_apply (a b eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzHughNagumoField a b eps x =
      WithLp.toLp 2 ![x 0 - x 0 ^ 3 - x 1, eps * (x 0 - b * x 1 + a)] := by rfl

/-- `fitzHughNagumoField a b eps` is real-analytic ($C^\omega$) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem fitzHughNagumoField_contDiff_omega (a b eps : ℝ) :
    ContDiff ℝ ω (fitzHughNagumoField a b eps) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_); fin_cases i
  · exact ((coordCLM 2 0).contDiff.sub ((coordCLM 2 0).contDiff.pow 3)).sub (coordCLM 2 1).contDiff
  · exact contDiff_const.mul (((coordCLM 2 0).contDiff.sub
      (contDiff_const.mul (coordCLM 2 1).contDiff)).add contDiff_const)

/-- When $a = 0$, the origin $(0, 0)$ is an equilibrium of `fitzHughNagumoField 0 b eps`. -/
theorem fitzHughNagumoField_origin_eq (b eps : ℝ) :
    fitzHughNagumoField 0 b eps 0 = 0 := by ext i; fin_cases i <;> simp

end FitzHughNagumoModel

/-! ### Section 2.4.2: Wunderling et al. (2021) coupled climate tipping elements model -/

section WunderlingTippingModel

/-- Wunderling et al. (2021) coupled climate tipping elements vector field on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def wunderlingTippingField (N : ℕ) (tau Tlimit : Fin N → ℝ)
    (s : Fin N → Fin N → ℝ) (dGMT d : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    (1 / tau i) * (x i - x i ^ 3 + Real.sqrt (4 / 27) * (dGMT / Tlimit i) +
      d * ∑ j : Fin N, if j ≠ i then (s i j / 10) * (x j + 1) else 0)

/-- Unfolded function definition of `wunderlingTippingField`. -/
theorem wunderlingTippingField_def (N : ℕ) (tau Tlimit : Fin N → ℝ)
    (s : Fin N → Fin N → ℝ) (dGMT d : ℝ) :
    wunderlingTippingField N tau Tlimit s dGMT d = fun x ↦
      WithLp.toLp 2 fun i : Fin N ↦
        (1 / tau i) * (x i - x i ^ 3 + Real.sqrt (4 / 27) * (dGMT / Tlimit i) +
          d * ∑ j : Fin N, if j ≠ i then (s i j / 10) * (x j + 1) else 0) := by
  rfl

/-- Coordinatewise evaluation of `wunderlingTippingField`. -/
@[simp, grind =] lemma wunderlingTippingField_apply (N : ℕ) (tau Tlimit : Fin N → ℝ)
    (s : Fin N → Fin N → ℝ) (dGMT d : ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    wunderlingTippingField N tau Tlimit s dGMT d x i = (1 / tau i) *
      (x i - x i ^ 3 + Real.sqrt (4 / 27) * (dGMT / Tlimit i) +
        d * ∑ j : Fin N, if j ≠ i then (s i j / 10) * (x j + 1) else 0) := by rfl

/-- For any two nowhere-vanishing timescale vectors $\tau_1, \tau_2 : \mathrm{Fin}\, N \to
\mathbb{R}$, `wunderlingTippingField` has the exact same set of equilibria. -/
theorem wunderlingTippingField_equilibria_timescale_invariant {N : ℕ}
    {tau₁ tau₂ Tlimit : Fin N → ℝ} (htau₁ : ∀ i, tau₁ i ≠ 0) (htau₂ : ∀ i, tau₂ i ≠ 0)
    (s : Fin N → Fin N → ℝ) (dGMT d : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    wunderlingTippingField N tau₁ Tlimit s dGMT d x = 0 ↔
      wunderlingTippingField N tau₂ Tlimit s dGMT d x = 0 := by
  simp only [PiLp.ext_iff, PiLp.zero_apply, wunderlingTippingField_apply, mul_eq_zero,
    one_div, inv_eq_zero]; exact forall_congr' fun i ↦ by simp [htau₁ i, htau₂ i]

/-- For a single climate tipping element ($N = 1$, $d = 0$) with $\tau_0 > 0$ and
$T_{\mathrm{limit}, 0} > 0$, at $\Delta \mathrm{GMT} = T_{\mathrm{limit}, 0}$ and
$x^* = (-\sqrt{1/3})$, the vector field and its spatial Fréchet derivative vanish at $x^*$
($1 - 3(x^*_0)^2 = 0$), whereas for every post-tipping forcing
$\Delta \mathrm{GMT} > T_{\mathrm{limit}, 0}$, the drift at $x^*$ is strictly positive. -/
theorem wunderlingSingleElement_saddleNode_eq {tau Tlimit : Fin 1 → ℝ}
    (s : Fin 1 → Fin 1 → ℝ) (htau : 0 < tau 0) (hT : 0 < Tlimit 0) :
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-Real.sqrt (1 / 3)]
    wunderlingTippingField 1 tau Tlimit s (Tlimit 0) 0 xStar = 0 ∧
      1 - 3 * (xStar 0) ^ 2 = 0 ∧
      fderiv ℝ (wunderlingTippingField 1 tau Tlimit s (Tlimit 0) 0) xStar = 0 ∧
      ∀ {dGMT : ℝ}, Tlimit 0 < dGMT →
        0 < wunderlingTippingField 1 tau Tlimit s dGMT 0 xStar 0 := by
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-Real.sqrt (1 / 3)]
  have hx0 : xStar 0 = -Real.sqrt (1 / 3) := rfl
  have hxsq : (xStar 0) ^ 2 = 1 / 3 := by rw [hx0, neg_sq, Real.sq_sqrt (by norm_num)]
  have hderiv1 : 1 - 3 * (xStar 0) ^ 2 = 0 := by rw [hxsq]; norm_num
  have hsqrt : Real.sqrt (4 / 27) = (2 / 3) * Real.sqrt (1 / 3) := by
    rw [show (4 / 27 : ℝ) = (2 / 3) ^ 2 * (1 / 3) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hbase : xStar 0 - (xStar 0) ^ 3 + Real.sqrt (4 / 27) = 0 := by
    rw [show xStar 0 - (xStar 0) ^ 3 = xStar 0 * (1 - (xStar 0) ^ 2) by ring,
      hxsq, hx0, hsqrt]; ring
  have heq : wunderlingTippingField 1 tau Tlimit s (Tlimit 0) 0 xStar = 0 := by
    ext i; fin_cases i; change wunderlingTippingField 1 tau Tlimit s (Tlimit 0) 0 xStar 0 = 0
    simp only [wunderlingTippingField_apply, zero_mul, add_zero]
    rw [div_self hT.ne', mul_one, hbase, mul_zero]
  have hfderiv : fderiv ℝ (wunderlingTippingField 1 tau Tlimit s (Tlimit 0) 0) xStar = 0 := by
    refine fderiv_lp1_zero (f0 := fun y : EuclideanSpace ℝ (Fin 1) ↦
        (1 / tau 0) * (y 0 - y 0 ^ 3 + Real.sqrt (4 / 27) * (Tlimit 0 / Tlimit 0))) ?_
        fun y ↦ by simp [wunderlingTippingField_apply]
    have hsub :=
      ((coordCLM 1 0).hasFDerivAt (x := xStar)).fun_sub (hasFDerivAt_pow_coord 1 0 3 xStar)
    refine ((hsub.add_const (Real.sqrt (4 / 27) * (Tlimit 0 / Tlimit 0))).const_mul
      (1 / tau 0)).congr_fderiv ?_
    ext v; simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub, coordCLM_apply, zero_apply]
    calc (1 / tau 0) * (v 0 - 3 * xStar 0 ^ 2 * v 0)
        = (1 / tau 0) * ((1 - 3 * xStar 0 ^ 2) * v 0) := by ring
      _ = 0 := by rw [hderiv1, zero_mul, mul_zero]
  refine ⟨heq, hderiv1, hfderiv, fun {dGMT} hdGMT ↦ ?_⟩
  simp only [wunderlingTippingField_apply, zero_mul, add_zero]
  refine mul_pos (one_div_pos.mpr htau) ?_
  have hgt : 1 < dGMT / Tlimit 0 := (one_lt_div hT).mpr hdGMT
  have hs_pos : 0 < Real.sqrt (4 / 27) := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

end WunderlingTippingModel

/-! ### Section 2.4.3: Gene Regulatory Network (GRN) Hill-equation model -/

section GRNHillModel

/-- Gene Regulatory Network (GRN) Hill-equation vector field with Hill cooperativity $2$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def grnHillField (N : ℕ) (alpha beta K Ka Ki : ℝ)
    (A : Fin N → Fin N → Int) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    (alpha * (x i) ^ 2 / ((x i) ^ 2 + K ^ 2) +
      ∑ j : Fin N, if A j i = 1 then beta * (x j) ^ 2 / ((x j) ^ 2 + Ka ^ 2) else 0) *
      (∏ j : Fin N, if A j i = -1 then Ki ^ 2 / ((x j) ^ 2 + Ki ^ 2) else 1) - x i

/-- Unfolded function definition of `grnHillField`. -/
theorem grnHillField_def (N : ℕ) (alpha beta K Ka Ki : ℝ) (A : Fin N → Fin N → Int) :
    grnHillField N alpha beta K Ka Ki A = fun x ↦
      WithLp.toLp 2 fun i : Fin N ↦
        (alpha * (x i) ^ 2 / ((x i) ^ 2 + K ^ 2) +
          ∑ j : Fin N, if A j i = 1 then beta * (x j) ^ 2 / ((x j) ^ 2 + Ka ^ 2) else 0) *
          (∏ j : Fin N, if A j i = -1 then Ki ^ 2 / ((x j) ^ 2 + Ki ^ 2) else 1) - x i := by
  rfl

/-- Coordinatewise evaluation of `grnHillField`. -/
@[simp, grind =] lemma grnHillField_apply (N : ℕ) (alpha beta K Ka Ki : ℝ)
    (A : Fin N → Fin N → Int) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    grnHillField N alpha beta K Ka Ki A x i =
      (alpha * (x i) ^ 2 / ((x i) ^ 2 + K ^ 2) +
        ∑ j : Fin N, if A j i = 1 then beta * (x j) ^ 2 / ((x j) ^ 2 + Ka ^ 2) else 0) *
        (∏ j : Fin N, if A j i = -1 then Ki ^ 2 / ((x j) ^ 2 + Ki ^ 2) else 1) - x i := by rfl

/-- Under positive Hill dissociation constants $K, K_a, K_i > 0$ and $\beta \ge 0$, all Hill
denominators of `grnHillField` are strictly positive across $\mathbb{R}^N$, and whenever $x_i = 0$,
the $i$-th velocity coordinate is non-negative (inward boundary flow on $[0, \infty)^N$). -/
theorem grnHillField_nonneg_on_zero_coord {N : ℕ} (alpha : ℝ) {beta K Ka Ki : ℝ}
    (hbeta : 0 ≤ beta) (hK : 0 < K) (hKa : 0 < Ka) (hKi : 0 < Ki)
    (A : Fin N → Fin N → Int) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (0 < (x i) ^ 2 + K ^ 2 ∧
      ∀ j : Fin N, 0 < (x j) ^ 2 + Ka ^ 2 ∧ 0 < (x j) ^ 2 + Ki ^ 2) ∧
      (x i = 0 → 0 ≤ grnHillField N alpha beta K Ka Ki A x i) := by
  refine ⟨⟨add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hK), fun j ↦
      ⟨add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hKa),
       add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hKi)⟩⟩, fun hxi ↦ ?_⟩
  rw [grnHillField_apply, hxi]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    zero_div, sub_zero]
  refine mul_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.prod_nonneg fun j _ ↦ ?_)
  · split_ifs
    · exact div_nonneg (mul_nonneg hbeta (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact le_rfl
  · split_ifs
    · exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact zero_le_one

/-- Single-gene ($N = 1$, $A = 0$, $K = 1/2$) saddle-node bifurcation and ghost bottleneck: at
$\alpha = 1$ and $x^* = 1/2$, both `grnHillField` and its spatial Fréchet derivative vanish; for
every $\alpha < 1$ and $x_0 > 0$, `grnHillField` is strictly negative at coordinate $0$. -/
theorem grnSingleGene_saddleNode (beta Ka Ki : ℝ) :
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    grnHillField 1 1 beta (1 / 2) Ka Ki 0 xStar = 0 ∧
      fderiv ℝ (grnHillField 1 1 beta (1 / 2) Ka Ki 0) xStar = 0 ∧
      ∀ {alpha : ℝ}, alpha < 1 →
        ∀ x : EuclideanSpace ℝ (Fin 1), 0 < x 0 →
          grnHillField 1 alpha beta (1 / 2) Ka Ki 0 x 0 < 0 := by
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hx : xStar 0 = 1 / 2 := rfl
  have hval : ∀ (alpha : ℝ) (x : EuclideanSpace ℝ (Fin 1)), grnHillField 1 alpha beta (1 / 2)
      Ka Ki 0 x 0 = alpha * (x 0) ^ 2 / ((x 0) ^ 2 + (1 / 2) ^ 2) - x 0 := fun alpha x ↦ by
    simp [grnHillField_apply]
  have heq : grnHillField 1 1 beta (1 / 2) Ka Ki 0 xStar = 0 := by
    ext i; fin_cases i; change grnHillField 1 1 beta (1 / 2) Ka Ki 0 xStar 0 = 0
    rw [hval, hx]; norm_num
  have hfderiv : fderiv ℝ (grnHillField 1 1 beta (1 / 2) Ka Ki 0) xStar = 0 := by
    let c0 := coordCLM 1 0
    have hden : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2 + (1 / 2 : ℝ) ^ 2) xStar ≠ 0 := by
      change xStar 0 ^ 2 + (1 / 2 : ℝ) ^ 2 ≠ 0; rw [hx]; norm_num
    have hinv := (hasDerivAt_inv hden).comp_hasFDerivAt xStar
      ((hasFDerivAt_pow_coord 1 0 2 xStar).add_const ((1 / 2 : ℝ) ^ 2))
    refine fderiv_lp1_zero
      (f0 := fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2 * (y 0 ^ 2 + (1 / 2 : ℝ) ^ 2)⁻¹ - y 0)
      (((hasFDerivAt_pow_coord 1 0 2 xStar).fun_mul hinv).fun_sub c0.hasFDerivAt |>.congr_fderiv
        (by ext v; simp [c0, coordCLM_apply, hx]; ring))
      fun y ↦ by simp [grnHillField_apply, div_eq_mul_inv]
  refine ⟨heq, hfderiv, fun {alpha} halpha1 x hx0 ↦ ?_⟩
  rw [hval, sub_lt_zero, div_lt_iff₀ (by positivity : 0 < (x 0) ^ 2 + (1 / 2 : ℝ) ^ 2)]
  have hid : (x 0) * ((x 0) ^ 2 + (1 / 2) ^ 2) - alpha * (x 0) ^ 2 =
      (x 0) * ((1 - alpha) * (x 0) + (x 0 - 1 / 2) ^ 2) := by ring
  have hpos : 0 < (x 0) * ((1 - alpha) * (x 0) + (x 0 - 1 / 2) ^ 2) :=
    mul_pos hx0 (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr halpha1) hx0) (sq_nonneg _))
  linarith

end GRNHillModel

end Papers.arxiv_2604_05194
