module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Papers.arxiv_2605_11539.Tightness

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-!
# Fréchet Derivative and Outer Row-Sum Bounds for the Min-Max Operator

This module formalizes the Banach-space formulation, exact Fréchet derivative, partial-derivative
box enclosures, and outer row-sum bounds from Section 5.1 of Angel, Ray, and Spinka
(`arXiv:2605.11539v1`) on $\ell_\infty(2\mathbb{Z})$, modeled canonically as
`BoundedContinuousFunction ℤ ℝ` (`ℤ →ᵇ ℝ`, indexing even integers $2k$ by $k : \mathbb{Z}$), in
Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.evenSeqOfCdf`, `Papers.arxiv_2605_11539.psiEven`,
  `Papers.arxiv_2605_11539.psiEven_evenSeqOfCdf`: embedding integer CDFs into `ℤ →ᵇ ℝ` and the
  full-round operator $\Psi$ on even-indexed sequences.
* `Papers.arxiv_2605_11539.innerH`, `Papers.arxiv_2605_11539.factorJ`,
  `Papers.arxiv_2605_11539.dRoundStepGX`, `Papers.arxiv_2605_11539.dRoundStepGY`,
  `Papers.arxiv_2605_11539.dRoundStepGZ`, `Papers.arxiv_2605_11539.dPsiOp`,
  `Papers.arxiv_2605_11539.hasFDerivAt_psiEven`: exact partial derivatives of $g(x,y,z)$ and
  global Fréchet differentiability of `psiEven d` on `ℤ →ᵇ ℝ`.
* `Papers.arxiv_2605_11539.dRoundStepG_x_mem_Icc`,
  `Papers.arxiv_2605_11539.dRoundStepG_y_mem_Icc`,
  `Papers.arxiv_2605_11539.dRoundStepG_z_mem_Icc`,
  `Papers.arxiv_2605_11539.lem_upper_bound_derivative`,
  `Papers.arxiv_2605_11539.dPsiOpRowSum`,
  `Papers.arxiv_2605_11539.dPsiOp_rowSum_le_of_gt`,
  `Papers.arxiv_2605_11539.dPsiOp_rowSum_le_of_lt`: box bounds on the partial derivatives and
  outer row-sum bounds for monotone CDF sequences.

## Source correspondence

* Section 5.1, Equations (9)–(10) (`minmax_tree.tex`, lines 930–963): `innerH`, `factorJ`,
  `dRoundStepGX`, `dRoundStepGY`, `dRoundStepGZ`, `dPsiOp`, `hasFDerivAt_psiEven`.
* Section 5.1, Lemma 5.2 (`minmax_tree.tex`, lines 965–975): `dRoundStepG_x_mem_Icc`,
  `dRoundStepG_y_mem_Icc`, `dRoundStepG_z_mem_Icc`, `lem_upper_bound_derivative`.
* Section 5.1, Lemma 5.3 (`minmax_tree.tex`, lines 977–997): `dPsiOpRowSum`,
  `dPsiOp_rowSum_le_of_gt`, `dPsiOp_rowSum_le_of_lt`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2605_11539

/-! ### 1. The Banach Space $\ell_\infty(2\mathbb{Z})$ and Even-Grid Operator $\Psi$ -/

private noncomputable def bcfOfBound (f : ℤ → ℝ) (M : ℝ) (hM : ∀ k : ℤ, |f k| ≤ M) : ℤ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (2 * M) fun i j ↦ by
    rw [Real.dist_eq]
    calc
      |f i - f j| ≤ |f i| + |f j| := abs_sub (f i) (f j)
      _ ≤ M + M := add_le_add (hM i) (hM j)
      _ = 2 * M := by ring

private lemma bcfOfBound_apply (f : ℤ → ℝ) (M : ℝ) (hM : ∀ k : ℤ, |f k| ≤ M) (k : ℤ) :
    bcfOfBound f M hM k = f k := rfl

/-- Embed an integer cumulative distribution function `F` into `ℤ →ᵇ ℝ` by restricting to even
integers `k ↦ F (2 * k)`. -/
noncomputable def evenSeqOfCdf (F : ℤ → ℝ) (hF : IsIntCdf F) : ℤ →ᵇ ℝ :=
  bcfOfBound (fun k ↦ F (2 * k)) 1 fun k ↦ by
    rw [abs_of_nonneg (hF.nonneg (2 * k))]
    exact hF.le_one (2 * k)

theorem evenSeqOfCdf_def (F : ℤ → ℝ) (hF : IsIntCdf F) (k : ℤ) :
    evenSeqOfCdf F hF k = F (2 * k) := by rfl

@[simp]
theorem evenSeqOfCdf_apply (F : ℤ → ℝ) (hF : IsIntCdf F) (k : ℤ) :
    evenSeqOfCdf F hF k = F (2 * k) := by rfl

/-- `evenSeqOfCdf F hF` is monotone. -/
theorem evenSeqOfCdf_monotone {F : ℤ → ℝ} (hF : IsIntCdf F) :
    Monotone (evenSeqOfCdf F hF) :=
  fun _ _ h ↦ hF.monotone (by lia)

/-- Every coordinate of `evenSeqOfCdf F hF` lies in `[0, 1]`. -/
theorem evenSeqOfCdf_mem_Icc {F : ℤ → ℝ} (hF : IsIntCdf F) (k : ℤ) :
    evenSeqOfCdf F hF k ∈ Icc (0 : ℝ) 1 :=
  hF.mem_Icc (2 * k)

/-- Inner auxiliary function
$H(x,y,z) = 1 - \frac{1}{2}(1 - \frac{x+y}{2})^d - \frac{1}{2}(1 - \frac{y+z}{2})^d$. -/
noncomputable def innerH (d : ℕ) (x y z : ℝ) : ℝ :=
  1 - (1 - (x + y) / 2) ^ d / 2 - (1 - (y + z) / 2) ^ d / 2

theorem innerH_def (d : ℕ) (x y z : ℝ) :
    innerH d x y z = 1 - (1 - (x + y) / 2) ^ d / 2 - (1 - (y + z) / 2) ^ d / 2 := by rfl

/-- `roundStepG d x y z` equals `innerH d x y z ^ d`. -/
theorem roundStepG_eq_innerH_pow (d : ℕ) (x y z : ℝ) :
    roundStepG d x y z = innerH d x y z ^ d := by
  rw [roundStepG_def, innerH_def]
  ring

private lemma abs_one_sub_avg_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |1 - (x + y) / 2| ≤ 1 + M := by
  have havg : |(x + y) / 2| ≤ M := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le x y]
  calc
    |1 - (x + y) / 2| ≤ |1| + |(x + y) / 2| := abs_sub 1 ((x + y) / 2)
    _ ≤ 1 + M := by rw [abs_one]; linarith

private lemma abs_innerH_le (d : ℕ) {x y z M : ℝ}
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    |innerH d x y z| ≤ 1 + (1 + M) ^ d := by
  have h1 : |(1 - (x + y) / 2) ^ d| ≤ (1 + M) ^ d := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_one_sub_avg_le hx hy) d
  have h2 : |(1 - (y + z) / 2) ^ d| ≤ (1 + M) ^ d := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_one_sub_avg_le hy hz) d
  have hsub : |innerH d x y z| ≤
      |1 - (1 - (x + y) / 2) ^ d / 2| + |(1 - (y + z) / 2) ^ d / 2| := by
    rw [innerH_def]
    exact abs_sub _ _
  have hsub1 : |1 - (1 - (x + y) / 2) ^ d / 2| ≤ 1 + |(1 - (x + y) / 2) ^ d / 2| := by
    simpa [abs_one] using abs_sub (1 : ℝ) ((1 - (x + y) / 2) ^ d / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsub hsub1
  linarith

/-- The full-round distributional operator $\Psi$ acting on $\ell_\infty(2\mathbb{Z}) \simeq$
`ℤ →ᵇ ℝ` by `(psiEven d x) k = roundStepG d (x (k - 1)) (x k) (x (k + 1))`. -/
noncomputable def psiEven (d : ℕ) (x : ℤ →ᵇ ℝ) : ℤ →ᵇ ℝ :=
  bcfOfBound (fun k ↦ roundStepG d (x (k - 1)) (x k) (x (k + 1)))
    ((1 + (1 + ‖x‖) ^ d) ^ d) fun k ↦ by
      rw [roundStepG_eq_innerH_pow, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_innerH_le d
          (by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm (k - 1))
          (by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm k)
          (by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm (k + 1))) d

theorem psiEven_def (d : ℕ) (x : ℤ →ᵇ ℝ) (k : ℤ) :
    psiEven d x k = roundStepG d (x (k - 1)) (x k) (x (k + 1)) := by rfl

@[simp]
theorem psiEven_apply (d : ℕ) (x : ℤ →ᵇ ℝ) (k : ℤ) :
    psiEven d x k = roundStepG d (x (k - 1)) (x k) (x (k + 1)) := by rfl

/-- `psiEven d` commutes with embedding integer CDFs into `ℤ →ᵇ ℝ`. -/
theorem psiEven_evenSeqOfCdf {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ} (hF : IsIntCdf F) :
    psiEven d (evenSeqOfCdf F hF) = evenSeqOfCdf (psiOp d F) (isIntCdf_psiOp hd hF) := by
  ext k
  rw [psiEven_apply, evenSeqOfCdf_apply, evenSeqOfCdf_apply, evenSeqOfCdf_apply,
    evenSeqOfCdf_apply, psiOp_apply_eq_roundStepG]
  congr 2 <;> ring

/-- One-round evolution of `gameCdf d n` on `ℤ →ᵇ ℝ`. -/
theorem psiEven_evenSeqOfCdf_gameCdf {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    psiEven d (evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n)) =
      evenSeqOfCdf (gameCdf d (n + 1)) (isIntCdf_gameCdf d (n + 1)) := by
  rw [psiEven_evenSeqOfCdf hd (isIntCdf_gameCdf d n)]
  ext k
  rw [evenSeqOfCdf_apply, evenSeqOfCdf_apply, gameCdf_succ hd n]

/-! ### 2. Partial Derivatives and Fréchet Derivative of `psiEven` -/

/-- Derivative factor $j(x, y) = (1 - \frac{x + y}{2})^{d - 1}$. -/
noncomputable def factorJ (d : ℕ) (x y : ℝ) : ℝ :=
  (1 - (x + y) / 2) ^ (d - 1)

theorem factorJ_def (d : ℕ) (x y : ℝ) :
    factorJ d x y = (1 - (x + y) / 2) ^ (d - 1) := by rfl

/-- Partial derivative $\partial_x g(x, y, z) = \frac{d^2}{4} H(x,y,z)^{d-1} j(x,y)$. -/
noncomputable def dRoundStepGX (d : ℕ) (x y z : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 / 4) * innerH d x y z ^ (d - 1) * factorJ d x y

/-- Partial derivative $\partial_y g(x, y, z) = \frac{d^2}{4} H(x,y,z)^{d-1} (j(x,y)+j(y,z))$. -/
noncomputable def dRoundStepGY (d : ℕ) (x y z : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 / 4) * innerH d x y z ^ (d - 1) * (factorJ d x y + factorJ d y z)

/-- Partial derivative $\partial_z g(x, y, z) = \frac{d^2}{4} H(x,y,z)^{d-1} j(y,z)$. -/
noncomputable def dRoundStepGZ (d : ℕ) (x y z : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 / 4) * innerH d x y z ^ (d - 1) * factorJ d y z

theorem dRoundStepG_x_def (d : ℕ) (x y z : ℝ) :
    dRoundStepGX d x y z = ((d : ℝ) ^ 2 / 4) * innerH d x y z ^ (d - 1) * factorJ d x y := by rfl

theorem dRoundStepG_y_def (d : ℕ) (x y z : ℝ) :
    dRoundStepGY d x y z =
      ((d : ℝ) ^ 2 / 4) * innerH d x y z ^ (d - 1) * (factorJ d x y + factorJ d y z) := by rfl

theorem dRoundStepG_z_def (d : ℕ) (x y z : ℝ) :
    dRoundStepGZ d x y z = ((d : ℝ) ^ 2 / 4) * innerH d x y z ^ (d - 1) * factorJ d y z := by rfl

/-- The middle partial derivative is the sum of the two outer partial derivatives. -/
theorem dRoundStepG_y_eq_add (d : ℕ) (x y z : ℝ) :
    dRoundStepGY d x y z = dRoundStepGX d x y z + dRoundStepGZ d x y z := by
  rw [dRoundStepG_x_def, dRoundStepG_y_def, dRoundStepG_z_def]
  ring

private lemma abs_dRoundStepG_sum_le (d : ℕ) {x y z M : ℝ} (hM : 0 ≤ M)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    |dRoundStepGX d x y z| + |dRoundStepGY d x y z| + |dRoundStepGZ d x y z| ≤
      (d : ℝ) ^ 2 * (1 + (1 + M) ^ d) ^ (d - 1) * (1 + M) ^ (d - 1) := by
  have hH : |innerH d x y z ^ (d - 1)| ≤ (1 + (1 + M) ^ d) ^ (d - 1) := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_innerH_le d hx hy hz) (d - 1)
  have hJ1 : |factorJ d x y| ≤ (1 + M) ^ (d - 1) := by
    rw [factorJ_def, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_one_sub_avg_le hx hy) (d - 1)
  have hJ2 : |factorJ d y z| ≤ (1 + M) ^ (d - 1) := by
    rw [factorJ_def, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_one_sub_avg_le hy hz) (d - 1)
  have hcoeff : 0 ≤ (d : ℝ) ^ 2 / 4 := by positivity
  have hA : 0 ≤ (1 + (1 + M) ^ d) ^ (d - 1) := by positivity
  have hB : 0 ≤ (1 + M) ^ (d - 1) := by positivity
  have hdx : |dRoundStepGX d x y z| ≤
      ((d : ℝ) ^ 2 / 4) * (1 + (1 + M) ^ d) ^ (d - 1) * (1 + M) ^ (d - 1) := by
    rw [dRoundStepG_x_def, abs_mul, abs_mul, abs_of_nonneg hcoeff]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hH hcoeff) hJ1 (abs_nonneg _)
      (mul_nonneg hcoeff hA)
  have hdz : |dRoundStepGZ d x y z| ≤
      ((d : ℝ) ^ 2 / 4) * (1 + (1 + M) ^ d) ^ (d - 1) * (1 + M) ^ (d - 1) := by
    rw [dRoundStepG_z_def, abs_mul, abs_mul, abs_of_nonneg hcoeff]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hH hcoeff) hJ2 (abs_nonneg _)
      (mul_nonneg hcoeff hA)
  have hdy : |dRoundStepGY d x y z| ≤ |dRoundStepGX d x y z| + |dRoundStepGZ d x y z| := by
    rw [dRoundStepG_y_eq_add]
    exact abs_add_le _ _
  linarith [hB]

private noncomputable def dPsiConst (d : ℕ) (x : ℤ →ᵇ ℝ) : ℝ :=
  (d : ℝ) ^ 2 * (1 + (1 + ‖x‖) ^ d) ^ (d - 1) * (1 + ‖x‖) ^ (d - 1)

private lemma dPsiFun_abs_le (d : ℕ) (x v : ℤ →ᵇ ℝ) (k : ℤ) :
    |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * v (k - 1) +
      dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * v k +
      dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * v (k + 1)| ≤
      dPsiConst d x * ‖v‖ := by
  have hx1 : |x (k - 1)| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm (k - 1)
  have hx2 : |x k| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm k
  have hx3 : |x (k + 1)| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm (k + 1)
  have hv1 : |v (k - 1)| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm (k - 1)
  have hv2 : |v k| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm k
  have hv3 : |v (k + 1)| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm (k + 1)
  have hsum := abs_dRoundStepG_sum_le d (norm_nonneg x) hx1 hx2 hx3
  have h1 : |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * v (k - 1)| ≤
      |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1))| * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
  have h2 : |dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * v k| ≤
      |dRoundStepGY d (x (k - 1)) (x k) (x (k + 1))| * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv2 (abs_nonneg _)
  have h3 : |dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * v (k + 1)| ≤
      |dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1))| * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv3 (abs_nonneg _)
  have htri :
      |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * v (k - 1) +
        dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * v k +
        dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * v (k + 1)| ≤
        (|dRoundStepGX d (x (k - 1)) (x k) (x (k + 1))| +
          |dRoundStepGY d (x (k - 1)) (x k) (x (k + 1))| +
          |dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1))|) * ‖v‖ := by
    calc
      _ ≤ |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * v (k - 1) +
            dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * v k| +
            |dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * v (k + 1)| := abs_add_le _ _
      _ ≤ |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * v (k - 1)| +
            |dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * v k| +
            |dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * v (k + 1)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  exact htri.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg v))

/-- The Fréchet derivative operator
$D\Psi|_x : \ell_\infty(2\mathbb{Z}) \to \ell_\infty(2\mathbb{Z})$ as a bounded linear operator
on `ℤ →ᵇ ℝ`. -/
noncomputable def dPsiOp (d : ℕ) (x : ℤ →ᵇ ℝ) : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        bcfOfBound
          (fun k ↦ dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * v (k - 1) +
            dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * v k +
            dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * v (k + 1))
          (dPsiConst d x * ‖v‖) (dPsiFun_abs_le d x v)
      map_add' := fun v w ↦ by
        ext k
        simp only [bcfOfBound_apply, add_apply]
        ring
      map_smul' := fun c v ↦ by
        ext k
        simp only [bcfOfBound_apply, smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    (dPsiConst d x) fun v ↦ by
      refine (BoundedContinuousFunction.norm_le (mul_nonneg (by dsimp [dPsiConst]; positivity)
        (norm_nonneg v))).mpr fun k ↦ ?_
      simpa [Real.norm_eq_abs, bcfOfBound_apply] using dPsiFun_abs_le d x v k

@[simp]
theorem dPsiOp_apply (d : ℕ) (x v : ℤ →ᵇ ℝ) (k : ℤ) :
    dPsiOp d x v k =
      dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * v (k - 1) +
        dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * v k +
        dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * v (k + 1) := by rfl

private lemma pow_taylor_rem_succ_le (m : ℕ) {u δ B : ℝ} (hB1 : 1 ≤ B) (hB : |u| + |δ| ≤ B) :
    |(u + δ) ^ (m + 1) - u ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * u ^ m * δ| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ (m + 1) * δ ^ 2 := by
  induction m with
  | zero =>
    have hzero : (u + δ) ^ 1 - u ^ 1 - ((1 : ℕ) : ℝ) * u ^ 0 * δ = 0 := by
      simp
    rw [hzero, abs_zero]
    positivity
  | succ k ih =>
    set R := (u + δ) ^ (k + 1) - u ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * u ^ k * δ
    have hid :
        (u + δ) ^ (k + 2) - u ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * u ^ (k + 1) * δ =
          (u + δ) * R + ((k + 1 : ℕ) : ℝ) * u ^ k * δ ^ 2 := by
      dsimp only [R]
      push_cast
      rw [pow_succ (u + δ) (k + 1), pow_succ u (k + 1)]
      ring
    have hud : |u + δ| ≤ B := (abs_add_le u δ).trans hB
    have hu : |u| ≤ B := by linarith [abs_nonneg δ]
    have huk : |u ^ k| ≤ B ^ (k + 2) := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg u) hu k).trans
        (pow_le_pow_right₀ hB1 (by lia : k ≤ k + 2))
    have hB0 : 0 ≤ B := by linarith
    have hterm1 : |(u + δ) * R| ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * B ^ (k + 2) * δ ^ 2 := by
      rw [abs_mul]
      calc
        |u + δ| * |R| ≤ B * (((k + 1 : ℕ) : ℝ) ^ 2 * B ^ (k + 1) * δ ^ 2) :=
          mul_le_mul hud ih (abs_nonneg R) hB0
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * B ^ (k + 2) * δ ^ 2 := by
          rw [pow_succ B (k + 1)]; ring
    have hterm2 : |((k + 1 : ℕ) : ℝ) * u ^ k * δ ^ 2| ≤
        ((k + 1 : ℕ) : ℝ) * B ^ (k + 2) * δ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
        abs_of_nonneg (sq_nonneg δ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left huk (by positivity)) (sq_nonneg δ)
    have hcoeff : ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    rw [hid]
    calc
      |(u + δ) * R + ((k + 1 : ℕ) : ℝ) * u ^ k * δ ^ 2|
        ≤ |(u + δ) * R| + |((k + 1 : ℕ) : ℝ) * u ^ k * δ ^ 2| := abs_add_le _ _
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * B ^ (k + 2) * δ ^ 2 +
            ((k + 1 : ℕ) : ℝ) * B ^ (k + 2) * δ ^ 2 := add_le_add hterm1 hterm2
      _ = (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) * (B ^ (k + 2) * δ ^ 2) := by ring
      _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * (B ^ (k + 2) * δ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = ((k + 2 : ℕ) : ℝ) ^ 2 * B ^ (k + 2) * δ ^ 2 := by ring

private lemma pow_taylor_rem_le {d : ℕ} (hd : 1 ≤ d) {u δ B : ℝ}
    (hB1 : 1 ≤ B) (hB : |u| + |δ| ≤ B) :
    |(u + δ) ^ d - u ^ d - (d : ℝ) * u ^ (d - 1) * δ| ≤ (d : ℝ) ^ 2 * B ^ d * δ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : d ≠ 0)
  simpa using pow_taylor_rem_succ_le m hB1 hB

private lemma roundStepG_taylor_rem_le {d : ℕ} (hd : 1 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    {a b c h₁ h₂ h₃ r : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hh₁ : |h₁| ≤ r) (hh₂ : |h₂| ≤ r) (hh₃ : |h₃| ≤ r) :
    |roundStepG d (a + h₁) (b + h₂) (c + h₃) - roundStepG d a b c -
        (dRoundStepGX d a b c * h₁ + dRoundStepGY d a b c * h₂ + dRoundStepGZ d a b c * h₃)| ≤
      ((d : ℝ) ^ 3 * (1 + (1 + (d : ℝ) + (d : ℝ) ^ 2) * (2 + M) ^ d) ^ d * (2 + M) ^ d +
        (d : ℝ) ^ 2 * (1 + (1 + (d : ℝ) + (d : ℝ) ^ 2) * (2 + M) ^ d) ^ d *
          (((d : ℝ) + (d : ℝ) ^ 2) * (2 + M) ^ d) ^ 2) * r ^ 2 := by
  set B₁ : ℝ := 2 + M
  have hB₁_ge1 : 1 ≤ B₁ := by dsimp [B₁]; linarith
  have hB₁_pow : 1 ≤ B₁ ^ d := one_le_pow₀ hB₁_ge1
  set u₁ : ℝ := 1 - (a + b) / 2
  set δ₁ : ℝ := -(h₁ + h₂) / 2
  set u₂ : ℝ := 1 - (b + c) / 2
  set δ₂ : ℝ := -(h₂ + h₃) / 2
  have hu₁ : |u₁| ≤ 1 + M := abs_one_sub_avg_le ha hb
  have hu₂ : |u₂| ≤ 1 + M := abs_one_sub_avg_le hb hc
  have hδ₁ : |δ₁| ≤ r := by
    dsimp [δ₁]
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le h₁ h₂]
  have hδ₂ : |δ₂| ≤ r := by
    dsimp [δ₂]
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le h₂ h₃]
  set R₁ : ℝ := (u₁ + δ₁) ^ d - u₁ ^ d - (d : ℝ) * u₁ ^ (d - 1) * δ₁
  set R₂ : ℝ := (u₂ + δ₂) ^ d - u₂ ^ d - (d : ℝ) * u₂ ^ (d - 1) * δ₂
  have hR₁ : |R₁| ≤ (d : ℝ) ^ 2 * B₁ ^ d * r ^ 2 := by
    have h := pow_taylor_rem_le hd hB₁_ge1 (show |u₁| + |δ₁| ≤ B₁ by dsimp [B₁]; linarith)
    have hsq : δ₁ ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg δ₁, sq_abs δ₁]
    exact h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hR₂ : |R₂| ≤ (d : ℝ) ^ 2 * B₁ ^ d * r ^ 2 := by
    have h := pow_taylor_rem_le hd hB₁_ge1 (show |u₂| + |δ₂| ≤ B₁ by dsimp [B₁]; linarith)
    have hsq : δ₂ ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg δ₂, sq_abs δ₂]
    exact h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  set H : ℝ := innerH d a b c
  set LH : ℝ := ((d : ℝ) / 4) * (factorJ d a b * (h₁ + h₂) + factorJ d b c * (h₂ + h₃))
  set EH : ℝ := -(1 / 2 : ℝ) * R₁ - (1 / 2 : ℝ) * R₂
  set ΔH : ℝ := LH + EH
  have hH_step : innerH d (a + h₁) (b + h₂) (c + h₃) = H + ΔH := by
    have h1 : 1 - (a + h₁ + (b + h₂)) / 2 = u₁ + δ₁ := by dsimp [u₁, δ₁]; ring
    have h2 : 1 - (b + h₂ + (c + h₃)) / 2 = u₂ + δ₂ := by dsimp [u₂, δ₂]; ring
    rw [innerH_def, h1, h2]
    dsimp [H, ΔH, LH, EH, R₁, R₂, innerH, factorJ, u₁, u₂, δ₁, δ₂]
    ring
  have hJ₁ : |factorJ d a b| ≤ B₁ ^ d := by
    rw [factorJ_def, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hu₁.trans (by dsimp [B₁]; linarith)) (d - 1)).trans
      (pow_le_pow_right₀ hB₁_ge1 (Nat.sub_le d 1))
  have hJ₂ : |factorJ d b c| ≤ B₁ ^ d := by
    rw [factorJ_def, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hu₂.trans (by dsimp [B₁]; linarith)) (d - 1)).trans
      (pow_le_pow_right₀ hB₁_ge1 (Nat.sub_le d 1))
  have hLH : |LH| ≤ (d : ℝ) * B₁ ^ d * r := by
    dsimp [LH]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) / 4)]
    have h1 : |factorJ d a b * (h₁ + h₂)| ≤ B₁ ^ d * (2 * r) := by
      rw [abs_mul]
      exact mul_le_mul hJ₁ ((abs_add_le h₁ h₂).trans (by linarith)) (abs_nonneg _) (by positivity)
    have h2 : |factorJ d b c * (h₂ + h₃)| ≤ B₁ ^ d * (2 * r) := by
      rw [abs_mul]
      exact mul_le_mul hJ₂ ((abs_add_le h₂ h₃).trans (by linarith)) (abs_nonneg _) (by positivity)
    calc
      ((d : ℝ) / 4) * |factorJ d a b * (h₁ + h₂) + factorJ d b c * (h₂ + h₃)|
        ≤ ((d : ℝ) / 4) * (|factorJ d a b * (h₁ + h₂)| + |factorJ d b c * (h₂ + h₃)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ ((d : ℝ) / 4) * (B₁ ^ d * (2 * r) + B₁ ^ d * (2 * r)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = (d : ℝ) * B₁ ^ d * r := by ring
  have hEH : |EH| ≤ (d : ℝ) ^ 2 * B₁ ^ d * r ^ 2 := by
    dsimp [EH]
    calc
      |-(1 / 2 : ℝ) * R₁ - (1 / 2 : ℝ) * R₂|
        ≤ |-(1 / 2 : ℝ) * R₁| + |(1 / 2 : ℝ) * R₂| := abs_sub _ _
      _ = (1 / 2 : ℝ) * |R₁| + (1 / 2 : ℝ) * |R₂| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * B₁ ^ d * r ^ 2) +
            (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * B₁ ^ d * r ^ 2) := by linarith
      _ = (d : ℝ) ^ 2 * B₁ ^ d * r ^ 2 := by ring
  have hr2_le : r ^ 2 ≤ r := by nlinarith
  have hΔH : |ΔH| ≤ ((d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d * r := by
    have hEHr : |EH| ≤ (d : ℝ) ^ 2 * B₁ ^ d * r :=
      hEH.trans (mul_le_mul_of_nonneg_left hr2_le (by positivity))
    calc
      |LH + EH| ≤ |LH| + |EH| := abs_add_le LH EH
      _ ≤ (d : ℝ) * B₁ ^ d * r + (d : ℝ) ^ 2 * B₁ ^ d * r := add_le_add hLH hEHr
      _ = ((d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d * r := by ring
  set B₂ : ℝ := 1 + (1 + (d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d
  have hB₂_ge1 : 1 ≤ B₂ := by dsimp [B₂]; nlinarith [hB₁_pow]
  have hH_abs : |H| ≤ 1 + B₁ ^ d := by
    have h1 := abs_innerH_le d ha hb hc
    have hpow : (1 + M) ^ d ≤ B₁ ^ d := pow_le_pow_left₀ (by linarith) (by dsimp [B₁]; linarith) d
    linarith
  have hΔH_le : |ΔH| ≤ ((d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d :=
    hΔH.trans (mul_le_of_le_one_right (by positivity) hr1)
  have hHB₂ : |H| + |ΔH| ≤ B₂ := by
    dsimp [B₂]; linarith
  set RH : ℝ := (H + ΔH) ^ d - H ^ d - (d : ℝ) * H ^ (d - 1) * ΔH
  have hRH : |RH| ≤ (d : ℝ) ^ 2 * B₂ ^ d * (((d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d) ^ 2 * r ^ 2 := by
    have h := pow_taylor_rem_le hd hB₂_ge1 hHB₂
    have hsq : ΔH ^ 2 ≤ (((d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d * r) ^ 2 := by
      rw [← sq_abs ΔH]
      exact pow_le_pow_left₀ (abs_nonneg ΔH) hΔH 2
    calc
      |RH| ≤ (d : ℝ) ^ 2 * B₂ ^ d * ΔH ^ 2 := h
      _ ≤ (d : ℝ) ^ 2 * B₂ ^ d * (((d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d * r) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (d : ℝ) ^ 2 * B₂ ^ d * (((d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d) ^ 2 * r ^ 2 := by ring
  have hHpow : |H ^ (d - 1)| ≤ B₂ ^ d := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg H) (by linarith [abs_nonneg ΔH]) (d - 1)).trans
      (pow_le_pow_right₀ hB₂_ge1 (Nat.sub_le d 1))
  have hmain :
      roundStepG d (a + h₁) (b + h₂) (c + h₃) - roundStepG d a b c -
        (dRoundStepGX d a b c * h₁ + dRoundStepGY d a b c * h₂ + dRoundStepGZ d a b c * h₃) =
      (d : ℝ) * H ^ (d - 1) * EH + RH := by
    rw [roundStepG_eq_innerH_pow, roundStepG_eq_innerH_pow, hH_step,
      dRoundStepG_x_def, dRoundStepG_y_def, dRoundStepG_z_def]
    dsimp [H, RH, ΔH, LH]
    ring
  rw [hmain]
  have hterm : |(d : ℝ) * H ^ (d - 1) * EH| ≤ (d : ℝ) ^ 3 * B₂ ^ d * B₁ ^ d * r ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    calc
      (d : ℝ) * |H ^ (d - 1)| * |EH|
        ≤ (d : ℝ) * B₂ ^ d * ((d : ℝ) ^ 2 * B₁ ^ d * r ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hHpow (Nat.cast_nonneg d)) hEH
            (abs_nonneg EH) (by positivity)
      _ = (d : ℝ) ^ 3 * B₂ ^ d * B₁ ^ d * r ^ 2 := by ring
  calc
    |(d : ℝ) * H ^ (d - 1) * EH + RH|
      ≤ |(d : ℝ) * H ^ (d - 1) * EH| + |RH| := abs_add_le _ _
    _ ≤ (d : ℝ) ^ 3 * B₂ ^ d * B₁ ^ d * r ^ 2 +
          (d : ℝ) ^ 2 * B₂ ^ d * (((d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d) ^ 2 * r ^ 2 :=
        add_le_add hterm hRH
    _ = ((d : ℝ) ^ 3 * B₂ ^ d * B₁ ^ d +
          (d : ℝ) ^ 2 * B₂ ^ d * (((d : ℝ) + (d : ℝ) ^ 2) * B₁ ^ d) ^ 2) * r ^ 2 := by ring

/-- Global Fréchet differentiability of `psiEven d`: for every $d \ge 1$ and
$x \in \ell_\infty(2\mathbb{Z})$, the operator `psiEven d` has Fréchet derivative
`dPsiOp d x` at `x`. -/
theorem hasFDerivAt_psiEven {d : ℕ} (hd : 1 ≤ d) (x : ℤ →ᵇ ℝ) :
    HasFDerivAt (psiEven d) (dPsiOp d x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set M : ℝ := ‖x‖
  set C : ℝ :=
    (d : ℝ) ^ 3 * (1 + (1 + (d : ℝ) + (d : ℝ) ^ 2) * (2 + M) ^ d) ^ d * (2 + M) ^ d +
      (d : ℝ) ^ 2 * (1 + (1 + (d : ℝ) + (d : ℝ) ^ 2) * (2 + M) ^ d) ^ d *
        (((d : ℝ) + (d : ℝ) ^ 2) * (2 + M) ^ d) ^ 2
  have hC0 : 0 ≤ C := by dsimp [C, M]; positivity
  set δ : ℝ := min 1 (ε / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := hh.le.trans (min_le_left _ _)
  have hhC : C * ‖h‖ ≤ ε := by
    have h1 : ‖h‖ ≤ ε / (C + 1) := hh.le.trans (min_le_right _ _)
    have h2 : C * ‖h‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h1 hC0
    have h3 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      C * ‖h‖ ≤ C * (ε / (C + 1)) := h2
      _ = (C / (C + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h3 hε.le
      _ = ε := one_mul ε
  have hnorm : ‖psiEven d (x + h) - psiEven d x - dPsiOp d x h‖ ≤ C * ‖h‖ ^ 2 := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun k ↦ ?_
    rw [Real.norm_eq_abs, sub_apply, sub_apply, psiEven_apply, psiEven_apply, dPsiOp_apply,
      add_apply, add_apply, add_apply]
    exact roundStepG_taylor_rem_le hd (norm_nonneg x)
      (by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm (k - 1))
      (by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm k)
      (by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm (k + 1))
      (norm_nonneg h) hh1
      (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (k - 1))
      (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm k)
      (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (k + 1))
  calc
    ‖psiEven d (x + h) - psiEven d x - dPsiOp d x h‖ ≤ C * ‖h‖ ^ 2 := hnorm
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hhC (norm_nonneg h)

/-! ### 3. Monotonicity, Derivative Box Bounds, and Outer Row-Sum Bounds -/

/-- `innerH d` maps `[0, 1]^3` into `[0, 1]`. -/
theorem innerH_mem_Icc (d : ℕ) {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    innerH d x y z ∈ Icc (0 : ℝ) 1 := by
  have h1 : (1 - (x + y) / 2) ^ d ∈ Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (by linarith [hx.2, hy.2]) d,
      pow_le_one₀ (by linarith [hx.2, hy.2]) (by linarith [hx.1, hy.1])⟩
  have h2 : (1 - (y + z) / 2) ^ d ∈ Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (by linarith [hy.2, hz.2]) d,
      pow_le_one₀ (by linarith [hy.2, hz.2]) (by linarith [hy.1, hz.1])⟩
  rw [innerH_def]
  exact ⟨by linarith [h1.2, h2.2], by linarith [h1.1, h2.1]⟩

/-- `innerH d` is nondecreasing in each argument on `[0, 1]^3`. -/
theorem innerH_mono (d : ℕ) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx₂ : x₂ ≤ 1) (hy₂ : y₂ ≤ 1) (hz₂ : z₂ ≤ 1)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    innerH d x₁ y₁ z₁ ≤ innerH d x₂ y₂ z₂ := by
  have h1 : (1 - (x₂ + y₂) / 2) ^ d ≤ (1 - (x₁ + y₁) / 2) ^ d :=
    pow_le_pow_left₀ (by linarith) (by linarith) d
  have h2 : (1 - (y₂ + z₂) / 2) ^ d ≤ (1 - (y₁ + z₁) / 2) ^ d :=
    pow_le_pow_left₀ (by linarith) (by linarith) d
  rw [innerH_def, innerH_def]
  linarith

/-- Diagonal identity `innerH d x x x = 1 - (1 - x) ^ d`. -/
theorem innerH_diag (d : ℕ) (x : ℝ) : innerH d x x x = 1 - (1 - x) ^ d := by
  rw [innerH_def, show (x + x) / 2 = x by ring]
  ring

/-- `factorJ d` maps `[0, 1]^2` into `[0, 1]`. -/
theorem factorJ_mem_Icc (d : ℕ) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    factorJ d x y ∈ Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg (by linarith [hx.2, hy.2]) _,
    pow_le_one₀ (by linarith [hx.2, hy.2]) (by linarith [hx.1, hy.1])⟩

/-- `factorJ d` is nonincreasing in each argument on `(-∞, 1]^2`. -/
theorem factorJ_anti (d : ℕ) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₂ : x₂ ≤ 1) (hy₂ : y₂ ≤ 1) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    factorJ d x₂ y₂ ≤ factorJ d x₁ y₁ :=
  pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)

/-- Diagonal identity `factorJ d x x = (1 - x) ^ (d - 1)`. -/
theorem factorJ_diag (d : ℕ) (x : ℝ) : factorJ d x x = (1 - x) ^ (d - 1) := by
  rw [factorJ_def, show (x + x) / 2 = x by ring]

/-- Nonnegativity of $\partial_x g$ on `[0, 1]^3`. -/
theorem dRoundStepG_x_nonneg (d : ℕ) {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ dRoundStepGX d x y z := by
  rw [dRoundStepG_x_def]
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (innerH_mem_Icc d hx hy hz).1 _))
    (factorJ_mem_Icc d hx hy).1

/-- Nonnegativity of $\partial_z g$ on `[0, 1]^3`. -/
theorem dRoundStepG_z_nonneg (d : ℕ) {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ dRoundStepGZ d x y z := by
  rw [dRoundStepG_z_def]
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (innerH_mem_Icc d hx hy hz).1 _))
    (factorJ_mem_Icc d hy hz).1

/-- Nonnegativity of $\partial_y g$ on `[0, 1]^3`. -/
theorem dRoundStepG_y_nonneg (d : ℕ) {x y z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ dRoundStepGY d x y z := by
  rw [dRoundStepG_y_eq_add]
  exact add_nonneg (dRoundStepG_x_nonneg d hx hy hz) (dRoundStepG_z_nonneg d hx hy hz)

/-- Sharp monotone–antitone box enclosure for $\partial_x g(x_1, x_2, x_3)$ when
`xᵢ ∈ [aᵢ, bᵢ] ⊆ [0, 1]`. -/
theorem dRoundStepG_x_mem_Icc (d : ℕ) {a₁ b₁ a₂ b₂ a₃ b₃ x₁ x₂ x₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ 1) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ 1)
    (ha₃ : 0 ≤ a₃) (hb₃ : b₃ ≤ 1)
    (hx₁ : x₁ ∈ Icc a₁ b₁) (hx₂ : x₂ ∈ Icc a₂ b₂) (hx₃ : x₃ ∈ Icc a₃ b₃) :
    dRoundStepGX d x₁ x₂ x₃ ∈
      Icc (((d : ℝ) ^ 2 / 4) * innerH d a₁ a₂ a₃ ^ (d - 1) * factorJ d b₁ b₂)
          (((d : ℝ) ^ 2 / 4) * innerH d b₁ b₂ b₃ ^ (d - 1) * factorJ d a₁ a₂) := by
  have ha₁I : a₁ ∈ Icc (0 : ℝ) 1 := ⟨ha₁, hx₁.1.trans (hx₁.2.trans hb₁)⟩
  have ha₂I : a₂ ∈ Icc (0 : ℝ) 1 := ⟨ha₂, hx₂.1.trans (hx₂.2.trans hb₂)⟩
  have ha₃I : a₃ ∈ Icc (0 : ℝ) 1 := ⟨ha₃, hx₃.1.trans (hx₃.2.trans hb₃)⟩
  have hb₁I : b₁ ∈ Icc (0 : ℝ) 1 := ⟨ha₁.trans (hx₁.1.trans hx₁.2), hb₁⟩
  have hb₂I : b₂ ∈ Icc (0 : ℝ) 1 := ⟨ha₂.trans (hx₂.1.trans hx₂.2), hb₂⟩
  have hx₁I : x₁ ∈ Icc (0 : ℝ) 1 := ⟨ha₁.trans hx₁.1, hx₁.2.trans hb₁⟩
  have hx₂I : x₂ ∈ Icc (0 : ℝ) 1 := ⟨ha₂.trans hx₂.1, hx₂.2.trans hb₂⟩
  have hx₃I : x₃ ∈ Icc (0 : ℝ) 1 := ⟨ha₃.trans hx₃.1, hx₃.2.trans hb₃⟩
  have hH_lo : innerH d a₁ a₂ a₃ ^ (d - 1) ≤ innerH d x₁ x₂ x₃ ^ (d - 1) :=
    pow_le_pow_left₀ (innerH_mem_Icc d ha₁I ha₂I ha₃I).1
      (innerH_mono d hx₁I.2 hx₂I.2 hx₃I.2 hx₁.1 hx₂.1 hx₃.1) _
  have hH_hi : innerH d x₁ x₂ x₃ ^ (d - 1) ≤ innerH d b₁ b₂ b₃ ^ (d - 1) :=
    pow_le_pow_left₀ (innerH_mem_Icc d hx₁I hx₂I hx₃I).1
      (innerH_mono d hb₁ hb₂ hb₃ hx₁.2 hx₂.2 hx₃.2) _
  have hJ_lo : factorJ d b₁ b₂ ≤ factorJ d x₁ x₂ :=
    factorJ_anti d hb₁ hb₂ hx₁.2 hx₂.2
  have hJ_hi : factorJ d x₁ x₂ ≤ factorJ d a₁ a₂ :=
    factorJ_anti d hx₁I.2 hx₂I.2 hx₁.1 hx₂.1
  rw [dRoundStepG_x_def]
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hH_lo (by positivity)) hJ_lo
      (factorJ_mem_Icc d hb₁I hb₂I).1
      (mul_nonneg (by positivity) (pow_nonneg (innerH_mem_Icc d hx₁I hx₂I hx₃I).1 _))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hH_hi (by positivity)) hJ_hi
      (factorJ_mem_Icc d hx₁I hx₂I).1
      (mul_nonneg (by positivity) (pow_nonneg ((innerH_mem_Icc d hx₁I hx₂I hx₃I).1.trans
        (innerH_mono d hb₁ hb₂ hb₃ hx₁.2 hx₂.2 hx₃.2)) _))

/-- Sharp monotone–antitone box enclosure for $\partial_z g(x_1, x_2, x_3)$ when
`xᵢ ∈ [aᵢ, bᵢ] ⊆ [0, 1]`. -/
theorem dRoundStepG_z_mem_Icc (d : ℕ) {a₁ b₁ a₂ b₂ a₃ b₃ x₁ x₂ x₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ 1) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ 1)
    (ha₃ : 0 ≤ a₃) (hb₃ : b₃ ≤ 1)
    (hx₁ : x₁ ∈ Icc a₁ b₁) (hx₂ : x₂ ∈ Icc a₂ b₂) (hx₃ : x₃ ∈ Icc a₃ b₃) :
    dRoundStepGZ d x₁ x₂ x₃ ∈
      Icc (((d : ℝ) ^ 2 / 4) * innerH d a₁ a₂ a₃ ^ (d - 1) * factorJ d b₂ b₃)
          (((d : ℝ) ^ 2 / 4) * innerH d b₁ b₂ b₃ ^ (d - 1) * factorJ d a₂ a₃) := by
  have ha₁I : a₁ ∈ Icc (0 : ℝ) 1 := ⟨ha₁, hx₁.1.trans (hx₁.2.trans hb₁)⟩
  have ha₂I : a₂ ∈ Icc (0 : ℝ) 1 := ⟨ha₂, hx₂.1.trans (hx₂.2.trans hb₂)⟩
  have ha₃I : a₃ ∈ Icc (0 : ℝ) 1 := ⟨ha₃, hx₃.1.trans (hx₃.2.trans hb₃)⟩
  have hb₂I : b₂ ∈ Icc (0 : ℝ) 1 := ⟨ha₂.trans (hx₂.1.trans hx₂.2), hb₂⟩
  have hb₃I : b₃ ∈ Icc (0 : ℝ) 1 := ⟨ha₃.trans (hx₃.1.trans hx₃.2), hb₃⟩
  have hx₁I : x₁ ∈ Icc (0 : ℝ) 1 := ⟨ha₁.trans hx₁.1, hx₁.2.trans hb₁⟩
  have hx₂I : x₂ ∈ Icc (0 : ℝ) 1 := ⟨ha₂.trans hx₂.1, hx₂.2.trans hb₂⟩
  have hx₃I : x₃ ∈ Icc (0 : ℝ) 1 := ⟨ha₃.trans hx₃.1, hx₃.2.trans hb₃⟩
  have hH_lo : innerH d a₁ a₂ a₃ ^ (d - 1) ≤ innerH d x₁ x₂ x₃ ^ (d - 1) :=
    pow_le_pow_left₀ (innerH_mem_Icc d ha₁I ha₂I ha₃I).1
      (innerH_mono d hx₁I.2 hx₂I.2 hx₃I.2 hx₁.1 hx₂.1 hx₃.1) _
  have hH_hi : innerH d x₁ x₂ x₃ ^ (d - 1) ≤ innerH d b₁ b₂ b₃ ^ (d - 1) :=
    pow_le_pow_left₀ (innerH_mem_Icc d hx₁I hx₂I hx₃I).1
      (innerH_mono d hb₁ hb₂ hb₃ hx₁.2 hx₂.2 hx₃.2) _
  have hJ_lo : factorJ d b₂ b₃ ≤ factorJ d x₂ x₃ :=
    factorJ_anti d hb₂ hb₃ hx₂.2 hx₃.2
  have hJ_hi : factorJ d x₂ x₃ ≤ factorJ d a₂ a₃ :=
    factorJ_anti d hx₂I.2 hx₃I.2 hx₂.1 hx₃.1
  rw [dRoundStepG_z_def]
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hH_lo (by positivity)) hJ_lo
      (factorJ_mem_Icc d hb₂I hb₃I).1
      (mul_nonneg (by positivity) (pow_nonneg (innerH_mem_Icc d hx₁I hx₂I hx₃I).1 _))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hH_hi (by positivity)) hJ_hi
      (factorJ_mem_Icc d hx₂I hx₃I).1
      (mul_nonneg (by positivity) (pow_nonneg ((innerH_mem_Icc d hx₁I hx₂I hx₃I).1.trans
        (innerH_mono d hb₁ hb₂ hb₃ hx₁.2 hx₂.2 hx₃.2)) _))

/-- Sharp monotone–antitone box enclosure for $\partial_y g(x_1, x_2, x_3)$ when
`xᵢ ∈ [aᵢ, bᵢ] ⊆ [0, 1]`. -/
theorem dRoundStepG_y_mem_Icc (d : ℕ) {a₁ b₁ a₂ b₂ a₃ b₃ x₁ x₂ x₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : b₁ ≤ 1) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ ≤ 1)
    (ha₃ : 0 ≤ a₃) (hb₃ : b₃ ≤ 1)
    (hx₁ : x₁ ∈ Icc a₁ b₁) (hx₂ : x₂ ∈ Icc a₂ b₂) (hx₃ : x₃ ∈ Icc a₃ b₃) :
    dRoundStepGY d x₁ x₂ x₃ ∈
      Icc (((d : ℝ) ^ 2 / 4) * innerH d a₁ a₂ a₃ ^ (d - 1) *
              (factorJ d b₁ b₂ + factorJ d b₂ b₃))
          (((d : ℝ) ^ 2 / 4) * innerH d b₁ b₂ b₃ ^ (d - 1) *
              (factorJ d a₁ a₂ + factorJ d a₂ a₃)) := by
  have hx := dRoundStepG_x_mem_Icc d ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hx₁ hx₂ hx₃
  have hz := dRoundStepG_z_mem_Icc d ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hx₁ hx₂ hx₃
  rw [dRoundStepG_y_eq_add]
  exact ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩

/-- Combined box enclosure for all three partial derivatives of `roundStepG d` over intervals
`[aᵢ, bᵢ] ⊆ [0, 1]`. -/
theorem lem_upper_bound_derivative (d : ℕ) {a₁ b₁ a₂ b₂ a₃ b₃ x₁ x₂ x₃ : ℝ}
    (h₁ : Icc a₁ b₁ ⊆ Icc (0 : ℝ) 1) (h₂ : Icc a₂ b₂ ⊆ Icc (0 : ℝ) 1)
    (h₃ : Icc a₃ b₃ ⊆ Icc (0 : ℝ) 1)
    (hx₁ : x₁ ∈ Icc a₁ b₁) (hx₂ : x₂ ∈ Icc a₂ b₂) (hx₃ : x₃ ∈ Icc a₃ b₃) :
    dRoundStepGX d x₁ x₂ x₃ ∈
      Icc (((d : ℝ) ^ 2 / 4) * innerH d a₁ a₂ a₃ ^ (d - 1) * factorJ d b₁ b₂)
          (((d : ℝ) ^ 2 / 4) * innerH d b₁ b₂ b₃ ^ (d - 1) * factorJ d a₁ a₂) ∧
    dRoundStepGY d x₁ x₂ x₃ ∈
      Icc (((d : ℝ) ^ 2 / 4) * innerH d a₁ a₂ a₃ ^ (d - 1) *
              (factorJ d b₁ b₂ + factorJ d b₂ b₃))
          (((d : ℝ) ^ 2 / 4) * innerH d b₁ b₂ b₃ ^ (d - 1) *
              (factorJ d a₁ a₂ + factorJ d a₂ a₃)) ∧
    dRoundStepGZ d x₁ x₂ x₃ ∈
      Icc (((d : ℝ) ^ 2 / 4) * innerH d a₁ a₂ a₃ ^ (d - 1) * factorJ d b₂ b₃)
          (((d : ℝ) ^ 2 / 4) * innerH d b₁ b₂ b₃ ^ (d - 1) * factorJ d a₂ a₃) := by
  have h1a : 0 ≤ a₁ := (h₁ ⟨le_rfl, hx₁.1.trans hx₁.2⟩).1
  have h1b : b₁ ≤ 1 := (h₁ ⟨hx₁.1.trans hx₁.2, le_rfl⟩).2
  have h2a : 0 ≤ a₂ := (h₂ ⟨le_rfl, hx₂.1.trans hx₂.2⟩).1
  have h2b : b₂ ≤ 1 := (h₂ ⟨hx₂.1.trans hx₂.2, le_rfl⟩).2
  have h3a : 0 ≤ a₃ := (h₃ ⟨le_rfl, hx₃.1.trans hx₃.2⟩).1
  have h3b : b₃ ≤ 1 := (h₃ ⟨hx₃.1.trans hx₃.2, le_rfl⟩).2
  exact ⟨dRoundStepG_x_mem_Icc d h1a h1b h2a h2b h3a h3b hx₁ hx₂ hx₃,
    dRoundStepG_y_mem_Icc d h1a h1b h2a h2b h3a h3b hx₁ hx₂ hx₃,
    dRoundStepG_z_mem_Icc d h1a h1b h2a h2b h3a h3b hx₁ hx₂ hx₃⟩

/-- `RealInterval` formulation of `dRoundStepG_x_mem_Icc` for interval-arithmetic certificates. -/
theorem dRoundStepG_x_mem_realInterval (d : ℕ) {I₁ I₂ I₃ : NumericalAnalysis.RealInterval}
    (h₁ : 0 ≤ I₁.lo ∧ I₁.hi ≤ 1) (h₂ : 0 ≤ I₂.lo ∧ I₂.hi ≤ 1) (h₃ : 0 ≤ I₃.lo ∧ I₃.hi ≤ 1)
    {x₁ x₂ x₃ : ℝ} (hx₁ : I₁.mem x₁) (hx₂ : I₂.mem x₂) (hx₃ : I₃.mem x₃) :
    dRoundStepGX d x₁ x₂ x₃ ∈
      Icc (((d : ℝ) ^ 2 / 4) * innerH d I₁.lo I₂.lo I₃.lo ^ (d - 1) * factorJ d I₁.hi I₂.hi)
          (((d : ℝ) ^ 2 / 4) * innerH d I₁.hi I₂.hi I₃.hi ^ (d - 1) * factorJ d I₁.lo I₂.lo) :=
  dRoundStepG_x_mem_Icc d h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2
    ((NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mp hx₁)
    ((NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mp hx₂)
    ((NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mp hx₃)

/-- `RealInterval` formulation of `dRoundStepG_y_mem_Icc` for interval-arithmetic certificates. -/
theorem dRoundStepG_y_mem_realInterval (d : ℕ) {I₁ I₂ I₃ : NumericalAnalysis.RealInterval}
    (h₁ : 0 ≤ I₁.lo ∧ I₁.hi ≤ 1) (h₂ : 0 ≤ I₂.lo ∧ I₂.hi ≤ 1) (h₃ : 0 ≤ I₃.lo ∧ I₃.hi ≤ 1)
    {x₁ x₂ x₃ : ℝ} (hx₁ : I₁.mem x₁) (hx₂ : I₂.mem x₂) (hx₃ : I₃.mem x₃) :
    dRoundStepGY d x₁ x₂ x₃ ∈
      Icc (((d : ℝ) ^ 2 / 4) * innerH d I₁.lo I₂.lo I₃.lo ^ (d - 1) *
              (factorJ d I₁.hi I₂.hi + factorJ d I₂.hi I₃.hi))
          (((d : ℝ) ^ 2 / 4) * innerH d I₁.hi I₂.hi I₃.hi ^ (d - 1) *
              (factorJ d I₁.lo I₂.lo + factorJ d I₂.lo I₃.lo)) :=
  dRoundStepG_y_mem_Icc d h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2
    ((NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mp hx₁)
    ((NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mp hx₂)
    ((NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mp hx₃)

/-- `RealInterval` formulation of `dRoundStepG_z_mem_Icc` for interval-arithmetic certificates. -/
theorem dRoundStepG_z_mem_realInterval (d : ℕ) {I₁ I₂ I₃ : NumericalAnalysis.RealInterval}
    (h₁ : 0 ≤ I₁.lo ∧ I₁.hi ≤ 1) (h₂ : 0 ≤ I₂.lo ∧ I₂.hi ≤ 1) (h₃ : 0 ≤ I₃.lo ∧ I₃.hi ≤ 1)
    {x₁ x₂ x₃ : ℝ} (hx₁ : I₁.mem x₁) (hx₂ : I₂.mem x₂) (hx₃ : I₃.mem x₃) :
    dRoundStepGZ d x₁ x₂ x₃ ∈
      Icc (((d : ℝ) ^ 2 / 4) * innerH d I₁.lo I₂.lo I₃.lo ^ (d - 1) * factorJ d I₂.hi I₃.hi)
          (((d : ℝ) ^ 2 / 4) * innerH d I₁.hi I₂.hi I₃.hi ^ (d - 1) * factorJ d I₂.lo I₃.lo) :=
  dRoundStepG_z_mem_Icc d h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2
    ((NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mp hx₁)
    ((NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mp hx₂)
    ((NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mp hx₃)

/-- The $k$-th row sum of the tridiagonal derivative operator `dPsiOp d x`. -/
noncomputable def dPsiOpRowSum (d : ℕ) (x : ℤ →ᵇ ℝ) (k : ℤ) : ℝ :=
  dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) +
    dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) +
    dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1))

theorem dPsiOp_rowSum_def (d : ℕ) (x : ℤ →ᵇ ℝ) (k : ℤ) :
    dPsiOpRowSum d x k =
      dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) +
        dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) +
        dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) := by rfl

theorem dPsiOp_rowSum_nonneg (d : ℕ) {x : ℤ →ᵇ ℝ} (hx : ∀ k, x k ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    0 ≤ dPsiOpRowSum d x k := by
  rw [dPsiOp_rowSum_def]
  exact add_nonneg
    (add_nonneg (dRoundStepG_x_nonneg d (hx (k - 1)) (hx k) (hx (k + 1)))
      (dRoundStepG_y_nonneg d (hx (k - 1)) (hx k) (hx (k + 1))))
    (dRoundStepG_z_nonneg d (hx (k - 1)) (hx k) (hx (k + 1)))

/-- First outer row-sum bound for $D\Psi|_x$: if $x$ is monotone in $[0, 1]$ with $x(k_0) \ge a$
and $k > k_0$, then the $k$-th row sum of $D\Psi|_x$ is at most $d^2 (1 - a)^{d - 1}$. -/
theorem dPsiOp_rowSum_le_of_gt (d : ℕ) {x : ℤ →ᵇ ℝ} (hx_mono : Monotone x)
    (hx_Icc : ∀ k, x k ∈ Icc (0 : ℝ) 1) {a : ℝ} {k₀ k : ℤ} (ha : a ≤ x k₀) (hk : k₀ < k) :
    dPsiOpRowSum d x k ≤ (d : ℝ) ^ 2 * (1 - a) ^ (d - 1) := by
  have hxm : a ≤ x (k - 1) := ha.trans (hx_mono (by lia))
  have hx0 : a ≤ x k := ha.trans (hx_mono (by lia))
  have hxp : a ≤ x (k + 1) := ha.trans (hx_mono (by lia))
  have hH_le : innerH d (x (k - 1)) (x k) (x (k + 1)) ^ (d - 1) ≤ 1 :=
    pow_le_one₀ (innerH_mem_Icc d (hx_Icc (k - 1)) (hx_Icc k) (hx_Icc (k + 1))).1
      (innerH_mem_Icc d (hx_Icc (k - 1)) (hx_Icc k) (hx_Icc (k + 1))).2
  have hJ1 : factorJ d (x (k - 1)) (x k) ≤ (1 - a) ^ (d - 1) := by
    rw [← factorJ_diag d a]
    exact factorJ_anti d (hx_Icc (k - 1)).2 (hx_Icc k).2 hxm hx0
  have hJ2 : factorJ d (x k) (x (k + 1)) ≤ (1 - a) ^ (d - 1) := by
    rw [← factorJ_diag d a]
    exact factorJ_anti d (hx_Icc k).2 (hx_Icc (k + 1)).2 hx0 hxp
  have hJsum_nn : 0 ≤ factorJ d (x (k - 1)) (x k) + factorJ d (x k) (x (k + 1)) :=
    add_nonneg (factorJ_mem_Icc d (hx_Icc (k - 1)) (hx_Icc k)).1
      (factorJ_mem_Icc d (hx_Icc k) (hx_Icc (k + 1))).1
  have hrow : dPsiOpRowSum d x k =
      ((d : ℝ) ^ 2 / 2) * innerH d (x (k - 1)) (x k) (x (k + 1)) ^ (d - 1) *
        (factorJ d (x (k - 1)) (x k) + factorJ d (x k) (x (k + 1))) := by
    rw [dPsiOp_rowSum_def, dRoundStepG_x_def, dRoundStepG_y_def, dRoundStepG_z_def]
    ring
  rw [hrow]
  calc
    ((d : ℝ) ^ 2 / 2) * innerH d (x (k - 1)) (x k) (x (k + 1)) ^ (d - 1) *
        (factorJ d (x (k - 1)) (x k) + factorJ d (x k) (x (k + 1)))
      ≤ ((d : ℝ) ^ 2 / 2) * 1 * (2 * (1 - a) ^ (d - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by positivity))
          (by linarith) hJsum_nn (by positivity)
    _ = (d : ℝ) ^ 2 * (1 - a) ^ (d - 1) := by ring

/-- Second outer row-sum bound for $D\Psi|_x$: if $x$ is monotone in $[0, 1]$ with
$x(k_1) \le b \le 1$ and $k < k_1$, then the $k$-th row sum of $D\Psi|_x$ is at most
$d^2 (1 - (1 - b)^d)^{d - 1}$. -/
theorem dPsiOp_rowSum_le_of_lt (d : ℕ) {x : ℤ →ᵇ ℝ} (hx_mono : Monotone x)
    (hx_Icc : ∀ k, x k ∈ Icc (0 : ℝ) 1) {b : ℝ} {k₁ k : ℤ} (hb : b ≤ 1)
    (hb_le : x k₁ ≤ b) (hk : k < k₁) :
    dPsiOpRowSum d x k ≤ (d : ℝ) ^ 2 * (1 - (1 - b) ^ d) ^ (d - 1) := by
  have hxm : x (k - 1) ≤ b := (hx_mono (by lia)).trans hb_le
  have hx0 : x k ≤ b := (hx_mono (by lia)).trans hb_le
  have hxp : x (k + 1) ≤ b := (hx_mono (by lia)).trans hb_le
  have hH_le : innerH d (x (k - 1)) (x k) (x (k + 1)) ^ (d - 1) ≤
      (1 - (1 - b) ^ d) ^ (d - 1) := by
    rw [← innerH_diag d b]
    exact pow_le_pow_left₀ (innerH_mem_Icc d (hx_Icc (k - 1)) (hx_Icc k) (hx_Icc (k + 1))).1
      (innerH_mono d hb hb hb hxm hx0 hxp) _
  have hJ1 := factorJ_mem_Icc d (hx_Icc (k - 1)) (hx_Icc k)
  have hJ2 := factorJ_mem_Icc d (hx_Icc k) (hx_Icc (k + 1))
  have hb0 : 0 ≤ b := (hx_Icc k₁).1.trans hb_le
  have hHb_nn : 0 ≤ (1 - (1 - b) ^ d) ^ (d - 1) :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))) _
  have hrow : dPsiOpRowSum d x k =
      ((d : ℝ) ^ 2 / 2) * innerH d (x (k - 1)) (x k) (x (k + 1)) ^ (d - 1) *
        (factorJ d (x (k - 1)) (x k) + factorJ d (x k) (x (k + 1))) := by
    rw [dPsiOp_rowSum_def, dRoundStepG_x_def, dRoundStepG_y_def, dRoundStepG_z_def]
    ring
  rw [hrow]
  calc
    ((d : ℝ) ^ 2 / 2) * innerH d (x (k - 1)) (x k) (x (k + 1)) ^ (d - 1) *
        (factorJ d (x (k - 1)) (x k) + factorJ d (x k) (x (k + 1)))
      ≤ ((d : ℝ) ^ 2 / 2) * (1 - (1 - b) ^ d) ^ (d - 1) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by positivity))
          (by linarith [hJ1.2, hJ2.2]) (add_nonneg hJ1.1 hJ2.1)
          (mul_nonneg (by positivity) hHb_nn)
    _ = (d : ℝ) ^ 2 * (1 - (1 - b) ^ d) ^ (d - 1) := by ring

end Papers.arxiv_2605_11539
