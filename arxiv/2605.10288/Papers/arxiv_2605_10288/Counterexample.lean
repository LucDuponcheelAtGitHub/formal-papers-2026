module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.BilevelModel
public import Papers.arxiv_2605_10288.BilevelSmoothness
public import Papers.arxiv_2605_10288.HessianUnbiasedness
public import Papers.arxiv_2605_10288.ProbeCorrection
public import Papers.arxiv_2605_10288.SubspaceOperators
public import Papers.arxiv_2605_10288.WeingartenMoments

/-!
# Quadratic Counterexample for Naive Projected Auxiliary HVPs

Formalizes the deterministic noiseless quadratic bilevel counterexample showing that replacing the
full-space auxiliary HVP by the uncorrected sketch-then-lift projected HVP shifts the fixed point
of the auxiliary linear system and drives the upper-level recursion to a strictly nonstationary
limit, whereas the Rademacher bi-probe bias-corrected HVP estimator recovers the exact auxiliary
solution and true bilevel stationary point, from *BROS: Bias-Corrected Randomized Subspaces for
Memory-Efficient Single-Loop Bilevel Optimization* (`arXiv:2605.10288v2`).

## Main declarations

* `CounterexampleX`, `CounterexampleY`, `e1Upper`, `e1Lower`, `counterexampleDiag`,
  `counterexampleHessCLM`, `counterexampleHessInvCLM`, `counterexampleBilevelModel`: scalar upper
  space $\mathbb{R}^1$, $3 \times 1$ matrix-block lower space, diagonal Hessian
  $\mathrm{diag}(1, 2, 3)$, and smooth strongly convex bilevel model instantiation.
* `counterexampleBilevelModel_YStar`, `counterexampleBilevelModel_ZStar`,
  `counterexampleBilevelModel_hypergrad`, `counterexampleBilevelModel_hypergrad_eq_zero_iff`:
  exact lower minimizer $y^*(x) = x e_1$, auxiliary solution $z^*(x) = e_1$, hypergradient
  $\nabla \Phi(x) = (x + 1) e_1$, and unique stationary point $x^* = -e_1$.
* `biasedDiag`, `biasedHessCLM`, `weingartenA_three_two`, `weingartenB_three_two`,
  `integral_naiveLiftedHVP_counterexample`: Weingarten constants $(21/20, 3/20)$ at $(m, r) =
  (3, 2)$ and distorted mean-field operator $\bar{H} = \mathrm{diag}(39/20, 3, 81/20)$.
* `naiveAuxLimit`, `naiveAuxIter`, `tendsto_naiveAuxIter`, `naiveAuxLimit_ne_ZStar`,
  `naiveUpperLimit`, `naiveUpperDir`, `naiveUpperIter`, `tendsto_naiveUpperIter`,
  `norm_hypergrad_naiveUpperLimit_sq`, `fderiv_bilevelObj_naiveUpperLimit_ne_zero`,
  `eventually_lt_norm_hypergrad_naiveUpperIter_sq`: biased auxiliary limit $\frac{20}{39} e_1$,
  nonstationary upper limit $-\frac{20}{39} e_1$, residual hypergradient norm $(19/39)^2$, and
  eventual nonstationarity floor.
* `integral_multilayerCorrHVP_counterexample`, `correctedAuxIter`, `tendsto_correctedAuxIter`,
  `correctedUpperIter`, `tendsto_correctedUpperIter`: exact unbiasedness of `multilayerCorrHVP` at
  $(m, r) = (3, 2)$ and convergence of the bias-corrected recursions to $(z^*, x^*)$.

## Source correspondence

* Appendix D.4 (`\label{app:counterexample}`,
  lines 2462–2516) ↔ `counterexampleBilevelModel`, `integral_naiveLiftedHVP_counterexample`,
  `tendsto_naiveAuxIter`, `naiveAuxLimit_ne_ZStar`, `tendsto_naiveUpperIter`,
  `norm_hypergrad_naiveUpperLimit_sq`, `eventually_lt_norm_hypergrad_naiveUpperIter_sq`,
  `integral_multilayerCorrHVP_counterexample`, `tendsto_correctedAuxIter`,
  `tendsto_correctedUpperIter`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_10288

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Part 1: Carrier Spaces, Diagonal Operators, and Bilevel Model Instantiation -/

/-- Scalar upper-level Euclidean space $\mathbb{R}^1$ for the quadratic counterexample. -/
abbrev CounterexampleX : Type := UpperSpace 1

/-- Single-block $3 \times 1$ lower-level matrix space $\mathbb{R}^{3 \times 1}$ for the quadratic
counterexample. -/
abbrev CounterexampleY : Type := MatrixBlockSpace (fun _ : Fin 1 ↦ 3) (fun _ : Fin 1 ↦ 1)

/-- Coordinate extractor $y \mapsto Y_0(i, 0)$ identifying `CounterexampleY` with $\mathbb{R}^3$. -/
def counterexampleCoord (y : CounterexampleY) (i : Fin 3) : ℝ := y 0 i 0

/-- Vector-to-block constructor mapping $v \in \mathbb{R}^3$ into `CounterexampleY`. -/
def mkCounterexampleY (v : Fin 3 → ℝ) : CounterexampleY :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ Matrix.of fun i _ ↦ v i)

@[simp, grind =] theorem mkCounterexampleY_apply (v : Fin 3 → ℝ) (i : Fin 3) (j : Fin 1) :
    mkCounterexampleY v 0 i j = v i := by rfl

@[simp, grind =] theorem counterexampleCoord_mk (v : Fin 3 → ℝ) (i : Fin 3) :
    counterexampleCoord (mkCounterexampleY v) i = v i := by rfl

@[simp] theorem mkCounterexampleY_coord (y : CounterexampleY) :
    mkCounterexampleY (counterexampleCoord y) = y := by
  apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
  ext i j; rw [Subsingleton.elim j 0]; rfl

@[simp] theorem counterexampleCoord_zero (i : Fin 3) :
    counterexampleCoord 0 i = 0 := by rfl

@[simp] theorem counterexampleCoord_add (y₁ y₂ : CounterexampleY) (i : Fin 3) :
    counterexampleCoord (y₁ + y₂) i = counterexampleCoord y₁ i + counterexampleCoord y₂ i := by rfl

@[simp] theorem counterexampleCoord_sub (y₁ y₂ : CounterexampleY) (i : Fin 3) :
    counterexampleCoord (y₁ - y₂) i = counterexampleCoord y₁ i - counterexampleCoord y₂ i := by rfl

@[simp] theorem counterexampleCoord_smul (c : ℝ) (y : CounterexampleY) (i : Fin 3) :
    counterexampleCoord (c • y) i = c * counterexampleCoord y i := by rfl

private theorem counterexampleX_inner (x u : CounterexampleX) : ⟪x, u⟫ = x 0 * u 0 := by
  rw [PiLp.inner_apply]; simp [mul_comm]

private theorem counterexampleX_norm_sq (x : CounterexampleX) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, counterexampleX_inner, sq]

private theorem counterexampleY_inner (y w : CounterexampleY) :
    ⟪y, w⟫ = ∑ i : Fin 3, counterexampleCoord y i * counterexampleCoord w i := by
  rw [matrixBlockSpace_inner_def, Fin.sum_univ_one]
  simpa [counterexampleCoord] using Matrix.frobenius_real_inner_eq_sum_mul (y 0) (w 0)

private theorem counterexampleY_norm_sq (y : CounterexampleY) :
    ‖y‖ ^ 2 = ∑ i : Fin 3, counterexampleCoord y i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, counterexampleY_inner]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unit basis vector $e_1 = (1) \in \mathbb{R}^1$ in `CounterexampleX`. -/
def e1Upper : CounterexampleX := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)

@[simp, grind =] theorem e1Upper_apply (i : Fin 1) : e1Upper i = 1 := by rfl

private theorem counterexampleX_eq_smul_e1Upper (x : CounterexampleX) : x = (x 0) • e1Upper := by
  apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]; simp

@[simp] theorem norm_e1Upper : ‖e1Upper‖ = 1 := by
  have hsq : ‖e1Upper‖ ^ 2 = 1 := by rw [counterexampleX_norm_sq]; norm_num
  nlinarith [norm_nonneg e1Upper]

/-- First standard basis vector $e_1 = (1, 0, 0)^\top$ in `CounterexampleY`. -/
def e1Lower : CounterexampleY := mkCounterexampleY ![1, 0, 0]

@[simp] theorem inner_e1Lower_left (y : CounterexampleY) :
    ⟪e1Lower, y⟫ = counterexampleCoord y 0 := by
  rw [counterexampleY_inner, Fin.sum_univ_three]
  simp [e1Lower]

@[simp] theorem norm_e1Lower : ‖e1Lower‖ = 1 := by
  have hsq : ‖e1Lower‖ ^ 2 = 1 := by
    rw [counterexampleY_norm_sq, Fin.sum_univ_three]; norm_num [e1Lower]
  nlinarith [norm_nonneg e1Lower]

/-- Diagonal linear operator on `CounterexampleY` scaling coordinate $i \in \{0, 1, 2\}$ by
$w_i$. -/
def diagBlockCLM (w : Fin 3 → ℝ) : CounterexampleY →L[ℝ] CounterexampleY where
  toFun y := mkCounterexampleY (fun i ↦ w i * counterexampleCoord y i)
  map_add' y₁ y₂ := by
    apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
    ext i j; simp [counterexampleCoord, mul_add]
  map_smul' c y := by
    apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
    ext i j; simp [counterexampleCoord, mul_left_comm]
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ ↦
    continuous_matrix fun i _ ↦ continuous_const.mul <|
      (continuous_apply 0).comp <| (continuous_apply i).comp <| PiLp.continuous_apply 2 _ 0

@[simp, grind =] theorem counterexampleCoord_diagBlockCLM (w : Fin 3 → ℝ) (y : CounterexampleY)
    (i : Fin 3) : counterexampleCoord (diagBlockCLM w y) i = w i * counterexampleCoord y i := by rfl

theorem diagBlockCLM_block_zero (w : Fin 3 → ℝ) (y : CounterexampleY) :
    diagBlockCLM w y 0 = Matrix.diagonal w * y 0 := by
  ext i j; rw [Subsingleton.elim j 0]
  simp [diagBlockCLM, counterexampleCoord, Matrix.mul_apply, Matrix.diagonal]

theorem diagBlockCLM_selfAdjoint (w : Fin 3 → ℝ) (u v : CounterexampleY) :
    ⟪diagBlockCLM w u, v⟫ = ⟪u, diagBlockCLM w v⟫ := by
  rw [counterexampleY_inner, counterexampleY_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc, mul_left_comm]

/-- Spectrum $(1, 2, 3)$ of the lower-level Hessian $H = \mathrm{diag}(1, 2, 3)$. -/
def counterexampleDiag : Fin 3 → ℝ := ![1, 2, 3]

/-- Inverse spectrum $(1, 1/2, 1/3)$ of $H^{-1} = \mathrm{diag}(1, 1/2, 1/3)$. -/
def counterexampleDiagInv : Fin 3 → ℝ := ![1, 1 / 2, 1 / 3]

/-- Lower-level Hessian operator $H = \mathrm{diag}(1, 2, 3)$ on `CounterexampleY`. -/
def counterexampleHessCLM : CounterexampleY →L[ℝ] CounterexampleY :=
  diagBlockCLM counterexampleDiag

/-- Inverse lower-level Hessian operator $H^{-1} = \mathrm{diag}(1, 1/2, 1/3)$ on
`CounterexampleY`. -/
def counterexampleHessInvCLM : CounterexampleY →L[ℝ] CounterexampleY :=
  diagBlockCLM counterexampleDiagInv

private def counterexampleSqrtHessCLM : CounterexampleY →L[ℝ] CounterexampleY :=
  diagBlockCLM ![1, Real.sqrt 2, Real.sqrt 3]

private theorem norm_counterexampleSqrtHessCLM_sq (y : CounterexampleY) :
    ‖counterexampleSqrtHessCLM y‖ ^ 2 = ⟪y, counterexampleHessCLM y⟫ := by
  rw [counterexampleY_norm_sq, counterexampleY_inner, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [counterexampleSqrtHessCLM, counterexampleHessCLM, counterexampleDiag,
    counterexampleCoord_diagBlockCLM, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_pow]
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  ring

/-- Deterministic quadratic bilevel optimization problem on `CounterexampleX × CounterexampleY`
with $f(x, y) = \frac{1}{2} x^2 + e_1^\top y$ and
$g(x, y) = \frac{1}{2} y^\top \mathrm{diag}(1, 2, 3) y - x e_1^\top y$. -/
def counterexampleBilevelModel : BilevelSmoothModel CounterexampleX CounterexampleY where
  f p := (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + ⟪e1Lower, p.2⟫
  g p := (1 / 2 : ℝ) * ⟪p.2, counterexampleHessCLM p.2⟫ - ⟪e1Upper, p.1⟫ * ⟪e1Lower, p.2⟫
  gradFX x _ := x
  gradFY _ _ := e1Lower
  gradGX _ y := -⟪e1Lower, y⟫ • e1Upper
  gradGY x y := counterexampleHessCLM y - ⟪e1Upper, x⟫ • e1Lower
  hessGYY _ _ := counterexampleHessCLM
  hessGYYInv _ _ := counterexampleHessInvCLM
  jacGXY _ _ := -((innerSL ℝ e1Lower).smulRight e1Upper)
  jacGYX _ _ := -((innerSL ℝ e1Upper).smulRight e1Lower)
  YStar x := (x 0) • e1Lower
  μ_g := 1
  L_f0 := 1
  L_f1 := 1
  L_g1 := 4
  L_g2 := 1
  μ_g_pos := zero_lt_one
  L_f0_pos := zero_lt_one
  L_f1_pos := zero_lt_one
  L_g1_pos := by norm_num
  L_g2_pos := zero_lt_one
  hasFDerivAt_f x y := by
    have h1 : HasFDerivAt (fun p : CounterexampleX × CounterexampleY ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2)
        ((innerSL ℝ x).comp
          (ContinuousLinearMap.fst ℝ CounterexampleX CounterexampleY)) (x, y) := by
      have hsq :=
        ((ContinuousLinearMap.fst ℝ CounterexampleX CounterexampleY).hasFDerivAt
          (x := (x, y))).norm_sq
      refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      change (1 / 2 : ℝ) • (2 • ⟪x, p.1⟫) = ⟪x, p.1⟫
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
      ring
    have h2 : HasFDerivAt (fun p : CounterexampleX × CounterexampleY ↦ ⟪e1Lower, p.2⟫)
        ((innerSL ℝ e1Lower).comp (ContinuousLinearMap.snd ℝ CounterexampleX CounterexampleY))
        (x, y) :=
      ((innerSL ℝ e1Lower).comp
        (ContinuousLinearMap.snd ℝ CounterexampleX CounterexampleY)).hasFDerivAt
    exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  hasFDerivAt_g x y := by
    let S : (CounterexampleX × CounterexampleY) →L[ℝ] CounterexampleY :=
      counterexampleSqrtHessCLM.comp (ContinuousLinearMap.snd ℝ CounterexampleX CounterexampleY)
    have hquad_eq : (fun p : CounterexampleX × CounterexampleY ↦
        (1 / 2 : ℝ) * ⟪p.2, counterexampleHessCLM p.2⟫) =
        fun p ↦ (1 / 2 : ℝ) * ‖S p‖ ^ 2 := by
      ext p; simp [S, norm_counterexampleSqrtHessCLM_sq]
    have h1 : HasFDerivAt
        (fun p : CounterexampleX × CounterexampleY ↦
          (1 / 2 : ℝ) * ⟪p.2, counterexampleHessCLM p.2⟫)
        ((innerSL ℝ (counterexampleHessCLM y)).comp
          (ContinuousLinearMap.snd ℝ CounterexampleX CounterexampleY)) (x, y) := by
      rw [hquad_eq]
      have hsq := ((S.hasFDerivAt (x := (x, y))).norm_sq).const_mul (1 / 2 : ℝ)
      refine hsq.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      change (1 / 2 : ℝ) • (2 • ⟪counterexampleSqrtHessCLM y, counterexampleSqrtHessCLM p.2⟫) =
        ⟪counterexampleHessCLM y, p.2⟫
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
      rw [counterexampleY_inner, counterexampleY_inner, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [counterexampleSqrtHessCLM, counterexampleHessCLM, counterexampleDiag,
        counterexampleCoord_diagBlockCLM, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h3s : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linear_combination
        (1 / 2 : ℝ) * ((2 : ℝ) * counterexampleCoord y 1 * counterexampleCoord p.2 1 * h2s +
          (2 : ℝ) * counterexampleCoord y 2 * counterexampleCoord p.2 2 * h3s)
    let Lx : (CounterexampleX × CounterexampleY) →L[ℝ] ℝ :=
      (innerSL ℝ e1Upper).comp (ContinuousLinearMap.fst ℝ CounterexampleX CounterexampleY)
    let Ly : (CounterexampleX × CounterexampleY) →L[ℝ] ℝ :=
      (innerSL ℝ e1Lower).comp (ContinuousLinearMap.snd ℝ CounterexampleX CounterexampleY)
    have h2 := (Lx.hasFDerivAt (x := (x, y))).mul (Ly.hasFDerivAt (x := (x, y)))
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    change ⟪counterexampleHessCLM y, p.2⟫ -
        (⟪e1Upper, x⟫ * ⟪e1Lower, p.2⟫ + ⟪e1Lower, y⟫ * ⟪e1Upper, p.1⟫) =
      ⟪-⟪e1Lower, y⟫ • e1Upper, p.1⟫ +
        ⟪counterexampleHessCLM y - ⟪e1Upper, x⟫ • e1Lower, p.2⟫
    simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    ring
  hessGYY_selfAdjoint _ _ u v := diagBlockCLM_selfAdjoint counterexampleDiag u v
  inner_jacGYX_eq_inner_jacGXY _ _ u w := by
    change ⟪-(⟪e1Upper, u⟫ • e1Lower), w⟫ = ⟪u, -(⟪e1Lower, w⟫ • e1Upper)⟫
    simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_comm e1Upper u, real_inner_comm w e1Lower]
    ring
  hasFDerivAt_gradGY_joint x y := by
    let T : (CounterexampleX × CounterexampleY) →L[ℝ] CounterexampleY :=
      (-((innerSL ℝ e1Upper).smulRight e1Lower)).coprod counterexampleHessCLM
    have hfn : (fun p : CounterexampleX × CounterexampleY ↦
        counterexampleHessCLM p.2 - ⟪e1Upper, p.1⟫ • e1Lower) = ⇑T := by
      ext p : 1
      change counterexampleHessCLM p.2 - ⟪e1Upper, p.1⟫ • e1Lower =
        -(⟪e1Upper, p.1⟫ • e1Lower) + counterexampleHessCLM p.2
      abel
    rw [hfn]
    exact T.hasFDerivAt
  lipschitz_gradF x₁ x₂ _ _ := by
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, one_pow, one_mul, le_add_iff_nonneg_right, sq_nonneg]
  lipschitz_gradG x₁ x₂ y₁ y₂ := by
    have hgx : ‖-⟪e1Lower, y₁⟫ • e1Upper - -⟪e1Lower, y₂⟫ • e1Upper‖ ^ 2 =
        counterexampleCoord (y₁ - y₂) 0 ^ 2 := by
      rw [counterexampleX_norm_sq]
      simp [inner_e1Lower_left, counterexampleCoord_sub]
      ring
    have hgy : ‖(counterexampleHessCLM y₁ - ⟪e1Upper, x₁⟫ • e1Lower) -
        (counterexampleHessCLM y₂ - ⟪e1Upper, x₂⟫ • e1Lower)‖ ^ 2 =
        (counterexampleCoord (y₁ - y₂) 0 - (x₁ - x₂) 0) ^ 2 +
          4 * counterexampleCoord (y₁ - y₂) 1 ^ 2 +
          9 * counterexampleCoord (y₁ - y₂) 2 ^ 2 := by
      rw [counterexampleY_norm_sq, Fin.sum_univ_three]
      simp only [counterexampleX_inner, e1Upper_apply, one_mul, counterexampleHessCLM,
        counterexampleDiag, counterexampleCoord_sub, counterexampleCoord_diagBlockCLM,
        counterexampleCoord_smul, e1Lower, counterexampleCoord_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        PiLp.sub_apply]
      ring
    rw [hgx, hgy, counterexampleX_norm_sq, counterexampleY_norm_sq, Fin.sum_univ_three]
    nlinarith [sq_nonneg (counterexampleCoord (y₁ - y₂) 0 + (x₁ - x₂) 0),
      sq_nonneg ((x₁ - x₂) 0), sq_nonneg (counterexampleCoord (y₁ - y₂) 0),
      sq_nonneg (counterexampleCoord (y₁ - y₂) 1),
      sq_nonneg (counterexampleCoord (y₁ - y₂) 2)]
  norm_hessGYY_le _ _ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    have hsq : ‖counterexampleHessCLM w‖ ^ 2 ≤ (4 * ‖w‖) ^ 2 := by
      rw [mul_pow, counterexampleY_norm_sq, counterexampleY_norm_sq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [counterexampleHessCLM, counterexampleDiag, counterexampleCoord_diagBlockCLM,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      nlinarith [sq_nonneg (counterexampleCoord w 0), sq_nonneg (counterexampleCoord w 1),
        sq_nonneg (counterexampleCoord w 2)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  norm_jacGXY_le _ _ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    have hsq : ‖-((innerSL ℝ e1Lower).smulRight e1Upper) w‖ ^ 2 ≤ (4 * ‖w‖) ^ 2 := by
      change ‖-(⟪e1Lower, w⟫ • e1Upper)‖ ^ 2 ≤ (4 * ‖w‖) ^ 2
      rw [norm_neg, mul_pow, counterexampleX_norm_sq, counterexampleY_norm_sq, Fin.sum_univ_three]
      simp only [inner_e1Lower_left, PiLp.smul_apply, e1Upper_apply, smul_eq_mul, mul_one]
      nlinarith [sq_nonneg (counterexampleCoord w 0), sq_nonneg (counterexampleCoord w 1),
        sq_nonneg (counterexampleCoord w 2)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  lipschitz_hessGYY _ _ _ _ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      change ‖counterexampleHessCLM w - counterexampleHessCLM w‖ ≤ _
      rw [sub_self, norm_zero]; positivity
  lipschitz_jacGXY _ _ _ _ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      change ‖-(⟪e1Lower, w⟫ • e1Upper) - -(⟪e1Lower, w⟫ • e1Upper)‖ ≤ _
      rw [sub_self, norm_zero]; positivity
  gradGY_YStar x := by
    apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
    ext i j; rw [Subsingleton.elim j 0]
    fin_cases i <;>
      simp [counterexampleHessCLM, counterexampleDiag, diagBlockCLM, e1Lower, counterexampleCoord,
        counterexampleX_inner]
  norm_gradFY_YStar_le _ := by rw [norm_e1Lower]
  strongConvex_g x y₁ y₂ := by
    simp only [counterexampleY_inner, counterexampleY_norm_sq, counterexampleX_inner,
      Fin.sum_univ_three, e1Upper_apply, one_mul, counterexampleHessCLM,
      counterexampleDiag, counterexampleCoord_sub, counterexampleCoord_diagBlockCLM,
      counterexampleCoord_smul, e1Lower, counterexampleCoord_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    nlinarith [sq_nonneg (counterexampleCoord y₂ 1 - counterexampleCoord y₁ 1),
      sq_nonneg (counterexampleCoord y₂ 2 - counterexampleCoord y₁ 2)]
  hessGYY_coercive _ _ w := by
    change 1 * ‖w‖ ^ 2 ≤ ⟪w, counterexampleHessCLM w⟫
    rw [counterexampleY_norm_sq, counterexampleY_inner, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [counterexampleHessCLM, counterexampleDiag, counterexampleCoord_diagBlockCLM,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    nlinarith [sq_nonneg (counterexampleCoord w 1), sq_nonneg (counterexampleCoord w 2)]
  hessGYY_hessGYYInv _ _ w := by
    change counterexampleHessCLM (counterexampleHessInvCLM w) = w
    apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
    ext i j; rw [Subsingleton.elim j 0]
    change counterexampleCoord (counterexampleHessCLM (counterexampleHessInvCLM w)) i =
      counterexampleCoord w i
    fin_cases i <;>
      simp [counterexampleHessCLM, counterexampleHessInvCLM, counterexampleDiag,
        counterexampleDiagInv]
  hessGYYInv_hessGYY _ _ w := by
    change counterexampleHessInvCLM (counterexampleHessCLM w) = w
    apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
    ext i j; rw [Subsingleton.elim j 0]
    change counterexampleCoord (counterexampleHessInvCLM (counterexampleHessCLM w)) i =
      counterexampleCoord w i
    fin_cases i <;>
      simp [counterexampleHessCLM, counterexampleHessInvCLM, counterexampleDiag,
        counterexampleDiagInv]

/-! ### Part 2: Exact Solutions, Hypergradient, and Unique True Stationary Point -/

/-- Exact lower-level solution $y^*(x) = x e_1$. -/
@[simp, grind =] theorem counterexampleBilevelModel_YStar (x : CounterexampleX) :
    counterexampleBilevelModel.YStar x = (x 0) • e1Lower := by rfl

/-- Exact auxiliary linear-system solution $z^*(x) = H^{-1} d = e_1$. -/
@[simp, grind =] theorem counterexampleBilevelModel_ZStar (x : CounterexampleX) :
    counterexampleBilevelModel.ZStar x = e1Lower := by
  rw [BilevelSmoothModel.ZStar_def]
  change counterexampleHessInvCLM e1Lower = e1Lower
  apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
  ext i j; rw [Subsingleton.elim j 0]
  change counterexampleCoord (counterexampleHessInvCLM e1Lower) i = counterexampleCoord e1Lower i
  fin_cases i <;> simp [counterexampleHessInvCLM, counterexampleDiagInv, e1Lower]

/-- Exact bilevel objective $\Phi(x) = \frac{1}{2} x^2 + x$ on `CounterexampleX`. -/
theorem counterexampleBilevelModel_bilevelObj (x : CounterexampleX) :
    counterexampleBilevelModel.bilevelObj x = (1 / 2 : ℝ) * (x 0) ^ 2 + x 0 := by
  rw [BilevelSmoothModel.bilevelObj_def]
  change (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪e1Lower, (x 0) • e1Lower⟫ = (1 / 2 : ℝ) * (x 0) ^ 2 + x 0
  rw [inner_e1Lower_left]
  simp [counterexampleX_norm_sq, e1Lower]

/-- Exact hypergradient $\nabla \Phi(x) = (x + 1) e_1$. -/
@[simp, grind =] theorem counterexampleBilevelModel_hypergrad (x : CounterexampleX) :
    counterexampleBilevelModel.hypergrad x = (x 0 + 1) • e1Upper := by
  rw [BilevelSmoothModel.hypergrad_def, counterexampleBilevelModel_ZStar]
  change x - -(⟪e1Lower, e1Lower⟫ • e1Upper) = (x 0 + 1) • e1Upper
  rw [inner_e1Lower_left]
  apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
  simp [e1Lower]

/-- Unique true stationary point $x^* = -e_1$ of `counterexampleBilevelModel`. -/
def counterexampleXStar : CounterexampleX := (-1 : ℝ) • e1Upper

/-- First-order stationarity $\nabla \Phi(x) = 0$ holds if and only if $x = -e_1$ (equivalently
$x_0 = -1$). -/
theorem counterexampleBilevelModel_hypergrad_eq_zero_iff (x : CounterexampleX) :
    counterexampleBilevelModel.hypergrad x = 0 ↔ x = counterexampleXStar := by
  rw [counterexampleBilevelModel_hypergrad]
  constructor
  · intro h
    have h0 : ((x 0 + 1) • e1Upper) 0 = 0 := congr_arg (fun v : CounterexampleX ↦ v 0) h
    simp only [PiLp.smul_apply, e1Upper_apply, smul_eq_mul, mul_one] at h0
    have hx0 : x 0 = -1 := by linarith
    rw [counterexampleX_eq_smul_e1Upper x, hx0, counterexampleXStar]
  · rintro rfl
    apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
    simp [counterexampleXStar]

theorem counterexampleBilevelModel_hypergrad_eq_zero_iff_coord (x : CounterexampleX) :
    counterexampleBilevelModel.hypergrad x = 0 ↔ x 0 = -1 := by
  rw [counterexampleBilevelModel_hypergrad_eq_zero_iff]
  constructor
  · rintro rfl; simp [counterexampleXStar]
  · intro hx; rw [counterexampleX_eq_smul_e1Upper x, hx, counterexampleXStar]

/-! ### Part 3: Distorted Mean Field of Naive Projected Auxiliary HVP at `(m, r) = (3, 2)` -/

/-- Weingarten primary moment constant $a = 21 / 20$ at $(m, r) = (3, 2)$. -/
theorem weingartenA_three_two : weingartenA 3 2 = 21 / 20 := by rw [weingartenA_def]; norm_num

/-- Weingarten secondary moment constant $b = 3 / 20$ at $(m, r) = (3, 2)$. -/
theorem weingartenB_three_two : weingartenB 3 2 = 3 / 20 := by rw [weingartenB_def]; norm_num

/-- Distorted eigenvalue tuple $(39 / 20, 3, 81 / 20)$ of $\bar{H} = \mathbb{E}[Q H Q]$ at
$(m, r) = (3, 2)$. -/
def biasedDiag : Fin 3 → ℝ := ![39 / 20, 3, 81 / 20]

/-- Distorted mean-field Hessian operator $\bar{H} = \mathrm{diag}(39 / 20, 3, 81 / 20)$ on
`CounterexampleY`. -/
def biasedHessCLM : CounterexampleY →L[ℝ] CounterexampleY := diagBlockCLM biasedDiag

/-- Subspace rank bound $2 \le 3$ for the single-layer counterexample. -/
theorem rank_two_le_three : ∀ _ : Fin 1, 2 ≤ 3 := fun _ ↦ by decide

/-- Haar expectation of the vanilla sketch-then-lift HVP `multilayerNaiveLiftedHVP` at
$(m, r) = (3, 2)$ equals `biasedHessCLM Z` rather than `counterexampleHessCLM Z`. -/
theorem integral_naiveLiftedHVP_counterexample (Z : CounterexampleY) :
    ∫ O, multilayerNaiveLiftedHVP (scaledHaarLayerProj rank_two_le_three O)
      (detProjHess (scaledHaarLayerProj rank_two_le_three O) counterexampleHessCLM) Z
      ∂haarLayerMeasure (fun _ : Fin 1 ↦ 3) = biasedHessCLM Z := by
  have hr2 : (2 : ℕ) ≤ 2 := le_rfl
  have hr3 : (2 : ℕ) ≤ 3 := by decide
  have hblock : ∀ O : ∀ _ : Fin 1, Matrix.orthogonalGroup (Fin 3) ℝ,
      (multilayerNaiveLiftedHVP (scaledHaarLayerProj rank_two_le_three O)
        (detProjHess (scaledHaarLayerProj rank_two_le_three O) counterexampleHessCLM) Z) 0 =
        (liftedHaarProj hr3 (O 0) * Matrix.diagonal counterexampleDiag *
          liftedHaarProj hr3 (O 0)) * Z 0 := fun O ↦ by
    simp only [multilayerNaiveLiftedHVP_def, detProjHess_apply, projLift_apply, projCompress_apply,
      scaledHaarLayerProj_apply, counterexampleHessCLM, diagBlockCLM_block_zero]
    simp only [← Matrix.mul_assoc, liftedHaarProj_def]
  have hcont : Continuous fun O : ∀ _ : Fin 1, Matrix.orthogonalGroup (Fin 3) ℝ ↦
      multilayerNaiveLiftedHVP (scaledHaarLayerProj rank_two_le_three O)
        (detProjHess (scaledHaarLayerProj rank_two_le_three O) counterexampleHessCLM) Z := by
    refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ℓ ↦ ?_
    rw [Subsingleton.elim ℓ 0]
    suffices Continuous fun O : ∀ _ : Fin 1, Matrix.orthogonalGroup (Fin 3) ℝ ↦
        (liftedHaarProj hr3 (O 0) * Matrix.diagonal counterexampleDiag *
          liftedHaarProj hr3 (O 0)) * Z 0 by
      convert this using 1; ext O : 1; exact hblock O
    fun_prop
  apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
  calc
    (∫ O, multilayerNaiveLiftedHVP (scaledHaarLayerProj rank_two_le_three O)
        (detProjHess (scaledHaarLayerProj rank_two_le_three O) counterexampleHessCLM) Z
        ∂haarLayerMeasure (fun _ : Fin 1 ↦ 3)) 0
      = ∫ O, (multilayerNaiveLiftedHVP (scaledHaarLayerProj rank_two_le_three O)
          (detProjHess (scaledHaarLayerProj rank_two_le_three O) counterexampleHessCLM) Z) 0
          ∂haarLayerMeasure (fun _ : Fin 1 ↦ 3) :=
          ((blockExtract (0 : Fin 1)).integral_comp_comm
            (integrable_of_continuous_on_compact hcont)).symm
    _ = (∫ O, liftedHaarProj hr3 (O 0) * Matrix.diagonal counterexampleDiag *
          liftedHaarProj hr3 (O 0) ∂haarLayerMeasure (fun _ : Fin 1 ↦ 3)) * Z 0 := by
          simp_rw [hblock]
          let mulRightZ : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 1) ℝ :=
            { toFun := fun A ↦ A * Z 0
              map_add' := fun A B ↦ Matrix.add_mul A B (Z 0)
              map_smul' := fun c A ↦ by simp [Matrix.smul_mul]
              cont := continuous_id.matrix_mul continuous_const }
          have hcontQ : Continuous fun O : ∀ _ : Fin 1, Matrix.orthogonalGroup (Fin 3) ℝ ↦
              liftedHaarProj hr3 (O 0) * Matrix.diagonal counterexampleDiag *
                liftedHaarProj hr3 (O 0) := by fun_prop
          exact mulRightZ.integral_comp_comm (integrable_of_continuous_on_compact hcontQ)
    _ = (biasedHessCLM Z) 0 := by
          have hdiag := integral_haarLayerMeasure_diag_mul
            (m := fun _ : Fin 1 ↦ 3) (r := fun _ : Fin 1 ↦ 2)
            (0 : Fin 1) hr2 hr3 (Matrix.diagonal counterexampleDiag)
          rw [hdiag, weingartenA_three_two, weingartenB_three_two, biasedHessCLM,
            diagBlockCLM_block_zero]
          congr 1
          ext i k
          have htr : (Matrix.diagonal counterexampleDiag).trace = 6 := by
            simp [Matrix.trace, Fin.sum_univ_three, counterexampleDiag]
            norm_num
          rw [htr]
          fin_cases i <;> fin_cases k <;>
            simp [Matrix.diagonal, counterexampleDiag, biasedDiag] <;> norm_num

/-! ### Part 4: Biased Mean-Field Auxiliary and Upper Recursions -/

/-- Biased auxiliary fixed point $\bar{z} = \bar{H}^{-1} d = \frac{20}{39} e_1$. -/
def naiveAuxLimit : CounterexampleY := (20 / 39 : ℝ) • e1Lower

/-- Mean-field naive projected auxiliary recursion
$z^{k+1} = z^k - \gamma (\bar{H} z^k - d)$ with stepsize $\gamma$. -/
def naiveAuxIter (γ : ℝ) (z0 : CounterexampleY) : ℕ → CounterexampleY
  | 0 => z0
  | k + 1 => naiveAuxIter γ z0 k - γ • (biasedHessCLM (naiveAuxIter γ z0 k) - e1Lower)

private theorem biasedHessCLM_naiveAuxLimit : biasedHessCLM naiveAuxLimit = e1Lower := by
  apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
  ext i j; rw [Subsingleton.elim j 0]
  fin_cases i <;>
    simp [biasedHessCLM, biasedDiag, naiveAuxLimit, diagBlockCLM, e1Lower, counterexampleCoord]

private theorem naiveAuxIter_sub_coord (γ : ℝ) (z0 : CounterexampleY) (k : ℕ) (i : Fin 3) :
    counterexampleCoord (naiveAuxIter γ z0 k - naiveAuxLimit) i =
      (1 - γ * biasedDiag i) ^ k * counterexampleCoord (z0 - naiveAuxLimit) i := by
  induction k with
  | zero => simp [naiveAuxIter]
  | succ k ih =>
    have hstep : naiveAuxIter γ z0 (k + 1) - naiveAuxLimit =
        (naiveAuxIter γ z0 k - naiveAuxLimit) -
          γ • biasedHessCLM (naiveAuxIter γ z0 k - naiveAuxLimit) := by
      simp only [naiveAuxIter, map_sub, biasedHessCLM_naiveAuxLimit]
      abel
    rw [hstep, counterexampleCoord_sub, counterexampleCoord_smul, biasedHessCLM,
      counterexampleCoord_diagBlockCLM, ih]
    ring

/-- For every stepsize $0 < \gamma < 40 / 81 = 2 / \lambda_{\max}(\bar{H})$, the mean-field naive
auxiliary recursion converges to $\bar{z} = \frac{20}{39} e_1$. -/
theorem tendsto_naiveAuxIter {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 40 / 81) (z0 : CounterexampleY) :
    Tendsto (naiveAuxIter γ z0) atTop (𝓝 naiveAuxLimit) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hcoord : ∀ i : Fin 3,
      Tendsto (fun k : ℕ ↦ counterexampleCoord (naiveAuxIter γ z0 k - naiveAuxLimit) i ^ 2)
        atTop (𝓝 0) := fun i ↦ by
    simp_rw [naiveAuxIter_sub_coord]
    have habs : |1 - γ * biasedDiag i| < 1 := by
      fin_cases i <;> simp [biasedDiag, abs_lt] <;> constructor <;> linarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    simpa using (hpow.mul_const (counterexampleCoord (z0 - naiveAuxLimit) i)).pow 2
  have hsum : Tendsto (fun k : ℕ ↦ ‖naiveAuxIter γ z0 k - naiveAuxLimit‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [counterexampleY_norm_sq, Fin.sum_univ_three]
    simpa using ((hcoord 0).add (hcoord 1)).add (hcoord 2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum
  simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- The biased auxiliary limit $\bar{z} = \frac{20}{39} e_1$ differs strictly from the true
auxiliary solution $z^*(x) = e_1$. -/
theorem naiveAuxLimit_ne_ZStar (x : CounterexampleX) :
    naiveAuxLimit ≠ counterexampleBilevelModel.ZStar x := by
  rw [counterexampleBilevelModel_ZStar]
  intro h
  have h0 := congr_arg (fun y ↦ counterexampleCoord y 0) h
  norm_num [naiveAuxLimit, e1Lower] at h0

/-- Distorted upper-level surrogate direction
$\bar{h}(x) = D_x(x, y^*(x), \bar{z}) = x + \frac{20}{39} e_1$. -/
def naiveUpperDir (x : CounterexampleX) : CounterexampleX :=
  counterexampleBilevelModel.fullSpaceDirX x (counterexampleBilevelModel.YStar x) naiveAuxLimit

theorem naiveUpperDir_eq (x : CounterexampleX) :
    naiveUpperDir x = x + (20 / 39 : ℝ) • e1Upper := by
  rw [naiveUpperDir, BilevelSmoothModel.fullSpaceDirX_def]
  change x - -(⟪e1Lower, naiveAuxLimit⟫ • e1Upper) = x + (20 / 39 : ℝ) • e1Upper
  rw [inner_e1Lower_left]
  apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
  simp [naiveAuxLimit, e1Lower]

/-- Nonstationary upper-level limit $\bar{x} = -\frac{20}{39} e_1$. -/
def naiveUpperLimit : CounterexampleX := (-20 / 39 : ℝ) • e1Upper

/-- Mean-field upper-level recursion $x^{k+1} = x^k - \eta \bar{h}(x^k)$. -/
def naiveUpperIter (η : ℝ) (x0 : CounterexampleX) : ℕ → CounterexampleX
  | 0 => x0
  | k + 1 => naiveUpperIter η x0 k - η • naiveUpperDir (naiveUpperIter η x0 k)

private theorem naiveUpperIter_sub_coord (η : ℝ) (x0 : CounterexampleX) (k : ℕ) :
    (naiveUpperIter η x0 k - naiveUpperLimit) 0 = (1 - η) ^ k * (x0 - naiveUpperLimit) 0 := by
  induction k with
  | zero => simp [naiveUpperIter]
  | succ k ih =>
    simp only [naiveUpperIter, naiveUpperDir_eq, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, naiveUpperLimit, e1Upper_apply, smul_eq_mul, mul_one] at ih ⊢
    linear_combination (1 - η) * ih

/-- For every stepsize $0 < \eta < 2$, the biased upper-level recursion converges to
$\bar{x} = -\frac{20}{39} e_1$. -/
theorem tendsto_naiveUpperIter {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2) (x0 : CounterexampleX) :
    Tendsto (naiveUpperIter η x0) atTop (𝓝 naiveUpperLimit) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ k : ℕ,
      ‖naiveUpperIter η x0 k - naiveUpperLimit‖ =
        |(1 - η) ^ k * (x0 - naiveUpperLimit) 0| := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), counterexampleX_norm_sq, naiveUpperIter_sub_coord,
      Real.sqrt_sq_eq_abs]
  simp_rw [hnorm]
  have habs : |1 - η| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h0 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const ((x0 - naiveUpperLimit) 0)
  rw [zero_mul] at h0
  simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp h0

/-- At $\bar{x} = -\frac{20}{39} e_1$, the true hypergradient equals $\frac{19}{39} e_1 \ne 0$. -/
theorem hypergrad_naiveUpperLimit :
    counterexampleBilevelModel.hypergrad naiveUpperLimit = (19 / 39 : ℝ) • e1Upper := by
  rw [counterexampleBilevelModel_hypergrad]
  apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
  simp [naiveUpperLimit]; norm_num

/-- Non-vanishing squared hypergradient norm $\|\nabla \Phi(\bar{x})\|^2 = (19 / 39)^2$ at the
biased upper limit $\bar{x}$. -/
theorem norm_hypergrad_naiveUpperLimit_sq :
    ‖counterexampleBilevelModel.hypergrad naiveUpperLimit‖ ^ 2 = (19 / 39 : ℝ) ^ 2 := by
  rw [hypergrad_naiveUpperLimit, counterexampleX_norm_sq]
  simp

/-- The Fréchet derivative of the true bilevel objective $\Phi$ at $\bar{x}$ is non-zero, so
$\bar{x}$ is not a stationary point of $\Phi$. -/
theorem fderiv_bilevelObj_naiveUpperLimit_ne_zero :
    fderiv ℝ counterexampleBilevelModel.bilevelObj naiveUpperLimit ≠ 0 := by
  rw [(counterexampleBilevelModel.hasFDerivAt_bilevelObj naiveUpperLimit).fderiv]
  intro h0
  have heval : ⟪counterexampleBilevelModel.hypergrad naiveUpperLimit, e1Upper⟫ = 0 :=
    congr_arg (fun L : CounterexampleX →L[ℝ] ℝ ↦ L e1Upper) h0
  rw [hypergrad_naiveUpperLimit, counterexampleX_inner] at heval
  simp only [PiLp.smul_apply, e1Upper_apply, smul_eq_mul] at heval
  norm_num at heval

/-- For every tolerance $\varepsilon < (19 / 39)^2$ and stepsize $0 < \eta < 2$, the biased upper
recursion satisfies $\varepsilon < \|\nabla \Phi(x^k)\|^2$ for all sufficiently large $k$. -/
theorem eventually_lt_norm_hypergrad_naiveUpperIter_sq {η ε : ℝ}
    (hη0 : 0 < η) (hη2 : η < 2) (hε : ε < (19 / 39 : ℝ) ^ 2) (x0 : CounterexampleX) :
    ∀ᶠ k in atTop, ε < ‖counterexampleBilevelModel.hypergrad (naiveUpperIter η x0 k)‖ ^ 2 := by
  have hcont : Continuous fun x : CounterexampleX ↦
      ‖counterexampleBilevelModel.hypergrad x‖ ^ 2 := by
    simp_rw [counterexampleBilevelModel_hypergrad, counterexampleX_norm_sq]
    fun_prop
  have htend := (hcont.tendsto naiveUpperLimit).comp (tendsto_naiveUpperIter hη0 hη2 x0)
  rw [Function.comp_def, norm_hypergrad_naiveUpperLimit_sq] at htend
  exact htend.eventually (lt_mem_nhds hε)

/-! ### Part 5: Exact Recovery under Bias-Corrected `multilayerCorrHVP` -/

/-- At $(m, r) = (3, 2)$, the Haar-and-probe expectation of `multilayerCorrHVP` recovers the exact
lower-level Hessian action `counterexampleBilevelModel.hessGYY x y Z` identically. -/
theorem integral_multilayerCorrHVP_counterexample
    (x : CounterexampleX) (y Z : CounterexampleY) :
    ∫ O, (∫ p, multilayerCorrHVP (scaledHaarLayerProj rank_two_le_three O) Z
        (detProjHess (scaledHaarLayerProj rank_two_le_three O)
          (counterexampleBilevelModel.hessGYY x y))
        (layerProbeU p) (layerProbeXi p)
        ∂layerBiProbeMeasure (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1))
      ∂haarLayerMeasure (fun _ : Fin 1 ↦ 3) =
      counterexampleBilevelModel.hessGYY x y Z :=
  integral_haar_rademacher_multilayerCorrHVP (fun _ ↦ le_rfl) rank_two_le_three
    (counterexampleBilevelModel.hessGYY_selfAdjoint x y) Z

/-- Mean-field bias-corrected auxiliary recursion $z^{k+1} = z^k - \gamma (H z^k - d)$. -/
def correctedAuxIter (γ : ℝ) (z0 : CounterexampleY) : ℕ → CounterexampleY
  | 0 => z0
  | k + 1 =>
      correctedAuxIter γ z0 k - γ • (counterexampleHessCLM (correctedAuxIter γ z0 k) - e1Lower)

private theorem correctedAuxIter_sub_coord (γ : ℝ) (z0 : CounterexampleY) (k : ℕ) (i : Fin 3) :
    counterexampleCoord (correctedAuxIter γ z0 k - e1Lower) i =
      (1 - γ * counterexampleDiag i) ^ k * counterexampleCoord (z0 - e1Lower) i := by
  induction k with
  | zero => simp [correctedAuxIter]
  | succ k ih =>
    have hH : counterexampleHessCLM e1Lower = e1Lower := by
      apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]
      ext a j; rw [Subsingleton.elim j 0]
      fin_cases a <;>
        simp [counterexampleHessCLM, counterexampleDiag, diagBlockCLM, e1Lower, counterexampleCoord]
    have hstep : correctedAuxIter γ z0 (k + 1) - e1Lower =
        (correctedAuxIter γ z0 k - e1Lower) -
          γ • counterexampleHessCLM (correctedAuxIter γ z0 k - e1Lower) := by
      simp only [correctedAuxIter, map_sub, hH]
      abel
    rw [hstep, counterexampleCoord_sub, counterexampleCoord_smul, counterexampleHessCLM,
      counterexampleCoord_diagBlockCLM, ih]
    ring

/-- For every stepsize $0 < \gamma < 2 / 3 = 2 / \lambda_{\max}(H)$, the bias-corrected mean-field
auxiliary recursion converges to the exact auxiliary solution $z^*(x) = e_1$. -/
theorem tendsto_correctedAuxIter {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 2 / 3)
    (x : CounterexampleX) (z0 : CounterexampleY) :
    Tendsto (correctedAuxIter γ z0) atTop (𝓝 (counterexampleBilevelModel.ZStar x)) := by
  rw [counterexampleBilevelModel_ZStar]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hcoord : ∀ i : Fin 3,
      Tendsto (fun k : ℕ ↦ counterexampleCoord (correctedAuxIter γ z0 k - e1Lower) i ^ 2)
        atTop (𝓝 0) := fun i ↦ by
    simp_rw [correctedAuxIter_sub_coord]
    have habs : |1 - γ * counterexampleDiag i| < 1 := by
      fin_cases i <;> simp [counterexampleDiag, abs_lt] <;> constructor <;> linarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    simpa using (hpow.mul_const (counterexampleCoord (z0 - e1Lower) i)).pow 2
  have hsum : Tendsto (fun k : ℕ ↦ ‖correctedAuxIter γ z0 k - e1Lower‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [counterexampleY_norm_sq, Fin.sum_univ_three]
    simpa using ((hcoord 0).add (hcoord 1)).add (hcoord 2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum
  simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Mean-field bias-corrected upper-level recursion
$x^{k+1} = x^k - \eta \nabla \Phi(x^k)$ using $z^*(x^k) = e_1$. -/
def correctedUpperIter (η : ℝ) (x0 : CounterexampleX) : ℕ → CounterexampleX
  | 0 => x0
  | k + 1 =>
      correctedUpperIter η x0 k -
        η • counterexampleBilevelModel.hypergrad (correctedUpperIter η x0 k)

private theorem correctedUpperIter_sub_coord (η : ℝ) (x0 : CounterexampleX) (k : ℕ) :
    (correctedUpperIter η x0 k - counterexampleXStar) 0 =
      (1 - η) ^ k * (x0 - counterexampleXStar) 0 := by
  induction k with
  | zero => simp [correctedUpperIter]
  | succ k ih =>
    simp only [correctedUpperIter, counterexampleBilevelModel_hypergrad, PiLp.sub_apply,
      PiLp.smul_apply, counterexampleXStar, e1Upper_apply, smul_eq_mul, mul_one] at ih ⊢
    linear_combination (1 - η) * ih

/-- For every stepsize $0 < \eta < 2$, the bias-corrected upper-level recursion converges to the
unique true stationary point $x^* = -e_1$ satisfying $\nabla \Phi(x^*) = 0$. -/
theorem tendsto_correctedUpperIter {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2) (x0 : CounterexampleX) :
    Tendsto (correctedUpperIter η x0) atTop (𝓝 counterexampleXStar) ∧
      counterexampleBilevelModel.hypergrad counterexampleXStar = 0 := by
  refine ⟨?_, (counterexampleBilevelModel_hypergrad_eq_zero_iff counterexampleXStar).mpr rfl⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ k : ℕ,
      ‖correctedUpperIter η x0 k - counterexampleXStar‖ =
        |(1 - η) ^ k * (x0 - counterexampleXStar) 0| := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), counterexampleX_norm_sq, correctedUpperIter_sub_coord,
      Real.sqrt_sq_eq_abs]
  simp_rw [hnorm]
  have habs : |1 - η| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h0 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const
    ((x0 - counterexampleXStar) 0)
  rw [zero_mul] at h0
  simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp h0

end Papers.arxiv_2605_10288

end
