module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2602_07851.SobolevSpaces

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.Wronskian
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Linear Control Dynamics, Propagator Representation, and Closedness of Constraint Sets

Constraint sets $\mathcal{A}$ (`controlAffineSet`) and $\mathcal{B}$ (`controlBoxSet`) for general
time-varying linear control systems (eqs. (2)–(7)) from Section 2.1
(lines 193–239) of Burachik--Caldwell--Kaya--Moursi
(*Best Approximation Optimal Control for Infeasible Double Integrator and Douglas--Rachford
Algorithm*, `arXiv:2602.07851v2`):

1. State transition propagator `statePropagator`, zero-initial-state forced response
   `forcedResponseAt`, unique Carathéodory--Sobolev state solution `controlStateSol`, and
   adjoint terminal forced map `adjoint_terminalForcedMap_apply`.
2. Affine boundary-value characterization `mem_controlAffineSet_iff_exists_init`, convexity
   `convex_controlAffineSet`, and closedness `isClosed_controlAffineSet` (eq. (7)).
3. Convexity, closedness, boundedness, and nonemptiness of the time-varying control box
   `controlBoxSet`.

## Main declarations

* `Papers.arxiv_2602_07851.matrixCLM`, `Papers.arxiv_2602_07851.matrixColVec`
* `Papers.arxiv_2602_07851.controlAffineSet`, `Papers.arxiv_2602_07851.controlBoxSet`
* `Papers.arxiv_2602_07851.statePropagator`, `Papers.arxiv_2602_07851.forcedResponseAt`,
  `Papers.arxiv_2602_07851.controlStateSol`,
  `Papers.arxiv_2602_07851.eq_controlStateSol_of_ae_ode`,
  `Papers.arxiv_2602_07851.terminalForcedMap`,
  `Papers.arxiv_2602_07851.adjoint_terminalForcedMap_apply`
* `Papers.arxiv_2602_07851.convex_controlAffineSet`,
  `Papers.arxiv_2602_07851.isClosed_controlAffineSet`,
  `Papers.arxiv_2602_07851.convex_controlBoxSet`,
  `Papers.arxiv_2602_07851.isClosed_controlBoxSet`,
  `Papers.arxiv_2602_07851.isBounded_controlBoxSet`,
  `Papers.arxiv_2602_07851.nonempty_controlBoxSet`

## Source correspondence

* `infeasible_DI.tex`, Section 2.1 (lines 193–239):
  eqs. (2)–(7).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2602_07851

section LinearControlSets

/-- Continuous linear map induced by a `p × q` real matrix between Euclidean spaces. -/
noncomputable def matrixCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  M.toEuclideanLin.toContinuousLinearMap

lemma matrixCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : EuclideanSpace ℝ (Fin q)) :
    matrixCLM M v = M.toEuclideanLin v := by
  unfold matrixCLM; rfl

lemma continuous_matrixCLM {p q : ℕ} :
    Continuous (matrixCLM (p := p) (q := q)) := by
  let L : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
    { toFun := matrixCLM
      map_add' := fun M₁ M₂ ↦ by ext v i; simp [matrixCLM, Matrix.toEuclideanLin]
      map_smul' := fun c M ↦ by ext v i; simp [matrixCLM, Matrix.toEuclideanLin] }
  exact L.continuous_of_finiteDimensional

lemma adjoint_matrixCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (matrixCLM M).adjoint = matrixCLM Mᵀ := by
  ext v i
  rw [matrixCLM, ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The `i`-th column of `B : Matrix (Fin n) (Fin m) ℝ` viewed in `EuclideanSpace ℝ (Fin n)`. -/
def matrixColVec {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ B j i

lemma matrixColVec_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    matrixColVec B i = WithLp.toLp 2 fun j ↦ B j i := by
  unfold matrixColVec; rfl

@[simp, grind =]
lemma matrixColVec_apply {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    matrixColVec B i j = B j i := by
  unfold matrixColVec; rfl

lemma toEuclideanLin_apply_eq_sum_smul_matrixColVec {n m : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    B.toEuclideanLin u = ∑ i : Fin m, u i • matrixColVec B i := by
  ext j
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma inner_matrixColVec_eq {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪matrixColVec B i, y⟫_ℝ = (Bᵀ.toEuclideanLin y) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Matrix.toEuclideanLin, Matrix.mulVec, mul_comm]

/-- The affine constraint set $\mathcal{A}$ (eq. (5)): controls `u ∈ L²([0, 1]; ℝ^m)`
admitting a Sobolev state trajectory `x ∈ W^{1,2}([0, 1]; ℝ^n)` solving `x' = A(t) x + B(t) u`
a.e. on `[0, 1]` and `φ(x(0), x(1)) = 0`. -/
def controlAffineSet {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)) : Set (L2Control m) :=
  {u | ∃ x : SobolevW12 n,
    (∀ᵐ t ∂unitIntervalMeasure,
      x.derivLp t = (A t).toEuclideanLin (x t) + (B t).toEuclideanLin (u t)) ∧
    φ (x 0, x 1) = 0}

lemma controlAffineSet_def {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)) :
    controlAffineSet A B φ =
      {u | ∃ x : SobolevW12 n,
        (∀ᵐ t ∂unitIntervalMeasure,
          x.derivLp t = (A t).toEuclideanLin (x t) + (B t).toEuclideanLin (u t)) ∧
        φ (x 0, x 1) = 0} := by
  unfold controlAffineSet; rfl

@[grind =]
lemma mem_controlAffineSet_iff {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)} {u : L2Control m} :
    u ∈ controlAffineSet A B φ ↔
      ∃ x : SobolevW12 n,
        (∀ᵐ t ∂unitIntervalMeasure,
          x.derivLp t = (A t).toEuclideanLin (x t) + (B t).toEuclideanLin (u t)) ∧
        φ (x 0, x 1) = 0 := by
  unfold controlAffineSet; rfl

/-- The box constraint set $\mathcal{B}$ (eq. (6)): controls `u ∈ L²([0, 1]; ℝ^m)` satisfying
`aLo(t)_i ≤ u(t)_i ≤ aHi(t)_i` for a.e. `t ∈ [0, 1]` and every `i : Fin m`. -/
def controlBoxSet {m : ℕ} (aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)) : Set (L2Control m) :=
  {u | ∀ᵐ t ∂unitIntervalMeasure, ∀ i : Fin m, aLo t i ≤ u t i ∧ u t i ≤ aHi t i}

lemma controlBoxSet_def {m : ℕ} (aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)) :
    controlBoxSet aLo aHi =
      {u | ∀ᵐ t ∂unitIntervalMeasure, ∀ i : Fin m, aLo t i ≤ u t i ∧ u t i ≤ aHi t i} := by
  unfold controlBoxSet; rfl

@[grind =]
lemma mem_controlBoxSet_iff {m : ℕ} {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)} {u : L2Control m} :
    u ∈ controlBoxSet aLo aHi ↔
      ∀ᵐ t ∂unitIntervalMeasure, ∀ i : Fin m, aLo t i ≤ u t i ∧ u t i ≤ aHi t i := by
  unfold controlBoxSet; rfl

/-- Continuous extension of a matrix curve on `[0, 1]` to `ℝ` as a continuous linear map family. -/
noncomputable def projMatrixOp {p q : ℕ} (M : ℝ → Matrix (Fin p) (Fin q) ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  matrixCLM (M (projIcc 0 1 zero_le_one t))

lemma continuous_projMatrixOp {p q : ℕ} {M : ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hM : ContinuousOn M (Icc 0 1)) : Continuous (projMatrixOp M) :=
  continuous_matrixCLM.comp
    (hM.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc 0 1 zero_le_one t).2)

lemma projMatrixOp_eq_on {p q : ℕ} (M : ℝ → Matrix (Fin p) (Fin q) ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    projMatrixOp M t = matrixCLM (M t) := by
  simp [projMatrixOp, projIcc_of_mem zero_le_one ht]

/-- Two-parameter state transition operator `Φ(t, s)` on `EuclideanSpace ℝ (Fin n)` induced by
`A` extended continuously outside `[0, 1]`. -/
noncomputable def statePropagator {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  TauCeti.linearPropagator (projMatrixOp A) t s

lemma statePropagator_self {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (t : ℝ) :
    statePropagator A t t = 1 :=
  TauCeti.linearPropagator_self (continuous_projMatrixOp hA) t

lemma statePropagator_comp {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (t u s : ℝ) :
    statePropagator A t u ∘L statePropagator A u s = statePropagator A t s :=
  TauCeti.linearPropagator_mul_linearPropagator (continuous_projMatrixOp hA) t u s

lemma continuous_statePropagator {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) :
    Continuous (fun q : ℝ × ℝ ↦ statePropagator A q.1 q.2) :=
  TauCeti.continuous_linearPropagator (continuous_projMatrixOp hA)

lemma hasDerivAt_statePropagator_right {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (t s : ℝ) :
    HasDerivAt (fun σ ↦ statePropagator A t σ)
      (-(statePropagator A t s ∘L projMatrixOp A s)) s :=
  TauCeti.hasDerivAt_linearPropagator_right (continuous_projMatrixOp hA) t s

private lemma aestronglyMeasurable_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    {L : ℝ → E →L[ℝ] F} {u : ℝ → E} (hL : Continuous L) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun s ↦ L s (u s)) μ := by
  have hev : Continuous (fun p : (E →L[ℝ] F) × E ↦ p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  exact hev.comp_aestronglyMeasurable (hL.aestronglyMeasurable.prodMk hu)

lemma integrableOn_projMatrixOp_mul_l2 {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (t : ℝ) (u : L2Control m) :
    IntegrableOn (fun s ↦ statePropagator A t s (projMatrixOp B s (u s))) (Icc 0 1) := by
  have hprop_cont : Continuous (fun s ↦ statePropagator A t s ∘L projMatrixOp B s) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).continuous₂.comp
      (((continuous_statePropagator hA).comp (continuous_const.prodMk continuous_id)).prodMk
        (continuous_projMatrixOp hB))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hprop_cont.norm.continuousOn (s := Icc (0 : ℝ) 1))
  have hu_int : IntegrableOn u (Icc 0 1) := (Lp.memLp u).integrable one_le_two
  refine (hu_int.norm.const_mul (max C 0)).mono' ?_ ?_
  · change AEStronglyMeasurable (fun s ↦ (statePropagator A t s ∘L projMatrixOp B s) (u s)) _
    exact aestronglyMeasurable_clm_apply hprop_cont (Lp.aestronglyMeasurable u)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change ‖(statePropagator A t s ∘L projMatrixOp B s) (u s)‖ ≤ max C 0 * ‖u s‖
    have hCs : ‖statePropagator A t s ∘L projMatrixOp B s‖ ≤ C := by
      simpa using hC s hs
    exact ((statePropagator A t s ∘L projMatrixOp B s).le_opNorm (u s)).trans
      (mul_le_mul_of_nonneg_right (hCs.trans (le_max_left C 0)) (norm_nonneg _))

/-- Zero-initial-state forced response `∫ s in 0..t, Φ(t, s) B(s) u(s)` at time `t ∈ [0, 1]`. -/
noncomputable def forcedResponseAt {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (u : L2Control m) :
    EuclideanSpace ℝ (Fin n) :=
  ∫ s in (0 : ℝ)..t, statePropagator A t s (projMatrixOp B s (u s))

private lemma forcedResponseAt_eq_propagator_integral {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : L2Control m) :
    forcedResponseAt A B t u =
      statePropagator A t 0
        (∫ s in (0 : ℝ)..t, statePropagator A 0 s (projMatrixOp B s (u s))) := by
  have hint0 : IntervalIntegrable (fun s ↦ statePropagator A 0 s (projMatrixOp B s (u s)))
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_projMatrixOp_mul_l2 hA hB 0 u).mono_set (Icc_subset_Icc_right ht.2))
  rw [forcedResponseAt, ← (statePropagator A t 0).intervalIntegral_comp_comm hint0]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← statePropagator_comp hA t 0 s]
  rfl

lemma controlStateSol_data {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : L2Control m) :
    ∃ x : SobolevW12 n,
      (∀ t ∈ Icc (0 : ℝ) 1, x t = statePropagator A t 0 x₀ + forcedResponseAt A B t u) ∧
      (∀ᵐ t ∂unitIntervalMeasure,
        x.derivLp t = (A t).toEuclideanLin (x t) + (B t).toEuclideanLin (u t)) := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ statePropagator A 0 s (projMatrixOp B s (u s))
  have hg_int : IntegrableOn g (Icc 0 1) := integrableOn_projMatrixOp_mul_l2 hA hB 0 u
  let w : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, g s
  have hw_ac : AbsolutelyContinuousOnInterval w 0 1 ∧
      ∀ᵐ t ∂unitIntervalMeasure, HasDerivAt w (g t) t :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hg_int).mpr fun t _ ↦ by simp [w]
  let P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun t ↦ statePropagator A t 0
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (projMatrixOp A t ∘L P t) t := fun t ↦ by
    dsimp only [P, statePropagator]
    exact TauCeti.hasDerivAt_linearPropagator_left (continuous_projMatrixOp hA) t 0
  have hP_cont : Continuous P :=
    (continuous_statePropagator hA).comp (continuous_id.prodMk continuous_const)
  have hP_ac : AbsolutelyContinuousOnInterval P 0 1 := by
    let P' : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun t ↦ projMatrixOp A t ∘L P t
    have hP'_cont : Continuous P' :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).continuous₂.comp
        ((continuous_projMatrixOp hA).prodMk hP_cont)
    have hP'_int : IntegrableOn P' (Icc 0 1) := hP'_cont.continuousOn.integrableOn_Icc
    refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hP'_int).mpr fun t _ ↦ ?_).1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hP_deriv s) (hP'_cont.intervalIntegrable 0 t)
    exact sub_eq_iff_eq_add'.mp hftc.symm
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ P t (w t)
  have hy_ac : AbsolutelyContinuousOnInterval y 0 1 := by
    have hproj_lip : ∀ j : Fin n, LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) :=
      fun j ↦ LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v₁ - v₂) j)
    have hcoord_w : ∀ j : Fin n, AbsolutelyContinuousOnInterval (fun t ↦ (w t).ofLp j) 0 1 :=
      fun j ↦ (hproj_lip j).comp_absolutelyContinuousOnInterval hw_ac.1
    have hcoord_P : ∀ i j : Fin n,
        AbsolutelyContinuousOnInterval
          (fun t ↦ (P t (EuclideanSpace.single j (1 : ℝ))).ofLp i) 0 1 := by
      intro i j
      let eⱼ := EuclideanSpace.single j (1 : ℝ)
      have hL_lip : LipschitzWith (Real.toNNReal ‖eⱼ‖)
          (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
            (T eⱼ).ofLp i) :=
        LipschitzWith.of_dist_le_mul fun T₁ T₂ ↦ by
          rw [Real.coe_toNNReal _ (norm_nonneg _), Real.dist_eq, dist_eq_norm, mul_comm]
          exact ((Real.norm_eq_abs _).symm.trans_le
            (PiLp.norm_apply_le ((T₁ - T₂) eⱼ) i)).trans ((T₁ - T₂).le_opNorm _)
      exact hL_lip.comp_absolutelyContinuousOnInterval hP_ac
    have hcoord_sum : ∀ a : Fin n,
        AbsolutelyContinuousOnInterval
          (fun t ↦ (∑ j : Fin n, (P t (EuclideanSpace.single j (1 : ℝ))).ofLp a *
            (w t).ofLp j) • EuclideanSpace.single a (1 : ℝ)) 0 1 := by
      intro a
      let eₐ := EuclideanSpace.single a (1 : ℝ)
      have hsmul_lip : LipschitzWith (Real.toNNReal ‖eₐ‖) (fun c : ℝ ↦ c • eₐ) :=
        LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ by
          rw [Real.coe_toNNReal _ (norm_nonneg _), Real.dist_eq, dist_eq_norm, ← sub_smul,
            norm_smul, Real.norm_eq_abs, mul_comm]
      have hreal_sum : ∀ s : Finset (Fin n),
          AbsolutelyContinuousOnInterval
            (fun t ↦ ∑ j ∈ s, (P t (EuclideanSpace.single j (1 : ℝ))).ofLp a *
              (w t).ofLp j) 0 1 := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · exact (LipschitzWith.const (0 : ℝ)).comp_absolutelyContinuousOnInterval hw_ac.1
        · intro b s hb ih
          have hadd : AbsolutelyContinuousOnInterval
              (fun t ↦ (P t (EuclideanSpace.single b (1 : ℝ))).ofLp a * (w t).ofLp b +
                ∑ j ∈ s, (P t (EuclideanSpace.single j (1 : ℝ))).ofLp a *
                  (w t).ofLp j) 0 1 :=
            ((hcoord_P a b).smul (hcoord_w b)).add ih
          convert hadd using 2 with t
          rw [Finset.sum_insert hb]
      exact hsmul_lip.comp_absolutelyContinuousOnInterval (hreal_sum Finset.univ)
    have hsum_vec : ∀ s : Finset (Fin n),
        AbsolutelyContinuousOnInterval
          (fun t ↦ ∑ i ∈ s, (∑ j : Fin n, (P t (EuclideanSpace.single j (1 : ℝ))).ofLp i *
            (w t).ofLp j) • EuclideanSpace.single i (1 : ℝ)) 0 1 := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · exact (LipschitzWith.const
          (0 : EuclideanSpace ℝ (Fin n))).comp_absolutelyContinuousOnInterval hw_ac.1
      · intro a s ha ih
        have hcomp : AbsolutelyContinuousOnInterval
            (fun t ↦ ((∑ j : Fin n, (P t (EuclideanSpace.single j (1 : ℝ))).ofLp a *
              (w t).ofLp j) • EuclideanSpace.single a (1 : ℝ)) +
              (∑ i ∈ s, (∑ j : Fin n, (P t (EuclideanSpace.single j (1 : ℝ))).ofLp i *
                (w t).ofLp j) • EuclideanSpace.single i (1 : ℝ))) 0 1 :=
          (hcoord_sum a).add ih
        convert hcomp using 2 with t
        rw [Finset.sum_insert ha]
    have hy_eq : y = fun t ↦ ∑ i : Fin n,
        (∑ j : Fin n, (P t (EuclideanSpace.single j (1 : ℝ))).ofLp i *
          (w t).ofLp j) • EuclideanSpace.single i (1 : ℝ) := by
      ext t k
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, y]
      have hw_sum : w t = ∑ j : Fin n, (w t).ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hw_sum, map_sum]
      simp [map_smul, mul_comm]
    rw [hy_eq]
    exact hsum_vec Finset.univ
  have hy_ode_ae : ∀ᵐ t ∂unitIntervalMeasure,
      HasDerivAt y ((A t).toEuclideanLin (y t) + (B t).toEuclideanLin (u t)) t := by
    filter_upwards [hw_ac.2, ae_restrict_mem measurableSet_Icc] with t hwt ht
    have hd := (hP_deriv t).clm_apply hwt
    have hcancel : P t (g t) = (B t).toEuclideanLin (u t) := by
      change (statePropagator A t 0 ∘L statePropagator A 0 t) (projMatrixOp B t (u t)) = _
      rw [statePropagator_comp hA t 0 t, statePropagator_self hA t,
        one_apply_eq_self, projMatrixOp_eq_on B ht, matrixCLM_apply]
    have hA_eq : (projMatrixOp A t ∘L P t) (w t) = (A t).toEuclideanLin (y t) := by
      change projMatrixOp A t (P t (w t)) = _
      rw [projMatrixOp_eq_on A ht, matrixCLM_apply]
    rw [hA_eq, hcancel] at hd
    exact hd
  have hy_cont : ContinuousOn y (Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using hy_ac.continuousOn
  have hrhs_memLp : MemLp (fun t ↦ (A t).toEuclideanLin (y t) + (B t).toEuclideanLin (u t))
      2 unitIntervalMeasure := by
    have hAy : ContinuousOn (fun t ↦ (A t).toEuclideanLin (y t)) (Icc 0 1) :=
      (continuous_matrixCLM.comp_continuousOn hA).clm_apply hy_cont
    have hBu : MemLp (fun t ↦ (B t).toEuclideanLin (u t)) 2 unitIntervalMeasure := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_projMatrixOp hB).norm.continuousOn (s := Icc (0 : ℝ) 1))
      have hm : MemLp (fun t ↦ projMatrixOp B t (u t)) 2 unitIntervalMeasure := by
        refine (Lp.memLp u).of_le_mul (c := max C 0)
          (aestronglyMeasurable_clm_apply (continuous_projMatrixOp hB)
            (Lp.aestronglyMeasurable u)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hCt : ‖projMatrixOp B t‖ ≤ C := by simpa using hC t ht
        exact ((projMatrixOp B t).le_opNorm (u t)).trans
          (mul_le_mul_of_nonneg_right (hCt.trans (le_max_left C 0)) (norm_nonneg _))
      refine hm.ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [projMatrixOp_eq_on B ht, matrixCLM_apply]
    exact (memLp_of_continuousOn_Icc hAy).add hBu
  have hy_deriv_ae : deriv y =ᵐ[unitIntervalMeasure]
      fun t ↦ (A t).toEuclideanLin (y t) + (B t).toEuclideanLin (u t) := by
    filter_upwards [hy_ode_ae] with t ht
    exact ht.deriv
  have hdy_memLp : MemLp (deriv y) 2 unitIntervalMeasure :=
    hrhs_memLp.ae_eq hy_deriv_ae.symm
  obtain ⟨x, hx_eq, hx_deriv⟩ := exists_sobolevW12_of_absolutelyContinuousOnInterval hy_ac hdy_memLp
  refine ⟨x, fun t ht ↦ ?_, ?_⟩
  · rw [hx_eq ht]
    change statePropagator A t 0 (x₀ + ∫ s in (0 : ℝ)..t, g s) = _
    rw [map_add, forcedResponseAt_eq_propagator_integral hA hB ht u]
  · filter_upwards [hx_deriv, hy_deriv_ae, ae_restrict_mem measurableSet_Icc] with t hd1 hd2 ht
    rw [hd1, hd2, hx_eq ht]

/-- Unique `W^{1,2}` state trajectory solving `x' = A(t) x + B(t) u` a.e. with `x(0) = x₀`. -/
noncomputable def controlStateSol {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : L2Control m) :
    SobolevW12 n :=
  (controlStateSol_data hA hB x₀ u).choose

lemma controlStateSol_apply {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : L2Control m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    controlStateSol hA hB x₀ u t = statePropagator A t 0 x₀ + forcedResponseAt A B t u :=
  (controlStateSol_data hA hB x₀ u).choose_spec.1 t ht

lemma controlStateSol_zero {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : L2Control m) :
    controlStateSol hA hB x₀ u 0 = x₀ := by
  rw [controlStateSol_apply hA hB x₀ u (left_mem_Icc.mpr zero_le_one),
    statePropagator_self hA 0, forcedResponseAt, intervalIntegral.integral_same, add_zero,
    one_apply_eq_self]

lemma controlStateSol_ae_ode {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (u : L2Control m) :
    ∀ᵐ t ∂unitIntervalMeasure,
      (controlStateSol hA hB x₀ u).derivLp t =
        (A t).toEuclideanLin (controlStateSol hA hB x₀ u t) + (B t).toEuclideanLin (u t) :=
  (controlStateSol_data hA hB x₀ u).choose_spec.2

theorem eq_controlStateSol_of_ae_ode {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) {x : SobolevW12 n} {u : L2Control m}
    (hode : ∀ᵐ t ∂unitIntervalMeasure,
      x.derivLp t = (A t).toEuclideanLin (x t) + (B t).toEuclideanLin (u t)) :
    x = controlStateSol hA hB (x 0) u := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ projMatrixOp B t (u t)
  have hg_int : IntegrableOn g (Icc 0 1) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_projMatrixOp hB).norm.continuousOn (s := Icc (0 : ℝ) 1))
    refine (((Lp.memLp u).integrable one_le_two).norm.const_mul (max C 0)).mono'
      (aestronglyMeasurable_clm_apply (continuous_projMatrixOp hB) (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hCt : ‖projMatrixOp B t‖ ≤ C := by simpa using hC t ht
    exact ((projMatrixOp B t).le_opNorm (u t)).trans
      (mul_le_mul_of_nonneg_right (hCt.trans (le_max_left C 0)) (norm_nonneg _))
  have hAnorm : IntegrableOn (fun t ↦ ‖projMatrixOp A t‖) (Icc 0 1) :=
    (continuous_projMatrixOp hA).norm.continuousOn.integrableOn_Icc
  have hlin := ODE.isCaratheodoryLipschitzOn_linear zero_le_one
    (continuous_projMatrixOp hA).aestronglyMeasurable hAnorm hg_int
  have hx_int : ∀ t ∈ Icc (0 : ℝ) 1,
      x t = x 0 + ∫ s in (0 : ℝ)..t, (projMatrixOp A s (x s) + g s) := by
    intro t ht
    rw [x.eq_add_intervalIntegral ht]
    congr 1
    have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub ?_)
    filter_upwards [hode, ae_restrict_mem measurableSet_Icc] with s hs_ode hs
    dsimp only [g]
    rw [hs_ode, projMatrixOp_eq_on A hs, projMatrixOp_eq_on B hs]
    rfl
  let hy := controlStateSol hA hB (x 0) u
  have hy_int : ∀ t ∈ Icc (0 : ℝ) 1,
      hy t = x 0 + ∫ s in (0 : ℝ)..t, (projMatrixOp A s (hy s) + g s) := by
    intro t ht
    have hy0 : hy 0 = x 0 := controlStateSol_zero hA hB (x 0) u
    rw [hy.eq_add_intervalIntegral ht, hy0]
    congr 1
    have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub ?_)
    filter_upwards [controlStateSol_ae_ode hA hB (x 0) u, ae_restrict_mem measurableSet_Icc]
      with s hs_ode hs
    dsimp only [g]
    rw [hs_ode, projMatrixOp_eq_on A hs, projMatrixOp_eq_on B hs]
    rfl
  have hx_eq := hlin.eqOn_forwardSol_of_eq_add_intervalIntegral x.continuousOn hx_int
  have hy_eq := hlin.eqOn_forwardSol_of_eq_add_intervalIntegral hy.continuousOn hy_int
  exact SobolevW12.ext fun t ht ↦ (hx_eq ht).trans (hy_eq ht).symm

/-- Continuous linear map `u ↦ ∫ s in 0..1, Φ(1, s) B(s) u(s)` from `L2Control m` to `ℝ^n`. -/
noncomputable def terminalForcedMap {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) : L2Control m →L[ℝ] EuclideanSpace ℝ (Fin n) := by
  let K : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s ↦ statePropagator A 1 s ∘L projMatrixOp B s
  have hK_cont : Continuous K :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).continuous₂.comp
      (((continuous_statePropagator hA).comp (continuous_const.prodMk continuous_id)).prodMk
        (continuous_projMatrixOp hB))
  let C : ℝ := max (sSup ((fun s ↦ ‖K s‖) '' Icc 0 1)) 0
  have hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖K s‖ ≤ C := fun s hs ↦
    (le_csSup (isCompact_Icc.image_of_continuousOn hK_cont.norm.continuousOn).bddAbove
      ⟨s, hs, rfl⟩).trans (le_max_left _ 0)
  refine LinearMap.mkContinuous
    { toFun := forcedResponseAt A B 1
      map_add' := fun u₁ u₂ ↦ by
        simp only [forcedResponseAt]
        have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (integrableOn_projMatrixOp_mul_l2 hA hB 1 u₁)
        have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (integrableOn_projMatrixOp_mul_l2 hA hB 1 u₂)
        rw [← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [Lp.coeFn_add u₁ u₂] with s hs
        rw [hs, Pi.add_apply, map_add, map_add]
      map_smul' := fun c u ↦ by
        simp only [forcedResponseAt, RingHom.id_apply, ← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [Lp.coeFn_smul c u] with s hs
        rw [hs, Pi.smul_apply, map_smul, map_smul] }
    C fun u ↦ ?_
  have hint_norm : ‖forcedResponseAt A B 1 u‖ ≤ ∫ s in (0 : ℝ)..1, C * ‖u s‖ := by
    rw [forcedResponseAt]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one ?_ ?_ ?_
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (integrableOn_projMatrixOp_mul_l2 hA hB 1 u)).norm
    · exact ((intervalIntegrable_l2Control u).norm.const_mul C)
    · rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change ‖K s (u s)‖ ≤ C * ‖u s‖
      exact ((K s).le_opNorm (u s)).trans
        (mul_le_mul_of_nonneg_right (hC s (Ioc_subset_Icc_self hs)) (norm_nonneg _))
  have hcs := l2_norm_integral_le (g := fun s ↦ ‖u s‖) (Lp.memLp u).norm
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hnonneg : (∫ s in (0 : ℝ)..1, ‖u s‖) = ‖∫ s in (0 : ℝ)..1, ‖u s‖‖ :=
    (Real.norm_of_nonneg
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)).symm
  have hcs' : ∫ s in (0 : ℝ)..1, ‖u s‖ ≤ ‖u‖ := by
    rw [hnonneg]
    refine hcs.trans_eq ?_
    simp only [sub_zero, Real.sqrt_one, one_mul, Real.norm_eq_abs, sq_abs]
    rw [← l2Control_norm_sq_eq_intervalIntegral, Real.sqrt_sq (norm_nonneg u)]
  calc
    ‖forcedResponseAt A B 1 u‖ ≤ ∫ s in (0 : ℝ)..1, C * ‖u s‖ := hint_norm
    _ = C * ∫ s in (0 : ℝ)..1, ‖u s‖ := intervalIntegral.integral_const_mul C _
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_left hcs' (le_max_right _ 0)

lemma terminalForcedMap_apply {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (u : L2Control m) :
    terminalForcedMap hA hB u = forcedResponseAt A B 1 u := by
  unfold terminalForcedMap; rfl

lemma adjoint_terminalForcedMap_apply {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (η : EuclideanSpace ℝ (Fin n)) :
    (terminalForcedMap hA hB).adjoint η =ᵐ[unitIntervalMeasure]
      fun s ↦ (B s)ᵀ.toEuclideanLin ((statePropagator A 1 s).adjoint η) := by
  let g : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ (projMatrixOp B s).adjoint ((statePropagator A 1 s).adjoint η)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun s ↦ (projMatrixOp B s).adjoint) :=
      ContinuousLinearMap.adjoint.continuous.comp (continuous_projMatrixOp hB)
    have h2 : Continuous (fun s ↦ (statePropagator A 1 s).adjoint η) :=
      ((ContinuousLinearMap.adjoint.continuous.comp ((continuous_statePropagator hA).comp
        (continuous_const.prodMk continuous_id))).clm_apply continuous_const)
    exact h1.clm_apply h2
  have hg_memLp : MemLp g 2 unitIntervalMeasure := memLp_of_continuousOn_Icc hg_cont.continuousOn
  have heq : (terminalForcedMap hA hB).adjoint η = hg_memLp.toLp g := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, terminalForcedMap_apply, forcedResponseAt]
    conv_rhs => rw [real_inner_comm, MeasureTheory.L2.inner_toLp]
    rw [integral_unitIntervalMeasure_eq_intervalIntegral]
    have hint_inner : (∫ s in (0 : ℝ)..1, ⟪u s, g s⟫_ℝ) =
        ∫ s in (0 : ℝ)..1, ⟪η, statePropagator A 1 s (projMatrixOp B s (u s))⟫_ℝ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      conv_lhs => rw [real_inner_comm]
      dsimp only [g]
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm]
    rw [hint_inner]
    have hint_prod : IntervalIntegrable (fun s ↦ statePropagator A 1 s (projMatrixOp B s (u s)))
        volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (integrableOn_projMatrixOp_mul_l2 hA hB 1 u)
    exact ((innerSL ℝ η).intervalIntegral_comp_comm hint_prod).symm
  rw [heq]
  filter_upwards [hg_memLp.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with s hs1 hs
  rw [hs1]
  dsimp only [g]
  rw [projMatrixOp_eq_on B hs, adjoint_matrixCLM, matrixCLM_apply]

theorem mem_controlAffineSet_iff_exists_init {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)) (u : L2Control m) :
    u ∈ controlAffineSet A B φ ↔
      ∃ x₀ : EuclideanSpace ℝ (Fin n),
        φ (x₀, statePropagator A 1 0 x₀ + terminalForcedMap hA hB u) = 0 := by
  constructor
  · rintro ⟨x, hode, hbc⟩
    have hx := eq_controlStateSol_of_ae_ode hA hB hode
    refine ⟨x 0, ?_⟩
    have hx1 : x 1 = statePropagator A 1 0 (x 0) + terminalForcedMap hA hB u := by
      conv_lhs => rw [hx]
      exact controlStateSol_apply hA hB (x 0) u (right_mem_Icc.mpr zero_le_one)
    rwa [← hx1]
  · rintro ⟨x₀, hx₀⟩
    refine ⟨controlStateSol hA hB x₀ u, controlStateSol_ae_ode hA hB x₀ u, ?_⟩
    rwa [controlStateSol_zero hA hB x₀ u,
      controlStateSol_apply hA hB x₀ u (right_mem_Icc.mpr zero_le_one)]

/-- Linear boundary operators `(M, φ₁, φ₂)` associated with the affine boundary condition `φ`. -/
@[expose] noncomputable def affineBoundaryMaps {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (_hA : ContinuousOn A (Icc 0 1)) (_hB : ContinuousOn B (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r)) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r)) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
  let φ₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (φ.linear.comp (LinearMap.inl ℝ _ _)).toContinuousLinearMap
  let φ₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (φ.linear.comp (LinearMap.inr ℝ _ _)).toContinuousLinearMap
  let M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    φ₁ + φ₂ ∘L statePropagator A 1 0
  (M, φ₁, φ₂)

lemma mem_controlAffineSet_iff_linear_range {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)) (u : L2Control m) :
    let maps := affineBoundaryMaps hA hB φ
    u ∈ controlAffineSet A B φ ↔
      maps.2.2 (terminalForcedMap hA hB u) + φ (0, 0) ∈
        (LinearMap.range maps.1.toLinearMap : Set (EuclideanSpace ℝ (Fin r))) := by
  intro maps
  rw [mem_controlAffineSet_iff_exists_init hA hB φ u]
  have hφ : ∀ x₀ y₁, φ (x₀, y₁) = maps.2.1 x₀ + maps.2.2 y₁ + φ (0, 0) := by
    intro x₀ y₁
    let z0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := (0, 0)
    have hsplit : (x₀, y₁) = ((x₀, y₁) -ᵥ z0) +ᵥ z0 := by simp [z0]
    rw [hsplit, AffineMap.map_vadd]
    simp only [z0, vsub_eq_sub, vadd_eq_add]
    rw [show (x₀, y₁) - (0, 0) = (x₀, 0) + (0, y₁) by ext <;> simp, map_add]
    rfl
  constructor
  · rintro ⟨x₀, hx₀⟩
    refine ⟨-x₀, ?_⟩
    rw [map_neg]
    have h0 := hx₀
    rw [hφ, map_add] at h0
    change maps.2.1 x₀ + (maps.2.2 (statePropagator A 1 0 x₀) +
      maps.2.2 (terminalForcedMap hA hB u)) + φ (0, 0) = 0 at h0
    have hM : maps.1 x₀ = maps.2.1 x₀ + maps.2.2 (statePropagator A 1 0 x₀) := rfl
    change -(maps.1 x₀) = maps.2.2 (terminalForcedMap hA hB u) + φ (0, 0)
    rw [hM, ← sub_eq_zero]
    calc
      -(maps.2.1 x₀ + maps.2.2 (statePropagator A 1 0 x₀)) -
          (maps.2.2 (terminalForcedMap hA hB u) + φ (0, 0))
        = -(maps.2.1 x₀ + (maps.2.2 (statePropagator A 1 0 x₀) +
            maps.2.2 (terminalForcedMap hA hB u)) + φ (0, 0)) := by abel
      _ = -0 := by rw [h0]
      _ = 0 := neg_zero
  · rintro ⟨x₀, hx₀⟩
    refine ⟨-x₀, ?_⟩
    rw [hφ, map_add]
    have hM : maps.1 x₀ = maps.2.1 x₀ + maps.2.2 (statePropagator A 1 0 x₀) := rfl
    change maps.1 x₀ = maps.2.2 (terminalForcedMap hA hB u) + φ (0, 0) at hx₀
    rw [hM] at hx₀
    simp only [map_neg]
    calc
      -maps.2.1 x₀ + (-maps.2.2 (statePropagator A 1 0 x₀) +
          maps.2.2 (terminalForcedMap hA hB u)) + φ (0, 0)
        = -(maps.2.1 x₀ + maps.2.2 (statePropagator A 1 0 x₀)) +
            (maps.2.2 (terminalForcedMap hA hB u) + φ (0, 0)) := by abel
      _ = -(maps.2.2 (terminalForcedMap hA hB u) + φ (0, 0)) +
            (maps.2.2 (terminalForcedMap hA hB u) + φ (0, 0)) := by rw [hx₀]
      _ = 0 := neg_add_cancel _

theorem convex_controlAffineSet {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)) :
    Convex ℝ (controlAffineSet A B φ) := by
  rintro u₁ ⟨x₁, hode₁, hbc₁⟩ u₂ ⟨x₂, hode₂, hbc₂⟩ a b ha hb hab
  refine ⟨a • x₁ + b • x₂, ?_, ?_⟩
  · filter_upwards [hode₁, hode₂, Lp.coeFn_add (a • u₁) (b • u₂), Lp.coeFn_smul a u₁,
      Lp.coeFn_smul b u₂, Lp.coeFn_add (a • x₁.derivLp) (b • x₂.derivLp),
      Lp.coeFn_smul a x₁.derivLp, Lp.coeFn_smul b x₂.derivLp]
      with t hx₁ hx₂ hu_add hu_a hu_b hd_add hd_a hd_b
    simp only [SobolevW12.add_derivLp, SobolevW12.smul_derivLp, SobolevW12.add_apply,
      SobolevW12.smul_apply, Pi.add_apply, Pi.smul_apply]
      at hx₁ hx₂ hu_add hu_a hu_b hd_add hd_a hd_b ⊢
    rw [hd_add, hd_a, hd_b, hu_add, hu_a, hu_b, hx₁, hx₂, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul]
    module
  · have hlin : ((a • x₁ + b • x₂) 0, (a • x₁ + b • x₂) 1) =
        AffineMap.lineMap (x₁ 0, x₁ 1) (x₂ 0, x₂ 1) b := by
      have ha' : a = 1 - b := by linarith
      change (a • x₁ 0 + b • x₂ 0, a • x₁ 1 + b • x₂ 1) = _
      rw [AffineMap.lineMap_apply_module, ha']
      ext <;> simp [sub_smul, one_smul]
    rw [hlin, AffineMap.apply_lineMap, hbc₁, hbc₂, AffineMap.lineMap_same,
      AffineMap.const_apply]

theorem isClosed_controlAffineSet {n m r : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r)) :
    IsClosed (controlAffineSet A B φ) := by
  let maps := affineBoundaryMaps hA hB φ
  have hpre : controlAffineSet A B φ =
      (fun u ↦ maps.2.2 (terminalForcedMap hA hB u) + φ (0, 0)) ⁻¹'
        (LinearMap.range maps.1.toLinearMap : Set (EuclideanSpace ℝ (Fin r))) := by
    ext u; exact mem_controlAffineSet_iff_linear_range hA hB φ u
  rw [hpre]
  have hclosed : IsClosed (LinearMap.range maps.1.toLinearMap : Set (EuclideanSpace ℝ (Fin r))) :=
    (LinearMap.range maps.1.toLinearMap).isClosed_of_finiteDimensional
  have hcont : Continuous (fun u : L2Control m ↦ maps.2.2 (terminalForcedMap hA hB u) + φ (0, 0)) :=
    (maps.2.2.comp (terminalForcedMap hA hB)).continuous.add continuous_const
  exact hclosed.preimage hcont

theorem convex_controlBoxSet {m : ℕ} (aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (controlBoxSet aLo aHi) := by
  intro u hu v hv a b ha hb hab
  rw [mem_controlBoxSet_iff] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,
    Lp.coeFn_smul b v] with t hut hvt hadd ha_u hb_v i
  have hcoord : ((a • u + b • v) t) i = a * u t i + b * v t i := by
    rw [hadd, Pi.add_apply, ha_u, hb_v, Pi.smul_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hcoord]
  have hlo : aLo t i = a * aLo t i + b * aLo t i := by rw [← add_mul, hab, one_mul]
  have hhi : aHi t i = a * aHi t i + b * aHi t i := by rw [← add_mul, hab, one_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hut i).1 ha,
      mul_le_mul_of_nonneg_left (hvt i).1 hb],
    by linarith [mul_le_mul_of_nonneg_left (hut i).2 ha,
      mul_le_mul_of_nonneg_left (hvt i).2 hb]⟩

theorem isClosed_controlBoxSet {m : ℕ} (aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsClosed (controlBoxSet aLo aHi) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f u hf hlim
  obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hmem_all : ∀ᵐ t ∂unitIntervalMeasure, ∀ k : ℕ, ∀ i : Fin m,
      aLo t i ≤ f (φ k) t i ∧ f (φ k) t i ≤ aHi t i :=
    ae_all_iff.mpr fun k ↦ hf (φ k)
  rw [mem_controlBoxSet_iff]
  filter_upwards [hφ_ae, hmem_all] with t ht_lim ht_mem i
  have hcoord : Tendsto (fun k ↦ f (φ k) t i) atTop (𝓝 (u t i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (u t)).comp ht_lim
  exact ⟨ge_of_tendsto' hcoord fun k ↦ (ht_mem k i).1,
    le_of_tendsto' hcoord fun k ↦ (ht_mem k i).2⟩

theorem isBounded_controlBoxSet {m : ℕ} {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)}
    (haLo : ContinuousOn aLo (Icc 0 1)) (haHi : ContinuousOn aHi (Icc 0 1)) :
    Bornology.IsBounded (controlBoxSet aLo aHi) := by
  obtain ⟨MLo, hMLo⟩ := isCompact_Icc.exists_bound_of_continuousOn haLo.norm
  obtain ⟨MHi, hMHi⟩ := isCompact_Icc.exists_bound_of_continuousOn haHi.norm
  let M₀ : ℝ := max (max MLo MHi) 0
  let M : ℝ := 2 * M₀
  have hM_nn : 0 ≤ M := mul_nonneg (by norm_num) (le_max_right _ 0)
  refine isBounded_iff_forall_norm_le.mpr ⟨M, fun u hu ↦ ?_⟩
  refine le_of_sq_le_sq ?_ hM_nn
  rw [l2Control_norm_sq_eq_intervalIntegral]
  have hpt : ∀ᵐ t ∂unitIntervalMeasure, ‖u t‖ ^ 2 ≤ M ^ 2 := by
    filter_upwards [hu, ae_restrict_mem measurableSet_Icc] with t htu ht
    have hsq : ‖u t‖ ^ 2 ≤ M ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoord : ∀ i : Fin m, |u t i| ≤ max |aLo t i| |aHi t i| := fun i ↦ abs_le.mpr
        ⟨by linarith [(htu i).1, neg_abs_le (aLo t i), le_max_left |aLo t i| |aHi t i|],
         (htu i).2.trans ((le_abs_self (aHi t i)).trans (le_max_right _ _))⟩
      have hsum_le : ∑ i : Fin m, (u t i) ^ 2 ≤ ∑ i : Fin m, (aLo t i ^ 2 + aHi t i ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : (u t i) ^ 2 ≤ (max |aLo t i| |aHi t i|) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        rcases le_total |aLo t i| |aHi t i| with hle | hle
        · rw [max_eq_right hle, sq_abs] at h1
          linarith [sq_nonneg (aLo t i)]
        · rw [max_eq_left hle, sq_abs] at h1
          linarith [sq_nonneg (aHi t i)]
      conv_rhs at hsum_le =>
        rw [Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq,
          ← EuclideanSpace.real_norm_sq_eq]
      have h1 : ‖aLo t‖ ≤ M₀ := by
        have h1' : ‖‖aLo t‖‖ ≤ MLo := hMLo t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1'
        exact h1'.trans ((le_max_left _ _).trans (le_max_left _ _))
      have h2 : ‖aHi t‖ ≤ M₀ := by
        have h2' : ‖‖aHi t‖‖ ≤ MHi := hMHi t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h2'
        exact h2'.trans ((le_max_right _ _).trans (le_max_left _ _))
      have hM0_nn : 0 ≤ M₀ := le_max_right _ 0
      dsimp only [M]
      nlinarith [norm_nonneg (aLo t), norm_nonneg (aHi t)]
    exact hsq
  have hpt_Ioc : ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖u t‖ ^ 2 ≤ M ^ 2 := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hint : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (Lp.memLp u).norm.integrable_sq)
  have hle := integral_mono_ae hint (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hpt_Ioc
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one] at hle
  simpa using hle

theorem nonempty_controlBoxSet {m : ℕ} {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)}
    (haLo : ContinuousOn aLo (Icc 0 1))
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin m, aLo t i ≤ aHi t i) :
    (controlBoxSet aLo aHi).Nonempty := by
  have hm : MemLp aLo 2 unitIntervalMeasure := memLp_of_continuousOn_Icc haLo
  refine ⟨hm.toLp aLo, ?_⟩
  rw [mem_controlBoxSet_iff]
  filter_upwards [hm.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t htu ht i
  rw [htu]
  exact ⟨le_rfl, hle t ht i⟩

end LinearControlSets

end Papers.arxiv_2602_07851
