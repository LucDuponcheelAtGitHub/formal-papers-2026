module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, S. Sivaranjani, and Jun Liu,
   "Set-Based Value Function Characterization and Neural Approximation of Stabilization Domains for
   Input-Constrained Discrete-Time Systems", arXiv:2604.00305 (v2),
   https://arxiv.org/abs/2604.00305. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00305.ControlSynthesis
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# Hyper-Interval Embeddings, 2D and 3D Benchmark Systems, and Joint Non-Vacuity Witnesses

This module formalizes Section VI-B (`\label{sec:NumericalExamples}`, lines 938–1009) of
Mohamed Serry, S. Sivaranjani, and Jun Liu, *"Set-Based Value Function Characterization and Neural
Approximation of Stabilization Domains for Input-Constrained Discrete-Time Systems"*
(`arXiv:2604.00305v2`), inside `namespace Papers.arxiv_2604_00305`, together with intended-domain
joint non-vacuity witnesses for all main theoretical results.

## Main declarations

* `hyperIntervalEmbedding`, `hyperBox`, `singleton_eq_hyperBox`,
  `hyperIntervalEmbedding_eq_append_of_coe_eq_hyperBox`, `hyperIntervalEmbedding_eq_of_isBox`:
  The hyper-interval endpoint embedding $\mathcal{T}_{\mathrm{box}} : \mathcal{K}(\mathbb{R}^n)
  \to \mathbb{R}^{2n}$ and injectivity on axis-aligned boxes (Section VI, line 940).
* `benchmark2DStep`, `benchmark2DInputSet`, `benchmark2DDomain`,
  `isControlInvariantSet_benchmark2D_origin`,
  `not_isDiscreteLyapunovStableAtZero_benchmark2D_uncontrolled`,
  `isLocallyLpStabilizable_benchmark2D`, `isInjectiveSetEmbedding_benchmark2D`:
  The 2D benchmark `\eqref{eq:2Dexample}` (lines 972–980), proving controlled invariance of
  $\{0\}$, uncontrolled origin instability, local exponential stabilizability, and Assumption 2.
* `benchmark3DStep`, `benchmark3DInputSet`, `benchmark3DDomain`,
  `isControlInvariantSet_benchmark3D_origin`,
  `not_isDiscreteLyapunovStableAtZero_benchmark3D_uncontrolled`,
  `isLocallyLpStabilizable_benchmark3D`, `isInjectiveSetEmbedding_benchmark3D`:
  The 3D benchmark `\eqref{eq:3Dexample}` (lines 982–991), proving controlled invariance of
  $\{0\}$, uncontrolled origin instability, local exponential stabilizability, and Assumption 2.
* `unstableConstrainedStep`, `unstableConstrainedInputSet`,
  `isLocallyLpStabilizable_unstableConstrained`, `isAdmissibleStageCost_unstableConstrained`,
  `isAdmissibleStageCost_unstableConstrained_sq`, `sInf_abs_unstableConstrainedStep`,
  `quarter_mem_domainOfStabilization_diff_origin`, `half_notMem_domainOfStabilization`,
  `unstableConstrained_joint_main_theorems_witness`:
  Concrete intended-domain witness jointly inhabiting Theorems 2, 7, 8, 9, 10, 12, 13, and 14.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00305

open TopologicalSpace Filter Set
open scoped Topology ENNReal

/-! ### 1. Hyper-Interval Endpoint Embedding (Section VI, line 940) -/

/-- The hyper-interval endpoint embedding
$\mathcal{T}_{\mathrm{box}} : \mathcal{K}(\mathbb{R}^n) \to \mathbb{R}^{n + n}$ sending a nonempty
compact set $X \subset \mathbb{R}^n$ to the concatenation of its coordinatewise infima
$(\inf_{x \in X} x_i)_{i=1}^n$ and coordinatewise suprema $(\sup_{x \in X} x_i)_{i=1}^n$
(Section VI, line 940; Remark 6 of Serry et al. 2026). -/
noncomputable def hyperIntervalEmbedding {n : ℕ}
    (X : NonemptyCompacts (Fin n → ℝ)) : Fin (n + n) → ℝ :=
  Fin.append
    (fun i : Fin n ↦ sInf ((fun x : Fin n → ℝ ↦ x i) '' (X : Set (Fin n → ℝ))))
    (fun i : Fin n ↦ sSup ((fun x : Fin n → ℝ ↦ x i) '' (X : Set (Fin n → ℝ))))

/-- Unfolding lemma for `hyperIntervalEmbedding`. -/
theorem hyperIntervalEmbedding_def {n : ℕ}
    (X : NonemptyCompacts (Fin n → ℝ)) :
    hyperIntervalEmbedding X =
      Fin.append
        (fun i : Fin n ↦ sInf ((fun x : Fin n → ℝ ↦ x i) '' (X : Set (Fin n → ℝ))))
        (fun i : Fin n ↦ sSup ((fun x : Fin n → ℝ ↦ x i) '' (X : Set (Fin n → ℝ)))) := by
  rfl

/-- An axis-aligned hyper-interval (box)
$\{x \in \mathbb{R}^n \mid \forall i,\, a_i \le x_i \le b_i\}$. -/
def hyperBox {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i}

/-- Unfolding lemma for `hyperBox`. -/
theorem hyperBox_def {n : ℕ} (a b : Fin n → ℝ) :
    hyperBox a b = {x : Fin n → ℝ | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i} := by
  rfl

/-- Membership characterization for `hyperBox`. -/
@[simp, grind =]
lemma mem_hyperBox_iff {n : ℕ} {a b x : Fin n → ℝ} :
    x ∈ hyperBox a b ↔ ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i := by
  rfl

/-- A singleton $\{x\}$ in $\mathbb{R}^n$ is the degenerate axis-aligned box `hyperBox x x`. -/
theorem singleton_eq_hyperBox {n : ℕ} (x : Fin n → ℝ) :
    ({x} : Set (Fin n → ℝ)) = hyperBox x x := by
  ext y
  rw [Set.mem_singleton_iff, mem_hyperBox_iff, funext_iff]
  refine ⟨fun h i ↦ ⟨le_of_eq (h i).symm, le_of_eq (h i)⟩,
    fun h i ↦ le_antisymm (h i).2 (h i).1⟩

/-- On any nonempty compact set $X \in \mathcal{K}(\mathbb{R}^n)$ whose carrier is the axis-aligned
box `hyperBox a b`, `hyperIntervalEmbedding X` evaluates to `Fin.append a b`. -/
theorem hyperIntervalEmbedding_eq_append_of_coe_eq_hyperBox {n : ℕ}
    {X : NonemptyCompacts (Fin n → ℝ)} {a b : Fin n → ℝ}
    (hX : (X : Set (Fin n → ℝ)) = hyperBox a b) :
    hyperIntervalEmbedding X = Fin.append a b := by
  rcases X.nonempty with ⟨x₀, hx₀⟩
  have hx₀_box : ∀ i : Fin n, a i ≤ x₀ i ∧ x₀ i ≤ b i := by
    rwa [hX, mem_hyperBox_iff] at hx₀
  have hab : ∀ i : Fin n, a i ≤ b i := fun i ↦ (hx₀_box i).1.trans (hx₀_box i).2
  have ha_mem : a ∈ (X : Set (Fin n → ℝ)) := by
    rw [hX, mem_hyperBox_iff]
    exact fun i ↦ ⟨le_rfl, hab i⟩
  have hb_mem : b ∈ (X : Set (Fin n → ℝ)) := by
    rw [hX, mem_hyperBox_iff]
    exact fun i ↦ ⟨hab i, le_rfl⟩
  rw [hyperIntervalEmbedding_def]
  congr 1
  · ext i
    apply IsLeast.csInf_eq
    refine ⟨⟨a, ha_mem, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hX, mem_hyperBox_iff] at hx
    exact (hx i).1
  · ext i
    apply IsGreatest.csSup_eq
    refine ⟨⟨b, hb_mem, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hX, mem_hyperBox_iff] at hx
    exact (hx i).2

/-- The hyper-interval embedding $\mathcal{T}_{\mathrm{box}}$ uniquely determines any nonempty
compact set whose carrier is an axis-aligned box: if $X, Y \in \mathcal{K}(\mathbb{R}^n)$ are
axis-aligned boxes and $\mathcal{T}_{\mathrm{box}}(X) = \mathcal{T}_{\mathrm{box}}(Y)$, then
$X = Y$. -/
theorem hyperIntervalEmbedding_eq_of_isBox {n : ℕ}
    {X Y : NonemptyCompacts (Fin n → ℝ)} {a₁ b₁ a₂ b₂ : Fin n → ℝ}
    (hX : (X : Set (Fin n → ℝ)) = hyperBox a₁ b₁)
    (hY : (Y : Set (Fin n → ℝ)) = hyperBox a₂ b₂)
    (hT : hyperIntervalEmbedding X = hyperIntervalEmbedding Y) :
    X = Y := by
  rw [hyperIntervalEmbedding_eq_append_of_coe_eq_hyperBox hX,
    hyperIntervalEmbedding_eq_append_of_coe_eq_hyperBox hY] at hT
  have ha : a₁ = a₂ := by
    ext i
    have hi := congrFun hT (Fin.castAdd n i)
    rw [Fin.append_left, Fin.append_left] at hi
    exact hi
  have hb : b₁ = b₂ := by
    ext i
    have hi := congrFun hT (Fin.natAdd n i)
    rw [Fin.append_right, Fin.append_right] at hi
    exact hi
  apply SetLike.ext'
  rw [hX, hY, ha, hb]

/-! ### 2. Two-Dimensional Benchmark System `\eqref{eq:2Dexample}` (Lines 972–980) -/

/-- The 2D nonlinear discrete-time benchmark system `\eqref{eq:2Dexample}` (Section VI-B,
lines 973–980):
$f(x, u) = (x_1 + 0.1 x_2,\; x_2 + 0.1(x_1 + x_1^3 + x_2 + u))$. -/
noncomputable def benchmark2DStep (x : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![x 0 + (1 / 10 : ℝ) * x 1, x 1 + (1 / 10 : ℝ) * (x 0 + (x 0) ^ 3 + x 1 + u)]

/-- Unfolding lemma for `benchmark2DStep`. -/
theorem benchmark2DStep_def (x : Fin 2 → ℝ) (u : ℝ) :
    benchmark2DStep x u =
      ![x 0 + (1 / 10 : ℝ) * x 1, x 1 + (1 / 10 : ℝ) * (x 0 + (x 0) ^ 3 + x 1 + u)] := by
  rfl

/-- Coordinatewise evaluation of `benchmark2DStep`. -/
@[simp, grind =]
lemma benchmark2DStep_zero_coord (x : Fin 2 → ℝ) (u : ℝ) :
    benchmark2DStep x u 0 = x 0 + (1 / 10 : ℝ) * x 1 := by
  rfl

/-- Second coordinate of `benchmark2DStep`. -/
@[simp, grind =]
lemma benchmark2DStep_one_coord (x : Fin 2 → ℝ) (u : ℝ) :
    benchmark2DStep x u 1 = x 1 + (1 / 10 : ℝ) * (x 0 + (x 0) ^ 3 + x 1 + u) := by
  rfl

/-- The compact input constraint set $U = [-0.5, 0.5]$ for the 2D benchmark system
(Section VI-B, line 980). -/
noncomputable def benchmark2DInputSet : NonemptyCompacts ℝ where
  carrier := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  isCompact' := isCompact_Icc
  nonempty' := Set.nonempty_Icc.mpr (by norm_num)

/-- The underlying set of `benchmark2DInputSet` is `[-1 / 2, 1 / 2]`. -/
@[simp, grind =]
lemma coe_benchmark2DInputSet :
    (benchmark2DInputSet : Set ℝ) = Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  rfl

/-- The learning and estimation domain $\mathbb{X} = [-1, 1]^2$ for the 2D benchmark system
(Section VI-B, line 980). -/
def benchmark2DDomain : Set (Fin 2 → ℝ) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Unfolding lemma for `benchmark2DDomain`. -/
theorem benchmark2DDomain_def :
    benchmark2DDomain = {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization for `benchmark2DDomain`. -/
@[simp, grind =]
lemma mem_benchmark2DDomain_iff {x : Fin 2 → ℝ} :
    x ∈ benchmark2DDomain ↔ ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rfl

/-- The origin belongs to the 2D estimation domain $\mathbb{X} = [-1, 1]^2$. -/
theorem zero_mem_benchmark2DDomain : (0 : Fin 2 → ℝ) ∈ benchmark2DDomain := by
  rw [mem_benchmark2DDomain_iff]
  intro i
  simp

/-- The 2D benchmark dynamics `benchmark2DStep` is jointly continuous. -/
theorem continuous_benchmark2DStep : Continuous (Function.uncurry benchmark2DStep) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · change Continuous (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0 + (1 / 10 : ℝ) * p.1 1)
    fun_prop
  · change Continuous
      (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 1 + (1 / 10 : ℝ) * (p.1 0 + (p.1 0) ^ 3 + p.1 1 + p.2))
    fun_prop

/-- The origin is an equilibrium point of the 2D benchmark system under $u = 0$. -/
@[simp, grind =]
theorem benchmark2DStep_zero : benchmark2DStep 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The origin $\{0\}$ is a control invariant set (`Dynamics.IsControlInvariantSet`) inside
$\mathbb{X} = [-1, 1]^2$ for the 2D benchmark system. -/
theorem isControlInvariantSet_benchmark2D_origin :
    Dynamics.IsControlInvariantSet benchmark2DStep benchmark2DDomain
      (benchmark2DInputSet : Set ℝ) {0} := by
  refine ⟨Set.singleton_subset_iff.mpr zero_mem_benchmark2DDomain, fun x hx ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine ⟨0, ?_, ?_⟩
  · rw [coe_benchmark2DInputSet, Set.mem_Icc]
    norm_num
  · simp [benchmark2DStep_zero]

/-- The origin $\{0\}$ is a control invariant set in $\mathbb{R}^2$ for the 2D benchmark system. -/
theorem isControlInvariantSet_benchmark2D_origin_univ :
    Dynamics.IsControlInvariantSet benchmark2DStep Set.univ
      (benchmark2DInputSet : Set ℝ) {0} :=
  ⟨Set.subset_univ _, fun _ hx ↦ isControlInvariantSet_benchmark2D_origin.exists_step_mem hx⟩

private lemma benchmark2D_uncontrolled_quadrant_step {x : Fin 2 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    0 < benchmark2DStep x 0 0 ∧ (11 / 10 : ℝ) * x 1 ≤ benchmark2DStep x 0 1 := by
  rw [benchmark2DStep_zero_coord, benchmark2DStep_one_coord]
  have hx0_cube : 0 < x 0 ^ 3 := pow_pos hx0 3
  constructor <;> linarith

/-- **Uncontrolled instability (Section VI-B, line 940)**: The origin is not Lyapunov stable for
the uncontrolled 2D benchmark system $x_{k+1} = f(x_k, 0)$
(`¬ Dynamics.IsDiscreteLyapunovStableAtZero`). -/
theorem not_isDiscreteLyapunovStableAtZero_benchmark2D_uncontrolled :
    ¬ Dynamics.IsDiscreteLyapunovStableAtZero (fun x ↦ benchmark2DStep x 0) := by
  intro h_stab
  rw [Dynamics.isDiscreteLyapunovStableAtZero_iff] at h_stab
  rcases h_stab 1 zero_lt_one with ⟨δ, hδ, h_bound⟩
  let x₀ : Fin 2 → ℝ := fun _ ↦ δ / 2
  have hx₀_dist : dist x₀ 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ]
    intro i
    change ‖δ / 2‖ < δ
    rw [Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have h_traj : ∀ t : ℕ,
      0 < ((fun x ↦ benchmark2DStep x 0)^[t] x₀) 0 ∧
        (11 / 10 : ℝ) ^ t * (δ / 2) ≤ ((fun x ↦ benchmark2DStep x 0)^[t] x₀) 1 := by
    intro t
    induction t with
    | zero =>
      simpa [x₀] using half_pos hδ
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases benchmark2D_uncontrolled_quadrant_step ih.1
        (lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) m) (half_pos hδ)) ih.2) with ⟨h0, h1⟩
      refine ⟨h0, ?_⟩
      calc (11 / 10 : ℝ) ^ (m + 1) * (δ / 2)
        _ = (11 / 10 : ℝ) * ((11 / 10 : ℝ) ^ m * (δ / 2)) := by ring
        _ ≤ (11 / 10 : ℝ) * ((fun x ↦ benchmark2DStep x 0)^[m] x₀) 1 :=
            mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ ≤ (benchmark2DStep ((fun x ↦ benchmark2DStep x 0)^[m] x₀) 0) 1 := h1
  have h_pow_top : Filter.Tendsto (fun t : ℕ ↦ (11 / 10 : ℝ) ^ t * (δ / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (half_pos hδ)
  rcases (h_pow_top.eventually_ge_atTop 1).exists with ⟨t, ht⟩
  have h_lt : dist ((fun x ↦ benchmark2DStep x 0)^[t] x₀) 0 < 1 := h_bound x₀ hx₀_dist t
  rw [dist_zero_right] at h_lt
  have h_coord_le : ((fun x ↦ benchmark2DStep x 0)^[t] x₀) 1 ≤
      ‖(fun x ↦ benchmark2DStep x 0)^[t] x₀‖ := by
    have h1 := norm_le_pi_norm ((fun x ↦ benchmark2DStep x 0)^[t] x₀) 1
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  linarith [(h_traj t).2]

/-- Stabilizing linear feedback controller $u(x) = -2 x_0 - 3 x_1$ for the 2D benchmark system
`\eqref{eq:2Dexample}`. -/
def benchmark2DFeedback (x : Fin 2 → ℝ) : ℝ :=
  -2 * x 0 - 3 * x 1

/-- Unfolding lemma for `benchmark2DFeedback`. -/
theorem benchmark2DFeedback_def (x : Fin 2 → ℝ) :
    benchmark2DFeedback x = -2 * x 0 - 3 * x 1 := by
  rfl

private def quadLyap2D (x : Fin 2 → ℝ) : ℝ :=
  (x 0) ^ 2 + 2 * (x 0 + x 1) ^ 2

private lemma quadLyap2D_nonneg (x : Fin 2 → ℝ) : 0 ≤ quadLyap2D x := by
  dsimp [quadLyap2D]
  positivity

private lemma quadLyap2D_bounds (x : Fin 2 → ℝ) :
    ‖x‖ ^ 2 ≤ 2 * quadLyap2D x ∧ quadLyap2D x ≤ 9 * ‖x‖ ^ 2 := by
  constructor
  · have h_coord : ∀ i : Fin 2, ‖x i‖ ≤ √(2 * quadLyap2D x) := by
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      dsimp [quadLyap2D]
      fin_cases i <;> dsimp
      · nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
      · have h1 : (x 1) ^ 2 = ((x 0 + x 1) - x 0) ^ 2 := by ring
        rw [h1]
        nlinarith [sq_nonneg ((x 0 + x 1) + x 0), sq_nonneg (x 0 + x 1)]
    have h_le : ‖x‖ ≤ √(2 * quadLyap2D x) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr h_coord
    have h_sq := sq_le_sq' (by linarith [norm_nonneg x, Real.sqrt_nonneg (2 * quadLyap2D x)]) h_le
    rwa [Real.sq_sqrt (mul_nonneg zero_le_two (quadLyap2D_nonneg x))] at h_sq
  · have h0 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
    have h0_sq : (x 0) ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg x)]; exact h0)
    have h01_sq : (x 0 + x 1) ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
      have habs : |x 0 + x 1| ≤ 2 * ‖x‖ :=
        (abs_add_le (x 0) (x 1)).trans (by linarith)
      have hsq : (x 0 + x 1) ^ 2 ≤ (2 * ‖x‖) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
        exact habs)
      nlinarith
    dsimp [quadLyap2D]
    linarith

private lemma quadLyap2D_step_le {x : Fin 2 → ℝ} (hx0 : |x 0| ≤ 1 / 10) :
    quadLyap2D (benchmark2DStep x (benchmark2DFeedback x)) ≤ (576 / 625 : ℝ) * quadLyap2D x := by
  let w₀ := x 0
  let w₁ := x 0 + x 1
  have hx0_b : -(1 / 10 : ℝ) ≤ w₀ ∧ w₀ ≤ 1 / 10 := abs_le.mp hx0
  have hw₀_sq : w₀ ^ 2 ≤ 1 / 100 := by nlinarith
  have hw₀_four : w₀ ^ 4 ≤ 1 / 10000 := by nlinarith
  have hw₀_six : w₀ ^ 6 ≤ (1 / 10000 : ℝ) * w₀ ^ 2 := by
    have hdiff : 0 ≤ (1 / 10000 : ℝ) - w₀ ^ 4 := sub_nonneg.mpr hw₀_four
    nlinarith [sq_nonneg w₀]
  have hw'₀ : (benchmark2DStep x (benchmark2DFeedback x)) 0 =
      (9 / 10 : ℝ) * w₀ + (1 / 10 : ℝ) * w₁ := by
    dsimp [w₀, w₁]
    rw [benchmark2DStep_zero_coord]
    ring
  have hw'₁ : (benchmark2DStep x (benchmark2DFeedback x)) 0 +
      (benchmark2DStep x (benchmark2DFeedback x)) 1 =
      (9 / 10 : ℝ) * w₁ + (1 / 10 : ℝ) * w₀ ^ 3 := by
    dsimp [w₀, w₁]
    rw [benchmark2DStep_zero_coord, benchmark2DStep_one_coord, benchmark2DFeedback_def]
    ring
  dsimp [quadLyap2D]
  rw [hw'₁, hw'₀]
  have hs1 := sq_nonneg (w₀ - w₁)
  have hs2 := sq_nonneg (w₀ + w₁)
  have hs3 := sq_nonneg (10 * w₀ ^ 3 - w₁ / 10)
  have hs4 := sq_nonneg (10 * w₀ ^ 3 + w₁ / 10)
  nlinarith

/-- **Local stabilizability (Section VI-B, line 940)**: The 2D benchmark system
`\eqref{eq:2Dexample}` with target $\mathcal{A} = \{0\}$ and input constraint $U = [-1/2, 1/2]$
satisfies Assumption 1 (`IsLocallyLpStabilizable`) with radius $r = 1/50$, overshoot $M = 5$,
exponent $p = 1$, and exponential decay rate $\gamma = 24/25$. -/
theorem isLocallyLpStabilizable_benchmark2D :
    IsLocallyLpStabilizable benchmark2DStep (benchmark2DInputSet : Set ℝ) {0}
      (1 / 50) 5 1 (fun s k ↦ s * (24 / 25 : ℝ) ^ k) := by
  refine IsLocallyLpStabilizable.of_exponential (by norm_num) (by norm_num) zero_lt_one
    (by norm_num) (by norm_num) (fun x hx ↦ ?_)
  rw [Metric.infDist_singleton, dist_zero_right] at hx
  let π : ℕ → ℝ := Dynamics.feedbackControlSeq benchmark2DStep benchmark2DFeedback x
  let xseq : ℕ → (Fin 2 → ℝ) := fun k ↦ (fun z ↦ benchmark2DStep z (benchmark2DFeedback z))^[k] x
  have hQ₀ : quadLyap2D x ≤ 9 * (1 / 50 : ℝ) ^ 2 := by
    have hnorm_sq : ‖x‖ ^ 2 ≤ (1 / 50 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg x)] using hx)
    linarith [(quadLyap2D_bounds x).2]
  have h_inv : ∀ k : ℕ, quadLyap2D (xseq k) ≤ (576 / 625 : ℝ) ^ k * quadLyap2D x := by
    intro k
    induction k with
    | zero =>
      simp [xseq]
    | succ m ih =>
      have hm_le : quadLyap2D (xseq m) ≤ 9 / 2500 := by
        have hpow : (576 / 625 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [quadLyap2D_nonneg x]
      have hx0_sq : (xseq m 0) ^ 2 ≤ 1 / 100 := by
        dsimp [quadLyap2D] at hm_le
        nlinarith [sq_nonneg (xseq m 0 + xseq m 1)]
      have hx0_abs : |xseq m 0| ≤ 1 / 10 :=
        abs_le_of_sq_le_sq (by linarith) (by norm_num)
      have hstep := quadLyap2D_step_le hx0_abs
      have hxseq_succ : xseq (m + 1) = benchmark2DStep (xseq m) (benchmark2DFeedback (xseq m)) :=
        Function.iterate_succ_apply' (fun z ↦ benchmark2DStep z (benchmark2DFeedback z)) m x
      rw [hxseq_succ]
      calc quadLyap2D (benchmark2DStep (xseq m) (benchmark2DFeedback (xseq m)))
        _ ≤ (576 / 625 : ℝ) * quadLyap2D (xseq m) := hstep
        _ ≤ (576 / 625 : ℝ) * ((576 / 625 : ℝ) ^ m * quadLyap2D x) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (576 / 625 : ℝ) ^ (m + 1) * quadLyap2D x := by ring
  refine ⟨π, mem_admissibleSignals_iff.mpr (fun k ↦ ?_), fun k ↦ ?_⟩
  · have hk_le : quadLyap2D (xseq k) ≤ 9 / 2500 := by
      have hpow : (576 / 625 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [h_inv k, quadLyap2D_nonneg x]
    have hx0_sq : (xseq k 0) ^ 2 ≤ 9 / 2500 := by
      dsimp [quadLyap2D] at hk_le
      nlinarith [sq_nonneg (xseq k 0 + xseq k 1)]
    have hx1_sq : (xseq k 1) ^ 2 ≤ 18 / 2500 := by
      have h_b := (quadLyap2D_bounds (xseq k)).1
      have h1 : |xseq k 1| ≤ ‖xseq k‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (xseq k) 1
      have h1_sq : (xseq k 1) ^ 2 ≤ ‖xseq k‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h1)
      linarith
    have hx0_b := abs_le_of_sq_le_sq' (by linarith : (xseq k 0) ^ 2 ≤ (3 / 50 : ℝ) ^ 2)
      (by norm_num)
    have hx1_b := abs_le_of_sq_le_sq' (by linarith : (xseq k 1) ^ 2 ≤ (1 / 10 : ℝ) ^ 2)
      (by norm_num)
    change benchmark2DFeedback (xseq k) ∈ (benchmark2DInputSet : Set ℝ)
    rw [coe_benchmark2DInputSet, Set.mem_Icc, benchmark2DFeedback_def]
    constructor <;> linarith
  · have h_roll : Dynamics.autonomousRollout benchmark2DStep x π k = xseq k :=
      Dynamics.autonomousRollout_feedbackControlSeq benchmark2DStep benchmark2DFeedback x k
    rw [h_roll]
    simp only [Metric.infDist_singleton, dist_zero_right]
    have h_sq_chain : ‖xseq k‖ ^ 2 ≤ (5 * (‖x‖ * (24 / 25 : ℝ) ^ k)) ^ 2 := by
      calc ‖xseq k‖ ^ 2
        _ ≤ 2 * quadLyap2D (xseq k) := (quadLyap2D_bounds (xseq k)).1
        _ ≤ 2 * ((576 / 625 : ℝ) ^ k * quadLyap2D x) :=
            mul_le_mul_of_nonneg_left (h_inv k) zero_le_two
        _ ≤ 2 * ((576 / 625 : ℝ) ^ k * (9 * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (quadLyap2D_bounds x).2 (by positivity)) zero_le_two
        _ = 18 * ((24 / 25 : ℝ) ^ k) ^ 2 * ‖x‖ ^ 2 := by
            have hpow : (576 / 625 : ℝ) ^ k = ((24 / 25 : ℝ) ^ k) ^ 2 := by
              rw [← pow_mul, mul_comm k 2, pow_mul]
              norm_num
            rw [hpow]
            ring
        _ ≤ 25 * ((24 / 25 : ℝ) ^ k) ^ 2 * ‖x‖ ^ 2 := by nlinarith
        _ = (5 * (‖x‖ * (24 / 25 : ℝ) ^ k)) ^ 2 := by ring
    rw [← abs_of_nonneg (norm_nonneg (xseq k))]
    exact abs_le_of_sq_le_sq h_sq_chain (by positivity)

/-- For the 2D benchmark system, the one-step reachable set $F(\{x\})$ from any singleton $\{x\}$ is
the axis-aligned box `hyperBox (benchmark2DStep x (-1 / 2)) (benchmark2DStep x (1 / 2))`
(Section VI, line 940). -/
theorem coe_setStepMap_benchmark2D_singleton (x : Fin 2 → ℝ) :
    (setStepMap benchmark2DStep continuous_benchmark2DStep benchmark2DInputSet {x} :
      Set (Fin 2 → ℝ)) =
      hyperBox (benchmark2DStep x (-1 / 2)) (benchmark2DStep x (1 / 2)) := by
  ext y
  change y ∈ setStepMap benchmark2DStep continuous_benchmark2DStep benchmark2DInputSet {x} ↔ _
  rw [mem_setStepMap_singleton_iff, mem_hyperBox_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨u, hu, rfl⟩
    change u ∈ (benchmark2DInputSet : Set ℝ) at hu
    rw [coe_benchmark2DInputSet, Set.mem_Icc] at hu
    simp only [benchmark2DStep_zero_coord, benchmark2DStep_one_coord]
    refine ⟨⟨le_rfl, le_rfl⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · rintro ⟨⟨hy0_ge, hy0_le⟩, ⟨hy1_ge, hy1_le⟩⟩
    simp only [benchmark2DStep_zero_coord, benchmark2DStep_one_coord]
      at hy0_ge hy0_le hy1_ge hy1_le
    have hy0 : y 0 = x 0 + (1 / 10 : ℝ) * x 1 := le_antisymm hy0_le hy0_ge
    refine ⟨10 * (y 1 - x 1) - x 0 - (x 0) ^ 3 - x 1, ?_, ?_⟩
    · change _ ∈ (benchmark2DInputSet : Set ℝ)
      rw [coe_benchmark2DInputSet, Set.mem_Icc]
      constructor <;> linarith
    · ext i
      fin_cases i
      · simp [benchmark2DStep_zero_coord, hy0]
      · simp only [Fin.mk_one, benchmark2DStep_one_coord]
        ring

/-- The 2D benchmark system `\eqref{eq:2Dexample}` satisfies Assumption 2
(`IsInjectiveSetEmbedding`) under the hyper-interval embedding `hyperIntervalEmbedding`
(Section VI, line 940). -/
theorem isInjectiveSetEmbedding_benchmark2D :
    IsInjectiveSetEmbedding benchmark2DStep continuous_benchmark2DStep
      benchmark2DInputSet hyperIntervalEmbedding := by
  have h_box : ∀ X ∈ setEmbeddingDomain benchmark2DStep continuous_benchmark2DStep
      benchmark2DInputSet, ∃ a b : Fin 2 → ℝ, (X : Set (Fin 2 → ℝ)) = hyperBox a b := by
    intro X hX
    rw [setEmbeddingDomain_def] at hX
    rcases hX with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨x, x, singleton_eq_hyperBox x⟩
    · exact ⟨benchmark2DStep x (-1 / 2), benchmark2DStep x (1 / 2),
        coe_setStepMap_benchmark2D_singleton x⟩
  rw [isInjectiveSetEmbedding_iff]
  intro X hX Y hY hT
  rcases h_box X hX with ⟨a₁, b₁, hX_box⟩
  rcases h_box Y hY with ⟨a₂, b₂, hY_box⟩
  exact hyperIntervalEmbedding_eq_of_isBox hX_box hY_box hT

/-! ### 3. Three-Dimensional Benchmark System `\eqref{eq:3Dexample}` (Lines 982–991) -/

/-- The 3D nonlinear discrete-time benchmark system `\eqref{eq:3Dexample}` (Section VI-B,
lines 983–991):
$f(x, u) = (x_1 + 0.1 x_2,\; x_2 + 0.1 x_3,\; x_3 + 0.1(x_1 + x_1^3 - x_2 + u))$. -/
noncomputable def benchmark3DStep (x : Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  ![x 0 + (1 / 10 : ℝ) * x 1,
    x 1 + (1 / 10 : ℝ) * x 2,
    x 2 + (1 / 10 : ℝ) * (x 0 + (x 0) ^ 3 - x 1 + u)]

/-- Unfolding lemma for `benchmark3DStep`. -/
theorem benchmark3DStep_def (x : Fin 3 → ℝ) (u : ℝ) :
    benchmark3DStep x u =
      ![x 0 + (1 / 10 : ℝ) * x 1,
        x 1 + (1 / 10 : ℝ) * x 2,
        x 2 + (1 / 10 : ℝ) * (x 0 + (x 0) ^ 3 - x 1 + u)] := by
  rfl

/-- First coordinate of `benchmark3DStep`. -/
@[simp, grind =]
lemma benchmark3DStep_zero_coord (x : Fin 3 → ℝ) (u : ℝ) :
    benchmark3DStep x u 0 = x 0 + (1 / 10 : ℝ) * x 1 := by
  rfl

/-- Second coordinate of `benchmark3DStep`. -/
@[simp, grind =]
lemma benchmark3DStep_one_coord (x : Fin 3 → ℝ) (u : ℝ) :
    benchmark3DStep x u 1 = x 1 + (1 / 10 : ℝ) * x 2 := by
  rfl

/-- Third coordinate of `benchmark3DStep`. -/
@[simp, grind =]
lemma benchmark3DStep_two_coord (x : Fin 3 → ℝ) (u : ℝ) :
    benchmark3DStep x u 2 = x 2 + (1 / 10 : ℝ) * (x 0 + (x 0) ^ 3 - x 1 + u) := by
  rfl

/-- The compact input constraint set $U = [-1, 1]$ for the 3D benchmark system
(Section VI-B, line 991). -/
def benchmark3DInputSet : NonemptyCompacts ℝ where
  carrier := Set.Icc (-1 : ℝ) 1
  isCompact' := isCompact_Icc
  nonempty' := Set.nonempty_Icc.mpr (by norm_num)

/-- The underlying set of `benchmark3DInputSet` is `[-1, 1]`. -/
@[simp, grind =]
lemma coe_benchmark3DInputSet :
    (benchmark3DInputSet : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by
  rfl

/-- The learning and estimation domain $\mathbb{X} = [-1, 1]^3$ for the 3D benchmark system
(Section VI-B, line 991). -/
def benchmark3DDomain : Set (Fin 3 → ℝ) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Unfolding lemma for `benchmark3DDomain`. -/
theorem benchmark3DDomain_def :
    benchmark3DDomain = {x : Fin 3 → ℝ | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization for `benchmark3DDomain`. -/
@[simp, grind =]
lemma mem_benchmark3DDomain_iff {x : Fin 3 → ℝ} :
    x ∈ benchmark3DDomain ↔ ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rfl

/-- The origin belongs to the 3D estimation domain $\mathbb{X} = [-1, 1]^3$. -/
theorem zero_mem_benchmark3DDomain : (0 : Fin 3 → ℝ) ∈ benchmark3DDomain := by
  rw [mem_benchmark3DDomain_iff]
  intro i
  simp

/-- The 3D benchmark dynamics `benchmark3DStep` is jointly continuous. -/
theorem continuous_benchmark3DStep : Continuous (Function.uncurry benchmark3DStep) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · change Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0 + (1 / 10 : ℝ) * p.1 1)
    fun_prop
  · change Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 1 + (1 / 10 : ℝ) * p.1 2)
    fun_prop
  · change Continuous
      (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 2 + (1 / 10 : ℝ) * (p.1 0 + (p.1 0) ^ 3 - p.1 1 + p.2))
    fun_prop

/-- The origin is an equilibrium point of the 3D benchmark system under $u = 0$. -/
@[simp, grind =]
theorem benchmark3DStep_zero : benchmark3DStep 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The origin $\{0\}$ is a control invariant set (`Dynamics.IsControlInvariantSet`) inside
$\mathbb{X} = [-1, 1]^3$ for the 3D benchmark system. -/
theorem isControlInvariantSet_benchmark3D_origin :
    Dynamics.IsControlInvariantSet benchmark3DStep benchmark3DDomain
      (benchmark3DInputSet : Set ℝ) {0} := by
  refine ⟨Set.singleton_subset_iff.mpr zero_mem_benchmark3DDomain, fun x hx ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine ⟨0, ?_, ?_⟩
  · rw [coe_benchmark3DInputSet, Set.mem_Icc]
    norm_num
  · simp [benchmark3DStep_zero]

/-- The origin $\{0\}$ is a control invariant set in $\mathbb{R}^3$ for the 3D benchmark system. -/
theorem isControlInvariantSet_benchmark3D_origin_univ :
    Dynamics.IsControlInvariantSet benchmark3DStep Set.univ
      (benchmark3DInputSet : Set ℝ) {0} :=
  ⟨Set.subset_univ _, fun _ hx ↦ isControlInvariantSet_benchmark3D_origin.exists_step_mem hx⟩

private def inUnstableCone3D (x : Fin 3 → ℝ) : Prop :=
  0 < x 0 ∧ x 0 ≤ 1 / 20 ∧
    (x 1 - 2 / 3 * x 0) ^ 2 + (x 2 - 4 / 9 * x 0) ^ 2 ≤ (1 / 25 : ℝ) * x 0 ^ 2

private lemma benchmark3D_uncontrolled_cone_step {x : Fin 3 → ℝ}
    (hx : inUnstableCone3D x) (hnext : benchmark3DStep x 0 0 ≤ 1 / 20) :
    inUnstableCone3D (benchmark3DStep x 0) ∧
      (157 / 150 : ℝ) * x 0 ≤ benchmark3DStep x 0 0 := by
  rcases hx with ⟨hx0_pos, hx0_le, hcone⟩
  let u₁ := x 1 - 2 / 3 * x 0
  let u₂ := x 2 - 4 / 9 * x 0
  have hu₁_sq : u₁ ^ 2 ≤ ((1 / 5 : ℝ) * x 0) ^ 2 := by
    dsimp [u₁]
    nlinarith [sq_nonneg u₂]
  have hu₂_sq : u₂ ^ 2 ≤ ((1 / 5 : ℝ) * x 0) ^ 2 := by
    dsimp [u₂]
    nlinarith [sq_nonneg u₁]
  have hu₁_b : -(1 / 5 : ℝ) * x 0 ≤ u₁ ∧ u₁ ≤ (1 / 5 : ℝ) * x 0 := by
    simpa [neg_mul] using abs_le_of_sq_le_sq' hu₁_sq (by linarith)
  have hu₂_b : -(1 / 5 : ℝ) * x 0 ≤ u₂ ∧ u₂ ≤ (1 / 5 : ℝ) * x 0 := by
    simpa [neg_mul] using abs_le_of_sq_le_sq' hu₂_sq (by linarith)
  have hx'0_eq : benchmark3DStep x 0 0 = (16 / 15 : ℝ) * x 0 + (1 / 10 : ℝ) * u₁ := by
    dsimp [u₁]
    rw [benchmark3DStep_zero_coord]
    ring
  have hx'0_ge : (157 / 150 : ℝ) * x 0 ≤ benchmark3DStep x 0 0 := by
    linarith
  have hx'0_pos : 0 < benchmark3DStep x 0 0 := lt_of_lt_of_le (by linarith) hx'0_ge
  let u'₁ := benchmark3DStep x 0 1 - 2 / 3 * benchmark3DStep x 0 0
  let w := -(13 / 90 : ℝ) * u₁ + u₂
  let e := (1 / 270 : ℝ) * x 0 + (1 / 10 : ℝ) * x 0 ^ 3
  have hu'₁_eq : u'₁ = (14 / 15 : ℝ) * u₁ + (1 / 10 : ℝ) * u₂ := by
    dsimp [u'₁, u₁, u₂]
    rw [benchmark3DStep_zero_coord, benchmark3DStep_one_coord]
    ring
  have hu'₂_eq : benchmark3DStep x 0 2 - 4 / 9 * benchmark3DStep x 0 0 = w + e := by
    dsimp [w, e, u₁, u₂]
    rw [benchmark3DStep_zero_coord, benchmark3DStep_two_coord]
    ring
  have hw_quad : u'₁ ^ 2 + w ^ 2 ≤ (1032 / 1000 : ℝ) * (u₁ ^ 2 + u₂ ^ 2) := by
    have hid :
        (1032 / 1000 : ℝ) * (u₁ ^ 2 + u₂ ^ 2) - (u'₁ ^ 2 + w ^ 2) =
          (23 / 4500 : ℝ) * (5 * u₁ + 2 * u₂) ^ 2 +
            (496 / 40500 : ℝ) * u₁ ^ 2 + (14 / 9000 : ℝ) * u₂ ^ 2 := by
      rw [hu'₁_eq]
      dsimp [w]
      ring
    have hnonneg : 0 ≤ (1032 / 1000 : ℝ) * (u₁ ^ 2 + u₂ ^ 2) - (u'₁ ^ 2 + w ^ 2) := by
      rw [hid]
      positivity
    linarith
  have hx0_sq_le : x 0 ^ 2 ≤ 1 / 400 := by nlinarith
  have he_nonneg : 0 ≤ e := by
    dsimp [e]
    positivity
  have he_le : e ≤ (4 / 1000 : ℝ) * x 0 := by
    have hx0_cube : x 0 ^ 3 ≤ (1 / 400 : ℝ) * x 0 := by nlinarith
    dsimp [e]
    linarith
  have hw_abs : -(1 / 4 : ℝ) * x 0 ≤ w ∧ w ≤ (1 / 4 : ℝ) * x 0 := by
    dsimp [w]
    constructor <;> linarith
  have hwe_bound : 2 * w * e + e ^ 2 ≤ (2016 / 1000000 : ℝ) * x 0 ^ 2 := by
    have hwe₁ : 2 * w * e ≤ (2 / 1000 : ℝ) * x 0 ^ 2 := by
      have h1 : 0 ≤ ((1 / 4 : ℝ) * x 0 - w) * e := mul_nonneg (by linarith) he_nonneg
      have h2 : 0 ≤ (1 / 4 : ℝ) * x 0 * ((4 / 1000 : ℝ) * x 0 - e) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have he_sq : e ^ 2 ≤ (16 / 1000000 : ℝ) * x 0 ^ 2 := by
      nlinarith
    linarith
  let y0 := benchmark3DStep x 0 0
  have hx'0_ge_y0 : (157 / 150 : ℝ) * x 0 ≤ y0 := hx'0_ge
  have hx0_sq_y0 : x 0 ^ 2 ≤ (22500 / 24649 : ℝ) * y0 ^ 2 := by
    have hsq : ((157 / 150 : ℝ) * x 0) ^ 2 ≤ y0 ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg hx'0_pos.le]
        exact hx'0_ge_y0)
    linarith
  have hcone_next :
      (benchmark3DStep x 0 1 - 2 / 3 * benchmark3DStep x 0 0) ^ 2 +
        (benchmark3DStep x 0 2 - 4 / 9 * benchmark3DStep x 0 0) ^ 2 ≤
        (1 / 25 : ℝ) * benchmark3DStep x 0 0 ^ 2 := by
    change u'₁ ^ 2 + (benchmark3DStep x 0 2 - 4 / 9 * benchmark3DStep x 0 0) ^ 2 ≤
      (1 / 25 : ℝ) * y0 ^ 2
    rw [hu'₂_eq]
    have hwe_id : u'₁ ^ 2 + (w + e) ^ 2 = (u'₁ ^ 2 + w ^ 2) + (2 * w * e + e ^ 2) := by ring
    have hu12_le : u₁ ^ 2 + u₂ ^ 2 ≤ (1 / 25 : ℝ) * x 0 ^ 2 := hcone
    have hstep1 : u'₁ ^ 2 + (w + e) ^ 2 ≤ (43296 / 1000000 : ℝ) * x 0 ^ 2 := by
      rw [hwe_id]
      linarith
    have hstep2 : (43296 / 1000000 : ℝ) * x 0 ^ 2 ≤ (1 / 25 : ℝ) * y0 ^ 2 := by
      have hy0_sq_nonneg : 0 ≤ y0 ^ 2 := sq_nonneg y0
      linarith [hx0_sq_y0, hy0_sq_nonneg]
    exact hstep1.trans hstep2
  exact ⟨⟨hx'0_pos, hnext, hcone_next⟩, hx'0_ge⟩

/-- **Uncontrolled instability (Section VI-B, line 940)**: The origin is not Lyapunov stable for
the uncontrolled 3D benchmark system $x_{k+1} = f(x_k, 0)$
(`¬ Dynamics.IsDiscreteLyapunovStableAtZero`). -/
theorem not_isDiscreteLyapunovStableAtZero_benchmark3D_uncontrolled :
    ¬ Dynamics.IsDiscreteLyapunovStableAtZero (fun x ↦ benchmark3DStep x 0) := by
  intro h_stab
  rw [Dynamics.isDiscreteLyapunovStableAtZero_iff] at h_stab
  rcases h_stab (1 / 20) (by norm_num) with ⟨δ, hδ, h_bound⟩
  let c : ℝ := min (δ / 2) (1 / 20)
  have hc_pos : 0 < c := lt_min (half_pos hδ) (by norm_num)
  have hc_lt : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hc_le : c ≤ 1 / 20 := min_le_right _ _
  let x₀ : Fin 3 → ℝ := ![c, (2 / 3 : ℝ) * c, (4 / 9 : ℝ) * c]
  have hx₀_dist : dist x₀ 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ]
    intro i
    fin_cases i
    · change ‖c‖ < δ
      rw [Real.norm_eq_abs, abs_of_pos hc_pos]
      exact hc_lt
    · change ‖(2 / 3 : ℝ) * c‖ < δ
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · change ‖(4 / 9 : ℝ) * c‖ < δ
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
  have hx₀_cone : inUnstableCone3D x₀ := by
    refine ⟨hc_pos, hc_le, ?_⟩
    have hx₀_0 : x₀ 0 = c := rfl
    have hx₀_1 : x₀ 1 = (2 / 3 : ℝ) * c := rfl
    have hx₀_2 : x₀ 2 = (4 / 9 : ℝ) * c := rfl
    have hzero : ((2 / 3 : ℝ) * c - 2 / 3 * c) ^ 2 + ((4 / 9 : ℝ) * c - 4 / 9 * c) ^ 2 = 0 := by
      ring
    rw [hx₀_0, hx₀_1, hx₀_2, hzero]
    positivity
  have h_traj : ∀ t : ℕ,
      inUnstableCone3D ((fun x ↦ benchmark3DStep x 0)^[t] x₀) ∧
        (157 / 150 : ℝ) ^ t * c ≤ ((fun x ↦ benchmark3DStep x 0)^[t] x₀) 0 := by
    intro t
    induction t with
    | zero =>
      simpa [x₀] using hx₀_cone
    | succ m ih =>
      have h_dist_succ := h_bound x₀ hx₀_dist (m + 1)
      rw [dist_zero_right] at h_dist_succ
      have h0_lt : ((fun x ↦ benchmark3DStep x 0)^[m + 1] x₀) 0 < 1 / 20 := by
        have h_pi := norm_le_pi_norm ((fun x ↦ benchmark3DStep x 0)^[m + 1] x₀) 0
        rw [Real.norm_eq_abs] at h_pi
        exact ((le_abs_self _).trans h_pi).trans_lt h_dist_succ
      rw [Function.iterate_succ_apply'] at h0_lt ⊢
      rcases benchmark3D_uncontrolled_cone_step ih.1 h0_lt.le with ⟨hcone_s, hgrowth⟩
      refine ⟨hcone_s, ?_⟩
      calc (157 / 150 : ℝ) ^ (m + 1) * c
        _ = (157 / 150 : ℝ) * ((157 / 150 : ℝ) ^ m * c) := by ring
        _ ≤ (157 / 150 : ℝ) * ((fun x ↦ benchmark3DStep x 0)^[m] x₀) 0 :=
            mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ ≤ (benchmark3DStep ((fun x ↦ benchmark3DStep x 0)^[m] x₀) 0) 0 := hgrowth
  have h_pow_top : Filter.Tendsto (fun t : ℕ ↦ (157 / 150 : ℝ) ^ t * c)
      Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hc_pos
  rcases (h_pow_top.eventually_ge_atTop (1 / 20)).exists with ⟨t, ht⟩
  have h_lt := h_bound x₀ hx₀_dist t
  rw [dist_zero_right] at h_lt
  have h0_le : ((fun x ↦ benchmark3DStep x 0)^[t] x₀) 0 ≤
      ‖(fun x ↦ benchmark3DStep x 0)^[t] x₀‖ := by
    have h_pi := norm_le_pi_norm ((fun x ↦ benchmark3DStep x 0)^[t] x₀) 0
    rw [Real.norm_eq_abs] at h_pi
    exact (le_abs_self _).trans h_pi
  linarith [(h_traj t).2]

/-- Stabilizing linear feedback controller $u(x) = -2 x_0 - 2 x_1 - 3 x_2$ for the 3D benchmark
system `\eqref{eq:3Dexample}`. -/
def benchmark3DFeedback (x : Fin 3 → ℝ) : ℝ :=
  -2 * x 0 - 2 * x 1 - 3 * x 2

/-- Unfolding lemma for `benchmark3DFeedback`. -/
theorem benchmark3DFeedback_def (x : Fin 3 → ℝ) :
    benchmark3DFeedback x = -2 * x 0 - 2 * x 1 - 3 * x 2 := by
  rfl

private def quadLyap3D (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 2 + 2 * (x 0 + x 1) ^ 2 + 4 * (x 0 + 2 * x 1 + x 2) ^ 2

private lemma quadLyap3D_nonneg (x : Fin 3 → ℝ) : 0 ≤ quadLyap3D x := by
  dsimp [quadLyap3D]
  positivity

private lemma quadLyap3D_bounds (x : Fin 3 → ℝ) :
    ‖x‖ ^ 2 ≤ 6 * quadLyap3D x ∧ quadLyap3D x ≤ 73 * ‖x‖ ^ 2 := by
  constructor
  · have h_coord : ∀ i : Fin 3, ‖x i‖ ≤ √(6 * quadLyap3D x) := by
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      dsimp [quadLyap3D]
      fin_cases i <;> dsimp
      · nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + 2 * x 1 + x 2)]
      · have h1 : (x 1) ^ 2 = ((x 0 + x 1) - x 0) ^ 2 := by ring
        rw [h1]
        nlinarith [sq_nonneg ((x 0 + x 1) + x 0), sq_nonneg (x 0 + x 1),
          sq_nonneg (x 0 + 2 * x 1 + x 2)]
      · let w₀ := x 0
        let w₁ := x 0 + x 1
        let w₂ := x 0 + 2 * x 1 + x 2
        have hx2 : x 2 = w₂ - 2 * w₁ + w₀ := by
          dsimp [w₀, w₁, w₂]
          ring
        change (x 2) ^ 2 ≤ 6 * (w₀ ^ 2 + 2 * w₁ ^ 2 + 4 * w₂ ^ 2)
        rw [hx2]
        nlinarith [sq_nonneg (w₂ + 2 * w₁), sq_nonneg (w₂ - w₀), sq_nonneg (2 * w₁ + w₀)]
    have h_le : ‖x‖ ≤ √(6 * quadLyap3D x) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr h_coord
    have h_sq := sq_le_sq' (by linarith [norm_nonneg x, Real.sqrt_nonneg (6 * quadLyap3D x)]) h_le
    rwa [Real.sq_sqrt (mul_nonneg (by norm_num) (quadLyap3D_nonneg x))] at h_sq
  · have h0 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
    have h2 : |x 2| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x 2
    have h0_sq : (x 0) ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg x)]; exact h0)
    have h01_sq : (x 0 + x 1) ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
      have habs : |x 0 + x 1| ≤ 2 * ‖x‖ := (abs_add_le (x 0) (x 1)).trans (by linarith)
      have hsq : (x 0 + x 1) ^ 2 ≤ (2 * ‖x‖) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
        exact habs)
      nlinarith
    have h012_sq : (x 0 + 2 * x 1 + x 2) ^ 2 ≤ 16 * ‖x‖ ^ 2 := by
      have habs : |x 0 + 2 * x 1 + x 2| ≤ 4 * ‖x‖ := by
        have h21 : |2 * x 1| = 2 * |x 1| := by rw [abs_mul]; norm_num
        linarith [abs_add_le (x 0 + 2 * x 1) (x 2), abs_add_le (x 0) (2 * x 1)]
      have hsq : (x 0 + 2 * x 1 + x 2) ^ 2 ≤ (4 * ‖x‖) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg x))]
        exact habs)
      nlinarith
    dsimp [quadLyap3D]
    linarith

private lemma quadLyap3D_step_le {x : Fin 3 → ℝ} (hx0 : |x 0| ≤ 1 / 10) :
    quadLyap3D (benchmark3DStep x (benchmark3DFeedback x)) ≤ (576 / 625 : ℝ) * quadLyap3D x := by
  let w₀ := x 0
  let w₁ := x 0 + x 1
  let w₂ := x 0 + 2 * x 1 + x 2
  have hx0_b : -(1 / 10 : ℝ) ≤ w₀ ∧ w₀ ≤ 1 / 10 := abs_le.mp hx0
  have hw₀_sq : w₀ ^ 2 ≤ 1 / 100 := by nlinarith
  have hw₀_four : w₀ ^ 4 ≤ 1 / 10000 := by nlinarith
  have hw₀_six : w₀ ^ 6 ≤ (1 / 10000 : ℝ) * w₀ ^ 2 := by
    have hdiff : 0 ≤ (1 / 10000 : ℝ) - w₀ ^ 4 := sub_nonneg.mpr hw₀_four
    nlinarith [sq_nonneg w₀]
  have hw'₀ : (benchmark3DStep x (benchmark3DFeedback x)) 0 =
      (9 / 10 : ℝ) * w₀ + (1 / 10 : ℝ) * w₁ := by
    dsimp [w₀, w₁]
    rw [benchmark3DStep_zero_coord]
    ring
  have hw'₁ : (benchmark3DStep x (benchmark3DFeedback x)) 0 +
      (benchmark3DStep x (benchmark3DFeedback x)) 1 =
      (9 / 10 : ℝ) * w₁ + (1 / 10 : ℝ) * w₂ := by
    dsimp [w₁, w₂]
    rw [benchmark3DStep_zero_coord, benchmark3DStep_one_coord]
    ring
  have hw'₂ : (benchmark3DStep x (benchmark3DFeedback x)) 0 +
      2 * (benchmark3DStep x (benchmark3DFeedback x)) 1 +
      (benchmark3DStep x (benchmark3DFeedback x)) 2 =
      (9 / 10 : ℝ) * w₂ + (1 / 10 : ℝ) * w₀ ^ 3 := by
    dsimp [w₀, w₂]
    rw [benchmark3DStep_zero_coord, benchmark3DStep_one_coord, benchmark3DStep_two_coord,
      benchmark3DFeedback_def]
    ring
  dsimp [quadLyap3D]
  rw [hw'₂, hw'₁, hw'₀]
  have hs1 := sq_nonneg (w₀ - w₁)
  have hs2 := sq_nonneg (w₀ + w₁)
  have hs3 := sq_nonneg (w₁ - 2 * w₂)
  have hs4 := sq_nonneg (w₁ + 2 * w₂)
  have hs5 := sq_nonneg (10 * w₀ ^ 3 - w₂ / 5)
  have hs6 := sq_nonneg (10 * w₀ ^ 3 + w₂ / 5)
  nlinarith

/-- **Local stabilizability (Section VI-B, line 940)**: The 3D benchmark system
`\eqref{eq:3Dexample}` with target $\mathcal{A} = \{0\}$ and input constraint $U = [-1, 1]$
satisfies Assumption 1 (`IsLocallyLpStabilizable`) with radius $r = 1/250$, overshoot $M = 21$,
exponent $p = 1$, and exponential decay rate $\gamma = 24/25$. -/
theorem isLocallyLpStabilizable_benchmark3D :
    IsLocallyLpStabilizable benchmark3DStep (benchmark3DInputSet : Set ℝ) {0}
      (1 / 250) 21 1 (fun s k ↦ s * (24 / 25 : ℝ) ^ k) := by
  refine IsLocallyLpStabilizable.of_exponential (by norm_num) (by norm_num) zero_lt_one
    (by norm_num) (by norm_num) (fun x hx ↦ ?_)
  rw [Metric.infDist_singleton, dist_zero_right] at hx
  let π : ℕ → ℝ := Dynamics.feedbackControlSeq benchmark3DStep benchmark3DFeedback x
  let xseq : ℕ → (Fin 3 → ℝ) := fun k ↦ (fun z ↦ benchmark3DStep z (benchmark3DFeedback z))^[k] x
  have hQ₀ : quadLyap3D x ≤ 73 * (1 / 250 : ℝ) ^ 2 := by
    have hnorm_sq : ‖x‖ ^ 2 ≤ (1 / 250 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg x)] using hx)
    linarith [(quadLyap3D_bounds x).2]
  have h_inv : ∀ k : ℕ, quadLyap3D (xseq k) ≤ (576 / 625 : ℝ) ^ k * quadLyap3D x := by
    intro k
    induction k with
    | zero =>
      simp [xseq]
    | succ m ih =>
      have hm_le : quadLyap3D (xseq m) ≤ 73 / 62500 := by
        have hpow : (576 / 625 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [quadLyap3D_nonneg x]
      have hx0_sq : (xseq m 0) ^ 2 ≤ 1 / 100 := by
        dsimp [quadLyap3D] at hm_le
        nlinarith [sq_nonneg (xseq m 0 + xseq m 1), sq_nonneg (xseq m 0 + 2 * xseq m 1 + xseq m 2)]
      have hx0_abs : |xseq m 0| ≤ 1 / 10 :=
        abs_le_of_sq_le_sq (by linarith) (by norm_num)
      have hstep := quadLyap3D_step_le hx0_abs
      have hxseq_succ : xseq (m + 1) = benchmark3DStep (xseq m) (benchmark3DFeedback (xseq m)) :=
        Function.iterate_succ_apply' (fun z ↦ benchmark3DStep z (benchmark3DFeedback z)) m x
      rw [hxseq_succ]
      calc quadLyap3D (benchmark3DStep (xseq m) (benchmark3DFeedback (xseq m)))
        _ ≤ (576 / 625 : ℝ) * quadLyap3D (xseq m) := hstep
        _ ≤ (576 / 625 : ℝ) * ((576 / 625 : ℝ) ^ m * quadLyap3D x) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (576 / 625 : ℝ) ^ (m + 1) * quadLyap3D x := by ring
  refine ⟨π, mem_admissibleSignals_iff.mpr (fun k ↦ ?_), fun k ↦ ?_⟩
  · have hk_le : quadLyap3D (xseq k) ≤ 73 / 62500 := by
      have hpow : (576 / 625 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [h_inv k, quadLyap3D_nonneg x]
    have hnorm_sq : ‖xseq k‖ ^ 2 ≤ 441 / 62500 := by
      linarith [(quadLyap3D_bounds (xseq k)).1]
    have h_coord_b : ∀ i : Fin 3, -(21 / 250 : ℝ) ≤ xseq k i ∧ xseq k i ≤ (21 / 250 : ℝ) := by
      intro i
      have hi : |xseq k i| ≤ ‖xseq k‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (xseq k) i
      have hi_sq : (xseq k i) ^ 2 ≤ ‖xseq k‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hi)
      exact abs_le_of_sq_le_sq' (by linarith : (xseq k i) ^ 2 ≤ (21 / 250 : ℝ) ^ 2) (by norm_num)
    have h0b := h_coord_b 0
    have h1b := h_coord_b 1
    have h2b := h_coord_b 2
    change benchmark3DFeedback (xseq k) ∈ (benchmark3DInputSet : Set ℝ)
    rw [coe_benchmark3DInputSet, Set.mem_Icc, benchmark3DFeedback_def]
    constructor <;> linarith
  · have h_roll : Dynamics.autonomousRollout benchmark3DStep x π k = xseq k :=
      Dynamics.autonomousRollout_feedbackControlSeq benchmark3DStep benchmark3DFeedback x k
    rw [h_roll]
    simp only [Metric.infDist_singleton, dist_zero_right]
    have h_sq_chain : ‖xseq k‖ ^ 2 ≤ (21 * (‖x‖ * (24 / 25 : ℝ) ^ k)) ^ 2 := by
      calc ‖xseq k‖ ^ 2
        _ ≤ 6 * quadLyap3D (xseq k) := (quadLyap3D_bounds (xseq k)).1
        _ ≤ 6 * ((576 / 625 : ℝ) ^ k * quadLyap3D x) :=
            mul_le_mul_of_nonneg_left (h_inv k) (by norm_num)
        _ ≤ 6 * ((576 / 625 : ℝ) ^ k * (73 * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (quadLyap3D_bounds x).2 (by positivity)) (by norm_num)
        _ = 438 * ((24 / 25 : ℝ) ^ k) ^ 2 * ‖x‖ ^ 2 := by
            have hpow : (576 / 625 : ℝ) ^ k = ((24 / 25 : ℝ) ^ k) ^ 2 := by
              rw [← pow_mul, mul_comm k 2, pow_mul]
              norm_num
            rw [hpow]
            ring
        _ ≤ 441 * ((24 / 25 : ℝ) ^ k) ^ 2 * ‖x‖ ^ 2 := by nlinarith
        _ = (21 * (‖x‖ * (24 / 25 : ℝ) ^ k)) ^ 2 := by ring
    rw [← abs_of_nonneg (norm_nonneg (xseq k))]
    exact abs_le_of_sq_le_sq h_sq_chain (by positivity)

/-- For the 3D benchmark system, the one-step reachable set $F(\{x\})$ from any singleton $\{x\}$ is
the axis-aligned box `hyperBox (benchmark3DStep x (-1)) (benchmark3DStep x 1)`
(Section VI, line 940). -/
theorem coe_setStepMap_benchmark3D_singleton (x : Fin 3 → ℝ) :
    (setStepMap benchmark3DStep continuous_benchmark3DStep benchmark3DInputSet {x} :
      Set (Fin 3 → ℝ)) =
      hyperBox (benchmark3DStep x (-1)) (benchmark3DStep x 1) := by
  ext y
  change y ∈ setStepMap benchmark3DStep continuous_benchmark3DStep benchmark3DInputSet {x} ↔ _
  rw [mem_setStepMap_singleton_iff, mem_hyperBox_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  constructor
  · rintro ⟨u, hu, rfl⟩
    change u ∈ (benchmark3DInputSet : Set ℝ) at hu
    rw [coe_benchmark3DInputSet, Set.mem_Icc] at hu
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      benchmark3DStep_zero_coord, benchmark3DStep_one_coord, benchmark3DStep_two_coord]
    refine ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · rintro ⟨⟨hy0_ge, hy0_le⟩, ⟨hy1_ge, hy1_le⟩, ⟨hy2_ge, hy2_le⟩⟩
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      benchmark3DStep_zero_coord, benchmark3DStep_one_coord, benchmark3DStep_two_coord]
      at hy0_ge hy0_le hy1_ge hy1_le hy2_ge hy2_le
    have hy0 : y 0 = x 0 + (1 / 10 : ℝ) * x 1 := le_antisymm hy0_le hy0_ge
    have hy1 : y 1 = x 1 + (1 / 10 : ℝ) * x 2 := le_antisymm hy1_le hy1_ge
    refine ⟨10 * (y 2 - x 2) - x 0 - (x 0) ^ 3 + x 1, ?_, ?_⟩
    · change _ ∈ (benchmark3DInputSet : Set ℝ)
      rw [coe_benchmark3DInputSet, Set.mem_Icc]
      constructor <;> linarith
    · ext i
      fin_cases i
      · simp [benchmark3DStep_zero_coord, hy0]
      · simp [benchmark3DStep_one_coord, hy1]
      · simp only [Fin.reduceFinMk, benchmark3DStep_two_coord]
        ring

/-- The 3D benchmark system `\eqref{eq:3Dexample}` satisfies Assumption 2
(`IsInjectiveSetEmbedding`) under the hyper-interval embedding `hyperIntervalEmbedding`
(Section VI, line 940). -/
theorem isInjectiveSetEmbedding_benchmark3D :
    IsInjectiveSetEmbedding benchmark3DStep continuous_benchmark3DStep
      benchmark3DInputSet hyperIntervalEmbedding := by
  have h_box : ∀ X ∈ setEmbeddingDomain benchmark3DStep continuous_benchmark3DStep
      benchmark3DInputSet, ∃ a b : Fin 3 → ℝ, (X : Set (Fin 3 → ℝ)) = hyperBox a b := by
    intro X hX
    rw [setEmbeddingDomain_def] at hX
    rcases hX with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨x, x, singleton_eq_hyperBox x⟩
    · exact ⟨benchmark3DStep x (-1), benchmark3DStep x 1,
        coe_setStepMap_benchmark3D_singleton x⟩
  rw [isInjectiveSetEmbedding_iff]
  intro X hX Y hY hT
  rcases h_box X hX with ⟨a₁, b₁, hX_box⟩
  rcases h_box Y hY with ⟨a₂, b₂, hY_box⟩
  exact hyperIntervalEmbedding_eq_of_isBox hX_box hY_box hT

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witness -/

/-- The open-loop unstable, locally stabilizable input-constrained scalar dynamics
$f(x, u) = 2x + u$. -/
def unstableConstrainedStep (x u : ℝ) : ℝ :=
  2 * x + u

/-- Unfolding lemma for `unstableConstrainedStep`. -/
theorem unstableConstrainedStep_def (x u : ℝ) :
    unstableConstrainedStep x u = 2 * x + u := by
  rfl

/-- The compact input constraint set $U = [-1/2, 1/2]$ for `unstableConstrainedStep`. -/
noncomputable def unstableConstrainedInputSet : NonemptyCompacts ℝ where
  carrier := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  isCompact' := isCompact_Icc
  nonempty' := Set.nonempty_Icc.mpr (by norm_num)

/-- The underlying set of `unstableConstrainedInputSet` is `[-1 / 2, 1 / 2]`. -/
@[simp, grind =]
lemma coe_unstableConstrainedInputSet :
    (unstableConstrainedInputSet : Set ℝ) = Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  rfl

/-- The dynamics `unstableConstrainedStep` is jointly continuous. -/
theorem continuous_unstableConstrainedStep :
    Continuous (Function.uncurry unstableConstrainedStep) := by
  change Continuous (fun p : ℝ × ℝ ↦ 2 * p.1 + p.2)
  fun_prop

/-- The target set $\mathcal{A} = \{0\}$ is a control invariant set
(`Dynamics.IsControlInvariantSet`) for `unstableConstrainedStep` with $U = [-1/2, 1/2]$. -/
theorem isControlInvariantSet_unstableConstrained_origin :
    Dynamics.IsControlInvariantSet unstableConstrainedStep Set.univ
      (unstableConstrainedInputSet : Set ℝ) {0} := by
  refine ⟨Set.subset_univ _, fun x hx ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine ⟨0, ?_, ?_⟩
  · rw [coe_unstableConstrainedInputSet, Set.mem_Icc]
    norm_num
  · simp [unstableConstrainedStep_def]

private lemma autonomousRollout_unstableConstrained_deadbeat (x : ℝ) (k : ℕ) :
    Dynamics.autonomousRollout unstableConstrainedStep x
      (fun n ↦ if n = 0 then -2 * x else 0) (k + 1) = 0 := by
  induction k with
  | zero =>
    simp [unstableConstrainedStep_def]
  | succ m ih =>
    rw [Dynamics.autonomousRollout_succ, ih]
    simp [unstableConstrainedStep_def]

/-- The unstable input-constrained system $f(x, u) = 2x + u$ with $U = [-1/2, 1/2]$ and target
$\mathcal{A} = \{0\}$ satisfies Assumption 1 (`IsLocallyLpStabilizable`) with radius $r = 1/4$,
overshoot $M = 1$, exponent $p = 1$, and geometric decay profile $\lambda(s, k) = s (1/2)^k$. -/
theorem isLocallyLpStabilizable_unstableConstrained :
    IsLocallyLpStabilizable unstableConstrainedStep (unstableConstrainedInputSet : Set ℝ) {0}
      (1 / 4) 1 1 (fun s k ↦ s * (1 / 2 : ℝ) ^ k) :=
  IsLocallyLpStabilizable.of_exponential (by norm_num) le_rfl zero_lt_one
    (by norm_num) (by norm_num) (fun x hx ↦ by
      have hx_abs : |x| ≤ 1 / 4 := by
        simpa [Metric.infDist_singleton] using hx
      have hx_bounds := abs_le.mp hx_abs
      refine ⟨fun n ↦ if n = 0 then -2 * x else 0, ?_, fun k ↦ ?_⟩
      · rw [mem_admissibleSignals_iff]
        intro k
        rw [coe_unstableConstrainedInputSet, Set.mem_Icc]
        by_cases hk : k = 0
        · simp only [hk, ↓reduceIte]
          constructor <;> linarith
        · simp only [hk, ↓reduceIte]
          norm_num
      · cases k with
        | zero => simp
        | succ m =>
          rw [autonomousRollout_unstableConstrained_deadbeat x m,
            Metric.infDist_zero_of_mem (Set.mem_singleton (0 : ℝ))]
          exact mul_nonneg zero_le_one (mul_nonneg Metric.infDist_nonneg (by positivity)))

/-- The stage cost $\alpha(x) = |x|$ is an admissible stage cost (`IsAdmissibleStageCost`) with
respect to target $\mathcal{A} = \{0\}$ and parameters $\bar{p} = \underline{\alpha} =
\overline{\alpha} = 1$. -/
theorem isAdmissibleStageCost_unstableConstrained :
    IsAdmissibleStageCost ({0} : Set ℝ) 1 1 1 (fun x : ℝ ↦ |x|) where
  continuous_α := continuous_abs
  α_low_pos := zero_lt_one
  α_high_pos := zero_lt_one
  lower_bound x := by simp [Metric.infDist_singleton]
  upper_bound x := by simp [Metric.infDist_singleton]

/-- The quadratic stage cost $\alpha(x) = x^2 = (s \mapsto s^2)(|x|)$ is an admissible stage cost
(`IsAdmissibleStageCost`) with $\bar{p} = 2 \ge 1 = p$, providing a radial Lyapunov witness for
Theorem 14. -/
theorem isAdmissibleStageCost_unstableConstrained_sq :
    IsAdmissibleStageCost ({0} : Set ℝ) 2 1 1 (fun x : ℝ ↦ x ^ 2) where
  continuous_α := continuous_pow 2
  α_low_pos := zero_lt_one
  α_high_pos := zero_lt_one
  lower_bound x := by simp [Metric.infDist_singleton]
  upper_bound x := by simp [Metric.infDist_singleton]

/-- **Radial CLF condition (Theorem 14 witness)**: For $f(x, u) = 2x + u$ and $U = [-1/2, 1/2]$,
the minimal one-step distance to the origin is
$\inf_{u \in U} |2x + u| = \max(0, 2|x| - 1/2)$, so $\rho(x) = |x|$ satisfies
$\inf_{u \in U} \rho(f(x, u)) = \Gamma(\rho(x))$ with nondecreasing $\Gamma(s) = \max(0, 2s - 1/2)$.
-/
theorem sInf_abs_unstableConstrainedStep (x : ℝ) :
    sInf ((fun u ↦ |unstableConstrainedStep x u|) '' (unstableConstrainedInputSet : Set ℝ)) =
      max 0 (2 * |x| - 1 / 2) := by
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · rw [coe_unstableConstrainedInputSet]
    by_cases hx_mid : |x| ≤ 1 / 4
    · have hx_bounds := abs_le.mp hx_mid
      refine ⟨-2 * x, ?_, ?_⟩
      · rw [Set.mem_Icc]
        constructor <;> linarith
      · have h_max : max (0 : ℝ) (2 * |x| - 1 / 2) = 0 := max_eq_left (by linarith)
        dsimp only
        rw [h_max, unstableConstrainedStep_def]
        have h0 : 2 * x + -2 * x = 0 := by ring
        rw [h0, abs_zero]
    · have hx_gt_quarter : 1 / 4 < |x| := lt_of_not_ge hx_mid
      rcases lt_or_gt_of_ne (by
        intro h0
        rw [h0, abs_zero] at hx_gt_quarter
        linarith : x ≠ 0) with hx_neg | hx_pos
      · have hx_lt : x < -1 / 4 := by
          rw [abs_of_neg hx_neg] at hx_gt_quarter
          linarith
        refine ⟨1 / 2, by rw [Set.mem_Icc]; norm_num, ?_⟩
        have h_abs_x : |x| = -x := abs_of_neg hx_neg
        have h_step_neg : 2 * x + 1 / 2 < 0 := by linarith
        have h_max : max (0 : ℝ) (2 * |x| - 1 / 2) = 2 * (-x) - 1 / 2 := by
          rw [h_abs_x]
          exact max_eq_right (by linarith)
        dsimp only
        rw [unstableConstrainedStep_def, abs_of_neg h_step_neg, h_max]
        ring
      · have hx_gt : 1 / 4 < x := by
          rw [abs_of_pos hx_pos] at hx_gt_quarter
          linarith
        refine ⟨-1 / 2, by rw [Set.mem_Icc]; norm_num, ?_⟩
        have h_abs_x : |x| = x := abs_of_pos hx_pos
        have h_step_pos : 0 < 2 * x + (-1 / 2) := by linarith
        have h_max : max (0 : ℝ) (2 * |x| - 1 / 2) = 2 * x - 1 / 2 := by
          rw [h_abs_x]
          exact max_eq_right (by linarith)
        dsimp only
        rw [unstableConstrainedStep_def, abs_of_pos h_step_pos, h_max]
        ring
  · rintro _ ⟨u, hu, rfl⟩
    rw [coe_unstableConstrainedInputSet, Set.mem_Icc] at hu
    rw [max_le_iff]
    dsimp only
    refine ⟨abs_nonneg _, ?_⟩
    rw [unstableConstrainedStep_def]
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      have h1 : 2 * x + u ≤ |2 * x + u| := le_abs_self (2 * x + u)
      linarith [hu.1]
    · rw [abs_of_nonpos hx0]
      have h1 : -(2 * x + u) ≤ |2 * x + u| := neg_le_abs (2 * x + u)
      linarith [hu.2]

/-- The state $x = 1/4$ lies in $\mathcal{D}_{\mathcal{A}} \setminus \mathcal{A}$ for
`unstableConstrainedStep`, witnessing non-degeneracy of the domain of stabilization outside the
target set $\mathcal{A} = \{0\}$ (as required by Theorem 14). -/
theorem quarter_mem_domainOfStabilization_diff_origin :
    (1 / 4 : ℝ) ∈
      domainOfStabilization unstableConstrainedStep (unstableConstrainedInputSet : Set ℝ) {0} \
        {0} := by
  refine ⟨mem_domainOfStabilization_of_infDist_le isLocallyLpStabilizable_unstableConstrained ?_,
    by norm_num⟩
  rw [Metric.infDist_singleton, Real.dist_eq]
  norm_num

private lemma half_le_autonomousRollout_unstableConstrained {x : ℝ} (hx : 1 / 2 ≤ x)
    {π : ℕ → ℝ} (hπ : π ∈ admissibleSignals (unstableConstrainedInputSet : Set ℝ)) (k : ℕ) :
    1 / 2 ≤ Dynamics.autonomousRollout unstableConstrainedStep x π k := by
  induction k with
  | zero => exact hx
  | succ m ih =>
    rw [Dynamics.autonomousRollout_succ, unstableConstrainedStep_def]
    have hπm : -1 / 2 ≤ π m ∧ π m ≤ 1 / 2 := by
      have hm := mem_admissibleSignals_iff.mp hπ m
      rwa [coe_unstableConstrainedInputSet, Set.mem_Icc] at hm
    linarith

/-- The state $x = 1/2$ does not belong to the domain of stabilization $\mathcal{D}_{\mathcal{A}}$
of `unstableConstrainedStep`, witnessing that $X = \{1/2\}$ is disjoint from
$\mathcal{D}_{\mathcal{A}}$ (as required by Theorem 8). -/
theorem half_notMem_domainOfStabilization :
    (1 / 2 : ℝ) ∉
      domainOfStabilization unstableConstrainedStep (unstableConstrainedInputSet : Set ℝ) {0} := by
  rw [mem_domainOfStabilization_iff]
  rintro ⟨π, hπ, h_tendsto⟩
  have h_ev : ∀ᶠ k in Filter.atTop,
      Metric.infDist (Dynamics.autonomousRollout unstableConstrainedStep (1 / 2) π k) {0} < 1 / 2 :=
    h_tendsto.eventually (gt_mem_nhds (by norm_num))
  rcases h_ev.exists with ⟨k, hk⟩
  have h_ge : 1 / 2 ≤ Dynamics.autonomousRollout unstableConstrainedStep (1 / 2) π k :=
    half_le_autonomousRollout_unstableConstrained le_rfl hπ k
  have h_dist_ge : 1 / 2 ≤
      Metric.infDist (Dynamics.autonomousRollout unstableConstrainedStep (1 / 2) π k) {0} := by
    rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    exact h_ge
  linarith

/-- **Intended-domain joint witness for the main theorems (Theorems 2, 7, 8, 9, 10, and 14)**:
With dynamics $f(x, u) = 2x + u$, input constraint $U = [-1/2, 1/2]$, target $\mathcal{A} = \{0\}$,
and quadratic radial cost $\alpha(x) = x^2 = (s \mapsto s^2)(|x|)$, all hypotheses of Theorems 2, 7,
8, 9, 10, and 14 hold simultaneously and non-degenerately:
$1/4 \in \mathcal{D}_{\mathcal{A}} \setminus \mathcal{A}$ lies in $\mathbb{W}_1$,
$1/2 \notin \mathcal{D}_{\mathcal{A}}$ witnesses boundary divergence, $\mathcal{V}_{\mathbb{R}}$
is continuous on $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$, and the strict radial CLF decrease
condition $\inf_{u \in U} \mathcal{W}(\{2(1/4) + u\}) < \mathcal{W}(\{1/4\})$ holds. -/
theorem unstableConstrained_joint_main_theorems_witness :
    let α : ℝ → ℝ := fun x ↦ x ^ 2
    sublevelWOne unstableConstrainedStep continuous_unstableConstrainedStep
      unstableConstrainedInputSet α =
        domainOfStabilization unstableConstrainedStep (unstableConstrainedInputSet : Set ℝ) {0} ∧
    ContinuousOn
      (setValueVReal unstableConstrainedStep continuous_unstableConstrainedStep
        unstableConstrainedInputSet α)
      (compactsIntersectingDOS unstableConstrainedStep (unstableConstrainedInputSet : Set ℝ) {0}) ∧
    Disjoint (({1 / 2} : NonemptyCompacts ℝ) : Set ℝ)
      (domainOfStabilization unstableConstrainedStep (unstableConstrainedInputSet : Set ℝ) {0}) ∧
    sInf ((fun u ↦ setValueW unstableConstrainedStep continuous_unstableConstrainedStep
      unstableConstrainedInputSet α {unstableConstrainedStep (1 / 4) u}) ''
      (unstableConstrainedInputSet : Set ℝ)) <
      setValueW unstableConstrainedStep continuous_unstableConstrainedStep
        unstableConstrainedInputSet α {1 / 4} := by
  let α : ℝ → ℝ := fun x ↦ x ^ 2
  have hstab := isLocallyLpStabilizable_unstableConstrained
  have hα := isAdmissibleStageCost_unstableConstrained_sq
  have hp : (1 : ℝ) ≤ 2 := by norm_num
  have hφ_mono : MonotoneOn (fun s : ℝ ↦ s ^ 2) (Set.Ici 0) :=
    fun _ ha _ hb hab ↦ sq_le_sq' (by linarith [Set.mem_Ici.mp ha]) hab
  have hΓ_mono : MonotoneOn (fun s : ℝ ↦ max 0 (2 * s - 1 / 2)) (Set.Ici 0) :=
    fun _ _ _ _ hab ↦ max_le_max le_rfl (by linarith)
  refine ⟨sublevelWOne_eq_domainOfStabilization continuous_unstableConstrainedStep
      unstableConstrainedInputSet hstab hα hp,
    continuousOn_setValueVReal continuous_unstableConstrainedStep
      unstableConstrainedInputSet hstab hα hp,
    Set.disjoint_singleton_left.mpr half_notMem_domainOfStabilization,
    sInf_setValueW_singleton_lt continuous_unstableConstrainedStep unstableConstrainedInputSet
      hstab hα hp isClosed_singleton (Set.singleton_nonempty 0) continuous_abs abs_nonneg
      hφ_mono hΓ_mono (fun _ _ ↦ le_max_left _ _) (fun x ↦ (sq_abs x).symm)
      sInf_abs_unstableConstrainedStep quarter_mem_domainOfStabilization_diff_origin⟩

end Papers.arxiv_2604_00305
