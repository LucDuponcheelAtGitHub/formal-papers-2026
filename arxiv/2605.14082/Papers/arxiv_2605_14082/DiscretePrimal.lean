module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aashutosh Sharma, Andreas Bartel, Manuel
   Schaller, "Goal-Oriented Time Adaptivity for Linear Port-Hamiltonian Differential-Algebraic
   Equations of Index 1", arXiv:2605.14082, https://arxiv.org/abs/2605.14082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14082.Defs
public import PaperLib.Analysis.ODE.Observability
import PaperLib.Analysis.Matrix.PositiveLyapunov.Basic

/-!
# Primal dG(0) Time Discretization: Well-Posedness, Stability, and A Priori Error

This module formalizes Section 3.1 and Appendix A of Sharma, Bartel, and Schaller
(`arXiv:2605.14082`), covering the discontinuous Galerkin dG(0) time discretization of the
reduced port-Hamiltonian ODE `E₁₁ x₁' + S x₁ = F`.

## Main definitions
* `IsPrimalDG0Sol`: dG(0) time-stepping recursion (Definition 3.1, Eq. (25)).
* `IsShiftedPrimalDG0Sol`: shifted dG(0) recursion with `S + μ E₁₁` (Eq. (26)).
* `primalDiscreteNormSq`: squared discrete energy/jump/L² norm functional.
* `primalStepContraction`: step amplification matrix `(E₁₁ + k S)⁻¹ E₁₁`.

## Main results
* `existsUnique_primalDG0Sol`, `existsUnique_shiftedPrimalDG0Sol`: unique solvability.
* `energyNorm_primalStepContraction_le`: uniform `E₁₁`-norm contraction for `k ≥ 0`.
* `lemma_scaled_to_unscaled`: variable-step shifted-to-unshifted equivalence (Lemma 3.2).
* `shifted_primal_stability`, `lemma_primal_stability`,
  `lemma_primal_stability_uniform_of_alpha_pos`: unconditional discrete stability (Lemma 3.4).
* `lemma_apriori_error`, `lemma_apriori_error_uniform_of_hurwitz`: first-order `L²` a priori
  error estimates, including time-horizon uniformity under Hurwitz stability (Lemma 3.5).
-/

namespace Papers.arxiv_2605_14082

open Matrix MeasureTheory Filter
open scoped InnerProductSpace BigOperators Topology

public section

/-! ### 1. Primal dG(0) Scheme, Well-Posedness, and Discrete Norm -/

/-- **Definition 3.1 (`def:primal-scheme`, Eq. (25))**:
A piecewise constant discrete trajectory `xk : DiscreteSpace N r` solves the primal dG(0) scheme
with initial value `x₁₀` and forcing `F` if on every step `i : Fin N`,
`(E₁₁ + k_i S) x_k^i = E₁₁ x_k^{i-1} + ∫_{t_i}^{t_{i+1}} F(t) dt` with `x_k^{-1} := x₁₀`. -/
def IsPrimalDG0Sol {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r) (G : TimeGrid N T)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) (xk : DiscreteSpace N r) : Prop :=
  ∀ i : Fin N,
    let prev : StateVec r := if h : 0 < i.val then xk ⟨i.val - 1, by omega⟩ else x₁₀
    matApply (red.E₁₁ + G.step i • red.S) (xk i) =
      matApply red.E₁₁ prev + ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t

theorem isPrimalDG0Sol_def {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r) (G : TimeGrid N T)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) (xk : DiscreteSpace N r) :
    IsPrimalDG0Sol red G x₁₀ F xk =
      (∀ i : Fin N,
        let prev : StateVec r := if h : 0 < i.val then xk ⟨i.val - 1, by omega⟩ else x₁₀
        matApply (red.E₁₁ + G.step i • red.S) (xk i) =
          matApply red.E₁₁ prev + ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t) := by rfl

@[simp]
theorem isPrimalDG0Sol_iff {r N : ℕ} {T : ℝ} {red : ReducedPHSystem r} {G : TimeGrid N T}
    {x₁₀ : StateVec r} {F : ℝ → StateVec r} {xk : DiscreteSpace N r} :
    IsPrimalDG0Sol red G x₁₀ F xk ↔
      ∀ i : Fin N,
        matApply red.E₁₁ (xk i) + G.step i • matApply red.S (xk i) =
          matApply red.E₁₁ (if h : 0 < i.val then xk ⟨i.val - 1, by omega⟩ else x₁₀) +
            ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t := by
  simp only [isPrimalDG0Sol_def, matApply_add_matrix, matApply_smul_matrix]

/-- **Shifted primal dG(0) scheme (Eq. (26), `eq:discret-recursion-unshift-shift`)**:
replaces `S` by `S + μ E₁₁` in the dG(0) recursion. -/
def IsShiftedPrimalDG0Sol {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r) (G : TimeGrid N T)
    (μ : ℝ) (x₁₀ : StateVec r) (F : ℝ → StateVec r) (xμ : DiscreteSpace N r) : Prop :=
  ∀ i : Fin N,
    let prev : StateVec r := if h : 0 < i.val then xμ ⟨i.val - 1, by omega⟩ else x₁₀
    matApply (red.E₁₁ + G.step i • (red.S + μ • red.E₁₁)) (xμ i) =
      matApply red.E₁₁ prev + ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t

theorem isShiftedPrimalDG0Sol_def {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r) (G : TimeGrid N T)
    (μ : ℝ) (x₁₀ : StateVec r) (F : ℝ → StateVec r) (xμ : DiscreteSpace N r) :
    IsShiftedPrimalDG0Sol red G μ x₁₀ F xμ =
      (∀ i : Fin N,
        let prev : StateVec r := if h : 0 < i.val then xμ ⟨i.val - 1, by omega⟩ else x₁₀
        matApply (red.E₁₁ + G.step i • (red.S + μ • red.E₁₁)) (xμ i) =
          matApply red.E₁₁ prev + ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t) := by rfl

@[simp]
theorem isShiftedPrimalDG0Sol_iff {r N : ℕ} {T : ℝ} {red : ReducedPHSystem r} {G : TimeGrid N T}
    {μ : ℝ} {x₁₀ : StateVec r} {F : ℝ → StateVec r} {xμ : DiscreteSpace N r} :
    IsShiftedPrimalDG0Sol red G μ x₁₀ F xμ ↔
      ∀ i : Fin N,
        matApply red.E₁₁ (xμ i) +
            G.step i • (matApply red.S (xμ i) + μ • matApply red.E₁₁ (xμ i)) =
          matApply red.E₁₁ (if h : 0 < i.val then xμ ⟨i.val - 1, by omega⟩ else x₁₀) +
            ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t := by
  simp only [isShiftedPrimalDG0Sol_def, matApply_add_matrix, matApply_smul_matrix]

theorem isShiftedPrimalDG0Sol_zero_iff {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (F : ℝ → StateVec r) (xk : DiscreteSpace N r) :
    IsShiftedPrimalDG0Sol red G 0 x₁₀ F xk ↔ IsPrimalDG0Sol red G x₁₀ F xk := by
  simp [isShiftedPrimalDG0Sol_iff, isPrimalDG0Sol_iff]

private noncomputable def discreteRecSol {r N : ℕ} (M : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin r) ℝ) (x₁₀ : StateVec r) (rhs : Fin N → StateVec r) :
    ℕ → StateVec r
  | 0 => if h : 0 < N then matApply (M ⟨0, h⟩)⁻¹ (matApply E x₁₀ + rhs ⟨0, h⟩) else 0
  | n + 1 =>
    if h : n + 1 < N then
      matApply (M ⟨n + 1, h⟩)⁻¹ (matApply E (discreteRecSol M E x₁₀ rhs n) + rhs ⟨n + 1, h⟩)
    else 0

private theorem existsUnique_discreteRecursion {r N : ℕ} (M : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (hM : ∀ i : Fin N, IsUnit (M i)) (E : Matrix (Fin r) (Fin r) ℝ) (x₁₀ : StateVec r)
    (rhs : Fin N → StateVec r) :
    ∃! xk : DiscreteSpace N r, ∀ i : Fin N,
      let prev : StateVec r := if h : 0 < i.val then xk ⟨i.val - 1, by omega⟩ else x₁₀
      matApply (M i) (xk i) = matApply E prev + rhs i := by
  let xk : DiscreteSpace N r := fun i => discreteRecSol M E x₁₀ rhs i.val
  have hcancel : ∀ (i : Fin N) (v : StateVec r), matApply (M i) (matApply (M i)⁻¹ v) = v := by
    intro i v; have hdet := (Matrix.isUnit_iff_isUnit_det (M i)).mp (hM i)
    rw [← matApply_mul, Matrix.mul_nonsing_inv _ hdet, matApply_one]
  have hinv : ∀ (i : Fin N) (v w : StateVec r),
      matApply (M i) v = matApply (M i) w → v = w := by
    intro i v w hvw; have hdet := (Matrix.isUnit_iff_isUnit_det (M i)).mp (hM i)
    have h1 := congrArg (matApply (M i)⁻¹) hvw
    rwa [← matApply_mul, ← matApply_mul, Matrix.nonsing_inv_mul _ hdet,
      matApply_one, matApply_one] at h1
  have hsol : ∀ (m : ℕ) (hm : m < N),
      matApply (M ⟨m, hm⟩) (xk ⟨m, hm⟩) =
        matApply E (if h : 0 < m then xk ⟨m - 1, by omega⟩ else x₁₀) + rhs ⟨m, hm⟩ := by
    intro m hm; cases m with
    | zero =>
      simp only [xk, discreteRecSol, hm, ↓reduceDIte, lt_self_iff_false]; exact hcancel ⟨0, hm⟩ _
    | succ n =>
      simp only [xk, discreteRecSol, hm, ↓reduceDIte, Nat.zero_lt_succ, Nat.add_sub_cancel]
      exact hcancel ⟨n + 1, hm⟩ _
  refine ⟨xk, fun i => by simpa using hsol i.val i.isLt, fun y hy => ?_⟩
  have hnat : ∀ (m : ℕ) (hm : m < N), y ⟨m, hm⟩ = xk ⟨m, hm⟩ := by
    intro m; induction m with
    | zero =>
      intro hm; have h1 := hy ⟨0, hm⟩; have h2 := hsol 0 hm
      simp only [lt_self_iff_false, ↓reduceDIte] at h1 h2
      exact hinv ⟨0, hm⟩ _ _ (h1.trans h2.symm)
    | succ n ih =>
      intro hm; have h1 := hy ⟨n + 1, hm⟩; have h2 := hsol (n + 1) hm
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at h1 h2
      rw [ih (by omega)] at h1; exact hinv ⟨n + 1, hm⟩ _ _ (h1.trans h2.symm)
  funext i; exact hnat i.val i.isLt

/-- **Well-posedness of the primal dG(0) scheme (Remark 3.3)**:
there exists a unique `xk : DiscreteSpace N r` solving `IsPrimalDG0Sol red G x₁₀ F xk`. -/
theorem existsUnique_primalDG0Sol {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (F : ℝ → StateVec r) :
    ∃! xk : DiscreteSpace N r, IsPrimalDG0Sol red G x₁₀ F xk := by
  simpa [isPrimalDG0Sol_iff] using existsUnique_discreteRecursion
    (fun i => red.E₁₁ + G.step i • red.S)
    (fun i => red.isUnit_stepMatrix (G.step_nonneg i))
    red.E₁₁ x₁₀ (fun i => ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t)

/-- **Well-posedness of the shifted primal dG(0) scheme**:
for `μ ≥ 0`, there exists a unique `xμ : DiscreteSpace N r` solving `IsShiftedPrimalDG0Sol`. -/
theorem existsUnique_shiftedPrimalDG0Sol {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) {μ : ℝ} (hμ : 0 ≤ μ) (x₁₀ : StateVec r) (F : ℝ → StateVec r) :
    ∃! xμ : DiscreteSpace N r, IsShiftedPrimalDG0Sol red G μ x₁₀ F xμ := by
  simpa [isShiftedPrimalDG0Sol_iff] using existsUnique_discreteRecursion
    (fun i => red.E₁₁ + G.step i • (red.S + μ • red.E₁₁))
    (fun i => red.isUnit_shiftedStepMatrix (G.step_nonneg i) hμ)
    red.E₁₁ x₁₀ (fun i => ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t)

/-- Squared discrete norm functional (LHS of Eqs. (27) and (29)):
`‖x_k^{N-1}‖² + ∑_{i=0}^{N-2} ‖x_k^{i+1} - x_k^i‖² + ∑_{i=0}^{N-1} k_i ‖x_k^i‖²`. -/
noncomputable def primalDiscreteNormSq {r N : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (xk : DiscreteSpace N r) : ℝ :=
  ‖xk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩‖ ^ 2 +
    (∑ i : Fin (N - 1), ‖xk ⟨i.val + 1, by omega⟩ - xk ⟨i.val, by omega⟩‖ ^ 2) +
    ∑ i : Fin N, G.step i * ‖xk i‖ ^ 2

theorem primalDiscreteNormSq_def {r N : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (xk : DiscreteSpace N r) :
    primalDiscreteNormSq G hN xk =
      ‖xk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩‖ ^ 2 +
        (∑ i : Fin (N - 1), ‖xk ⟨i.val + 1, by omega⟩ - xk ⟨i.val, by omega⟩‖ ^ 2) +
        ∑ i : Fin N, G.step i * ‖xk i‖ ^ 2 := by
  rfl

theorem primalDiscreteNormSq_nonneg {r N : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (xk : DiscreteSpace N r) :
    0 ≤ primalDiscreteNormSq G hN xk := by
  rw [primalDiscreteNormSq_def]
  exact add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (G.step_nonneg i) (sq_nonneg _))

private theorem sum_step_norm_sq_le_primalDiscreteNormSq {r N : ℕ} {T : ℝ} (G : TimeGrid N T)
    (hN : 0 < N) (xk : DiscreteSpace N r) :
    ∑ i : Fin N, G.step i * ‖xk i‖ ^ 2 ≤ primalDiscreteNormSq G hN xk := by
  rw [primalDiscreteNormSq_def]
  have h1 : 0 ≤ ‖xk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin (N - 1), ‖xk ⟨i.val + 1, by omega⟩ - xk ⟨i.val, by omega⟩‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h1, h2]

/-! ### 2. Energy-Norm Algebra and Step Amplification Contraction -/

private theorem energyNormSq_smul {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (c : ℝ)
    (v : StateVec r) :
    energyNormSq A (c • v) = c ^ 2 * energyNormSq A v := by
  simp only [energyNormSq_def, matApply_smul, inner_smul_left, inner_smul_right, conj_trivial]
  ring

private theorem inner_E_sq_le {r : ℕ} {E₁₁ : Matrix (Fin r) (Fin r) ℝ}
    (hE : E₁₁.PosDef) (u v : StateVec r) :
    ⟪matApply E₁₁ u, v⟫_ℝ ^ 2 ≤ energyNormSq E₁₁ u * energyNormSq E₁₁ v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < energyNormSq E₁₁ v := energyNormSq_pos hE hv
    set a : ℝ := energyNormSq E₁₁ v
    set b : ℝ := ⟪matApply E₁₁ u, v⟫_ℝ
    have hquad : 0 ≤ energyNormSq E₁₁ (a • u - b • v) := energyNormSq_nonneg hE.posSemidef _
    have hEt : E₁₁ᵀ = E₁₁ := hE.isHermitian.eq
    have hsym : ⟪matApply E₁₁ v, u⟫_ℝ = b := by
      rw [inner_matApply_left, hEt, real_inner_comm]
    have hexpand : energyNormSq E₁₁ (a • u - b • v) =
        a * (energyNormSq E₁₁ u * a - b ^ 2) := by
      simp only [energyNormSq_def, matApply_sub, matApply_smul, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, conj_trivial]
      rw [hsym]; dsimp only [a, b]; simp only [energyNormSq_def]; ring
    rw [hexpand] at hquad
    linarith only [nonneg_of_mul_nonneg_right hquad hv_pos]

private theorem energyNorm_add_le {r : ℕ} {E₁₁ : Matrix (Fin r) (Fin r) ℝ}
    (hE : E₁₁.PosDef) (u v : StateVec r) :
    energyNorm E₁₁ (u + v) ≤ energyNorm E₁₁ u + energyNorm E₁₁ v := by
  rw [energyNorm_def, ← Real.sqrt_sq (add_nonneg (energyNorm_nonneg _ u) (energyNorm_nonneg _ v))]
  refine Real.sqrt_le_sqrt ?_
  rw [energyNormSq_add hE.isHermitian u v]
  have hcs : ⟪matApply E₁₁ v, u⟫_ℝ ≤ energyNorm E₁₁ u * energyNorm E₁₁ v := by
    rw [← Real.sqrt_sq (mul_nonneg (energyNorm_nonneg _ u) (energyNorm_nonneg _ v))]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, energyNorm_sq hE.posSemidef, energyNorm_sq hE.posSemidef, mul_comm]
    exact inner_E_sq_le hE v u
  have hsq : (energyNorm E₁₁ u + energyNorm E₁₁ v) ^ 2 =
      energyNormSq E₁₁ u + 2 * (energyNorm E₁₁ u * energyNorm E₁₁ v) + energyNormSq E₁₁ v := by
    rw [add_sq, energyNorm_sq hE.posSemidef, energyNorm_sq hE.posSemidef]; ring
  linarith only [hcs, hsq]

private theorem energyNorm_smul_of_nonneg {r : ℕ} (E₁₁ : Matrix (Fin r) (Fin r) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (v : StateVec r) :
    energyNorm E₁₁ (c • v) = c * energyNorm E₁₁ v := by
  rw [energyNorm_def, energyNorm_def, energyNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]

/-- Step amplification matrix `P(k) = (E₁₁ + k S)⁻¹ E₁₁`. -/
noncomputable def primalStepContraction {r : ℕ} (red : ReducedPHSystem r) (k : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (red.E₁₁ + k • red.S)⁻¹ * red.E₁₁

theorem primalStepContraction_def {r : ℕ} (red : ReducedPHSystem r) (k : ℝ) :
    primalStepContraction red k = (red.E₁₁ + k • red.S)⁻¹ * red.E₁₁ := by rfl

/-- Squared energy-norm contraction `‖P(k) v‖_{E₁₁}² ≤ ‖v‖_{E₁₁}²` for `k ≥ 0`. -/
theorem energyNormSq_primalStepContraction_le {r : ℕ} (red : ReducedPHSystem r) {k : ℝ}
    (hk : 0 ≤ k) (v : StateVec r) :
    energyNormSq red.E₁₁ (matApply (primalStepContraction red k) v) ≤ energyNormSq red.E₁₁ v := by
  set w : StateVec r := matApply (primalStepContraction red k) v
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (red.isUnit_stepMatrix hk)
  have hstep : matApply (red.E₁₁ + k • red.S) w = matApply red.E₁₁ v := by
    dsimp only [w]
    rw [primalStepContraction_def, ← matApply_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have hdiff : matApply red.E₁₁ (v - w) = k • matApply red.S w := by
    rw [matApply_sub, ← hstep, matApply_add_matrix, matApply_smul_matrix]; abel
  have hexpand : energyNormSq red.E₁₁ v =
      energyNormSq red.E₁₁ w + 2 * ⟪matApply red.E₁₁ (v - w), w⟫_ℝ +
        energyNormSq red.E₁₁ (v - w) := by
    conv_lhs => rw [show v = w + (v - w) by abel]
    exact energyNormSq_add red.posDef_E₁₁.isHermitian w (v - w)
  have hdiss : 0 ≤ ⟪matApply red.E₁₁ (v - w), w⟫_ℝ := by
    rw [hdiff, inner_smul_left, conj_trivial]; exact mul_nonneg hk (red.inner_S_nonneg w)
  linarith only [hexpand, hdiss, energyNormSq_nonneg red.posDef_E₁₁.posSemidef (v - w)]

/-- Uniform energy-norm contraction `‖P(k) v‖_{E₁₁} ≤ ‖v‖_{E₁₁}` for `k ≥ 0`. -/
theorem energyNorm_primalStepContraction_le {r : ℕ} (red : ReducedPHSystem r) {k : ℝ}
    (hk : 0 ≤ k) (v : StateVec r) :
    energyNorm red.E₁₁ (matApply (primalStepContraction red k) v) ≤ energyNorm red.E₁₁ v := by
  rw [energyNorm_def, energyNorm_def]
  exact Real.sqrt_le_sqrt (energyNormSq_primalStepContraction_le red hk v)

private theorem primalStepContraction_sub_one {r : ℕ} (red : ReducedPHSystem r) {k : ℝ}
    (hk : 0 ≤ k) :
    primalStepContraction red k - 1 = -k • (primalStepContraction red k * (red.E₁₁⁻¹ * red.S)) := by
  have hM := (Matrix.isUnit_iff_isUnit_det _).mp (red.isUnit_stepMatrix hk)
  have hE := (Matrix.isUnit_iff_isUnit_det _).mp red.posDef_E₁₁.isUnit
  calc primalStepContraction red k - 1
      = (red.E₁₁ + k • red.S)⁻¹ * red.E₁₁ -
          (red.E₁₁ + k • red.S)⁻¹ * (red.E₁₁ + k • red.S) := by
        rw [primalStepContraction_def, Matrix.nonsing_inv_mul _ hM]
    _ = -k • ((red.E₁₁ + k • red.S)⁻¹ * red.S) := by
        rw [Matrix.mul_add, Matrix.mul_smul, sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
    _ = -k • ((red.E₁₁ + k • red.S)⁻¹ * ((red.E₁₁ * red.E₁₁⁻¹) * red.S)) := by
        rw [Matrix.mul_nonsing_inv _ hE, Matrix.one_mul]
    _ = -k • (primalStepContraction red k * (red.E₁₁⁻¹ * red.S)) := by
        rw [primalStepContraction_def, Matrix.mul_assoc, Matrix.mul_assoc]

/-! ### 3. Lemma 3.2: Shifted-to-Unshifted Discrete Equivalence (`lem:scaledtounscaled`) -/

private theorem sum_comp_le_of_inj {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (g : Fin n → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ i : Fin m, g (f i) ≤ ∑ j : Fin n, g j := by
  rw [← Finset.sum_image (f := g) (g := f) fun a _ b _ hab => hf hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hg j

private theorem sum_shift_step_sq_mul_le {N : ℕ} {T : ℝ} (G : TimeGrid N T)
    (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∑ i : Fin (N - 1), G.step ⟨i.val + 1, by omega⟩ ^ 2 * w ⟨i.val + 1, by omega⟩ ≤
      T * ∑ j : Fin N, G.step j * w j := by
  let idx : Fin (N - 1) → Fin N := fun i => ⟨i.val + 1, by omega⟩
  have hinj : Function.Injective idx := fun a b hab =>
    Fin.ext (by have h := congrArg Fin.val hab; dsimp only [idx] at h; omega)
  have hle : ∀ j : Fin N, G.step j ≤ T := fun j =>
    (Finset.single_le_sum (fun m _ => G.step_nonneg m) (Finset.mem_univ j)).trans_eq G.sum_steps
  calc ∑ i : Fin (N - 1), G.step (idx i) ^ 2 * w (idx i)
      ≤ ∑ i : Fin (N - 1), T * (G.step (idx i) * w (idx i)) := Finset.sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (hle (idx i)) (G.step_nonneg _)).trans_eq' (sq _).symm)
          (hw (idx i))).trans_eq (by ring)
    _ = T * ∑ i : Fin (N - 1), G.step (idx i) * w (idx i) := (Finset.mul_sum _ _ _).symm
    _ ≤ T * ∑ j : Fin N, G.step j * w j := mul_le_mul_of_nonneg_left
        (sum_comp_le_of_inj idx hinj (fun m => G.step m * w m)
          fun m => mul_nonneg (G.step_nonneg m) (hw m)) G.T_nonneg

private theorem sum_shift_step_sq_le {N : ℕ} {T : ℝ} (G : TimeGrid N T) :
    ∑ i : Fin (N - 1), G.step ⟨i.val + 1, by omega⟩ ^ 2 ≤ T ^ 2 := by
  simpa [mul_one, G.sum_steps, sq] using
    sum_shift_step_sq_mul_le G (fun _ => 1) fun _ => zero_le_one

private theorem param_young_norm_sq {E : Type*} [NormedAddCommGroup E] (u v : E)
    {ε : ℝ} (hε : 0 < ε) :
    ‖u + v‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2 + (1 + ε⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by gcongr; exact norm_add_le u v
  have hcross : 2 * ‖u‖ * ‖v‖ ≤ ε * ‖u‖ ^ 2 + ε⁻¹ * ‖v‖ ^ 2 := by
    have hsq : 0 ≤ (ε * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    have hmul : ε⁻¹ * ‖v‖ ^ 2 * ε = ‖v‖ ^ 2 := by
      rw [mul_right_comm, inv_mul_cancel₀ hε.ne', one_mul]
    exact le_of_mul_le_mul_right (by nlinarith only [hsq, hmul]) hε
  linarith only [htri, hcross,
    show (‖u‖ + ‖v‖) ^ 2 = ‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 by ring]

private theorem two_mul_norm_add_sq {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [one_add_one_eq_two, inv_one] using param_young_norm_sq u v zero_lt_one

private theorem sum_weighted_young {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {E : Type*} [NormedAddCommGroup E]
    (a b : ι → E) {μ : ℝ} (hμ : 0 < μ) :
    ∑ i ∈ s, w i * ‖a i + b i‖ ^ 2 ≤
      (1 + μ) * ∑ i ∈ s, w i * ‖a i‖ ^ 2 + (1 + μ⁻¹) * ∑ i ∈ s, w i * ‖b i‖ ^ 2 := by
  calc ∑ i ∈ s, w i * ‖a i + b i‖ ^ 2
      ≤ ∑ i ∈ s, w i * ((1 + μ) * ‖a i‖ ^ 2 + (1 + μ⁻¹) * ‖b i‖ ^ 2) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (param_young_norm_sq (a i) (b i) hμ) (hw i hi)
    _ = (1 + μ) * ∑ i ∈ s, w i * ‖a i‖ ^ 2 + (1 + μ⁻¹) * ∑ i ∈ s, w i * ‖b i‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- **Lemma 3.2 (`lem:scaledtounscaled`, Eq. (27) and Appendix A)**:
For any `0 < r`, `red : ReducedPHSystem r`, and `T : ℝ`, there exists `c : ℝ → ℝ` depending
only on `red` and `T` (independent of `N, G, x₁₀, F`) with `c 0 = 1`, `∀ μ ≥ 0, 0 ≤ c μ`, and
`Tendsto c (𝓝[≥] 0) (𝓝 1)` such that every unshifted/shifted dG(0) solution pair `(xk, xμ)` on a
`TimeGrid N T` (`0 < N`) satisfies
`primalDiscreteNormSq G hN xk ≤ c μ * primalDiscreteNormSq G hN xμ`. -/
theorem lemma_scaled_to_unscaled {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r) (T : ℝ) :
    ∃ c : ℝ → ℝ, c 0 = 1 ∧ (∀ μ, 0 ≤ μ → 0 ≤ c μ) ∧
      Tendsto c (𝓝[≥] 0) (𝓝 1) ∧
      ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T) (μ : ℝ), 0 ≤ μ →
        ∀ (x₁₀ : StateVec r) (F : ℝ → StateVec r) (xk xμ : DiscreteSpace N r),
          IsPrimalDG0Sol red G x₁₀ F xk →
          IsShiftedPrimalDG0Sol red G μ x₁₀ F xμ →
          primalDiscreteNormSq G hN xk ≤ c μ * primalDiscreteNormSq G hN xμ := by
  let S_op : StateVec r →L[ℝ] StateVec r := (red.E₁₁⁻¹ * red.S).toEuclideanLin.toContinuousLinearMap
  let C_S : ℝ := ‖S_op‖
  let κ2 : ℝ := red.lambdaMaxE / red.lambdaMinE
  let Tpos : ℝ := max T 0
  let K : ℝ := κ2 * Tpos + 2 * κ2 * (κ2 * C_S ^ 2 * Tpos ^ 3 + Tpos) + κ2 * Tpos ^ 2
  have hκ2_nn : 0 ≤ κ2 := div_nonneg (red.lambdaMaxE_pos hr).le (red.lambdaMinE_pos hr).le
  have hTpos_nn : 0 ≤ Tpos := le_max_right T 0
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let c : ℝ → ℝ := fun μ => 1 + μ + μ * (1 + μ) * K
  refine ⟨c, by simp [c], fun μ hμ => by dsimp only [c]; positivity, ?_, ?_⟩
  · have hc_cont : Continuous c := by dsimp only [c]; fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds
      ((by simp [c] : c 0 = 1) ▸ hc_cont.continuousAt (x := 0))
  · intro N hN G μ hμ x₁₀ F xk xμ hxk hxμ
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · have heq : xk = xμ := (existsUnique_primalDG0Sol red G x₁₀ F).unique hxk
        ((isShiftedPrimalDG0Sol_zero_iff red G x₁₀ F xμ).mp hxμ)
      simp [c, heq]
    · have hT_nn : 0 ≤ T := G.T_nonneg
      have hT_eq : Tpos = T := max_eq_left hT_nn
      have hlmin_pos : 0 < red.lambdaMinE := red.lambdaMinE_pos hr
      have hlmax_pos : 0 < red.lambdaMaxE := red.lambdaMaxE_pos hr
      have hinv_nn : 0 ≤ 1 + μ⁻¹ := by positivity
      let e : DiscreteSpace N r := fun i => xk i - xμ i
      let P : Fin N → Matrix (Fin r) (Fin r) ℝ := fun i => primalStepContraction red (G.step i)
      have he_rec : ∀ i : Fin N,
          e i = matApply (P i)
            ((if h : 0 < i.val then e ⟨i.val - 1, by omega⟩ else 0) + (G.step i * μ) • xμ i) := by
        intro i
        have h1 := (isPrimalDG0Sol_iff.mp hxk) i
        have h2 := (isShiftedPrimalDG0Sol_iff.mp hxμ) i
        have he_prev : (if h : 0 < i.val then e ⟨i.val - 1, by omega⟩ else 0) =
            (if h : 0 < i.val then xk ⟨i.val - 1, by omega⟩ else x₁₀) -
              (if h : 0 < i.val then xμ ⟨i.val - 1, by omega⟩ else x₁₀) := by
          split_ifs <;> simp [e]
        have h2' : (matApply red.E₁₁ (xμ i) + G.step i • matApply red.S (xμ i)) +
            (G.step i * μ) • matApply red.E₁₁ (xμ i) =
            matApply red.E₁₁ (if h : 0 < i.val then xμ ⟨i.val - 1, by omega⟩ else x₁₀) +
              ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t := by
          simpa [smul_add, smul_smul, add_assoc] using h2
        have hsub : matApply (red.E₁₁ + G.step i • red.S) (e i) =
            matApply red.E₁₁ ((if h : 0 < i.val then e ⟨i.val - 1, by omega⟩ else 0) +
              (G.step i * μ) • xμ i) := by
          dsimp only [e]
          rw [matApply_sub, matApply_add_matrix, matApply_smul_matrix, matApply_add_matrix,
            matApply_smul_matrix, he_prev, h1, eq_sub_of_add_eq h2']
          simp only [matApply_add, matApply_sub, matApply_smul]; abel
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (red.isUnit_stepMatrix (G.step_nonneg i))
        have hmul := congrArg (matApply (red.E₁₁ + G.step i • red.S)⁻¹) hsub
        rwa [← matApply_mul, Matrix.nonsing_inv_mul _ hdet, matApply_one, ← matApply_mul] at hmul
      have hsum_step : ∀ m : ℕ, (hm : m < N) →
          energyNorm red.E₁₁ (e ⟨m, hm⟩) ≤
            μ * ∑ j : Fin N, G.step j * energyNorm red.E₁₁ (xμ j) := by
        let filt : ℕ → Finset (Fin N) := fun m => Finset.univ.filter (fun j : Fin N => j.val ≤ m)
        have hstrong : ∀ m : ℕ, (hm : m < N) →
            energyNorm red.E₁₁ (e ⟨m, hm⟩) ≤
              μ * ∑ j ∈ filt m, G.step j * energyNorm red.E₁₁ (xμ j) := by
          intro m; induction m with
          | zero =>
            intro hm; have hr0 := he_rec ⟨0, hm⟩
            simp only [lt_self_iff_false, ↓reduceDIte, zero_add] at hr0; rw [hr0]
            have hc1 := energyNorm_primalStepContraction_le red (G.step_nonneg ⟨0, hm⟩)
              ((G.step ⟨0, hm⟩ * μ) • xμ ⟨0, hm⟩)
            rw [energyNorm_smul_of_nonneg _ (mul_nonneg (G.step_nonneg _) hμ)] at hc1
            have hle := Finset.single_le_sum (s := filt 0)
              (f := fun j => G.step j * energyNorm red.E₁₁ (xμ j))
              (fun j _ => mul_nonneg (G.step_nonneg j) (energyNorm_nonneg _ _))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, hm⟩ : Fin N), le_rfl⟩)
            exact (hc1.trans_eq (by rw [mul_assoc, mul_left_comm])).trans
              (mul_le_mul_of_nonneg_left hle hμ)
          | succ n ih =>
            intro hm; have hr1 := he_rec ⟨n + 1, hm⟩
            simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hr1; rw [hr1]
            have hc1 := energyNorm_primalStepContraction_le red (G.step_nonneg ⟨n + 1, hm⟩)
              (e ⟨n, by omega⟩ + (G.step ⟨n + 1, hm⟩ * μ) • xμ ⟨n + 1, hm⟩)
            have htri := energyNorm_add_le red.posDef_E₁₁ (e ⟨n, by omega⟩)
              ((G.step ⟨n + 1, hm⟩ * μ) • xμ ⟨n + 1, hm⟩)
            rw [energyNorm_smul_of_nonneg _ (mul_nonneg (G.step_nonneg _) hμ)] at htri
            have hfilt : insert ⟨n + 1, hm⟩ (filt n) = filt (n + 1) := by
              ext j; simp only [filt, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                true_and, Fin.ext_iff]; omega
            have hsum_split : ∑ j ∈ filt (n + 1), G.step j * energyNorm red.E₁₁ (xμ j) =
                G.step ⟨n + 1, hm⟩ * energyNorm red.E₁₁ (xμ ⟨n + 1, hm⟩) +
                  ∑ j ∈ filt n, G.step j * energyNorm red.E₁₁ (xμ j) := by
              rw [← hfilt, Finset.sum_insert (by simp [filt])]
            have hih := ih (by omega)
            rw [hsum_split]; linarith only [hc1.trans htri, hih]
        intro m hm
        exact (hstrong m hm).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun j =>
            mul_nonneg (G.step_nonneg j) (energyNorm_nonneg _ _)) hμ)
      let W_E : ℝ := ∑ j : Fin N, G.step j * energyNormSq red.E₁₁ (xμ j)
      let W_2 : ℝ := ∑ j : Fin N, G.step j * ‖xμ j‖ ^ 2
      have hW_E_le : W_E ≤ red.lambdaMaxE * W_2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ =>
          (mul_le_mul_of_nonneg_left (red.energyNormSq_le_lambdaMaxE (xμ j))
            (G.step_nonneg j)).trans_eq (by ring)
      have hsq_to_norm : ∀ v : StateVec r,
          ‖v‖ ^ 2 ≤ (1 / red.lambdaMinE) * energyNormSq red.E₁₁ v := fun v => by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hlmin_pos]
        linarith only [red.lambdaMinE_mul_norm_sq_le v]
      have he_E_sq : ∀ i : Fin N, energyNormSq red.E₁₁ (e i) ≤ μ ^ 2 * T * W_E := fun i => by
        have h2 : energyNormSq red.E₁₁ (e i) ≤
            (μ * ∑ j : Fin N, G.step j * energyNorm red.E₁₁ (xμ j)) ^ 2 := by
          rw [← energyNorm_sq red.posDef_E₁₁.posSemidef]
          exact pow_le_pow_left₀ (energyNorm_nonneg _ _) (hsum_step i.val i.isLt) 2
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun j => Real.sqrt (G.step j))
          (fun j => Real.sqrt (G.step j) * energyNorm red.E₁₁ (xμ j))
        have hL : ∑ j : Fin N, Real.sqrt (G.step j) *
            (Real.sqrt (G.step j) * energyNorm red.E₁₁ (xμ j)) =
            ∑ j : Fin N, G.step j * energyNorm red.E₁₁ (xμ j) :=
          Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (G.step_nonneg j)]
        have hR1 : ∑ j : Fin N, (Real.sqrt (G.step j)) ^ 2 = T :=
          (Finset.sum_congr rfl fun j _ => Real.sq_sqrt (G.step_nonneg j)).trans G.sum_steps
        have hR2 : ∑ j : Fin N, (Real.sqrt (G.step j) * energyNorm red.E₁₁ (xμ j)) ^ 2 = W_E :=
          Finset.sum_congr rfl fun j _ => by
            rw [mul_pow, Real.sq_sqrt (G.step_nonneg j), energyNorm_sq red.posDef_E₁₁.posSemidef]
        rw [hL, hR1, hR2] at hcs0; rw [mul_pow] at h2
        exact h2.trans ((mul_le_mul_of_nonneg_left hcs0 (sq_nonneg μ)).trans_eq (by ring))
      have he_norm_sq : ∀ i : Fin N, ‖e i‖ ^ 2 ≤ κ2 * μ ^ 2 * T * W_2 := fun i =>
        (hsq_to_norm (e i)).trans ((mul_le_mul_of_nonneg_left ((he_E_sq i).trans
          (mul_le_mul_of_nonneg_left hW_E_le (mul_nonneg (sq_nonneg μ) hT_nn)))
          (one_div_nonneg.mpr hlmin_pos.le)).trans_eq (by dsimp only [κ2]; ring))
      let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      have hterm1 : ‖xk iLast‖ ^ 2 ≤ (1 + μ) * ‖xμ iLast‖ ^ 2 +
          (1 + μ⁻¹) * (κ2 * μ ^ 2 * T * W_2) := by
        rw [show xk iLast = xμ iLast + e iLast by simp [e]]
        exact (param_young_norm_sq (xμ iLast) (e iLast) hμ_pos).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he_norm_sq iLast) hinv_nn))
      have hterm2 : ∑ i : Fin N, G.step i * ‖xk i‖ ^ 2 ≤
          (1 + μ) * W_2 + (1 + μ⁻¹) * (κ2 * μ ^ 2 * T ^ 2 * W_2) := by
        have hsum_e : ∑ i : Fin N, G.step i * ‖e i‖ ^ 2 ≤ κ2 * μ ^ 2 * T ^ 2 * W_2 := by
          have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
            mul_le_mul_of_nonneg_left (he_norm_sq i) (G.step_nonneg i)
          rw [← Finset.sum_mul, G.sum_steps] at h1; exact h1.trans_eq (by ring)
        have hpt := sum_weighted_young Finset.univ G.step (fun i _ => G.step_nonneg i) xμ e hμ_pos
        rw [Finset.sum_congr rfl fun i _ => by rw [show xμ i + e i = xk i by simp [e]]] at hpt
        exact hpt.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_e hinv_nn))
      have hterm3 : ∑ i : Fin (N - 1), ‖xk ⟨i.val + 1, by omega⟩ - xk ⟨i.val, by omega⟩‖ ^ 2 ≤
          (1 + μ) * ∑ i : Fin (N - 1), ‖xμ ⟨i.val + 1, by omega⟩ - xμ ⟨i.val, by omega⟩‖ ^ 2 +
            (1 + μ⁻¹) * (2 * κ2 * μ ^ 2 * (κ2 * C_S ^ 2 * T ^ 3 + T) * W_2) := by
        have hd_bound : ∀ i : Fin (N - 1),
            ‖e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩‖ ^ 2 ≤
              2 * G.step ⟨i.val + 1, by omega⟩ ^ 2 * κ2 ^ 2 * C_S ^ 2 * μ ^ 2 * T * W_2 +
                2 * G.step ⟨i.val + 1, by omega⟩ ^ 2 * κ2 * μ ^ 2 *
                  ‖xμ ⟨i.val + 1, by omega⟩‖ ^ 2 := by
          intro i; let i1 : Fin N := ⟨i.val + 1, by omega⟩; let i0 : Fin N := ⟨i.val, by omega⟩
          have hr1 := he_rec i1
          simp only [i1, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hr1
          have hdiff : e i1 - e i0 =
              matApply (P i1 - 1) (e i0) + (G.step i1 * μ) • matApply (P i1) (xμ i1) := by
            rw [hr1, matApply_add, matApply_smul, matApply_sub_matrix, matApply_one]; abel
          have hPsub : matApply (P i1 - 1) (e i0) =
              -(G.step i1) • matApply (P i1) (matApply (red.E₁₁⁻¹ * red.S) (e i0)) := by
            dsimp only [P]
            rw [primalStepContraction_sub_one red (G.step_nonneg i1), matApply_smul_matrix,
              matApply_mul]
          have hP_norm : ∀ w : StateVec r, ‖matApply (P i1) w‖ ^ 2 ≤ κ2 * ‖w‖ ^ 2 := fun w => by
            have hn1 := hsq_to_norm (matApply (P i1) w)
            have hn2 := energyNormSq_primalStepContraction_le red (G.step_nonneg i1) w
            have hn3 := red.energyNormSq_le_lambdaMaxE w
            refine (hn1.trans (mul_le_mul_of_nonneg_left (hn2.trans hn3)
              (one_div_nonneg.mpr hlmin_pos.le))).trans_eq (by dsimp only [κ2]; ring)
          have hS_norm : ‖matApply (red.E₁₁⁻¹ * red.S) (e i0)‖ ^ 2 ≤ C_S ^ 2 * ‖e i0‖ ^ 2 := by
            rw [matApply_def]; change ‖S_op (e i0)‖ ^ 2 ≤ C_S ^ 2 * ‖e i0‖ ^ 2
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (S_op.le_opNorm _) 2
          have hA : ‖matApply (P i1 - 1) (e i0)‖ ^ 2 ≤
              G.step i1 ^ 2 * κ2 ^ 2 * C_S ^ 2 * μ ^ 2 * T * W_2 := by
            rw [hPsub, norm_smul, norm_neg, Real.norm_of_nonneg (G.step_nonneg i1), mul_pow]
            have hn := (hP_norm _).trans (mul_le_mul_of_nonneg_left
              (hS_norm.trans (mul_le_mul_of_nonneg_left (he_norm_sq i0) (sq_nonneg C_S))) hκ2_nn)
            exact (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans_eq (by ring)
          have hB : ‖(G.step i1 * μ) • matApply (P i1) (xμ i1)‖ ^ 2 ≤
              G.step i1 ^ 2 * κ2 * μ ^ 2 * ‖xμ i1‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (G.step_nonneg i1) hμ), mul_pow]
            exact (mul_le_mul_of_nonneg_left (hP_norm (xμ i1)) (sq_nonneg _)).trans_eq (by ring)
          rw [hdiff]; exact (two_mul_norm_add_sq _ _).trans (by linarith only [hA, hB])
        have hsum_k_sq := sum_shift_step_sq_le G
        have hsum_wx := sum_shift_step_sq_mul_le G (fun j => ‖xμ j‖ ^ 2) (fun j => sq_nonneg _)
        have hW2_nn : 0 ≤ W_2 := Finset.sum_nonneg fun j _ =>
          mul_nonneg (G.step_nonneg j) (sq_nonneg _)
        have hsum_d : ∑ i : Fin (N - 1), ‖e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩‖ ^ 2 ≤
            2 * κ2 * μ ^ 2 * (κ2 * C_S ^ 2 * T ^ 3 + T) * W_2 := by
          refine (Finset.sum_le_sum fun i _ => hd_bound i).trans ?_
          rw [Finset.sum_add_distrib,
            show (∑ i : Fin (N - 1), 2 * G.step ⟨i.val + 1, by omega⟩ ^ 2 *
                κ2 ^ 2 * C_S ^ 2 * μ ^ 2 * T * W_2) =
              (∑ i : Fin (N - 1), G.step ⟨i.val + 1, by omega⟩ ^ 2) *
                (2 * κ2 ^ 2 * C_S ^ 2 * μ ^ 2 * T * W_2) from
              by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring,
            show (∑ i : Fin (N - 1), 2 * G.step ⟨i.val + 1, by omega⟩ ^ 2 * κ2 * μ ^ 2 *
                ‖xμ ⟨i.val + 1, by omega⟩‖ ^ 2) =
              (2 * κ2 * μ ^ 2) * ∑ i : Fin (N - 1),
                G.step ⟨i.val + 1, by omega⟩ ^ 2 * ‖xμ ⟨i.val + 1, by omega⟩‖ ^ 2 from
              by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
          exact (add_le_add (mul_le_mul_of_nonneg_right hsum_k_sq (by positivity))
            (mul_le_mul_of_nonneg_left hsum_wx (by positivity))).trans_eq (by ring)
        have hpt := sum_weighted_young Finset.univ (fun _ : Fin (N - 1) => (1 : ℝ))
          (fun _ _ => zero_le_one)
          (fun i => xμ ⟨i.val + 1, by omega⟩ - xμ ⟨i.val, by omega⟩)
          (fun i => e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩) hμ_pos
        have hcongr : ∀ i : Fin (N - 1),
            (xμ ⟨i.val + 1, by omega⟩ - xμ ⟨i.val, by omega⟩) +
              (e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩) =
            xk ⟨i.val + 1, by omega⟩ - xk ⟨i.val, by omega⟩ := fun i => by simp only [e]; abel
        simp only [one_mul, hcongr] at hpt
        exact hpt.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_d hinv_nn))
      have hW2_le : W_2 ≤ primalDiscreteNormSq G hN xμ :=
        sum_step_norm_sq_le_primalDiscreteNormSq G hN xμ
      have hcomb : primalDiscreteNormSq G hN xk ≤
          (1 + μ) * primalDiscreteNormSq G hN xμ + μ * (1 + μ) * K * W_2 := by
        rw [primalDiscreteNormSq_def, primalDiscreteNormSq_def]
        have h1 : (1 + μ⁻¹) * (κ2 * μ ^ 2 * T * W_2) +
            (1 + μ⁻¹) * (2 * κ2 * μ ^ 2 * (κ2 * C_S ^ 2 * T ^ 3 + T) * W_2) +
            (1 + μ⁻¹) * (κ2 * μ ^ 2 * T ^ 2 * W_2) = μ * (1 + μ) * K * W_2 := by
          dsimp only [K]; rw [hT_eq]; field_simp [hμ_pos.ne']; ring
        linarith only [add_le_add (add_le_add hterm1 hterm3) hterm2, h1]
      have hK_prod_nn : 0 ≤ μ * (1 + μ) * K :=
        mul_nonneg (mul_nonneg hμ (by linarith only [hμ])) hK_nn
      exact hcomb.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hW2_le hK_prod_nn)).trans_eq
        (by dsimp only [c]; ring))

/-! ### 4. Lemma 3.4: Discrete Primal Stability (`lem:stability`) -/

private theorem sum_sub_prev {r N : ℕ} (hN : 0 < N) (f : StateVec r → ℝ) (x : DiscreteSpace N r)
    (x₀ : StateVec r) :
    ∑ i : Fin N, (f (x i) - f (if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else x₀)) =
      f (x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) - f x₀ := by
  let g : ℕ → ℝ := fun k => if hk : k = 0 then f x₀ else
    if hlt : k - 1 < N then f (x ⟨k - 1, hlt⟩) else 0
  let step : ℕ → ℝ := fun k => if hk : k < N then
    f (x ⟨k, hk⟩) - f (if h : 0 < k then x ⟨k - 1, by omega⟩ else x₀) else 0
  have h1 : ∑ i : Fin N, (f (x i) - f (if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else x₀)) =
      ∑ i : Fin N, step i.val := Finset.sum_congr rfl fun i _ => by simp [step, i.isLt]
  have h2 : ∑ k ∈ Finset.range N, step k = ∑ k ∈ Finset.range N, (g (k + 1) - g k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hsucc : g (k + 1) = f (x ⟨k, hkN⟩) := by simp [g, hkN]
    simp only [step, hkN, ↓reduceDIte, hsucc]
    cases k with
    | zero => simp [g]
    | succ m =>
      have hmN : m < N := by omega
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, g, Nat.succ_ne_zero, hmN]
  rw [h1, Fin.sum_univ_eq_sum_range step, h2, Finset.sum_range_sub g N]
  have hlt : N - 1 < N := Nat.sub_lt hN Nat.one_pos
  simp [g, hN.ne', hlt]

private theorem sum_energyNormSq_sub_prev_ge {r N : ℕ} (hN : 0 < N)
    {E₁₁ : Matrix (Fin r) (Fin r) ℝ} (hE : E₁₁.PosSemidef) (x : DiscreteSpace N r)
    (x₀ : StateVec r) :
    ∑ i : Fin (N - 1), energyNormSq E₁₁ (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) ≤
      ∑ i : Fin N, energyNormSq E₁₁
        (x i - if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else x₀) := by
  let g : Fin N → ℝ := fun i =>
    energyNormSq E₁₁ (x i - if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else x₀)
  let idx : Fin (N - 1) → Fin N := fun i => ⟨i.val + 1, by omega⟩
  have hinj : Function.Injective idx := fun a b hab =>
    Fin.ext (by have h := congrArg Fin.val hab; dsimp only [idx] at h; omega)
  have hcongr : ∑ i : Fin (N - 1),
      energyNormSq E₁₁ (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) =
      ∑ i : Fin (N - 1), g (idx i) :=
    Finset.sum_congr rfl fun i _ => by
      simp only [g, idx, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
  rw [hcongr]
  exact sum_comp_le_of_inj idx hinj g fun _ => energyNormSq_nonneg hE _

private theorem sum_energy_telescope_le {r N : ℕ} (hN : 0 < N)
    (P : Matrix (Fin r) (Fin r) ℝ) (hP : P.PosSemidef)
    (x : DiscreteSpace N r) (x₀ : StateVec r) :
    energyNormSq P (x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) - energyNormSq P x₀ +
        ∑ i : Fin (N - 1),
          energyNormSq P (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) ≤
      ∑ i : Fin N, (energyNormSq P (x i) -
        energyNormSq P (if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else x₀) +
        energyNormSq P (x i - if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else x₀)) := by
  rw [Finset.sum_add_distrib, sum_sub_prev hN (energyNormSq P) x x₀]
  exact add_le_add le_rfl (sum_energyNormSq_sub_prev_ge hN hP x x₀)

private theorem memLp_sub_fun {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {f g : ℝ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun t => f t - g t) 2 μ :=
  hf.sub hg

private theorem memLp_norm_sq_of_memLp_two {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Set.Ioc a b))) :
    IntegrableOn (fun t => ‖f t‖ ^ 2) (Set.Ioc a b) volume := by
  have h : (fun t => ‖f t‖ ^ 2) = fun t => ‖f t‖ * ‖f t‖ := funext fun t => sq _
  rw [IntegrableOn, h]
  exact hf.norm.integrable_mul hf.norm

private theorem intervalIntegrable_of_integrableOn_sub {E : Type*} [NormedAddCommGroup E]
    {a b c d : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Set.Ioc a b) volume)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f volume c d :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hac.trans (hcd.trans hdb))).mpr hf).mono_set
    (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hac (hcd.trans hdb))
      (Set.mem_uIcc_of_le (hac.trans hcd) hdb))

private theorem inner_intervalIntegral_le_young {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → StateVec r} (hF : IntervalIntegrable F volume a b)
    (hF2 : IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume a b)
    {β : ℝ} (hβ : 0 < β) (v : StateVec r) :
    ⟪∫ t in a..b, F t, v⟫_ℝ ≤
      (1 / (2 * β)) * (∫ t in a..b, ‖F t‖ ^ 2) + (β / 2) * (b - a) * ‖v‖ ^ 2 := by
  have h_eq : (fun t => ⟪F t, v⟫_ℝ) = fun t => (innerSL ℝ v) (F t) :=
    funext fun t => real_inner_comm _ _
  have hpull : ⟪∫ t in a..b, F t, v⟫_ℝ = ∫ t in a..b, ⟪F t, v⟫_ℝ := by
    rw [real_inner_comm, h_eq]; exact ((innerSL ℝ v).intervalIntegral_comp_comm hF).symm
  have hint_in : IntervalIntegrable (fun t => ⟪F t, v⟫_ℝ) volume a b := by
    rw [h_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
    exact (innerSL ℝ v).integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hF)
  have hint_rhs : IntervalIntegrable
      (fun t => (1 / (2 * β)) * ‖F t‖ ^ 2 + (β / 2) * ‖v‖ ^ 2) volume a b :=
    (hF2.const_mul _).add intervalIntegrable_const
  have hmono : ∫ t in a..b, ⟪F t, v⟫_ℝ ≤
      ∫ t in a..b, ((1 / (2 * β)) * ‖F t‖ ^ 2 + (β / 2) * ‖v‖ ^ 2) := by
    refine intervalIntegral.integral_mono_ae_restrict hab hint_in hint_rhs
      (Filter.Eventually.of_forall fun t => ?_)
    have hsq : 0 ≤ (‖F t‖ - β * ‖v‖) ^ 2 := sq_nonneg _
    have hdiv : ‖F t‖ * ‖v‖ ≤ (‖F t‖ ^ 2 + β ^ 2 * ‖v‖ ^ 2) / (2 * β) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hsq])
    exact (real_inner_le_norm (F t) v).trans (hdiv.trans_eq (by field_simp [hβ.ne']))
  rw [hpull]; refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_add (hF2.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Discrete stability estimate for the shifted primal dG(0) scheme
(`lem:stability` proof, Step 4). -/
theorem shifted_primal_stability {r N : ℕ} (hr : 0 < r) (hN : 0 < N)
    {red : ReducedPHSystem r} {T : ℝ} {G : TimeGrid N T} {μ : ℝ} (hμ : 0 ≤ μ)
    (hβ : 0 < red.alpha + μ * red.lambdaMinE) {x₁₀ : StateVec r} {F : ℝ → StateVec r}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T))) {xμ : DiscreteSpace N r}
    (hxμ : IsShiftedPrimalDG0Sol red G μ x₁₀ F xμ) :
    primalDiscreteNormSq G hN xμ ≤
      (1 / min (red.alpha + μ * red.lambdaMinE) red.lambdaMinE) *
        ((1 / (red.alpha + μ * red.lambdaMinE)) * (∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) +
          energyNormSq red.E₁₁ x₁₀) := by
  set β : ℝ := red.alpha + μ * red.lambdaMinE
  have hF_i : ∀ i : Fin N, IntervalIntegrable F volume (G.nodes i.castSucc) (G.nodes i.succ) :=
    fun i => intervalIntegrable_of_integrableOn_sub (hF.integrable one_le_two)
      (G.node_nonneg i.castSucc) (G.node_le_succ i) (G.node_le_T i.succ)
  have hF2_i : ∀ i : Fin N,
      IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume (G.nodes i.castSucc) (G.nodes i.succ) :=
    fun i => intervalIntegrable_of_integrableOn_sub (memLp_norm_sq_of_memLp_two hF)
      (G.node_nonneg i.castSucc) (G.node_le_succ i) (G.node_le_T i.succ)
  have hlocal : ∀ i : Fin N,
      (1 / 2 : ℝ) * (energyNormSq red.E₁₁ (xμ i) -
          energyNormSq red.E₁₁ (if h : 0 < i.val then xμ ⟨i.val - 1, by omega⟩ else x₁₀) +
          energyNormSq red.E₁₁
            (xμ i - if h : 0 < i.val then xμ ⟨i.val - 1, by omega⟩ else x₁₀)) +
        β * (G.step i * ‖xμ i‖ ^ 2) ≤
      (1 / (2 * β)) * (∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖F t‖ ^ 2) +
        (β / 2) * (G.step i * ‖xμ i‖ ^ 2) := by
    intro i
    set prev : StateVec r := if h : 0 < i.val then xμ ⟨i.val - 1, by omega⟩ else x₁₀
    have hstep := (isShiftedPrimalDG0Sol_iff.mp hxμ) i
    have hrearr : matApply red.E₁₁ (xμ i - prev) +
        G.step i • matApply (red.S + μ • red.E₁₁) (xμ i) =
        ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t := by
      rw [matApply_sub, matApply_add_matrix, matApply_smul_matrix, ← add_sub_right_comm, hstep]
      dsimp only [prev]; abel
    have hinner := congrArg (fun v => ⟪v, xμ i⟫_ℝ) hrearr
    rw [inner_add_left, inner_smul_left, conj_trivial,
      inner_sub_self_eq_energyNormSq red.posDef_E₁₁.isHermitian (xμ i) prev] at hinner
    have hdiss : β * (G.step i * ‖xμ i‖ ^ 2) ≤
        G.step i * ⟪matApply (red.S + μ • red.E₁₁) (xμ i), xμ i⟫_ℝ :=
      (mul_le_mul_of_nonneg_left (red.shifted_coercivity hμ (xμ i)) (G.step_nonneg i)).trans_eq'
        (by ring)
    have hrhs := inner_intervalIntegral_le_young (G.node_le_succ i) (hF_i i) (hF2_i i) hβ (xμ i)
    rw [← TimeGrid.step_def, mul_assoc (β / 2)] at hrhs
    linarith only [hinner, hdiss, hrhs]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlocal i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [G.sum_intervalIntegral hF2_i] at hsum
  have htel := mul_le_mul_of_nonneg_left
    (sum_energy_telescope_le hN red.E₁₁ red.posDef_E₁₁.posSemidef xμ x₁₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [mul_add, mul_sub, Finset.sum_add_distrib] at htel
  have hstep1 :
      (1 / 2 : ℝ) * energyNormSq red.E₁₁ (xμ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) +
        (1 / 2 : ℝ) * ∑ i : Fin (N - 1),
          energyNormSq red.E₁₁ (xμ ⟨i.val + 1, by omega⟩ - xμ ⟨i.val, by omega⟩) +
        (β / 2) * ∑ i : Fin N, G.step i * ‖xμ i‖ ^ 2 ≤
      (1 / (2 * β)) * (∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + (1 / 2 : ℝ) * energyNormSq red.E₁₁ x₁₀ := by
    linarith only [hsum, htel]
  set m : ℝ := min β red.lambdaMinE
  have hm_pos : 0 < m := lt_min hβ (red.lambdaMinE_pos hr)
  have hlow : (m / 2) * primalDiscreteNormSq G hN xμ ≤
      (1 / 2 : ℝ) * energyNormSq red.E₁₁ (xμ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) +
        (1 / 2 : ℝ) * ∑ i : Fin (N - 1),
          energyNormSq red.E₁₁ (xμ ⟨i.val + 1, by omega⟩ - xμ ⟨i.val, by omega⟩) +
        (β / 2) * ∑ i : Fin N, G.step i * ‖xμ i‖ ^ 2 := by
    rw [primalDiscreteNormSq_def]
    have h1 := (mul_le_mul_of_nonneg_right (min_le_right β red.lambdaMinE) (sq_nonneg _)).trans
      (red.lambdaMinE_mul_norm_sq_le (xμ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩))
    have h2 : m * ∑ i : Fin (N - 1),
        ‖xμ ⟨i.val + 1, by omega⟩ - xμ ⟨i.val, by omega⟩‖ ^ 2 ≤
        ∑ i : Fin (N - 1),
          energyNormSq red.E₁₁ (xμ ⟨i.val + 1, by omega⟩ - xμ ⟨i.val, by omega⟩) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_right (min_le_right β red.lambdaMinE) (sq_nonneg _)).trans
          (red.lambdaMinE_mul_norm_sq_le _)
    have h3 := mul_le_mul_of_nonneg_right (min_le_left β red.lambdaMinE)
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        mul_nonneg (G.step_nonneg i) (sq_nonneg ‖xμ i‖))
    linarith only [h1, h2, h3]
  have hcomb := hlow.trans hstep1
  rw [show (1 / (2 * β)) = (1 / 2 : ℝ) * (1 / β) by field_simp] at hcomb
  exact (mul_le_mul_of_nonneg_left (by linarith only [hcomb] : m * primalDiscreteNormSq G hN xμ ≤
      (1 / β) * (∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀)
    (one_div_nonneg.mpr hm_pos.le)).trans_eq' (by field_simp [hm_pos.ne'])

/-- **Lemma 3.4 (`lem:stability`, Eq. (29))**:
Unconditional discrete stability of the primal dG(0) scheme, with `c(μ) → 1` as `μ → 0⁺`
and `c(0) = 1`, uniformly over all grids `G : TimeGrid N T` (`0 < N`), initial states `x₁₀`,
and square-integrable forcings `F`. -/
theorem lemma_primal_stability {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    {T : ℝ} (_hT : 0 ≤ T) :
    ∃ c : ℝ → ℝ, c 0 = 1 ∧ (∀ μ, 0 ≤ μ → 0 ≤ c μ) ∧
      Tendsto c (𝓝[≥] 0) (𝓝 1) ∧
      ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T) (μ : ℝ),
        0 ≤ μ → 0 < red.alpha + μ →
        ∀ (x₁₀ : StateVec r) {F : ℝ → StateVec r},
          MemLp F 2 (volume.restrict (Set.Ioc 0 T)) →
          ∀ (xk : DiscreteSpace N r), IsPrimalDG0Sol red G x₁₀ F xk →
            primalDiscreteNormSq G hN xk ≤
              c μ * (1 / min (red.alpha + μ) red.lambdaMinE) *
                ((1 / (red.alpha + μ)) * (∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) +
                  energyNormSq red.E₁₁ x₁₀) := by
  obtain ⟨c32, hc32_0, hc32_nn, hc32_tend, hc32_bd⟩ := lemma_scaled_to_unscaled hr red T
  have hlmin_pos : 0 < red.lambdaMinE := red.lambdaMinE_pos hr
  by_cases hα : 0 < red.alpha
  · let rRatio : ℝ → ℝ := fun μ => max ((red.alpha + μ) / (red.alpha + μ * red.lambdaMinE)) 1
    let c : ℝ → ℝ := fun μ => c32 μ * (rRatio μ) ^ 2
    have hr0 : rRatio 0 = 1 := by simp [rRatio, hα.ne']
    have hc_tend : Tendsto c (𝓝[≥] 0) (𝓝 1) := by
      have hq : ContinuousAt (fun μ : ℝ => (red.alpha + μ) / (red.alpha + μ * red.lambdaMinE)) 0 :=
        (continuousAt_const.add continuousAt_id).div
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simp [hα.ne'])
      have hqt : Tendsto (fun μ : ℝ => (red.alpha + μ) / (red.alpha + μ * red.lambdaMinE))
          (𝓝[≥] 0) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds (by simpa [hα.ne'] using hq.tendsto)
      simpa [c, rRatio] using hc32_tend.mul ((hqt.max (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
    refine ⟨c, by simp [c, hc32_0, hr0], fun μ hμ => mul_nonneg (hc32_nn μ hμ) (sq_nonneg _),
      hc_tend, fun {N} hN G μ hμ _ x₁₀ F hF xk hxk => ?_⟩
    obtain ⟨xμ, hxμ, _⟩ := existsUnique_shiftedPrimalDG0Sol red G hμ x₁₀ F
    have hβ : 0 < red.alpha + μ * red.lambdaMinE := by positivity
    have hγ : 0 < red.alpha + μ := by positivity
    have h1 := hc32_bd hN G μ hμ x₁₀ F xk xμ hxk hxμ
    have h2 := shifted_primal_stability hr hN hμ hβ hF hxμ
    set β : ℝ := red.alpha + μ * red.lambdaMinE
    set γ : ℝ := red.alpha + μ
    have hR_ge1 : 1 ≤ rRatio μ := le_max_right _ _
    have hR_ge_q : γ / β ≤ rRatio μ := le_max_left _ _
    have houter : 1 / min β red.lambdaMinE ≤ rRatio μ * (1 / min γ red.lambdaMinE) := by
      have hmβ : 0 < min β red.lambdaMinE := lt_min hβ hlmin_pos
      have hmγ : 0 < min γ red.lambdaMinE := lt_min hγ hlmin_pos
      rw [mul_one_div, div_le_div_iff₀ hmβ hmγ, one_mul]
      rcases le_or_gt β red.lambdaMinE with hβl | hlβ
      · rw [min_eq_left hβl]
        exact (min_le_left _ _).trans ((le_of_eq (by field_simp [hβ.ne'])).trans
          (mul_le_mul_of_nonneg_right hR_ge_q hβ.le))
      · rw [min_eq_right hlβ.le]
        exact (min_le_right _ _).trans ((one_mul _).symm.le.trans
          (mul_le_mul_of_nonneg_right hR_ge1 hlmin_pos.le))
    have hI_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2 :=
      intervalIntegral.integral_nonneg G.T_nonneg fun t _ => sq_nonneg _
    have hE0_nn : 0 ≤ energyNormSq red.E₁₁ x₁₀ := energyNormSq_nonneg red.posDef_E₁₁.posSemidef x₁₀
    have hinner : (1 / β) * (∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀ ≤
        rRatio μ * ((1 / γ) * (∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) := by
      have hq : 1 / β ≤ rRatio μ * (1 / γ) :=
        (le_of_eq (by field_simp [hγ.ne'] : 1 / β = (γ / β) * (1 / γ))).trans
          (mul_le_mul_of_nonneg_right hR_ge_q (one_div_nonneg.mpr hγ.le))
      nlinarith only [hq, hI_nn, hE0_nn, hR_ge1]
    have hcomb := h2.trans (mul_le_mul houter hinner (by positivity) (by positivity))
    exact h1.trans
      ((mul_le_mul_of_nonneg_left hcomb (hc32_nn μ hμ)).trans_eq (by dsimp only [c]; ring))
  · have hα0 : red.alpha = 0 := le_antisymm (not_lt.mp hα) red.alpha_nonneg
    let M : ℝ := max (c32 1) 1 * (1 / red.lambdaMinE) * max (1 / red.lambdaMinE) 1
    have hM_pos : 0 < M := by positivity
    let mLow : ℝ → ℝ := fun μ => min (1 / (min μ red.lambdaMinE * μ)) (1 / min μ red.lambdaMinE)
    let c : ℝ → ℝ := fun μ => if μ ≤ 0 then 1 else max (M / mLow μ) 1
    have hc_tend : Tendsto c (𝓝[≥] 0) (𝓝 1) := by
      let δ : ℝ := min red.lambdaMinE (min (1 : ℝ) (1 / M))
      have hδ_pos : 0 < δ := lt_min hlmin_pos (lt_min zero_lt_one (one_div_pos.mpr hM_pos))
      have hev : c =ᶠ[𝓝[≥] 0] fun _ => 1 := by
        filter_upwards [Ico_mem_nhdsGE hδ_pos] with μ hμ
        rcases eq_or_lt_of_le hμ.1 with rfl | hμ_pos
        · simp [c]
        · have hmLow_eq : mLow μ = 1 / μ := by
            dsimp only [mLow]; rw [min_eq_left (hμ.2.le.trans (min_le_left _ _))]
            exact min_eq_right (one_div_le_one_div_of_le (mul_pos hμ_pos hμ_pos)
              (mul_le_of_le_one_right hμ_pos.le
                (hμ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))))
          have hdiv_le : M / mLow μ ≤ 1 := by
            rw [hmLow_eq, div_le_one (one_div_pos.mpr hμ_pos)]
            exact (le_one_div hM_pos hμ_pos).mpr
              (hμ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
          simp [c, not_le.mpr hμ_pos, hdiv_le]
      exact tendsto_const_nhds.congr' hev.symm
    refine ⟨c, by simp [c], fun μ _ => by dsimp only [c]; split_ifs <;> positivity, hc_tend,
      fun {N} hN G μ hμ hαμ x₁₀ F hF xk hxk => ?_⟩
    rw [hα0, zero_add] at hαμ ⊢
    obtain ⟨x1, hx1, _⟩ := existsUnique_shiftedPrimalDG0Sol red G zero_le_one x₁₀ F
    have hbd1 := hc32_bd hN G 1 zero_le_one x₁₀ F xk x1 hxk hx1
    have hβ1 : 0 < red.alpha + 1 * red.lambdaMinE := by
      rw [hα0, zero_add, one_mul]; exact hlmin_pos
    have hst1 := shifted_primal_stability hr hN zero_le_one hβ1 hF hx1
    rw [hα0, zero_add, one_mul, min_self] at hst1
    have hI_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2 :=
      intervalIntegral.integral_nonneg G.T_nonneg fun t _ => sq_nonneg _
    have hE0_nn : 0 ≤ energyNormSq red.E₁₁ x₁₀ := energyNormSq_nonneg red.posDef_E₁₁.posSemidef x₁₀
    have hM_bd : primalDiscreteNormSq G hN xk ≤
        M * ((∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) := by
      have h1 : (1 / red.lambdaMinE) * (∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀ ≤
          max (1 / red.lambdaMinE) 1 *
            ((∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) := by
        nlinarith only [le_max_left (1 / red.lambdaMinE) 1,
          le_max_right (1 / red.lambdaMinE) 1, hI_nn, hE0_nn]
      have h0 : c32 1 * primalDiscreteNormSq G hN x1 ≤
          max (c32 1) 1 * (1 / red.lambdaMinE * (max (1 / red.lambdaMinE) 1 *
            ((∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀))) :=
        (mul_le_mul (le_max_left (c32 1) 1) hst1 (primalDiscreteNormSq_nonneg G hN x1)
          (by positivity)).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hlmin_pos.le)) (by positivity))
      exact hbd1.trans (h0.trans_eq (by dsimp only [M]; ring))
    have hm_min : 0 < min μ red.lambdaMinE := lt_min hαμ hlmin_pos
    have hmLow_pos : 0 < mLow μ :=
      lt_min (one_div_pos.mpr (mul_pos hm_min hαμ)) (one_div_pos.mpr hm_min)
    have hM_le_cm : M ≤ c μ * mLow μ := (div_le_iff₀ hmLow_pos).mp (by
      dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hαμ))]
      exact le_max_left _ _)
    have hmLow_bd : mLow μ * ((∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) ≤
        (1 / min μ red.lambdaMinE) *
          ((1 / μ) * (∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) := by
      nlinarith only [(min_le_left _ (1 / min μ red.lambdaMinE)).trans_eq (by ring :
        1 / (min μ red.lambdaMinE * μ) = (1 / min μ red.lambdaMinE) * (1 / μ)),
        (min_le_right _ _ : mLow μ ≤ 1 / min μ red.lambdaMinE), hI_nn, hE0_nn]
    refine hM_bd.trans ((mul_le_mul_of_nonneg_right hM_le_cm (add_nonneg hI_nn hE0_nn)).trans ?_)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hmLow_bd
      (by dsimp only [c]; split_ifs <;> positivity)).trans_eq (by ring)

/-- **Time-horizon uniform primal stability when `α > 0` (Lemma 3.4, `μ = 0`, `c = 1`)**. -/
theorem lemma_primal_stability_uniform_of_alpha_pos {r N : ℕ} (hr : 0 < r) (hN : 0 < N)
    {red : ReducedPHSystem r} (hα : 0 < red.alpha) {T : ℝ} (G : TimeGrid N T)
    (x₁₀ : StateVec r) {F : ℝ → StateVec r}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T))) (xk : DiscreteSpace N r)
    (hxk : IsPrimalDG0Sol red G x₁₀ F xk) :
    primalDiscreteNormSq G hN xk ≤
      (1 / min red.alpha red.lambdaMinE) *
        ((1 / red.alpha) * (∫ t in (0 : ℝ)..T, ‖F t‖ ^ 2) + energyNormSq red.E₁₁ x₁₀) := by
  have hβ : 0 < red.alpha + 0 * red.lambdaMinE := by simpa using hα
  simpa using shifted_primal_stability hr hN le_rfl hβ hF
    ((isShiftedPrimalDG0Sol_zero_iff red G x₁₀ F xk).mpr hxk)

/-! ### 5. Lemma 3.5: A Priori `L²` Error Estimates (`lem:apriori`) -/

private theorem timeGrid_zero_T_eq_zero {T : ℝ} (G : TimeGrid 0 T) : T = 0 := by
  rw [← G.node_last, show Fin.last 0 = (0 : Fin 1) from rfl, G.node_zero]

private theorem memLp_discreteEval {r N : ℕ} {T : ℝ} (G : TimeGrid N T)
    (v : DiscreteSpace N r) :
    MemLp (discreteEval G v) 2 (volume.restrict (Set.Ioc 0 T)) := by
  let g : ℝ → StateVec r := fun t =>
    ∑ i : Fin N, Set.indicator (Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ)) (fun _ => v i) t
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 T)) := by
    have hg_pi : g = ∑ i : Fin N,
        Set.indicator (Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ)) (fun _ => v i) := by
      ext t; simp [g]
    rw [hg_pi]
    exact (Finset.stronglyMeasurable_sum Finset.univ fun i _ =>
      stronglyMeasurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
  have heq : Set.EqOn (discreteEval G v) g (Set.Ioc 0 T) := by
    intro t ht
    let S : Finset (Fin (N + 1)) := Finset.univ.filter (fun j => G.nodes j < t)
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.node_zero.symm ▸ ht.1⟩⟩
    let k : Fin (N + 1) := S.max' hS
    have hk_mem : G.nodes k < t := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hk_lt : k.val < N := by
      by_contra hge
      have hlast : k = Fin.last N := Fin.ext (by simp; omega)
      have hTt : T < t := by simpa [hlast, G.node_last] using hk_mem
      linarith only [ht.2, hTt]
    let i : Fin N := ⟨k.val, hk_lt⟩
    have hi_hi : t ≤ G.nodes i.succ := by
      by_contra hgt; push Not at hgt
      have hle : (⟨k.val + 1, by omega⟩ : Fin (N + 1)) ≤ k :=
        S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact absurd hle (by change ¬(k.val + 1 ≤ k.val); omega)
    have hti : t ∈ Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ) := ⟨hk_mem, hi_hi⟩
    rw [discreteEval_eq G v i hti]; dsimp only [g]
    rw [Finset.sum_eq_single i (fun j _ hji => ?_)
      (fun hm => (hm (Finset.mem_univ i)).elim)]
    · simp [Set.indicator_of_mem hti]
    · have hnot : t ∉ Set.Ioc (G.nodes j.castSucc) (G.nodes j.succ) := fun htj => by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hik : G.nodes i.castSucc = G.nodes k := congrArg G.nodes (Fin.ext rfl)
          linarith only [G.strictMono.monotone (show j.succ ≤ i.castSucc by
            change j.val + 1 ≤ i.val; omega), htj.2, hk_mem, hik]
        · linarith only [G.strictMono.monotone (show i.succ ≤ j.castSucc by
            change i.val + 1 ≤ j.val; omega), htj.1, hi_hi]
      simp [Set.indicator_of_notMem hnot]
  refine MemLp.of_bound (hmeas.congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
    fun t ht => (heq ht).symm)) (∑ i : Fin N, ‖v i‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [heq ht]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hti : t ∈ Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ)
  · simp [Set.indicator_of_mem hti]
  · simp [Set.indicator_of_notMem hti]

private theorem intervalIntegral_sq_ge_sq_integral {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf2 : IntervalIntegrable (fun t => (f t) ^ 2) volume a b)
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hba : 0 < b - a := sub_pos.mpr hlt
    let r : ℝ := (∫ t in a..b, f t) / (b - a)
    have hnn : 0 ≤ ∫ t in a..b, (r ^ 2 - 2 * r * f t + (f t) ^ 2) :=
      intervalIntegral.integral_nonneg hab fun t _ => by nlinarith only [sq_nonneg (r - f t)]
    have heval : ∫ t in a..b, (r ^ 2 - 2 * r * f t + (f t) ^ 2) =
        r ^ 2 * (b - a) - 2 * r * (∫ t in a..b, f t) + ∫ t in a..b, (f t) ^ 2 := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (hf.const_mul _)) hf2,
        intervalIntegral.integral_sub intervalIntegrable_const (hf.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]; ring
    have halg : r ^ 2 * (b - a) - 2 * r * (∫ t in a..b, f t) =
        -((∫ t in a..b, f t) ^ 2 / (b - a)) := by dsimp only [r]; field_simp [hba.ne']; ring
    rw [heval, halg] at hnn
    exact ((div_le_iff₀ hba).mp (by linarith only [hnn])).trans_eq (mul_comm _ _)

private theorem discreteEval_sub_h1_L2_le {r N : ℕ} {T : ℝ} (G : TimeGrid N T)
    {x₁ x₁' : ℝ → StateVec r} (hx₁ : IsH1On 0 T x₁ x₁') :
    ∫ t in (0 : ℝ)..T, ‖discreteEval G (fun j => x₁ (G.nodes j.succ)) t - x₁ t‖ ^ 2 ≤
      G.maxStep ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 := by
  obtain ⟨hx1'_lp, _⟩ := (isH1On_def 0 T x₁ x₁').mp hx₁
  let xEnd : DiscreteSpace N r := fun j => x₁ (G.nodes j.succ)
  have hint_diff2 := memLp_norm_sq_of_memLp_two
    (memLp_sub_fun (memLp_discreteEval G xEnd) (hx₁.memLp G.T_nonneg))
  have hint_x'2 := memLp_norm_sq_of_memLp_two hx1'_lp
  have hint_x' : IntegrableOn (fun t => ‖x₁' t‖) (Set.Ioc 0 T) volume :=
    (hx1'_lp.integrable one_le_two).norm
  have hsplit_lhs := G.sum_intervalIntegral fun i => intervalIntegrable_of_integrableOn_sub
    hint_diff2 (G.node_nonneg i.castSucc) (G.node_le_succ i) (G.node_le_T i.succ)
  have hsplit_rhs := G.sum_intervalIntegral fun i => intervalIntegrable_of_integrableOn_sub
    hint_x'2 (G.node_nonneg i.castSucc) (G.node_le_succ i) (G.node_le_T i.succ)
  rw [← hsplit_lhs, ← hsplit_rhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hab := G.node_le_succ i
  have hi_x'2 := intervalIntegrable_of_integrableOn_sub hint_x'2
    (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ)
  have hi_x' := intervalIntegrable_of_integrableOn_sub hint_x'
    (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ)
  have heq_int : ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖discreteEval G xEnd t - x₁ t‖ ^ 2 =
      ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖x₁ (G.nodes i.succ) - x₁ t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [discreteEval_eq G xEnd i ht]
  rw [heq_int]
  have hi_loc2 : IntervalIntegrable (fun t => ‖x₁ (G.nodes i.succ) - x₁ t‖ ^ 2)
      volume (G.nodes i.castSucc) (G.nodes i.succ) :=
    (((continuousOn_const.sub ((hx₁.continuousOn G.T_nonneg).mono
      (Set.Icc_subset_Icc (G.node_nonneg i.castSucc) (G.node_le_T i.succ)))).norm).pow
      2).intervalIntegrable_of_Icc hab
  have hpt : ∀ t ∈ Set.Icc (G.nodes i.castSucc) (G.nodes i.succ),
      ‖x₁ (G.nodes i.succ) - x₁ t‖ ^ 2 ≤
        G.step i * ∫ s in G.nodes i.castSucc..G.nodes i.succ, ‖x₁' s‖ ^ 2 := by
    intro t ht
    have hsub := hx₁.sub_eq_integral G.T_nonneg
      ⟨(G.node_nonneg i.castSucc).trans ht.1, ht.2.trans (G.node_le_T i.succ)⟩
      ⟨G.node_nonneg i.succ, G.node_le_T i.succ⟩
    have hsq1 : ‖x₁ (G.nodes i.succ) - x₁ t‖ ^ 2 ≤ (∫ s in t..G.nodes i.succ, ‖x₁' s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (by rw [hsub]; exact intervalIntegral.norm_integral_le_integral_norm ht.2) 2
    have hsub_uicc := Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht.1 ht.2) Set.right_mem_uIcc
    have hcs := intervalIntegral_sq_ge_sq_integral ht.2 (hi_x'2.mono_set hsub_uicc)
      (hi_x'.mono_set hsub_uicc)
    have hmon : ∫ s in t..G.nodes i.succ, ‖x₁' s‖ ^ 2 ≤
        ∫ s in G.nodes i.castSucc..G.nodes i.succ, ‖x₁' s‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi_x'2)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hs => Set.Ioc_subset_Ioc_left ht.1 hs)
    exact (hsq1.trans hcs).trans (mul_le_mul (by rw [TimeGrid.step_def]; linarith only [ht.1])
      hmon (intervalIntegral.integral_nonneg ht.2 fun _ _ => sq_nonneg _) (G.step_nonneg i))
  have hint_mono := intervalIntegral.integral_mono_on hab hi_loc2 intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, ← TimeGrid.step_def] at hint_mono
  exact (hint_mono.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (G.step_nonneg i) (G.step_le_maxStep i) 2)
    (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _))

private theorem primalDG0Sol_error_eq {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) {x₁ x₁' F : ℝ → StateVec r} (hx₁ : IsH1On 0 T x₁ x₁')
    (hode : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) = F t)
    {xk : DiscreteSpace N r} (hxk : IsPrimalDG0Sol red G (x₁ 0) F xk) :
    IsPrimalDG0Sol red G 0
      (fun t => matApply red.S (x₁ t - discreteEval G (fun j => x₁ (G.nodes j.succ)) t))
      (fun i => xk i - x₁ (G.nodes i.succ)) := by
  rw [isPrimalDG0Sol_iff]; intro i
  have hab := G.node_le_succ i
  have hstep := (isPrimalDG0Sol_iff.mp hxk) i
  have hx'i : IntervalIntegrable x₁' volume (G.nodes i.castSucc) (G.nodes i.succ) :=
    (hx₁.intervalIntegrable_deriv G.T_nonneg).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (G.node_nonneg i.castSucc) (G.node_le_T i.castSucc))
        (Set.mem_uIcc_of_le (G.node_nonneg i.succ) (G.node_le_T i.succ)))
  let E_clm := red.E₁₁.toEuclideanLin.toContinuousLinearMap
  have hxi : IntervalIntegrable x₁ volume (G.nodes i.castSucc) (G.nodes i.succ) :=
    ((hx₁.continuousOn G.T_nonneg).mono (Set.Icc_subset_Icc (G.node_nonneg i.castSucc)
      (G.node_le_T i.succ))).intervalIntegrable_of_Icc hab
  have hmatInt : ∀ (M : Matrix (Fin r) (Fin r) ℝ) {f : ℝ → StateVec r},
      IntervalIntegrable f volume (G.nodes i.castSucc) (G.nodes i.succ) →
      IntervalIntegrable (fun t => matApply M (f t)) volume
        (G.nodes i.castSucc) (G.nodes i.succ) := fun M f hf => by
    rw [show (fun t => matApply M (f t)) = fun t => M.toEuclideanLin.toContinuousLinearMap (f t)
      from funext fun t => matApply_def _ _, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact M.toEuclideanLin.toContinuousLinearMap.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf)
  have hEx'i := hmatInt red.E₁₁ hx'i
  have hSxi := hmatInt red.S hxi
  have hF_int : ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t =
      matApply red.E₁₁ (x₁ (G.nodes i.succ) - x₁ (G.nodes i.castSucc)) +
        ∫ t in G.nodes i.castSucc..G.nodes i.succ, matApply red.S (x₁ t) := by
    have hF_ae : ∀ᵐ t ∂volume, t ∈ Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ) →
        F t = matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) :=
      Filter.Eventually.mono ((ae_restrict_iff' measurableSet_Ioc).mp (ae_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc (G.node_nonneg i.castSucc)
          (G.node_le_T i.succ)) le_rfl) hode)) fun t ht hmem => (ht hmem).symm
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_ae measurableSet_Ioc hF_ae,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_add hEx'i hSxi]
    congr 1
    have hcomm := E_clm.intervalIntegral_comp_comm hx'i
    rw [← hx₁.sub_eq_integral G.T_nonneg ⟨G.node_nonneg i.castSucc, G.node_le_T i.castSucc⟩
      ⟨G.node_nonneg i.succ, G.node_le_T i.succ⟩] at hcomm
    simpa [E_clm, matApply_def] using hcomm
  have hGerr_int : ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        matApply red.S (x₁ t - discreteEval G (fun j => x₁ (G.nodes j.succ)) t) =
      (∫ t in G.nodes i.castSucc..G.nodes i.succ, matApply red.S (x₁ t)) -
        G.step i • matApply red.S (x₁ (G.nodes i.succ)) := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [discreteEval_eq G _ i ht, matApply_sub],
      ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_sub hSxi intervalIntegrable_const,
      intervalIntegral.integral_const, TimeGrid.step_def]
  have hprev_eq : (if h : 0 < i.val then
        xk ⟨i.val - 1, by omega⟩ - x₁ (G.nodes (⟨i.val - 1, by omega⟩ : Fin N).succ)
      else (0 : StateVec r)) =
      (if h : 0 < i.val then xk ⟨i.val - 1, by omega⟩ else x₁ 0) - x₁ (G.nodes i.castSucc) := by
    split_ifs with hi
    · rw [show (⟨i.val - 1, by omega⟩ : Fin N).succ = i.castSucc from Fin.ext (by simp; omega)]
    · rw [show i.castSucc = 0 from Fin.ext (by simp [Fin.val_castSucc]; omega),
        G.node_zero, sub_self]
  rw [hprev_eq, hGerr_int]; rw [hF_int] at hstep
  simp only [matApply_sub, smul_sub] at hstep ⊢
  rw [sub_add_eq_add_sub, ← add_sub_assoc, hstep]; abel

private theorem Gerr_L2_le {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r) (G : TimeGrid N T)
    {x₁ x₁' : ℝ → StateVec r} (hx₁ : IsH1On 0 T x₁ x₁') :
    let S_op : StateVec r →L[ℝ] StateVec r := red.S.toEuclideanLin.toContinuousLinearMap
    let G_err : ℝ → StateVec r :=
      fun t => matApply red.S (x₁ t - discreteEval G (fun j => x₁ (G.nodes j.succ)) t)
    MemLp G_err 2 (volume.restrict (Set.Ioc 0 T)) ∧
      ∫ t in (0 : ℝ)..T, ‖G_err t‖ ^ 2 ≤
        ‖S_op‖ ^ 2 * G.maxStep ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 := by
  intro S_op G_err
  let xEnd : DiscreteSpace N r := fun j => x₁ (G.nodes j.succ)
  have hGerr_eq : G_err = fun t => S_op (x₁ t - discreteEval G xEnd t) :=
    funext fun t => matApply_def _ _
  have hmem : MemLp G_err 2 (volume.restrict (Set.Ioc 0 T)) := by
    rw [hGerr_eq]; exact S_op.comp_memLp' ((hx₁.memLp G.T_nonneg).sub (memLp_discreteEval G xEnd))
  refine ⟨hmem, ?_⟩
  have hGerr2 : IntervalIntegrable (fun t => ‖G_err t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le G.T_nonneg).mpr (memLp_norm_sq_of_memLp_two hmem)
  have hdiff2 : IntervalIntegrable (fun t => ‖discreteEval G xEnd t - x₁ t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le G.T_nonneg).mpr
      (memLp_norm_sq_of_memLp_two
        (memLp_sub_fun (memLp_discreteEval G xEnd) (hx₁.memLp G.T_nonneg)))
  have hmono := intervalIntegral.integral_mono G.T_nonneg hGerr2 (hdiff2.const_mul (‖S_op‖ ^ 2))
    fun t => by
      have ht : G_err t = S_op (x₁ t - discreteEval G xEnd t) := congrFun hGerr_eq t
      rw [ht, ← norm_neg (discreteEval G xEnd t - x₁ t), neg_sub, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (S_op.le_opNorm _) 2
  rw [intervalIntegral.integral_const_mul] at hmono
  exact (hmono.trans (mul_le_mul_of_nonneg_left (discreteEval_sub_h1_L2_le G hx₁)
    (sq_nonneg _))).trans_eq (by ring)

private theorem discrete_error_L2_split {r N : ℕ} {T : ℝ} (G : TimeGrid N T)
    {x₁ x₁' : ℝ → StateVec r} (hx₁ : IsH1On 0 T x₁ x₁') (xk : DiscreteSpace N r) :
    ∫ t in (0 : ℝ)..T, ‖discreteEval G xk t - x₁ t‖ ^ 2 ≤
      2 * (∑ i : Fin N, G.step i * ‖xk i - x₁ (G.nodes i.succ)‖ ^ 2) +
        2 * G.maxStep ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 := by
  let xEnd : DiscreteSpace N r := fun j => x₁ (G.nodes j.succ)
  let e : DiscreteSpace N r := fun j => xk j - x₁ (G.nodes j.succ)
  have hint_lhs := memLp_norm_sq_of_memLp_two
    (memLp_sub_fun (memLp_discreteEval G xk) (hx₁.memLp G.T_nonneg))
  have hint_diff := memLp_norm_sq_of_memLp_two
    (memLp_sub_fun (memLp_discreteEval G xEnd) (hx₁.memLp G.T_nonneg))
  have hsum_lhs := G.sum_intervalIntegral fun i => intervalIntegrable_of_integrableOn_sub hint_lhs
    (G.node_nonneg i.castSucc) (G.node_le_succ i) (G.node_le_T i.succ)
  have hsum_diff := G.sum_intervalIntegral fun i => intervalIntegrable_of_integrableOn_sub hint_diff
    (G.node_nonneg i.castSucc) (G.node_le_succ i) (G.node_le_T i.succ)
  have hpt_sum : ∫ t in (0 : ℝ)..T, ‖discreteEval G xk t - x₁ t‖ ^ 2 ≤
      2 * (∑ i : Fin N, G.step i * ‖e i‖ ^ 2) +
        2 * ∫ t in (0 : ℝ)..T, ‖discreteEval G xEnd t - x₁ t‖ ^ 2 := by
    rw [← hsum_lhs, ← hsum_diff, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hab := G.node_le_succ i
    have hx_cont : ContinuousOn x₁ (Set.Icc (G.nodes i.castSucc) (G.nodes i.succ)) :=
      (hx₁.continuousOn G.T_nonneg).mono
        (Set.Icc_subset_Icc (G.node_nonneg i.castSucc) (G.node_le_T i.succ))
    have heq1 : ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖discreteEval G xk t - x₁ t‖ ^ 2 =
        ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖e i + (x₁ (G.nodes i.succ) - x₁ t)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [discreteEval_eq G xk i ht,
          show xk i - x₁ t = e i + (x₁ (G.nodes i.succ) - x₁ t) from by dsimp only [e]; abel]
    have heq2 : ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖discreteEval G xEnd t - x₁ t‖ ^ 2 =
        ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖x₁ (G.nodes i.succ) - x₁ t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [discreteEval_eq G xEnd i ht]
    have hi_loc1 : IntervalIntegrable (fun t => ‖e i + (x₁ (G.nodes i.succ) - x₁ t)‖ ^ 2)
        volume (G.nodes i.castSucc) (G.nodes i.succ) :=
      (((continuousOn_const.add (continuousOn_const.sub hx_cont)).norm).pow
        2).intervalIntegrable_of_Icc hab
    have hi_loc2 : IntervalIntegrable (fun t => ‖x₁ (G.nodes i.succ) - x₁ t‖ ^ 2)
        volume (G.nodes i.castSucc) (G.nodes i.succ) :=
      (((continuousOn_const.sub hx_cont).norm).pow 2).intervalIntegrable_of_Icc hab
    rw [heq1, heq2]
    have hmono := intervalIntegral.integral_mono hab hi_loc1
      (intervalIntegrable_const.add (hi_loc2.const_mul 2))
      (fun t => two_mul_norm_add_sq (e i) (x₁ (G.nodes i.succ) - x₁ t))
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi_loc2.const_mul 2),
      intervalIntegral.integral_const, smul_eq_mul, ← TimeGrid.step_def,
      intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans_eq (by ring)
  linarith only [hpt_sum, discreteEval_sub_h1_L2_le G hx₁]

private theorem apriori_error_sq_of_bound {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) {x₁ x₁' : ℝ → StateVec r} (hx₁ : IsH1On 0 T x₁ x₁')
    (xk : DiscreteSpace N r) {M : ℝ} (hM_nn : 0 ≤ M)
    (hbd : ∑ i : Fin N, G.step i * ‖xk i - x₁ (G.nodes i.succ)‖ ^ 2 ≤
      M * ∫ t in (0 : ℝ)..T, ‖matApply red.S
        (x₁ t - discreteEval G (fun j => x₁ (G.nodes j.succ)) t)‖ ^ 2) :
    ∫ t in (0 : ℝ)..T, ‖discreteEval G xk t - x₁ t‖ ^ 2 ≤
      (Real.sqrt (2 * M * ‖red.S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 2) *
        G.maxStep) ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 := by
  let S_op := red.S.toEuclideanLin.toContinuousLinearMap
  obtain ⟨_, hGerr_int_le⟩ := Gerr_L2_le red G hx₁
  have hC2 : (Real.sqrt (2 * M * ‖S_op‖ ^ 2 + 2)) ^ 2 = 2 * M * ‖S_op‖ ^ 2 + 2 :=
    Real.sq_sqrt (by positivity)
  calc ∫ t in (0 : ℝ)..T, ‖discreteEval G xk t - x₁ t‖ ^ 2
      ≤ 2 * (∑ i : Fin N, G.step i * ‖xk i - x₁ (G.nodes i.succ)‖ ^ 2) +
          2 * G.maxStep ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 :=
        discrete_error_L2_split G hx₁ xk
    _ ≤ 2 * (M * ∫ t in (0 : ℝ)..T, ‖matApply red.S
            (x₁ t - discreteEval G (fun j => x₁ (G.nodes j.succ)) t)‖ ^ 2) +
          2 * G.maxStep ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 := by gcongr
    _ ≤ 2 * (M * (‖S_op‖ ^ 2 * G.maxStep ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2)) +
          2 * G.maxStep ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 := by gcongr
    _ = (Real.sqrt (2 * M * ‖S_op‖ ^ 2 + 2) * G.maxStep) ^ 2 *
          ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 := by rw [mul_pow, hC2]; ring

/-- **Lemma 3.5 (`lem:apriori`, Eq. (30) — squared form)**:
First-order `L²` a priori error estimate for the primal dG(0) discretization. -/
theorem lemma_apriori_error_sq {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ} (G : TimeGrid N T) {x₁ x₁' F : ℝ → StateVec r},
        IsH1On 0 T x₁ x₁' →
        (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
          matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) = F t) →
        ∀ (xk : DiscreteSpace N r), IsPrimalDG0Sol red G (x₁ 0) F xk →
          ∫ t in (0 : ℝ)..T, ‖discreteEval G xk t - x₁ t‖ ^ 2 ≤
            (C * G.maxStep) ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 := by
  obtain ⟨c, _, hc_nn, _, hc_bd⟩ := lemma_primal_stability hr red hT
  let S_op : StateVec r →L[ℝ] StateVec r := red.S.toEuclideanLin.toContinuousLinearMap
  let M_stab : ℝ := c 1 * (1 / min (red.alpha + 1) red.lambdaMinE) * (1 / (red.alpha + 1))
  have hM_nn : 0 ≤ M_stab := mul_nonneg (mul_nonneg (hc_nn 1 zero_le_one)
    (one_div_nonneg.mpr (le_min (by linarith only [red.alpha_nonneg])
      (red.lambdaMinE_pos hr).le))) (one_div_nonneg.mpr (by linarith only [red.alpha_nonneg]))
  refine ⟨Real.sqrt (2 * M_stab * ‖S_op‖ ^ 2 + 2), Real.sqrt_pos.mpr (by positivity),
    fun {N} G x₁ x₁' F hx₁ hode xk hxk => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [timeGrid_zero_T_eq_zero G]
  · let e : DiscreteSpace N r := fun j => xk j - x₁ (G.nodes j.succ)
    obtain ⟨hGerr_mem, _⟩ := Gerr_L2_le red G hx₁
    have hstab := hc_bd hN G 1 zero_le_one (by linarith only [red.alpha_nonneg]) 0 hGerr_mem e
      (primalDG0Sol_error_eq red G hx₁ hode hxk)
    rw [energyNormSq_zero, add_zero] at hstab
    exact apriori_error_sq_of_bound red G hx₁ xk hM_nn
      ((sum_step_norm_sq_le_primalDiscreteNormSq G hN e).trans
        (hstab.trans_eq (by dsimp only [M_stab]; ring)))

/-- **Lemma 3.5 (`lem:apriori`, Eq. (30) — `L²` norm form)**:
`√(∫₀ᵀ ‖x_k - x₁‖²) ≤ C * k * √(∫₀ᵀ ‖x₁'‖²)` where `k = max_i k_i`. -/
theorem lemma_apriori_error {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ} (G : TimeGrid N T) {x₁ x₁' F : ℝ → StateVec r},
        IsH1On 0 T x₁ x₁' →
        (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
          matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) = F t) →
        ∀ (xk : DiscreteSpace N r), IsPrimalDG0Sol red G (x₁ 0) F xk →
          Real.sqrt (∫ t in (0 : ℝ)..T, ‖discreteEval G xk t - x₁ t‖ ^ 2) ≤
            C * G.maxStep * Real.sqrt (∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2) := by
  obtain ⟨C, hC, hsq⟩ := lemma_apriori_error_sq hr red hT
  refine ⟨C, hC, fun {N} G x₁ x₁' F hx₁ hode xk hxk => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [timeGrid_zero_T_eq_zero G]
  · have hCk_nn := mul_nonneg hC.le ((G.step_nonneg ⟨0, hN⟩).trans (G.step_le_maxStep ⟨0, hN⟩))
    have h2 := Real.sqrt_le_sqrt (hsq G hx₁ hode xk hxk)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCk_nn] at h2

private theorem lyapunov_posDef_of_hurwitz {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHurwitzStable) :
    ∃ P : Matrix (Fin r) (Fin r) ℝ, P.PosDef ∧ P * A + Aᵀ * P = -1 := by
  have hAt : Aᵀ.IsHurwitzStable := hA.transpose
  let I_sym : Matrix.symMatrixSubmodule (Fin r) ℝ := ⟨1, Matrix.isSymm_one⟩
  let P_sym : Matrix.symMatrixSubmodule (Fin r) ℝ :=
    -(Ring.inverse (Matrix.lyapunovSymCLM Aᵀ) I_sym)
  have hP_psd : P_sym.1.PosSemidef :=
    (Matrix.isPositiveSymOp_neg_ringInverse_lyapunovSymCLM hAt) I_sym Matrix.PosSemidef.one
  have hlyap_eq : P_sym.1 * A + Aᵀ * P_sym.1 = -1 := by
    have hmul : Matrix.lyapunovSymCLM Aᵀ (-P_sym) = I_sym := by
      simpa [ContinuousLinearMap.mul_def, P_sym] using congrArg
        (fun g : Matrix.symMatrixSubmodule (Fin r) ℝ →L[ℝ]
            Matrix.symMatrixSubmodule (Fin r) ℝ => g I_sym)
        (Ring.mul_inverse_cancel (Matrix.lyapunovSymCLM Aᵀ)
          (Matrix.isUnit_lyapunovSymCLM_of_isHurwitzStable hAt))
    have hcoe := congrArg (fun X : Matrix.symMatrixSubmodule (Fin r) ℝ => X.1)
      (by simpa [map_neg, neg_eq_iff_eq_neg] using hmul : Matrix.lyapunovSymCLM Aᵀ P_sym = -I_sym)
    rw [Matrix.coe_lyapunovSymCLM_apply, Matrix.transpose_transpose] at hcoe
    exact (add_comm _ _).trans (by simpa [I_sym] using hcoe)
  have hP_pd : P_sym.1.PosDef := by
    refine hP_psd.posDef_iff_mulVec_injective.mpr fun v₁ v₂ hv₁₂ => ?_
    rw [← sub_eq_zero]; set v : Fin r → ℝ := v₁ - v₂
    have hv : P_sym.1 *ᵥ v = 0 := by dsimp only [v]; rw [Matrix.mulVec_sub, hv₁₂, sub_self]
    have hquad : v ⬝ᵥ ((P_sym.1 * A + Aᵀ * P_sym.1) *ᵥ v) = 0 := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, P_sym.2.eq, hv, zero_dotProduct,
        Matrix.mulVec_zero, dotProduct_zero, zero_add]
    simp only [hlyap_eq, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, neg_eq_zero] at hquad
    change ∑ j : Fin r, v j * v j = 0 at hquad
    ext i; rw [Pi.zero_apply, ← mul_self_eq_zero]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).mp hquad
      i (Finset.mem_univ i)
  exact ⟨P_sym.1, hP_pd, hlyap_eq⟩

/-- **Time-horizon uniform a priori error estimate under Hurwitz stability (Lemma 3.5, squared)**:
If `-(E₁₁⁻¹ S)` is Hurwitz stable, there exists `C > 0` independent of `T ≥ 0`, `N`, `G`, `x₁`,
`x₁'`, `F`. -/
theorem lemma_apriori_error_uniform_of_hurwitz_sq {r : ℕ} (_hr : 0 < r) (red : ReducedPHSystem r)
    (hH : (-(red.E₁₁⁻¹ * red.S)).IsHurwitzStable) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} (_hT : 0 ≤ T) {N : ℕ} (G : TimeGrid N T) {x₁ x₁' F : ℝ → StateVec r},
        IsH1On 0 T x₁ x₁' →
        (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
          matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) = F t) →
        ∀ (xk : DiscreteSpace N r), IsPrimalDG0Sol red G (x₁ 0) F xk →
          ∫ t in (0 : ℝ)..T, ‖discreteEval G xk t - x₁ t‖ ^ 2 ≤
            (C * G.maxStep) ^ 2 * ∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2 := by
  let A : Matrix (Fin r) (Fin r) ℝ := -(red.E₁₁⁻¹ * red.S)
  obtain ⟨P, hP_pd, hP_lyap⟩ := lyapunov_posDef_of_hurwitz hH
  let M_PE := (P * red.E₁₁⁻¹).toEuclideanLin.toContinuousLinearMap
  let S_op := red.S.toEuclideanLin.toContinuousLinearMap
  let C : ℝ := Real.sqrt (2 * (4 * ‖M_PE‖ ^ 2) * ‖S_op‖ ^ 2 + 2)
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), fun {T} _ {N} G x₁ x₁' F hx₁ hode xk hxk => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [timeGrid_zero_T_eq_zero G]
  · let e : DiscreteSpace N r := fun j => xk j - x₁ (G.nodes j.succ)
    let G_err : ℝ → StateVec r :=
      fun t => matApply red.S (x₁ t - discreteEval G (fun j => x₁ (G.nodes j.succ)) t)
    obtain ⟨hGerr_mem, _⟩ := Gerr_L2_le red G hx₁
    have hGerr_int : IntegrableOn G_err (Set.Ioc 0 T) volume := hGerr_mem.integrable one_le_two
    have hGerr2_int : IntegrableOn (fun t => ‖G_err t‖ ^ 2) (Set.Ioc 0 T) volume :=
      memLp_norm_sq_of_memLp_two hGerr_mem
    have he_sol := primalDG0Sol_error_eq red G hx₁ hode hxk
    have hE_det := (Matrix.isUnit_iff_isUnit_det _).mp red.posDef_E₁₁.isUnit
    have hlyap_inner : ∀ v : StateVec r,
        -⟪matApply P (matApply A v), v⟫_ℝ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := fun v => by
      have h1 : ⟪matApply P (matApply A v), v⟫_ℝ = ⟪matApply (P * A) v, v⟫_ℝ := by
        rw [← matApply_mul]
      have hPt : Pᵀ = P := hP_pd.isHermitian.eq
      have h2 : ⟪matApply (Aᵀ * P) v, v⟫_ℝ = ⟪matApply (P * A) v, v⟫_ℝ := by
        rw [matApply_mul, inner_matApply_left Aᵀ, Matrix.transpose_transpose,
          inner_matApply_left P, hPt, real_inner_comm, ← matApply_mul]
      have hsum : ⟪matApply (P * A) v, v⟫_ℝ + ⟪matApply (Aᵀ * P) v, v⟫_ℝ = -‖v‖ ^ 2 := by
        rw [← inner_add_left, ← matApply_add_matrix, hP_lyap, matApply_neg_matrix,
          matApply_one, inner_neg_left, real_inner_self_eq_norm_sq]
      linarith only [h1, h2, hsum]
    have hlocal : ∀ i : Fin N,
        (1 / 2 : ℝ) * (energyNormSq P (e i) -
            energyNormSq P (if h : 0 < i.val then e ⟨i.val - 1, by omega⟩ else 0) +
            energyNormSq P (e i - if h : 0 < i.val then e ⟨i.val - 1, by omega⟩ else 0)) +
          (1 / 2 : ℝ) * (G.step i * ‖e i‖ ^ 2) ≤
        ‖M_PE‖ ^ 2 * (∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖G_err t‖ ^ 2) +
          (1 / 4 : ℝ) * (G.step i * ‖e i‖ ^ 2) := by
      intro i
      set prev : StateVec r := if h : 0 < i.val then e ⟨i.val - 1, by omega⟩ else 0
      have hstep : matApply (red.E₁₁ + G.step i • red.S) (e i) =
          matApply red.E₁₁ prev + ∫ t in G.nodes i.castSucc..G.nodes i.succ, G_err t := by
        simpa only [matApply_add_matrix, matApply_smul_matrix] using
          (isPrimalDG0Sol_iff.mp he_sol) i
      have hleft : matApply red.E₁₁⁻¹ (matApply (red.E₁₁ + G.step i • red.S) (e i)) =
          e i - G.step i • matApply A (e i) := by
        rw [← matApply_mul, Matrix.mul_add, Matrix.nonsing_inv_mul _ hE_det, Matrix.mul_smul,
          matApply_add_matrix, matApply_one, matApply_smul_matrix]
        simp only [A, matApply_neg_matrix, smul_neg, sub_neg_eq_add]
      have heq_diff : (e i - prev) - G.step i • matApply A (e i) =
          matApply red.E₁₁⁻¹ (∫ t in G.nodes i.castSucc..G.nodes i.succ, G_err t) := by
        have hEinv := congrArg (matApply red.E₁₁⁻¹) hstep
        rw [hleft, matApply_add, ← matApply_mul, Matrix.nonsing_inv_mul _ hE_det, matApply_one]
          at hEinv
        rw [sub_right_comm, hEinv]; abel
      have htest := congrArg (fun v => ⟪matApply P v, e i⟫_ℝ) heq_diff
      rw [matApply_sub P (e i - prev), inner_sub_left, matApply_smul, inner_smul_left,
        conj_trivial, inner_sub_self_eq_energyNormSq hP_pd.isHermitian (e i) prev] at htest
      have hrhs_eq : ⟪matApply P (matApply red.E₁₁⁻¹
            (∫ t in G.nodes i.castSucc..G.nodes i.succ, G_err t)), e i⟫_ℝ =
          ⟪M_PE (∫ t in G.nodes i.castSucc..G.nodes i.succ, G_err t), e i⟫_ℝ := by
        rw [← matApply_mul, matApply_def (P * red.E₁₁⁻¹)]; rfl
      have hlhs_eq : (1 / 2 : ℝ) * (energyNormSq P (e i) - energyNormSq P prev +
            energyNormSq P (e i - prev)) + (1 / 2 : ℝ) * (G.step i * ‖e i‖ ^ 2) =
          ⟪M_PE (∫ t in G.nodes i.castSucc..G.nodes i.succ, G_err t), e i⟫_ℝ := by
        have hly := congrArg (G.step i * ·) (hlyap_inner (e i))
        linarith only [htest, hly, hrhs_eq]
      rw [hlhs_eq]
      have hab := G.node_le_succ i
      have hGerr_i := intervalIntegrable_of_integrableOn_sub hGerr_int
        (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ)
      have hGerr2_i := intervalIntegrable_of_integrableOn_sub hGerr2_int
        (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ)
      have hcs1 : ⟪M_PE (∫ t in G.nodes i.castSucc..G.nodes i.succ, G_err t), e i⟫_ℝ ≤
          (‖M_PE‖ * ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖G_err t‖) * ‖e i‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((M_PE.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm hab) (norm_nonneg _)))
          (norm_nonneg _))
      have hk_pos := G.step_pos i
      set a : ℝ := ‖M_PE‖ * ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖G_err t‖
      have hyoung : a * ‖e i‖ ≤ a ^ 2 / G.step i + (1 / 4 : ℝ) * (G.step i * ‖e i‖ ^ 2) := by
        have hsq : 0 ≤ (a - (1 / 2 : ℝ) * G.step i * ‖e i‖) ^ 2 := sq_nonneg _
        refine le_of_mul_le_mul_right ?_ hk_pos
        calc a * ‖e i‖ * G.step i
            ≤ a ^ 2 + (1 / 4 : ℝ) * G.step i ^ 2 * ‖e i‖ ^ 2 := by nlinarith only [hsq]
          _ = (a ^ 2 / G.step i + (1 / 4 : ℝ) * (G.step i * ‖e i‖ ^ 2)) * G.step i := by
              field_simp [hk_pos.ne']
      have hcs_int : (∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖G_err t‖) ^ 2 ≤
          G.step i * ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖G_err t‖ ^ 2 := by
        rw [TimeGrid.step_def]; exact intervalIntegral_sq_ge_sq_integral hab hGerr2_i hGerr_i.norm
      have hdiv : a ^ 2 / G.step i ≤
          ‖M_PE‖ ^ 2 * ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖G_err t‖ ^ 2 := by
        dsimp only [a]; rw [mul_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hk_pos).mpr (hcs_int.trans_eq (mul_comm _ _)))
          (sq_nonneg _)
      linarith only [hcs1, hyoung, hdiv]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlocal i
    have hFsum := G.sum_intervalIntegral fun i => intervalIntegrable_of_integrableOn_sub hGerr2_int
      (G.node_nonneg i.castSucc) (G.node_le_succ i) (G.node_le_T i.succ)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; rw [hFsum] at hsum
    have htel := mul_le_mul_of_nonneg_left
      (sum_energy_telescope_le hN P hP_pd.posSemidef e 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [energyNormSq_zero, sub_zero, mul_add, Finset.sum_add_distrib] at htel
    have hterm_nn := energyNormSq_nonneg hP_pd.posSemidef (e ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
    have hjmp_nn : 0 ≤ ∑ i : Fin (N - 1),
        energyNormSq P (e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩) :=
      Finset.sum_nonneg fun _ _ => energyNormSq_nonneg hP_pd.posSemidef _
    have hsum_e_le : ∑ i : Fin N, G.step i * ‖e i‖ ^ 2 ≤
        (4 * ‖M_PE‖ ^ 2) * ∫ t in (0 : ℝ)..T, ‖G_err t‖ ^ 2 := by
      linarith only [hsum, htel, hterm_nn, hjmp_nn]
    exact apriori_error_sq_of_bound red G hx₁ xk (by positivity) hsum_e_le

/-- **Time-horizon uniform `L²` a priori error estimate under Hurwitz stability (Lemma 3.5)**:
If `-(E₁₁⁻¹ S)` is Hurwitz stable, there exists `C > 0` independent of `T ≥ 0`, `N`, `G`, `x₁`,
`x₁'`, `F` such that `√(∫₀ᵀ ‖x_k - x₁‖²) ≤ C * k * √(∫₀ᵀ ‖x₁'‖²)`. -/
theorem lemma_apriori_error_uniform_of_hurwitz {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    (hH : (-(red.E₁₁⁻¹ * red.S)).IsHurwitzStable) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} (_hT : 0 ≤ T) {N : ℕ} (G : TimeGrid N T) {x₁ x₁' F : ℝ → StateVec r},
        IsH1On 0 T x₁ x₁' →
        (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
          matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) = F t) →
        ∀ (xk : DiscreteSpace N r), IsPrimalDG0Sol red G (x₁ 0) F xk →
          Real.sqrt (∫ t in (0 : ℝ)..T, ‖discreteEval G xk t - x₁ t‖ ^ 2) ≤
            C * G.maxStep * Real.sqrt (∫ t in (0 : ℝ)..T, ‖x₁' t‖ ^ 2) := by
  obtain ⟨C, hC, hsq⟩ := lemma_apriori_error_uniform_of_hurwitz_sq hr red hH
  refine ⟨C, hC, fun {T} hT {N} G x₁ x₁' F hx₁ hode xk hxk => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [timeGrid_zero_T_eq_zero G]
  · have hCk_nn : 0 ≤ C * G.maxStep :=
      mul_nonneg hC.le ((G.step_nonneg ⟨0, hN⟩).trans (G.step_le_maxStep ⟨0, hN⟩))
    have h2 := Real.sqrt_le_sqrt (hsq hT G hx₁ hode xk hxk)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCk_nn] at h2

end

end Papers.arxiv_2605_14082
