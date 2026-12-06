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
public import Papers.arxiv_2605_14082.DWRAnalysis
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Computable DWR Error Indicators and Dörfler Marking (Section 4.2 & Algorithm 1)

This module formalizes Section 4.2 and Algorithm 1 of Sharma, Bartel, and Schaller
(`arXiv:2605.14082`):
* Continuous piecewise-linear adjoint reconstruction `z̃_k` (`reconstructAdjointNode`,
  `reconstructAdjoint`), adjoint error weight `w_k = z̃_k - z_k` (`adjointWeight`), and exact nodal
  jump formulas `w_k(t_i⁺) = -(1/2) Δz_i` and `w_k(t_{i+1}⁻) = (1/2) Δz_{i+1}` (`weight_rightLim`,
  `weight_leftLim`, `weight_rightLim_zero`, `weight_leftLim_last`, Remark `rem:indicator-boundary`).
* Definition `def:indicator` (`localIndicator`, `globalEstimator`, `markingIndicator`), the signed
  vs. absolute estimator bound (`globalEstimator_le_sum_marking`, Remark `rem:signed-vs-abs`), exact
  algebraic evaluation of the constant and jump terms (`primalResInt_const_part`,
  `weightAvg_eq_deltaZ`, `primalResJump_weight`), and the computable algebraic indicator with exact
  `O(k_i²)` Lipschitz quadrature error bound (`algebraicIndicator`,
  `localIndicator_sub_algebraicIndicator_le`).
* Algorithm 1 (`alg:adaptivity`) minimal `ℓ¹` Dörfler marking specification and existence
  (`SatisfiesDoerflerL1`, `IsMinimalDoerflerL1`, `exists_isMinimalDoerflerL1`).

All results use standard Lean axioms only.
-/

namespace Papers.arxiv_2605_14082

open Matrix MeasureTheory
open scoped InnerProductSpace BigOperators

public section

variable {r N : ℕ} {T : ℝ}

/-! ### Continuous Piecewise-Linear Adjoint Reconstruction and Weight `w_k` -/

/-- Nodal values `z̃_k(t_i)` of the piecewise-linear adjoint reconstruction
(`eq:adjoint-reconstruction`): `z_k^0` at `t₀`, `(z_k^{i-1} + z_k^i)/2` at interior nodes,
and `0` at `t_N = T`. -/
noncomputable def reconstructAdjointNode (zk : DiscreteSpace N r) (j : Fin (N + 1)) : StateVec r :=
  if j.val = 0 then if hN : 0 < N then zk ⟨0, hN⟩ else 0
  else if hlt : j.val < N then (1 / 2 : ℝ) • (zk ⟨j.val - 1, by omega⟩ + zk ⟨j.val, hlt⟩) else 0

theorem reconstructAdjointNode_def (zk : DiscreteSpace N r) (j : Fin (N + 1)) :
    reconstructAdjointNode zk j = if j.val = 0 then if hN : 0 < N then zk ⟨0, hN⟩ else 0
      else if hlt : j.val < N then (1 / 2 : ℝ) • (zk ⟨j.val - 1, by omega⟩ + zk ⟨j.val, hlt⟩)
      else 0 := by rfl

/-- Continuous piecewise-linear adjoint reconstruction `z̃_k ∈ BrokenH1 G r` on each `I_i`. -/
noncomputable def reconstructAdjoint (G : TimeGrid N T) (zk : DiscreteSpace N r) :
    BrokenH1 G r where
  piece i t := reconstructAdjointNode zk i.castSucc + ((t - G.nodes i.castSucc) / G.step i) •
    (reconstructAdjointNode zk i.succ - reconstructAdjointNode zk i.castSucc)
  deriv i _ := (G.step i)⁻¹ •
    (reconstructAdjointNode zk i.succ - reconstructAdjointNode zk i.castSucc)
  h1 i := by
    rw [isH1On_def]
    refine ⟨memLp_const _, fun t _ => ?_⟩
    rw [intervalIntegral.integral_const, sub_self, zero_div, zero_smul, add_zero, smul_smul,
      div_eq_mul_inv]

@[simp]
theorem reconstructAdjoint_piece (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N) (t : ℝ) :
    (reconstructAdjoint G zk).piece i t = reconstructAdjointNode zk i.castSucc +
      ((t - G.nodes i.castSucc) / G.step i) •
        (reconstructAdjointNode zk i.succ - reconstructAdjointNode zk i.castSucc) := by rfl

@[simp]
theorem reconstructAdjoint_rightLim (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N) :
    (reconstructAdjoint G zk).rightLim i = reconstructAdjointNode zk i.castSucc := by
  rw [BrokenH1.rightLim_def, reconstructAdjoint_piece, sub_self, zero_div, zero_smul, add_zero]

@[simp]
theorem reconstructAdjoint_leftLim (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N) :
    (reconstructAdjoint G zk).leftLim i = reconstructAdjointNode zk i.succ := by
  rw [BrokenH1.leftLim_def, reconstructAdjoint_piece, ← TimeGrid.step_def,
    div_self (G.step_pos i).ne', one_smul, add_sub_cancel]

/-- Global continuity of `reconstructAdjoint G zk`: all interior jumps vanish. -/
theorem reconstructAdjoint_jump_eq_zero (G : TimeGrid N T) (zk : DiscreteSpace N r)
    (i : ℕ) (hi : i + 1 < N) : (reconstructAdjoint G zk).jump i hi = 0 := by
  rw [BrokenH1.jump_def, reconstructAdjoint_rightLim, reconstructAdjoint_leftLim,
    show (⟨i + 1, hi⟩ : Fin N).castSucc = (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N).succ by ext; simp,
    sub_self]

/-- Computable adjoint error weight `w_k = z̃_k - z_k ∈ BrokenH1 G r` (`eq:weight-function`). -/
noncomputable def adjointWeight (G : TimeGrid N T) (zk : DiscreteSpace N r) : BrokenH1 G r :=
  (reconstructAdjoint G zk).sub (BrokenH1.ofDiscrete G zk)

theorem adjointWeight_def (G : TimeGrid N T) (zk : DiscreteSpace N r) :
    adjointWeight G zk = (reconstructAdjoint G zk).sub (BrokenH1.ofDiscrete G zk) := by rfl

/-- Discrete adjoint jump `Δz_0 = 0`, `Δz_i = z_k^i - z_k^{i-1}` for `i ≥ 1` (`eq:weight-nodal`). -/
def deltaZ (zk : DiscreteSpace N r) (i : Fin N) : StateVec r :=
  if h : 0 < i.val then zk i - zk ⟨i.val - 1, by omega⟩ else 0

theorem deltaZ_def (zk : DiscreteSpace N r) (i : Fin N) :
    deltaZ zk i = if h : 0 < i.val then zk i - zk ⟨i.val - 1, by omega⟩ else 0 := by rfl

/-- Right-limit nodal weight `w_k(t_i⁺) = -(1/2) Δz_i` (`eq:weight-nodal`). -/
theorem weight_rightLim (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N) :
    (adjointWeight G zk).rightLim i = -(1 / 2 : ℝ) • deltaZ zk i := by
  rw [adjointWeight_def, BrokenH1.sub_rightLim, reconstructAdjoint_rightLim,
    BrokenH1.ofDiscrete_rightLim, reconstructAdjointNode_def, deltaZ_def]
  by_cases h0 : i.val = 0
  · rw [show i = ⟨0, Fin.pos i⟩ from Fin.ext h0]; simp [Fin.pos i]
  · simp only [Fin.val_castSucc, h0, ↓reduceIte, i.isLt, ↓reduceDIte, Nat.pos_of_ne_zero h0,
      Fin.eta]
    ext c; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- Left-limit nodal weight `w_k(t_{i+1}⁻) = (1/2) Δz_{i+1}` for `i + 1 < N` (`eq:weight-nodal`). -/
theorem weight_leftLim (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N)
    (hi : i.val + 1 < N) :
    (adjointWeight G zk).leftLim i = (1 / 2 : ℝ) • deltaZ zk ⟨i.val + 1, hi⟩ := by
  rw [adjointWeight_def, BrokenH1.sub_leftLim, reconstructAdjoint_leftLim,
    BrokenH1.ofDiscrete_leftLim, reconstructAdjointNode_def, deltaZ_def]
  simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, hi, ↓reduceDIte, Nat.add_sub_cancel,
    Fin.eta, Nat.zero_lt_succ]
  ext c; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- **Remark `rem:indicator-boundary` (initial node)**: `w_k(t₀⁺) = 0`. -/
theorem weight_rightLim_zero (G : TimeGrid N T) (hN : 0 < N) (zk : DiscreteSpace N r) :
    (adjointWeight G zk).rightLim ⟨0, hN⟩ = 0 := by rw [weight_rightLim, deltaZ_def]; simp

/-- **Remark `rem:indicator-boundary` (terminal node)**: `w_k(T⁻) = -z_k^{N-1}`. -/
theorem weight_leftLim_last (G : TimeGrid N T) (hN : 0 < N) (zk : DiscreteSpace N r) :
    (adjointWeight G zk).leftLim ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ =
      -zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  rw [adjointWeight_def, BrokenH1.sub_leftLim, reconstructAdjoint_leftLim,
    BrokenH1.ofDiscrete_leftLim, reconstructAdjointNode_def]
  have h1 : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ.val = N := by simp; omega
  simp only [h1, hN.ne', ↓reduceIte, lt_self_iff_false, ↓reduceDIte, zero_sub]

/-! ### Definition 4.5, Algebraic Error Indicator, and Algorithm 1 -/

/-- **Definition 4.5 (`def:indicator`, `eq:computable-indicator`)**: signed local error indicator
`η_i = ℛ_int^i(w_k) + ℛ_jump^i(w_k)`. -/
noncomputable def localIndicator (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk zk : DiscreteSpace N r) (i : Fin N) : ℝ :=
  primalResInt red G F xk (adjointWeight G zk) i + primalResJump red G x₁₀ xk (adjointWeight G zk) i

theorem localIndicator_def (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk zk : DiscreteSpace N r) (i : Fin N) :
    localIndicator red G x₁₀ F xk zk i = primalResInt red G F xk (adjointWeight G zk) i +
      primalResJump red G x₁₀ xk (adjointWeight G zk) i := by rfl

/-- **Definition 4.5 (`eq:global-and-marking`)**: global signed error estimator
`η_tot = |∑_i η_i|`. -/
noncomputable def globalEstimator (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk zk : DiscreteSpace N r) : ℝ :=
  |∑ i : Fin N, localIndicator red G x₁₀ F xk zk i|

theorem globalEstimator_def (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk zk : DiscreteSpace N r) :
    globalEstimator red G x₁₀ F xk zk = |∑ i : Fin N, localIndicator red G x₁₀ F xk zk i| := by rfl

/-- **Definition 4.5 (`eq:global-and-marking`)**: absolute refinement indicator `η̄_i = |η_i|`. -/
noncomputable def markingIndicator (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk zk : DiscreteSpace N r) (i : Fin N) : ℝ :=
  |localIndicator red G x₁₀ F xk zk i|

theorem markingIndicator_def (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk zk : DiscreteSpace N r) (i : Fin N) :
    markingIndicator red G x₁₀ F xk zk i = |localIndicator red G x₁₀ F xk zk i| := by rfl

/-- **Remark `rem:signed-vs-abs` (Signed vs. absolute indicators)**: `η_tot ≤ ∑_i η̄_i`. -/
theorem globalEstimator_le_sum_marking (red : ReducedPHSystem r) (G : TimeGrid N T)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) (xk zk : DiscreteSpace N r) :
    globalEstimator red G x₁₀ F xk zk ≤ ∑ i : Fin N, markingIndicator red G x₁₀ F xk zk i := by
  rw [globalEstimator_def]; simp_rw [markingIndicator_def]; exact Finset.abs_sum_le_sum_abs _ _

/-- Exact integral of the piecewise-linear weight `w_k` over `I_i`:
`∫_{t_i}^{t_{i+1}} w_k(t) dt = (k_i / 2) • (w_k(t_i⁺) + w_k(t_{i+1}⁻))`. -/
noncomputable def weightAvg (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N) : StateVec r :=
  (G.step i / 2 : ℝ) • ((adjointWeight G zk).rightLim i + (adjointWeight G zk).leftLim i)

theorem weightAvg_def (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N) : weightAvg G zk i =
    (G.step i / 2 : ℝ) • ((adjointWeight G zk).rightLim i + (adjointWeight G zk).leftLim i) := by
  rfl

private lemma adjointWeight_piece_affine (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N)
    (t : ℝ) : (adjointWeight G zk).piece i t = (adjointWeight G zk).rightLim i +
      ((t - G.nodes i.castSucc) / G.step i) •
        ((adjointWeight G zk).leftLim i - (adjointWeight G zk).rightLim i) := by
  rw [adjointWeight_def, BrokenH1.sub_piece, BrokenH1.sub_rightLim, BrokenH1.sub_leftLim,
    reconstructAdjoint_piece, reconstructAdjoint_rightLim, reconstructAdjoint_leftLim,
    BrokenH1.ofDiscrete_piece, BrokenH1.ofDiscrete_rightLim, BrokenH1.ofDiscrete_leftLim]; abel_nf

private lemma integral_adjointWeight_piece (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N) :
    ∫ t in G.nodes i.castSucc..G.nodes i.succ, (adjointWeight G zk).piece i t =
      weightAvg G zk i := by
  let a := G.nodes i.castSucc; let b := G.nodes i.succ; let k := G.step i
  have hk : k ≠ 0 := (G.step_pos i).ne'; have hhk : b - a = k := (G.step_def i).symm
  have hlin : ∫ t in a..b, (t - a) / k = k / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (2 * k)⁻¹ * (t - a) ^ 2)
      (fun s _ => by
        convert (((hasDerivAt_id' s).sub_const a).fun_pow 2).const_mul (2 * k)⁻¹ using 1
        field_simp [hk]; ring) ((by fun_prop : Continuous _).intervalIntegrable a b), hhk]
    field_simp [hk]; ring
  change ∫ t in a..b, (adjointWeight G zk).piece i t = weightAvg G zk i
  rw [intervalIntegral.integral_congr fun t _ => adjointWeight_piece_affine G zk i t,
    intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable a b), intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const, hlin, hhk, weightAvg_def]
  ext c; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- **Eq. `eq:constant-part`**: exact integration of `-S x_k^i` against linear `w_k`. -/
theorem primalResInt_const_part (red : ReducedPHSystem r) (G : TimeGrid N T)
    (xk zk : DiscreteSpace N r) (i : Fin N) :
    ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪-matApply red.S (xk i), (adjointWeight G zk).piece i t⟫_ℝ =
      ⟪-matApply red.S (xk i), weightAvg G zk i⟫_ℝ := by
  rw [← integral_adjointWeight_piece G zk i]
  exact (innerSL ℝ (-matApply red.S (xk i))).intervalIntegral_comp_comm
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (G.node_le_succ i)).mpr
      (((adjointWeight G zk).h1 i).memLp (G.node_le_succ i) |>.integrable one_le_two))

/-- **Eq. `eq:interior-evaluated`**: `weightAvg G zk i = (k_i / 4) • (Δz_{i+1} - Δz_i)`. -/
theorem weightAvg_eq_deltaZ (G : TimeGrid N T) (zk : DiscreteSpace N r) (i : Fin N)
    (hi : i.val + 1 < N) :
    weightAvg G zk i = (G.step i / 4 : ℝ) • (deltaZ zk ⟨i.val + 1, hi⟩ - deltaZ zk i) := by
  rw [weightAvg_def, weight_rightLim, weight_leftLim G zk i hi]
  ext c; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- **Eq. `eq:jump-evaluated`**: exact jump
`ℛ_jump^i(w_k) = (1/2) ⟨E₁₁ (x_k^i - x_k^{i-1}), Δz_i⟩`. -/
theorem primalResJump_weight (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (xk zk : DiscreteSpace N r) (i : Fin N) :
    primalResJump red G x₁₀ xk (adjointWeight G zk) i =
      (1 / 2 : ℝ) * ⟪matApply red.E₁₁ (xk i - prevDiscrete x₁₀ xk i), deltaZ zk i⟫_ℝ := by
  rw [primalResJump_def, weight_rightLim, inner_smul_right]; ring

/-- **Remark `rem:indicator-boundary` (initial jump)**: `ℛ_jump^0(w_k) = 0`. -/
theorem primalResJump_weight_zero (red : ReducedPHSystem r) (G : TimeGrid N T) (hN : 0 < N)
    (x₁₀ : StateVec r) (xk zk : DiscreteSpace N r) :
    primalResJump red G x₁₀ xk (adjointWeight G zk) ⟨0, hN⟩ = 0 := by
  rw [primalResJump_def, weight_rightLim_zero, inner_zero_right, neg_zero]

/-- **Eq. `eq:algebraic-indicator`**: algebraic local error indicator using interval average
`F̄_i = k_i⁻¹ ∫_{I_i} F(t) dt`. -/
noncomputable def algebraicIndicator (red : ReducedPHSystem r) (G : TimeGrid N T)
    (x₁₀ : StateVec r) (F : ℝ → StateVec r) (xk zk : DiscreteSpace N r) (i : Fin N) : ℝ :=
  ⟪(G.step i)⁻¹ • (∫ t in G.nodes i.castSucc..G.nodes i.succ, F t) - matApply red.S (xk i),
      weightAvg G zk i⟫_ℝ +
    (1 / 2 : ℝ) * ⟪matApply red.E₁₁ (xk i - prevDiscrete x₁₀ xk i), deltaZ zk i⟫_ℝ

theorem algebraicIndicator_def (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk zk : DiscreteSpace N r) (i : Fin N) :
    algebraicIndicator red G x₁₀ F xk zk i =
      ⟪(G.step i)⁻¹ • (∫ t in G.nodes i.castSucc..G.nodes i.succ, F t) - matApply red.S (xk i),
          weightAvg G zk i⟫_ℝ +
        (1 / 2 : ℝ) * ⟪matApply red.E₁₁ (xk i - prevDiscrete x₁₀ xk i), deltaZ zk i⟫_ℝ := by rfl

/-- **Eq. `eq:algebraic-indicator`, `O(k_i²)` quadrature remainder**: for `L`-Lipschitz `F`
on `[t_i, t_{i+1}]`, `|η_i - η_i^alg| ≤ (L / 2) k_i² (‖w_k(t_i⁺)‖ + ‖w_k(t_{i+1}⁻)‖)`. -/
theorem localIndicator_sub_algebraicIndicator_le (red : ReducedPHSystem r) (G : TimeGrid N T)
    (x₁₀ : StateVec r) {F : ℝ → StateVec r} (xk zk : DiscreteSpace N r) (i : Fin N)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc (G.nodes i.castSucc) (G.nodes i.succ),
      ∀ t ∈ Set.Icc (G.nodes i.castSucc) (G.nodes i.succ), ‖F s - F t‖ ≤ L * |s - t|) :
    |localIndicator red G x₁₀ F xk zk i - algebraicIndicator red G x₁₀ F xk zk i| ≤
      (L / 2 : ℝ) * G.step i ^ 2 *
        (‖(adjointWeight G zk).rightLim i‖ + ‖(adjointWeight G zk).leftLim i‖) := by
  let a := G.nodes i.castSucc; let b := G.nodes i.succ; let k := G.step i
  have hab : a ≤ b := G.node_le_succ i; have hk : 0 < k := G.step_pos i
  have hhk : b - a = k := (G.step_def i).symm
  let Fbar : StateVec r := k⁻¹ • ∫ t in a..b, F t; let wp := (adjointWeight G zk).piece i
  let wL := (adjointWeight G zk).rightLim i; let wR := (adjointWeight G zk).leftLim i
  let wbar : StateVec r := (1 / 2 : ℝ) • (wL + wR)
  have hF_cont : ContinuousOn F (Set.Icc a b) := Metric.continuousOn_iff.mpr fun t ht ε hε =>
    ⟨ε / (L + 1), by positivity, fun s hs hdist => by
      rw [dist_eq_norm] at hdist ⊢
      have h1 : |s - t| < ε / (L + 1) := by simpa [Real.norm_eq_abs] using hdist
      have h3 : L * (ε / (L + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < L + 1)]; nlinarith
      linarith [hLip s hs t ht, mul_le_mul_of_nonneg_left h1.le hL]⟩
  have hF_int := hF_cont.intervalIntegrable_of_Icc (μ := volume) hab
  have hw_cont : ContinuousOn wp (Set.Icc a b) := ((adjointWeight G zk).h1 i).continuousOn hab
  have hFw_int : IntervalIntegrable (fun t => ⟪F t, wp t⟫_ℝ) volume a b :=
    (hF_cont.inner hw_cont).intervalIntegrable_of_Icc hab
  have hc_int : ∀ c : StateVec r, IntervalIntegrable (fun t => ⟪c, wp t⟫_ℝ) volume a b := fun _ =>
    (continuousOn_const.inner hw_cont).intervalIntegrable_of_Icc hab
  have hzero_mean : ∫ t in a..b, ⟪F t - Fbar, wbar⟫_ℝ = 0 := by
    have h1 := (innerSL ℝ wbar).intervalIntegral_comp_comm
      (hF_int.sub (intervalIntegrable_const (c := Fbar)))
    simp only [innerSL_apply_apply] at h1
    rw [intervalIntegral.integral_congr fun t _ => real_inner_comm wbar (F t - Fbar), h1,
      intervalIntegral.integral_sub hF_int intervalIntegrable_const,
      intervalIntegral.integral_const, hhk, smul_smul, mul_inv_cancel₀ hk.ne', one_smul, sub_self,
      inner_zero_right]
  have hdiff : localIndicator red G x₁₀ F xk zk i - algebraicIndicator red G x₁₀ F xk zk i =
      ∫ t in a..b, ⟪F t - Fbar, wp t - wbar⟫_ℝ := by
    have hFbar_w : ∫ t in a..b, ⟪Fbar, wp t⟫_ℝ = ⟪Fbar, weightAvg G zk i⟫_ℝ := by
      rw [← integral_adjointWeight_piece G zk i]
      exact (innerSL ℝ Fbar).intervalIntegral_comp_comm (hw_cont.intervalIntegrable_of_Icc hab)
    have hS_w : ⟪matApply red.S (xk i), weightAvg G zk i⟫_ℝ =
        -(∫ t in a..b, ⟪-matApply red.S (xk i), wp t⟫_ℝ) := by
      rw [primalResInt_const_part, inner_neg_left, neg_neg]
    rw [localIndicator_def, algebraicIndicator_def, primalResJump_weight, primalResInt_def]
    change (∫ t in a..b, ⟪F t - matApply red.S (xk i), wp t⟫_ℝ) + _ -
      (⟪Fbar - matApply red.S (xk i), weightAvg G zk i⟫_ℝ + _) = _
    rw [add_sub_add_right_eq_sub, intervalIntegral.integral_congr fun t _ => inner_sub_right _ _ _,
      intervalIntegral.integral_sub
        (((hF_cont.sub continuousOn_const).inner hw_cont).intervalIntegrable_of_Icc hab)
        (((hF_cont.sub continuousOn_const).inner continuousOn_const).intervalIntegrable_of_Icc hab),
      hzero_mean, inner_sub_left, ← hFbar_w, hS_w, show ∫ t in a..b, ⟪F t - matApply red.S (xk i),
        wp t⟫_ℝ = (∫ t in a..b, ⟪F t, wp t⟫_ℝ) + ∫ t in a..b, ⟪-matApply red.S (xk i), wp t⟫_ℝ by
        rw [← intervalIntegral.integral_add hFw_int (hc_int _)]
        exact intervalIntegral.integral_congr fun t _ => by rw [← inner_add_left, ← sub_eq_add_neg],
      show ∫ t in a..b, ⟪F t - Fbar, wp t⟫_ℝ = (∫ t in a..b, ⟪F t, wp t⟫_ℝ) - ∫ t in a..b,
        ⟪Fbar, wp t⟫_ℝ by
        rw [← intervalIntegral.integral_sub hFw_int (hc_int Fbar)]
        exact intervalIntegral.integral_congr fun t _ => by rw [inner_sub_left]]; ring
  have hF_bd : ∀ t ∈ Set.Icc a b, ‖F t - Fbar‖ ≤ L * k := fun t ht => by
    rw [show F t - Fbar = k⁻¹ • ∫ s in a..b, (F t - F s) by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hF_int,
          intervalIntegral.integral_const, hhk, smul_sub, smul_smul, inv_mul_cancel₀ hk.ne',
          one_smul], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    refine (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := L * k) fun s hs => by
        rw [Set.uIoc_of_le hab] at hs
        exact (hLip t ht s (Set.Ioc_subset_Icc_self hs)).trans (mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [ht.1, hs.2, hhk], by linarith [ht.2, hs.1, hhk]⟩) hL)).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab), hhk])) (inv_nonneg.mpr hk.le)).trans_eq
      (by field_simp [hk.ne'])
  have hw_bd : ∀ t ∈ Set.Icc a b, ‖wp t - wbar‖ ≤ (1 / 2 : ℝ) * (‖wL‖ + ‖wR‖) := fun t ht => by
    rw [show wp t - wbar = ((t - a) / k - 1 / 2) • (wR - wL) by
        rw [show wp t = _ from adjointWeight_piece_affine G zk i t]
        ext c; simp only [wbar, wL, wR, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring, norm_smul, Real.norm_eq_abs]
    have hcoef : |(t - a) / k - 1 / 2| ≤ 1 / 2 := abs_le.mpr
      ⟨by have := div_nonneg (sub_nonneg.mpr ht.1) hk.le; linarith,
       by have := (div_le_one hk).mpr (by linarith [ht.2, hhk] : t - a ≤ k); linarith⟩
    exact (mul_le_mul hcoef (norm_sub_le wR wL) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [hdiff, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (L * k) * ((1 / 2 : ℝ) * (‖wL‖ + ‖wR‖))) fun t ht => ?_).trans_eq ?_
  · rw [Set.uIoc_of_le hab] at ht; have ht' := Set.Ioc_subset_Icc_self ht
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hF_bd t ht') (hw_bd t ht') (norm_nonneg _) (mul_nonneg hL hk.le))
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), hhk]; ring

/-- **Algorithm 1 (`alg:adaptivity`), `ℓ¹` Dörfler marking condition**:
`θ ∑_i |η_i| ≤ ∑_{i ∈ M} |η_i|`. -/
def SatisfiesDoerflerL1 (θ : ℝ) (η : Fin N → ℝ) (M : Finset (Fin N)) : Prop :=
  θ * (∑ i : Fin N, |η i|) ≤ ∑ i ∈ M, |η i|

theorem satisfiesDoerflerL1_def (θ : ℝ) (η : Fin N → ℝ) (M : Finset (Fin N)) :
    SatisfiesDoerflerL1 θ η M = (θ * (∑ i : Fin N, |η i|) ≤ ∑ i ∈ M, |η i|) := by rfl

/-- Cardinality-minimal `ℓ¹` Dörfler marked set `M ⊆ Fin N` (Algorithm 1, line 9). -/
def IsMinimalDoerflerL1 (θ : ℝ) (η : Fin N → ℝ) (M : Finset (Fin N)) : Prop :=
  SatisfiesDoerflerL1 θ η M ∧ ∀ M' : Finset (Fin N), SatisfiesDoerflerL1 θ η M' → M.card ≤ M'.card

theorem isMinimalDoerflerL1_def (θ : ℝ) (η : Fin N → ℝ) (M : Finset (Fin N)) :
    IsMinimalDoerflerL1 θ η M = (SatisfiesDoerflerL1 θ η M ∧
      ∀ M' : Finset (Fin N), SatisfiesDoerflerL1 θ η M' → M.card ≤ M'.card) := by rfl

/-- **Existence of a minimal `ℓ¹` Dörfler marking set (Algorithm 1)**:
for any `θ ≤ 1` and `η : Fin N → ℝ`, there exists `M` satisfying `IsMinimalDoerflerL1 θ η M`. -/
theorem exists_isMinimalDoerflerL1 {θ : ℝ} (hθ : θ ≤ 1) (η : Fin N → ℝ) :
    ∃ M : Finset (Fin N), IsMinimalDoerflerL1 θ η M := by
  classical
  let S := Finset.univ.filter (SatisfiesDoerflerL1 θ η)
  obtain ⟨M, hM, hmin⟩ := S.exists_min_image Finset.card ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [satisfiesDoerflerL1_def]; exact (mul_le_mul_of_nonneg_right hθ
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans_eq (one_mul _)⟩⟩
  exact ⟨M, (Finset.mem_filter.mp hM).2, fun M' hM' =>
    hmin M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)⟩

end

end Papers.arxiv_2605_14082
