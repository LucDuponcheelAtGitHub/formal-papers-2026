module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjing Li, Guanghua Ji, and Zhen Xu,
   "Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and
   Applications", arXiv:2607.12715v1 (2026-07-14), https://arxiv.org/abs/2607.12715v1.
   Original paper copyright (c) 2026 Longjing Li, Guanghua Ji, and Zhen Xu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   theorems, and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2607_12715.CGiSDDynamics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Double-Well Examples for D-PAC and D-CH Gradient Flows

Formalization of Section 2 comparison models and Section 2.1 multiplier witness from Longjing
Li, Guanghua Ji, and Zhen Xu, *Mass-Conserving Saddle Dynamics via Generalized Inner Product:
Theory, Algorithms, and Applications* (`arXiv:2607.12715v1`, https://arxiv.org/abs/2607.12715v1).

## Main declarations

* 1D periodic (Figure 1): `uniformZModWeights`, `periodicDiffOp`,
  `isMassConservingOperator_periodicDiffOp`, `glEnergy1D`, `compareExample1Init`,
  `dpacField_compareExample1Init_zero`, `dchField_compareExample1Init_zero`,
  `dpacField_ne_dchField_compareExample1Init`.
* Linear double-well (`f_{ld}`, `cas-sc-template.tex:250-259`): `linDoubleWell`,
  `linDoubleWellDeriv`, `hasDerivAt_linDoubleWell`, `continuous_linDoubleWellDeriv`,
  `contDiff_one_linDoubleWell`, `linDoubleWellEnergy`, `contDiff_one_linDoubleWellEnergy`,
  `wGrad_linDoubleWellEnergy_apply`.
* 4-point operators & equilibria: `uniformFourWeights`, `neumannFourDiffOp`, `periodicFourDiffOp`,
  `isMassConservingOperator_neumannFourDiffOp`, `isMassConservingOperator_periodicFourDiffOp`,
  `doubleWellInit`, `doubleWellEq1Paper`, `doubleWellEq1`, `doubleWellEq2`,
  `sum_doubleWellEq1Paper_ne`, `dpacField_doubleWellEq1Paper_ne_zero`,
  `dpacField_doubleWellEq1_eq_zero`, `dchField_neumann_doubleWellEq2_eq_zero`,
  `dchField_periodic_doubleWellEq2_eq_zero`, `dchField_neumann_doubleWellEq2_tenth_ne_zero`.
* Exact ODE trajectories: `dpacSwitchTime`, `dpacDoubleWellTraj`,
  `hasDerivWithinAt_dpacDoubleWellTraj`, `antitoneOn_linDoubleWellEnergy_dpacDoubleWellTraj`,
  `tendsto_dpacDoubleWellTraj`, `eq_dpacDoubleWellTraj_on_Ici_switchTime`, `dchSwitchTime`,
  `dchDoubleWellTraj`, `hasDerivWithinAt_dchDoubleWellTraj_neumann`,
  `hasDerivWithinAt_dchDoubleWellTraj_periodic`, `antitoneOn_linDoubleWellEnergy_dchDoubleWellTraj`,
  `tendsto_dchDoubleWellTraj`, `eq_dchDoubleWellTraj_on_Ici_switchTime`,
  `doubleWell_dpac_vs_dch_divergence`.
* Multiplier witness (Eq. (13)): `finThree_unnormalized_multiplier_witness`.
-/

public section
noncomputable section
open Filter Set
open scoped InnerProductSpace Matrix Topology
namespace Papers.arxiv_2607_12715

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private theorem isMassConserving_toEuclideanCLM_of_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (hPSD : M.PosSemidef)
    (hKer : ∀ v : ι → ℝ, M *ᵥ v = 0 ↔ ∃ α : ℝ, v = Function.const ι α) :
    IsMassConservingOperator (fun _ : ι ↦ c) (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  have hdot : ∀ x y : EuclideanSpace ℝ ι,
      wInner (fun _ : ι ↦ c) x (Matrix.toEuclideanCLM (𝕜 := ℝ) M y) =
        c * (x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) := fun x y ↦ by
    rw [wInner_def, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = c * (x.ofLp i * (Matrix.toEuclideanCLM (𝕜 := ℝ) M y).ofLp i)
    rw [Matrix.ofLp_toEuclideanCLM]; ring
  exact
    { symm := fun u v ↦ by
        rw [wInner_comm, hdot v u, hdot u v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hSymm.eq, dotProduct_comm]
      posSemidef := fun u ↦ by
        rw [hdot]; exact mul_nonneg hc.le (hPSD.dotProduct_mulVec_nonneg u.ofLp)
      ker_eq_span_ones := by
        ext u; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
        constructor
        · intro hu
          have hmul : M *ᵥ u.ofLp = 0 := by
            have h := congrArg WithLp.ofLp hu; rwa [Matrix.ofLp_toEuclideanCLM] at h
          obtain ⟨α, hα⟩ := (hKer u.ofLp).mp hmul; refine ⟨α, ?_⟩
          ext i; rw [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
          exact (congrFun hα i).symm
        · rintro ⟨α, rfl⟩
          have hu : (α • (onesVec : EuclideanSpace ℝ ι)).ofLp = Function.const ι α := by
            ext i; simp [onesVec_apply]
          have hmul : M *ᵥ (α • (onesVec : EuclideanSpace ℝ ι)).ofLp = 0 := (hKer _).mpr ⟨α, hu⟩
          ext i; change (Matrix.toEuclideanCLM (𝕜 := ℝ) M (α • onesVec)).ofLp i = 0
          rw [Matrix.ofLp_toEuclideanCLM, hmul, Pi.zero_apply] }

/-! ### 1. 1D Periodic Double-Well Example (`compare_example1`) -/

section PeriodicDoubleWell1D

/-- Normalized uniform weights `fun _ ↦ 1 / N` on `ZMod N`. -/
def uniformZModWeights (N : ℕ) : ZMod N → ℝ := fun _ ↦ 1 / (N : ℝ)
theorem uniformZModWeights_def (N : ℕ) :
    uniformZModWeights N = fun _ : ZMod N ↦ 1 / (N : ℝ) := by rfl
@[simp, grind =] theorem uniformZModWeights_apply (N : ℕ) (i : ZMod N) :
    uniformZModWeights N i = 1 / (N : ℝ) := by rfl

/-- Each entry of `uniformZModWeights N` is strictly positive when `[NeZero N]`. -/
theorem uniformZModWeights_pos (N : ℕ) [NeZero N] (i : ZMod N) : 0 < uniformZModWeights N i := by
  rw [uniformZModWeights_apply]; exact one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))

/-- The weights `uniformZModWeights N` sum to `1` when `[NeZero N]`. -/
theorem uniformZModWeights_sum (N : ℕ) [NeZero N] : ∑ i : ZMod N, uniformZModWeights N i = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [uniformZModWeights_apply, ZMod.card, hN]

/-- The 1D periodic discrete Laplacian on `EuclideanSpace ℝ (ZMod N)`. -/
def periodicDiffOp (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.periodicLaplacian N)
theorem periodicDiffOp_def (N : ℕ) [NeZero N] :
    periodicDiffOp N = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.periodicLaplacian N) := by rfl
@[simp, grind =] theorem periodicDiffOp_apply (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N))
    (i : ZMod N) : periodicDiffOp N u i = 2 * u i - u (i + 1) - u (i - 1) := by
  rw [periodicDiffOp_def]
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.periodicLaplacian N) u).ofLp) i = _
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.periodicLaplacian_mulVec]

/-- `periodicDiffOp N` is an admissible mass-conserving operator for `uniformZModWeights N`. -/
theorem isMassConservingOperator_periodicDiffOp (N : ℕ) [NeZero N] :
    IsMassConservingOperator (uniformZModWeights N) (periodicDiffOp N) :=
  isMassConserving_toEuclideanCLM_of_const (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
    (Matrix.isSymm_periodicLaplacian N) (Matrix.posSemidef_periodicLaplacian N) fun v ↦ by
      rw [Matrix.periodicLaplacian_mulVec_eq_zero_iff]
      exact ⟨fun h ↦ ⟨v 0, funext fun i ↦ h i 0⟩, fun ⟨α, hα⟩ i j ↦ by simp [hα]⟩

/-- Discretized 1D periodic Ginzburg--Landau double-well energy. -/
def glEnergy1D (ε h : ℝ) (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) : ℝ :=
  (ε ^ 2 / (2 * h ^ 2)) * ∑ i : ZMod N, (Matrix.periodicDiffMatrix N *ᵥ u.ofLp) i ^ 2 +
    (1 / 4 : ℝ) * ∑ i : ZMod N, (u i ^ 2 - 1) ^ 2
theorem glEnergy1D_def (ε h : ℝ) (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    glEnergy1D ε h N u =
      (ε ^ 2 / (2 * h ^ 2)) * ∑ i : ZMod N, (Matrix.periodicDiffMatrix N *ᵥ u.ofLp) i ^ 2 +
        (1 / 4 : ℝ) * ∑ i : ZMod N, (u i ^ 2 - 1) ^ 2 := by rfl

/-- The gradient term in `glEnergy1D` agrees with `uᵀ (periodicLaplacian N *ᵥ u)`. -/
theorem glEnergy1D_eq_dotProduct (ε h : ℝ) (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    glEnergy1D ε h N u =
      (ε ^ 2 / (2 * h ^ 2)) * (u.ofLp ⬝ᵥ (Matrix.periodicLaplacian N *ᵥ u.ofLp)) +
        (1 / 4 : ℝ) * ∑ i : ZMod N, (u i ^ 2 - 1) ^ 2 := by
  rw [glEnergy1D_def, Matrix.dotProduct_periodicLaplacian_mulVec]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.periodicDiffMatrix_mulVec]

/-- Fréchet derivative of `glEnergy1D ε h N` at `u`. -/
theorem hasFDerivAt_glEnergy1D (ε h : ℝ) (N : ℕ) [NeZero N] (u : EuclideanSpace ℝ (ZMod N)) :
    HasFDerivAt (glEnergy1D ε h N)
      ((ε ^ 2 / h ^ 2) • ∑ i : ZMod N,
          (Matrix.periodicLaplacian N *ᵥ u.ofLp) i • EuclideanSpace.proj (𝕜 := ℝ) i +
        ∑ i : ZMod N, ((u i ^ 2 - 1) * u i) • EuclideanSpace.proj (𝕜 := ℝ) i) u := by
  let L : ZMod N → EuclideanSpace ℝ (ZMod N) →L[ℝ] ℝ := fun i ↦
    EuclideanSpace.proj (𝕜 := ℝ) (i + 1) - EuclideanSpace.proj (𝕜 := ℝ) i
  have hdiff : ∀ x : EuclideanSpace ℝ (ZMod N), glEnergy1D ε h N x =
      (ε ^ 2 / (2 * h ^ 2)) * ∑ i : ZMod N, (L i x) ^ 2 +
        (1 / 4 : ℝ) * ∑ i : ZMod N, ((EuclideanSpace.proj (𝕜 := ℝ) i x) ^ 2 - 1) ^ 2 := fun x ↦ by
    rw [glEnergy1D_def]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.periodicDiffMatrix_mulVec]; rfl
  have hd1 : HasFDerivAt (fun x ↦ (ε ^ 2 / (2 * h ^ 2)) * ∑ i : ZMod N, (L i x) ^ 2)
      ((ε ^ 2 / (2 * h ^ 2)) • ∑ i : ZMod N, (2 * L i u) • L i) u := by
    refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun i _ ↦ ?_) _
    have hmul := ((L i).hasFDerivAt (x := u)).fun_mul ((L i).hasFDerivAt (x := u))
    exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ sq (L i x))).congr_fderiv
      (by ext1 ψ; simp; ring)
  have hd2 : HasFDerivAt (fun x ↦ (1 / 4 : ℝ) *
      ∑ i : ZMod N, ((EuclideanSpace.proj (𝕜 := ℝ) i x) ^ 2 - 1) ^ 2)
      ((1 / 4 : ℝ) • ∑ i : ZMod N, (2 * ((EuclideanSpace.proj (𝕜 := ℝ) i u) ^ 2 - 1) *
          (2 * EuclideanSpace.proj (𝕜 := ℝ) i u)) • EuclideanSpace.proj (𝕜 := ℝ) i) u := by
    refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun i _ ↦ ?_) _
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := u)
    have hsq : HasFDerivAt (fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i x) ^ 2 - 1)
        ((2 * EuclideanSpace.proj (𝕜 := ℝ) i u) • EuclideanSpace.proj (𝕜 := ℝ) i) u :=
      ((hp.fun_mul hp).sub_const 1).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ sq (EuclideanSpace.proj (𝕜 := ℝ) i x) ▸ rfl)
        |>.congr_fderiv (by ext1 ψ; simp; ring)
    exact ((hsq.fun_mul hsq).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ sq ((EuclideanSpace.proj (𝕜 := ℝ) i x) ^ 2 - 1)))
      |>.congr_fderiv (by ext1 ψ; simp; ring)
  refine (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall hdiff) |>.congr_fderiv ?_
  ext1 ψ; simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, EuclideanSpace.coe_proj, L,
    sub_apply]
  have hsum1 : ∑ i : ZMod N, (2 * (u (i + 1) - u i)) * (ψ (i + 1) - ψ i) =
      2 * ∑ i : ZMod N, (Matrix.periodicLaplacian N *ᵥ u.ofLp) i * ψ i := by
    have hsplit : ∑ i : ZMod N, (2 * (u (i + 1) - u i)) * (ψ (i + 1) - ψ i) =
        2 * (∑ i : ZMod N, (u (i + 1) - u i) * ψ (i + 1) -
          ∑ i : ZMod N, (u (i + 1) - u i) * ψ i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hshift : ∑ i : ZMod N, (u (i + 1) - u i) * ψ (i + 1) =
        ∑ i : ZMod N, (u i - u (i - 1)) * ψ i :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun i ↦ by simp
    rw [hsplit, hshift, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.periodicLaplacian_mulVec]
    change (u.ofLp i - u.ofLp (i - 1)) * ψ i - (u.ofLp (i + 1) - u.ofLp i) * ψ i = _; ring
  have hsum2 : (1 / 4 : ℝ) * ∑ i : ZMod N, (2 * (u i ^ 2 - 1) * (2 * u i)) * ψ i =
      ∑ i : ZMod N, ((u i ^ 2 - 1) * u i) * ψ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum1, hsum2]; ring

/-- `glEnergy1D ε h N` is everywhere differentiable. -/
theorem differentiable_glEnergy1D (ε h : ℝ) (N : ℕ) [NeZero N] :
    Differentiable ℝ (glEnergy1D ε h N) := fun u ↦ (hasFDerivAt_glEnergy1D ε h N u).differentiableAt

/-- Explicit component formula for `wGrad` of `glEnergy1D`. -/
@[grind =]
theorem wGrad_glEnergy1D_apply (ε h : ℝ) (N : ℕ) [NeZero N] (w : ZMod N → ℝ)
    (u : EuclideanSpace ℝ (ZMod N)) (i : ZMod N) :
    wGrad w (glEnergy1D ε h N) u i =
      ((ε ^ 2 / h ^ 2) * (Matrix.periodicLaplacian N *ᵥ u.ofLp) i +
        (u i ^ 2 - 1) * u i) / w i := by
  rw [wGrad_apply, (hasFDerivAt_glEnergy1D ε h N u).fderiv]; simp [PiLp.single_apply, mul_ite]

/-- Initial datum `u⁰` for the 1D periodic Ginzburg--Landau example (`compare_example1`). -/
def compareExample1Init : EuclideanSpace ℝ (ZMod 128) := WithLp.toLp 2 fun i : ZMod 128 ↦
  if (0.4 : ℝ) ≤ (i.val : ℝ) / 128 ∧ (i.val : ℝ) / 128 < 0.6 then (1.5 : ℝ) else -1
theorem compareExample1Init_def : compareExample1Init = WithLp.toLp 2 fun i : ZMod 128 ↦
    if (0.4 : ℝ) ≤ (i.val : ℝ) / 128 ∧ (i.val : ℝ) / 128 < 0.6 then (1.5 : ℝ) else -1 := by rfl
@[simp, grind =] theorem compareExample1Init_apply (i : ZMod 128) : compareExample1Init i =
    if (0.4 : ℝ) ≤ (i.val : ℝ) / 128 ∧ (i.val : ℝ) / 128 < 0.6 then (1.5 : ℝ) else -1 := by rfl

/-- Exact index-range characterization of `compareExample1Init`: `1.5` on `52 ≤ i.val ≤ 76` and
`-1` elsewhere. -/
theorem compareExample1Init_apply_eq_ite (i : ZMod 128) :
    compareExample1Init i = if 52 ≤ i.val ∧ i.val ≤ 76 then (1.5 : ℝ) else -1 := by
  rw [compareExample1Init_apply]
  have hiff : ((0.4 : ℝ) ≤ (i.val : ℝ) / 128 ∧ (i.val : ℝ) / 128 < 0.6) ↔
      (52 ≤ i.val ∧ i.val ≤ 76) := ⟨fun ⟨h1, h2⟩ ↦
        ⟨by exact_mod_cast (by linarith : (51 : ℝ) < (i.val : ℝ)),
         Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (i.val : ℝ) < 77))⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by have : (52 : ℝ) ≤ i.val := Nat.cast_le.mpr h1; linarith,
      by have : (i.val : ℝ) ≤ 76 := Nat.cast_le.mpr h2; linarith⟩⟩
  simp only [hiff]

private theorem wGrad_glEnergy1D_compareExample1Init_near_zero (ε h : ℝ) {i : ZMod 128}
    (hi : i = 0 ∨ i = 1 ∨ i = 127) :
    wGrad (uniformZModWeights 128) (glEnergy1D ε h 128) compareExample1Init i = 0 := by
  rw [wGrad_glEnergy1D_apply, uniformZModWeights_apply, Matrix.periodicLaplacian_mulVec]
  have hval : ∀ j : ZMod 128, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 126 ∨ j = 127 →
      compareExample1Init j = -1 := fun j hj ↦ by
    rw [compareExample1Init_apply_eq_ite]
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact ite_eq_right (by decide)
  have hi0 := hval i (by rcases hi with rfl | rfl | rfl <;> simp)
  have hi1 : compareExample1Init (i + 1) = -1 := hval (i + 1) (by
    rcases hi with rfl | rfl | rfl <;> [exact Or.inr (Or.inl (by decide));
      exact Or.inr (Or.inr (Or.inl (by decide))); exact Or.inl (by decide)])
  have hi2 : compareExample1Init (i - 1) = -1 := hval (i - 1) (by
    rcases hi with rfl | rfl | rfl <;> [exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))));
      exact Or.inl (by decide); exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))])
  change ((ε ^ 2 / h ^ 2) * (2 * compareExample1Init i - compareExample1Init (i + 1) -
    compareExample1Init (i - 1)) + (compareExample1Init i ^ 2 - 1) * compareExample1Init i) /
    (1 / ((128 : ℕ) : ℝ)) = 0
  rw [hi0, hi1, hi2]; norm_num

/-- For any `ε, h, M₂`, the discrete Cahn--Hilliard flow has zero initial velocity at node `0`
on `compareExample1Init`. -/
theorem dchField_compareExample1Init_zero (ε h M₂ : ℝ) :
    dchField (uniformZModWeights 128) (periodicDiffOp 128) M₂ (glEnergy1D ε h 128)
      compareExample1Init 0 = 0 := by
  rw [dchField_apply, PiLp.smul_apply, smul_eq_mul, periodicDiffOp_apply,
    wGrad_glEnergy1D_compareExample1Init_near_zero ε h (Or.inl rfl),
    wGrad_glEnergy1D_compareExample1Init_near_zero ε h (Or.inr (Or.inl (by decide))),
    wGrad_glEnergy1D_compareExample1Init_near_zero ε h (Or.inr (Or.inr (by decide)))]; ring

/-- For any `ε, h, M₁`, the discrete conservative Allen--Cahn flow has nonzero global initial
velocity `M₁ * (375 / 8)` at node `0` on `compareExample1Init`. -/
theorem dpacField_compareExample1Init_zero (ε h M₁ : ℝ) :
    dpacField (uniformZModWeights 128) M₁ (glEnergy1D ε h 128) compareExample1Init 0 =
      M₁ * (375 / 8) := by
  rw [dpacField_apply, PiLp.smul_apply, smul_eq_mul, massProj_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
    wGrad_glEnergy1D_compareExample1Init_near_zero ε h (Or.inl rfl), zero_sub]
  have hmean : wMean (uniformZModWeights 128)
      (wGrad (uniformZModWeights 128) (glEnergy1D ε h 128) compareExample1Init) = 375 / 8 := by
    rw [wMean_eq_sum]
    have hterm : ∀ i : ZMod 128, uniformZModWeights 128 i *
          wGrad (uniformZModWeights 128) (glEnergy1D ε h 128) compareExample1Init i =
        (ε ^ 2 / h ^ 2) * (Matrix.periodicLaplacian 128 *ᵥ compareExample1Init.ofLp) i +
          (compareExample1Init i ^ 2 - 1) * compareExample1Init i := fun i ↦ by
      rw [wGrad_glEnergy1D_apply]; exact mul_div_cancel₀ _ (uniformZModWeights_pos 128 i).ne'
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Matrix.sum_periodicLaplacian_mulVec, mul_zero, zero_add]
    have heq : (∑ i : ZMod 128, (compareExample1Init i ^ 2 - 1) * compareExample1Init i) =
        ∑ n : Fin 128, (if 52 ≤ n.val ∧ n.val ≤ 76 then (15 / 8 : ℝ) else 0) :=
      Fintype.sum_equiv (ZMod.finEquiv 128).symm.toEquiv _ _ fun i ↦ by
        have hval : ((ZMod.finEquiv 128).symm.toEquiv i).val = i.val := rfl
        rw [compareExample1Init_apply_eq_ite, hval]; split_ifs <;> norm_num
    rw [heq, Fin.sum_univ_eq_sum_range (fun n ↦ if 52 ≤ n ∧ n ≤ 76 then (15 / 8 : ℝ) else 0)]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hinter : Finset.filter (fun x ↦ 52 ≤ x ∧ x ≤ 76) (Finset.range 128) =
        Finset.Icc 52 76 := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hinter, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num
  rw [hmean]; ring

/-- At `N = 128`, `ε^2 = 10^{-6}`, `h = 1 / 128`, `M₁ = 1`, `M₂ = 1 / 128^2`, the initial
velocities of D-PAC and D-CH on `compareExample1Init` are genuinely distinct. -/
theorem dpacField_ne_dchField_compareExample1Init :
    dpacField (uniformZModWeights 128) 1 (glEnergy1D (1 / 1000) (1 / 128) 128)
        compareExample1Init 0 = 375 / 8 ∧
      dchField (uniformZModWeights 128) (periodicDiffOp 128) (1 / 128 ^ 2)
        (glEnergy1D (1 / 1000) (1 / 128) 128) compareExample1Init 0 = 0 ∧
      dpacField (uniformZModWeights 128) 1 (glEnergy1D (1 / 1000) (1 / 128) 128)
          compareExample1Init ≠
        dchField (uniformZModWeights 128) (periodicDiffOp 128) (1 / 128 ^ 2)
          (glEnergy1D (1 / 1000) (1 / 128) 128) compareExample1Init := by
  have h1 := dpacField_compareExample1Init_zero (1 / 1000) (1 / 128) 1; rw [one_mul] at h1
  have h2 := dchField_compareExample1Init_zero (1 / 1000) (1 / 128) (1 / 128 ^ 2)
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (ZMod 128) ↦ v 0) heq
  rw [h1, h2] at h0; norm_num at h0

end PeriodicDoubleWell1D

/-! ### 2. Modified Linear Double-Well Potential `f_{ld}` -/

section ModifiedLinearDoubleWell

/-- The piecewise linear-quadratic double-well potential `f_{ld}(u)` with transition width `ε`. -/
def linDoubleWell (ε u : ℝ) : ℝ :=
  if u < -1 - ε then -(u + 1 + ε / 2) else if u < -1 + ε then (u + 1) ^ 2 / (2 * ε)
  else if u < -ε then u + 1 - ε / 2 else if u < ε then -(u ^ 2 / (2 * ε)) + 1 - ε
  else if u < 1 - ε then -u + 1 - ε / 2 else if u < 1 + ε then (u - 1) ^ 2 / (2 * ε)
  else u - 1 - ε / 2

theorem linDoubleWell_def (ε u : ℝ) : linDoubleWell ε u =
    if u < -1 - ε then -(u + 1 + ε / 2) else if u < -1 + ε then (u + 1) ^ 2 / (2 * ε)
    else if u < -ε then u + 1 - ε / 2 else if u < ε then -(u ^ 2 / (2 * ε)) + 1 - ε
    else if u < 1 - ε then -u + 1 - ε / 2 else if u < 1 + ε then (u - 1) ^ 2 / (2 * ε)
    else u - 1 - ε / 2 := by rfl

/-- The continuous piecewise-linear derivative of `linDoubleWell ε`. -/
def linDoubleWellDeriv (ε u : ℝ) : ℝ :=
  if u < -1 - ε then -1 else if u < -1 + ε then (u + 1) / ε else if u < -ε then 1
  else if u < ε then -(u / ε) else if u < 1 - ε then -1 else if u < 1 + ε then (u - 1) / ε
  else 1

theorem linDoubleWellDeriv_def (ε u : ℝ) : linDoubleWellDeriv ε u =
    if u < -1 - ε then -1 else if u < -1 + ε then (u + 1) / ε else if u < -ε then 1
    else if u < ε then -(u / ε) else if u < 1 - ε then -1 else if u < 1 + ε then (u - 1) / ε
    else 1 := by rfl

private theorem linDoubleWell_piece_one {ε u : ℝ} (hε₀ : 0 < ε) (hu : u ≤ -1 - ε) :
    linDoubleWell ε u = -(u + 1 + ε / 2) := by
  rw [linDoubleWell_def]; rcases lt_or_eq_of_le hu with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp; ring
private theorem linDoubleWell_piece_two {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : -1 - ε ≤ u) (h2 : u ≤ -1 + ε) : linDoubleWell ε u = (u + 1) ^ 2 / (2 * ε) := by
  rw [linDoubleWell_def, ite_eq_right (not_lt.mpr h1)]; rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp; ring
private theorem linDoubleWell_piece_three {ε u : ℝ} (hε₀ : 0 < ε) (h1 : -1 + ε ≤ u)
    (h2 : u ≤ -ε) : linDoubleWell ε u = u + 1 - ε / 2 := by
  rw [linDoubleWell_def, ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h1)]
  rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp; ring
private theorem linDoubleWell_piece_four {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : -ε ≤ u) (h2 : u ≤ ε) : linDoubleWell ε u = -(u ^ 2 / (2 * ε)) + 1 - ε := by
  rw [linDoubleWell_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h1)]
  rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp; ring
private theorem linDoubleWell_piece_five {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : ε ≤ u) (h2 : u ≤ 1 - ε) : linDoubleWell ε u = -u + 1 - ε / 2 := by
  rw [linDoubleWell_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr h1)]
  rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp; ring
private theorem linDoubleWell_piece_six {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : 1 - ε ≤ u) (h2 : u ≤ 1 + ε) : linDoubleWell ε u = (u - 1) ^ 2 / (2 * ε) := by
  rw [linDoubleWell_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h1)]
  rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _)]; field_simp; ring
private theorem linDoubleWell_piece_seven {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : 1 + ε ≤ u) : linDoubleWell ε u = u - 1 - ε / 2 := by
  rw [linDoubleWell_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr h1)]
theorem linDoubleWellDeriv_piece_one {ε u : ℝ} (hε₀ : 0 < ε) (hu : u ≤ -1 - ε) :
    linDoubleWellDeriv ε u = -1 := by
  rw [linDoubleWellDeriv_def]; rcases lt_or_eq_of_le hu with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp; ring
theorem linDoubleWellDeriv_piece_two {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : -1 - ε ≤ u) (h2 : u ≤ -1 + ε) : linDoubleWellDeriv ε u = (u + 1) / ε := by
  rw [linDoubleWellDeriv_def, ite_eq_right (not_lt.mpr h1)]
  rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp; ring
theorem linDoubleWellDeriv_piece_three {ε u : ℝ} (hε₀ : 0 < ε) (h1 : -1 + ε ≤ u)
    (h2 : u ≤ -ε) : linDoubleWellDeriv ε u = 1 := by
  rw [linDoubleWellDeriv_def, ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h1)]
  rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp
theorem linDoubleWellDeriv_piece_four {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : -ε ≤ u) (h2 : u ≤ ε) : linDoubleWellDeriv ε u = -(u / ε) := by
  rw [linDoubleWellDeriv_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h1)]
  rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp
theorem linDoubleWellDeriv_piece_five {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : ε ≤ u) (h2 : u ≤ 1 - ε) : linDoubleWellDeriv ε u = -1 := by
  rw [linDoubleWellDeriv_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr h1)]
  rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]; field_simp; ring
theorem linDoubleWellDeriv_piece_six {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : 1 - ε ≤ u) (h2 : u ≤ 1 + ε) : linDoubleWellDeriv ε u = (u - 1) / ε := by
  rw [linDoubleWellDeriv_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h1)]
  rcases lt_or_eq_of_le h2 with h | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (lt_irrefl _)]; field_simp; ring
theorem linDoubleWellDeriv_piece_seven {ε u : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (h1 : 1 + ε ≤ u) : linDoubleWellDeriv ε u = 1 := by
  rw [linDoubleWellDeriv_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_lt.mpr h1)]
private theorem hasDeriv_and_continuous_junction {f f' gL gR gL' gR' : ℝ → ℝ} {a b c : ℝ}
    (hba : b < a) (hac : a < c) (hL : ∀ x ∈ Set.Ioc b a, f x = gL x ∧ f' x = gL' x)
    (hR : ∀ x ∈ Set.Ico a c, f x = gR x ∧ f' x = gR' x) (hgL : HasDerivAt gL (gL' a) a)
    (hgR : HasDerivAt gR (gR' a) a) (hcL : ContinuousAt gL' a) (hcR : ContinuousAt gR' a)
    (hmatch : gL' a = gR' a) : HasDerivAt f (f' a) a ∧ ContinuousAt f' a := by
  have nhL : Set.Ioc b a ∈ 𝓝[Set.Iic a] a := by
    filter_upwards [inter_mem_nhdsWithin (Set.Iic a)
      (Ioo_mem_nhds hba (by linarith : a < a + 1))] with x hx using ⟨hx.2.1, hx.1⟩
  have nhR : Set.Ico a c ∈ 𝓝[Set.Ici a] a := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ici a)
      (Ioo_mem_nhds (by linarith : a - 1 < a) hac)] with x hx using ⟨hx.1, hx.2.2⟩
  have hdL : HasDerivWithinAt f (f' a) (Set.Iic a) a := by
    rw [(hL a ⟨hba, le_rfl⟩).2]; exact hgL.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.mem_of_superset nhL fun x hx ↦ (hL x hx).1) (hL a ⟨hba, le_rfl⟩).1
  have hdR : HasDerivWithinAt f (f' a) (Set.Ici a) a := by
    rw [(hL a ⟨hba, le_rfl⟩).2, hmatch]; exact hgR.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.mem_of_superset nhR fun x hx ↦ (hR x hx).1) (hR a ⟨le_rfl, hac⟩).1
  have hfcL : ContinuousWithinAt f' (Set.Iic a) a := hcL.continuousWithinAt.congr_of_eventuallyEq
    (Filter.mem_of_superset nhL fun x hx ↦ (hL x hx).2) (hL a ⟨hba, le_rfl⟩).2
  have hfcR : ContinuousWithinAt f' (Set.Ici a) a := hcR.continuousWithinAt.congr_of_eventuallyEq
    (Filter.mem_of_superset nhR fun x hx ↦ (hR x hx).2) ((hL a ⟨hba, le_rfl⟩).2.trans hmatch)
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := a),
    ← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := a)]
  exact ⟨hdL.union hdR, hfcL.union hfcR⟩

private theorem hasDeriv_and_continuous_linDoubleWell {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (u : ℝ) : HasDerivAt (linDoubleWell ε) (linDoubleWellDeriv ε u) u ∧
      ContinuousAt (linDoubleWellDeriv ε) u := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t ↦ -(t + 1 + ε / 2)) (-1) x := fun x ↦ by
    simpa using (((hasDerivAt_id' x).fun_add (hasDerivAt_const x 1)).fun_add
      (hasDerivAt_const x (ε / 2))).fun_neg
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t ↦ (t + 1) ^ 2 / (2 * ε)) ((x + 1) / ε) x := fun x ↦ by
    convert (((hasDerivAt_id' x).fun_add (hasDerivAt_const x 1)).fun_pow 2).div_const
      (2 * ε) using 1; field_simp; ring
  have hd3 : ∀ x : ℝ, HasDerivAt (fun t ↦ t + 1 - ε / 2) 1 x := fun x ↦ by
    simpa using ((hasDerivAt_id' x).fun_add (hasDerivAt_const x 1)).fun_sub
      (hasDerivAt_const x (ε / 2))
  have hd4 : ∀ x : ℝ, HasDerivAt (fun t ↦ -(t ^ 2 / (2 * ε)) + 1 - ε) (-(x / ε)) x := fun x ↦ by
    convert ((((hasDerivAt_id' x).fun_pow 2).div_const (2 * ε)).fun_neg.fun_add
      (hasDerivAt_const x 1)).fun_sub (hasDerivAt_const x ε) using 1; field_simp; ring
  have hd5 : ∀ x : ℝ, HasDerivAt (fun t ↦ -t + 1 - ε / 2) (-1) x := fun x ↦ by
    simpa using (((hasDerivAt_id' x).fun_neg).fun_add (hasDerivAt_const x 1)).fun_sub
      (hasDerivAt_const x (ε / 2))
  have hd6 : ∀ x : ℝ, HasDerivAt (fun t ↦ (t - 1) ^ 2 / (2 * ε)) ((x - 1) / ε) x := fun x ↦ by
    convert (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x 1)).fun_pow 2).div_const
      (2 * ε) using 1; field_simp; ring
  have hd7 : ∀ x : ℝ, HasDerivAt (fun t ↦ t - 1 - ε / 2) 1 x := fun x ↦ by
    simpa using ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x 1)).fun_sub
      (hasDerivAt_const x (ε / 2))
  have openIoo : ∀ {g g' : ℝ → ℝ} {a b : ℝ}, a < u → u < b → HasDerivAt g (g' u) u →
      ContinuousAt g' u →
      (∀ x ∈ Set.Ioo a b, linDoubleWell ε x = g x ∧ linDoubleWellDeriv ε x = g' x) →
      HasDerivAt (linDoubleWell ε) (linDoubleWellDeriv ε u) u ∧
        ContinuousAt (linDoubleWellDeriv ε) u := fun ha hb hd hc heq ↦ by
    rw [(heq u ⟨ha, hb⟩).2]; have nh := Ioo_mem_nhds ha hb
    exact ⟨hd.congr_of_eventuallyEq (Filter.mem_of_superset nh fun x hx ↦ (heq x hx).1),
      hc.congr (Filter.mem_of_superset nh fun x hx ↦ (heq x hx).2.symm)⟩
  by_cases h1 : u < -1 - ε
  · rw [linDoubleWellDeriv_piece_one hε₀ h1.le]
    exact ⟨(hd1 u).congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds h1) fun x hx ↦
      linDoubleWell_piece_one hε₀ hx.le), continuousAt_const.congr (Filter.mem_of_superset
        (Iio_mem_nhds h1) fun x hx ↦ (linDoubleWellDeriv_piece_one hε₀ hx.le).symm)⟩
  push Not at h1; rcases eq_or_lt_of_le h1 with rfl | h1'
  · exact hasDeriv_and_continuous_junction (b := -2 - ε) (by linarith) (by linarith)
      (fun x hx ↦ ⟨linDoubleWell_piece_one hε₀ hx.2, linDoubleWellDeriv_piece_one hε₀ hx.2⟩)
      (fun x hx ↦ ⟨linDoubleWell_piece_two hε₀ hε₁ hx.1 hx.2.le,
        linDoubleWellDeriv_piece_two hε₀ hε₁ hx.1 hx.2.le⟩)
      (hd1 _) (hd2 _) continuousAt_const (by fun_prop) (by field_simp; ring)
  by_cases h2 : u < -1 + ε
  · exact openIoo h1' h2 (hd2 u) (by fun_prop) fun x hx ↦
      ⟨linDoubleWell_piece_two hε₀ hε₁ hx.1.le hx.2.le,
        linDoubleWellDeriv_piece_two hε₀ hε₁ hx.1.le hx.2.le⟩
  push Not at h2; rcases eq_or_lt_of_le h2 with rfl | h2'
  · exact hasDeriv_and_continuous_junction (by linarith) (by linarith)
      (fun x hx ↦ ⟨linDoubleWell_piece_two hε₀ hε₁ hx.1.le hx.2,
        linDoubleWellDeriv_piece_two hε₀ hε₁ hx.1.le hx.2⟩)
      (fun x hx ↦ ⟨linDoubleWell_piece_three hε₀ hx.1 hx.2.le,
        linDoubleWellDeriv_piece_three hε₀ hx.1 hx.2.le⟩)
      (hd2 _) (hd3 _) (by fun_prop) continuousAt_const (by field_simp; ring)
  by_cases h3 : u < -ε
  · exact openIoo h2' h3 (hd3 u) continuousAt_const fun x hx ↦
      ⟨linDoubleWell_piece_three hε₀ hx.1.le hx.2.le,
        linDoubleWellDeriv_piece_three hε₀ hx.1.le hx.2.le⟩
  push Not at h3; rcases eq_or_lt_of_le h3 with rfl | h3'
  · exact hasDeriv_and_continuous_junction (by linarith) (by linarith)
      (fun x hx ↦ ⟨linDoubleWell_piece_three hε₀ hx.1.le hx.2,
        linDoubleWellDeriv_piece_three hε₀ hx.1.le hx.2⟩)
      (fun x hx ↦ ⟨linDoubleWell_piece_four hε₀ hε₁ hx.1 hx.2.le,
        linDoubleWellDeriv_piece_four hε₀ hε₁ hx.1 hx.2.le⟩)
      (hd3 _) (hd4 _) continuousAt_const (by fun_prop) (by field_simp)
  by_cases h4 : u < ε
  · exact openIoo h3' h4 (hd4 u) (by fun_prop) fun x hx ↦
      ⟨linDoubleWell_piece_four hε₀ hε₁ hx.1.le hx.2.le,
        linDoubleWellDeriv_piece_four hε₀ hε₁ hx.1.le hx.2.le⟩
  push Not at h4; rcases eq_or_lt_of_le h4 with rfl | h4'
  · exact hasDeriv_and_continuous_junction (by linarith) (by linarith)
      (fun x hx ↦ ⟨linDoubleWell_piece_four hε₀ hε₁ hx.1.le hx.2,
        linDoubleWellDeriv_piece_four hε₀ hε₁ hx.1.le hx.2⟩)
      (fun x hx ↦ ⟨linDoubleWell_piece_five hε₀ hε₁ hx.1 hx.2.le,
        linDoubleWellDeriv_piece_five hε₀ hε₁ hx.1 hx.2.le⟩)
      (hd4 _) (hd5 _) (by fun_prop) continuousAt_const (by field_simp)
  by_cases h5 : u < 1 - ε
  · exact openIoo h4' h5 (hd5 u) continuousAt_const fun x hx ↦
      ⟨linDoubleWell_piece_five hε₀ hε₁ hx.1.le hx.2.le,
        linDoubleWellDeriv_piece_five hε₀ hε₁ hx.1.le hx.2.le⟩
  push Not at h5; rcases eq_or_lt_of_le h5 with rfl | h5'
  · exact hasDeriv_and_continuous_junction (by linarith) (by linarith)
      (fun x hx ↦ ⟨linDoubleWell_piece_five hε₀ hε₁ hx.1.le hx.2,
        linDoubleWellDeriv_piece_five hε₀ hε₁ hx.1.le hx.2⟩)
      (fun x hx ↦ ⟨linDoubleWell_piece_six hε₀ hε₁ hx.1 hx.2.le,
        linDoubleWellDeriv_piece_six hε₀ hε₁ hx.1 hx.2.le⟩)
      (hd5 _) (hd6 _) continuousAt_const (by fun_prop) (by field_simp; ring)
  by_cases h6 : u < 1 + ε
  · exact openIoo h5' h6 (hd6 u) (by fun_prop) fun x hx ↦
      ⟨linDoubleWell_piece_six hε₀ hε₁ hx.1.le hx.2.le,
        linDoubleWellDeriv_piece_six hε₀ hε₁ hx.1.le hx.2.le⟩
  push Not at h6; rcases eq_or_lt_of_le h6 with rfl | h6'
  · exact hasDeriv_and_continuous_junction (c := 2 + ε) (by linarith) (by linarith)
      (fun x hx ↦ ⟨linDoubleWell_piece_six hε₀ hε₁ hx.1.le hx.2,
        linDoubleWellDeriv_piece_six hε₀ hε₁ hx.1.le hx.2⟩)
      (fun x hx ↦ ⟨linDoubleWell_piece_seven hε₀ hε₁ hx.1,
        linDoubleWellDeriv_piece_seven hε₀ hε₁ hx.1⟩)
      (hd6 _) (hd7 _) (by fun_prop) continuousAt_const (by field_simp; ring)
  · rw [linDoubleWellDeriv_piece_seven hε₀ hε₁ h6'.le]
    exact ⟨(hd7 u).congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds h6') fun x hx ↦
      linDoubleWell_piece_seven hε₀ hε₁ hx.le), continuousAt_const.congr
        (Filter.mem_of_superset (Ioi_mem_nhds h6') fun x hx ↦
          (linDoubleWellDeriv_piece_seven hε₀ hε₁ hx.le).symm)⟩

/-- For `0 < ε < 1 / 2`, `linDoubleWell ε` is differentiable everywhere with derivative
`linDoubleWellDeriv ε`. -/
theorem hasDerivAt_linDoubleWell {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (u : ℝ) :
    HasDerivAt (linDoubleWell ε) (linDoubleWellDeriv ε u) u :=
  (hasDeriv_and_continuous_linDoubleWell hε₀ hε₁ u).1

/-- `deriv (linDoubleWell ε) = linDoubleWellDeriv ε` for `0 < ε < 1 / 2`. -/
theorem deriv_linDoubleWell {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    deriv (linDoubleWell ε) = linDoubleWellDeriv ε :=
  funext fun u ↦ (hasDerivAt_linDoubleWell hε₀ hε₁ u).deriv

/-- For `0 < ε < 1 / 2`, `linDoubleWellDeriv ε` is continuous on `ℝ`. -/
theorem continuous_linDoubleWellDeriv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    Continuous (linDoubleWellDeriv ε) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDeriv_and_continuous_linDoubleWell hε₀ hε₁ u).2

/-- For `0 < ε < 1 / 2`, `linDoubleWell ε` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_one_linDoubleWell {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ContDiff ℝ 1 (linDoubleWell ε) := by
  rw [contDiff_one_iff_deriv, deriv_linDoubleWell hε₀ hε₁]
  exact ⟨fun u ↦ (hasDerivAt_linDoubleWell hε₀ hε₁ u).differentiableAt,
    continuous_linDoubleWellDeriv hε₀ hε₁⟩

/-- The 4-dimensional separable double-well energy `F_{ld}(u) = ∑ i : Fin 4, f_{ld}(u_i)`. -/
def linDoubleWellEnergy (ε : ℝ) (u : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i : Fin 4, linDoubleWell ε (u i)
theorem linDoubleWellEnergy_def (ε : ℝ) (u : EuclideanSpace ℝ (Fin 4)) :
    linDoubleWellEnergy ε u = ∑ i : Fin 4, linDoubleWell ε (u i) := by rfl

/-- For `0 < ε < 1 / 2`, `linDoubleWellEnergy ε` is `C¹` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_one_linDoubleWellEnergy {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ContDiff ℝ 1 (linDoubleWellEnergy ε) := ContDiff.sum fun i _ ↦
  (contDiff_one_linDoubleWell hε₀ hε₁).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Fréchet derivative of `linDoubleWellEnergy ε` at `u`. -/
theorem hasFDerivAt_linDoubleWellEnergy {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (u : EuclideanSpace ℝ (Fin 4)) : HasFDerivAt (linDoubleWellEnergy ε)
      (∑ i : Fin 4, linDoubleWellDeriv ε (u i) • EuclideanSpace.proj (𝕜 := ℝ) i) u :=
  HasFDerivAt.fun_sum fun i _ ↦ by
    have hc := (hasDerivAt_linDoubleWell hε₀ hε₁ (u i)).comp_hasFDerivAt u
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    convert hc; rfl

/-- `wGrad` component formula for `linDoubleWellEnergy ε`. -/
@[grind =] theorem wGrad_linDoubleWellEnergy_apply {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (w : Fin 4 → ℝ) (u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    wGrad w (linDoubleWellEnergy ε) u i = linDoubleWellDeriv ε (u i) / w i := by
  rw [wGrad_apply, (hasFDerivAt_linDoubleWellEnergy hε₀ hε₁ u).fderiv]
  simp [PiLp.single_apply, mul_ite]

end ModifiedLinearDoubleWell

/-! ### 3. 4-Point Discrete Laplacians, Steady States, and Discrepancy Disproof -/

section FourPointOperatorsAndEquilibria

/-- Normalized uniform weights `fun _ ↦ 1 / 4` on `Fin 4`. -/
def uniformFourWeights : Fin 4 → ℝ := fun _ ↦ (1 / 4 : ℝ)
theorem uniformFourWeights_def : uniformFourWeights = fun _ : Fin 4 ↦ (1 / 4 : ℝ) := by rfl
@[simp, grind =] theorem uniformFourWeights_apply (i : Fin 4) : uniformFourWeights i = 1 / 4 := by
  rfl
/-- Each entry of `uniformFourWeights` is strictly positive. -/
theorem uniformFourWeights_pos (i : Fin 4) : 0 < uniformFourWeights i := by
  rw [uniformFourWeights_apply]; norm_num
/-- The entries of `uniformFourWeights` sum to `1`. -/
theorem uniformFourWeights_sum : ∑ i : Fin 4, uniformFourWeights i = 1 := by
  rw [Fin.sum_univ_four]; simp [uniformFourWeights_apply]; norm_num
/-- Index equivalence `ZMod 4 ≃ Fin 4` transporting the 4-point periodic Laplacian to `Fin 4`. -/
def zmodFourEquivFinFour : ZMod 4 ≃ Fin 4 := (ZMod.finEquiv 4).symm.toEquiv
@[simp, grind =] theorem zmodFourEquivFinFour_apply (i : ZMod 4) :
    zmodFourEquivFinFour i = ⟨i.val, i.val_lt⟩ := by rfl
@[simp, grind =] theorem zmodFourEquivFinFour_symm_apply (i : Fin 4) :
    zmodFourEquivFinFour.symm i = (i.val : ZMod 4) :=
  Fin.ext (by
    change (ZMod.finEquiv 4 i).val = (i.val : ZMod 4).val; rw [ZMod.val_natCast_of_lt i.isLt]; rfl)
/-- The 4-point 1D discrete homogeneous Neumann Laplacian on `EuclideanSpace ℝ (Fin 4)`. -/
def neumannFourDiffOp : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.neumannLaplacian1D 4)
theorem neumannFourDiffOp_def :
    neumannFourDiffOp = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.neumannLaplacian1D 4) := by rfl
@[simp, grind =] theorem ofLp_neumannFourDiffOp (u : EuclideanSpace ℝ (Fin 4)) :
    (neumannFourDiffOp u).ofLp = Matrix.neumannLaplacian1D 4 *ᵥ u.ofLp := by rfl
/-- The 4-point 1D periodic discrete Laplacian on `EuclideanSpace ℝ (Fin 4)`. -/
def periodicFourDiffOp : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ)
    ((Matrix.periodicLaplacian 4).reindex zmodFourEquivFinFour zmodFourEquivFinFour)
theorem periodicFourDiffOp_def :
    periodicFourDiffOp = Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((Matrix.periodicLaplacian 4).reindex zmodFourEquivFinFour zmodFourEquivFinFour) := by rfl
@[simp, grind =] theorem ofLp_periodicFourDiffOp (u : EuclideanSpace ℝ (Fin 4)) :
    (periodicFourDiffOp u).ofLp =
      ((Matrix.periodicLaplacian 4).reindex zmodFourEquivFinFour zmodFourEquivFinFour) *ᵥ
        u.ofLp := by rfl
private theorem periodicLaplacian4_reindex_mulVec (v : Fin 4 → ℝ) (i : Fin 4) :
    (((Matrix.periodicLaplacian 4).reindex zmodFourEquivFinFour zmodFourEquivFinFour) *ᵥ v) i =
      (Matrix.periodicLaplacian 4 *ᵥ (v ∘ zmodFourEquivFinFour))
        (zmodFourEquivFinFour.symm i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply]
  exact (Equiv.sum_comp zmodFourEquivFinFour.symm _).symm
@[simp] private theorem periodicFourDiffOp_apply (u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    periodicFourDiffOp u i = 2 * u i - u (i + 1) - u (i - 1) := by
  change (((Matrix.periodicLaplacian 4).reindex zmodFourEquivFinFour zmodFourEquivFinFour) *ᵥ
    u.ofLp) i = _
  rw [periodicLaplacian4_reindex_mulVec, Matrix.periodicLaplacian_mulVec]; fin_cases i <;> rfl
/-- `neumannFourDiffOp` is an admissible mass-conserving operator for `uniformFourWeights`. -/
theorem isMassConservingOperator_neumannFourDiffOp :
    IsMassConservingOperator uniformFourWeights neumannFourDiffOp :=
  isMassConserving_toEuclideanCLM_of_const (by norm_num : (0 : ℝ) < 1 / 4)
    (Matrix.isSymm_neumannLaplacian1D 4) (Matrix.posSemidef_neumannLaplacian1D 4)
    (Matrix.neumannLaplacian1D_mulVec_eq_zero_iff_const 4)
/-- `periodicFourDiffOp` is an admissible mass-conserving operator for `uniformFourWeights`. -/
theorem isMassConservingOperator_periodicFourDiffOp :
    IsMassConservingOperator uniformFourWeights periodicFourDiffOp := by
  let e := zmodFourEquivFinFour; let M := (Matrix.periodicLaplacian 4).reindex e e
  have hSymm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_reindex, (Matrix.isSymm_periodicLaplacian 4).eq]
  have hPSD : M.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSymm fun v ↦ by
    have hdot : v ⬝ᵥ (M *ᵥ v) = (v ∘ e) ⬝ᵥ (Matrix.periodicLaplacian 4 *ᵥ (v ∘ e)) := by
      simp_rw [dotProduct]
      change ∑ i, v i * (((Matrix.periodicLaplacian 4).reindex zmodFourEquivFinFour
        zmodFourEquivFinFour) *ᵥ v) i = _
      simp_rw [periodicLaplacian4_reindex_mulVec]
      exact (Equiv.sum_comp zmodFourEquivFinFour _).symm
    rw [star_trivial, hdot, Matrix.dotProduct_periodicLaplacian_mulVec]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hKer : ∀ v : Fin 4 → ℝ, M *ᵥ v = 0 ↔ ∃ α : ℝ, v = Function.const (Fin 4) α := fun v ↦ by
    constructor
    · intro hv
      have hz : Matrix.periodicLaplacian 4 *ᵥ (v ∘ e) = 0 := by
        ext j; have hj : (((Matrix.periodicLaplacian 4).reindex zmodFourEquivFinFour
            zmodFourEquivFinFour) *ᵥ v) (zmodFourEquivFinFour j) = 0 := congrFun hv (e j)
        rwa [periodicLaplacian4_reindex_mulVec, Equiv.symm_apply_apply] at hj
      have hconst := (Matrix.periodicLaplacian_mulVec_eq_zero_iff 4 (v ∘ e)).mp hz
      exact ⟨v 0, funext fun i ↦ by simpa using hconst (e.symm i) (e.symm 0)⟩
    · rintro ⟨α, rfl⟩; ext i; rw [periodicLaplacian4_reindex_mulVec]
      exact congrFun (Matrix.periodicLaplacian_mulVec_const 4 α) _
  exact isMassConserving_toEuclideanCLM_of_const (by norm_num : (0 : ℝ) < 1 / 4) hSymm hPSD hKer
/-- `neumannFourDiffOp` and `periodicFourDiffOp` are distinct operators on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem neumannFourDiffOp_ne_periodicFourDiffOp : neumannFourDiffOp ≠ periodicFourDiffOp := by
  intro h; have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦
    T (EuclideanSpace.single 0 1) 0) h
  have hL : neumannFourDiffOp (EuclideanSpace.single 0 1) 0 = 1 := by
    change (Matrix.neumannLaplacian1D 4 *ᵥ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp) 0 = 1
    simp [Matrix.mulVec, dotProduct, Matrix.neumannLaplacian1D_apply]
  have hR : periodicFourDiffOp (EuclideanSpace.single 0 1) 0 = 2 := by
    rw [periodicFourDiffOp_apply]; simp
  linarith
/-- The 4-point initial state `u⁰ = (0.5, 0.1, -0.8, 0.8)` (`sum = 0.6`). -/
def doubleWellInit : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0.5, 0.1, -0.8, 0.8]
theorem doubleWellInit_def : doubleWellInit = WithLp.toLp 2 ![0.5, 0.1, -0.8, 0.8] := by rfl
@[simp, grind =] theorem doubleWellInit_apply (i : Fin 4) :
    doubleWellInit i = (![0.5, 0.1, -0.8, 0.8] : Fin 4 → ℝ) i := by rfl
/-- The coordinate sum of `doubleWellInit` is `0.6`. -/
theorem sum_doubleWellInit : ∑ i : Fin 4, doubleWellInit i = 0.6 := by
  rw [Fin.sum_univ_four]; simp [doubleWellInit_apply]; norm_num
/-- The weighted mean of `doubleWellInit` under `uniformFourWeights` is `0.15`. -/
theorem wMean_doubleWellInit : wMean uniformFourWeights doubleWellInit = 0.15 := by
  rw [wMean_eq_sum, Fin.sum_univ_four]; simp [doubleWellInit_apply]; norm_num
/-- The equilibrium vector `u^{e1}` stated in the source paper, carrying `(2 + ε) / 3`. -/
def doubleWellEq1Paper (ε : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0.5 + (2 + ε) / 3, 0.1 + (2 + ε) / 3, -1 - ε, 0.8 + (2 + ε) / 3]
theorem doubleWellEq1Paper_def (ε : ℝ) : doubleWellEq1Paper ε =
    WithLp.toLp 2 ![0.5 + (2 + ε) / 3, 0.1 + (2 + ε) / 3, -1 - ε, 0.8 + (2 + ε) / 3] := by rfl
@[simp, grind =] theorem doubleWellEq1Paper_apply (ε : ℝ) (i : Fin 4) :
    doubleWellEq1Paper ε i =
      (![0.5 + (2 + ε) / 3, 0.1 + (2 + ε) / 3, -1 - ε, 0.8 + (2 + ε) / 3] : Fin 4 → ℝ) i := by rfl
/-- Discrepancy witness: the paper's `doubleWellEq1Paper ε` has coordinate sum `2.4 ≠ 0.6`. -/
theorem sum_doubleWellEq1Paper_ne (ε : ℝ) :
    ∑ i : Fin 4, doubleWellEq1Paper ε i = 2.4 ∧ ∑ i : Fin 4, doubleWellEq1Paper ε i ≠ 0.6 := by
  have hsum : ∑ i : Fin 4, doubleWellEq1Paper ε i = 2.4 := by
    rw [Fin.sum_univ_four]; simp [doubleWellEq1Paper_apply]; ring
  exact ⟨hsum, by rw [hsum]; norm_num⟩
/-- Discrepancy witness: at `ε = 1 / 1000` and nonzero `M₁`, `doubleWellEq1Paper (1 / 1000)` is
not a steady state of `dpacField`. -/
theorem dpacField_doubleWellEq1Paper_ne_zero {M₁ : ℝ} (hM₁ : M₁ ≠ 0) :
    dpacField uniformFourWeights M₁ (linDoubleWellEnergy (1 / 1000))
      (doubleWellEq1Paper (1 / 1000)) ≠ 0 := by
  have hε₀ : (0 : ℝ) < 1 / 1000 := by norm_num
  have hε₁ : (1 / 1000 : ℝ) < 1 / 2 := by norm_num
  intro hzero; have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0 - v 1) hzero
  rw [PiLp.zero_apply, PiLp.zero_apply, sub_zero, dpacField_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, massProj_apply, PiLp.sub_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at h01
  simp_rw [onesVec_apply, mul_one, wGrad_linDoubleWellEnergy_apply hε₀ hε₁,
    uniformFourWeights_apply, doubleWellEq1Paper_apply] at h01
  have hd0 := linDoubleWellDeriv_piece_seven hε₀ hε₁ (u := 0.5 + (2 + 1 / 1000) / 3) (by norm_num)
  have hd1 := linDoubleWellDeriv_piece_five hε₀ hε₁
    (u := 0.1 + (2 + 1 / 1000) / 3) (by norm_num) (by norm_num)
  change -M₁ * (linDoubleWellDeriv (1 / 1000) (0.5 + (2 + 1 / 1000) / 3) / (1 / 4) - _) -
    -M₁ * (linDoubleWellDeriv (1 / 1000) (0.1 + (2 + 1 / 1000) / 3) / (1 / 4) - _) = 0 at h01
  rw [hd0, hd1] at h01; exact hM₁ (by linarith)
/-- Repaired D-PAC steady state `u^{e1}` with `(0.2 + ε) / 3`. -/
def doubleWellEq1 (ε : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0.5 + (0.2 + ε) / 3, 0.1 + (0.2 + ε) / 3, -1 - ε, 0.8 + (0.2 + ε) / 3]
theorem doubleWellEq1_def (ε : ℝ) : doubleWellEq1 ε =
    WithLp.toLp 2 ![0.5 + (0.2 + ε) / 3, 0.1 + (0.2 + ε) / 3, -1 - ε, 0.8 + (0.2 + ε) / 3] := by rfl
@[simp, grind =] theorem doubleWellEq1_apply (ε : ℝ) (i : Fin 4) :
    doubleWellEq1 ε i =
      (![0.5 + (0.2 + ε) / 3, 0.1 + (0.2 + ε) / 3, -1 - ε, 0.8 + (0.2 + ε) / 3] : Fin 4 → ℝ) i := by
  rfl
/-- The repaired D-PAC equilibrium `doubleWellEq1 ε` conserves total sum `0.6`. -/
theorem sum_doubleWellEq1 (ε : ℝ) : ∑ i : Fin 4, doubleWellEq1 ε i = 0.6 := by
  rw [Fin.sum_univ_four]; simp [doubleWellEq1_apply]; ring
/-- For `0 < ε ≤ 1 / 10`, `doubleWellEq1 ε` is an equilibrium of `dpacField`. -/
theorem dpacField_doubleWellEq1_eq_zero {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 10) (M₁ : ℝ) :
    dpacField uniformFourWeights M₁ (linDoubleWellEnergy ε) (doubleWellEq1 ε) = 0 := by
  have hε₂ : ε < 1 / 2 := by linarith
  have hgrad : wGrad uniformFourWeights (linDoubleWellEnergy ε) (doubleWellEq1 ε) =
      (-4 : ℝ) • onesVec := by
    ext i; rw [wGrad_linDoubleWellEnergy_apply hε₀ hε₂, uniformFourWeights_apply, PiLp.smul_apply,
      smul_eq_mul, onesVec_apply, mul_one]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ (by simp; linarith) (by simp; linarith)]; norm_num
    · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ (by simp; linarith) (by simp; linarith)]; norm_num
    · rw [linDoubleWellDeriv_piece_two hε₀ hε₂ (by simp) (by simp; linarith)]
      simp; field_simp; ring
    · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ (by simp; linarith) (by simp; linarith)]; norm_num
  rw [dpacField_apply, hgrad, map_smul, massProj_onesVec uniformFourWeights_sum, smul_zero,
    smul_zero]
/-- The D-CH steady state `u^{e2} = (0.5, 0.2 + ε / 2, -1 - ε, 0.9 + ε / 2)`. -/
def doubleWellEq2 (ε : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0.5, 0.2 + ε / 2, -1 - ε, 0.9 + ε / 2]
theorem doubleWellEq2_def (ε : ℝ) :
    doubleWellEq2 ε = WithLp.toLp 2 ![0.5, 0.2 + ε / 2, -1 - ε, 0.9 + ε / 2] := by rfl
@[simp, grind =] theorem doubleWellEq2_apply (ε : ℝ) (i : Fin 4) :
    doubleWellEq2 ε i = (![0.5, 0.2 + ε / 2, -1 - ε, 0.9 + ε / 2] : Fin 4 → ℝ) i := by rfl
/-- `doubleWellEq2 ε` conserves total sum `0.6`. -/
theorem sum_doubleWellEq2 (ε : ℝ) : ∑ i : Fin 4, doubleWellEq2 ε i = 0.6 := by
  rw [Fin.sum_univ_four]; simp [doubleWellEq2_apply]; ring
/-- `doubleWellEq1 ε` and `doubleWellEq2 ε` are distinct for every `ε ≥ 0`. -/
theorem doubleWellEq1_ne_doubleWellEq2 {ε : ℝ} (hε : 0 ≤ ε) :
    doubleWellEq1 ε ≠ doubleWellEq2 ε := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
  rw [doubleWellEq1_apply, doubleWellEq2_apply] at h0; dsimp at h0; linarith
private theorem wGrad_doubleWellEq2_eq_const {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 15) :
    wGrad uniformFourWeights (linDoubleWellEnergy ε) (doubleWellEq2 ε) = (-4 : ℝ) • onesVec := by
  have hε₂ : ε < 1 / 2 := by linarith
  ext i; rw [wGrad_linDoubleWellEnergy_apply hε₀ hε₂, uniformFourWeights_apply, PiLp.smul_apply,
    smul_eq_mul, onesVec_apply, mul_one]
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ (by simp; linarith) (by simp; linarith)]; norm_num
  · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ (by simp; linarith) (by simp; linarith)]; norm_num
  · rw [linDoubleWellDeriv_piece_two hε₀ hε₂ (by simp) (by simp; linarith)]
    simp; field_simp; ring
  · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ (by simp; linarith) (by simp; linarith)]; norm_num
/-- For `0 < ε ≤ 1 / 15` (covering `ε = 1 / 1000`), `doubleWellEq2 ε` is a steady state of
`dchField` under `neumannFourDiffOp`. -/
theorem dchField_neumann_doubleWellEq2_eq_zero {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 15) (M₂ : ℝ) :
    dchField uniformFourWeights neumannFourDiffOp M₂ (linDoubleWellEnergy ε)
      (doubleWellEq2 ε) = 0 := by
  rw [dchField_apply, wGrad_doubleWellEq2_eq_const hε₀ hε₁, map_smul,
    isMassConservingOperator_neumannFourDiffOp.apply_onesVec, smul_zero, smul_zero]
/-- For `0 < ε ≤ 1 / 15` (covering `ε = 1 / 1000`), `doubleWellEq2 ε` is a steady state of
`dchField` under `periodicFourDiffOp`. -/
theorem dchField_periodic_doubleWellEq2_eq_zero {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 15) (M₂ : ℝ) :
    dchField uniformFourWeights periodicFourDiffOp M₂ (linDoubleWellEnergy ε)
      (doubleWellEq2 ε) = 0 := by
  rw [dchField_apply, wGrad_doubleWellEq2_eq_const hε₀ hε₁, map_smul,
    isMassConservingOperator_periodicFourDiffOp.apply_onesVec, smul_zero, smul_zero]
/-- Sharpness witness for `ε ≤ 1 / 15`: at `ε = 1 / 10`, component `3` of `doubleWellEq2 (1 / 10)`
equals `0.95 > 0.9 = 1 - ε`, so `doubleWellEq2 (1 / 10)` is NOT a steady state of `dchField` for
`M₂ ≠ 0`. -/
theorem dchField_neumann_doubleWellEq2_tenth_ne_zero {M₂ : ℝ} (hM₂ : M₂ ≠ 0) :
    dchField uniformFourWeights neumannFourDiffOp M₂ (linDoubleWellEnergy (1 / 10))
      (doubleWellEq2 (1 / 10)) ≠ 0 := by
  have hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hε₁ : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  intro hzero; have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hzero
  rw [PiLp.zero_apply, dchField_apply, PiLp.smul_apply, smul_eq_mul] at h3
  have hw : wGrad uniformFourWeights (linDoubleWellEnergy (1 / 10))
      (doubleWellEq2 (1 / 10)) = WithLp.toLp 2 ![-4, -4, -4, -2] := by
    ext j; rw [wGrad_linDoubleWellEnergy_apply hε₀ hε₁, uniformFourWeights_apply,
      doubleWellEq2_apply]
    fin_cases j
    · rw [linDoubleWellDeriv_piece_five hε₀ hε₁ (by norm_num) (by norm_num)]; norm_num
    · rw [linDoubleWellDeriv_piece_five hε₀ hε₁ (by norm_num) (by norm_num)]; norm_num
    · rw [linDoubleWellDeriv_piece_two hε₀ hε₁ (by norm_num) (by norm_num)]; norm_num
    · rw [linDoubleWellDeriv_piece_six hε₀ hε₁ (by norm_num) (by norm_num)]; norm_num
  rw [hw] at h3
  have hL : neumannFourDiffOp (WithLp.toLp 2 ![-4, -4, -4, -2]) 3 = 2 := by
    change (Matrix.neumannLaplacian1D 4 *ᵥ ![-4, -4, -4, -2]) 3 = 2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [Matrix.neumannLaplacian1D_apply]; norm_num
  rw [hL] at h3; exact hM₂ (by linarith)

end FourPointOperatorsAndEquilibria

/-! ### 4. Exact Analytical ODE Trajectories, Uniqueness, and Convergence -/

section ExactTrajectories

private theorem hasDerivWithinAt_piecewise_exp {t₁ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 4)}
    {u₀ v uInf c : EuclideanSpace ℝ (Fin 4)} {r : ℝ} (hf_le : ∀ t ≤ t₁, f t = u₀ + t • v)
    (hf_gt : ∀ t, t₁ < t → f t = uInf + Real.exp (-r * (t - t₁)) • c)
    (hswitch : u₀ + t₁ • v = uInf + c) (hvel : (-r) • c = v) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f
      (if t ≤ t₁ then v else Real.exp (-r * (t - t₁)) • v) (Set.Ici 0) t := by
  intro t _
  have hd1 : ∀ s : ℝ, HasDerivAt (fun x ↦ u₀ + x • v) v s := fun s ↦ by
    simpa using (hasDerivAt_const s u₀).fun_add ((hasDerivAt_id' s).smul_const v)
  have hd2 : ∀ s : ℝ, HasDerivAt (fun x ↦ uInf + Real.exp (-r * (x - t₁)) • c)
      (Real.exp (-r * (s - t₁)) • v) s := fun s ↦ by
    have hlin : HasDerivAt (fun x ↦ -r * (x - t₁)) (-r) s := by
      simpa using ((hasDerivAt_id' s).sub_const t₁).const_mul (-r)
    have hexp : HasDerivAt (fun x ↦ Real.exp (-r * (x - t₁)) • c)
        (Real.exp (-r * (s - t₁)) • v) s :=
      (hlin.exp.smul_const c).congr_deriv (by rw [mul_smul, hvel])
    simpa using (hasDerivAt_const s uInf).fun_add hexp
  rcases lt_trichotomy t t₁ with hlt | heq | hgt
  · rw [ite_eq_left hlt.le]
    exact ((hd1 t).congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs ↦
      hf_le s hs.le)).hasDerivWithinAt
  · subst heq; rw [ite_eq_left le_rfl]
    have nhL : Set.Ioc (t - 1) t ∈ 𝓝[Set.Iic t] t := by
      filter_upwards [inter_mem_nhdsWithin (Set.Iic t)
        (Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))]
        with x hx using ⟨hx.2.1, hx.1⟩
    have nhR : Set.Ico t (t + 1) ∈ 𝓝[Set.Ici t] t := by
      filter_upwards [inter_mem_nhdsWithin (Set.Ici t)
        (Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))]
        with x hx using ⟨hx.1, hx.2.2⟩
    have hL : HasDerivWithinAt f v (Set.Iic t) t := (hd1 t).hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.mem_of_superset nhL fun s hs ↦ hf_le s hs.2) (hf_le t le_rfl)
    have hR : HasDerivWithinAt f v (Set.Ici t) t := by
      have hdr := (hd2 t).hasDerivWithinAt (s := Set.Ici t)
      rw [sub_self, mul_zero, Real.exp_zero, one_smul] at hdr
      refine hdr.congr_of_eventuallyEq (Filter.mem_of_superset nhR fun s hs ↦ ?_) ?_
      · rcases eq_or_lt_of_le hs.1 with rfl | hgt'
        · change f t = uInf + Real.exp (-r * (t - t)) • c
          rw [hf_le t le_rfl, hswitch, sub_self, mul_zero, Real.exp_zero, one_smul]
        · exact hf_gt s hgt'
      · rw [hf_le t le_rfl, hswitch, sub_self, mul_zero, Real.exp_zero, one_smul]
    exact ((by rw [← Set.Iic_union_Ici (a := t)]; exact hL.union hR :
      HasDerivWithinAt f v Set.univ t)).mono (Set.subset_univ _)
  · rw [ite_eq_right (not_le.mpr hgt)]
    exact ((hd2 t).congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦
      hf_gt s hs)).hasDerivWithinAt
private theorem tendsto_piecewise_exp {t₁ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 4)}
    {uInf c : EuclideanSpace ℝ (Fin 4)} {r : ℝ} (hr : 0 < r)
    (hf_gt : ∀ t, t₁ < t → f t = uInf + Real.exp (-r * (t - t₁)) • c) :
    Tendsto f atTop (𝓝 uInf) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-r * (t - t₁))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (tendsto_atTop_add_const_right atTop _ tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
  have hlim : Tendsto (fun t : ℝ ↦ uInf + Real.exp (-r * (t - t₁)) • c) atTop (𝓝 uInf) := by
    simpa using tendsto_const_nhds.add (hexp.smul_const c)
  exact hlim.congr' (by filter_upwards [eventually_gt_atTop t₁] with t ht; exact (hf_gt t ht).symm)
private theorem eq_const_on_Ici_of_hasDerivWithinAt_zero {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ici a, HasDerivWithinAt f 0 (Set.Ici a) t) :
    ∀ t ∈ Set.Ici a, f t = f a := fun t ht ↦ by
  have hconv := convex_iff_ordConnected.mpr (ordConnected_Ici (a := a))
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hf (fun _ _ ↦ by simp) (Set.mem_Ici.mpr le_rfl) ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
private theorem eq_exp_mul_on_Ici {a r : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ici a, HasDerivWithinAt f ((-r) * f t) (Set.Ici a) t) :
    ∀ t ∈ Set.Ici a, f t = Real.exp (-r * (t - a)) * f a := fun t ht ↦ by
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (-r)] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul (J := Set.Ici a) ordConnected_Ici
      (g := fun _ ↦ -r) continuousOn_const hf (Set.mem_Ici.mpr le_rfl) ht
private theorem sum_four_eq_of_wMean {u : EuclideanSpace ℝ (Fin 4)}
    (hm : wMean uniformFourWeights u = 0.15) :
    wMean uniformFourWeights u = 0.15 ∧ ∑ i : Fin 4, u i = 0.6 := by
  have hw : wMean uniformFourWeights u = (1 / 4 : ℝ) * ∑ i : Fin 4, u i := by
    rw [wMean_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ rfl
  exact ⟨hm, by linarith⟩
private theorem wGrad_phase1_eq {ε : ℝ} (hε₀ : 0 < ε) (hε₂ : ε < 1 / 2)
    {u : EuclideanSpace ℝ (Fin 4)}
    (h0 : ε ≤ u 0 ∧ u 0 ≤ 1 - ε) (h1 : ε ≤ u 1 ∧ u 1 ≤ 1 - ε)
    (h2 : -1 + ε ≤ u 2 ∧ u 2 ≤ -ε) (h3 : ε ≤ u 3 ∧ u 3 ≤ 1 - ε) :
    wGrad uniformFourWeights (linDoubleWellEnergy ε) u = WithLp.toLp 2 ![-4, -4, 4, -4] := by
  ext i; rw [wGrad_linDoubleWellEnergy_apply hε₀ hε₂, uniformFourWeights_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ h0.1 h0.2]; norm_num
  · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ h1.1 h1.2]; norm_num
  · rw [linDoubleWellDeriv_piece_three hε₀ h2.1 h2.2]; norm_num
  · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ h3.1 h3.2]; norm_num

/-- Switching time `t₁ = (0.2 - ε) / (6 * M₁)` along the D-PAC flow. -/
def dpacSwitchTime (ε M₁ : ℝ) : ℝ := (0.2 - ε) / (6 * M₁)
theorem dpacSwitchTime_def (ε M₁ : ℝ) : dpacSwitchTime ε M₁ = (0.2 - ε) / (6 * M₁) := by rfl
private abbrev dpacVel (M₁ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![2 * M₁, 2 * M₁, -6 * M₁, 2 * M₁]
private abbrev dpacCoeff (ε : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![-(2 * ε / 3), -(2 * ε / 3), 2 * ε, -(2 * ε / 3)]

/-- Exact analytical solution of the 4-point D-PAC gradient flow starting from `doubleWellInit`. -/
def dpacDoubleWellTraj (ε M₁ t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if t ≤ (0.2 - ε) / (6 * M₁) then
    WithLp.toLp 2 ![0.5 + 2 * M₁ * t, 0.1 + 2 * M₁ * t, -0.8 - 6 * M₁ * t, 0.8 + 2 * M₁ * t]
  else
    let e : ℝ := Real.exp (-((3 * M₁) / ε) * (t - (0.2 - ε) / (6 * M₁)))
    WithLp.toLp 2 ![0.5 + (0.2 + ε) / 3 - (2 * ε / 3) * e,
      0.1 + (0.2 + ε) / 3 - (2 * ε / 3) * e, -1 - ε + 2 * ε * e,
      0.8 + (0.2 + ε) / 3 - (2 * ε / 3) * e]

private theorem dpacDoubleWellTraj_apply_le {ε M₁ t : ℝ} (ht : t ≤ dpacSwitchTime ε M₁) :
    dpacDoubleWellTraj ε M₁ t = doubleWellInit + t • dpacVel M₁ := by
  rw [dpacDoubleWellTraj, ite_eq_left (by simpa [dpacSwitchTime_def] using ht)]
  ext i; fin_cases i <;> simp <;> ring

private theorem dpacDoubleWellTraj_apply_gt {ε M₁ t : ℝ} (ht : dpacSwitchTime ε M₁ < t) :
    dpacDoubleWellTraj ε M₁ t =
      doubleWellEq1 ε + Real.exp (-((3 * M₁) / ε) * (t - dpacSwitchTime ε M₁)) • dpacCoeff ε := by
  rw [dpacDoubleWellTraj, ite_eq_right (by simpa [dpacSwitchTime_def] using not_le.mpr ht)]
  ext i; fin_cases i <;> simp [dpacSwitchTime_def] <;> ring

/-- At `t = 0`, `dpacDoubleWellTraj ε M₁ 0 = doubleWellInit` when `ε ≤ 1 / 10` and `0 < M₁`. -/
theorem dpacDoubleWellTraj_zero {ε M₁ : ℝ} (hε₁ : ε ≤ 1 / 10) (hM₁ : 0 < M₁) :
    dpacDoubleWellTraj ε M₁ 0 = doubleWellInit := by
  have ht1 : 0 ≤ dpacSwitchTime ε M₁ := by
    rw [dpacSwitchTime_def]; exact div_nonneg (by linarith) (by positivity)
  rw [dpacDoubleWellTraj_apply_le ht1, zero_smul, add_zero]

private theorem dpacField_of_phase2_box {ε M₁ : ℝ} (hε₀ : 0 < ε) (hε₂ : ε < 1 / 2)
    {u : EuclideanSpace ℝ (Fin 4)} (hreg : ε ≤ u 0 ∧ u 0 ≤ 1 - ε ∧ ε ≤ u 1 ∧ u 1 ≤ 1 - ε ∧
      -1 - ε ≤ u 2 ∧ u 2 ≤ -1 + ε ∧ ε ≤ u 3 ∧ u 3 ≤ 1 - ε) :
    dpacField uniformFourWeights M₁ (linDoubleWellEnergy ε) u =
      ((u 2 + 1 + ε) / (2 * ε)) • dpacVel M₁ := by
  obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h3l, h3r⟩ := hreg
  have hd : ∀ i : Fin 4, linDoubleWellDeriv ε (u i) =
      (![-1, -1, (u 2 + 1) / ε, -1] : Fin 4 → ℝ) i := fun i ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact linDoubleWellDeriv_piece_five hε₀ hε₂ h0l h0r
    · exact linDoubleWellDeriv_piece_five hε₀ hε₂ h1l h1r
    · exact linDoubleWellDeriv_piece_two hε₀ hε₂ h2l h2r
    · exact linDoubleWellDeriv_piece_five hε₀ hε₂ h3l h3r
  ext i; rw [dpacField_apply, PiLp.smul_apply, smul_eq_mul, massProj_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one, wMean_eq_sum, Fin.sum_univ_four,
    PiLp.smul_apply, smul_eq_mul]
  simp_rw [wGrad_linDoubleWellEnergy_apply hε₀ hε₂, uniformFourWeights_apply, hd]
  fin_cases i <;> simp <;> field_simp <;> ring

private theorem dpacField_on_traj {ε M₁ t : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 10) (hM₁ : 0 < M₁)
    (ht0 : 0 ≤ t) :
    dpacField uniformFourWeights M₁ (linDoubleWellEnergy ε) (dpacDoubleWellTraj ε M₁ t) =
      if t ≤ dpacSwitchTime ε M₁ then dpacVel M₁
      else Real.exp (-((3 * M₁) / ε) * (t - dpacSwitchTime ε M₁)) • dpacVel M₁ := by
  have hε₂ : ε < 1 / 2 := by linarith
  by_cases ht1 : t ≤ dpacSwitchTime ε M₁
  · rw [ite_eq_left ht1, dpacDoubleWellTraj_apply_le ht1]
    have h2t : 6 * M₁ * t ≤ 0.2 - ε := by
      rw [dpacSwitchTime_def, le_div_iff₀ (by positivity)] at ht1; linarith
    have h6 : 0 ≤ 6 * M₁ * t := by positivity
    have hgrad := wGrad_phase1_eq hε₀ hε₂ (u := doubleWellInit + t • dpacVel M₁)
      ⟨by simp; nlinarith, by simp; linarith⟩ ⟨by simp; nlinarith, by simp; linarith⟩
      ⟨by simp; linarith, by simp; nlinarith⟩ ⟨by simp; nlinarith, by simp; linarith⟩
    rw [dpacField_apply, hgrad]; ext i; rw [PiLp.smul_apply, smul_eq_mul, massProj_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one, wMean_eq_sum,
      Fin.sum_univ_four]
    fin_cases i <;> norm_num <;> ring
  · push Not at ht1; rw [ite_eq_right (not_le.mpr ht1), dpacDoubleWellTraj_apply_gt ht1]
    set e : ℝ := Real.exp (-((3 * M₁) / ε) * (t - dpacSwitchTime ε M₁))
    have he_pos : 0 < e := Real.exp_pos _
    have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr ht1.le))
    have hbox := dpacField_of_phase2_box hε₀ hε₂ (M₁ := M₁) (u := doubleWellEq1 ε + e • dpacCoeff ε)
      ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith, by simp; nlinarith,
       by simp; nlinarith, by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
    rw [hbox]; congr 1; simp; field_simp; ring

/-- Exact ODE verification: for `0 < ε ≤ 1 / 10` and `M₁ > 0`, `dpacDoubleWellTraj ε M₁` solves
`u' = dpacField uniformFourWeights M₁ (linDoubleWellEnergy ε) u` on `[0, ∞)`. -/
theorem hasDerivWithinAt_dpacDoubleWellTraj {ε M₁ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 10)
    (hM₁ : 0 < M₁) : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (dpacDoubleWellTraj ε M₁)
      (dpacField uniformFourWeights M₁ (linDoubleWellEnergy ε) (dpacDoubleWellTraj ε M₁ t))
      (Set.Ici 0) t := fun t ht ↦ by
  have hswitch : doubleWellInit + dpacSwitchTime ε M₁ • dpacVel M₁ =
      doubleWellEq1 ε + dpacCoeff ε := by
    ext i; fin_cases i <;> (simp [dpacSwitchTime_def]; field_simp; ring)
  have hvel : (-((3 * M₁) / ε)) • dpacCoeff ε = dpacVel M₁ := by
    ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp; field_simp
    · simp; field_simp
    · simp; field_simp; norm_num
    · simp; field_simp
  rw [dpacField_on_traj hε₀ hε₁ hM₁ ht]
  exact hasDerivWithinAt_piecewise_exp (fun _ h ↦ dpacDoubleWellTraj_apply_le h)
    (fun _ h ↦ dpacDoubleWellTraj_apply_gt h) hswitch hvel t ht

/-- `dpacDoubleWellTraj ε M₁` is continuous on `[0, ∞)`. -/
theorem continuousOn_dpacDoubleWellTraj {ε M₁ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 10) (hM₁ : 0 < M₁) :
    ContinuousOn (dpacDoubleWellTraj ε M₁) (Set.Ici 0) := fun t ht ↦
  (hasDerivWithinAt_dpacDoubleWellTraj hε₀ hε₁ hM₁ t ht).continuousWithinAt

/-- Mass conservation along `dpacDoubleWellTraj` via `wMean_eq_of_discreteGradFlow`. -/
theorem sum_dpacDoubleWellTraj {ε M₁ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 10) (hM₁ : 0 < M₁)
    {t : ℝ} (ht : 0 ≤ t) : wMean uniformFourWeights (dpacDoubleWellTraj ε M₁ t) = 0.15 ∧
      ∑ i : Fin 4, dpacDoubleWellTraj ε M₁ t i = 0.6 := by
  have hm := wMean_eq_of_discreteGradFlow
    (IsMassConservingOperator.massProj uniformFourWeights_pos uniformFourWeights_sum)
    ordConnected_Ici
    (by simpa only [dpacField_def] using hasDerivWithinAt_dpacDoubleWellTraj hε₀ hε₁ hM₁)
    (Set.mem_Ici.mpr le_rfl) ht
  rw [dpacDoubleWellTraj_zero hε₁ hM₁, wMean_doubleWellInit] at hm; exact sum_four_eq_of_wMean hm

/-- Energy dissipation along `dpacDoubleWellTraj` via `antitoneOn_comp_discreteGradFlow`. -/
theorem antitoneOn_linDoubleWellEnergy_dpacDoubleWellTraj {ε M₁ : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1 / 10) (hM₁ : 0 < M₁) :
    AntitoneOn (linDoubleWellEnergy ε ∘ dpacDoubleWellTraj ε M₁) (Set.Ici 0) :=
  antitoneOn_comp_discreteGradFlow uniformFourWeights_pos
    (IsMassConservingOperator.massProj uniformFourWeights_pos uniformFourWeights_sum) hM₁.le
    ordConnected_Ici
    (by simpa only [dpacField_def] using hasDerivWithinAt_dpacDoubleWellTraj hε₀ hε₁ hM₁)
    fun _ _ ↦ (contDiff_one_linDoubleWellEnergy hε₀ (by linarith)).differentiable one_ne_zero _

/-- Asymptotic convergence: `dpacDoubleWellTraj ε M₁ t → doubleWellEq1 ε` as `t → ∞`. -/
theorem tendsto_dpacDoubleWellTraj {ε M₁ : ℝ} (hε₀ : 0 < ε) (hM₁ : 0 < M₁) :
    Tendsto (dpacDoubleWellTraj ε M₁) atTop (𝓝 (doubleWellEq1 ε)) :=
  tendsto_piecewise_exp (by positivity) fun _ h ↦ dpacDoubleWellTraj_apply_gt h

private theorem eq_traj_of_phase2_box_system {t₁ ε r α₀ α₁ α₃ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} {init : EuclideanSpace ℝ (Fin 4)}
    (h2 : ∀ t ∈ Set.Ici t₁, HasDerivWithinAt (fun s ↦ u s 2 + 1 + ε)
      ((-r) * (u t 2 + 1 + ε)) (Set.Ici t₁) t)
    (h0 : ∀ t ∈ Set.Ici t₁, HasDerivWithinAt (fun s ↦ u s 0 + α₀ * u s 2) 0 (Set.Ici t₁) t)
    (h1 : ∀ t ∈ Set.Ici t₁, HasDerivWithinAt (fun s ↦ u s 1 + α₁ * u s 2) 0 (Set.Ici t₁) t)
    (h3 : ∀ t ∈ Set.Ici t₁, HasDerivWithinAt (fun s ↦ u s 3 + α₃ * u s 2) 0 (Set.Ici t₁) t)
    (hinit : u t₁ = init) (h2i : init 2 + 1 + ε = 2 * ε) :
    ∀ t ∈ Set.Ici t₁, u t 2 = -1 - ε + 2 * ε * Real.exp (-r * (t - t₁)) ∧
      u t 0 = init 0 + α₀ * (init 2 - u t 2) ∧ u t 1 = init 1 + α₁ * (init 2 - u t 2) ∧
      u t 3 = init 3 + α₃ * (init 2 - u t 2) := fun t ht ↦ by
  have s2 := eq_exp_mul_on_Ici h2 t ht; have s0 := eq_const_on_Ici_of_hasDerivWithinAt_zero h0 t ht
  have s1 := eq_const_on_Ici_of_hasDerivWithinAt_zero h1 t ht
  have s3 := eq_const_on_Ici_of_hasDerivWithinAt_zero h3 t ht
  rw [hinit] at s2 s0 s1 s3; rw [h2i] at s2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Uniqueness characterization on `[t₁, ∞)` via
`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` for D-PAC. -/
theorem eq_dpacDoubleWellTraj_on_Ici_switchTime {ε M₁ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 10)
    (hM₁ : 0 < M₁) {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu_reg : ∀ t ∈ Set.Ici (dpacSwitchTime ε M₁),
      ε ≤ u t 0 ∧ u t 0 ≤ 1 - ε ∧ ε ≤ u t 1 ∧ u t 1 ≤ 1 - ε ∧
      -1 - ε ≤ u t 2 ∧ u t 2 ≤ -1 + ε ∧ ε ≤ u t 3 ∧ u t 3 ≤ 1 - ε)
    (hu_ode : ∀ t ∈ Set.Ici (dpacSwitchTime ε M₁),
      HasDerivWithinAt u (dpacField uniformFourWeights M₁ (linDoubleWellEnergy ε) (u t))
        (Set.Ici (dpacSwitchTime ε M₁)) t)
    (hu_init : u (dpacSwitchTime ε M₁) = dpacDoubleWellTraj ε M₁ (dpacSwitchTime ε M₁)) :
    ∀ t ∈ Set.Ici (dpacSwitchTime ε M₁), u t = dpacDoubleWellTraj ε M₁ t := by
  have hε₂ : ε < 1 / 2 := by linarith
  set t₁ := dpacSwitchTime ε M₁
  have hcomp : ∀ t ∈ Set.Ici t₁, ∀ i : Fin 4, HasDerivWithinAt (fun s ↦ u s i)
      ((dpacField uniformFourWeights M₁ (linDoubleWellEnergy ε) (u t)) i) (Set.Ici t₁) t :=
    fun t ht i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hu_ode t ht)
  have hcombo : ∀ t ∈ Set.Ici t₁, ∀ k ∈ ({0, 1, 3} : Finset (Fin 4)),
      HasDerivWithinAt (fun s ↦ u s k + (1 / 3 : ℝ) * u s 2) 0 (Set.Ici t₁) t := by
    intro t ht k hk; have hf := dpacField_of_phase2_box hε₀ hε₂ (M₁ := M₁) (hu_reg t ht)
    refine ((hcomp t ht k).fun_add ((hcomp t ht 2).const_mul (1 / 3 : ℝ))).congr_deriv ?_
    rw [hf]; rcases Finset.mem_insert.mp hk with rfl | hk
    · simp; field_simp; ring
    · rcases Finset.mem_insert.mp hk with rfl | hk <;>
        [skip; rw [Finset.mem_singleton.mp hk]] <;> (simp; field_simp; ring)
  have h2d : ∀ t ∈ Set.Ici t₁, HasDerivWithinAt (fun s ↦ u s 2 + 1 + ε)
      ((-((3 * M₁) / ε)) * (u t 2 + 1 + ε)) (Set.Ici t₁) t := fun t ht ↦
    (((hcomp t ht 2).add_const 1).add_const ε).congr_deriv
      (by rw [dpacField_of_phase2_box hε₀ hε₂ (M₁ := M₁) (hu_reg t ht)]; simp; field_simp; ring)
  have hu2_i : (doubleWellInit + t₁ • dpacVel M₁) 2 + 1 + ε = 2 * ε := by
    simp [t₁, dpacSwitchTime_def]; field_simp; ring
  intro t ht
  obtain ⟨h2t, h0t, h1t, h3t⟩ := eq_traj_of_phase2_box_system h2d
    (fun s hs ↦ hcombo s hs 0 (by simp)) (fun s hs ↦ hcombo s hs 1 (by simp))
    (fun s hs ↦ hcombo s hs 3 (by simp))
    (hu_init.trans (dpacDoubleWellTraj_apply_le le_rfl)) hu2_i t ht
  rcases eq_or_lt_of_le ht with rfl | hgt
  · exact hu_init
  · rw [dpacDoubleWellTraj_apply_gt hgt]; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp [h0t, h2t, t₁, dpacSwitchTime_def]; field_simp; ring
    · simp [h1t, h2t, t₁, dpacSwitchTime_def]; field_simp; ring
    · simp [h2t]; ring
    · simp [h3t, h2t, t₁, dpacSwitchTime_def]; field_simp; ring

/-- Switching time `t₁ = (0.2 - ε) / (16 * M₂)` along the 4-point D-CH flow. -/
def dchSwitchTime (ε M₂ : ℝ) : ℝ := (0.2 - ε) / (16 * M₂)
theorem dchSwitchTime_def (ε M₂ : ℝ) : dchSwitchTime ε M₂ = (0.2 - ε) / (16 * M₂) := by rfl
private abbrev dchVel (M₂ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 8 * M₂, -16 * M₂, 8 * M₂]
private abbrev dchCoeff (ε : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, -ε, 2 * ε, -ε]

/-- Exact analytical solution of the 4-point D-CH gradient flow (for both `neumannFourDiffOp` and
`periodicFourDiffOp`) starting from `doubleWellInit`. -/
def dchDoubleWellTraj (ε M₂ t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if t ≤ (0.2 - ε) / (16 * M₂) then
    WithLp.toLp 2 ![0.5, 0.1 + 8 * M₂ * t, -0.8 - 16 * M₂ * t, 0.8 + 8 * M₂ * t]
  else
    let e : ℝ := Real.exp (-((8 * M₂) / ε) * (t - (0.2 - ε) / (16 * M₂)))
    WithLp.toLp 2 ![0.5, 0.2 + ε / 2 - ε * e, -1 - ε + 2 * ε * e, 0.9 + ε / 2 - ε * e]

private theorem dchDoubleWellTraj_apply_le {ε M₂ t : ℝ} (ht : t ≤ dchSwitchTime ε M₂) :
    dchDoubleWellTraj ε M₂ t = doubleWellInit + t • dchVel M₂ := by
  rw [dchDoubleWellTraj, ite_eq_left (by simpa [dchSwitchTime_def] using ht)]
  ext i; fin_cases i <;> simp <;> ring

private theorem dchDoubleWellTraj_apply_gt {ε M₂ t : ℝ} (ht : dchSwitchTime ε M₂ < t) :
    dchDoubleWellTraj ε M₂ t =
      doubleWellEq2 ε + Real.exp (-((8 * M₂) / ε) * (t - dchSwitchTime ε M₂)) • dchCoeff ε := by
  rw [dchDoubleWellTraj, ite_eq_right (by simpa [dchSwitchTime_def] using not_le.mpr ht)]
  ext i; fin_cases i <;> simp [dchSwitchTime_def] <;> ring

/-- At `t = 0`, `dchDoubleWellTraj ε M₂ 0 = doubleWellInit` when `ε ≤ 1 / 15` and `0 < M₂`. -/
theorem dchDoubleWellTraj_zero {ε M₂ : ℝ} (hε₁ : ε ≤ 1 / 15) (hM₂ : 0 < M₂) :
    dchDoubleWellTraj ε M₂ 0 = doubleWellInit := by
  have ht1 : 0 ≤ dchSwitchTime ε M₂ := by
    rw [dchSwitchTime_def]; exact div_nonneg (by linarith) (by positivity)
  rw [dchDoubleWellTraj_apply_le ht1, zero_smul, add_zero]

private theorem neumann_eq_periodic_on_special (a : ℝ) :
    neumannFourDiffOp (WithLp.toLp 2 ![-4, -4, a, -4]) =
      WithLp.toLp 2 ![0, -4 - a, 8 + 2 * a, -4 - a] ∧
    periodicFourDiffOp (WithLp.toLp 2 ![-4, -4, a, -4]) =
      WithLp.toLp 2 ![0, -4 - a, 8 + 2 * a, -4 - a] := ⟨by
  ext i; change (Matrix.neumannLaplacian1D 4 *ᵥ ![-4, -4, a, -4]) i = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [Matrix.neumannLaplacian1D_apply] <;> ring,
  by
  ext i; change periodicFourDiffOp (WithLp.toLp 2 ![-4, -4, a, -4]) i = _
  rw [periodicFourDiffOp_apply]; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp <;> ring⟩

private theorem dchField_both_of_phase2_box {ε M₂ : ℝ} (hε₀ : 0 < ε) (hε₂ : ε < 1 / 2)
    {u : EuclideanSpace ℝ (Fin 4)} (hreg : ε ≤ u 0 ∧ u 0 ≤ 1 - ε ∧ ε ≤ u 1 ∧ u 1 ≤ 1 - ε ∧
      -1 - ε ≤ u 2 ∧ u 2 ≤ -1 + ε ∧ ε ≤ u 3 ∧ u 3 ≤ 1 - ε) :
    dchField uniformFourWeights neumannFourDiffOp M₂ (linDoubleWellEnergy ε) u =
        ((u 2 + 1 + ε) / (2 * ε)) • dchVel M₂ ∧
      dchField uniformFourWeights periodicFourDiffOp M₂ (linDoubleWellEnergy ε) u =
        ((u 2 + 1 + ε) / (2 * ε)) • dchVel M₂ := by
  obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h3l, h3r⟩ := hreg
  have hgrad : wGrad uniformFourWeights (linDoubleWellEnergy ε) u =
      WithLp.toLp 2 ![-4, -4, 4 * ((u 2 + 1) / ε), -4] := by
    ext i; rw [wGrad_linDoubleWellEnergy_apply hε₀ hε₂, uniformFourWeights_apply]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ h0l h0r]; norm_num
    · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ h1l h1r]; norm_num
    · rw [linDoubleWellDeriv_piece_two hε₀ hε₂ h2l h2r]; simp; ring
    · rw [linDoubleWellDeriv_piece_five hε₀ hε₂ h3l h3r]; norm_num
  obtain ⟨hN, hP⟩ := neumann_eq_periodic_on_special (4 * ((u 2 + 1) / ε))
  have halg : ∀ T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
      T (WithLp.toLp 2 ![-4, -4, 4 * ((u 2 + 1) / ε), -4]) =
        WithLp.toLp 2 ![0, -4 - 4 * ((u 2 + 1) / ε),
          8 + 2 * (4 * ((u 2 + 1) / ε)), -4 - 4 * ((u 2 + 1) / ε)] →
      -M₂ • T (WithLp.toLp 2 ![-4, -4, 4 * ((u 2 + 1) / ε), -4]) =
        ((u 2 + 1 + ε) / (2 * ε)) • dchVel M₂ := fun T hT ↦ by
    rw [hT]; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      [simp; (simp; field_simp; ring); (simp; field_simp; ring); (simp; field_simp; ring)]
  exact ⟨by rw [dchField_apply, hgrad]; exact halg _ hN,
    by rw [dchField_apply, hgrad]; exact halg _ hP⟩

private theorem dchField_both_on_traj {ε M₂ t : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 15)
    (hM₂ : 0 < M₂) (ht0 : 0 ≤ t) :
    let v := if t ≤ dchSwitchTime ε M₂ then dchVel M₂
      else Real.exp (-((8 * M₂) / ε) * (t - dchSwitchTime ε M₂)) • dchVel M₂
    dchField uniformFourWeights neumannFourDiffOp M₂ (linDoubleWellEnergy ε)
        (dchDoubleWellTraj ε M₂ t) = v ∧
      dchField uniformFourWeights periodicFourDiffOp M₂ (linDoubleWellEnergy ε)
        (dchDoubleWellTraj ε M₂ t) = v := by
  have hε₂ : ε < 1 / 2 := by linarith
  by_cases ht1 : t ≤ dchSwitchTime ε M₂
  · rw [ite_eq_left ht1, dchDoubleWellTraj_apply_le ht1]
    have h16 : 16 * M₂ * t ≤ 0.2 - ε := by
      rw [dchSwitchTime_def, le_div_iff₀ (by positivity)] at ht1; linarith
    have hpos : 0 ≤ 8 * M₂ * t := by positivity
    have hgrad := wGrad_phase1_eq hε₀ hε₂ (u := doubleWellInit + t • dchVel M₂)
      ⟨by simp; linarith, by simp; linarith⟩ ⟨by simp; linarith, by simp; linarith⟩
      ⟨by simp; linarith, by simp; linarith⟩ ⟨by simp; linarith, by simp; linarith⟩
    obtain ⟨hN, hP⟩ := neumann_eq_periodic_on_special 4
    have hm : ∀ T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
        T (WithLp.toLp 2 ![-4, -4, 4, -4]) =
          WithLp.toLp 2 ![0, -4 - 4, 8 + 2 * 4, -4 - 4] →
        -M₂ • T (WithLp.toLp 2 ![-4, -4, 4, -4]) = dchVel M₂ := fun T hT ↦ by
      rw [hT]; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        [simp; (simp; ring); (simp; ring); (simp; ring)]
    exact ⟨by rw [dchField_apply, hgrad]; exact hm _ hN,
      by rw [dchField_apply, hgrad]; exact hm _ hP⟩
  · push Not at ht1; rw [ite_eq_right (not_le.mpr ht1), dchDoubleWellTraj_apply_gt ht1]
    set e : ℝ := Real.exp (-((8 * M₂) / ε) * (t - dchSwitchTime ε M₂))
    have he_pos : 0 < e := Real.exp_pos _
    have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr ht1.le))
    have hbox := dchField_both_of_phase2_box hε₀ hε₂ (M₂ := M₂)
      (u := doubleWellEq2 ε + e • dchCoeff ε)
      ⟨by simp; linarith, by simp; linarith, by simp; nlinarith, by simp; nlinarith,
       by simp; nlinarith, by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
    have hsc : ((doubleWellEq2 ε + e • dchCoeff ε) 2 + 1 + ε) / (2 * ε) = e := by
      simp; field_simp; ring
    rwa [hsc] at hbox

private theorem hasDerivWithinAt_dchDoubleWellTraj_both {ε M₂ : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1 / 15) (hM₂ : 0 < M₂) : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (dchDoubleWellTraj ε M₂)
        (dchField uniformFourWeights neumannFourDiffOp M₂ (linDoubleWellEnergy ε)
          (dchDoubleWellTraj ε M₂ t)) (Set.Ici 0) t ∧
      HasDerivWithinAt (dchDoubleWellTraj ε M₂)
        (dchField uniformFourWeights periodicFourDiffOp M₂ (linDoubleWellEnergy ε)
          (dchDoubleWellTraj ε M₂ t)) (Set.Ici 0) t := fun t ht ↦ by
  have hswitch : doubleWellInit + dchSwitchTime ε M₂ • dchVel M₂ =
      doubleWellEq2 ε + dchCoeff ε := by
    ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      [simp; (simp [dchSwitchTime_def]; field_simp; ring);
       (simp [dchSwitchTime_def]; field_simp; ring); (simp [dchSwitchTime_def]; field_simp; ring)]
  have hvel : (-((8 * M₂) / ε)) • dchCoeff ε = dchVel M₂ := by
    ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      [simp; (simp; field_simp); (simp; field_simp; norm_num); (simp; field_simp)]
  have hd := hasDerivWithinAt_piecewise_exp (fun _ h ↦ dchDoubleWellTraj_apply_le h)
    (fun _ h ↦ dchDoubleWellTraj_apply_gt h) hswitch hvel t ht
  obtain ⟨hN, hP⟩ := dchField_both_on_traj hε₀ hε₁ hM₂ ht; exact ⟨by rwa [hN], by rwa [hP]⟩

/-- Exact ODE verification for `neumannFourDiffOp` on `[0, ∞)`. -/
theorem hasDerivWithinAt_dchDoubleWellTraj_neumann {ε M₂ : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1 / 15) (hM₂ : 0 < M₂) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (dchDoubleWellTraj ε M₂)
      (dchField uniformFourWeights neumannFourDiffOp M₂ (linDoubleWellEnergy ε)
        (dchDoubleWellTraj ε M₂ t)) (Set.Ici 0) t :=
  fun t ht ↦ (hasDerivWithinAt_dchDoubleWellTraj_both hε₀ hε₁ hM₂ t ht).1

/-- Exact ODE verification for `periodicFourDiffOp` on `[0, ∞)`. -/
theorem hasDerivWithinAt_dchDoubleWellTraj_periodic {ε M₂ : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1 / 15) (hM₂ : 0 < M₂) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (dchDoubleWellTraj ε M₂)
      (dchField uniformFourWeights periodicFourDiffOp M₂ (linDoubleWellEnergy ε)
        (dchDoubleWellTraj ε M₂ t)) (Set.Ici 0) t :=
  fun t ht ↦ (hasDerivWithinAt_dchDoubleWellTraj_both hε₀ hε₁ hM₂ t ht).2

/-- `dchDoubleWellTraj ε M₂` is continuous on `[0, ∞)`. -/
theorem continuousOn_dchDoubleWellTraj {ε M₂ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 15) (hM₂ : 0 < M₂) :
    ContinuousOn (dchDoubleWellTraj ε M₂) (Set.Ici 0) := fun t ht ↦
  (hasDerivWithinAt_dchDoubleWellTraj_neumann hε₀ hε₁ hM₂ t ht).continuousWithinAt

/-- Mass conservation along `dchDoubleWellTraj` via `wMean_eq_of_discreteGradFlow`. -/
theorem sum_dchDoubleWellTraj {ε M₂ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 15) (hM₂ : 0 < M₂)
    {t : ℝ} (ht : 0 ≤ t) : wMean uniformFourWeights (dchDoubleWellTraj ε M₂ t) = 0.15 ∧
      ∑ i : Fin 4, dchDoubleWellTraj ε M₂ t i = 0.6 := by
  have hm := wMean_eq_of_discreteGradFlow isMassConservingOperator_neumannFourDiffOp
    ordConnected_Ici
    (by simpa only [dchField_def] using hasDerivWithinAt_dchDoubleWellTraj_neumann hε₀ hε₁ hM₂)
    (Set.mem_Ici.mpr le_rfl) ht
  rw [dchDoubleWellTraj_zero hε₁ hM₂, wMean_doubleWellInit] at hm; exact sum_four_eq_of_wMean hm

/-- Energy dissipation along `dchDoubleWellTraj` via `antitoneOn_comp_discreteGradFlow`. -/
theorem antitoneOn_linDoubleWellEnergy_dchDoubleWellTraj {ε M₂ : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1 / 15) (hM₂ : 0 < M₂) :
    AntitoneOn (linDoubleWellEnergy ε ∘ dchDoubleWellTraj ε M₂) (Set.Ici 0) :=
  antitoneOn_comp_discreteGradFlow uniformFourWeights_pos
    isMassConservingOperator_neumannFourDiffOp hM₂.le ordConnected_Ici
    (by simpa only [dchField_def] using hasDerivWithinAt_dchDoubleWellTraj_neumann hε₀ hε₁ hM₂)
    fun _ _ ↦ (contDiff_one_linDoubleWellEnergy hε₀ (by linarith)).differentiable one_ne_zero _

/-- Asymptotic convergence: `dchDoubleWellTraj ε M₂ t → doubleWellEq2 ε` as `t → ∞`. -/
theorem tendsto_dchDoubleWellTraj {ε M₂ : ℝ} (hε₀ : 0 < ε) (hM₂ : 0 < M₂) :
    Tendsto (dchDoubleWellTraj ε M₂) atTop (𝓝 (doubleWellEq2 ε)) :=
  tendsto_piecewise_exp (by positivity) fun _ h ↦ dchDoubleWellTraj_apply_gt h

/-- Uniqueness characterization on `[t₁, ∞)` via
`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` for Neumann D-CH. -/
theorem eq_dchDoubleWellTraj_on_Ici_switchTime {ε M₂ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 15)
    (hM₂ : 0 < M₂) {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu_reg : ∀ t ∈ Set.Ici (dchSwitchTime ε M₂),
      ε ≤ u t 0 ∧ u t 0 ≤ 1 - ε ∧ ε ≤ u t 1 ∧ u t 1 ≤ 1 - ε ∧
      -1 - ε ≤ u t 2 ∧ u t 2 ≤ -1 + ε ∧ ε ≤ u t 3 ∧ u t 3 ≤ 1 - ε)
    (hu_ode : ∀ t ∈ Set.Ici (dchSwitchTime ε M₂),
      HasDerivWithinAt u
        (dchField uniformFourWeights neumannFourDiffOp M₂ (linDoubleWellEnergy ε) (u t))
        (Set.Ici (dchSwitchTime ε M₂)) t)
    (hu_init : u (dchSwitchTime ε M₂) = dchDoubleWellTraj ε M₂ (dchSwitchTime ε M₂)) :
    ∀ t ∈ Set.Ici (dchSwitchTime ε M₂), u t = dchDoubleWellTraj ε M₂ t := by
  have hε₂ : ε < 1 / 2 := by linarith
  set t₁ := dchSwitchTime ε M₂
  have hcomp : ∀ t ∈ Set.Ici t₁, ∀ i : Fin 4, HasDerivWithinAt (fun s ↦ u s i)
      ((dchField uniformFourWeights neumannFourDiffOp M₂ (linDoubleWellEnergy ε) (u t)) i)
      (Set.Ici t₁) t :=
    fun t ht i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hu_ode t ht)
  have h0d : ∀ t ∈ Set.Ici t₁, HasDerivWithinAt (fun s ↦ u s 0 + 0 * u s 2) 0 (Set.Ici t₁) t :=
    fun t ht ↦ by simpa using (hcomp t ht 0).congr_deriv (by
      rw [(dchField_both_of_phase2_box hε₀ hε₂ (M₂ := M₂) (hu_reg t ht)).1]; simp)
  have hcombo : ∀ t ∈ Set.Ici t₁, ∀ k ∈ ({1, 3} : Finset (Fin 4)),
      HasDerivWithinAt (fun s ↦ u s k + (1 / 2 : ℝ) * u s 2) 0 (Set.Ici t₁) t := by
    intro t ht k hk; obtain ⟨hf, _⟩ := dchField_both_of_phase2_box hε₀ hε₂ (M₂ := M₂) (hu_reg t ht)
    refine ((hcomp t ht k).fun_add ((hcomp t ht 2).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    rw [hf]; rcases Finset.mem_insert.mp hk with rfl | hk
    · simp; field_simp; ring
    · rw [Finset.mem_singleton.mp hk]; simp; field_simp; ring
  have h2d : ∀ t ∈ Set.Ici t₁, HasDerivWithinAt (fun s ↦ u s 2 + 1 + ε)
      ((-((8 * M₂) / ε)) * (u t 2 + 1 + ε)) (Set.Ici t₁) t := fun t ht ↦
    (((hcomp t ht 2).add_const 1).add_const ε).congr_deriv
      (by rw [(dchField_both_of_phase2_box hε₀ hε₂ (M₂ := M₂) (hu_reg t ht)).1]
          simp; field_simp; ring)
  have hu2_i : (doubleWellInit + t₁ • dchVel M₂) 2 + 1 + ε = 2 * ε := by
    simp [t₁, dchSwitchTime_def]; field_simp; ring
  intro t ht
  obtain ⟨h2t, h0t, h1t, h3t⟩ := eq_traj_of_phase2_box_system h2d h0d
    (fun s hs ↦ hcombo s hs 1 (by simp)) (fun s hs ↦ hcombo s hs 3 (by simp))
    (hu_init.trans (dchDoubleWellTraj_apply_le le_rfl)) hu2_i t ht
  rcases eq_or_lt_of_le ht with rfl | hgt
  · exact hu_init
  · rw [dchDoubleWellTraj_apply_gt hgt]; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simpa using h0t
    · simp [h1t, h2t, t₁, dchSwitchTime_def]; field_simp; ring
    · simp [h2t]; ring
    · simp [h3t, h2t, t₁, dchSwitchTime_def]; field_simp; ring

/-- Complete Section 2 divergence theorem at `ε = 1 / 1000` for any `M₁, M₂ > 0`. -/
theorem doubleWell_dpac_vs_dch_divergence {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    dpacDoubleWellTraj (1 / 1000) M₁ 0 = doubleWellInit ∧
      dchDoubleWellTraj (1 / 1000) M₂ 0 = doubleWellInit ∧
      AntitoneOn (linDoubleWellEnergy (1 / 1000) ∘ dpacDoubleWellTraj (1 / 1000) M₁) (Set.Ici 0) ∧
      AntitoneOn (linDoubleWellEnergy (1 / 1000) ∘ dchDoubleWellTraj (1 / 1000) M₂) (Set.Ici 0) ∧
      Tendsto (dpacDoubleWellTraj (1 / 1000) M₁) atTop (𝓝 (doubleWellEq1 (1 / 1000))) ∧
      Tendsto (dchDoubleWellTraj (1 / 1000) M₂) atTop (𝓝 (doubleWellEq2 (1 / 1000))) ∧
      doubleWellEq1 (1 / 1000) ≠ doubleWellEq2 (1 / 1000) :=
  ⟨dpacDoubleWellTraj_zero (by norm_num) hM₁, dchDoubleWellTraj_zero (by norm_num) hM₂,
   antitoneOn_linDoubleWellEnergy_dpacDoubleWellTraj (by norm_num) (by norm_num) hM₁,
   antitoneOn_linDoubleWellEnergy_dchDoubleWellTraj (by norm_num) (by norm_num) hM₂,
   tendsto_dpacDoubleWellTraj (by norm_num) hM₁, tendsto_dchDoubleWellTraj (by norm_num) hM₂,
   doubleWellEq1_ne_doubleWellEq2 (by norm_num)⟩

end ExactTrajectories

/-! ### 5. Concrete `Fin 3` Multiplier Factor Witness -/

section MultiplierWitness

/-- Concrete `Fin 3` witness for the unnormalized Lagrangian flow: on `finThreeWeights` and
`finThreeDiffOp`, there exist a smooth quadratic functional `F`, an `aInner`-orthonormal `2`-frame
`v`, velocities `dotv`, and multipliers `xi` satisfying the hypotheses of
`lagrangeMultipliers_of_unnormalized_eq` such that `xi 1 0 = 4 * c` (`≠ 2 * c`) where
`c = aInner ... (aHessian ... F 0 (massProj ... (v 1))) (v 0) > 0`. -/
theorem finThree_unnormalized_multiplier_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 3) → ℝ) (v dotv : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (xi : Fin 2 → Fin 2 → ℝ),
      ContDiffAt ℝ 2 F 0 ∧
      (∀ m, v m ∈ zeroMeanSubspace finThreeWeights) ∧
      (∀ m l, aInner finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp (v m) (v l) = if m = l then 1 else 0) ∧
      (∀ m, dotv m =
        -rayleighLagrangianGrad finThreeWeights finThreeDiffOp F 0 v m (xi m) (v m)) ∧
      (∀ m, aInner finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp (dotv m) (v m) = 0) ∧
      (∀ m l, l < m →
        aInner finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
          isMassConservingOperator_finThreeDiffOp (dotv m) (v l) +
        aInner finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
          isMassConservingOperator_finThreeDiffOp (v m) (dotv l) = 0) ∧
      xi 1 0 = 4 * aInner finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp
        (aHessian finThreeWeights finThreeDiffOp F 0 (massProj finThreeWeights (v 1))) (v 0) ∧
      xi 1 0 ≠ 2 * aInner finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp
        (aHessian finThreeWeights finThreeDiffOp F 0 (massProj finThreeWeights (v 1))) (v 0) := by
  let w := finThreeWeights; let A := finThreeDiffOp
  let hw₁ := finThreeWeights_pos; let hw₂ := finThreeWeights_sum
  let hA := isMassConservingOperator_finThreeDiffOp
  obtain ⟨v, _, hv_mem, hv_orth, _⟩ := exists_finThree_eigenvectors_witness
  let L0 := innerSL ℝ (v 0); let L1 := innerSL ℝ (v 1)
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ L0 u * L1 u
  have hF : ContDiffAt ℝ 2 F 0 := (((L0.contDiff).mul (L1.contDiff)).of_le le_top).contDiffAt
  have hsnd : HasFDerivAt (fderiv ℝ F) (L1.smulRight L0 + L0.smulRight L1) 0 := by
    have hF_der : fderiv ℝ F = fun x ↦ L1 x • L0 + L0 x • L1 := funext fun x ↦
      (by simpa [mul_comm, add_comm] using L0.hasFDerivAt.fun_mul L1.hasFDerivAt :
        HasFDerivAt F (L1 x • L0 + L0 x • L1) x).fderiv
    rw [hF_der]; exact (L1.hasFDerivAt.smul_const L0).add (L0.hasFDerivAt.smul_const L1)
  let c := aInner w A hw₁ hw₂ hA (aHessian w A F 0 (massProj w (v 1))) (v 0)
  have hc_pos : 0 < c := by
    have hc_eq : c = ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 + ⟪v 0, v 1⟫_ℝ ^ 2 := by
      change aInner w A hw₁ hw₂ hA (aHessian w A F 0 (massProj w (v 1))) (v 0) = _
      rw [massProj_apply_of_mem_zeroMeanSubspace (hv_mem 1),
        aInner_aHessian_eq_sndFDeriv hw₁ hw₂ hA F 0 (v 1) (hv_mem 0), hsnd.fderiv]
      simp [L0, L1, real_inner_comm (v 1) (v 0)]; ring
    have hv_ne : ∀ i : Fin 2, v i ≠ 0 := fun i h ↦ by have := hv_orth i i; simp [h] at this
    rw [hc_eq]; linarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (hv_ne 0)))
      (sq_pos_of_pos (norm_pos_iff.mpr (hv_ne 1))), sq_nonneg ⟪v 0, v 1⟫_ℝ]
  let xi : Fin 2 → Fin 2 → ℝ := fun m r ↦
    if m = r then aInner w A hw₁ hw₂ hA (aHessian w A F 0 (massProj w (v m))) (v m)
    else if m = 1 ∧ r = 0 then 4 * c else 0
  let dotv : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun m ↦
    -rayleighLagrangianGrad w A F 0 v m (xi m) (v m)
  have hdiag : ∀ m : Fin 2, aInner w A hw₁ hw₂ hA (dotv m) (v m) = 0 := fun m ↦ by
    dsimp [dotv]; rw [← neg_one_smul ℝ (rayleighLagrangianGrad w A F 0 v m (xi m) (v m)),
      aInner_smul_left, rayleighLagrangianGrad_def, aInner_sub_left, aInner_sub_left,
      aInner_smul_left, aInner_smul_left, hv_orth m m, ite_eq_left rfl]
    rcases fin2_cases m with rfl | rfl
    · rw [show Finset.Iio (0 : Fin 2) = ∅ from by decide, Finset.sum_empty, aInner_zero_left]
      dsimp [xi]; simp
    · rw [show Finset.Iio (1 : Fin 2) = {0} from by decide, Finset.sum_singleton,
        aInner_smul_left, hv_orth 0 1]; dsimp [xi]; simp
  have hoff : ∀ m l : Fin 2, l < m →
      aInner w A hw₁ hw₂ hA (dotv m) (v l) + aInner w A hw₁ hw₂ hA (v m) (dotv l) = 0 := by
    intro m l hlm; rcases fin2_cases m with rfl | rfl <;> rcases fin2_cases l with rfl | rfl
    · exact absurd hlm (by decide)
    · exact absurd hlm (by decide)
    · dsimp [dotv]; rw [← neg_one_smul ℝ (rayleighLagrangianGrad w A F 0 v 1 (xi 1) (v 1)),
        ← neg_one_smul ℝ (rayleighLagrangianGrad w A F 0 v 0 (xi 0) (v 0)),
        aInner_smul_left, aInner_comm w A hw₁ hw₂ hA (v 1), aInner_smul_left,
        rayleighLagrangianGrad_def, rayleighLagrangianGrad_def,
        show Finset.Iio (1 : Fin 2) = {0} from by decide,
        show Finset.Iio (0 : Fin 2) = ∅ from by decide,
        Finset.sum_singleton, Finset.sum_empty, aInner_sub_left, aInner_sub_left, aInner_sub_left,
        aInner_sub_left, aInner_smul_left, aInner_smul_left, aInner_smul_left, aInner_smul_left,
        aInner_smul_left, aInner_zero_left, hv_orth 1 0, hv_orth 0 1, hv_orth 0 0]
      have hsymm : aInner w A hw₁ hw₂ hA (aHessian w A F 0 (massProj w (v 0))) (v 1) = c := by
        change aInner w A hw₁ hw₂ hA (aHessian w A F 0 (massProj w (v 0))) (v 1) =
          aInner w A hw₁ hw₂ hA (aHessian w A F 0 (massProj w (v 1))) (v 0)
        rw [massProj_apply_of_mem_zeroMeanSubspace (hv_mem 0),
          massProj_apply_of_mem_zeroMeanSubspace (hv_mem 1),
          aInner_aHessian_symm hw₁ hw₂ hA hF (hv_mem 0) (hv_mem 1), aInner_comm]
      have hc0 : aInner w A hw₁ hw₂ hA (aHessian w A F 0 (massProj w (v 1))) (v 0) = c := rfl
      have hxi10 : xi 1 0 = 4 * c := by simp [xi]
      rw [hc0, hsymm, hxi10, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_left rfl]; ring
    · exact absurd hlm (by decide)
  have hres := lagrangeMultipliers_of_unnormalized_eq (u := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)))
    hw₁ hw₂ hA 0 hF v hv_mem hv_orth dotv xi (fun _ ↦ rfl) hdiag hoff
  have h10 := (hres 1).2.1 0 (by decide)
  refine ⟨F, v, dotv, xi, hF, hv_mem, hv_orth, fun _ ↦ rfl, hdiag, hoff, h10, ?_⟩
  rw [h10]; change 4 * c ≠ 2 * c; linarith
end MultiplierWitness
end Papers.arxiv_2607_12715
