module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Two-Level Transport Method with Solution Decomposition in Macro and Micro
   Components", arXiv:2607.01346v2, https://arxiv.org/abs/2607.01346. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_01346.Algorithm
public import Papers.arxiv_2607_01346.Discretization
public import Papers.arxiv_2607_01346.Iteration

import Papers.arxiv_2607_01346.Continuous
import Papers.arxiv_2607_01346.LOQDStability
import PaperLib.Probability.MonteCarlo.LpError
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Test Problem, FOM, and Derived Convergence / MSE Analysis

Formalizes Section 5 (Numerical Results) of Shaw and Anistratov (*Hybrid Two-Level Transport
Method with Solution Decomposition in Macro and Micro Components*, `arXiv:2607.01346v2`):

1. **Three-region heterogeneous slab test problem** (`testProblemMesh`, `testProblemSigmaT`,
   `testProblemSigmaS`, `testProblemQ`, `barrierOpticalThickness_testProblem`,
   `slabOpticalThickness_testProblem`, `testProblemUniformMesh`,
   `maxCellWidth_testProblemUniformMesh`, `testProblemZone`, `testProblem_existsUnique_loqd`).
2. **Error metrics and Figure of Merit** (`l2RelError`, `figureOfMerit`,
   `l2RelVariance_inv_nat_scaling`, `figureOfMerit_scaling_invariance`,
   `figureOfMerit_gt_of_var_runtime_lt`).
3. **Derived $\mathcal{O}(\Delta x_{\max}) + \mathcal{O}(N^{-1/2})$ convergence & MSE theorems**
   (`hmmt_l2_convergence_rate`, `slabCellProbMeasure`, `hmmt_slabMesh_l2_convergence_rate`,
   `closurePerturbEnergy`, `hmmt_coupled_l2_convergence_rate`,
   `testProblem_coupled_l2_convergence_rate`, `sampleAvg_mse_eq_div`,
   `hmmt_mse_lt_mc_of_variance_reduction`, `hmmt_coupled_mse_lt_mc`).
-/

public section

namespace Papers.arxiv_2607_01346

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Three-Region Heterogeneous Slab Test Problem -/

section TestProblem

/-- Heterogeneous 4-zone slab partition `[0, 5, 10, 12, 20]` for the Section 5 test problem. -/
@[expose] def testProblemMesh : Fin 5 → ℝ := ![0, 5, 10, 12, 20]
/-- Definitional unfolding of `testProblemMesh`. -/
theorem testProblemMesh_def : testProblemMesh = ![0, 5, 10, 12, 20] := rfl
/-- Piecewise-constant total cross sections $\Sigma_t = [1, 1, 5, 1]$ across the 4 zones. -/
@[expose] def testProblemSigmaT : Fin 4 → ℝ := ![1, 1, 5, 1]
/-- Definitional unfolding of `testProblemSigmaT`. -/
theorem testProblemSigmaT_def : testProblemSigmaT = ![1, 1, 5, 1] := rfl
/-- Piecewise-constant scattering cross sections $\Sigma_s = [0.8, 0.8, 4, 0.8]$. -/
@[expose] noncomputable def testProblemSigmaS : Fin 4 → ℝ := ![4 / 5, 4 / 5, 4, 4 / 5]
/-- Definitional unfolding of `testProblemSigmaS`. -/
theorem testProblemSigmaS_def : testProblemSigmaS = ![4 / 5, 4 / 5, 4, 4 / 5] := rfl
/-- Piecewise-constant external distributed source $q = [1, 0, 0, 0]$. -/
@[expose] def testProblemQ : Fin 4 → ℝ := ![1, 0, 0, 0]
/-- Definitional unfolding of `testProblemQ`. -/
theorem testProblemQ_def : testProblemQ = ![1, 0, 0, 0] := rfl

/-- Cell optical thickness $\tau_i = \Sigma_{t,i} \Delta x_i$. -/
@[expose] def cellOpticalThickness {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ)
    (i : Fin I) : ℝ :=
  σt i * cellWidth x i
/-- Definitional unfolding of `cellOpticalThickness`. -/
theorem cellOpticalThickness_def {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ) (i : Fin I) :
    cellOpticalThickness x σt i = σt i * cellWidth x i := rfl
/-- Total optical thickness $\sum_i \Sigma_{t,i} \Delta x_i$ of the slab. -/
@[expose] def slabOpticalThickness {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ) : ℝ :=
  ∑ i : Fin I, cellOpticalThickness x σt i
/-- Definitional unfolding of `slabOpticalThickness`. -/
theorem slabOpticalThickness_def {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ) :
    slabOpticalThickness x σt = ∑ i : Fin I, cellOpticalThickness x σt i := rfl

/-- `testProblemMesh` is a valid slab mesh on `[0, 20]`. -/
theorem isSlabMesh_testProblemMesh : IsSlabMesh 20 testProblemMesh :=
  ⟨by norm_num, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [testProblemMesh_def], rfl, rfl⟩
/-- The barrier region `[10, 12]` has optical thickness `10`. -/
theorem barrierOpticalThickness_testProblem :
    cellOpticalThickness testProblemMesh testProblemSigmaT 2 = 10 := by
  norm_num [cellOpticalThickness_def, cellWidth_def, testProblemMesh_def, testProblemSigmaT_def]
/-- The entire `[0, 20]` test-problem slab has total optical thickness `28`. -/
theorem slabOpticalThickness_testProblem :
    slabOpticalThickness testProblemMesh testProblemSigmaT = 28 := by
  rw [slabOpticalThickness_def, Fin.sum_univ_four]
  norm_num [cellOpticalThickness_def, cellWidth_def, testProblemMesh_def, testProblemSigmaT_def]

/-- Uniform mesh on `[0, 20]` with $\Delta x = 2^{-k}$ ($20 \cdot 2^k$ cells). -/
@[expose] noncomputable def testProblemUniformMesh (k : ℕ) : Fin (20 * 2 ^ k + 1) → ℝ :=
  fun j ↦ (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
/-- Definitional unfolding of `testProblemUniformMesh`. -/
theorem testProblemUniformMesh_def (k : ℕ) (j : Fin (20 * 2 ^ k + 1)) :
    testProblemUniformMesh k j = (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := rfl

/-- `testProblemUniformMesh k` is a valid slab mesh on `[0, 20]` for every refinement `k`. -/
theorem isSlabMesh_testProblemUniformMesh (k : ℕ) : IsSlabMesh 20 (testProblemUniformMesh k) := by
  have hk1 : 1 ≤ 20 * 2 ^ k := by have := Nat.one_le_pow k 2 (by norm_num); omega
  refine ⟨hk1, fun i j hij ↦ by
      simpa only [testProblemUniformMesh_def] using
        mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (by positivity),
    by simp [testProblemUniformMesh_def], ?_⟩
  simp only [testProblemUniformMesh_def, Fin.val_last, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [mul_assoc, ← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp

/-- Uniform cell width $2^{-k}$ of `testProblemUniformMesh k`. -/
theorem cellWidth_testProblemUniformMesh (k : ℕ) (i : Fin (20 * 2 ^ k)) :
    cellWidth (testProblemUniformMesh k) i = (2 : ℝ) ^ (-(k : ℤ)) := by
  simp only [cellWidth_def, testProblemUniformMesh_def, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]; ring

/-- Maximum cell width `maxCellWidth` of `testProblemUniformMesh k` equals $2^{-k}$. -/
theorem maxCellWidth_testProblemUniformMesh (k : ℕ) :
    maxCellWidth (testProblemUniformMesh k) (isSlabMesh_testProblemUniformMesh k).pos =
      (2 : ℝ) ^ (-(k : ℤ)) :=
  maxCellWidth_eq_of_const (testProblemUniformMesh k) (isSlabMesh_testProblemUniformMesh k).pos
    (cellWidth_testProblemUniformMesh k)

/-- Material zone map on `[0, 20]`: zones `[0,5), [5,10), [10,12), [12,20]`. -/
@[expose] noncomputable def testProblemZone (t : ℝ) : Fin 4 :=
  if t < 5 then 0 else if t < 10 then 1 else if t < 12 then 2 else 3
/-- Definitional unfolding of `testProblemZone`. -/
theorem testProblemZone_def (t : ℝ) :
    testProblemZone t = if t < 5 then 0 else if t < 10 then 1 else if t < 12 then 2 else 3 := rfl

/-- Unique discrete LOQD solvability on `testProblemUniformMesh k` (including $k = 3$). -/
theorem testProblem_existsUnique_loqd (k : ℕ)
    (E : Fin (20 * 2 ^ k + 1) → ℝ) (EBar : Fin (20 * 2 ^ k) → ℝ)
    (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ) (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i)
    (hCL : C_L < 0) (hCR : 0 < C_R) :
    let x := testProblemUniformMesh k
    let σt := fun i : Fin (20 * 2 ^ k) ↦ testProblemSigmaT (testProblemZone (x i.castSucc))
    let σs := fun i : Fin (20 * 2 ^ k) ↦ testProblemSigmaS (testProblemZone (x i.castSucc))
    let q := fun i : Fin (20 * 2 ^ k) ↦ testProblemQ (testProblemZone (x i.castSucc))
    ∃! sol : (Fin (20 * 2 ^ k + 1) → ℝ) × (Fin (20 * 2 ^ k) → ℝ) ×
        (Fin (20 * 2 ^ k + 1) → ℝ),
      IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
        sol.1 sol.2.2 sol.2.1 := by
  intro x σt σs q
  have hdx : ∀ i, 0 < cellWidth x i :=
    fun i ↦ cellWidth_pos (isSlabMesh_testProblemUniformMesh k).strictMono i
  have hσt : ∀ i, 0 < σt i := fun i ↦ by
    dsimp only [σt]; generalize testProblemZone (x i.castSucc) = z
    fin_cases z <;> norm_num [testProblemSigmaT_def]
  have hσs : ∀ i, σs i ≤ σt i := fun i ↦ by
    dsimp only [σs, σt]; generalize testProblemZone (x i.castSucc) = z
    fin_cases z <;> norm_num [testProblemSigmaT_def, testProblemSigmaS_def]
  exact existsUnique_discreteLOQD x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
    hdx hσt hσs hE hEBar hCL hCR

end TestProblem

/-! ### 2. Error Metrics, Figure of Merit, and Convergence Analysis -/

section ResultsAnalysis

/-- Discrete $L_2$ relative error $\|\varphi_{\mathrm{approx}} - \varphi_{\mathrm{ref}}\|_2 /
\|\varphi_{\mathrm{ref}}\|_2$. -/
@[expose] noncomputable def l2RelError {n : ℕ} (φRef φApprox : Fin n → ℝ) : ℝ :=
  discreteL2Norm (fun i ↦ φApprox i - φRef i) / discreteL2Norm φRef
/-- Definitional unfolding of `l2RelError`. -/
theorem l2RelError_def {n : ℕ} (φRef φApprox : Fin n → ℝ) :
    l2RelError φRef φApprox = discreteL2Norm (fun i ↦ φApprox i - φRef i) / discreteL2Norm φRef :=
  rfl
/-- Monte Carlo Figure of Merit $\mathrm{FOM} = (\|\sigma^2\|_2\,\tau)^{-1}$. -/
@[expose] noncomputable def figureOfMerit {n : ℕ} (relVar : Fin n → ℝ) (τ : ℝ) : ℝ :=
  (discreteL2Norm relVar * τ)⁻¹
/-- Definitional unfolding of `figureOfMerit`. -/
theorem figureOfMerit_def {n : ℕ} (relVar : Fin n → ℝ) (τ : ℝ) :
    figureOfMerit relVar τ = (discreteL2Norm relVar * τ)⁻¹ := rfl

/-- Scaling of `discreteL2Norm` under $N^{-1}$ variance decay and FOM invariance under $N$. -/
theorem l2RelVariance_inv_nat_scaling {n N : ℕ} (hN : 0 < N) (v : Fin n → ℝ) :
    discreteL2Norm (fun i ↦ (N : ℝ)⁻¹ * v i) = (N : ℝ)⁻¹ * discreteL2Norm v := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [discreteL2Norm_def, discreteL2Norm_def]; simp_rw [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hNpos.le)]

/-- Exact invariance of `figureOfMerit` under $N^{-1}$ variance scaling and $N\tau$ runtime scaling
for `0 < N`. -/
theorem figureOfMerit_scaling_invariance {n N : ℕ} (hN : 0 < N) (relVar₁ : Fin n → ℝ) (τ₁ : ℝ) :
    figureOfMerit (fun i ↦ (N : ℝ)⁻¹ * relVar₁ i) ((N : ℝ) * τ₁) =
      figureOfMerit relVar₁ τ₁ := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [figureOfMerit_def, figureOfMerit_def, l2RelVariance_inv_nat_scaling hN,
    show (N : ℝ)⁻¹ * discreteL2Norm relVar₁ * ((N : ℝ) * τ₁) =
      discreteL2Norm relVar₁ * τ₁ by field_simp [hNne]]

/-- Strictly smaller variance-runtime product yields a strictly higher Figure of Merit when
`0 < discreteL2Norm relVarH` and `0 < τH`. -/
theorem figureOfMerit_gt_of_var_runtime_lt {n : ℕ} {relVarH relVarMC : Fin n → ℝ}
    {τH τMC : ℝ} (hvH : 0 < discreteL2Norm relVarH) (hτH : 0 < τH)
    (hprod : discreteL2Norm relVarH * τH < discreteL2Norm relVarMC * τMC) :
    figureOfMerit relVarMC τMC < figureOfMerit relVarH τH := by
  rw [figureOfMerit_def, figureOfMerit_def]; exact inv_strictAnti₀ (mul_pos hvH hτH) hprod

private lemma eLpNorm_ofReal_two_toReal {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {h : α → ℝ} (hm : AEStronglyMeasurable h μ) :
    (eLpNorm h (ENNReal.ofReal 2) μ).toReal = (∫ y, |h y| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal (by positivity), one_div]; simp [Real.norm_eq_abs]

/-- **General Random-Macro $O(\Delta x) + \sigma_{\mathrm{macro}} + O(N^{-1/2})$
$L^2(P \otimes \nu)$ Convergence Theorem for HMMT**: combines deterministic $O(\Delta x)$
reference bias, stochastic macro-flux deviation `φMacroRef - φMacro ω` bounded by `σ_macro`, and
the Rio / Marcinkiewicz--Zygmund $L^2$ Monte Carlo error bound. -/
theorem hmmt_l2_convergence_rate {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure P] [SFinite ν] {N : ℕ} (i₀ : Fin N)
    {φExact φMacroRef σ : E → ℝ} {φMacro : Ω → E → ℝ} {X : Fin N → E → Ω → ℝ}
    {C₁ Δx σ_macro : ℝ}
    (hXmeas : ∀ k : Fin N, AEStronglyMeasurable (fun z : Ω × E ↦ X k z.2 z.1) (P.prod ν))
    (hX : ∀ x : E, ∀ k : Fin N, MemLp (X k x) (ENNReal.ofReal 2) P)
    (hindep : ∀ x : E, iIndepFun (fun k ↦ X k x) P)
    (hmean : ∀ x : E, ∀ k : Fin N, ∫ ω, X k x ω ∂P = ∫ ω, X i₀ x ω ∂P)
    (hbound : ∀ x : E, ∀ k : Fin N, (∫ ω, |X k x ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ σ x)
    (hσ_int : Integrable (fun x : E ↦ (σ x) ^ (2 : ℝ)) ν)
    (hdisc_lp : MemLp (fun x : E ↦ φExact x - (φMacroRef x + ∫ ω', X i₀ x ω' ∂P))
      (ENNReal.ofReal 2) ν)
    (hdisc_le : (∫ x : E, |φExact x - (φMacroRef x + ∫ ω', X i₀ x ω' ∂P)| ^ (2 : ℝ) ∂ν) ^
      (1 / 2 : ℝ) ≤ C₁ * Δx)
    (hmacro_lp : MemLp (fun z : Ω × E ↦ φMacroRef z.2 - φMacro z.1 z.2)
      (ENNReal.ofReal 2) (P.prod ν))
    (hmacro_le : (∫ ω : Ω, (∫ x : E, |φMacroRef x - φMacro ω x| ^ (2 : ℝ) ∂ν) ∂P) ^
      (1 / 2 : ℝ) ≤ σ_macro) :
    (∫ ω : Ω, (∫ x : E,
        |φExact x - (φMacro ω x + (N : ℝ)⁻¹ * ∑ k : Fin N, X k x ω)| ^ (2 : ℝ) ∂ν) ∂P) ^
        (1 / 2 : ℝ) ≤
      C₁ * Δx + σ_macro +
        2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ x : E, (σ x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
  let g : E → ℝ := fun x ↦ φExact x - (φMacroRef x + ∫ ω', X i₀ x ω' ∂P)
  let f₁ : Ω × E → ℝ := fun z ↦ g z.2
  let f₂ : Ω × E → ℝ := fun z ↦ (∫ ω', X i₀ z.2 ω' ∂P) - (N : ℝ)⁻¹ * ∑ k : Fin N, X k z.2 z.1
  let f₃ : Ω × E → ℝ := fun z ↦ φMacroRef z.2 - φMacro z.1 z.2
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hf₁_lp : MemLp f₁ (ENNReal.ofReal 2) (P.prod ν) :=
    hdisc_lp.comp_measurePreserving measurePreserving_snd
  have hf₂_meas : AEStronglyMeasurable f₂ (P.prod ν) :=
    ((hXmeas i₀).prod_swap.integral_prod_right').comp_snd.sub
      (aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum Finset.univ
        fun k _ ↦ hXmeas k))
  have hf₂_lp : MemLp f₂ (ENNReal.ofReal 2) (P.prod ν) := by
    rw [hp2, memLp_two_iff_integrable_sq hf₂_meas]
    simpa only [Real.rpow_two, sq_abs] using integrable_abs_integral_sub_sampleAvg_rpow_prod
      (P := P) (ν := ν) i₀ (le_rfl : (2 : ℝ) ≤ 2) hXmeas hX hindep hmean hbound hσ_int
  have hf₁₂_lp := hf₁_lp.add hf₂_lp
  have hsum_lp := hf₁₂_lp.add hmacro_lp
  have hsum_int : Integrable (fun z : Ω × E ↦ |((f₁ + f₂) + f₃) z| ^ (2 : ℝ)) (P.prod ν) := by
    simpa only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2), Real.norm_eq_abs] using
      hsum_lp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have htri₁ : (eLpNorm ((f₁ + f₂) + f₃) (ENNReal.ofReal 2) (P.prod ν)).toReal ≤
      (eLpNorm (f₁ + f₂) (ENNReal.ofReal 2) (P.prod ν)).toReal +
      (eLpNorm f₃ (ENNReal.ofReal 2) (P.prod ν)).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁₂_lp.eLpNorm_ne_top,
      hmacro_lp.eLpNorm_ne_top⟩) (eLpNorm_add_le (by norm_num))).trans_eq
      (ENNReal.toReal_add hf₁₂_lp.eLpNorm_ne_top hmacro_lp.eLpNorm_ne_top)
  have htri₂ : (eLpNorm (f₁ + f₂) (ENNReal.ofReal 2) (P.prod ν)).toReal ≤
      (eLpNorm f₁ (ENNReal.ofReal 2) (P.prod ν)).toReal +
      (eLpNorm f₂ (ENNReal.ofReal 2) (P.prod ν)).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁_lp.eLpNorm_ne_top,
      hf₂_lp.eLpNorm_ne_top⟩) (eLpNorm_add_le (by norm_num))).trans_eq
      (ENNReal.toReal_add hf₁_lp.eLpNorm_ne_top hf₂_lp.eLpNorm_ne_top)
  have hmp_eq : (eLpNorm f₁ (ENNReal.ofReal 2) (P.prod ν)).toReal =
      (eLpNorm g (ENNReal.ofReal 2) ν).toReal := by
    rw [show f₁ = g ∘ Prod.snd from rfl,
      eLpNorm_comp_measurePreserving hdisc_lp.aestronglyMeasurable measurePreserving_snd]
  have hf₂_le := rpow_integral_prod_abs_integral_sub_sampleAvg_le (P := P) (ν := ν) i₀
    (le_rfl : (2 : ℝ) ≤ 2) hXmeas hX hindep hmean hbound hσ_int
  rw [show √((2 : ℝ) - 1) = 1 by norm_num, mul_one] at hf₂_le
  have hf₃_int : Integrable (fun z : Ω × E ↦ |f₃ z| ^ (2 : ℝ)) (P.prod ν) := by
    simpa only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2), Real.norm_eq_abs] using
      hmacro_lp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hf₃_le : (eLpNorm f₃ (ENNReal.ofReal 2) (P.prod ν)).toReal ≤ σ_macro := by
    rw [eLpNorm_ofReal_two_toReal hmacro_lp.aestronglyMeasurable, integral_prod _ hf₃_int]
    exact hmacro_le
  have hrew : ∀ ω : Ω,
      (∫ x : E, |φExact x - (φMacro ω x + (N : ℝ)⁻¹ * ∑ k : Fin N, X k x ω)| ^ (2 : ℝ) ∂ν) =
        ∫ x : E, |((f₁ + f₂) + f₃) (ω, x)| ^ (2 : ℝ) ∂ν := fun ω ↦
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [show φExact x - (φMacro ω x + (N : ℝ)⁻¹ * ∑ k : Fin N, X k x ω) =
          ((f₁ + f₂) + f₃) (ω, x) from by dsimp only [Pi.add_apply, f₁, f₂, f₃, g]; ring])
  calc (∫ ω : Ω, (∫ x : E,
        |φExact x - (φMacro ω x + (N : ℝ)⁻¹ * ∑ k : Fin N, X k x ω)| ^ (2 : ℝ) ∂ν) ∂P) ^
        (1 / 2 : ℝ)
      = (eLpNorm ((f₁ + f₂) + f₃) (ENNReal.ofReal 2) (P.prod ν)).toReal := by
          simp_rw [hrew]
          rw [← integral_prod (fun z : Ω × E ↦ |((f₁ + f₂) + f₃) z| ^ (2 : ℝ)) hsum_int,
            ← eLpNorm_ofReal_two_toReal hsum_lp.aestronglyMeasurable]
    _ ≤ (eLpNorm (f₁ + f₂) (ENNReal.ofReal 2) (P.prod ν)).toReal +
          (eLpNorm f₃ (ENNReal.ofReal 2) (P.prod ν)).toReal := htri₁
    _ ≤ ((eLpNorm f₁ (ENNReal.ofReal 2) (P.prod ν)).toReal +
          (eLpNorm f₂ (ENNReal.ofReal 2) (P.prod ν)).toReal) +
          (eLpNorm f₃ (ENNReal.ofReal 2) (P.prod ν)).toReal := add_le_add htri₂ le_rfl
    _ = ((∫ x : E, |g x| ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
          (∫ z : Ω × E, |f₂ z| ^ (2 : ℝ) ∂(P.prod ν)) ^ (1 / 2 : ℝ)) +
          (eLpNorm f₃ (ENNReal.ofReal 2) (P.prod ν)).toReal := by
          rw [hmp_eq, eLpNorm_ofReal_two_toReal hdisc_lp.aestronglyMeasurable,
            eLpNorm_ofReal_two_toReal hf₂_meas]
    _ ≤ (C₁ * Δx + 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∫ x : E, (σ x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) + σ_macro :=
          add_le_add (add_le_add hdisc_le hf₂_le) hf₃_le
    _ = C₁ * Δx + σ_macro +
          2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ x : E, (σ x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by ring

/-- Cell-width-weighted spatial probability measure $\sum_i (\Delta x_i / X)\delta_i$ on `Fin I`. -/
@[expose] noncomputable def slabCellProbMeasure {I : ℕ} (X : ℝ) (x : Fin (I + 1) → ℝ) :
    Measure (Fin I) :=
  Measure.sum fun i : Fin I ↦ ENNReal.ofReal (cellWidth x i / X) • Measure.dirac i

/-- Definitional unfolding of `slabCellProbMeasure`. -/
theorem slabCellProbMeasure_def {I : ℕ} (X : ℝ) (x : Fin (I + 1) → ℝ) :
    slabCellProbMeasure X x =
      Measure.sum fun i : Fin I ↦ ENNReal.ofReal (cellWidth x i / X) • Measure.dirac i := rfl

private lemma slabCellProbMeasure_isProb {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ}
    (hmesh : IsSlabMesh X x) : IsProbabilityMeasure (slabCellProbMeasure X x) := by
  refine ⟨?_⟩
  rw [slabCellProbMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      div_nonneg (cellWidth_pos hmesh.strictMono i).le hmesh.X_pos.le,
    ← Finset.sum_div, sum_cellWidth_eq_X hmesh, div_self hmesh.X_pos.ne', ENNReal.ofReal_one]

private lemma integral_slabCellProbMeasure {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ}
    (hmesh : IsSlabMesh X x) (f : Fin I → ℝ) :
    ∫ i : Fin I, f i ∂(slabCellProbMeasure X x) = ∑ i : Fin I, (cellWidth x i / X) * f i := by
  have : IsProbabilityMeasure (slabCellProbMeasure X x) := slabCellProbMeasure_isProb hmesh
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.real, slabCellProbMeasure_def, Measure.sum_apply _ (measurableSet_singleton i),
    tsum_fintype]
  have hsingle : ∑ j : Fin I, ENNReal.ofReal (cellWidth x j / X) * (Measure.dirac j) {i} =
      ENNReal.ofReal (cellWidth x i / X) := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Measure.dirac_apply', hji]) (by simp)]
    simp [Measure.dirac_apply']
  simp only [smul_apply, smul_eq_mul] at hsingle ⊢
  rw [hsingle, ENNReal.toReal_ofReal (div_nonneg (cellWidth_pos hmesh.strictMono i).le
    hmesh.X_pos.le)]

private lemma memLp_prod_slabCell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hmesh : IsSlabMesh X x)
    {g : Ω → Fin I → ℝ} (hmeas : ∀ i : Fin I, Measurable (fun ω ↦ g ω i))
    (hlp : ∀ i : Fin I, MemLp (fun ω ↦ g ω i) (ENNReal.ofReal 2) P) :
    MemLp (fun z : Ω × Fin I ↦ g z.1 z.2) (ENNReal.ofReal 2)
      (P.prod (slabCellProbMeasure X x)) := by
  have : IsProbabilityMeasure (slabCellProbMeasure X x) := slabCellProbMeasure_isProb hmesh
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hraw : Measurable (fun z : Ω × Fin I ↦ g z.1 z.2) :=
    measurable_from_prod_countable_left fun i ↦ hmeas i
  rw [hp2, memLp_two_iff_integrable_sq hraw.aestronglyMeasurable]
  have hfin : Integrable (fun ω : Ω ↦ ∫ i : Fin I, |g ω i| ^ (2 : ℝ)
      ∂(slabCellProbMeasure X x)) P := by
    simp_rw [integral_slabCellProbMeasure hmesh]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hml : MemLp (fun ω ↦ g ω i) 2 P := by rw [← hp2]; exact hlp i
    simpa only [Real.rpow_two, sq_abs] using hml.integrable_sq.const_mul (cellWidth x i / X)
  have hnorm : Integrable (fun z : Ω × Fin I ↦ |g z.1 z.2| ^ (2 : ℝ))
      (P.prod (slabCellProbMeasure X x)) :=
    (integrable_prod_iff
      ((continuous_abs.measurable.comp hraw).pow_const (2 : ℝ)).aestronglyMeasurable).mpr
      ⟨ae_of_all P fun _ ↦ Integrable.of_finite, by
        simpa only [Function.comp_apply,
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hfin⟩
  simpa only [Real.rpow_two, sq_abs] using hnorm

/-- **Mesh-Weighted $\mathcal{O}(\Delta x_{\max}) + \sigma_{\mathrm{macro}} + \mathcal{O}(N^{-1/2})$
HMMT Convergence Theorem** on `IsSlabMesh X x`: derives the $\mathcal{O}(\max_i \Delta x_i)$
spatial discretization bound directly from the continuous transport/LOQD equations and the
Lipschitz current bound `L_J` via `discreteLOQD_l2_error_le_maxCellWidth`, without assuming
discretization error or deterministic macro flux as hypotheses. -/
theorem hmmt_slabMesh_l2_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I N : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hmesh : IsSlabMesh X x)
    (i₀ : Fin N) {σt σs q EBar_ex : Fin I → ℝ} {E_ex : Fin (I + 1) → ℝ}
    {C_L_ex C_R_ex φInPos jInPos φInNeg jInNeg : ℝ} {φ J_cont J_cont' S_cont : ℝ → ℝ}
    {c_abs σt_max E_min L_J : ℝ}
    (hc_abs : 0 < c_abs) (habs : ∀ i : Fin I, c_abs ≤ σt i - σs i)
    (hσt : ∀ i : Fin I, 0 < σt i) (hσt_le : ∀ i : Fin I, σt i ≤ σt_max)
    (hE : ∀ j : Fin (I + 1), 0 < E_ex j) (hE_min : 0 < E_min)
    (hEBar : ∀ i : Fin I, E_min ≤ EBar_ex i) (hCL : C_L_ex < 0) (hCR : 0 < C_R_ex)
    (hL : 0 ≤ L_J)
    (hφ : ∀ i : Fin I, ContinuousOn φ (Icc (x i.castSucc) (x i.succ)))
    (hJderiv : ∀ i : Fin I, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt J_cont (J_cont' t) (Icc (x i.castSucc) (x i.succ)) t)
    (hJ' : ∀ i : Fin I, ContinuousOn J_cont' (Icc (x i.castSucc) (x i.succ)))
    (hbal_c : ∀ i : Fin I, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      J_cont' t + (σt i - σs i) * φ t = q i)
    (hScont : ∀ i : Fin I, ContinuousOn S_cont (Icc (x i.castSucc) (x i.succ)))
    (hJcont : ∀ i : Fin I, ContinuousOn J_cont (Icc (x i.castSucc) (x i.succ)))
    (hSderiv : ∀ i : Fin I, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt S_cont (-σt i * J_cont t) (Icc (x i.castSucc) (x i.succ)) t)
    (hJlip : ∀ i : Fin I, ∀ t₁ ∈ Icc (x i.castSucc) (x i.succ),
      ∀ t₂ ∈ Icc (x i.castSucc) (x i.succ), |J_cont t₁ - J_cont t₂| ≤ L_J * |t₁ - t₂|)
    (hE_ex : ∀ j : Fin (I + 1), E_ex j * φ (x j) = S_cont (x j))
    (hEBar_ex : ∀ i : Fin I, EBar_ex i * cellAverage φ x i = cellAverage S_cont x i)
    (hBCL_c : J_cont (x 0) = C_L_ex * (φ (x 0) - φInPos) + jInPos)
    (hBCR_c : J_cont (x (Fin.last I)) = C_R_ex * (φ (x (Fin.last I)) - φInNeg) + jInNeg)
    {Φ_ref J_disc_ref : Fin (I + 1) → ℝ} {ΦBar_ref : Fin I → ℝ}
    (hsol_ref : IsDiscreteLOQDSolution x σt σs q EBar_ex E_ex C_L_ex C_R_ex
      φInPos jInPos φInNeg jInNeg Φ_ref J_disc_ref ΦBar_ref)
    {φMacro : Ω → Fin I → ℝ} {σ : Fin I → ℝ} {X_mc : Fin N → Fin I → Ω → ℝ} {σ_macro : ℝ}
    (hXmeas : ∀ k : Fin N, ∀ i : Fin I, Measurable (X_mc k i))
    (hX : ∀ i : Fin I, ∀ k : Fin N, MemLp (X_mc k i) (ENNReal.ofReal 2) P)
    (hindep : ∀ i : Fin I, iIndepFun (fun k ↦ X_mc k i) P)
    (hmean : ∀ i : Fin I, ∀ k : Fin N, ∫ ω, X_mc k i ω ∂P = ∫ ω, X_mc i₀ i ω ∂P)
    (hmean_zero : ∀ i : Fin I, ∫ ω, X_mc i₀ i ω ∂P = 0)
    (hbound : ∀ i : Fin I, ∀ k : Fin N, (∫ ω, |X_mc k i ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ σ i)
    (hmacro_meas : ∀ i : Fin I, Measurable (fun ω ↦ φMacro ω i))
    (hmacro_lp : ∀ i : Fin I, MemLp (fun ω ↦ ΦBar_ref i - φMacro ω i) (ENNReal.ofReal 2) P)
    (hmacro_le : (∫ ω : Ω, (∑ i : Fin I, (cellWidth x i / X) *
        |ΦBar_ref i - φMacro ω i| ^ (2 : ℝ)) ∂P) ^ (1 / 2 : ℝ) ≤ σ_macro) :
    (∫ ω : Ω, (∑ i : Fin I, (cellWidth x i / X) *
        |cellAverage φ x i - (φMacro ω i + (N : ℝ)⁻¹ * ∑ k : Fin N, X_mc k i ω)| ^ (2 : ℝ))
        ∂P) ^ (1 / 2 : ℝ) ≤
      (Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6) * maxCellWidth x hmesh.pos + σ_macro +
        2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ i : Fin I, (cellWidth x i / X) * (σ i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure (slabCellProbMeasure X x) := slabCellProbMeasure_isProb hmesh
  have hXprod : ∀ k : Fin N, AEStronglyMeasurable (fun z : Ω × Fin I ↦ X_mc k z.2 z.1)
      (P.prod (slabCellProbMeasure X x)) := fun k ↦
    (measurable_from_prod_countable_left fun i : Fin I ↦ hXmeas k i).aestronglyMeasurable
  have hdisc_lp : MemLp (fun i : Fin I ↦ cellAverage φ x i - (ΦBar_ref i + ∫ ω', X_mc i₀ i ω' ∂P))
      (ENNReal.ofReal 2) (slabCellProbMeasure X x) := by
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
      memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable]
    exact Integrable.of_finite
  have hdisc_ν : (∫ i : Fin I, |cellAverage φ x i - (ΦBar_ref i + ∫ ω', X_mc i₀ i ω' ∂P)| ^ (2 : ℝ)
      ∂(slabCellProbMeasure X x)) ^ (1 / 2 : ℝ) ≤
      (Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6) * maxCellWidth x hmesh.pos := by
    rw [integral_slabCellProbMeasure hmesh]
    simp_rw [hmean_zero, add_zero]
    exact discreteLOQD_l2_error_le_maxCellWidth hmesh hc_abs habs hσt hσt_le hE hE_min hEBar hCL
      hCR hL hφ hJderiv hJ' hbal_c hScont hJcont hSderiv hJlip hE_ex hEBar_ex hBCL_c hBCR_c
      hsol_ref
  have hmacro_prod : MemLp (fun z : Ω × Fin I ↦ ΦBar_ref z.2 - φMacro z.1 z.2)
      (ENNReal.ofReal 2) (P.prod (slabCellProbMeasure X x)) :=
    memLp_prod_slabCell hmesh (fun i ↦ measurable_const.sub (hmacro_meas i)) hmacro_lp
  have hmacro_ν : (∫ ω : Ω, (∫ i : Fin I, |ΦBar_ref i - φMacro ω i| ^ (2 : ℝ)
      ∂(slabCellProbMeasure X x)) ∂P) ^ (1 / 2 : ℝ) ≤ σ_macro := by
    simpa only [integral_slabCellProbMeasure hmesh] using hmacro_le
  have hrate := hmmt_l2_convergence_rate (P := P) (ν := slabCellProbMeasure X x) i₀ hXprod hX
    hindep hmean hbound Integrable.of_finite hdisc_lp hdisc_ν hmacro_prod hmacro_ν
  simpa only [integral_slabCellProbMeasure hmesh] using hrate

/-- Exact sample-average MSE identity: $\mathbb{E}[(m - N^{-1}\sum_k X_k)^2] = V / N$. -/
theorem sampleAvg_mse_eq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} {m V : ℝ}
    (hX : ∀ k : Fin N, MemLp (X k) (ENNReal.ofReal 2) P) (hindep : iIndepFun X P)
    (hmean : ∀ k : Fin N, ∫ ω, X k ω ∂P = m)
    (hvar : ∀ k : Fin N, ∫ ω, (X k ω - m) ^ 2 ∂P = V) :
    ∫ ω : Ω, (m - (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω) ^ 2 ∂P = V / (N : ℝ) := by
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Y : Fin N → Ω → ℝ := fun k ω ↦ X k ω - m
  have hY_lp : ∀ k, MemLp (Y k) 2 P := fun k ↦ by rw [← hp2]; exact (hX k).sub (memLp_const m)
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂P = 0 := fun k ↦ by
    rw [integral_sub ((hX k).integrable (by norm_num)) (integrable_const m), hmean k,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hY_prod : ∀ k l : Fin N, Integrable (fun ω ↦ Y k ω * Y l ω) P := fun k l ↦ by
    refine Integrable.mono' (((hY_lp k).integrable_sq.add (hY_lp l).integrable_sq).div_const 2)
      ((hY_lp k).aestronglyMeasurable.mul (hY_lp l).aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|Y k ω| - |Y l ω|), sq_abs (Y k ω), sq_abs (Y l ω)]
  have hcross : ∀ {k l : Fin N}, k ≠ l → ∫ ω, Y k ω * Y l ω ∂P = 0 := fun {k l} hkl ↦ by
    have hY_ind := (hindep.indepFun hkl).comp (φ := fun y : ℝ ↦ y - m)
      (ψ := fun y : ℝ ↦ y - m) (continuous_id.sub continuous_const).measurable
      (continuous_id.sub continuous_const).measurable
    change ∫ ω, ((fun y : ℝ ↦ y - m) ∘ X k) ω * ((fun y : ℝ ↦ y - m) ∘ X l) ω ∂P = 0
    rw [hY_ind.integral_fun_mul_eq_mul_integral (hY_lp k).aestronglyMeasurable
      (hY_lp l).aestronglyMeasurable, show (∫ x : Ω, ((fun y : ℝ ↦ y - m) ∘ X k) x ∂P) =
      ∫ ω, Y k ω ∂P from rfl, hY_mean k, zero_mul]
  have hrew : (fun ω ↦ (m - (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω) ^ 2) =
      fun ω ↦ (N : ℝ)⁻¹ ^ 2 * ∑ k : Fin N, ∑ l : Fin N, Y k ω * Y l ω := by
    ext ω
    have hdiff : m - (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω = -((N : ℝ)⁻¹ * ∑ k : Fin N, Y k ω) := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hNpos.ne']; ring
    rw [hdiff, neg_sq, mul_pow, sq (∑ k : Fin N, Y k ω), Finset.sum_mul_sum]
  rw [hrew, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hY_prod k l]
  have hsum : ∑ k : Fin N, ∫ ω, ∑ l : Fin N, Y k ω * Y l ω ∂P = (N : ℝ) * V := by
    calc ∑ k : Fin N, ∫ ω, ∑ l : Fin N, Y k ω * Y l ω ∂P
        = ∑ k : Fin N, ∑ l : Fin N, ∫ ω, Y k ω * Y l ω ∂P :=
          Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hY_prod k l
      _ = ∑ k : Fin N, V := Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_eq_single k (fun l _ hlk ↦ hcross hlk.symm) (by simp)]
          simpa only [← sq] using hvar k
      _ = (N : ℝ) * V := by simp
  rw [hsum]; field_simp [hNpos.ne']

/-- **Random-Macro MSE Advantage via Micro-Macro Variance Reduction**: when `φMacro : Ω → ℝ` is
random with mean `mMacro` and variance `V_macro`, and micro tallies `X_hmmt` are independent with
mean `mH` and variance `V_micro`, the total HMMT MSE is bounded by
`(φExact - (mMacro + mH)) ^ 2 + 2 * (V_macro + V_micro / N)`, beating unbiased MC whenever this is
strictly below `V_mc / N`. -/
theorem hmmt_mse_lt_mc_of_variance_reduction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    {X_mc X_hmmt : Fin N → Ω → ℝ} {φMacro : Ω → ℝ} {φExact mMacro mH V_mc V_macro V_micro : ℝ}
    (hXmc : ∀ k, MemLp (X_mc k) (ENNReal.ofReal 2) P) (hindMC : iIndepFun X_mc P)
    (hmeanMC : ∀ k, ∫ ω, X_mc k ω ∂P = φExact)
    (hvarMC : ∀ k, ∫ ω, (X_mc k ω - φExact) ^ 2 ∂P = V_mc)
    (hΦ : MemLp φMacro (ENNReal.ofReal 2) P) (hmeanΦ : ∫ ω, φMacro ω ∂P = mMacro)
    (hvarΦ : ∫ ω, (φMacro ω - mMacro) ^ 2 ∂P = V_macro)
    (hXH : ∀ k, MemLp (X_hmmt k) (ENNReal.ofReal 2) P) (hindH : iIndepFun X_hmmt P)
    (hmeanH : ∀ k, ∫ ω, X_hmmt k ω ∂P = mH)
    (hvarH : ∀ k, ∫ ω, (X_hmmt k ω - mH) ^ 2 ∂P = V_micro)
    (hred : (φExact - (mMacro + mH)) ^ 2 + 2 * (V_macro + V_micro / (N : ℝ)) < V_mc / (N : ℝ)) :
    ∫ ω, (φExact - (φMacro ω + (N : ℝ)⁻¹ * ∑ k, X_hmmt k ω)) ^ 2 ∂P <
      ∫ ω, (φExact - (N : ℝ)⁻¹ * ∑ k, X_mc k ω) ^ 2 ∂P := by
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hmc_mse := sampleAvg_mse_eq_div hN hXmc hindMC hmeanMC hvarMC
  have hh_var := sampleAvg_mse_eq_div hN hXH hindH hmeanH hvarH
  let Z₁ : Ω → ℝ := fun ω ↦ φMacro ω - mMacro
  let Z₂ : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, X_hmmt k ω - mH
  let Z : Ω → ℝ := fun ω ↦ Z₁ ω + Z₂ ω
  have hsum_eq : (∑ k : Fin N, X_hmmt k) = fun ω ↦ ∑ k : Fin N, X_hmmt k ω := by ext ω; simp
  have hsum_lp : MemLp (fun ω ↦ ∑ k : Fin N, X_hmmt k ω) 2 P := by
    rw [← hp2, ← hsum_eq]; exact memLp_finsetSum' Finset.univ fun k _ ↦ hXH k
  have havg_lp : MemLp (fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, X_hmmt k ω) (ENNReal.ofReal 2) P := by
    rw [hp2]; exact hsum_lp.const_mul _
  have hZ₁_lp : MemLp Z₁ 2 P := by rw [← hp2]; exact hΦ.sub (memLp_const mMacro)
  have hZ₂_lp : MemLp Z₂ 2 P := by rw [← hp2]; exact havg_lp.sub (memLp_const mH)
  have hZ_lp : MemLp Z 2 P := hZ₁_lp.add hZ₂_lp
  have hZ_int : Integrable Z P := hZ_lp.integrable (by norm_num)
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    have hsum_int : Integrable (fun ω ↦ ∑ k : Fin N, X_hmmt k ω) P :=
      integrable_finsetSum _ fun k _ ↦ (hXH k).integrable (by norm_num)
    rw [show Z = fun ω ↦ Z₁ ω + Z₂ ω from rfl,
      integral_add (hZ₁_lp.integrable (by norm_num)) (hZ₂_lp.integrable (by norm_num)),
      integral_sub (hΦ.integrable (by norm_num)) (integrable_const mMacro), hmeanΦ, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, zero_add,
      integral_sub (hsum_int.const_mul _) (integrable_const mH), integral_const_mul,
      integral_finsetSum _ fun k _ ↦ (hXH k).integrable (by norm_num)]
    simp_rw [hmeanH]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp [(Nat.cast_pos.mpr hN).ne']; ring
  let b : ℝ := φExact - (mMacro + mH)
  have h1 : Integrable (fun ω ↦ b ^ 2 - 2 * b * Z ω) P :=
    (integrable_const (b ^ 2)).sub (hZ_int.const_mul (2 * b))
  have hdecomp : (fun ω ↦ (φExact - (φMacro ω + (N : ℝ)⁻¹ * ∑ k, X_hmmt k ω)) ^ 2) =
      fun ω ↦ (b ^ 2 - 2 * b * Z ω) + (Z ω) ^ 2 := by ext ω; dsimp only [b, Z, Z₁, Z₂]; ring
  have hZ_var_le : ∫ ω, (Z ω) ^ 2 ∂P ≤ 2 * (V_macro + V_micro / (N : ℝ)) := by
    have hpt : ∀ ω, (Z ω) ^ 2 ≤ 2 * ((Z₁ ω) ^ 2 + (Z₂ ω) ^ 2) := fun ω ↦ by
      dsimp only [Z]; nlinarith [sq_nonneg (Z₁ ω - Z₂ ω)]
    have h1_int := hZ₁_lp.integrable_sq
    have h2_int := hZ₂_lp.integrable_sq
    calc ∫ ω, (Z ω) ^ 2 ∂P
        ≤ ∫ ω, 2 * ((Z₁ ω) ^ 2 + (Z₂ ω) ^ 2) ∂P :=
          integral_mono hZ_lp.integrable_sq ((h1_int.add h2_int).const_mul 2) hpt
      _ = 2 * ((∫ ω, (Z₁ ω) ^ 2 ∂P) + ∫ ω, (Z₂ ω) ^ 2 ∂P) := by
          rw [integral_const_mul, integral_add h1_int h2_int]
      _ = 2 * (V_macro + V_micro / (N : ℝ)) := by
          rw [hvarΦ, show (fun ω ↦ (Z₂ ω) ^ 2) = fun ω ↦ (mH - (N : ℝ)⁻¹ * ∑ k, X_hmmt k ω) ^ 2
            from funext fun ω ↦ by dsimp only [Z₂]; ring, hh_var]
  rw [hmc_mse, hdecomp, integral_add h1 hZ_lp.integrable_sq,
    integral_sub (integrable_const _) (hZ_int.const_mul _), integral_const_mul, hZ_mean,
    mul_zero, sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [hZ_var_le, hred]

/-- Pointwise closure-perturbation energy RHS from `discreteLOQD_closure_perturbation_bound`
between exact reference closures `(EBar₁, E₁, C_L₁, C_R₁)` and stochastic step closures
`(EBar₂, E₂, C_L₂, C_R₂)`. -/
@[expose] noncomputable def closurePerturbEnergy {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs : Fin I → ℝ) (φInPos φInNeg : ℝ)
    (E₁ : Fin (I + 1) → ℝ) (EBar₁ : Fin I → ℝ) (C_L₁ C_R₁ : ℝ)
    (E₂ : Fin (I + 1) → ℝ) (EBar₂ : Fin I → ℝ) (C_L₂ C_R₂ : ℝ)
    (Φ₂ : Fin (I + 1) → ℝ) (ΦBar₂ : Fin I → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin I,
      (σt i - σs i) * cellWidth x i * ((EBar₁ i - EBar₂ i) * ΦBar₂ i) ^ 2 / EBar₁ i +
    (E₁ 0 * ((C_L₁ - C_L₂) * (Φ₂ 0 - φInPos)) -
      C_L₁ * ((E₁ 0 - E₂ 0) * Φ₂ 0)) ^ 2 / (-4 * E₁ 0 * C_L₁) +
    (E₁ (Fin.last I) * ((C_R₁ - C_R₂) * (Φ₂ (Fin.last I) - φInNeg)) -
      C_R₁ * ((E₁ (Fin.last I) - E₂ (Fin.last I)) * Φ₂ (Fin.last I))) ^ 2 /
      (4 * E₁ (Fin.last I) * C_R₁)

/-- Definitional unfolding of `closurePerturbEnergy`. -/
theorem closurePerturbEnergy_def {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs : Fin I → ℝ) (φInPos φInNeg : ℝ)
    (E₁ : Fin (I + 1) → ℝ) (EBar₁ : Fin I → ℝ) (C_L₁ C_R₁ : ℝ)
    (E₂ : Fin (I + 1) → ℝ) (EBar₂ : Fin I → ℝ) (C_L₂ C_R₂ : ℝ)
    (Φ₂ : Fin (I + 1) → ℝ) (ΦBar₂ : Fin I → ℝ) :
    closurePerturbEnergy x σt σs φInPos φInNeg E₁ EBar₁ C_L₁ C_R₁ E₂ EBar₂ C_L₂ C_R₂ Φ₂ ΦBar₂ =
      (1 / 2 : ℝ) * ∑ i : Fin I,
          (σt i - σs i) * cellWidth x i * ((EBar₁ i - EBar₂ i) * ΦBar₂ i) ^ 2 / EBar₁ i +
        (E₁ 0 * ((C_L₁ - C_L₂) * (Φ₂ 0 - φInPos)) -
          C_L₁ * ((E₁ 0 - E₂ 0) * Φ₂ 0)) ^ 2 / (-4 * E₁ 0 * C_L₁) +
        (E₁ (Fin.last I) * ((C_R₁ - C_R₂) * (Φ₂ (Fin.last I) - φInNeg)) -
          C_R₁ * ((E₁ (Fin.last I) - E₂ (Fin.last I)) * Φ₂ (Fin.last I))) ^ 2 /
          (4 * E₁ (Fin.last I) * C_R₁) := rfl

private lemma memLp_coupled_cell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {N : ℕ}
    (c ΦBar_ref : ℝ) (φMacro : Ω → ℝ) (X : Fin N → Ω → ℝ)
    (hmacro : MemLp (fun ω ↦ ΦBar_ref - φMacro ω) (ENNReal.ofReal 2) P)
    (hX : ∀ k : Fin N, MemLp (X k) (ENNReal.ofReal 2) P) :
    MemLp (fun ω ↦ c - (φMacro ω + (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω)) (ENNReal.ofReal 2) P := by
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hm1 : MemLp (fun ω ↦ (c - ΦBar_ref) + (ΦBar_ref - φMacro ω)) (ENNReal.ofReal 2) P :=
    (memLp_const _).add hmacro
  have hsum_eq' : (∑ k : Fin N, X k) = fun ω ↦ ∑ k : Fin N, X k ω := by ext ω; simp
  have hsum_lp : MemLp (fun ω ↦ ∑ k : Fin N, X k ω) 2 P := by
    rw [← hp2, ← hsum_eq']; exact memLp_finsetSum' Finset.univ fun k _ ↦ hX k
  have hm2 : MemLp (fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω) (ENNReal.ofReal 2) P := by
    rw [hp2]; simpa only [Pi.mul_apply] using hsum_lp.const_mul (N : ℝ)⁻¹
  have hfn_eq : (fun ω ↦ c - (φMacro ω + (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω)) =
      (fun ω ↦ (c - ΦBar_ref) + (ΦBar_ref - φMacro ω)) -
        fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω := by
    ext ω; dsimp only [Pi.sub_apply]; ring
  rw [hfn_eq]
  exact hm1.sub hm2

/-- **Coupled Multi-Step Stochastic-Closure HMMT $L^2(P \otimes \nu)$ Convergence Theorem**:
evaluates `(correlatedMCHMMTOrbitStep sys ω ... ℓ).cellFluxTotal` directly and derives:
1. the $\mathcal{O}(\Delta x_{\max})$ discretization bias from continuous transport + LOQD via
   `discreteLOQD_l2_error_le_maxCellWidth`,
2. the stochastic macro closure-perturbation error via `discreteLOQD_closure_perturbation_l2_le`,
3. the correlated weight sensitivity `σ_w`, and
4. the $\mathcal{O}(N^{-1/2})$ micro Monte Carlo statistical error on the reference particle
   tallies via Rio's inequality. -/
theorem hmmt_coupled_l2_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I N : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hmesh : IsSlabMesh X x)
    (i₀ : Fin N) (sys : CorrelatedMCParticleSystem I N Ω) (ℓ : ℕ)
    {σt σs q EBar_ex : Fin I → ℝ} {E_ex : Fin (I + 1) → ℝ}
    {C_L_ex C_R_ex φInPos jInPos φInNeg jInNeg : ℝ} {φ J_cont J_cont' S_cont : ℝ → ℝ}
    {c_abs σt_max E_min L_J : ℝ}
    (hdx : ∀ i, 0 < cellWidth x i) (hc_abs : 0 < c_abs)
    (habs : ∀ i : Fin I, c_abs ≤ σt i - σs i)
    (hσt : ∀ i : Fin I, 0 < σt i) (hσt_le : ∀ i : Fin I, σt i ≤ σt_max)
    (hσs : ∀ i : Fin I, σs i ≤ σt i)
    (hE : ∀ j : Fin (I + 1), 0 < E_ex j) (hE_min : 0 < E_min)
    (hEBar : ∀ i : Fin I, E_min ≤ EBar_ex i) (hCL : C_L_ex < 0) (hCR : 0 < C_R_ex)
    (hL : 0 ≤ L_J)
    (hφ : ∀ i : Fin I, ContinuousOn φ (Icc (x i.castSucc) (x i.succ)))
    (hJderiv : ∀ i : Fin I, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt J_cont (J_cont' t) (Icc (x i.castSucc) (x i.succ)) t)
    (hJ' : ∀ i : Fin I, ContinuousOn J_cont' (Icc (x i.castSucc) (x i.succ)))
    (hbal_c : ∀ i : Fin I, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      J_cont' t + (σt i - σs i) * φ t = q i)
    (hScont : ∀ i : Fin I, ContinuousOn S_cont (Icc (x i.castSucc) (x i.succ)))
    (hJcont : ∀ i : Fin I, ContinuousOn J_cont (Icc (x i.castSucc) (x i.succ)))
    (hSderiv : ∀ i : Fin I, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt S_cont (-σt i * J_cont t) (Icc (x i.castSucc) (x i.succ)) t)
    (hJlip : ∀ i : Fin I, ∀ t₁ ∈ Icc (x i.castSucc) (x i.succ),
      ∀ t₂ ∈ Icc (x i.castSucc) (x i.succ), |J_cont t₁ - J_cont t₂| ≤ L_J * |t₁ - t₂|)
    (hE_ex : ∀ j : Fin (I + 1), E_ex j * φ (x j) = S_cont (x j))
    (hEBar_ex : ∀ i : Fin I, EBar_ex i * cellAverage φ x i = cellAverage S_cont x i)
    (hBCL_c : J_cont (x 0) = C_L_ex * (φ (x 0) - φInPos) + jInPos)
    (hBCR_c : J_cont (x (Fin.last I)) = C_R_ex * (φ (x (Fin.last I)) - φInNeg) + jInNeg)
    {Φ_ref J_disc_ref : Fin (I + 1) → ℝ} {ΦBar_ref : Fin I → ℝ}
    (hsol_ref : IsDiscreteLOQDSolution x σt σs q EBar_ex E_ex C_L_ex C_R_ex
      φInPos jInPos φInNeg jInNeg Φ_ref J_disc_ref ΦBar_ref)
    (hμ_int : ∀ ω k (i : Fin I), ∀ t ∈ Set.uIcc (x i.castSucc) (x i.succ),
      IntervalIntegrable (fun μ ↦ μ ^ 0 * sys.kernel k ω t μ) volume (-1) 1)
    (ht_int : ∀ ω k (i : Fin I), IntervalIntegrable
      (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * sys.kernel k ω t μ) volume
      (x i.castSucc) (x i.succ))
    {σ : Fin I → ℝ} {E_closure σ_w : ℝ}
    (hXmeas : ∀ k : Fin N, ∀ i : Fin I,
      Measurable (fun ω ↦ sys.weight ΦBar_ref Φ_ref J_disc_ref k ω *
        microCellMoment x (sys.kernel k ω) 0 i))
    (hX : ∀ i : Fin I, ∀ k : Fin N,
      MemLp (fun ω ↦ sys.weight ΦBar_ref Φ_ref J_disc_ref k ω *
        microCellMoment x (sys.kernel k ω) 0 i) (ENNReal.ofReal 2) P)
    (hindep : ∀ i : Fin I, iIndepFun (fun k ω ↦
      sys.weight ΦBar_ref Φ_ref J_disc_ref k ω * microCellMoment x (sys.kernel k ω) 0 i) P)
    (hmean_zero : ∀ i : Fin I, ∀ k : Fin N,
      ∫ ω, sys.weight ΦBar_ref Φ_ref J_disc_ref k ω *
        microCellMoment x (sys.kernel k ω) 0 i ∂P = 0)
    (hbound : ∀ i : Fin I, ∀ k : Fin N,
      (∫ ω, |sys.weight ΦBar_ref Φ_ref J_disc_ref k ω *
        microCellMoment x (sys.kernel k ω) 0 i| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ σ i)
    (hm_macro : ∀ i : Fin I, Measurable (fun ω ↦ (correlatedMCHMMTOrbitStep sys ω x σt σs q
      φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ).cellFluxMacro i))
    (hm_w : ∀ i : Fin I, Measurable (fun ω ↦
      let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (sys.weight ΦBar_ref Φ_ref J_disc_ref k ω -
          sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent k ω) *
          microCellMoment x (sys.kernel k ω) 0 i))
    (hlp_w : ∀ i : Fin I, MemLp (fun ω ↦
      let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (sys.weight ΦBar_ref Φ_ref J_disc_ref k ω -
          sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent k ω) *
          microCellMoment x (sys.kernel k ω) 0 i) (ENNReal.ofReal 2) P)
    (hw_le : (∫ ω : Ω, (∑ i : Fin I, (cellWidth x i / X) *
      |let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
       (N : ℝ)⁻¹ * ∑ k : Fin N,
         (sys.weight ΦBar_ref Φ_ref J_disc_ref k ω -
           sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent k ω) *
           microCellMoment x (sys.kernel k ω) 0 i| ^ (2 : ℝ)) ∂P) ^ (1 / 2 : ℝ) ≤ σ_w)
    (hcp_int : Integrable (fun ω ↦
      let st := correlatedMCHMMTOrbitState sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      closurePerturbEnergy x σt σs φInPos φInNeg E_ex EBar_ex C_L_ex C_R_ex
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        res.edgeFluxMacro res.cellFluxMacro) P)
    (hcp_le : (∫ ω : Ω,
      let st := correlatedMCHMMTOrbitState sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      closurePerturbEnergy x σt σs φInPos φInNeg E_ex EBar_ex C_L_ex C_R_ex
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        res.edgeFluxMacro res.cellFluxMacro ∂P) ≤ E_closure) :
    (∫ ω : Ω, (∑ i : Fin I, (cellWidth x i / X) *
        |cellAverage φ x i - (correlatedMCHMMTOrbitStep sys ω x σt σs q
          φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ).cellFluxTotal i| ^ (2 : ℝ)) ∂P) ^
        (1 / 2 : ℝ) ≤
      (Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6) * maxCellWidth x hmesh.pos +
        Real.sqrt (2 * E_closure / (X * c_abs * E_min)) + σ_w +
        2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ i : Fin I, (cellWidth x i / X) * (σ i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  let ν : Measure (Fin I) := slabCellProbMeasure X x
  have : IsProbabilityMeasure ν := slabCellProbMeasure_isProb hmesh
  let st : Ω → HMMTClosureState I := fun ω ↦
    correlatedMCHMMTOrbitState sys ω x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ
  let res : Ω → HMMTStepResult I := fun ω ↦
    correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ
  let X_ref : Fin N → Fin I → Ω → ℝ := fun k i ω ↦
    sys.weight ΦBar_ref Φ_ref J_disc_ref k ω * microCellMoment x (sys.kernel k ω) 0 i
  let rhs : Ω → ℝ := fun ω ↦ closurePerturbEnergy x σt σs φInPos φInNeg E_ex EBar_ex C_L_ex C_R_ex
    (st ω).edgeEddington (st ω).cellEddington (st ω).leftBC (st ω).rightBC
    (res ω).edgeFluxMacro (res ω).cellFluxMacro
  let W : Ω → Fin I → ℝ := fun ω i ↦
    (N : ℝ)⁻¹ * ∑ k : Fin N,
      (sys.weight ΦBar_ref Φ_ref J_disc_ref k ω -
        sys.weight (res ω).cellFluxMacro (res ω).edgeFluxMacro (res ω).edgeCurrent k ω) *
        microCellMoment x (sys.kernel k ω) 0 i
  have hcp_pt : ∀ ω : Ω,
      (∑ i : Fin I, (cellWidth x i / X) * |ΦBar_ref i - (res ω).cellFluxMacro i| ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) ≤ Real.sqrt (2 * rhs ω / (X * c_abs * E_min)) := fun ω ↦ by
    have hsol_ω := hmmtOrbitStep_isDiscreteLOQDSolution x σt σs q φInPos jInPos φInNeg jInNeg
      hdx hσt hσs (correlatedMCMicroSolve sys ω) ℓ
    exact discreteLOQD_closure_perturbation_l2_le hmesh hc_abs habs hσt hσs hE hE_min hEBar
      hCL hCR hsol_ref hsol_ω le_rfl
  have hcp_sq : ∀ ω : Ω,
      ∑ i : Fin I, (cellWidth x i / X) * |ΦBar_ref i - (res ω).cellFluxMacro i| ^ (2 : ℝ) ≤
        2 * rhs ω / (X * c_abs * E_min) := fun ω ↦ by
    have hpt := hcp_pt ω
    have hnonneg : 0 ≤ ∑ i : Fin I,
        (cellWidth x i / X) * |ΦBar_ref i - (res ω).cellFluxMacro i| ^ (2 : ℝ) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (div_nonneg (hdx i).le hmesh.X_pos.le) (Real.rpow_nonneg (abs_nonneg _) _)
    have hrhs_nonneg : 0 ≤ rhs ω := by
      have hsq := Real.sqrt_nonneg (2 * rhs ω / (X * c_abs * E_min))
      have := (Real.rpow_nonneg hnonneg (1 / 2 : ℝ)).trans hpt
      dsimp only [rhs, closurePerturbEnergy]
      have hden1 : 0 < -4 * E_ex 0 * C_L_ex := by nlinarith [hE 0, hCL]
      have hden2 : 0 < 4 * E_ex (Fin.last I) * C_R_ex := by nlinarith [hE (Fin.last I), hCR]
      refine add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_))
        (div_nonneg (sq_nonneg _) hden1.le)) (div_nonneg (sq_nonneg _) hden2.le)
      exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hσs i)) (hdx i).le)
        (sq_nonneg _)) (lt_of_lt_of_le hE_min (hEBar i)).le
    have hden_pos : 0 < X * c_abs * E_min := mul_pos (mul_pos hmesh.X_pos hc_abs) hE_min
    have hle_sq := pow_le_pow_left₀ (Real.rpow_nonneg hnonneg _) hpt 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one, Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hrhs_nonneg) hden_pos.le)]
      at hle_sq
    exact hle_sq
  have hmacro_lp_i : ∀ i : Fin I,
      MemLp (fun ω ↦ ΦBar_ref i - (res ω).cellFluxMacro i) (ENNReal.ofReal 2) P := fun i ↦ by
    have hmeas : Measurable (fun ω ↦ ΦBar_ref i - (res ω).cellFluxMacro i) :=
      measurable_const.sub (hm_macro i)
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
      memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    have hcwX : 0 < cellWidth x i / X := div_pos (hdx i) hmesh.X_pos
    have hdom : ∀ ω : Ω, ‖(ΦBar_ref i - (res ω).cellFluxMacro i) ^ 2‖ ≤
        (X / cellWidth x i) * (2 * rhs ω / (X * c_abs * E_min)) := fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hterm : (cellWidth x i / X) * |ΦBar_ref i - (res ω).cellFluxMacro i| ^ (2 : ℝ) ≤
          ∑ j : Fin I, (cellWidth x j / X) * |ΦBar_ref j - (res ω).cellFluxMacro j| ^ (2 : ℝ) :=
        Finset.single_le_sum
          (f := fun j : Fin I ↦
            (cellWidth x j / X) * |ΦBar_ref j - (res ω).cellFluxMacro j| ^ (2 : ℝ))
          (fun j _ ↦ mul_nonneg (div_nonneg (hdx j).le hmesh.X_pos.le)
            (Real.rpow_nonneg (abs_nonneg _) _))
          (Finset.mem_univ i)
      have hcomb := hterm.trans (hcp_sq ω)
      rw [Real.rpow_two, sq_abs] at hcomb
      have := mul_le_mul_of_nonneg_left hcomb (div_pos hmesh.X_pos (hdx i)).le
      rwa [← mul_assoc, show (X / cellWidth x i) * (cellWidth x i / X) = 1 by
        field_simp [hmesh.X_pos.ne', (hdx i).ne'], one_mul] at this
    exact Integrable.mono'
      ((hcp_int.const_mul 2 |>.div_const (X * c_abs * E_min)).const_mul (X / cellWidth x i))
      ((hmeas.pow_const 2).aestronglyMeasurable) (ae_of_all P fun ω ↦ by
        simpa [mul_div_assoc] using hdom ω)
  have hmacro_le : (∫ ω : Ω, (∑ i : Fin I, (cellWidth x i / X) *
      |ΦBar_ref i - (res ω).cellFluxMacro i| ^ (2 : ℝ)) ∂P) ^ (1 / 2 : ℝ) ≤
      Real.sqrt (2 * E_closure / (X * c_abs * E_min)) := by
    have hsum_int : Integrable (fun ω : Ω ↦ ∑ i : Fin I, (cellWidth x i / X) *
        |ΦBar_ref i - (res ω).cellFluxMacro i| ^ (2 : ℝ)) P :=
      integrable_finsetSum _ fun i _ ↦ by
        have hml : MemLp (fun ω ↦ ΦBar_ref i - (res ω).cellFluxMacro i) 2 P := by
          rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]; exact hmacro_lp_i i
        simpa only [Real.rpow_two, sq_abs] using hml.integrable_sq.const_mul (cellWidth x i / X)
    have hrhs_int : Integrable (fun ω : Ω ↦ 2 * rhs ω / (X * c_abs * E_min)) P :=
      (hcp_int.const_mul 2).div_const (X * c_abs * E_min)
    have hint_le : ∫ ω : Ω, (∑ i : Fin I, (cellWidth x i / X) *
        |ΦBar_ref i - (res ω).cellFluxMacro i| ^ (2 : ℝ)) ∂P ≤
        2 * E_closure / (X * c_abs * E_min) := by
      calc ∫ ω : Ω, (∑ i : Fin I, (cellWidth x i / X) *
            |ΦBar_ref i - (res ω).cellFluxMacro i| ^ (2 : ℝ)) ∂P
          ≤ ∫ ω : Ω, 2 * rhs ω / (X * c_abs * E_min) ∂P :=
            integral_mono hsum_int hrhs_int hcp_sq
        _ = 2 * (∫ ω : Ω, rhs ω ∂P) / (X * c_abs * E_min) := by
            simp_rw [div_eq_mul_inv, integral_mul_const, integral_const_mul]
        _ ≤ 2 * E_closure / (X * c_abs * E_min) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcp_le (by norm_num))
              (mul_nonneg (mul_nonneg hmesh.X_pos.le hc_abs.le) hE_min.le)
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hint_le
  let f₄ : Ω × Fin I → ℝ := fun z ↦ W z.1 z.2
  have hf₄_lp : MemLp f₄ (ENNReal.ofReal 2) (P.prod ν) :=
    memLp_prod_slabCell hmesh hm_w hlp_w
  let f₀ : Ω × Fin I → ℝ := fun z ↦
    cellAverage φ x z.2 - ((res z.1).cellFluxMacro z.2 + (N : ℝ)⁻¹ * ∑ k : Fin N, X_ref k z.2 z.1)
  have hf₀_meas : ∀ i : Fin I, Measurable (fun ω ↦
      cellAverage φ x i - ((res ω).cellFluxMacro i + (N : ℝ)⁻¹ * ∑ k : Fin N, X_ref k i ω)) :=
    fun i ↦ measurable_const.sub ((hm_macro i).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ hXmeas k i)))
  have hf₀_lp : MemLp f₀ (ENNReal.ofReal 2) (P.prod ν) := by
    refine memLp_prod_slabCell hmesh hf₀_meas fun i ↦ ?_
    exact memLp_coupled_cell (cellAverage φ x i) (ΦBar_ref i)
      (fun ω ↦ (res ω).cellFluxMacro i) (fun k ω ↦ X_ref k i ω) (hmacro_lp_i i) (hX i)
  have hsum_lp := hf₀_lp.add hf₄_lp
  have hsum_int : Integrable (fun z : Ω × Fin I ↦ |(f₀ + f₄) z| ^ (2 : ℝ)) (P.prod ν) := by
    simpa only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2), Real.norm_eq_abs] using
      hsum_lp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have htri : (eLpNorm (f₀ + f₄) (ENNReal.ofReal 2) (P.prod ν)).toReal ≤
      (eLpNorm f₀ (ENNReal.ofReal 2) (P.prod ν)).toReal +
      (eLpNorm f₄ (ENNReal.ofReal 2) (P.prod ν)).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₀_lp.eLpNorm_ne_top,
      hf₄_lp.eLpNorm_ne_top⟩) (eLpNorm_add_le (by norm_num))).trans_eq
      (ENNReal.toReal_add hf₀_lp.eLpNorm_ne_top hf₄_lp.eLpNorm_ne_top)
  have hf₀_rate := hmmt_slabMesh_l2_convergence_rate hmesh i₀ hc_abs habs hσt hσt_le hE hE_min
    hEBar hCL hCR hL hφ hJderiv hJ' hbal_c hScont hJcont hSderiv hJlip hE_ex hEBar_ex hBCL_c hBCR_c
    hsol_ref (φMacro := fun ω ↦ (res ω).cellFluxMacro) hXmeas hX hindep
    (fun i k ↦ by rw [hmean_zero i k, hmean_zero i i₀]) (fun i ↦ hmean_zero i i₀) hbound hm_macro
    hmacro_lp_i hmacro_le
  have hf₀_int : Integrable (fun z : Ω × Fin I ↦ |f₀ z| ^ (2 : ℝ)) (P.prod ν) := by
    simpa only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2), Real.norm_eq_abs] using
      hf₀_lp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hf₀_le : (eLpNorm f₀ (ENNReal.ofReal 2) (P.prod ν)).toReal ≤
      (Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6) * maxCellWidth x hmesh.pos +
        Real.sqrt (2 * E_closure / (X * c_abs * E_min)) +
        2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ i : Fin I, (cellWidth x i / X) * (σ i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_ofReal_two_toReal hf₀_lp.aestronglyMeasurable, integral_prod _ hf₀_int]
    simpa only [ν, integral_slabCellProbMeasure hmesh] using hf₀_rate
  have hf₄_int : Integrable (fun z : Ω × Fin I ↦ |f₄ z| ^ (2 : ℝ)) (P.prod ν) := by
    simpa only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2), Real.norm_eq_abs] using
      hf₄_lp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hf₄_le : (eLpNorm f₄ (ENNReal.ofReal 2) (P.prod ν)).toReal ≤ σ_w := by
    rw [eLpNorm_ofReal_two_toReal hf₄_lp.aestronglyMeasurable, integral_prod _ hf₄_int]
    simpa only [ν, integral_slabCellProbMeasure hmesh] using hw_le
  have hrew : ∀ ω : Ω,
      (∑ i : Fin I, (cellWidth x i / X) *
        |cellAverage φ x i - (res ω).cellFluxTotal i| ^ (2 : ℝ)) =
      ∫ i : Fin I, |(f₀ + f₄) (ω, i)| ^ (2 : ℝ) ∂ν := fun ω ↦ by
    rw [integral_slabCellProbMeasure hmesh]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htot := correlatedMCHMMTOrbitStep_cellFluxTotal sys ω x σt σs q φInPos jInPos φInNeg
      jInNeg hdx hσt hσs ℓ i (hμ_int ω · i) (ht_int ω · i)
    dsimp only at htot
    change (cellWidth x i / X) * |cellAverage φ x i - (res ω).cellFluxTotal i| ^ (2 : ℝ) = _
    rw [htot]
    refine congrArg (fun u ↦ (cellWidth x i / X) * |u| ^ (2 : ℝ)) ?_
    have hsum_diff :
        (N : ℝ)⁻¹ * ∑ k : Fin N,
            sys.weight ΦBar_ref Φ_ref J_disc_ref k ω * microCellMoment x (sys.kernel k ω) 0 i -
          (N : ℝ)⁻¹ * ∑ k : Fin N,
            (sys.weight ΦBar_ref Φ_ref J_disc_ref k ω -
              sys.weight (res ω).cellFluxMacro (res ω).edgeFluxMacro (res ω).edgeCurrent k ω) *
              microCellMoment x (sys.kernel k ω) 0 i =
          (N : ℝ)⁻¹ * ∑ k : Fin N,
            sys.weight (res ω).cellFluxMacro (res ω).edgeFluxMacro (res ω).edgeCurrent k ω *
              microCellMoment x (sys.kernel k ω) 0 i := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp only [Pi.add_apply, f₀, f₄, X_ref, W]
    linarith [hsum_diff]
  calc (∫ ω : Ω, (∑ i : Fin I, (cellWidth x i / X) *
        |cellAverage φ x i - (res ω).cellFluxTotal i| ^ (2 : ℝ)) ∂P) ^ (1 / 2 : ℝ)
      = (eLpNorm (f₀ + f₄) (ENNReal.ofReal 2) (P.prod ν)).toReal := by
          simp_rw [hrew]
          rw [← integral_prod (fun z : Ω × Fin I ↦ |(f₀ + f₄) z| ^ (2 : ℝ)) hsum_int,
            ← eLpNorm_ofReal_two_toReal hsum_lp.aestronglyMeasurable]
    _ ≤ (eLpNorm f₀ (ENNReal.ofReal 2) (P.prod ν)).toReal +
          (eLpNorm f₄ (ENNReal.ofReal 2) (P.prod ν)).toReal := htri
    _ ≤ ((Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6) * maxCellWidth x hmesh.pos +
          Real.sqrt (2 * E_closure / (X * c_abs * E_min)) +
          2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
            (∑ i : Fin I, (cellWidth x i / X) * (σ i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) + σ_w :=
          add_le_add hf₀_le hf₄_le
    _ = (Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6) * maxCellWidth x hmesh.pos +
          Real.sqrt (2 * E_closure / (X * c_abs * E_min)) + σ_w +
          2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
            (∑ i : Fin I, (cellWidth x i / X) * (σ i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by ring

/-- Zone-wise total cross section $\Sigma_t$ on `testProblemUniformMesh k`. -/
@[expose] noncomputable def tpSigmaT (k : ℕ) (j : Fin (20 * 2 ^ k)) : ℝ :=
  testProblemSigmaT (testProblemZone (testProblemUniformMesh k j.castSucc))

/-- Definitional unfolding of `tpSigmaT`. -/
theorem tpSigmaT_def (k : ℕ) (j : Fin (20 * 2 ^ k)) :
    tpSigmaT k j = testProblemSigmaT (testProblemZone (testProblemUniformMesh k j.castSucc)) := rfl

/-- Zone-wise scattering cross section $\Sigma_s$ on `testProblemUniformMesh k`. -/
@[expose] noncomputable def tpSigmaS (k : ℕ) (j : Fin (20 * 2 ^ k)) : ℝ :=
  testProblemSigmaS (testProblemZone (testProblemUniformMesh k j.castSucc))

/-- Definitional unfolding of `tpSigmaS`. -/
theorem tpSigmaS_def (k : ℕ) (j : Fin (20 * 2 ^ k)) :
    tpSigmaS k j = testProblemSigmaS (testProblemZone (testProblemUniformMesh k j.castSucc)) := rfl

/-- Zone-wise distributed source $q$ on `testProblemUniformMesh k`. -/
@[expose] noncomputable def tpQ (k : ℕ) (j : Fin (20 * 2 ^ k)) : ℝ :=
  testProblemQ (testProblemZone (testProblemUniformMesh k j.castSucc))

/-- Definitional unfolding of `tpQ`. -/
theorem tpQ_def (k : ℕ) (j : Fin (20 * 2 ^ k)) :
    tpQ k j = testProblemQ (testProblemZone (testProblemUniformMesh k j.castSucc)) := rfl

/-- Strict positivity of every cell width of `testProblemUniformMesh k`. -/
theorem tp_dx_pos (k : ℕ) (j : Fin (20 * 2 ^ k)) :
    0 < cellWidth (testProblemUniformMesh k) j :=
  cellWidth_pos (isSlabMesh_testProblemUniformMesh k).strictMono j

/-- Strict positivity of `tpSigmaT k j` on `testProblemUniformMesh k`. -/
theorem tp_σt_pos (k : ℕ) (j : Fin (20 * 2 ^ k)) : 0 < tpSigmaT k j := by
  rw [tpSigmaT_def]
  generalize testProblemZone (testProblemUniformMesh k j.castSucc) = z
  fin_cases z <;> norm_num [testProblemSigmaT_def]

/-- Admissibility `tpSigmaS k j ≤ tpSigmaT k j` on `testProblemUniformMesh k`. -/
theorem tp_σs_le (k : ℕ) (j : Fin (20 * 2 ^ k)) : tpSigmaS k j ≤ tpSigmaT k j := by
  rw [tpSigmaS_def, tpSigmaT_def]
  generalize testProblemZone (testProblemUniformMesh k j.castSucc) = z
  fin_cases z <;> norm_num [testProblemSigmaT_def, testProblemSigmaS_def]

/-- Specialization of `hmmt_coupled_l2_convergence_rate` to the Section 5 test-problem uniform
mesh `testProblemUniformMesh k`, deriving `maxCellWidth = 2 ^ (-k)`, `c_abs = 1 / 5`, and
`σt_max = 5` directly from Table 1 cross sections. -/
theorem testProblem_coupled_l2_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (k : ℕ) {N : ℕ} (i₀ : Fin N)
    (sys : CorrelatedMCParticleSystem (20 * 2 ^ k) N Ω) (ℓ : ℕ)
    {EBar_ex : Fin (20 * 2 ^ k) → ℝ} {E_ex : Fin (20 * 2 ^ k + 1) → ℝ}
    {C_L_ex C_R_ex φInPos jInPos φInNeg jInNeg : ℝ} {φ J_cont J_cont' S_cont : ℝ → ℝ}
    {E_min L_J : ℝ}
    (hE : ∀ j, 0 < E_ex j) (hE_min : 0 < E_min) (hEBar : ∀ i, E_min ≤ EBar_ex i)
    (hCL : C_L_ex < 0) (hCR : 0 < C_R_ex) (hL : 0 ≤ L_J)
    (hφ : ∀ i : Fin (20 * 2 ^ k), ContinuousOn φ
      (Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ)))
    (hJderiv : ∀ i : Fin (20 * 2 ^ k),
      ∀ t ∈ Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ),
      HasDerivWithinAt J_cont (J_cont' t)
        (Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ)) t)
    (hJ' : ∀ i : Fin (20 * 2 ^ k), ContinuousOn J_cont'
      (Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ)))
    (hbal_c : ∀ i : Fin (20 * 2 ^ k),
      ∀ t ∈ Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ),
      J_cont' t + (tpSigmaT k i - tpSigmaS k i) * φ t = tpQ k i)
    (hScont : ∀ i : Fin (20 * 2 ^ k), ContinuousOn S_cont
      (Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ)))
    (hJcont : ∀ i : Fin (20 * 2 ^ k), ContinuousOn J_cont
      (Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ)))
    (hSderiv : ∀ i : Fin (20 * 2 ^ k),
      ∀ t ∈ Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ),
      HasDerivWithinAt S_cont (-tpSigmaT k i * J_cont t)
        (Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ)) t)
    (hJlip : ∀ i : Fin (20 * 2 ^ k),
      ∀ t₁ ∈ Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ),
      ∀ t₂ ∈ Icc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ),
      |J_cont t₁ - J_cont t₂| ≤ L_J * |t₁ - t₂|)
    (hE_ex : ∀ j : Fin (20 * 2 ^ k + 1), E_ex j * φ (testProblemUniformMesh k j) =
      S_cont (testProblemUniformMesh k j))
    (hEBar_ex : ∀ i : Fin (20 * 2 ^ k),
      EBar_ex i * cellAverage φ (testProblemUniformMesh k) i =
        cellAverage S_cont (testProblemUniformMesh k) i)
    (hBCL_c : J_cont (testProblemUniformMesh k 0) =
      C_L_ex * (φ (testProblemUniformMesh k 0) - φInPos) + jInPos)
    (hBCR_c : J_cont (testProblemUniformMesh k (Fin.last (20 * 2 ^ k))) =
      C_R_ex * (φ (testProblemUniformMesh k (Fin.last (20 * 2 ^ k))) - φInNeg) + jInNeg)
    {Φ_ref J_disc_ref : Fin (20 * 2 ^ k + 1) → ℝ} {ΦBar_ref : Fin (20 * 2 ^ k) → ℝ}
    (hsol_ref : IsDiscreteLOQDSolution (testProblemUniformMesh k) (tpSigmaT k) (tpSigmaS k) (tpQ k)
      EBar_ex E_ex C_L_ex C_R_ex φInPos jInPos φInNeg jInNeg Φ_ref J_disc_ref ΦBar_ref)
    (hμ_int : ∀ ω m (i : Fin (20 * 2 ^ k)),
      ∀ t ∈ Set.uIcc (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ),
      IntervalIntegrable (fun μ ↦ μ ^ 0 * sys.kernel m ω t μ) volume (-1) 1)
    (ht_int : ∀ ω m (i : Fin (20 * 2 ^ k)), IntervalIntegrable
      (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * sys.kernel m ω t μ) volume
      (testProblemUniformMesh k i.castSucc) (testProblemUniformMesh k i.succ))
    {σ : Fin (20 * 2 ^ k) → ℝ} {E_closure σ_w : ℝ}
    (hXmeas : ∀ m : Fin N, ∀ i : Fin (20 * 2 ^ k),
      Measurable (fun ω ↦ sys.weight ΦBar_ref Φ_ref J_disc_ref m ω *
        microCellMoment (testProblemUniformMesh k) (sys.kernel m ω) 0 i))
    (hX : ∀ i : Fin (20 * 2 ^ k), ∀ m : Fin N,
      MemLp (fun ω ↦ sys.weight ΦBar_ref Φ_ref J_disc_ref m ω *
        microCellMoment (testProblemUniformMesh k) (sys.kernel m ω) 0 i) (ENNReal.ofReal 2) P)
    (hindep : ∀ i : Fin (20 * 2 ^ k), iIndepFun (fun m ω ↦
      sys.weight ΦBar_ref Φ_ref J_disc_ref m ω *
        microCellMoment (testProblemUniformMesh k) (sys.kernel m ω) 0 i) P)
    (hmean_zero : ∀ i : Fin (20 * 2 ^ k), ∀ m : Fin N,
      ∫ ω, sys.weight ΦBar_ref Φ_ref J_disc_ref m ω *
        microCellMoment (testProblemUniformMesh k) (sys.kernel m ω) 0 i ∂P = 0)
    (hbound : ∀ i : Fin (20 * 2 ^ k), ∀ m : Fin N,
      (∫ ω, |sys.weight ΦBar_ref Φ_ref J_disc_ref m ω *
        microCellMoment (testProblemUniformMesh k) (sys.kernel m ω) 0 i| ^ (2 : ℝ) ∂P) ^
        (1 / 2 : ℝ) ≤ σ i)
    (hm_macro : ∀ i : Fin (20 * 2 ^ k), Measurable (fun ω ↦
      (correlatedMCHMMTOrbitStep sys ω (testProblemUniformMesh k) (tpSigmaT k) (tpSigmaS k)
        (tpQ k) φInPos jInPos φInNeg jInNeg (tp_dx_pos k) (tp_σt_pos k) (tp_σs_le k)
        ℓ).cellFluxMacro i))
    (hm_w : ∀ i : Fin (20 * 2 ^ k), Measurable (fun ω ↦
      let res := correlatedMCHMMTOrbitStep sys ω (testProblemUniformMesh k)
        (tpSigmaT k) (tpSigmaS k) (tpQ k) φInPos jInPos φInNeg jInNeg
        (tp_dx_pos k) (tp_σt_pos k) (tp_σs_le k) ℓ
      (N : ℝ)⁻¹ * ∑ m : Fin N,
        (sys.weight ΦBar_ref Φ_ref J_disc_ref m ω -
          sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent m ω) *
          microCellMoment (testProblemUniformMesh k) (sys.kernel m ω) 0 i))
    (hlp_w : ∀ i : Fin (20 * 2 ^ k), MemLp (fun ω ↦
      let res := correlatedMCHMMTOrbitStep sys ω (testProblemUniformMesh k)
        (tpSigmaT k) (tpSigmaS k) (tpQ k) φInPos jInPos φInNeg jInNeg
        (tp_dx_pos k) (tp_σt_pos k) (tp_σs_le k) ℓ
      (N : ℝ)⁻¹ * ∑ m : Fin N,
        (sys.weight ΦBar_ref Φ_ref J_disc_ref m ω -
          sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent m ω) *
          microCellMoment (testProblemUniformMesh k) (sys.kernel m ω) 0 i) (ENNReal.ofReal 2) P)
    (hw_le : (∫ ω : Ω, (∑ i : Fin (20 * 2 ^ k), (cellWidth (testProblemUniformMesh k) i / 20) *
      |let res := correlatedMCHMMTOrbitStep sys ω (testProblemUniformMesh k)
        (tpSigmaT k) (tpSigmaS k) (tpQ k) φInPos jInPos φInNeg jInNeg
        (tp_dx_pos k) (tp_σt_pos k) (tp_σs_le k) ℓ
       (N : ℝ)⁻¹ * ∑ m : Fin N,
         (sys.weight ΦBar_ref Φ_ref J_disc_ref m ω -
           sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent m ω) *
           microCellMoment (testProblemUniformMesh k) (sys.kernel m ω) 0 i| ^ (2 : ℝ)) ∂P) ^
        (1 / 2 : ℝ) ≤ σ_w)
    (hcp_int : Integrable (fun ω ↦
      let st := correlatedMCHMMTOrbitState sys ω (testProblemUniformMesh k)
        (tpSigmaT k) (tpSigmaS k) (tpQ k) φInPos jInPos φInNeg jInNeg
        (tp_dx_pos k) (tp_σt_pos k) (tp_σs_le k) ℓ
      let res := correlatedMCHMMTOrbitStep sys ω (testProblemUniformMesh k)
        (tpSigmaT k) (tpSigmaS k) (tpQ k) φInPos jInPos φInNeg jInNeg
        (tp_dx_pos k) (tp_σt_pos k) (tp_σs_le k) ℓ
      closurePerturbEnergy (testProblemUniformMesh k) (tpSigmaT k) (tpSigmaS k) φInPos φInNeg
        E_ex EBar_ex C_L_ex C_R_ex st.edgeEddington st.cellEddington st.leftBC st.rightBC
        res.edgeFluxMacro res.cellFluxMacro) P)
    (hcp_le : (∫ ω : Ω,
      let st := correlatedMCHMMTOrbitState sys ω (testProblemUniformMesh k)
        (tpSigmaT k) (tpSigmaS k) (tpQ k) φInPos jInPos φInNeg jInNeg
        (tp_dx_pos k) (tp_σt_pos k) (tp_σs_le k) ℓ
      let res := correlatedMCHMMTOrbitStep sys ω (testProblemUniformMesh k)
        (tpSigmaT k) (tpSigmaS k) (tpQ k) φInPos jInPos φInNeg jInNeg
        (tp_dx_pos k) (tp_σt_pos k) (tp_σs_le k) ℓ
      closurePerturbEnergy (testProblemUniformMesh k) (tpSigmaT k) (tpSigmaS k) φInPos φInNeg
        E_ex EBar_ex C_L_ex C_R_ex st.edgeEddington st.cellEddington st.leftBC st.rightBC
        res.edgeFluxMacro res.cellFluxMacro ∂P) ≤ E_closure) :
    (∫ ω : Ω, (∑ i : Fin (20 * 2 ^ k),
        (cellWidth (testProblemUniformMesh k) i / 20) *
          |cellAverage φ (testProblemUniformMesh k) i -
            (correlatedMCHMMTOrbitStep sys ω (testProblemUniformMesh k)
              (tpSigmaT k) (tpSigmaS k) (tpQ k) φInPos jInPos φInNeg jInNeg
              (tp_dx_pos k) (tp_σt_pos k) (tp_σs_le k) ℓ).cellFluxTotal i| ^ (2 : ℝ)) ∂P) ^
        (1 / 2 : ℝ) ≤
      (Real.sqrt (5 / ((1 / 5 : ℝ) * E_min)) * L_J / 6) * (2 : ℝ) ^ (-(k : ℤ)) +
        Real.sqrt (2 * E_closure / (20 * (1 / 5 : ℝ) * E_min)) + σ_w +
        2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ i : Fin (20 * 2 ^ k),
            (cellWidth (testProblemUniformMesh k) i / 20) * (σ i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have habs : ∀ j : Fin (20 * 2 ^ k), (1 / 5 : ℝ) ≤ tpSigmaT k j - tpSigmaS k j := fun j ↦ by
    dsimp only [tpSigmaT, tpSigmaS]
    generalize testProblemZone (testProblemUniformMesh k j.castSucc) = z
    fin_cases z <;> norm_num [testProblemSigmaT_def, testProblemSigmaS_def]
  have hσt_le : ∀ j : Fin (20 * 2 ^ k), tpSigmaT k j ≤ 5 := fun j ↦ by
    dsimp only [tpSigmaT]
    generalize testProblemZone (testProblemUniformMesh k j.castSucc) = z
    fin_cases z <;> norm_num [testProblemSigmaT_def]
  have hrate := hmmt_coupled_l2_convergence_rate (isSlabMesh_testProblemUniformMesh k) i₀ sys ℓ
    (c_abs := 1 / 5) (σt_max := 5) (tp_dx_pos k) (by norm_num) habs (tp_σt_pos k) hσt_le
    (tp_σs_le k) hE hE_min hEBar hCL hCR hL hφ hJderiv hJ' hbal_c hScont hJcont hSderiv hJlip
    hE_ex hEBar_ex hBCL_c hBCR_c hsol_ref hμ_int ht_int hXmeas hX hindep hmean_zero hbound
    hm_macro hm_w hlp_w hw_le hcp_int hcp_le
  rwa [maxCellWidth_testProblemUniformMesh k] at hrate

/-- **Coupled Multi-Step Stochastic-Macro MSE Advantage**: evaluates `(correlatedMCHMMTOrbitStep
sys ω ... ℓ).cellFluxTotal i` directly, deriving the $V_{\mathrm{micro}}/N$ scaling via
`sampleAvg_mse_eq_div` on the reference particle tallies and the macro closure-fluctuation bound via
`discreteLOQD_closure_perturbation_l2_le` without collapsing `1/N` or hiding `φMacro` inside an
unscaled `V_hmmt`. -/
theorem hmmt_coupled_mse_lt_mc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I N : ℕ} (hN : 0 < N) {x : Fin (I + 1) → ℝ}
    (sys : CorrelatedMCParticleSystem I N Ω) (ℓ : ℕ) (i : Fin I)
    {σt σs q EBar_ex : Fin I → ℝ} {E_ex : Fin (I + 1) → ℝ}
    {C_L_ex C_R_ex φInPos jInPos φInNeg jInNeg : ℝ}
    {c_abs E_min : ℝ}
    (hdx : ∀ j, 0 < cellWidth x j) (hc_abs : 0 < c_abs)
    (habs : ∀ j : Fin I, c_abs ≤ σt j - σs j)
    (hσt : ∀ j : Fin I, 0 < σt j) (hσs : ∀ j : Fin I, σs j ≤ σt j)
    (hE : ∀ j : Fin (I + 1), 0 < E_ex j) (hE_min : 0 < E_min)
    (hEBar : ∀ j : Fin I, E_min ≤ EBar_ex j) (hCL : C_L_ex < 0) (hCR : 0 < C_R_ex)
    {Φ_ref J_disc_ref : Fin (I + 1) → ℝ} {ΦBar_ref : Fin I → ℝ}
    (hsol_ref : IsDiscreteLOQDSolution x σt σs q EBar_ex E_ex C_L_ex C_R_ex
      φInPos jInPos φInNeg jInNeg Φ_ref J_disc_ref ΦBar_ref)
    (hμ_int : ∀ ω k, ∀ t ∈ Set.uIcc (x i.castSucc) (x i.succ),
      IntervalIntegrable (fun μ ↦ μ ^ 0 * sys.kernel k ω t μ) volume (-1) 1)
    (ht_int : ∀ ω k, IntervalIntegrable
      (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * sys.kernel k ω t μ) volume (x i.castSucc) (x i.succ))
    {X_mc : Fin N → Ω → ℝ} {φExact mH V_mc E_closure V_w V_micro : ℝ}
    (hXmc : ∀ k, MemLp (X_mc k) (ENNReal.ofReal 2) P) (hindMC : iIndepFun X_mc P)
    (hmeanMC : ∀ k, ∫ ω, X_mc k ω ∂P = φExact)
    (hvarMC : ∀ k, ∫ ω, (X_mc k ω - φExact) ^ 2 ∂P = V_mc)
    (hX_ref : ∀ k, MemLp (fun ω ↦ sys.weight ΦBar_ref Φ_ref J_disc_ref k ω *
      microCellMoment x (sys.kernel k ω) 0 i) (ENNReal.ofReal 2) P)
    (hind_ref : iIndepFun (fun k ω ↦ sys.weight ΦBar_ref Φ_ref J_disc_ref k ω *
      microCellMoment x (sys.kernel k ω) 0 i) P)
    (hmean_ref : ∀ k, ∫ ω, sys.weight ΦBar_ref Φ_ref J_disc_ref k ω *
      microCellMoment x (sys.kernel k ω) 0 i ∂P = mH)
    (hvar_ref : ∀ k, ∫ ω, (sys.weight ΦBar_ref Φ_ref J_disc_ref k ω *
      microCellMoment x (sys.kernel k ω) 0 i - mH) ^ 2 ∂P = V_micro)
    (hm_macro : Measurable (fun ω ↦ (correlatedMCHMMTOrbitStep sys ω x σt σs q
      φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ).cellFluxMacro i))
    (hlp_w : MemLp (fun ω ↦
      let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent k ω -
          sys.weight ΦBar_ref Φ_ref J_disc_ref k ω) *
          microCellMoment x (sys.kernel k ω) 0 i) (ENNReal.ofReal 2) P)
    (hvar_w : ∫ ω,
      (let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent k ω -
          sys.weight ΦBar_ref Φ_ref J_disc_ref k ω) *
          microCellMoment x (sys.kernel k ω) 0 i) ^ 2 ∂P ≤ V_w)
    (hcp_int : Integrable (fun ω ↦
      let st := correlatedMCHMMTOrbitState sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      closurePerturbEnergy x σt σs φInPos φInNeg E_ex EBar_ex C_L_ex C_R_ex
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        res.edgeFluxMacro res.cellFluxMacro) P)
    (hcp_le : (∫ ω : Ω,
      let st := correlatedMCHMMTOrbitState sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs ℓ
      closurePerturbEnergy x σt σs φInPos φInNeg E_ex EBar_ex C_L_ex C_R_ex
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        res.edgeFluxMacro res.cellFluxMacro ∂P) ≤ E_closure)
    (hred : 2 * (φExact - (ΦBar_ref i + mH)) ^ 2 +
        6 * (2 * E_closure / (cellWidth x i * c_abs * E_min) + V_w + V_micro / (N : ℝ)) <
      V_mc / (N : ℝ)) :
    ∫ ω, (φExact - (correlatedMCHMMTOrbitStep sys ω x σt σs q
        φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ).cellFluxTotal i) ^ 2 ∂P <
      ∫ ω, (φExact - (N : ℝ)⁻¹ * ∑ k, X_mc k ω) ^ 2 ∂P := by
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hmc_mse := sampleAvg_mse_eq_div hN hXmc hindMC hmeanMC hvarMC
  let st : Ω → HMMTClosureState I := fun ω ↦
    correlatedMCHMMTOrbitState sys ω x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ
  let res : Ω → HMMTStepResult I := fun ω ↦
    correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ
  let X_ref : Fin N → Ω → ℝ := fun k ω ↦
    sys.weight ΦBar_ref Φ_ref J_disc_ref k ω * microCellMoment x (sys.kernel k ω) 0 i
  have hh_var := sampleAvg_mse_eq_div hN hX_ref hind_ref hmean_ref hvar_ref
  let rhs : Ω → ℝ := fun ω ↦ closurePerturbEnergy x σt σs φInPos φInNeg E_ex EBar_ex C_L_ex C_R_ex
    (st ω).edgeEddington (st ω).cellEddington (st ω).leftBC (st ω).rightBC
    (res ω).edgeFluxMacro (res ω).cellFluxMacro
  let Z₁ : Ω → ℝ := fun ω ↦ (res ω).cellFluxMacro i - ΦBar_ref i
  let Z₂ : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
    (sys.weight (res ω).cellFluxMacro (res ω).edgeFluxMacro (res ω).edgeCurrent k ω -
      sys.weight ΦBar_ref Φ_ref J_disc_ref k ω) * microCellMoment x (sys.kernel k ω) 0 i
  let Z₃ : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, X_ref k ω - mH
  let b : ℝ := φExact - (ΦBar_ref i + mH)
  have hZ₁_pt : ∀ ω : Ω, (Z₁ ω) ^ 2 ≤ 2 * rhs ω / (cellWidth x i * c_abs * E_min) := fun ω ↦ by
    have hsol_ω := hmmtOrbitStep_isDiscreteLOQDSolution x σt σs q φInPos jInPos φInNeg jInNeg
      hdx hσt hσs (correlatedMCMicroSolve sys ω) ℓ
    have hcp := discreteLOQD_closure_perturbation_bound hdx hσt hσs hE
      (fun j ↦ lt_of_lt_of_le hE_min (hEBar j)) hCL hCR hsol_ref hsol_ω
    change (1 / 2 : ℝ) * ∑ j : Fin I, (σt j - σs j) * cellWidth x j * EBar_ex j *
        (ΦBar_ref j - (res ω).cellFluxMacro j) ^ 2 ≤ rhs ω at hcp
    have hcE : 0 < c_abs * E_min := mul_pos hc_abs hE_min
    have hterm : (1 / 2 : ℝ) * (c_abs * cellWidth x i * E_min * (Z₁ ω) ^ 2) ≤ rhs ω := by
      have h1 : (1 / 2 : ℝ) * (c_abs * cellWidth x i * E_min * (Z₁ ω) ^ 2) ≤
          (1 / 2 : ℝ) * ((σt i - σs i) * cellWidth x i * EBar_ex i *
            (ΦBar_ref i - (res ω).cellFluxMacro i) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hce : c_abs * E_min ≤ (σt i - σs i) * EBar_ex i :=
          mul_le_mul (habs i) (hEBar i) hE_min.le (le_trans hc_abs.le (habs i))
        calc c_abs * cellWidth x i * E_min * (Z₁ ω) ^ 2
            = (c_abs * E_min) * (cellWidth x i * (ΦBar_ref i - (res ω).cellFluxMacro i) ^ 2) := by
                dsimp only [Z₁]; ring
          _ ≤ ((σt i - σs i) * EBar_ex i) *
                (cellWidth x i * (ΦBar_ref i - (res ω).cellFluxMacro i) ^ 2) :=
                mul_le_mul_of_nonneg_right hce (mul_nonneg (hdx i).le (sq_nonneg _))
          _ = (σt i - σs i) * cellWidth x i * EBar_ex i *
                (ΦBar_ref i - (res ω).cellFluxMacro i) ^ 2 := by ring
      have h2 : (1 / 2 : ℝ) * ((σt i - σs i) * cellWidth x i * EBar_ex i *
            (ΦBar_ref i - (res ω).cellFluxMacro i) ^ 2) ≤
          (1 / 2 : ℝ) * ∑ j : Fin I, (σt j - σs j) * cellWidth x j * EBar_ex j *
            (ΦBar_ref j - (res ω).cellFluxMacro j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun j : Fin I ↦ (σt j - σs j) * cellWidth x j * EBar_ex j *
            (ΦBar_ref j - (res ω).cellFluxMacro j) ^ 2)
          (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hσs j)) (hdx j).le)
            (lt_of_lt_of_le hE_min (hEBar j)).le) (sq_nonneg _))
          (Finset.mem_univ i)) (by norm_num)
      exact (h1.trans h2).trans hcp
    have hden : 0 < cellWidth x i * c_abs * E_min := mul_pos (mul_pos (hdx i) hc_abs) hE_min
    rw [le_div_iff₀ hden]
    linarith
  have hZ₁_lp : MemLp Z₁ 2 P := by
    have hmeas : Measurable Z₁ := hm_macro.sub measurable_const
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    exact Integrable.mono' ((hcp_int.const_mul 2).div_const (cellWidth x i * c_abs * E_min))
      (hmeas.pow_const 2).aestronglyMeasurable (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hZ₁_pt ω)
  have hZ₂_lp : MemLp Z₂ 2 P := by rw [← hp2]; exact hlp_w
  have hsum_eq : (∑ k : Fin N, X_ref k) = fun ω ↦ ∑ k : Fin N, X_ref k ω := by ext ω; simp
  have hsum_lp : MemLp (fun ω ↦ ∑ k : Fin N, X_ref k ω) 2 P := by
    rw [← hp2, ← hsum_eq]; exact memLp_finsetSum' Finset.univ fun k _ ↦ hX_ref k
  have hZ₃_lp : MemLp Z₃ 2 P := by
    have havg : MemLp (fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, X_ref k ω) 2 P := by
      simpa only [Pi.mul_apply] using hsum_lp.const_mul (N : ℝ)⁻¹
    have havg' : MemLp (fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, X_ref k ω) (ENNReal.ofReal 2) P := by
      rw [hp2]; exact havg
    rw [← hp2]; exact havg'.sub (memLp_const mH)
  have hZ_lp : MemLp (fun ω ↦ Z₁ ω + Z₂ ω + Z₃ ω) 2 P := (hZ₁_lp.add hZ₂_lp).add hZ₃_lp
  have h1_int : Integrable (fun ω ↦ 2 * b ^ 2) P := integrable_const _
  have hZ_sq_pt : ∀ ω : Ω, (φExact - (res ω).cellFluxTotal i) ^ 2 ≤
      2 * b ^ 2 + 6 * ((Z₁ ω) ^ 2 + (Z₂ ω) ^ 2 + (Z₃ ω) ^ 2) := fun ω ↦ by
    have htot := correlatedMCHMMTOrbitStep_cellFluxTotal sys ω x σt σs q φInPos jInPos φInNeg
      jInNeg hdx hσt hσs ℓ i (hμ_int ω ·) (ht_int ω ·)
    dsimp only at htot
    have herr : φExact - (res ω).cellFluxTotal i = b - (Z₁ ω + Z₂ ω + Z₃ ω) := by
      rw [htot]
      have hsum_spl :
          (N : ℝ)⁻¹ * ∑ k : Fin N,
              sys.weight (res ω).cellFluxMacro (res ω).edgeFluxMacro (res ω).edgeCurrent k ω *
                microCellMoment x (sys.kernel k ω) 0 i =
            (N : ℝ)⁻¹ * ∑ k : Fin N,
              (sys.weight (res ω).cellFluxMacro (res ω).edgeFluxMacro (res ω).edgeCurrent k ω -
                sys.weight ΦBar_ref Φ_ref J_disc_ref k ω) *
                microCellMoment x (sys.kernel k ω) 0 i +
              (N : ℝ)⁻¹ * ∑ k : Fin N, X_ref k ω := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [X_ref]; ring
      dsimp only [b, Z₁, Z₂, Z₃]
      linarith [hsum_spl]
    rw [herr]
    nlinarith [sq_nonneg (b + (Z₁ ω + Z₂ ω + Z₃ ω)),
      sq_nonneg (Z₁ ω - Z₂ ω), sq_nonneg (Z₂ ω - Z₃ ω), sq_nonneg (Z₃ ω - Z₁ ω)]
  have hlhs_int : Integrable (fun ω ↦ (φExact - (res ω).cellFluxTotal i) ^ 2) P := by
    have : MemLp (fun ω ↦ φExact - (res ω).cellFluxTotal i) 2 P := by
      have hpt : (fun ω ↦ φExact - (res ω).cellFluxTotal i) =
          fun ω ↦ b - (Z₁ ω + Z₂ ω + Z₃ ω) := funext fun ω ↦ by
        have htot := correlatedMCHMMTOrbitStep_cellFluxTotal sys ω x σt σs q φInPos jInPos φInNeg
          jInNeg hdx hσt hσs ℓ i (hμ_int ω ·) (ht_int ω ·)
        dsimp only at htot; change φExact - (res ω).cellFluxTotal i = _; rw [htot]
        have hsum_spl :
            (N : ℝ)⁻¹ * ∑ k : Fin N,
                sys.weight (res ω).cellFluxMacro (res ω).edgeFluxMacro (res ω).edgeCurrent k ω *
                  microCellMoment x (sys.kernel k ω) 0 i =
              (N : ℝ)⁻¹ * ∑ k : Fin N,
                (sys.weight (res ω).cellFluxMacro (res ω).edgeFluxMacro (res ω).edgeCurrent k ω -
                  sys.weight ΦBar_ref Φ_ref J_disc_ref k ω) *
                  microCellMoment x (sys.kernel k ω) 0 i +
                (N : ℝ)⁻¹ * ∑ k : Fin N, X_ref k ω := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [X_ref]; ring
        dsimp only [b, Z₁, Z₂, Z₃]; linarith [hsum_spl]
      rw [hpt]; exact (memLp_const b).sub hZ_lp
    exact this.integrable_sq
  have hrhs_int : Integrable (fun ω ↦ 2 * b ^ 2 + 6 * ((Z₁ ω) ^ 2 + (Z₂ ω) ^ 2 + (Z₃ ω) ^ 2)) P :=
    h1_int.add (((hZ₁_lp.integrable_sq.add hZ₂_lp.integrable_sq).add
      hZ₃_lp.integrable_sq).const_mul 6)
  have hZ₁_var : ∫ ω, (Z₁ ω) ^ 2 ∂P ≤ 2 * E_closure / (cellWidth x i * c_abs * E_min) := by
    calc ∫ ω, (Z₁ ω) ^ 2 ∂P
        ≤ ∫ ω, 2 * rhs ω / (cellWidth x i * c_abs * E_min) ∂P :=
          integral_mono hZ₁_lp.integrable_sq
            ((hcp_int.const_mul 2).div_const (cellWidth x i * c_abs * E_min)) hZ₁_pt
      _ = 2 * (∫ ω, rhs ω ∂P) / (cellWidth x i * c_abs * E_min) := by
          simp_rw [div_eq_mul_inv, integral_mul_const, integral_const_mul]
      _ ≤ 2 * E_closure / (cellWidth x i * c_abs * E_min) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcp_le (by norm_num))
            (mul_nonneg (mul_nonneg (hdx i).le hc_abs.le) hE_min.le)
  have hZ₃_var : ∫ ω, (Z₃ ω) ^ 2 ∂P = V_micro / (N : ℝ) := by
    rw [show (fun ω ↦ (Z₃ ω) ^ 2) = fun ω ↦ (mH - (N : ℝ)⁻¹ * ∑ k, X_ref k ω) ^ 2 from
      funext fun ω ↦ by dsimp only [Z₃]; ring, hh_var]
  have hZ_sum_var : ∫ ω, (Z₁ ω) ^ 2 + (Z₂ ω) ^ 2 + (Z₃ ω) ^ 2 ∂P ≤
      2 * E_closure / (cellWidth x i * c_abs * E_min) + V_w + V_micro / (N : ℝ) := by
    have hadd12 : (∫ ω, (Z₁ ω) ^ 2 + (Z₂ ω) ^ 2 + (Z₃ ω) ^ 2 ∂P) =
        (∫ ω, (Z₁ ω) ^ 2 ∂P) + (∫ ω, (Z₂ ω) ^ 2 ∂P) + ∫ ω, (Z₃ ω) ^ 2 ∂P := by
      rw [integral_add (f := fun ω ↦ (Z₁ ω) ^ 2 + (Z₂ ω) ^ 2) (g := fun ω ↦ (Z₃ ω) ^ 2)
          (hZ₁_lp.integrable_sq.add hZ₂_lp.integrable_sq) hZ₃_lp.integrable_sq,
        integral_add (f := fun ω ↦ (Z₁ ω) ^ 2) (g := fun ω ↦ (Z₂ ω) ^ 2)
          hZ₁_lp.integrable_sq hZ₂_lp.integrable_sq]
    rw [hadd12, hZ₃_var]
    have h2 : ∫ ω, (Z₂ ω) ^ 2 ∂P ≤ V_w := hvar_w
    linarith [hZ₁_var, h2]
  have htot_le : ∫ ω, (φExact - (res ω).cellFluxTotal i) ^ 2 ∂P ≤
      2 * b ^ 2 + 6 * (2 * E_closure / (cellWidth x i * c_abs * E_min) +
        V_w + V_micro / (N : ℝ)) := by
    calc ∫ ω, (φExact - (res ω).cellFluxTotal i) ^ 2 ∂P
        ≤ ∫ ω, 2 * b ^ 2 + 6 * ((Z₁ ω) ^ 2 + (Z₂ ω) ^ 2 + (Z₃ ω) ^ 2) ∂P :=
          integral_mono hlhs_int hrhs_int hZ_sq_pt
      _ = 2 * b ^ 2 + 6 * ∫ ω, (Z₁ ω) ^ 2 + (Z₂ ω) ^ 2 + (Z₃ ω) ^ 2 ∂P := by
          rw [integral_add (f := fun _ ↦ 2 * b ^ 2)
              (g := fun ω ↦ 6 * ((Z₁ ω) ^ 2 + (Z₂ ω) ^ 2 + (Z₃ ω) ^ 2)) h1_int
              (((hZ₁_lp.integrable_sq.add hZ₂_lp.integrable_sq).add
                hZ₃_lp.integrable_sq).const_mul 6),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      _ ≤ 2 * b ^ 2 + 6 * (2 * E_closure / (cellWidth x i * c_abs * E_min) +
            V_w + V_micro / (N : ℝ)) := by
          linarith [hZ_sum_var]
  rw [hmc_mse]
  exact lt_of_le_of_lt htot_le hred

end ResultsAnalysis

end Papers.arxiv_2607_01346
