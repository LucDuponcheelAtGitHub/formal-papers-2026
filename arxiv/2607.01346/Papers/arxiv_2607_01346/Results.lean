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
public import Papers.arxiv_2607_01346.Continuous
public import Papers.arxiv_2607_01346.Convergence
public import Papers.arxiv_2607_01346.Discretization
public import Papers.arxiv_2607_01346.Iteration
public import Papers.arxiv_2607_01346.LOQDStability

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed Inflow Bridge and Non-$P_1$ / Multi-Step Convergence Witnesses

Re-exports Section 5 test-problem, FOM, and derived convergence/MSE theorems from
`Papers.arxiv_2607_01346.Convergence`, and provides non-vacuity and non-$P_1$ witnesses for the
continuous, discrete fixed-point, multi-step Algorithm 1, and coupled stochastic-closure systems:

1. **Signed incoming boundary integral bridge** (`inflowFluxNeg_eq_neg_integral`,
   `inflowCurrentNeg_eq_neg_integral`).
2. **Non-$P_1$ continuous and discrete witnesses** (`nonP1Slab_isSlabTransportSolution`,
   `nonP1Slab_isSlabMMTSolution`, `nonP1_hmmtStep_fixedPoint_and_balance`).
3. **Convergence, MSE, and stabilization witnesses**
   (`exists_nonvacuous_hmmt_l2_convergence_witness`,
   `exists_nonvacuous_coupled_hmmt_convergence_witness`, `l2RelError_and_figureOfMerit_noncollapse`,
   `exists_nonvacuous_hmmtIterate_stabilizes`).

## Source correspondence

* `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv-v2.tex`:
  Section 2 incoming moments Eq. (12) (lines 171--174) and Section 5 (Table 1, Table 2,
  lines 328--430).

## Formalization Notes

* **Section 5 convergence and MSE remarks (lines 370--378)**: the source manuscript states the
  $\mathcal{O}(\Delta x) + \mathcal{O}(N^{-1/2})$ convergence rate and variance-reduction
  advantage informally in prose without formal theorems or proofs. `Convergence.lean` derives the
  $\mathcal{O}(\Delta x_{\max})$ spatial discretization error and closure-perturbation energy
  bounds directly from the continuous transport/LOQD equations (`LOQDStability.lean`) and evaluates
  the multi-step correlated MC orbit `correlatedMCHMMTOrbitStep` directly on `.cellFluxTotal`,
  while `Results.lean` provides a genuinely non-constant step-`1` stochastic-closure witness.
-/

public section

namespace Papers.arxiv_2607_01346

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Signed Inflow Bridge and Non-$P_1$ / Multi-Step Non-Vacuity Witnesses -/

section SupplementalWitnesses

/-- Exact match between `inflowFluxNeg` and the signed integral $-\int_0^{-1} \psi_{in}^-$. -/
theorem inflowFluxNeg_eq_neg_integral (ψInNeg : ℝ → ℝ) :
    inflowFluxNeg ψInNeg = -(∫ μ in (0 : ℝ)..(-1), ψInNeg μ) := by
  rw [inflowFluxNeg_def, intervalIntegral.integral_symm]

/-- Exact match between `inflowCurrentNeg` and the signed integral
$-\int_0^{-1} \mu\,\psi_{in}^-$. -/
theorem inflowCurrentNeg_eq_neg_integral (ψInNeg : ℝ → ℝ) :
    inflowCurrentNeg ψInNeg = -(∫ μ in (0 : ℝ)..(-1), μ * ψInNeg μ) := by
  rw [inflowCurrentNeg_def, intervalIntegral.integral_symm]

/-- Exact non-$P_1$ spatially varying transport solution $\psi(x, \mu) = 4 + (x - \mu)^2 + \mu^2$
on `[0, 1]` with $\Sigma_t = 1$, $\Sigma_s = 1/2$, and $q(x) = x^2 + 10/3$. -/
theorem nonP1Slab_isSlabTransportSolution :
    IsSlabTransportSolution (1 : ℝ) (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun x ↦ x ^ 2 + 10 / 3)
      (fun μ ↦ 4 + (-μ) ^ 2 + μ ^ 2) (fun μ ↦ 4 + (1 - μ) ^ 2 + μ ^ 2)
      (fun x μ ↦ 4 + (x - μ) ^ 2 + μ ^ 2) (fun x μ ↦ 2 * (x - μ)) := by
  refine ⟨one_pos, ?_, ?_, ?_, ?_, fun _ _ ↦ by ring, fun _ _ ↦ rfl⟩
  · have hc : Continuous (fun p : ℝ × ℝ ↦ (4 : ℝ) + (p.1 - p.2) ^ 2 + p.2 ^ 2) := by fun_prop
    exact hc.continuousOn
  · have hc : Continuous (fun p : ℝ × ℝ ↦ (2 : ℝ) * (p.1 - p.2)) := by fun_prop
    exact hc.continuousOn
  · intro x _ μ _
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have htend : Tendsto (fun t : ℝ ↦ (t - μ) + (x - μ)) (𝓝[Set.Icc 0 1 \ {x}] x)
        (𝓝 (2 * (x - μ))) := by
      rw [show 2 * (x - μ) = (x - μ) + (x - μ) by ring]
      exact ((continuous_id.sub
        continuous_const).add continuous_const).continuousWithinAt.tendsto
    refine htend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have htx : t - x ≠ 0 := sub_ne_zero.mpr ht.2
    rw [slope_def_field]; field_simp; ring
  · intro x _ μ _
    have hsf : scalarFlux (fun t μ' : ℝ ↦ 4 + (t - μ') ^ 2 + μ' ^ 2) x = 2 * x ^ 2 + 28 / 3 := by
      rw [scalarFlux_def, show (fun μ' : ℝ ↦ 4 + (x - μ') ^ 2 + μ' ^ 2) =
          fun μ' ↦ ((4 + x ^ 2) * (1 : ℝ) + (-2 * x) * μ') + 2 * μ' ^ 2 from by
        ext μ'; ring]
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (4 + x ^ 2) * (1 : ℝ)) volume (-1) 1 :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun μ' : ℝ ↦ (-2 * x) * μ') volume (-1) 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun μ' : ℝ ↦ (2 : ℝ) * μ' ^ 2) volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_one_neg_one_one, integral_id_neg_one_one,
        integral_sq_neg_one_one]; ring
    rw [hsf]
    ring

/-- The non-$P_1$ transport solution `4 + (x - μ)^2 + μ^2` induces a genuine non-$P_1$ continuous
MMT solution with nonzero micro component (`δψ 0 0 = -2/3`), spatially varying Eddington factor
(`E 0 = 13/35 ≠ 1/3`, `E 1 = 31/85 ≠ 13/35`), and nontrivial current (`J x = -4/3 * x`). -/
theorem nonP1Slab_isSlabMMTSolution :
    let ψ : ℝ → ℝ → ℝ := fun x μ ↦ 4 + (x - μ) ^ 2 + μ ^ 2
    let ψx : ℝ → ℝ → ℝ := fun x μ ↦ 2 * (x - μ)
    let φ : ℝ → ℝ := scalarFlux ψ
    let φ' : ℝ → ℝ := scalarFlux ψx
    let J : ℝ → ℝ := particleCurrent ψ
    let J' : ℝ → ℝ := particleCurrent ψx
    let E : ℝ → ℝ := eddingtonFactor ψ
    let Eφ' : ℝ → ℝ := secondMoment ψx
    let C_L : ℝ := leftBoundaryFactor ψ
    let C_R : ℝ := rightBoundaryFactor ψ 1
    let δψ : ℝ → ℝ → ℝ := fun x μ ↦ ψ x μ - macroP1 φ J x μ
    let δψx : ℝ → ℝ → ℝ := fun x μ ↦ ψx x μ - macroP1 φ' J' x μ
    IsSlabMMTSolution (1 : ℝ) (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun x ↦ x ^ 2 + 10 / 3)
      (fun μ ↦ 4 + (-μ) ^ 2 + μ ^ 2) (fun μ ↦ 4 + (1 - μ) ^ 2 + μ ^ 2)
      φ φ' J J' E Eφ' C_L C_R δψ δψx ∧
      δψ 0 0 ≠ 0 ∧ E 0 = 13 / 35 ∧ E 1 = 31 / 85 ∧ E 0 ≠ E 1 := by
  intro ψ ψx φ φ' J J' E Eφ' C_L C_R δψ δψx
  have htr := nonP1Slab_isSlabTransportSolution
  have hpos_pt : ∀ x μ : ℝ, (4 : ℝ) ≤ ψ x μ := fun x μ ↦ by
    dsimp only [ψ]; nlinarith [sq_nonneg (x - μ), sq_nonneg μ]
  have hφ_ne : ∀ x ∈ Icc (0 : ℝ) 1, scalarFlux ψ x ≠ 0 := fun x _ ↦ by
    have hge : (8 : ℝ) ≤ scalarFlux ψ x := by
      rw [scalarFlux_def, ← show ∫ _μ in (-1 : ℝ)..1, (4 : ℝ) = 8 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((by fun_prop : Continuous (ψ x)).intervalIntegrable _ _) fun μ _ ↦ hpos_pt x μ
    linarith
  have hL_ne : (∫ μ in (-1 : ℝ)..0, ψ 0 μ) ≠ 0 := by
    have hge : (4 : ℝ) ≤ ∫ μ in (-1 : ℝ)..0, ψ 0 μ := by
      rw [← show ∫ _μ in (-1 : ℝ)..0, (4 : ℝ) = 4 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((by fun_prop : Continuous (ψ 0)).intervalIntegrable _ _) fun μ _ ↦ hpos_pt 0 μ
    linarith
  have hR_ne : (∫ μ in (0 : ℝ)..1, ψ 1 μ) ≠ 0 := by
    have hge : (4 : ℝ) ≤ ∫ μ in (0 : ℝ)..1, ψ 1 μ := by
      rw [← show ∫ _μ in (0 : ℝ)..1, (4 : ℝ) = 4 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((by fun_prop : Continuous (ψ 1)).intervalIntegrable _ _) fun μ _ ↦ hpos_pt 1 μ
    linarith
  have hmmt := isSlabMMTSolution_of_isSlabTransportSolution htr hφ_ne hL_ne hR_ne
  have hφ_eq : ∀ x : ℝ, φ x = 2 * x ^ 2 + 28 / 3 := fun x ↦ by
    dsimp only [φ]
    rw [scalarFlux_def, show (fun μ : ℝ ↦ ψ x μ) =
        fun μ ↦ ((4 + x ^ 2) * (1 : ℝ) + (-2 * x) * μ) + 2 * μ ^ 2 from by
      ext μ; dsimp only [ψ]; ring]
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (4 + x ^ 2) * (1 : ℝ)) volume (-1) 1 :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun μ : ℝ ↦ (-2 * x) * μ) volume (-1) 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun μ : ℝ ↦ (2 : ℝ) * μ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_one_neg_one_one, integral_id_neg_one_one,
      integral_sq_neg_one_one]; ring
  have hJ0_eq : J 0 = 0 := by
    dsimp only [J]
    rw [particleCurrent_def, show (fun μ : ℝ ↦ μ * ψ 0 μ) = fun μ ↦ 4 * μ + 2 * μ ^ 3 from by
      ext μ; dsimp only [ψ]; ring]
    have hi1 : IntervalIntegrable (fun μ : ℝ ↦ (4 : ℝ) * μ) volume (-1) 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun μ : ℝ ↦ (2 : ℝ) * μ ^ 3) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id_neg_one_one, integral_cube_neg_one_one]
    norm_num
  have hsm_eq : ∀ x : ℝ, secondMoment ψ x = 2 / 3 * x ^ 2 + 52 / 15 := fun x ↦ by
    rw [secondMoment_def, show (fun μ : ℝ ↦ μ ^ 2 * ψ x μ) =
        fun μ ↦ ((4 + x ^ 2) * μ ^ 2 + (-2 * x) * μ ^ 3) + 2 * μ ^ 4 from by
      ext μ; dsimp only [ψ]; ring]
    have hi1 : IntervalIntegrable (fun μ : ℝ ↦ (4 + x ^ 2) * μ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun μ : ℝ ↦ (-2 * x) * μ ^ 3) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun μ : ℝ ↦ (2 : ℝ) * μ ^ 4) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sq_neg_one_one, integral_cube_neg_one_one,
      integral_pow]; norm_num; ring
  have hE0 : E 0 = 13 / 35 := by
    dsimp only [E]
    rw [eddingtonFactor_def, hsm_eq 0, show scalarFlux ψ 0 = φ 0 from rfl, hφ_eq 0]; norm_num
  have hE1 : E 1 = 31 / 85 := by
    dsimp only [E]
    rw [eddingtonFactor_def, hsm_eq 1, show scalarFlux ψ 1 = φ 1 from rfl, hφ_eq 1]; norm_num
  have hδ00 : δψ 0 0 ≠ 0 := by
    dsimp only [δψ]; rw [macroP1_def, hφ_eq 0, hJ0_eq]; dsimp only [ψ]; norm_num
  exact ⟨hmmt, hδ00, hE0, hE1, by rw [hE0, hE1]; norm_num⟩

private lemma int_poly3 (a b c₀ c₁ c₂ c₃ : ℝ) :
    (∫ μ in a..b, c₀ + c₁ * μ + c₂ * μ ^ 2 + c₃ * μ ^ 3) =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) +
        c₂ * ((b ^ 3 - a ^ 3) / 3) + c₃ * ((b ^ 4 - a ^ 4) / 4) := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun μ : ℝ ↦ c₁ * μ) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun μ : ℝ ↦ c₂ * μ ^ 2) volume a b :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable a b
  have hi3 : IntervalIntegrable (fun μ : ℝ ↦ c₃ * μ ^ 3) volume a b :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable a b
  rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  simp only [smul_eq_mul, Nat.cast_ofNat]; ring

/-- Non-$P_1$ fixed point of `hmmtStep` with nonzero micro component
$\delta\psi(t, \mu) = \frac{1}{10}(1 - 3\mu^2)$, nonzero current $J = [-1/10, 1/10]$, and
non-isotropic Eddington closures ($E = 169/555$, $\bar E = 23/75$), jointly inhabiting every
hypothesis of `IsHMMTFixedPoint`, `IsDiscreteMicroSolution`, and
`hmmt_fixedPoint_transport_balance`. -/
theorem nonP1_hmmtStep_fixedPoint_and_balance :
    let x : Fin 2 → ℝ := ![0, 1]
    let σt : Fin 1 → ℝ := fun _ ↦ 1
    let σs : Fin 1 → ℝ := fun _ ↦ 0
    let q : Fin 1 → ℝ := fun _ ↦ 11 / 5
    let Φ : Fin 2 → ℝ := fun _ ↦ 37 / 20
    let ΦBar : Fin 1 → ℝ := fun _ ↦ 2
    let J : Fin 2 → ℝ := ![-(1 / 10), 1 / 10]
    let E : Fin 2 → ℝ := fun _ ↦ 169 / 555
    let EBar : Fin 1 → ℝ := fun _ ↦ 23 / 75
    let C_L : ℝ := -(39 / 80)
    let C_R : ℝ := 39 / 80
    let δψ : ℝ → ℝ → ℝ := fun _ μ ↦ (1 / 10 : ℝ) * (1 - 3 * μ ^ 2)
    let ψInPos : ℝ → ℝ := fun μ ↦ macroEdgeP1 Φ J 0 μ + δψ 0 μ
    let ψInNeg : ℝ → ℝ := fun μ ↦ macroEdgeP1 Φ J (Fin.last 1) μ + δψ 1 μ
    let hdx : ∀ i : Fin 1, 0 < cellWidth x i := fun i ↦ by
      fin_cases i; norm_num [cellWidth_def, x]
    let hσt : ∀ i : Fin 1, 0 < σt i := fun _ ↦ one_pos
    let hσs : ∀ i : Fin 1, σs i ≤ σt i := fun _ ↦ zero_le_one
    let hE : ∀ j : Fin 2, 0 < E j := fun _ ↦ by norm_num [E]
    let hEBar : ∀ i : Fin 1, 0 < EBar i := fun _ ↦ by norm_num [EBar]
    let hCL : C_L < 0 := by norm_num [C_L]
    let hCR : 0 < C_R := by norm_num [C_R]
    let microSolve : (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (ℝ → ℝ → ℝ) := fun _ _ _ ↦ δψ
    let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve
    IsSlabMesh 1 x ∧
    res.cellFluxMacro = ΦBar ∧ res.edgeFluxMacro = Φ ∧ res.edgeCurrent = J ∧
    IsHMMTFixedPoint x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve ∧
    IsDiscreteMicroSolution x σt σs q res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
      ψInPos ψInNeg δψ (fun _ _ _ ↦ 0) ∧
    (particleCurrent δψ (x 0) = C_L * microEdgeMoment x δψ 0 0) ∧
    (particleCurrent δψ (x (Fin.last 1)) = C_R * microEdgeMoment x δψ 0 (Fin.last 1)) ∧
    δψ 0 0 ≠ 0 ∧ E 0 ≠ 1 / 3 := by
  intro x σt σs q Φ ΦBar J E EBar C_L C_R δψ ψInPos ψInNeg
    hdx hσt hσs hE hEBar hCL hCR microSolve res
  have hmesh : IsSlabMesh 1 x := ⟨le_rfl, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [x], rfl, rfl⟩
  have hψInPos_eq : ∀ μ : ℝ, ψInPos μ = 41 / 40 - 3 / 20 * μ - 3 / 10 * μ ^ 2 := fun μ ↦ by
    dsimp only [ψInPos, δψ]; rw [macroEdgeP1_def]; norm_num [Φ, J]; ring
  have hψInNeg_eq : ∀ μ : ℝ, ψInNeg μ = 41 / 40 + 3 / 20 * μ - 3 / 10 * μ ^ 2 := fun μ ↦ by
    dsimp only [ψInNeg, δψ]; rw [macroEdgeP1_def]; norm_num [Φ, J]; ring
  have hφInPos : inflowFluxPos ψInPos = 17 / 20 := by
    rw [inflowFluxPos_def, show ψInPos = fun μ ↦
        (41 / 40 : ℝ) + -(3 / 20) * μ + -(3 / 10) * μ ^ 2 + 0 * μ ^ 3 from by
      ext μ; rw [hψInPos_eq]; ring, int_poly3]; norm_num
  have hjInPos : inflowCurrentPos ψInPos = 31 / 80 := by
    rw [inflowCurrentPos_def, show (fun μ : ℝ ↦ μ * ψInPos μ) = fun μ ↦
        (0 : ℝ) + (41 / 40) * μ + -(3 / 20) * μ ^ 2 + -(3 / 10) * μ ^ 3 from by
      ext μ; rw [hψInPos_eq]; ring, int_poly3]; norm_num
  have hφInNeg : inflowFluxNeg ψInNeg = 17 / 20 := by
    rw [inflowFluxNeg_def, show ψInNeg = fun μ ↦
        (41 / 40 : ℝ) + (3 / 20) * μ + -(3 / 10) * μ ^ 2 + 0 * μ ^ 3 from by
      ext μ; rw [hψInNeg_eq]; ring, int_poly3]; norm_num
  have hjInNeg : inflowCurrentNeg ψInNeg = -(31 / 80) := by
    rw [inflowCurrentNeg_def, show (fun μ : ℝ ↦ μ * ψInNeg μ) = fun μ ↦
        (0 : ℝ) + (41 / 40) * μ + (3 / 20) * μ ^ 2 + -(3 / 10) * μ ^ 3 from by
      ext μ; rw [hψInNeg_eq]; ring, int_poly3]; norm_num
  have hloqd : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R
      (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) Φ J ΦBar := by
    rw [isDiscreteLOQDSolution_iff, hφInPos, hjInPos, hφInNeg, hjInNeg]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i; norm_num [cellWidth_def, x, σt, σs, q, ΦBar, J]
    · fin_cases i; norm_num [cellWidth_def, x, σt, EBar, E, Φ, ΦBar, J]
    · fin_cases i; norm_num [cellWidth_def, x, σt, EBar, E, Φ, ΦBar, J]
    · norm_num [C_L, Φ, J]
    · norm_num [C_R, Φ, J]
  have hres_eq := hmmtStep_eq_of_isDiscreteLOQDSolution x σt σs q (inflowFluxPos ψInPos)
    (inflowCurrentPos ψInPos) (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
    hdx hσt hσs hE hEBar hCL hCR microSolve hloqd
  have hm0e : ∀ j : Fin 2, microEdgeMoment x δψ 0 j = 0 := fun j ↦ by
    rw [microEdgeMoment_def, show (fun μ : ℝ ↦ μ ^ 0 * δψ (x j) μ) =
        fun μ ↦ (1 / 10 : ℝ) * 1 - (3 / 10 : ℝ) * μ ^ 2 from by ext μ; dsimp only [δψ]; ring]
    have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_neg_one_one, integral_sq_neg_one_one]; norm_num
  have hm2e : ∀ j : Fin 2, microEdgeMoment x δψ 2 j = -(4 / 75) := fun j ↦ by
    rw [microEdgeMoment_def, show (fun μ : ℝ ↦ μ ^ 2 * δψ (x j) μ) =
        fun μ ↦ (1 / 10 : ℝ) * μ ^ 2 - (3 / 10 : ℝ) * μ ^ 4 from by ext μ; dsimp only [δψ]; ring]
    have h1 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 10 : ℝ) * μ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 4) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sq_neg_one_one, integral_pow]; norm_num
  have hm0c : ∀ i : Fin 1, microCellMoment x δψ 0 i = 0 := fun i ↦ by
    rw [microCellMoment_zero, cellAverage_def, show scalarFlux δψ = fun _ ↦ (0 : ℝ) from by
      ext t; rw [scalarFlux_def, show δψ t = fun μ ↦ (1 / 10 : ℝ) * 1 - (3 / 10 : ℝ) * μ ^ 2 from
        by ext μ; dsimp only [δψ]; ring]
      have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 2) volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_one_neg_one_one, integral_sq_neg_one_one]; norm_num,
      intervalIntegral.integral_zero, mul_zero]
  have hm2c : ∀ i : Fin 1, microCellMoment x δψ 2 i = -(4 / 75) := fun i ↦ by
    fin_cases i
    rw [microCellMoment_two, cellAverage_def, show secondMoment δψ = fun _ ↦ -(4 / 75 : ℝ) from by
      ext t; rw [secondMoment_def, show (fun μ ↦ μ ^ 2 * δψ t μ) =
          fun μ ↦ (1 / 10 : ℝ) * μ ^ 2 - (3 / 10 : ℝ) * μ ^ 4 from by ext μ; dsimp only [δψ]; ring]
      have h1 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 10 : ℝ) * μ ^ 2) volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 4) volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_sq_neg_one_one, integral_pow]; norm_num,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num [cellWidth_def, x]
  have hδ0L : ∫ μ in (-1 : ℝ)..0, δψ (x 0) μ = 0 := by
    rw [show δψ (x 0) = fun μ ↦ (1 / 10 : ℝ) + 0 * μ + -(3 / 10) * μ ^ 2 + 0 * μ ^ 3 from by
      ext μ; dsimp only [δψ]; ring, int_poly3]; norm_num
  have hδ1L : ∫ μ in (-1 : ℝ)..0, μ * δψ (x 0) μ = 1 / 40 := by
    rw [show (fun μ : ℝ ↦ μ * δψ (x 0) μ) = fun μ ↦
        (0 : ℝ) + (1 / 10) * μ + 0 * μ ^ 2 + -(3 / 10) * μ ^ 3 from by
      ext μ; dsimp only [δψ]; ring, int_poly3]; norm_num
  have hδ0R : ∫ μ in (0 : ℝ)..1, δψ (x (Fin.last 1)) μ = 0 := by
    rw [show δψ (x (Fin.last 1)) = fun μ ↦
        (1 / 10 : ℝ) + 0 * μ + -(3 / 10) * μ ^ 2 + 0 * μ ^ 3 from by
      ext μ; dsimp only [δψ]; ring, int_poly3]; norm_num
  have hδ1R : ∫ μ in (0 : ℝ)..1, μ * δψ (x (Fin.last 1)) μ = -(1 / 40) := by
    rw [show (fun μ : ℝ ↦ μ * δψ (x (Fin.last 1)) μ) = fun μ ↦
        (0 : ℝ) + (1 / 10) * μ + 0 * μ ^ 2 + -(3 / 10) * μ ^ 3 from by
      ext μ; dsimp only [δψ]; ring, int_poly3]; norm_num
  have hfp : IsHMMTFixedPoint x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve := by
    rw [isHMMTFixedPoint_iff]; dsimp only; rw [hres_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext j; dsimp only [microSolve]
      rw [exactDiscreteEdgeEddington_def, hm0e j, hm2e j]; norm_num [Φ, E]
    · ext i; dsimp only [microSolve]
      rw [exactDiscreteCellEddington_def, hm0c i, hm2c i]; norm_num [ΦBar, EBar]
    · dsimp only [microSolve]
      rw [discreteLeftBoundaryFactor_def, hδ0L, hδ1L]; norm_num [Φ, J, C_L]
    · dsimp only [microSolve]
      rw [discreteRightBoundaryFactor_def, hδ0R, hδ1R]; norm_num [Φ, J, C_R]
  have hr_m : res.cellFluxMacro = ΦBar := by dsimp only [res]; rw [hres_eq]
  have hr_e : res.edgeFluxMacro = Φ := by dsimp only [res]; rw [hres_eq]
  have hr_j : res.edgeCurrent = J := by dsimp only [res]; rw [hres_eq]
  have hmicro : IsDiscreteMicroSolution x σt σs q res.cellFluxMacro res.edgeFluxMacro
      res.edgeCurrent ψInPos ψInNeg δψ (fun _ _ _ ↦ 0) := by
    rw [isDiscreteMicroSolution_iff, hr_m, hr_e, hr_j]
    refine ⟨fun _ ↦ (by fun_prop : Continuous (Function.uncurry δψ)).continuousOn,
      fun _ ↦ continuousOn_const,
      fun i t _ μ _ ↦ (hasDerivWithinAt_const t _ (δψ 0 μ)).congr (fun _ _ ↦ rfl) rfl,
      fun i t _ μ _ ↦ ?_, fun μ _ ↦ ?_, fun μ _ ↦ ?_⟩
    · fin_cases i
      rw [discreteMicroSource_def, macroEdgeP1_def, macroEdgeP1_def, macroCellAvgP1_def]
      norm_num [cellWidth_def, x, σt, σs, q, ΦBar, Φ, J, δψ]; ring
    · rw [microBoundarySourcePos_def]; dsimp only [ψInPos]; ring
    · rw [microBoundarySourceNeg_def]; dsimp only [ψInNeg]; ring
  have hL_ne : (1 / 2 : ℝ) * res.edgeFluxMacro 0 - (3 / 4 : ℝ) * res.edgeCurrent 0 +
      (∫ μ in (-1 : ℝ)..0, δψ (x 0) μ) ≠ 0 := by
    rw [hr_e, hr_j, hδ0L]; norm_num [Φ, J]
  have hR_ne : (1 / 2 : ℝ) * res.edgeFluxMacro (Fin.last 1) +
      (3 / 4 : ℝ) * res.edgeCurrent (Fin.last 1) +
      (∫ μ in (0 : ℝ)..1, δψ (x (Fin.last 1)) μ) ≠ 0 := by
    rw [hr_e, hr_j, hδ0R]; norm_num [Φ, J]
  have hbal := hmmt_fixedPoint_transport_balance hmesh hdx hσt hσs hE hEBar hCL hCR
    microSolve hfp (fun _ _ _ ↦ 0) hmicro hL_ne hR_ne
  exact ⟨hmesh, hr_m, hr_e, hr_j, hfp, hmicro, hbal.2.2.2.2.1, hbal.2.2.2.2.2.1,
    by norm_num [δψ], by norm_num [E]⟩

/-- **Non-vacuity convergence and variance-reduction witness** on `uniformTwoCellMesh` with
nontrivial symmetric Bernoulli micro perturbations `± 1/4` around the derived continuous transport
and LOQD solution `φ = 2`. -/
theorem exists_nonvacuous_hmmt_l2_convergence_witness :
    ∃ (P : Measure (Fin 4 → Bool)) (_ : IsProbabilityMeasure P)
      (X_hmmt X_mc : Fin 4 → Fin 2 → (Fin 4 → Bool) → ℝ),
      (∫ ω : Fin 4 → Bool, (∑ i : Fin 2, (cellWidth uniformTwoCellMesh i / 2) *
          |cellAverage (fun _ ↦ (2 : ℝ)) uniformTwoCellMesh i -
            (2 + (4 : ℝ)⁻¹ * ∑ k : Fin 4, X_hmmt k i ω)| ^ (2 : ℝ)) ∂P) ^ (1 / 2 : ℝ) ≤
        2 * (4 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ i : Fin 2, (cellWidth uniformTwoCellMesh i / 2) * (1 / 4 : ℝ) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) ∧
      (∀ i : Fin 2,
        ∫ ω, (2 - (2 + (4 : ℝ)⁻¹ * ∑ k : Fin 4, X_hmmt k i ω)) ^ 2 ∂P <
          ∫ ω, (2 - (4 : ℝ)⁻¹ * ∑ k : Fin 4, X_mc k i ω) ^ 2 ∂P) := by
  let μ0 : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let P : Measure (Fin 4 → Bool) := Measure.pi (fun _ : Fin 4 ↦ μ0)
  let s : Bool → ℝ := fun b ↦ if b then 1 / 4 else -(1 / 4 : ℝ)
  let t : Bool → ℝ := fun b ↦ if b then 3 else 1
  let X_hmmt : Fin 4 → Fin 2 → (Fin 4 → Bool) → ℝ := fun k _ ω ↦ s (ω k)
  let X_mc : Fin 4 → Fin 2 → (Fin 4 → Bool) → ℝ := fun k _ ω ↦ t (ω k)
  have hXH_m : ∀ k i, Measurable (X_hmmt k i) :=
    fun k _ ↦ (measurable_of_finite s).comp (measurable_pi_apply k)
  have hXH_lp : ∀ i k, MemLp (X_hmmt k i) (ENNReal.ofReal 2) P := fun i k ↦
    MemLp.of_bound (hXH_m k i).aestronglyMeasurable (1 / 4) <| ae_of_all P fun ω ↦ by
      cases h : ω k <;> simp [X_hmmt, s, h]
  have hXmc_lp : ∀ i k, MemLp (X_mc k i) (ENNReal.ofReal 2) P := fun i k ↦
    MemLp.of_bound ((measurable_of_finite t).comp (measurable_pi_apply k)).aestronglyMeasurable 3 <|
      ae_of_all P fun ω ↦ by cases h : ω k <;> simp [X_mc, t, h]
  have hindH : ∀ i, iIndepFun (fun k ↦ X_hmmt k i) P :=
    fun _ ↦ iIndepFun_pi fun _ ↦ (measurable_of_finite s).aemeasurable
  have hindMC : ∀ i, iIndepFun (fun k ↦ X_mc k i) P :=
    fun _ ↦ iIndepFun_pi fun _ ↦ (measurable_of_finite t).aemeasurable
  have hmean_ev : ∀ (f : Bool → ℝ) (k : Fin 4),
      ∫ ω, f (ω k) ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := fun f k ↦ by
    rw [show ∫ ω, f (ω k) ∂P = ∫ b, f b ∂μ0 by
      rw [← (measurePreserving_eval (fun _ : Fin 4 ↦ μ0) k).map_eq,
        integral_map (measurable_pi_apply k).aemeasurable
          (measurable_of_finite f).aestronglyMeasurable], integral_bernoulliMeasure]
    simp only [smul_eq_mul]; change (1 / 2 : ℝ) * f true + (1 - 1 / 2 : ℝ) * f false = _; ring
  have hmeanH : ∀ i k, ∫ ω, X_hmmt k i ω ∂P = 0 := fun i k ↦ by
    rw [show (fun ω ↦ X_hmmt k i ω) = fun ω ↦ s (ω k) from rfl, hmean_ev]; simp [s]
  have hmeanMC : ∀ i k, ∫ ω, X_mc k i ω ∂P = 2 := fun i k ↦ by
    rw [show (fun ω ↦ X_mc k i ω) = fun ω ↦ t (ω k) from rfl, hmean_ev]; simp [t]; norm_num
  have hvarH : ∀ i k, ∫ ω, (X_hmmt k i ω - 0) ^ 2 ∂P = (1 / 16 : ℝ) := fun i k ↦ by
    rw [show (fun ω ↦ (X_hmmt k i ω - 0) ^ 2) = fun _ ↦ (1 / 16 : ℝ) by
      ext ω; cases h : ω k <;> simp [X_hmmt, s, h] <;> norm_num,
      integral_const, probReal_univ, one_smul]
  have hvarMC : ∀ i k, ∫ ω, (X_mc k i ω - 2) ^ 2 ∂P = 1 := fun i k ↦ by
    rw [show (fun ω ↦ (X_mc k i ω - 2) ^ 2) = fun _ ↦ (1 : ℝ) by
      ext ω; cases h : ω k <;> simp [X_mc, t, h] <;> norm_num,
      integral_const, probReal_univ, one_smul]
  have hbound : ∀ i k, (∫ ω, |X_hmmt k i ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) :=
    fun i k ↦ by
      simp_rw [Real.rpow_two, show (fun ω ↦ |X_hmmt k i ω| ^ 2) = fun _ ↦ (1 / 16 : ℝ) by
        ext ω; cases h : ω k <;> simp [X_hmmt, s, h] <;> norm_num,
        integral_const, probReal_univ, one_smul]; norm_num
  have havg_const : ∀ (c : ℝ) (i : Fin 2), cellAverage (fun _ ↦ c) uniformTwoCellMesh i = c :=
    fun c i ↦ by
      have hdx_ne : cellWidth uniformTwoCellMesh i ≠ 0 :=
        (cellWidth_pos isSlabMesh_uniformTwoCellMesh.strictMono i).ne'
      rw [cellAverage_def, intervalIntegral.integral_const, smul_eq_mul,
        ← cellWidth_def uniformTwoCellMesh i]
      field_simp [hdx_ne]
  have hsol_ref : IsDiscreteLOQDSolution uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2)
      (fun _ ↦ 1) (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) (-1 / 2) (1 / 2) 1 (1 / 2) 1 (-1 / 2)
      (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 2) := by
    simpa [initEddington_def, initCL_def, initCR_def] using isDiscreteLOQDSolution_isotropicTwoCell
  have hrate := hmmt_slabMesh_l2_convergence_rate isSlabMesh_uniformTwoCellMesh (0 : Fin 4)
    (σt := fun _ ↦ 1) (σs := fun _ ↦ 1 / 2) (q := fun _ ↦ 1)
    (EBar_ex := fun _ ↦ 1 / 3) (E_ex := fun _ ↦ 1 / 3)
    (C_L_ex := -1 / 2) (C_R_ex := 1 / 2) (φInPos := 1) (jInPos := 1 / 2)
    (φInNeg := 1) (jInNeg := -1 / 2) (φ := fun _ ↦ 2) (J_cont := fun _ ↦ 0)
    (J_cont' := fun _ ↦ 0) (S_cont := fun _ ↦ 2 / 3)
    (c_abs := 1 / 2) (σt_max := 1) (E_min := 1 / 3) (L_J := 0)
    (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ one_pos) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) (by norm_num) (fun _ ↦ le_rfl) (by norm_num) (by norm_num) le_rfl
    (fun _ ↦ continuousOn_const)
    (fun _ t _ ↦ (hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun _ _ ↦ rfl) rfl)
    (fun _ ↦ continuousOn_const) (fun _ _ _ ↦ by norm_num)
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
    (fun _ t _ ↦ by simpa using hasDerivWithinAt_const t _ (2 / 3 : ℝ))
    (fun _ _ _ _ _ ↦ by simp) (fun _ ↦ by norm_num)
    (fun i ↦ by rw [havg_const, havg_const]; norm_num)
    (by norm_num) (by norm_num) hsol_ref
    (φMacro := fun _ _ ↦ (2 : ℝ)) (σ := fun _ ↦ (1 / 4 : ℝ)) (X_mc := X_hmmt) (σ_macro := 0)
    hXH_m hXH_lp hindH (fun i k ↦ by rw [hmeanH i k, hmeanH i 0]) (fun i ↦ hmeanH i 0) hbound
    (fun _ ↦ measurable_const) (fun _ ↦ by simpa only [sub_self] using memLp_const (0 : ℝ))
    (by simp)
  simp only [mul_zero, zero_div, zero_mul, add_zero, zero_add, Nat.cast_ofNat] at hrate
  refine ⟨P, inferInstance, X_hmmt, X_mc, hrate, fun i ↦ ?_⟩
  simpa only [Nat.cast_ofNat] using hmmt_mse_lt_mc_of_variance_reduction (P := P)
    (φMacro := fun _ ↦ (2 : ℝ)) (mMacro := 2) (mH := 0) (V_mc := 1) (V_macro := 0)
    (V_micro := 1 / 16) (by norm_num : 0 < 4)
    (fun k ↦ hXmc_lp i k) (hindMC i) (hmeanMC i) (hvarMC i)
    (memLp_const 2) (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    (by simp) (fun k ↦ hXH_lp i k) (hindH i) (hmeanH i) (hvarH i) (by norm_num)

private noncomputable def cwMu0 : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private lemma cwMu0_isProb : IsProbabilityMeasure cwMu0 := by
  unfold cwMu0; infer_instance

private noncomputable def cwP : Measure (Fin 4 → Bool) :=
  Measure.pi (fun _ : Fin 4 ↦ cwMu0)

private lemma cwP_isProb : IsProbabilityMeasure cwP := by
  have : IsProbabilityMeasure cwMu0 := cwMu0_isProb
  unfold cwP; infer_instance

private noncomputable def cwS (b : Bool) : ℝ := if b then 1 / 32 else -(1 / 32 : ℝ)

private noncomputable def cwT (b : Bool) : ℝ := if b then 3 else 1

private noncomputable def cwG (μ : ℝ) : ℝ := (1 + 3 * μ ^ 2) / 4

private noncomputable def cwSys : CorrelatedMCParticleSystem 2 4 (Fin 4 → Bool) where
  kernel := fun k ω _ μ ↦ cwS (ω k) * cwG μ
  weight := fun ΦBar _ _ _ _ ↦ ΦBar 0 / 2

private noncomputable def cwXmc : Fin 4 → Fin 2 → (Fin 4 → Bool) → ℝ := fun k _ ω ↦ cwT (ω k)

private noncomputable def cwC (ω : Fin 4 → Bool) : ℝ :=
  (4 : ℝ)⁻¹ * ∑ k : Fin 4, cwS (ω k)

private noncomputable def cwE (ω : Fin 4 → Bool) : ℝ :=
  (2 / 3 + 7 / 15 * cwC ω) / (2 + cwC ω)

private noncomputable def cwCB (ω : Fin 4 → Bool) : ℝ :=
  (1 / 2 + 5 / 16 * cwC ω) / (1 + 1 / 2 * cwC ω)

private noncomputable def cwJ0 (ω : Fin 4 → Bool) : ℝ :=
  (1 / 2 - cwCB ω) / (1 + cwCB ω * (2 + 1 / (2 * cwE ω)))

private noncomputable def cwPhiBar1 (ω : Fin 4 → Bool) : Fin 2 → ℝ :=
  fun _ ↦ 2 + 2 * cwJ0 ω

private noncomputable def cwPhi1 (ω : Fin 4 → Bool) : Fin 3 → ℝ :=
  ![2 + 2 * cwJ0 ω + cwJ0 ω / (2 * cwE ω), 2 + 2 * cwJ0 ω,
    2 + 2 * cwJ0 ω + cwJ0 ω / (2 * cwE ω)]

private noncomputable def cwJ1 (ω : Fin 4 → Bool) : Fin 3 → ℝ :=
  ![cwJ0 ω, 0, -cwJ0 ω]

private lemma cw_dx (i : Fin 2) : 0 < cellWidth uniformTwoCellMesh i :=
  cellWidth_pos isSlabMesh_uniformTwoCellMesh.strictMono i

private lemma cw_dx1 (i : Fin 2) : cellWidth uniformTwoCellMesh i = 1 := by
  have hu : ∀ j : Fin 3, uniformTwoCellMesh j = (j : ℝ) := fun _ ↦ rfl
  rw [cellWidth_def, hu, hu]
  fin_cases i <;> norm_num

private lemma cwC_abs (ω : Fin 4 → Bool) : |cwC ω| ≤ 1 / 32 := by
  have hsum_le : |∑ k : Fin 4, cwS (ω k)| ≤ ∑ k : Fin 4, |cwS (ω k)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∑ k : Fin 4, |cwS (ω k)| = (1 / 8 : ℝ) := by
    have hs : ∀ k : Fin 4, |cwS (ω k)| = (1 / 32 : ℝ) := fun k ↦ by
      by_cases h : ω k <;> norm_num [cwS, h]
    simp_rw [hs]; norm_num
  rw [show cwC ω = (4 : ℝ)⁻¹ * ∑ k : Fin 4, cwS (ω k) from rfl, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  linarith [hsum_le, hterm]

private lemma cwE_bnd (ω : Fin 4 → Bool) :
    (1 / 4 : ℝ) ≤ cwE ω ∧ |cwE ω - 1 / 3| ≤ 1 / 200 ∧ cwE ω ≤ 1 / 2 := by
  rcases abs_le.mp (cwC_abs ω) with ⟨hc1, hc2⟩
  have hden : (63 / 32 : ℝ) ≤ 2 + cwC ω := by linarith
  have hdiff : cwE ω - 1 / 3 = (2 / 15 * cwC ω) / (2 + cwC ω) := by
    dsimp only [cwE]; field_simp [show (2 + cwC ω) ≠ 0 by linarith]; ring
  have hdiff_abs : |cwE ω - 1 / 3| ≤ 1 / 200 := by
    rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < 2 + cwC ω), div_le_iff₀ (by linarith)]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 15)]
    nlinarith [cwC_abs ω]
  have he_ab := abs_le.mp hdiff_abs
  exact ⟨by linarith, hdiff_abs, by linarith⟩

private lemma cwCB_bnd (ω : Fin 4 → Bool) :
    (1 / 4 : ℝ) ≤ cwCB ω ∧ |cwCB ω - 1 / 2| ≤ 1 / 400 ∧ cwCB ω ≤ 1 := by
  rcases abs_le.mp (cwC_abs ω) with ⟨hc1, hc2⟩
  have hden : (63 / 64 : ℝ) ≤ 1 + 1 / 2 * cwC ω := by linarith
  have hdiff : cwCB ω - 1 / 2 = (1 / 16 * cwC ω) / (1 + 1 / 2 * cwC ω) := by
    dsimp only [cwCB]
    rw [div_sub' (show (1 + 1 / 2 * cwC ω) ≠ 0 by linarith)]
    congr 1; ring
  have hdiff_abs : |cwCB ω - 1 / 2| ≤ 1 / 400 := by
    rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < 1 + 1 / 2 * cwC ω),
      div_le_iff₀ (by linarith), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    nlinarith [cwC_abs ω]
  have hcb_ab := abs_le.mp hdiff_abs
  exact ⟨by linarith, hdiff_abs, by linarith⟩

private lemma cwJ0_abs (ω : Fin 4 → Bool) : |cwJ0 ω| ≤ 1 / 400 := by
  have he_pos : (0 : ℝ) < cwE ω := by linarith [(cwE_bnd ω).1]
  have hcb_pos : (0 : ℝ) < cwCB ω := by linarith [(cwCB_bnd ω).1]
  have hden_ge : (1 : ℝ) ≤ 1 + cwCB ω * (2 + 1 / (2 * cwE ω)) := by
    nlinarith [div_nonneg zero_le_one (by positivity : 0 ≤ 2 * cwE ω)]
  dsimp only [cwJ0]
  rw [abs_div, abs_sub_comm, abs_of_pos (by linarith : 0 < 1 + cwCB ω * (2 + 1 / (2 * cwE ω))),
    div_le_iff₀ (by linarith : 0 < 1 + cwCB ω * (2 + 1 / (2 * cwE ω)))]
  calc |cwCB ω - 1 / 2| ≤ 1 / 400 := (cwCB_bnd ω).2.1
    _ ≤ (1 / 400 : ℝ) * (1 + cwCB ω * (2 + 1 / (2 * cwE ω))) := by linarith

private lemma cwG_full0 : (∫ μ in (-1 : ℝ)..1, μ ^ 0 * cwG μ) = 1 := by
  rw [show (fun μ : ℝ ↦ μ ^ 0 * cwG μ) = fun μ ↦
      (1 / 4 : ℝ) + 0 * μ + (3 / 4 : ℝ) * μ ^ 2 + 0 * μ ^ 3 from by ext μ; dsimp only [cwG]; ring,
    int_poly3]
  norm_num

private lemma cwG_full2 : (∫ μ in (-1 : ℝ)..1, μ ^ 2 * cwG μ) = 7 / 15 := by
  have hi2 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 4 : ℝ) * μ ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 4 : ℝ) * μ ^ 4) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  rw [show (fun μ : ℝ ↦ μ ^ 2 * cwG μ) = fun μ ↦
      (1 / 4 : ℝ) * μ ^ 2 + (3 / 4 : ℝ) * μ ^ 4 from by ext μ; dsimp only [cwG]; ring,
    intervalIntegral.integral_add hi2 hi4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sq_neg_one_one, integral_pow]
  norm_num

private lemma cwG_left0 : (∫ μ in (-1 : ℝ)..0, cwG μ) = 1 / 2 := by
  rw [show cwG = fun μ ↦ (1 / 4 : ℝ) + 0 * μ + (3 / 4 : ℝ) * μ ^ 2 + 0 * μ ^ 3 from by
    ext μ; dsimp only [cwG]; ring, int_poly3]; norm_num

private lemma cwG_left1 : (∫ μ in (-1 : ℝ)..0, μ * cwG μ) = -(5 / 16) := by
  rw [show (fun μ : ℝ ↦ μ * cwG μ) = fun μ ↦
      (0 : ℝ) + (1 / 4 : ℝ) * μ + 0 * μ ^ 2 + (3 / 4 : ℝ) * μ ^ 3 from by
    ext μ; dsimp only [cwG]; ring, int_poly3]; norm_num

private lemma cwG_right0 : (∫ μ in (0 : ℝ)..1, cwG μ) = 1 / 2 := by
  rw [show cwG = fun μ ↦ (1 / 4 : ℝ) + 0 * μ + (3 / 4 : ℝ) * μ ^ 2 + 0 * μ ^ 3 from by
    ext μ; dsimp only [cwG]; ring, int_poly3]; norm_num

private lemma cwG_right1 : (∫ μ in (0 : ℝ)..1, μ * cwG μ) = 5 / 16 := by
  rw [show (fun μ : ℝ ↦ μ * cwG μ) = fun μ ↦
      (0 : ℝ) + (1 / 4 : ℝ) * μ + 0 * μ ^ 2 + (3 / 4 : ℝ) * μ ^ 3 from by
    ext μ; dsimp only [cwG]; ring, int_poly3]; norm_num

private lemma cw_edge_moment (ω : Fin 4 → Bool) (ΦBar : Fin 2 → ℝ) (Φ J : Fin 3 → ℝ)
    (n : ℕ) (j : Fin 3) :
    microEdgeMoment uniformTwoCellMesh (correlatedMCMicroSolve cwSys ω ΦBar Φ J) n j =
      ((ΦBar 0 / 2) * cwC ω) * ∫ μ in (-1 : ℝ)..1, μ ^ n * cwG μ := by
  rw [microEdgeMoment_def]
  have hfn : (fun μ : ℝ ↦ μ ^ n * correlatedMCMicroSolve cwSys ω ΦBar Φ J
        (uniformTwoCellMesh j) μ) =
      fun μ ↦ ((ΦBar 0 / 2) * cwC ω) * (μ ^ n * cwG μ) := by
    ext μ; rw [correlatedMCMicroSolve_def]; dsimp only [cwSys, cwC]
    simp_rw [show ∀ k : Fin 4, ΦBar 0 / 2 * (cwS (ω k) * cwG μ) =
      cwS (ω k) * (ΦBar 0 / 2 * cwG μ) from fun k ↦ by ring]
    rw [← Finset.sum_mul]; ring
  rw [hfn, intervalIntegral.integral_const_mul]

private lemma cw_cell_moment (ω : Fin 4 → Bool) (ΦBar : Fin 2 → ℝ) (Φ J : Fin 3 → ℝ)
    (n : ℕ) (i : Fin 2) :
    microCellMoment uniformTwoCellMesh (correlatedMCMicroSolve cwSys ω ΦBar Φ J) n i =
      ((ΦBar 0 / 2) * cwC ω) * ∫ μ in (-1 : ℝ)..1, μ ^ n * cwG μ := by
  rw [microCellMoment_def, cw_dx1 i, inv_one, one_mul]
  have hconst : ∀ t : ℝ, (∫ μ in (-1 : ℝ)..1,
        μ ^ n * correlatedMCMicroSolve cwSys ω ΦBar Φ J t μ) =
      ((ΦBar 0 / 2) * cwC ω) * ∫ μ in (-1 : ℝ)..1, μ ^ n * cwG μ := fun t ↦ by
    have hfn : (fun μ : ℝ ↦ μ ^ n * correlatedMCMicroSolve cwSys ω ΦBar Φ J t μ) =
        fun μ ↦ ((ΦBar 0 / 2) * cwC ω) * (μ ^ n * cwG μ) := by
      ext μ; rw [correlatedMCMicroSolve_def]; dsimp only [cwSys, cwC]
      simp_rw [show ∀ k : Fin 4, ΦBar 0 / 2 * (cwS (ω k) * cwG μ) =
        cwS (ω k) * (ΦBar 0 / 2 * cwG μ) from fun k ↦ by ring]
      rw [← Finset.sum_mul]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul, ← cellWidth_def, cw_dx1 i,
    one_mul]

private lemma cw_micro0_eq (ω : Fin 4 → Bool) (t μ : ℝ) :
    correlatedMCMicroSolve cwSys ω (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) t μ = cwC ω * cwG μ := by
  rw [correlatedMCMicroSolve_def]; dsimp only [cwSys, cwC]
  simp_rw [show ∀ k : Fin 4, (2 : ℝ) / 2 * (cwS (ω k) * cwG μ) = cwS (ω k) * cwG μ from
    fun k ↦ by ring, ← Finset.sum_mul]
  ring

private lemma cw_step0 (ω : Fin 4 → Bool) :
    hmmtOrbitState uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      1 (1 / 2) 1 (-1 / 2) cw_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num)
      (correlatedMCMicroSolve cwSys ω) 1 =
    { edgeEddington := fun _ ↦ cwE ω, cellEddington := fun _ ↦ cwE ω,
      leftBC := -cwCB ω, rightBC := cwCB ω } := by
  let hσt : ∀ _i : Fin 2, (0 : ℝ) < 1 := fun _ ↦ one_pos
  let hσs : ∀ _i : Fin 2, (1 / 2 : ℝ) ≤ 1 := fun _ ↦ by norm_num
  let res0 := hmmtOrbitStep uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
    1 (1 / 2) 1 (-1 / 2) cw_dx hσt hσs (correlatedMCMicroSolve cwSys ω) 0
  have hsol0 : IsDiscreteLOQDSolution uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2)
      (fun _ ↦ 1) (fun _ ↦ initEddington) (fun _ ↦ initEddington) initCL initCR
      1 (1 / 2) 1 (-1 / 2) (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 2) := by
    simpa [initEddington_def, initCL_def, initCR_def] using
      isDiscreteLOQDSolution_isotropicTwoCell
  have hres0_eq : res0 = hmmtStep uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      1 (1 / 2) 1 (-1 / 2) (fun _ ↦ initEddington) (fun _ ↦ initEddington) initCL initCR
      cw_dx hσt hσs (fun _ ↦ initEddington_pos) (fun _ ↦ initEddington_pos) initCL_neg initCR_pos
      (correlatedMCMicroSolve cwSys ω) := rfl
  have hmacro0 := hmmtStep_eq_of_isDiscreteLOQDSolution uniformTwoCellMesh (fun _ ↦ 1)
    (fun _ ↦ 1 / 2) (fun _ ↦ 1) 1 (1 / 2) 1 (-1 / 2) (fun _ ↦ initEddington)
    (fun _ ↦ initEddington) initCL initCR cw_dx hσt hσs (fun _ ↦ initEddington_pos)
    (fun _ ↦ initEddington_pos) initCL_neg initCR_pos (correlatedMCMicroSolve cwSys ω) hsol0
  have hsc0 : stepClosures res0 =
      { edgeEddington := fun _ ↦ cwE ω, cellEddington := fun _ ↦ cwE ω,
        leftBC := -cwCB ω, rightBC := cwCB ω } := by
    rw [hres0_eq, stepClosures_hmmtStep]
    have hm_b : (hmmtStep uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
        1 (1 / 2) 1 (-1 / 2) (fun _ ↦ initEddington) (fun _ ↦ initEddington) initCL initCR
        cw_dx hσt hσs (fun _ ↦ initEddington_pos) (fun _ ↦ initEddington_pos)
        initCL_neg initCR_pos (correlatedMCMicroSolve cwSys ω)).cellFluxMacro = fun _ ↦ 2 := by
      rw [hmacro0]
    have hm_e : (hmmtStep uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
        1 (1 / 2) 1 (-1 / 2) (fun _ ↦ initEddington) (fun _ ↦ initEddington) initCL initCR
        cw_dx hσt hσs (fun _ ↦ initEddington_pos) (fun _ ↦ initEddington_pos)
        initCL_neg initCR_pos (correlatedMCMicroSolve cwSys ω)).edgeFluxMacro = fun _ ↦ 2 := by
      rw [hmacro0]
    have hm_j : (hmmtStep uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
        1 (1 / 2) 1 (-1 / 2) (fun _ ↦ initEddington) (fun _ ↦ initEddington) initCL initCR
        cw_dx hσt hσs (fun _ ↦ initEddington_pos) (fun _ ↦ initEddington_pos)
        initCL_neg initCR_pos (correlatedMCMicroSolve cwSys ω)).edgeCurrent = fun _ ↦ 0 := by
      rw [hmacro0]
    rw [hm_b, hm_e, hm_j]
    congr 1
    · ext j
      rw [exactDiscreteEdgeEddington_def,
        cw_edge_moment ω (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) 0 j,
        cw_edge_moment ω (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) 2 j, cwG_full0, cwG_full2]
      dsimp only [cwE]; ring_nf
    · ext i
      rw [exactDiscreteCellEddington_def,
        cw_cell_moment ω (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) 0 i,
        cw_cell_moment ω (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) 2 i, cwG_full0, cwG_full2]
      dsimp only [cwE]; ring_nf
    · rw [discreteLeftBoundaryFactor_def]
      have h1 : (∫ μ in (-1 : ℝ)..0, correlatedMCMicroSolve cwSys ω (fun _ ↦ 2)
          (fun _ ↦ 2) (fun _ ↦ 0) (uniformTwoCellMesh 0) μ) = cwC ω * (1 / 2 : ℝ) := by
        simp_rw [cw_micro0_eq, intervalIntegral.integral_const_mul, cwG_left0]
      have h2 : (∫ μ in (-1 : ℝ)..0, μ * correlatedMCMicroSolve cwSys ω (fun _ ↦ 2)
          (fun _ ↦ 2) (fun _ ↦ 0) (uniformTwoCellMesh 0) μ) = cwC ω * -(5 / 16 : ℝ) := by
        simp_rw [cw_micro0_eq, show ∀ μ : ℝ, μ * (cwC ω * cwG μ) = cwC ω * (μ * cwG μ) from
          fun _ ↦ by ring, intervalIntegral.integral_const_mul, cwG_left1]
      rw [h1, h2]; dsimp only [cwCB]; ring_nf
    · rw [discreteRightBoundaryFactor_def]
      have h1 : (∫ μ in (0 : ℝ)..1, correlatedMCMicroSolve cwSys ω (fun _ ↦ 2)
          (fun _ ↦ 2) (fun _ ↦ 0) (uniformTwoCellMesh (Fin.last 2)) μ) =
          cwC ω * (1 / 2 : ℝ) := by
        simp_rw [cw_micro0_eq, intervalIntegral.integral_const_mul, cwG_right0]
      have h2 : (∫ μ in (0 : ℝ)..1, μ * correlatedMCMicroSolve cwSys ω (fun _ ↦ 2)
          (fun _ ↦ 2) (fun _ ↦ 0) (uniformTwoCellMesh (Fin.last 2)) μ) =
          cwC ω * (5 / 16 : ℝ) := by
        simp_rw [cw_micro0_eq, show ∀ μ : ℝ, μ * (cwC ω * cwG μ) = cwC ω * (μ * cwG μ) from
          fun _ ↦ by ring, intervalIntegral.integral_const_mul, cwG_right1]
      rw [h1, h2]; dsimp only [cwCB]; ring_nf
  have hadm0 : IsAdmissibleClosures (stepClosures res0) := by
    rw [hsc0]
    exact ⟨fun _ ↦ by linarith [(cwE_bnd ω).1], fun _ ↦ by linarith [(cwE_bnd ω).1],
      by linarith [(cwCB_bnd ω).1], by linarith [(cwCB_bnd ω).1]⟩
  rw [hmmtOrbitState_succ_of_admissible _ _ _ _ _ _ _ _ _ _ _ _ 0 hadm0, hsc0]

private lemma cw_sol1 (ω : Fin 4 → Bool) :
    IsDiscreteLOQDSolution uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      (fun _ ↦ cwE ω) (fun _ ↦ cwE ω) (-cwCB ω) (cwCB ω) 1 (1 / 2) 1 (-1 / 2)
      (cwPhi1 ω) (cwJ1 ω) (cwPhiBar1 ω) := by
  have he_pos : (0 : ℝ) < cwE ω := by linarith [(cwE_bnd ω).1]
  have hcb_pos : (0 : ℝ) < cwCB ω := by linarith [(cwCB_bnd ω).1]
  have hden_pos : (0 : ℝ) < 1 + cwCB ω * (2 + 1 / (2 * cwE ω)) := by positivity
  have hj0_eq : cwJ0 ω * (1 + cwCB ω * (2 + 1 / (2 * cwE ω))) = 1 / 2 - cwCB ω :=
    div_mul_cancel₀ _ hden_pos.ne'
  have hφ0 : cwPhi1 ω 0 = 2 + 2 * cwJ0 ω + cwJ0 ω / (2 * cwE ω) := rfl
  have hφ1 : cwPhi1 ω 1 = 2 + 2 * cwJ0 ω := rfl
  have hφ2 : cwPhi1 ω 2 = 2 + 2 * cwJ0 ω + cwJ0 ω / (2 * cwE ω) := rfl
  have hj_0 : cwJ1 ω 0 = cwJ0 ω := rfl
  have hj_1 : cwJ1 ω 1 = 0 := rfl
  have hj_2 : cwJ1 ω 2 = -cwJ0 ω := rfl
  have hb0 : cwPhiBar1 ω 0 = 2 + 2 * cwJ0 ω := rfl
  have hb1 : cwPhiBar1 ω 1 = 2 + 2 * cwJ0 ω := rfl
  rw [isDiscreteLOQDSolution_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · change cwJ1 ω 1 - cwJ1 ω 0 + (1 - 1 / 2) * cellWidth uniformTwoCellMesh 0 *
        cwPhiBar1 ω 0 = 1 * cellWidth uniformTwoCellMesh 0
      rw [cw_dx1 0, hj_1, hj_0, hb0]; ring
    · change cwJ1 ω 2 - cwJ1 ω 1 + (1 - 1 / 2) * cellWidth uniformTwoCellMesh 1 *
        cwPhiBar1 ω 1 = 1 * cellWidth uniformTwoCellMesh 1
      rw [cw_dx1 1, hj_2, hj_1, hb1]; ring
  · fin_cases i
    · change cwE ω * cwPhiBar1 ω 0 - cwE ω * cwPhi1 ω 0 +
        1 / 2 * 1 * cellWidth uniformTwoCellMesh 0 * cwJ1 ω 0 = 0
      rw [cw_dx1 0, hb0, hφ0, hj_0]; field_simp [he_pos.ne']; ring
    · change cwE ω * cwPhiBar1 ω 1 - cwE ω * cwPhi1 ω 1 +
        1 / 2 * 1 * cellWidth uniformTwoCellMesh 1 * cwJ1 ω 1 = 0
      rw [cw_dx1 1, hb1, hφ1, hj_1]; ring
  · fin_cases i
    · change cwE ω * cwPhi1 ω 1 - cwE ω * cwPhiBar1 ω 0 +
        1 / 2 * 1 * cellWidth uniformTwoCellMesh 0 * cwJ1 ω 1 = 0
      rw [cw_dx1 0, hφ1, hb0, hj_1]; ring
    · change cwE ω * cwPhi1 ω 2 - cwE ω * cwPhiBar1 ω 1 +
        1 / 2 * 1 * cellWidth uniformTwoCellMesh 1 * cwJ1 ω 2 = 0
      rw [cw_dx1 1, hφ2, hb1, hj_2]; field_simp [he_pos.ne']; ring
  · rw [hj_0, hφ0]; linear_combination hj0_eq
  · change cwJ1 ω 2 = cwCB ω * (cwPhi1 ω 2 - 1) + -1 / 2
    rw [hj_2, hφ2]; linear_combination -hj0_eq

private noncomputable def cwStep1 (ω : Fin 4 → Bool) : HMMTStepResult 2 :=
  correlatedMCHMMTOrbitStep cwSys ω uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
    1 (1 / 2) 1 (-1 / 2) cw_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num) 1

private lemma cw_step1_eq (ω : Fin 4 → Bool) :
    (cwStep1 ω).cellFluxMacro = cwPhiBar1 ω ∧ (cwStep1 ω).edgeFluxMacro = cwPhi1 ω ∧
      (cwStep1 ω).edgeCurrent = cwJ1 ω := by
  have he_pos : ∀ _ : Fin 3, (0 : ℝ) < cwE ω := fun _ ↦ by linarith [(cwE_bnd ω).1]
  have heBar_pos : ∀ _ : Fin 2, (0 : ℝ) < cwE ω := fun _ ↦ by linarith [(cwE_bnd ω).1]
  have hcl_neg : -cwCB ω < 0 := by linarith [(cwCB_bnd ω).1]
  have hcr_pos : 0 < cwCB ω := by linarith [(cwCB_bnd ω).1]
  let st := hmmtOrbitState uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
    1 (1 / 2) 1 (-1 / 2) cw_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num)
    (correlatedMCMicroSolve cwSys ω) 1
  have hst1 : st =
      { edgeEddington := fun _ ↦ cwE ω, cellEddington := fun _ ↦ cwE ω,
        leftBC := -cwCB ω, rightBC := cwCB ω } := cw_step0 ω
  have hsol1' : IsDiscreteLOQDSolution uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2)
      (fun _ ↦ 1) st.cellEddington st.edgeEddington st.leftBC st.rightBC 1 (1 / 2) 1 (-1 / 2)
      (cwPhi1 ω) (cwJ1 ω) (cwPhiBar1 ω) := by
    rw [hst1]; exact cw_sol1 ω
  have he' : ∀ j : Fin 3, 0 < st.edgeEddington j := fun j ↦ by rw [hst1]; exact he_pos j
  have heBar' : ∀ i : Fin 2, 0 < st.cellEddington i := fun i ↦ by rw [hst1]; exact heBar_pos i
  have hcl' : st.leftBC < 0 := by rw [hst1]; exact hcl_neg
  have hcr' : 0 < st.rightBC := by rw [hst1]; exact hcr_pos
  have hm := hmmtStep_eq_of_isDiscreteLOQDSolution uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2)
    (fun _ ↦ 1) 1 (1 / 2) 1 (-1 / 2) st.edgeEddington st.cellEddington st.leftBC st.rightBC
    cw_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num) he' heBar' hcl' hcr'
    (correlatedMCMicroSolve cwSys ω) hsol1'
  have hstep1 : cwStep1 ω = hmmtStep uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      1 (1 / 2) 1 (-1 / 2) st.edgeEddington st.cellEddington st.leftBC st.rightBC
      cw_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num) he' heBar' hcl' hcr'
      (correlatedMCMicroSolve cwSys ω) := by
    dsimp only [cwStep1]; rw [correlatedMCHMMTOrbitStep_def, hmmtOrbitStep_def]
  rw [hstep1, hm]; exact ⟨rfl, rfl, rfl⟩

private lemma cw_nonconst :
    (cwStep1 (fun _ ↦ true)).cellFluxMacro 0 ≠ (cwStep1 (fun _ ↦ false)).cellFluxMacro 0 := by
  rw [(cw_step1_eq (fun _ ↦ true)).1, (cw_step1_eq (fun _ ↦ false)).1]
  have hcT : cwC (fun _ ↦ true) = 1 / 32 := by simp [cwC, cwS]
  have hcF : cwC (fun _ ↦ false) = -(1 / 32 : ℝ) := by simp [cwC, cwS]
  have hjT : cwJ0 (fun _ ↦ true) < 0 := by
    dsimp only [cwJ0, cwCB]
    have heT : 0 < 1 + ((1 / 2 + 5 / 16 * cwC (fun _ ↦ true)) /
        (1 + 1 / 2 * cwC (fun _ ↦ true))) * (2 + 1 / (2 * cwE (fun _ ↦ true))) := by
      have := (cwE_bnd (fun _ ↦ true)).1
      have := (cwCB_bnd (fun _ ↦ true)).1
      dsimp only [cwCB] at *; positivity
    rw [hcT] at heT ⊢
    exact div_neg_of_neg_of_pos (by norm_num) heT
  have hjF : 0 < cwJ0 (fun _ ↦ false) := by
    dsimp only [cwJ0, cwCB]
    have heF : 0 < 1 + ((1 / 2 + 5 / 16 * cwC (fun _ ↦ false)) /
        (1 + 1 / 2 * cwC (fun _ ↦ false))) * (2 + 1 / (2 * cwE (fun _ ↦ false))) := by
      have := (cwE_bnd (fun _ ↦ false)).1
      have := (cwCB_bnd (fun _ ↦ false)).1
      dsimp only [cwCB] at *; positivity
    rw [hcF] at heF ⊢
    exact div_pos (by norm_num) heF
  dsimp only [cwPhiBar1]; linarith

private lemma cw_cp_le_pt (ω : Fin 4 → Bool) :
    let st := correlatedMCHMMTOrbitState cwSys ω uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2)
      (fun _ ↦ 1) 1 (1 / 2) 1 (-1 / 2) cw_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num) 1
    let res := cwStep1 ω
    closurePerturbEnergy uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) 1 1
      (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) (-1 / 2) (1 / 2)
      st.edgeEddington st.cellEddington st.leftBC st.rightBC
      res.edgeFluxMacro res.cellFluxMacro ≤ 1 / 1000 := by
  dsimp only
  rcases cw_step1_eq ω with ⟨hm1, he1, _⟩
  rw [correlatedMCHMMTOrbitState_def, cw_step0 ω, hm1, he1]
  have hj_ab := abs_le.mp (cwJ0_abs ω)
  have he_ab := abs_le.mp (cwE_bnd ω).2.1
  have hcb_ab := abs_le.mp (cwCB_bnd ω).2.1
  have he_ge : (1 / 4 : ℝ) ≤ cwE ω := (cwE_bnd ω).1
  have hφ0_abs : |cwPhi1 ω 0 - 1| ≤ 2 ∧ |cwPhi1 ω 0| ≤ 3 := by
    have hq : |cwJ0 ω / (2 * cwE ω)| ≤ 1 / 200 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * cwE ω),
        div_le_iff₀ (by linarith : 0 < 2 * cwE ω)]
      have hj_bnd : |cwJ0 ω| ≤ 1 / 400 := cwJ0_abs ω
      linarith
    have hq_ab := abs_le.mp hq
    have h0_eq : cwPhi1 ω 0 = 2 + 2 * cwJ0 ω + cwJ0 ω / (2 * cwE ω) := rfl
    rw [h0_eq, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  have hφ2_eq : cwPhi1 ω (Fin.last 2) = cwPhi1 ω 0 := rfl
  have hφBar_abs : |cwPhiBar1 ω 0| ≤ 3 := by
    dsimp only [cwPhiBar1]; rw [abs_le]; constructor <;> linarith
  have hsq_cell : ((1 / 3 - cwE ω) * cwPhiBar1 ω 0) ^ 2 ≤ (3 / 200 : ℝ) ^ 2 := by
    have hab : |(1 / 3 - cwE ω) * cwPhiBar1 ω 0| ≤ 3 / 200 := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul (cwE_bnd ω).2.1 hφBar_abs (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have hp := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rwa [sq_abs] at hp
  have hsq_bdy :
      (1 / 3 * ((-1 / 2 - -cwCB ω) * (cwPhi1 ω 0 - 1)) -
        -1 / 2 * ((1 / 3 - cwE ω) * cwPhi1 ω 0)) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    have hab : |1 / 3 * ((-1 / 2 - -cwCB ω) * (cwPhi1 ω 0 - 1)) -
        -1 / 2 * ((1 / 3 - cwE ω) * cwPhi1 ω 0)| ≤ 1 / 100 := by
      calc |1 / 3 * ((-1 / 2 - -cwCB ω) * (cwPhi1 ω 0 - 1)) -
            -1 / 2 * ((1 / 3 - cwE ω) * cwPhi1 ω 0)|
          ≤ |1 / 3 * ((-1 / 2 - -cwCB ω) * (cwPhi1 ω 0 - 1))| +
              |-1 / 2 * ((1 / 3 - cwE ω) * cwPhi1 ω 0)| := abs_sub _ _
        _ = (1 / 3 : ℝ) * (|cwCB ω - 1 / 2| * |cwPhi1 ω 0 - 1|) +
              (1 / 2 : ℝ) * (|cwE ω - 1 / 3| * |cwPhi1 ω 0|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              show (-1 / 2 - -cwCB ω : ℝ) = cwCB ω - 1 / 2 by ring,
              abs_sub_comm (1 / 3 : ℝ) (cwE ω)]
            norm_num
        _ ≤ (1 / 3 : ℝ) * ((1 / 400 : ℝ) * 2) + (1 / 2 : ℝ) * ((1 / 200 : ℝ) * 3) := by
            refine add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul (cwCB_bnd ω).2.1 hφ0_abs.1 (abs_nonneg _) (by norm_num)) (by norm_num))
              (mul_le_mul_of_nonneg_left
              (mul_le_mul (cwE_bnd ω).2.1 hφ0_abs.2 (abs_nonneg _) (by norm_num)) (by norm_num))
        _ ≤ 1 / 100 := by norm_num
    have hp := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rwa [sq_abs] at hp
  have hsq_bdyR :
      (1 / 3 * ((1 / 2 - cwCB ω) * (cwPhi1 ω (Fin.last 2) - 1)) -
        1 / 2 * ((1 / 3 - cwE ω) * cwPhi1 ω (Fin.last 2))) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    rw [hφ2_eq]
    have heq : 1 / 3 * ((1 / 2 - cwCB ω) * (cwPhi1 ω 0 - 1)) -
        1 / 2 * ((1 / 3 - cwE ω) * cwPhi1 ω 0) =
        -(1 / 3 * ((-1 / 2 - -cwCB ω) * (cwPhi1 ω 0 - 1)) -
          -1 / 2 * ((1 / 3 - cwE ω) * cwPhi1 ω 0)) := by ring
    rw [heq, neg_sq]; exact hsq_bdy
  rw [closurePerturbEnergy_def, Fin.sum_univ_two]
  simp only [cw_dx1]
  have hcell_eq : cwPhiBar1 ω 1 = cwPhiBar1 ω 0 := rfl
  rw [hcell_eq]
  ring_nf
  linarith [hsq_cell, hsq_bdy, hsq_bdyR]

private lemma cw_kernel_int (k : Fin 4) (ω : Fin 4 → Bool) (t : ℝ) :
    (∫ μ in (-1 : ℝ)..1, μ ^ 0 * cwSys.kernel k ω t μ) = cwS (ω k) := by
  have hfn : (fun μ : ℝ ↦ μ ^ 0 * cwSys.kernel k ω t μ) =
      fun μ ↦ cwS (ω k) * (μ ^ 0 * cwG μ) := by
    ext μ; dsimp only [cwSys]; ring
  rw [hfn, intervalIntegral.integral_const_mul, cwG_full0, mul_one]

private lemma cw_kernel_cellMoment (k : Fin 4) (i : Fin 2) (ω : Fin 4 → Bool) :
    microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i = cwS (ω k) := by
  rw [microCellMoment_def, cw_dx1 i, inv_one, one_mul]
  simp_rw [cw_kernel_int, intervalIntegral.integral_const, smul_eq_mul, ← cellWidth_def,
    cw_dx1 i, one_mul]

private lemma cw_Xref_eq (k : Fin 4) (i : Fin 2) (ω : Fin 4 → Bool) :
    cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω *
      microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i = cwS (ω k) := by
  rw [cw_kernel_cellMoment]; dsimp only [cwSys]; norm_num

private lemma cw_mean_eval (f : Bool → ℝ) (k : Fin 4) :
    ∫ ω, f (ω k) ∂cwP = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsProbabilityMeasure cwMu0 := cwMu0_isProb
  have hm : Measure.map (fun ω : Fin 4 → Bool ↦ ω k) cwP = cwMu0 :=
    (measurePreserving_eval (fun _ : Fin 4 ↦ cwMu0) k).map_eq
  calc ∫ ω, f (ω k) ∂cwP
      = ∫ b, f b ∂(Measure.map (fun ω : Fin 4 → Bool ↦ ω k) cwP) :=
        (integral_map (measurable_pi_apply k).aemeasurable
          (measurable_of_finite f).aestronglyMeasurable).symm
    _ = ∫ b, f b ∂cwMu0 := by rw [hm]
    _ = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
        rw [cwMu0, integral_bernoulliMeasure]
        simp only [smul_eq_mul]; change (1 / 2 : ℝ) * f true + (1 - 1 / 2 : ℝ) * f false = _; ring

private lemma cw_w_pt (ω : Fin 4 → Bool) (i : Fin 2) :
    |(4 : ℝ)⁻¹ * ∑ k : Fin 4,
      (cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω -
        cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
          (cwStep1 ω).edgeCurrent k ω) *
        microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i| ≤ 1 / 6400 := by
  simp_rw [cw_kernel_cellMoment]
  have hweq : ∀ k : Fin 4,
      cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω -
        cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
          (cwStep1 ω).edgeCurrent k ω = -cwJ0 ω := fun k ↦ by
    dsimp only [cwSys]; rw [(cw_step1_eq ω).1]; dsimp only [cwPhiBar1]; ring
  simp_rw [hweq, ← Finset.mul_sum, show (4 : ℝ)⁻¹ * (-cwJ0 ω * ∑ k : Fin 4, cwS (ω k)) =
      (-cwJ0 ω) * cwC ω from by dsimp only [cwC]; ring, abs_mul, abs_neg]
  calc |cwJ0 ω| * |cwC ω| ≤ (1 / 400 : ℝ) * (1 / 32 : ℝ) :=
        mul_le_mul (cwJ0_abs ω) (cwC_abs ω) (abs_nonneg _) (by norm_num)
    _ ≤ 1 / 6400 := by norm_num

/-- **Non-vacuity coupled multi-step stochastic-closure convergence and MSE witness**:
constructs a `CorrelatedMCParticleSystem` on `uniformTwoCellMesh` (`Ω = Fin 4 → Bool`) whose
step-`1` macro flux `(correlatedMCHMMTOrbitStep sys ω ... 1).cellFluxMacro` varies strictly
with the stochastic sample path `ω` (`step1 (fun _ ↦ true) ≠ step1 (fun _ ↦ false)`), while
`(step1 ω).cellFluxTotal` satisfies both `hmmt_coupled_l2_convergence_rate` and
`hmmt_coupled_mse_lt_mc`. -/
theorem exists_nonvacuous_coupled_hmmt_convergence_witness :
    ∃ (P : Measure (Fin 4 → Bool)) (_ : IsProbabilityMeasure P)
      (sys : CorrelatedMCParticleSystem 2 4 (Fin 4 → Bool))
      (X_mc : Fin 4 → Fin 2 → (Fin 4 → Bool) → ℝ),
      let hdx : ∀ i : Fin 2, 0 < cellWidth uniformTwoCellMesh i :=
        fun i ↦ cellWidth_pos isSlabMesh_uniformTwoCellMesh.strictMono i
      let hσt : ∀ _i : Fin 2, (0 : ℝ) < 1 := fun _ ↦ one_pos
      let hσs : ∀ _i : Fin 2, (1 / 2 : ℝ) ≤ 1 := fun _ ↦ by norm_num
      let step1 : (Fin 4 → Bool) → HMMTStepResult 2 := fun ω ↦
        correlatedMCHMMTOrbitStep sys ω uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2)
          (fun _ ↦ 1) 1 (1 / 2) 1 (-1 / 2) hdx hσt hσs 1
      (step1 (fun _ ↦ true)).cellFluxMacro 0 ≠ (step1 (fun _ ↦ false)).cellFluxMacro 0 ∧
      (∫ ω : Fin 4 → Bool, (∑ i : Fin 2, (cellWidth uniformTwoCellMesh i / 2) *
          |cellAverage (fun _ ↦ (2 : ℝ)) uniformTwoCellMesh i -
            (step1 ω).cellFluxTotal i| ^ (2 : ℝ)) ∂P) ^ (1 / 2 : ℝ) ≤
        Real.sqrt (2 * (1 / 1000 : ℝ) / (2 * (1 / 2) * (1 / 3))) + (1 / 6400 : ℝ) +
          2 * (4 : ℝ) ^ (-(1 / 2 : ℝ)) *
            (∑ i : Fin 2, (cellWidth uniformTwoCellMesh i / 2) * (1 / 16 : ℝ) ^ (2 : ℝ)) ^
              (1 / 2 : ℝ) ∧
      (∀ i : Fin 2,
        ∫ ω, (2 - (step1 ω).cellFluxTotal i) ^ 2 ∂P <
          ∫ ω, (2 - (4 : ℝ)⁻¹ * ∑ k : Fin 4, X_mc k i ω) ^ 2 ∂P) := by
  have : IsProbabilityMeasure cwP := cwP_isProb
  have hcp_int : Integrable (fun ω ↦
      let st := correlatedMCHMMTOrbitState cwSys ω uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2)
        (fun _ ↦ 1) 1 (1 / 2) 1 (-1 / 2) cw_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num) 1
      let res := cwStep1 ω
      closurePerturbEnergy uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) 1 1
        (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) (-1 / 2) (1 / 2)
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        res.edgeFluxMacro res.cellFluxMacro) cwP := Integrable.of_finite
  have hcp_le : (∫ ω : Fin 4 → Bool,
      let st := correlatedMCHMMTOrbitState cwSys ω uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2)
        (fun _ ↦ 1) 1 (1 / 2) 1 (-1 / 2) cw_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num) 1
      let res := cwStep1 ω
      closurePerturbEnergy uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) 1 1
        (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) (-1 / 2) (1 / 2)
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        res.edgeFluxMacro res.cellFluxMacro ∂cwP) ≤ 1 / 1000 := by
    calc _ ≤ ∫ _ : Fin 4 → Bool, (1 / 1000 : ℝ) ∂cwP :=
          integral_mono hcp_int (integrable_const _) cw_cp_le_pt
      _ = 1 / 1000 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hμ_int : ∀ ω k (i : Fin 2), ∀ t ∈ Set.uIcc (uniformTwoCellMesh i.castSucc)
      (uniformTwoCellMesh i.succ),
      IntervalIntegrable (fun μ ↦ μ ^ 0 * cwSys.kernel k ω t μ) volume (-1) 1 :=
    fun ω k _ _ _ ↦ by
      dsimp only [cwSys, cwG]; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have ht_int : ∀ ω k (i : Fin 2), IntervalIntegrable
      (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * cwSys.kernel k ω t μ) volume
      (uniformTwoCellMesh i.castSucc) (uniformTwoCellMesh i.succ) := fun ω k i ↦ by
    simp_rw [cw_kernel_int]; exact intervalIntegrable_const
  have hXref_m : ∀ k i, Measurable (fun ω ↦ cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω *
      microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i) := fun k i ↦ by
    simp_rw [cw_Xref_eq]; exact (measurable_of_finite cwS).comp (measurable_pi_apply k)
  have hXref_lp : ∀ i k, MemLp (fun ω ↦ cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω *
      microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i) (ENNReal.ofReal 2) cwP :=
    fun i k ↦ by
      simp_rw [cw_Xref_eq]
      exact MemLp.of_bound
        ((measurable_of_finite cwS).comp (measurable_pi_apply k)).aestronglyMeasurable
        (1 / 32) <| ae_of_all cwP fun ω ↦ by by_cases h : ω k <;> norm_num [cwS, h]
  have hind_ref : ∀ i, iIndepFun (fun k ω ↦ cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω *
      microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i) cwP := fun i ↦ by
    have : IsProbabilityMeasure cwMu0 := cwMu0_isProb
    simp_rw [cw_Xref_eq]
    exact iIndepFun_pi (μ := fun _ : Fin 4 ↦ cwMu0) fun _ ↦
      (measurable_of_finite cwS).aemeasurable
  have hmean_ref : ∀ i k, ∫ ω, cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω *
      microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i ∂cwP = 0 := fun i k ↦ by
    simp_rw [cw_Xref_eq, cw_mean_eval]; simp [cwS]
  have hbound_ref : ∀ i k, (∫ ω, |cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω *
      microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i| ^ (2 : ℝ) ∂cwP) ^ (1 / 2 : ℝ) ≤
      (1 / 16 : ℝ) := fun i k ↦ by
    have hsq : (fun ω : Fin 4 → Bool ↦ |cwS (ω k)| ^ (2 : ℝ)) = fun _ ↦ (1 / 1024 : ℝ) := by
      ext ω; by_cases h : ω k <;> norm_num [cwS, h]
    simp_rw [cw_Xref_eq, hsq, integral_const, probReal_univ, one_smul]; norm_num
  have havg_const : ∀ (c' : ℝ) (i : Fin 2), cellAverage (fun _ ↦ c') uniformTwoCellMesh i = c' :=
    fun c' i ↦ by
      have hdx_ne : cellWidth uniformTwoCellMesh i ≠ 0 := (cw_dx i).ne'
      rw [cellAverage_def, intervalIntegral.integral_const, smul_eq_mul,
        ← cellWidth_def uniformTwoCellMesh i]
      field_simp [hdx_ne]
  have hsol_ref : IsDiscreteLOQDSolution uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2)
      (fun _ ↦ 1) (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) (-1 / 2) (1 / 2) 1 (1 / 2) 1 (-1 / 2)
      (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 2) := by
    simpa [initEddington_def, initCL_def, initCR_def] using isDiscreteLOQDSolution_isotropicTwoCell
  have hrate := hmmt_coupled_l2_convergence_rate isSlabMesh_uniformTwoCellMesh (0 : Fin 4) cwSys 1
    (σt := fun _ ↦ 1) (σs := fun _ ↦ 1 / 2) (q := fun _ ↦ 1)
    (EBar_ex := fun _ ↦ 1 / 3) (E_ex := fun _ ↦ 1 / 3) (C_L_ex := -1 / 2) (C_R_ex := 1 / 2)
    (φInPos := 1) (jInPos := 1 / 2) (φInNeg := 1) (jInNeg := -1 / 2)
    (φ := fun _ ↦ 2) (J_cont := fun _ ↦ 0) (J_cont' := fun _ ↦ 0) (S_cont := fun _ ↦ 2 / 3)
    (c_abs := 1 / 2) (σt_max := 1) (E_min := 1 / 3) (L_J := 0)
    cw_dx (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ one_pos) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) (fun _ ↦ le_rfl)
    (by norm_num) (by norm_num) le_rfl (fun _ ↦ continuousOn_const)
    (fun _ t _ ↦ (hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun _ _ ↦ rfl) rfl)
    (fun _ ↦ continuousOn_const) (fun _ _ _ ↦ by norm_num)
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
    (fun _ t _ ↦ by simpa using hasDerivWithinAt_const t _ (2 / 3 : ℝ))
    (fun _ _ _ _ _ ↦ by simp) (fun _ ↦ by norm_num)
    (fun i ↦ by rw [havg_const, havg_const]; norm_num)
    (by norm_num) (by norm_num) hsol_ref hμ_int ht_int
    (σ := fun _ ↦ (1 / 16 : ℝ)) (E_closure := 1 / 1000) (σ_w := 1 / 6400)
    hXref_m hXref_lp hind_ref hmean_ref hbound_ref
    (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
    (fun i ↦ MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable (1 / 6400)
      (ae_of_all cwP fun ω ↦ by
        have hw := cw_w_pt ω i
        dsimp only [cwStep1] at hw
        simpa only [Real.norm_eq_abs, Nat.cast_ofNat] using hw))
    (by
      have hint_w : Integrable (fun ω : Fin 4 → Bool ↦ ∑ i : Fin 2,
          (cellWidth uniformTwoCellMesh i / 2) *
            |(4 : ℝ)⁻¹ * ∑ k : Fin 4,
              (cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω -
                cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
                  (cwStep1 ω).edgeCurrent k ω) *
                microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i| ^ (2 : ℝ)) cwP :=
        Integrable.of_finite
      have hle_pt : ∀ ω : Fin 4 → Bool, (∑ i : Fin 2, (cellWidth uniformTwoCellMesh i / 2) *
            |(4 : ℝ)⁻¹ * ∑ k : Fin 4,
              (cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω -
                cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
                  (cwStep1 ω).edgeCurrent k ω) *
                microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i| ^ (2 : ℝ)) ≤
            (1 / 6400 : ℝ) ^ 2 := fun ω ↦ by
        simp only [cw_dx1]
        have hp0 : |(4 : ℝ)⁻¹ * ∑ k : Fin 4,
            (cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω -
              cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
                (cwStep1 ω).edgeCurrent k ω) *
              microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 0| ^ (2 : ℝ) ≤
            (1 / 6400 : ℝ) ^ 2 := by
          rw [Real.rpow_two]; exact pow_le_pow_left₀ (abs_nonneg _) (cw_w_pt ω 0) 2
        have hp1 : |(4 : ℝ)⁻¹ * ∑ k : Fin 4,
            (cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω -
              cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
                (cwStep1 ω).edgeCurrent k ω) *
              microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 1| ^ (2 : ℝ) ≤
            (1 / 6400 : ℝ) ^ 2 := by
          rw [Real.rpow_two]; exact pow_le_pow_left₀ (abs_nonneg _) (cw_w_pt ω 1) 2
        rw [Fin.sum_univ_two]; linarith
      have hint_le : (∫ ω : Fin 4 → Bool, ∑ i : Fin 2, (cellWidth uniformTwoCellMesh i / 2) *
            |(4 : ℝ)⁻¹ * ∑ k : Fin 4,
              (cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω -
                cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
                  (cwStep1 ω).edgeCurrent k ω) *
                microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i| ^ (2 : ℝ) ∂cwP) ≤
          (1 / 6400 : ℝ) ^ 2 :=
        (integral_mono hint_w (integrable_const _) hle_pt).trans_eq
          (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq (by norm_num)))
    hcp_int hcp_le
  simp only [mul_zero, zero_div, zero_mul, zero_add, Nat.cast_ofNat] at hrate
  have hXmc_lp : ∀ i k, MemLp (cwXmc k i) (ENNReal.ofReal 2) cwP := fun i k ↦
    MemLp.of_bound
      ((measurable_of_finite cwT).comp (measurable_pi_apply k)).aestronglyMeasurable 3 <|
      ae_of_all cwP fun ω ↦ by by_cases h : ω k <;> norm_num [cwXmc, cwT, h]
  have hindMC : ∀ i, iIndepFun (fun k ↦ cwXmc k i) cwP := fun _ ↦ by
    have : IsProbabilityMeasure cwMu0 := cwMu0_isProb
    exact iIndepFun_pi (μ := fun _ : Fin 4 ↦ cwMu0) fun _ ↦
      (measurable_of_finite cwT).aemeasurable
  have hmeanMC : ∀ i k, ∫ ω, cwXmc k i ω ∂cwP = 2 := fun i k ↦ by
    rw [show (fun ω ↦ cwXmc k i ω) = fun ω ↦ cwT (ω k) from rfl, cw_mean_eval]
    simp [cwT]; norm_num
  have hvarMC : ∀ i k, ∫ ω, (cwXmc k i ω - 2) ^ 2 ∂cwP = 1 := fun i k ↦ by
    rw [show (fun ω : Fin 4 → Bool ↦ (cwXmc k i ω - 2) ^ 2) = fun _ ↦ (1 : ℝ) by
      ext ω; by_cases h : ω k <;> norm_num [cwXmc, cwT, h],
      integral_const, probReal_univ, one_smul]
  refine ⟨cwP, cwP_isProb, cwSys, cwXmc, cw_nonconst, hrate, fun i ↦ ?_⟩
  have hvar_ref : ∀ k : Fin 4, ∫ ω, (cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω *
      microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i - 0) ^ 2 ∂cwP = (1 / 1024 : ℝ) :=
    fun k ↦ by
      have hsq : (fun ω : Fin 4 → Bool ↦ (cwS (ω k) - 0) ^ 2) = fun _ ↦ (1 / 1024 : ℝ) := by
        ext ω; by_cases h : ω k <;> norm_num [cwS, h]
      simp_rw [cw_Xref_eq, hsq, integral_const, probReal_univ, one_smul]
  have hvar_w_pt : ∀ ω : Fin 4 → Bool,
      ((4 : ℝ)⁻¹ * ∑ k : Fin 4,
        (cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
          (cwStep1 ω).edgeCurrent k ω -
          cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω) *
          microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i) ^ 2 ≤
        (1 / 6400 : ℝ) ^ 2 := fun ω ↦ by
    have hneg : ((4 : ℝ)⁻¹ * ∑ k : Fin 4,
        (cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
          (cwStep1 ω).edgeCurrent k ω -
          cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω) *
          microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i) =
        -((4 : ℝ)⁻¹ * ∑ k : Fin 4,
          (cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω -
            cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
              (cwStep1 ω).edgeCurrent k ω) *
            microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i) := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hneg, neg_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (cw_w_pt ω i) 2
  have hvar_w : ∫ ω, ((4 : ℝ)⁻¹ * ∑ k : Fin 4,
      (cwSys.weight (cwStep1 ω).cellFluxMacro (cwStep1 ω).edgeFluxMacro
        (cwStep1 ω).edgeCurrent k ω -
        cwSys.weight (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) k ω) *
        microCellMoment uniformTwoCellMesh (cwSys.kernel k ω) 0 i) ^ 2 ∂cwP ≤
      (1 / 6400 : ℝ) ^ 2 :=
    (integral_mono Integrable.of_finite (integrable_const _) hvar_w_pt).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hmse := hmmt_coupled_mse_lt_mc (P := cwP) (N := 4) (by norm_num : 0 < 4) cwSys 1 i
    (c_abs := 1 / 2) (E_min := 1 / 3) (V_mc := 1) (E_closure := 1 / 1000)
    (V_w := (1 / 6400) ^ 2) (V_micro := 1 / 1024)
    cw_dx (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ one_pos) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (by norm_num) (fun _ ↦ le_rfl) (by norm_num) (by norm_num) hsol_ref
    (fun ω k ↦ hμ_int ω k i) (fun ω k ↦ ht_int ω k i)
    (fun k ↦ hXmc_lp i k) (hindMC i) (hmeanMC i) (hvarMC i)
    (hXref_lp i) (hind_ref i) (hmean_ref i) hvar_ref
    (measurable_of_finite _)
    (MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable (1 / 6400)
      (ae_of_all cwP fun ω ↦ by
        rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 6400),
          sq_abs]
        have hpt := hvar_w_pt ω
        dsimp only [cwStep1] at hpt
        simpa only [Nat.cast_ofNat] using hpt))
    (by
      have hw := hvar_w
      dsimp only [cwStep1] at hw
      simpa only [Nat.cast_ofNat] using hw) hcp_int hcp_le
    (by rw [cw_dx1 i]; norm_num)
  simpa only [Nat.cast_ofNat, cwStep1] using hmse

/-- Nonzero evaluation witness showing `l2RelError` and `figureOfMerit` do not collapse to `0`. -/
theorem l2RelError_and_figureOfMerit_noncollapse :
    l2RelError ![2, 0] ![1, 0] = (1 / 2 : ℝ) ∧ figureOfMerit ![3, 4] 2 = (1 / 10 : ℝ) := by
  constructor
  · rw [l2RelError_def, discreteL2Norm_def, discreteL2Norm_def]; norm_num [Fin.sum_univ_two]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [figureOfMerit_def, discreteL2Norm_def]; norm_num [Fin.sum_univ_two]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Positivity of cell width on the unit single-cell mesh `![0, 1]`. -/
lemma oneCell_dx (i : Fin 1) : 0 < cellWidth ![0, 1] i := by
  fin_cases i; norm_num [cellWidth_def]

/-- **Non-vacuity witness for Algorithm 1 iteration stabilization**: exhibits a 1-cell slab
problem and an admissibility-preserving micro solver for which `hmmtIterateState`,
`hmmtIterateStep`, and `hmmtIterate_stabilizes_of_fixedPoint` are jointly inhabited. -/
theorem exists_nonvacuous_hmmtIterate_stabilizes :
    ∃ (microSolve : (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (ℝ → ℝ → ℝ))
      (hadm : ∀ st : HMMTClosureState 1, (hst : IsAdmissibleClosures st) →
        IsAdmissibleClosures (stepClosures (hmmtStep ![0, 1] (fun _ ↦ 1) (fun _ ↦ 1 / 2)
          (fun _ ↦ 1) 1 (1 / 2) 1 (-1 / 2) st.edgeEddington st.cellEddington
          st.leftBC st.rightBC oneCell_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num)
          hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve))),
      ∀ ε : ℝ, hmmtConverged ε
        (hmmtIterateStep ![0, 1] (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
          1 (1 / 2) 1 (-1 / 2) oneCell_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num)
          microSolve hadm 0).edgeFluxMacro
        (hmmtIterateStep ![0, 1] (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
          1 (1 / 2) 1 (-1 / 2) oneCell_dx (fun _ ↦ one_pos) (fun _ ↦ by norm_num)
          microSolve hadm 1).edgeFluxMacro := by
  let x : Fin 2 → ℝ := ![0, 1]
  let hσt : ∀ _i : Fin 1, (0 : ℝ) < 1 := fun _ ↦ one_pos
  let hσs : ∀ _i : Fin 1, (1 / 2 : ℝ) ≤ 1 := fun _ ↦ by norm_num
  let microSolve : (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (ℝ → ℝ → ℝ) :=
    fun ΦBar Φ J t μ ↦
      if t ≤ 0 then 1 - macroEdgeP1 Φ J 0 μ
      else if 1 ≤ t then 1 - macroEdgeP1 Φ J 1 μ else 1 - macroCellAvgP1 ΦBar J 0 μ
  have hclosure : ∀ (ΦBar : Fin 1 → ℝ) (Φ J : Fin 2 → ℝ),
      exactDiscreteEdgeEddington Φ (fun j ↦ microEdgeMoment x (microSolve ΦBar Φ J) 0 j)
        (fun j ↦ microEdgeMoment x (microSolve ΦBar Φ J) 2 j) = (fun _ ↦ initEddington) ∧
      exactDiscreteCellEddington ΦBar (fun i ↦ microCellMoment x (microSolve ΦBar Φ J) 0 i)
        (fun i ↦ microCellMoment x (microSolve ΦBar Φ J) 2 i) = (fun _ ↦ initEddington) ∧
      discreteLeftBoundaryFactor (Φ 0) (J 0)
        (∫ μ in (-1 : ℝ)..0, microSolve ΦBar Φ J (x 0) μ)
        (∫ μ in (-1 : ℝ)..0, μ * microSolve ΦBar Φ J (x 0) μ) = initCL ∧
      discreteRightBoundaryFactor (Φ (Fin.last 1)) (J (Fin.last 1))
        (∫ μ in (0 : ℝ)..1, microSolve ΦBar Φ J (x (Fin.last 1)) μ)
        (∫ μ in (0 : ℝ)..1, μ * microSolve ΦBar Φ J (x (Fin.last 1)) μ) = initCR := by
    intro ΦBar Φ J
    have hc_edg : ∀ j : Fin 2, Continuous (macroEdgeP1 Φ J j) := fun j ↦
      show Continuous (fun μ ↦ macroEdgeP1 Φ J j μ) by simp_rw [macroEdgeP1_def]; fun_prop
    have h_edg : ∀ j : Fin 2, microSolve ΦBar Φ J (x j) = fun μ ↦ 1 - macroEdgeP1 Φ J j μ := by
      intro j; fin_cases j <;> ext μ <;> simp [microSolve, x]
    have hm_int : ∀ (j : Fin 2) (n : ℕ) (a b : ℝ),
        IntervalIntegrable (fun μ ↦ μ ^ n * microSolve ΦBar Φ J (x j) μ) volume a b :=
      fun j n a b ↦ by
        rw [h_edg j]
        exact ((continuous_pow n).mul (continuous_const.sub (hc_edg j))).intervalIntegrable a b
    have hsub : ∀ (a b : ℝ) {g : ℝ → ℝ} (n : ℕ), Continuous g →
        (∫ μ in a..b, μ ^ n * (1 - g μ)) = (∫ μ in a..b, μ ^ n) - ∫ μ in a..b, μ ^ n * g μ :=
      fun a b g n hg ↦ by
        rw [show (fun μ ↦ μ ^ n * (1 - g μ)) = fun μ ↦ μ ^ n - μ ^ n * g μ from funext fun _ ↦
          by ring]
        exact intervalIntegral.integral_sub ((continuous_pow n).intervalIntegrable a b)
          (((continuous_pow n).mul hg).intervalIntegrable a b)
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext j; rw [exactDiscreteEdgeEddington_def, microEdgeMoment_def, microEdgeMoment_def,
        h_edg j, hsub (-1) 1 0 (hc_edg j), hsub (-1) 1 2 (hc_edg j)]
      simp only [pow_zero, one_mul, integral_one_neg_one_one, integral_macroEdgeP1,
        integral_sq_neg_one_one, integral_sq_mul_macroEdgeP1, initEddington_def]
      rw [show (1 / 3 : ℝ) * Φ j + (2 / 3 - 1 / 3 * Φ j) = 2 / 3 by ring,
        show Φ j + (2 - Φ j) = 2 by ring]; norm_num
    · ext i; fin_cases i
      have hc_avg : Continuous (macroCellAvgP1 ΦBar J 0) :=
        show Continuous (fun μ ↦ macroCellAvgP1 ΦBar J 0 μ) by
          simp_rw [macroCellAvgP1_def]; fun_prop
      have h_int : ∀ n : ℕ, microCellMoment x (microSolve ΦBar Φ J) n 0 =
          ∫ μ in (-1 : ℝ)..1, μ ^ n * (1 - macroCellAvgP1 ΦBar J 0 μ) := fun n ↦ by
        rw [microCellMoment_def, show x (Fin.castSucc 0) = 0 from rfl,
          show x (Fin.succ 0) = 1 from rfl, show cellWidth x 0 = 1 by norm_num [cellWidth_def, x],
          inv_one, one_mul]
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
            (∫ μ in (-1 : ℝ)..1, μ ^ n * microSolve ΦBar Φ J t μ) =
              ∫ μ in (-1 : ℝ)..1, μ ^ n * (1 - macroCellAvgP1 ΦBar J 0 μ) := by
          filter_upwards [show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp] with t ht hmem
          rw [Set.uIoc_of_le zero_le_one] at hmem
          have heq : microSolve ΦBar Φ J t = fun μ ↦ 1 - macroCellAvgP1 ΦBar J 0 μ := by
            ext μ; simp [microSolve, not_le.mpr hmem.1, not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
          rw [heq]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, sub_zero,
          one_smul]
      change exactDiscreteCellEddington ΦBar _ _ 0 = initEddington
      rw [exactDiscreteCellEddington_def, h_int 0, h_int 2, hsub (-1) 1 0 hc_avg,
        hsub (-1) 1 2 hc_avg]
      simp only [pow_zero, one_mul, integral_one_neg_one_one, integral_macroCellAvgP1,
        integral_sq_neg_one_one, integral_sq_mul_macroCellAvgP1, initEddington_def]
      rw [show (1 / 3 : ℝ) * ΦBar 0 + (2 / 3 - 1 / 3 * ΦBar 0) = 2 / 3 by ring,
        show ΦBar 0 + (2 - ΦBar 0) = 2 by ring]; norm_num
    · rw [show x 0 = 0 from rfl, discreteLeftBoundaryFactor_eq_leftBoundaryFactor Φ J _
        (by simpa [x] using hm_int 0 0 (-1) 0) (by simpa [x] using hm_int 0 1 (-1) 0),
        leftBoundaryFactor_def]
      have hψ : ∀ μ, macroEdgeP1 Φ J 0 μ + microSolve ΦBar Φ J 0 μ = 1 := fun μ ↦ by
        have := congrFun (h_edg 0) μ; simp only [x, Matrix.cons_val_zero] at this; rw [this]; ring
      simp_rw [hψ, mul_one, integral_id_neg_one_zero, integral_one_neg_one_zero, div_one,
        initCL_def]
    · rw [show x (Fin.last 1) = 1 from rfl,
        discreteRightBoundaryFactor_eq_rightBoundaryFactor Φ J 1 _
          (by simpa [x] using hm_int 1 0 0 1) (by simpa [x] using hm_int 1 1 0 1),
        rightBoundaryFactor_def]
      have hψ : ∀ μ, macroEdgeP1 Φ J (Fin.last 1) μ + microSolve ΦBar Φ J 1 μ = 1 := fun μ ↦ by
        have := congrFun (h_edg 1) μ
        simp only [x, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
        rw [show (Fin.last 1 : Fin 2) = 1 from rfl, this]; ring
      simp_rw [hψ, mul_one, integral_id_zero_one, integral_one_zero_one, div_one, initCR_def]
  have hadm : ∀ st : HMMTClosureState 1, (hst : IsAdmissibleClosures st) →
      IsAdmissibleClosures (stepClosures (hmmtStep x (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
        1 (1 / 2) 1 (-1 / 2) st.edgeEddington st.cellEddington st.leftBC st.rightBC
        oneCell_dx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve)) := fun st hst ↦ by
    rcases hclosure _ _ _ with ⟨h1, h2, h3, h4⟩
    rw [stepClosures_hmmtStep, h1, h2, h3, h4, ← initHMMTClosureState_def]
    exact initHMMTClosureState_admissible 1
  have hfp :
      let st := hmmtIterateState x (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
        1 (1 / 2) 1 (-1 / 2) oneCell_dx hσt hσs microSolve hadm 0
      let hst := hmmtIterateState_admissible x (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
        1 (1 / 2) 1 (-1 / 2) oneCell_dx hσt hσs microSolve hadm 0
      IsHMMTFixedPoint x (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
        1 (1 / 2) 1 (-1 / 2) st.edgeEddington st.cellEddington st.leftBC st.rightBC
        oneCell_dx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve := by
    rw [isHMMTFixedPoint_iff]; exact hclosure _ _ _
  exact ⟨microSolve, hadm, (hmmtIterate_stabilizes_of_fixedPoint x (fun _ ↦ 1) (fun _ ↦ 1 / 2)
    (fun _ ↦ 1) 1 (1 / 2) 1 (-1 / 2) oneCell_dx hσt hσs microSolve hadm 0 hfp).2⟩

end SupplementalWitnesses

end Papers.arxiv_2607_01346
