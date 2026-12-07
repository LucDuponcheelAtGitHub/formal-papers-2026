module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Luo, Pedro Henrique Silva Coutinho,
   Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstic, "Towards Co-Designed
   Event-Triggered Extremum Seeking", arXiv:2608.10246v1, https://arxiv.org/abs/2608.10246v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2608_10246.CoDesignLMI
public import Papers.arxiv_2608_10246.OptimizationAndBenchmark
public import Papers.arxiv_2608_10246.ProblemFormulation
public import Papers.arxiv_2608_10246.ZenoAnalysis

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stability, Convergence, Formal Refutation, and Benchmark Non-Vacuity

Formalizes Section III-B (Theorem 1, `Eqs. (44)–(45)`, `line 274`, `lines 522–560`) and verifies
formal refutations and
standing-hypothesis non-vacuity for Luo, Coutinho, Rodrigues, Oliveira, and Krstic,
*"Towards Co-Designed Event-Triggered Extremum Seeking"* (`arXiv:2608.10246`):

1. **Polytope positive definiteness & average parameter error exponential decay**
   (`\label{eq:theta_bound}`–`\label{eq:tilde_theta_av_exp}`): `posDef_of_inHessianPolytope` and
   `average_state_exp_stability`.
2. **Closed-form oscillatory primitives** (`deltaScriptHPrimitive`,
   `hasDerivAt_deltaScriptHPrimitive`, `deltaScriptHPrimitiveEnvelope`,
   `norm_deltaScriptHPrimitive_le`): exact trigonometric antiderivatives of `Δℋ*(t)` with uniform
   `O(1/ω)` operator-norm bounds.
3. **Formal refutation of Theorem 1 & `O(1/ω)` gradient proximity**:
   - `no_actualClosedLoopTrajectory_of_coDesignLMIFeasible`: under all standing hypotheses
     (`n ≥ 1`, `HVerts` symmetric positive definite, `W, Q̃_G` positive definite, `η ≥ 0`,
     `CoDesignLMIFeasible`, `H* ∈ InHessianPolytope`, `a_i ≠ 0`, `NonResonantFrequencyRatio ω'`,
     `ω > 0`), no actual closed-loop trajectory `IsActualClosedLoopTrajectory` exists because
     the co-design LMI forces `Q_G ≺ Q_e` while `Ĝ(0) = 0`, collapsing `Ĝ ≡ 0` on `[0, t_1)`
     and contradicting `H* ≻ 0` at `s → 0⁺`.
   - `no_exactGradientActualTrajectory_of_coDesignLMIFeasible`: the identical collapse occurs if
     the exact nonlinear gradient estimate `gradientEstimate` (`\label{eq:grad_est}`) is used.
   - `not_gradientEstimate_averaging_proximity`: refutes `‖Ĝ(t) - Ĝ_av(t)‖ ≤ O(1/ω)`
     (`L_CSS2026.tex:554`) at `t = 0`.
4. **Constructive Section IV non-vacuity**
   (`benchmark_standing_hypotheses_and_average_trajectory_nonvacuity`):
   proves that the Section IV 2D benchmark jointly satisfies Assumptions 1–2, `CoDesignSDPFeasible`,
   `CoDesignLMIFeasible` (`η = 1`), and admits an explicit infinite Zeno-free average closed-loop
   trajectory (`IsAverageClosedLoopTrajectory`) attaining `average_state_exp_stability` and
   `zeno_free_average_min_inter_event_time`.

## Main declarations

- `posDef_of_inHessianPolytope`, `average_state_exp_stability`
- `deltaScriptHPrimitive`, `hasDerivAt_deltaScriptHPrimitive`, `deltaScriptHPrimitiveEnvelope`,
  `norm_deltaScriptHPrimitive_le`
- `no_actualClosedLoopTrajectory_of_coDesignLMIFeasible`,
  `no_exactGradientActualTrajectory_of_coDesignLMIFeasible`,
  `not_gradientEstimate_averaging_proximity`
- `benchmark_standing_hypotheses_and_average_trajectory_nonvacuity`

## Source correspondence

Corresponds to `L_CSS2026.tex`, Section III-B
(`\label{thm:NETESC_1_siso}`, `\label{eq:theta_bound}`–`\label{eq:tilde_theta_av_exp}`,
`lines 522–560`) and Section IV (`lines 722–755`).

## Formalization notes

See `README.md#formalization-notes`: Theorem 1 is
irreparably false under the paper's own standing hypotheses because the co-design LMI forces
`Q_G ≺ Q_e` while `Ĝ(0) = 0`, so no actual ETM trajectory exists beyond `t_0 = 0`, and
`L_CSS2026.tex:554` (`‖Ĝ(t) - Ĝ_av(t)‖ ≤ O(1/ω)`) fails at `t = 0`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2608_10246

noncomputable section

/-! ### 1. Polytopic Positive Definiteness & Average State Exponential Decay -/

section AverageStateStability

variable {n N : ℕ}

/-- Every convex combination `H* ∈ InHessianPolytope HVerts` of positive definite vertices is
positive definite. -/
theorem posDef_of_inHessianPolytope {HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hVertPos : ∀ i : Fin N, (HVerts i).PosDef)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hHStar : InHessianPolytope HVerts HStar) :
    HStar.PosDef := by
  obtain ⟨α, rfl⟩ := hHStar
  have hα_sum : ∑ i : Fin N, α.weights i = 1 := by
    rw [← α.total, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [polytopicHessian_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, star_trivial, ((hVertPos i).isHermitian).eq]
  · simp only [polytopicHessian_def, Matrix.sum_mulVec, dotProduct_sum]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ star x ⬝ᵥ (α.weights i • HVerts i) *ᵥ x := fun i _ ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (α.nonneg i) ((hVertPos i).posSemidef.dotProduct_mulVec_nonneg x)
    have hpos_i : ∃ i ∈ (Finset.univ : Finset (Fin N)),
        0 < star x ⬝ᵥ (α.weights i • HVerts i) *ᵥ x := by
      have hne0 : ∃ i : Fin N, α.weights i ≠ 0 := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ i : Fin N, α.weights i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
        linarith
      obtain ⟨i, hi⟩ := hne0
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (lt_of_le_of_ne (α.nonneg i) hi.symm) ((hVertPos i).dotProduct_mulVec_pos hx)
    exact Finset.sum_pos' hnonneg hpos_i

/-- Exponential stability of the average parameter estimation error `θ̃_av`
(`\label{eq:theta_bound}`–`\label{eq:tilde_theta_av_exp}`):
`‖θ̃_av(s)‖ ≤ κ_θ * exp(-η * s) * ‖θ̃_av(0)‖` with `κ_θ = κ * ‖H*⁻¹‖ * ‖H*‖`. -/
theorem average_state_exp_stability [NeZero n]
    {HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hVertPos : ∀ i : Fin N, (HVerts i).PosDef)
    {W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hQG : QtildeG.PosDef)
    {η : ℝ}
    (hLMI : CoDesignLMIFeasible HVerts W Z QtildeE QtildeG η)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hHStar : InHessianPolytope HVerts HStar)
    {t : ℕ → ℝ} {GHatAv θTildeAv eAv : ℝ → EuclideanSpace ℝ (Fin n)}
    (hTraj : IsAverageClosedLoopTrajectory HStar
      (Z * W⁻¹) (QtildeG⁻¹) (W⁻¹ * QtildeE * W⁻¹) t GHatAv θTildeAv eAv)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖θTildeAv s‖ ≤
      (Real.sqrt ((hW.inv).isHermitian.maxEigenvalue / (hW.inv).isHermitian.minEigenvalue) *
        ‖HStar⁻¹‖ * ‖HStar‖) * Real.exp (-η * s) * ‖θTildeAv 0‖ := by
  have hHStarPos : HStar.PosDef := posDef_of_inHessianPolytope hVertPos hHStar
  have hVertSymm : ∀ i : Fin N, (HVerts i).IsSymm := fun i ↦
    Matrix.isHermitian_iff_isSymm.mp (hVertPos i).isHermitian
  let _ : Invertible HStar := hHStarPos.isUnit.invertible
  have hθ_eq : ∀ u ∈ Ici (0 : ℝ), θTildeAv u = HStar⁻¹.toEuclideanLin (GHatAv u) := by
    intro u hu
    rw [hTraj.2.2.2.2.1 u hu]
    ext i
    have hmul := congr_fun (Matrix.mulVec_mulVec (θTildeAv u).ofLp HStar⁻¹ HStar) i
    rw [Matrix.inv_mul_of_invertible HStar, Matrix.one_mulVec] at hmul
    simp [Matrix.toLpLin_apply]
  have hθ_bound : ‖θTildeAv s‖ ≤ ‖HStar⁻¹‖ * ‖GHatAv s‖ := by
    rw [hθ_eq s hs]
    exact HStar⁻¹.l2_opNorm_mulVec (GHatAv s)
  have hG0_bound : ‖GHatAv 0‖ ≤ ‖HStar‖ * ‖θTildeAv 0‖ := by
    rw [hTraj.2.2.2.2.1 0 le_rfl]
    exact HStar.l2_opNorm_mulVec (θTildeAv 0)
  have hG_exp := coDesign_average_exp_stability hVertSymm hW hQG hLMI hHStar hTraj hs
  set κ := Real.sqrt ((hW.inv).isHermitian.maxEigenvalue / (hW.inv).isHermitian.minEigenvalue)
  calc ‖θTildeAv s‖
      ≤ ‖HStar⁻¹‖ * ‖GHatAv s‖ := hθ_bound
    _ ≤ ‖HStar⁻¹‖ * (κ * Real.exp (-η * s) * ‖GHatAv 0‖) :=
        mul_le_mul_of_nonneg_left hG_exp (norm_nonneg _)
    _ ≤ ‖HStar⁻¹‖ * (κ * Real.exp (-η * s) * (‖HStar‖ * ‖θTildeAv 0‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hG0_bound (by positivity)) (norm_nonneg _)
    _ = (κ * ‖HStar⁻¹‖ * ‖HStar‖) * Real.exp (-η * s) * ‖θTildeAv 0‖ := by ring

end AverageStateStability

/-! ### 2. Closed-Form Oscillatory Primitives for `Δℋ*(t)` -/

section OscillatoryPrimitives

variable {n : ℕ}

/-- Explicit time-antiderivative matrix of `deltaScriptH HStar a ω' ω t` (`O(1/ω)` primitive). -/
def deltaScriptHPrimitive (HStar : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (ω' : Fin n → ℚ) (ω t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    -HStar i j * (Real.sin (2 * perturbationFreq ω' ω i * t) / (2 * perturbationFreq ω' ω i)) +
      ∑ k ∈ Finset.univ.erase i, HStar k j * (a.ofLp k / a.ofLp i) *
        (Real.sin ((perturbationFreq ω' ω i - perturbationFreq ω' ω k) * t) /
           (perturbationFreq ω' ω i - perturbationFreq ω' ω k) -
         Real.sin ((perturbationFreq ω' ω i + perturbationFreq ω' ω k) * t) /
           (perturbationFreq ω' ω i + perturbationFreq ω' ω k))

private lemma hasDerivAt_sin_div_freq {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t := by
  have hd : HasDerivAt (fun s ↦ Real.sin (c * s)) (Real.cos (c * t) * c) t := by
    change HasDerivAt (Real.sin ∘ fun s ↦ c * s) (Real.cos (c * t) * c) t
    simpa [mul_comm] using (Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id t).const_mul c)
  refine (hd.div_const c).congr_deriv ?_
  field_simp [hc]

/-- Each entry of `deltaScriptHPrimitive` differentiates with respect to `t` to the corresponding
entry of `deltaScriptH`. -/
theorem hasDerivAt_deltaScriptHPrimitive {ω' : Fin n → ℚ} (hω' : NonResonantFrequencyRatio ω')
    {ω : ℝ} (hω : ω ≠ 0) (HStar : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ deltaScriptHPrimitive HStar a ω' ω s i j)
      (deltaScriptH HStar a ω' ω t i j) t := by
  simp only [deltaScriptHPrimitive, deltaScriptH_def, Matrix.of_apply, perturbationFreq_def]
  have h1 : 2 * ((ω' i : ℝ) * ω) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr (hω'.1 i)) hω)
  have hd1 := (hasDerivAt_sin_div_freq h1 t).const_mul (-HStar i j)
  have hd2 : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.univ.erase i, HStar k j * (a.ofLp k / a.ofLp i) *
        (Real.sin (((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) * s) / ((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) -
         Real.sin (((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) * s) / ((ω' i : ℝ) * ω + (ω' k : ℝ) * ω)))
      (∑ k ∈ Finset.univ.erase i, HStar k j * (a.ofLp k / a.ofLp i) *
        (Real.cos (((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) * t) -
         Real.cos (((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) * t))) t := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hsub : (ω' i : ℝ) * ω - (ω' k : ℝ) * ω ≠ 0 := by
      have hq : ω' i - ω' k ≠ 0 := sub_ne_zero.mpr (hω'.2.1 i k hki.symm)
      have hq' : ((ω' i - ω' k : ℚ) : ℝ) * ω ≠ 0 := mul_ne_zero (Rat.cast_ne_zero.mpr hq) hω
      simpa [Rat.cast_sub, sub_mul] using hq'
    have hadd : (ω' i : ℝ) * ω + (ω' k : ℝ) * ω ≠ 0 := by
      have hq : ω' i + ω' k ≠ 0 := fun h ↦ hω'.2.2.2.1 k i k (by linear_combination -h)
      have hq' : ((ω' i + ω' k : ℚ) : ℝ) * ω ≠ 0 := mul_ne_zero (Rat.cast_ne_zero.mpr hq) hω
      rw [Rat.cast_add, add_mul] at hq'
      exact hq'
    exact ((hasDerivAt_sin_div_freq hsub t).sub (hasDerivAt_sin_div_freq hadd t)).const_mul _
  exact hd1.add hd2

/-- Frequency-independent numerator envelope for bounding `‖deltaScriptHPrimitive‖` by `C / ω`. -/
def deltaScriptHPrimitiveEnvelope (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) : ℝ :=
  (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
    (|HStar i j| / (2 * |(ω' i : ℝ)|) +
      ∑ k ∈ Finset.univ.erase i, |HStar k j| * (|a.ofLp k| / |a.ofLp i|) *
        (1 / |(ω' i : ℝ) - (ω' k : ℝ)| + 1 / |(ω' i : ℝ) + (ω' k : ℝ)|))

/-- Uniform `O(1/ω)` operator-norm bound on `deltaScriptHPrimitive HStar a ω' ω t`. -/
theorem norm_deltaScriptHPrimitive_le {ω' : Fin n → ℚ}
    {ω : ℝ} (hω : 0 < ω) (HStar : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    ‖deltaScriptHPrimitive HStar a ω' ω t‖ ≤
      deltaScriptHPrimitiveEnvelope HStar a ω' / ω := by
  let term : Fin n → Fin n → ℝ := fun i j ↦
    |HStar i j| / (2 * |(ω' i : ℝ)|) +
      ∑ k ∈ Finset.univ.erase i, |HStar k j| * (|a.ofLp k| / |a.ofLp i|) *
        (1 / |(ω' i : ℝ) - (ω' k : ℝ)| + 1 / |(ω' i : ℝ) + (ω' k : ℝ)|)
  have hterm_nn : ∀ i j, 0 ≤ term i j := fun i j ↦
    add_nonneg (div_nonneg (abs_nonneg _) (by positivity))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
        (add_nonneg (div_nonneg zero_le_one (abs_nonneg _))
          (div_nonneg zero_le_one (abs_nonneg _))))
  have hentry : ∀ i j : Fin n,
      ‖deltaScriptHPrimitive HStar a ω' ω t i j‖ ≤
        (∑ i' : Fin n, ∑ j' : Fin n, term i' j') / ω := by
    intro i j
    rw [Real.norm_eq_abs]
    have h1 : |deltaScriptHPrimitive HStar a ω' ω t i j| ≤ term i j / ω := by
      simp only [deltaScriptHPrimitive, Matrix.of_apply, perturbationFreq_def, term]
      have ht1 : |-HStar i j * (Real.sin (2 * ((ω' i : ℝ) * ω) * t) /
          (2 * ((ω' i : ℝ) * ω)))| ≤ (|HStar i j| / (2 * |(ω' i : ℝ)|)) / ω := by
        rw [abs_mul, abs_neg, abs_div, abs_mul, abs_mul, abs_two, abs_of_pos hω]
        have hsin : |Real.sin (2 * ((ω' i : ℝ) * ω) * t)| ≤ 1 := Real.abs_sin_le_one _
        have hden_nn : 0 ≤ 2 * (|(ω' i : ℝ)| * ω) := by positivity
        calc |HStar i j| * (|Real.sin (2 * ((ω' i : ℝ) * ω) * t)| / (2 * (|(ω' i : ℝ)| * ω)))
            ≤ |HStar i j| * (1 / (2 * (|(ω' i : ℝ)| * ω))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsin hden_nn) (abs_nonneg _)
          _ = (|HStar i j| / (2 * |(ω' i : ℝ)|)) / ω := by ring
      have ht2 : |∑ k ∈ Finset.univ.erase i, HStar k j * (a.ofLp k / a.ofLp i) *
          (Real.sin (((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) * t) / ((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) -
           Real.sin (((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) * t) / ((ω' i : ℝ) * ω + (ω' k : ℝ) * ω))| ≤
          (∑ k ∈ Finset.univ.erase i, |HStar k j| * (|a.ofLp k| / |a.ofLp i|) *
            (1 / |(ω' i : ℝ) - (ω' k : ℝ)| + 1 / |(ω' i : ℝ) + (ω' k : ℝ)|)) / ω := by
        rw [Finset.sum_div]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_div]
        have hdiff : |Real.sin (((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) * t) /
              ((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) -
            Real.sin (((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) * t) /
              ((ω' i : ℝ) * ω + (ω' k : ℝ) * ω)| ≤
            (1 / |(ω' i : ℝ) - (ω' k : ℝ)| + 1 / |(ω' i : ℝ) + (ω' k : ℝ)|) / ω := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_div,
            show (ω' i : ℝ) * ω - (ω' k : ℝ) * ω = ((ω' i : ℝ) - (ω' k : ℝ)) * ω by ring,
            show (ω' i : ℝ) * ω + (ω' k : ℝ) * ω = ((ω' i : ℝ) + (ω' k : ℝ)) * ω by ring,
            abs_mul, abs_mul, abs_of_pos hω]
          have hs1 : |Real.sin (((ω' i : ℝ) - (ω' k : ℝ)) * ω * t)| /
              (|(ω' i : ℝ) - (ω' k : ℝ)| * ω) ≤ 1 / (|(ω' i : ℝ) - (ω' k : ℝ)| * ω) :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
          have hs2 : |Real.sin (((ω' i : ℝ) + (ω' k : ℝ)) * ω * t)| /
              (|(ω' i : ℝ) + (ω' k : ℝ)| * ω) ≤ 1 / (|(ω' i : ℝ) + (ω' k : ℝ)| * ω) :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
          calc _ ≤ 1 / (|(ω' i : ℝ) - (ω' k : ℝ)| * ω) + 1 / (|(ω' i : ℝ) + (ω' k : ℝ)| * ω) :=
                add_le_add hs1 hs2
            _ = (1 / |(ω' i : ℝ) - (ω' k : ℝ)| + 1 / |(ω' i : ℝ) + (ω' k : ℝ)|) / ω := by ring
        calc |HStar k j| * (|a.ofLp k| / |a.ofLp i|) *
              |Real.sin (((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) * t) /
                  ((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) -
                Real.sin (((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) * t) /
                  ((ω' i : ℝ) * ω + (ω' k : ℝ) * ω)|
            ≤ |HStar k j| * (|a.ofLp k| / |a.ofLp i|) *
                ((1 / |(ω' i : ℝ) - (ω' k : ℝ)| + 1 / |(ω' i : ℝ) + (ω' k : ℝ)|) / ω) :=
              mul_le_mul_of_nonneg_left hdiff (by positivity)
          _ = (|HStar k j| * (|a.ofLp k| / |a.ofLp i|) *
                (1 / |(ω' i : ℝ) - (ω' k : ℝ)| + 1 / |(ω' i : ℝ) + (ω' k : ℝ)|)) / ω := by ring
      calc |(-HStar i j * _) + _|
          ≤ |-HStar i j * _| + |_| := abs_add_le _ _
        _ ≤ (|HStar i j| / (2 * |(ω' i : ℝ)|)) / ω +
              (∑ k ∈ Finset.univ.erase i, |HStar k j| * (|a.ofLp k| / |a.ofLp i|) *
                (1 / |(ω' i : ℝ) - (ω' k : ℝ)| + 1 / |(ω' i : ℝ) + (ω' k : ℝ)|)) / ω :=
            add_le_add ht1 ht2
        _ = _ := by rw [← add_div]
    have hsum_le : term i j ≤ ∑ i' : Fin n, ∑ j' : Fin n, term i' j' :=
      (Finset.single_le_sum (fun j' _ ↦ hterm_nn i j') (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j')
          (Finset.mem_univ i))
    exact h1.trans (div_le_div_of_nonneg_right hsum_le hω.le)
  have heps : 0 ≤ (∑ i' : Fin n, ∑ j' : Fin n, term i' j') / ω :=
    div_nonneg (Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j') hω.le
  calc ‖deltaScriptHPrimitive HStar a ω' ω t‖
      ≤ (Fintype.card (Fin n) : ℝ) * ((∑ i' : Fin n, ∑ j' : Fin n, term i' j') / ω) :=
        Matrix.l2_opNorm_le_card_mul_of_entry_le heps hentry
    _ = deltaScriptHPrimitiveEnvelope HStar a ω' / ω := by
        simp only [Fintype.card_fin, deltaScriptHPrimitiveEnvelope, term]; ring

end OscillatoryPrimitives

/-! ### 3. Formal Refutation of Theorem 1 & Gradient Proximity -/

section Theorem1Refutation

variable {n N : ℕ}

private lemma abs_sin_mul_sub_le (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |Real.sin (c * s) - c * s| ≤ (|c| ^ 3 / 2) * s ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ Real.sin (c * t) - c * t
  let f' : ℝ → ℝ := fun t ↦ c * (Real.cos (c * t) - 1)
  have hf : ∀ t ∈ Icc (0 : ℝ) s, HasDerivWithinAt f (f' t) (Icc (0 : ℝ) s) t := by
    intro t _
    have hsin : HasDerivAt (fun u ↦ Real.sin (c * u)) (Real.cos (c * t) * c) t := by
      change HasDerivAt (Real.sin ∘ fun u ↦ c * u) (Real.cos (c * t) * c) t
      simpa [mul_comm] using (Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id t).const_mul c)
    have hlin : HasDerivAt (fun u ↦ c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact ((hsin.sub hlin).congr_deriv (by ring)).hasDerivWithinAt
  have hbd : ∀ t ∈ Icc (0 : ℝ) s, ‖f' t‖ ≤ |c| ^ 3 * s ^ 2 / 2 := by
    intro t ht
    have hcos : Real.cos (c * t) - 1 = -(2 * Real.sin (c * t / 2) ^ 2) := by
      have h1 := Real.cos_two_mul (c * t / 2)
      have h2 := Real.sin_sq_add_cos_sq (c * t / 2)
      rw [show 2 * (c * t / 2) = c * t by ring] at h1
      linarith
    have hsin_sq : Real.sin (c * t / 2) ^ 2 ≤ (c * t / 2) ^ 2 := by
      have h_abs : |Real.sin (c * t / 2)| ≤ |c * t / 2| := Real.abs_sin_le_abs
      simpa [sq_abs] using sq_le_sq.mpr h_abs
    have ht_sq : t ^ 2 ≤ s ^ 2 := by nlinarith [ht.1, ht.2]
    have hcos_abs : |Real.cos (c * t) - 1| ≤ c ^ 2 * s ^ 2 / 2 := by
      rw [hcos, abs_neg, abs_mul, abs_two, abs_of_nonneg (sq_nonneg _)]
      calc 2 * Real.sin (c * t / 2) ^ 2
          ≤ 2 * (c * t / 2) ^ 2 := mul_le_mul_of_nonneg_left hsin_sq zero_le_two
        _ = (c ^ 2 / 2) * t ^ 2 := by ring
        _ ≤ (c ^ 2 / 2) * s ^ 2 := mul_le_mul_of_nonneg_left ht_sq (by positivity)
        _ = c ^ 2 * s ^ 2 / 2 := by ring
    calc ‖f' t‖
        = |c| * |Real.cos (c * t) - 1| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |c| * (c ^ 2 * s ^ 2 / 2) := mul_le_mul_of_nonneg_left hcos_abs (abs_nonneg _)
      _ = |c| ^ 3 * s ^ 2 / 2 := by rw [← sq_abs c]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd (convex_Icc (0 : ℝ) s)
    ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs] at hmvt
  calc |Real.sin (c * s) - c * s|
      = ‖f s‖ := by rw [Real.norm_eq_abs]
    _ ≤ (|c| ^ 3 * s ^ 2 / 2) * s := hmvt
    _ = (|c| ^ 3 / 2) * s ^ 3 := by ring

private lemma false_of_harmonic_quad_vanishes [NeZero n]
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hHPos : HStar.PosDef)
    {a c : EuclideanSpace ℝ (Fin n)} (ha0 : a.ofLp 0 ≠ 0)
    {ω' : Fin n → ℚ} (hω'0 : ω' 0 ≠ 0) {ω : ℝ} (hω : 0 < ω)
    {Q₀ ε : ℝ} (hε : 0 < ε)
    (hvan : ∀ s ∈ Ioo 0 ε,
      (2 / a.ofLp 0) * Real.sin (perturbationFreq ω' ω 0 * s) *
        (Q₀ + ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪probingSignal a ω' ω s,
            HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ) = 0) :
    False := by
  let ω₀ := perturbationFreq ω' ω 0
  have hω₀ : ω₀ ≠ 0 := mul_ne_zero (Rat.cast_ne_zero.mpr hω'0) hω.ne'
  let ε' := min ε (Real.pi / |ω₀|)
  have hε' : 0 < ε' := lt_min hε (div_pos Real.pi_pos (abs_pos.mpr hω₀))
  let Φ : ℝ → ℝ := fun s ↦
    Q₀ + ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ +
      (1 / 2 : ℝ) * ⟪probingSignal a ω' ω s, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ
  have hΦ_zero : ∀ s ∈ Ioo 0 ε', Φ s = 0 := by
    intro s hs
    have hs_mem : s ∈ Ioo 0 ε := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hlt_pi : |ω₀| * s < Real.pi := by
      have hs_pi : s < Real.pi / |ω₀| := hs.2.trans_le (min_le_right _ _)
      have := mul_lt_mul_of_pos_left hs_pi (abs_pos.mpr hω₀)
      rwa [mul_div_cancel₀ _ (abs_ne_zero.mpr hω₀)] at this
    have hsin_ne : Real.sin (ω₀ * s) ≠ 0 := by
      rcases lt_or_gt_of_ne hω₀ with hneg | hpos
      · have hpos' : 0 < (-ω₀) * s := mul_pos (neg_pos.mpr hneg) hs.1
        have hlt' : (-ω₀) * s < Real.pi := by rwa [abs_of_neg hneg] at hlt_pi
        have hsp := Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
        rw [show ω₀ * s = -((-ω₀) * s) by ring, Real.sin_neg]
        linarith
      · have hpos' : 0 < ω₀ * s := mul_pos hpos hs.1
        have hlt' : ω₀ * s < Real.pi := by rwa [abs_of_pos hpos] at hlt_pi
        exact (Real.sin_pos_of_pos_of_lt_pi hpos' hlt').ne'
    have hprod := hvan s hs_mem
    have hcoeff : (2 / a.ofLp 0) * Real.sin (ω₀ * s) ≠ 0 :=
      mul_ne_zero (div_ne_zero two_ne_zero ha0) hsin_ne
    exact (mul_eq_zero.mp hprod).resolve_left hcoeff
  have hIoo_mem : Ioo (0 : ℝ) ε' ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio ε', isOpen_Iio, hε', fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  let toEuc : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  have hS_cont : Continuous (fun s ↦ probingSignal a ω' ω s) := by
    have hpi : Continuous (fun s (i : Fin n) ↦
        a.ofLp i * Real.sin (perturbationFreq ω' ω i * s)) :=
      continuous_pi fun i ↦ continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    exact toEuc.continuous.comp hpi
  have hH_cont : Continuous (fun s ↦ HStar.toEuclideanLin (probingSignal a ω' ω s)) :=
    HStar.toEuclideanLin.toContinuousLinearMap.continuous.comp hS_cont
  have hΦ_cont : Continuous Φ :=
    (continuous_const.add (Continuous.inner continuous_const hH_cont)).add
      (continuous_const.mul (Continuous.inner hS_cont hH_cont))
  have hQ₀ : Q₀ = 0 := by
    have hlim0 : Tendsto Φ (𝓝[>] 0) (𝓝 Q₀) := by
      have h0 : Φ 0 = Q₀ := by simp [Φ, probingSignal_zero]
      rw [← h0]
      exact (hΦ_cont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    have hlim1 : Tendsto Φ (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem hIoo_mem fun s hs ↦ (hΦ_zero s hs).symm)
    exact tendsto_nhds_unique hlim0 hlim1
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ a.ofLp i * perturbationFreq ω' ω i
  have hv_ne : v ≠ 0 := fun hv0 ↦
    mul_ne_zero ha0 hω₀ (congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp 0) hv0)
  have hS_div : Tendsto (fun s ↦ s⁻¹ • probingSignal a ω' ω s) (𝓝[>] 0) (𝓝 v) := by
    have hpi : Tendsto (fun s (i : Fin n) ↦ s⁻¹ * (probingSignal a ω' ω s).ofLp i)
        (𝓝[>] 0) (𝓝 fun i ↦ v.ofLp i) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have hd : HasDerivAt (fun s ↦ Real.sin (perturbationFreq ω' ω i * s))
          (perturbationFreq ω' ω i) 0 := by
        change HasDerivAt (Real.sin ∘ fun s ↦ perturbationFreq ω' ω i * s)
          (perturbationFreq ω' ω i) 0
        simpa using (Real.hasDerivAt_sin (perturbationFreq ω' ω i * 0)).comp 0
          ((hasDerivAt_id 0).const_mul (perturbationFreq ω' ω i))
      have hslope : Tendsto (slope (fun s ↦ Real.sin (perturbationFreq ω' ω i * s)) 0)
          (𝓝[>] 0) (𝓝 (perturbationFreq ω' ω i)) :=
        (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 fun _ h ↦ h.ne')
      refine (hslope.const_mul (a.ofLp i)).congr' ?_
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun s _ ↦ ?_
      simp [slope, vsub_eq_sub, sub_zero, Real.sin_zero, probingSignal_ofLp_apply]
      ring
    exact (toEuc.continuous.continuousAt.tendsto.comp hpi).congr fun s ↦ by ext i; rfl
  have hH_div : Tendsto (fun s ↦ HStar.toEuclideanLin (s⁻¹ • probingSignal a ω' ω s))
      (𝓝[>] 0) (𝓝 (HStar.toEuclideanLin v)) :=
    HStar.toEuclideanLin.toContinuousLinearMap.continuous.continuousAt.tendsto.comp hS_div
  have hcHv : ⟪c, HStar.toEuclideanLin v⟫_ℝ = 0 := by
    let ψ₁ : ℝ → ℝ := fun s ↦
      ⟪c, HStar.toEuclideanLin (s⁻¹ • probingSignal a ω' ω s)⟫_ℝ +
        (1 / 2 : ℝ) * s * ⟪s⁻¹ • probingSignal a ω' ω s,
          HStar.toEuclideanLin (s⁻¹ • probingSignal a ω' ω s)⟫_ℝ
    have hψ₁_lim : Tendsto ψ₁ (𝓝[>] 0) (𝓝 ⟪c, HStar.toEuclideanLin v⟫_ℝ) := by
      have ht1 : Tendsto (fun s ↦ ⟪c, HStar.toEuclideanLin (s⁻¹ • probingSignal a ω' ω s)⟫_ℝ)
          (𝓝[>] 0) (𝓝 ⟪c, HStar.toEuclideanLin v⟫_ℝ) :=
        tendsto_const_nhds.inner hH_div
      have ht2 : Tendsto (fun s ↦ (1 / 2 : ℝ) * s *
          ⟪s⁻¹ • probingSignal a ω' ω s,
            HStar.toEuclideanLin (s⁻¹ • probingSignal a ω' ω s)⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
        have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have hlin : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (𝓝[>] 0) (𝓝 0) := by
          simpa using hid.const_mul (1 / 2 : ℝ)
        simpa using hlin.mul (hS_div.inner hH_div)
      have hadd := ht1.add ht2
      rwa [add_zero] at hadd
    have hψ₁_zero : Tendsto ψ₁ (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_of_mem hIoo_mem fun s hs ↦ ?_
      have hs0 : s ≠ 0 := hs.1.ne'
      simp only [ψ₁, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hrew : ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪probingSignal a ω' ω s,
            HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ = 0 := by
        simpa [Φ, hQ₀] using hΦ_zero s hs
      calc (0 : ℝ) = s⁻¹ * (⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ +
            (1 / 2 : ℝ) * ⟪probingSignal a ω' ω s,
              HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ) := by rw [hrew, mul_zero]
        _ = s⁻¹ * ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ +
              (1 / 2 : ℝ) * s *
                (s⁻¹ * (s⁻¹ * ⟪probingSignal a ω' ω s,
                  HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ)) := by
            field_simp [hs0]
    exact tendsto_nhds_unique hψ₁_lim hψ₁_zero
  have hrem_lim : Tendsto (fun s ↦ (s ^ 2)⁻¹ • (probingSignal a ω' ω s - s • v))
      (𝓝[>] 0) (𝓝 0) := by
    have hpi : Tendsto (fun s (i : Fin n) ↦
        (s ^ 2)⁻¹ * ((probingSignal a ω' ω s).ofLp i - s * v.ofLp i))
        (𝓝[>] 0) (𝓝 fun _ ↦ 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hup : Tendsto (fun s : ℝ ↦ (|a.ofLp i| * |perturbationFreq ω' ω i| ^ 3 / 2) * s)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hid.const_mul (|a.ofLp i| * |perturbationFreq ω' ω i| ^ 3 / 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_
      have hsin := abs_sin_mul_sub_le (perturbationFreq ω' ω i) hs.le
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg s)]
      have hcoord : (probingSignal a ω' ω s).ofLp i - s * v.ofLp i =
          a.ofLp i * (Real.sin (perturbationFreq ω' ω i * s) -
            perturbationFreq ω' ω i * s) := by
        simp [v]; ring
      rw [hcoord, abs_mul]
      calc (s ^ 2)⁻¹ * (|a.ofLp i| * |Real.sin (perturbationFreq ω' ω i * s) -
            perturbationFreq ω' ω i * s|)
          ≤ (s ^ 2)⁻¹ * (|a.ofLp i| *
              ((|perturbationFreq ω' ω i| ^ 3 / 2) * s ^ 3)) := by gcongr
        _ = (|a.ofLp i| * |perturbationFreq ω' ω i| ^ 3 / 2) * s := by
            field_simp [hs.ne']
    have hcomp := toEuc.continuous.continuousAt.tendsto.comp hpi
    have hlim_eq : toEuc (fun _ ↦ 0) = 0 := map_zero toEuc
    rw [hlim_eq] at hcomp
    exact hcomp.congr fun s ↦ by ext i; rfl
  let ψ₂ : ℝ → ℝ := fun s ↦
    ⟪c, HStar.toEuclideanLin ((s ^ 2)⁻¹ • (probingSignal a ω' ω s - s • v))⟫_ℝ +
      (1 / 2 : ℝ) * ⟪s⁻¹ • probingSignal a ω' ω s,
        HStar.toEuclideanLin (s⁻¹ • probingSignal a ω' ω s)⟫_ℝ
  have hψ₂_lim : Tendsto ψ₂ (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ⟪v, HStar.toEuclideanLin v⟫_ℝ)) := by
    have ht1 : Tendsto
        (fun s ↦ ⟪c, HStar.toEuclideanLin ((s ^ 2)⁻¹ • (probingSignal a ω' ω s - s • v))⟫_ℝ)
        (𝓝[>] 0) (𝓝 0) := by
      have hH_rem :=
        HStar.toEuclideanLin.toContinuousLinearMap.continuous.continuousAt.tendsto.comp hrem_lim
      simpa using tendsto_const_nhds.inner hH_rem
    have ht2 : Tendsto (fun s ↦ (1 / 2 : ℝ) * ⟪s⁻¹ • probingSignal a ω' ω s,
        HStar.toEuclideanLin (s⁻¹ • probingSignal a ω' ω s)⟫_ℝ)
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ⟪v, HStar.toEuclideanLin v⟫_ℝ)) :=
      (hS_div.inner hH_div).const_mul (1 / 2 : ℝ)
    have hadd := ht1.add ht2
    rwa [zero_add] at hadd
  have hψ₂_zero : Tendsto ψ₂ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_of_mem hIoo_mem fun s hs ↦ ?_
    have hs0 : s ≠ 0 := hs.1.ne'
    have hrew : ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪probingSignal a ω' ω s,
          HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ = 0 := by
      simpa [Φ, hQ₀] using hΦ_zero s hs
    simp only [ψ₂, map_sub, map_smul, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hcHv, mul_zero, sub_zero]
    calc (0 : ℝ) = (s ^ 2)⁻¹ * (⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪probingSignal a ω' ω s,
            HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ) := by rw [hrew, mul_zero]
      _ = (s ^ 2)⁻¹ * ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ +
            (1 / 2 : ℝ) * (s⁻¹ * (s⁻¹ * ⟪probingSignal a ω' ω s,
              HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ)) := by
          field_simp [hs0]
  have hvHv : ⟪v, HStar.toEuclideanLin v⟫_ℝ = 0 := by
    have hhalf := tendsto_nhds_unique hψ₂_lim hψ₂_zero
    linarith
  have hv_pos : 0 < ⟪v, HStar.toEuclideanLin v⟫_ℝ := by
    have hv_lp : v.ofLp ≠ 0 := fun h0 ↦ hv_ne (by ext i; exact congr_fun h0 i)
    simpa [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.toLpLin_apply, dotProduct, mul_comm] using hHPos.dotProduct_mulVec_pos hv_lp
  linarith

private lemma constant_on_Ico_of_rightDeriv_zero {f : ℝ → EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ u ∈ Ico 0 b, HasDerivWithinAt f 0 (Ici u) u)
    {s : ℝ} (hs : s ∈ Ico 0 b) :
    f s = f 0 := by
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun u ↦ f u - f 0)
    (f' := fun _ ↦ 0) (δ := 0) (K := 0) (ε := 0)
    ((hcont.mono Icc_subset_Ici_self).sub continuousOn_const)
    (fun u hu ↦ (hderiv u ⟨hu.1, hu.2.trans_le hs.2.le⟩).sub_const (f 0))
    (by simp) (fun _ _ ↦ by simp) s ⟨hs.1, le_rfl⟩
  simp only [gronwallBound, ↓reduceIte, zero_mul, zero_add, norm_le_zero_iff, sub_eq_zero] at hg
  exact hg

private lemma collapse_on_first_interval {K QG Qe : Matrix (Fin n) (Fin n) ℝ}
    (htrig_neg : ∀ g : EuclideanSpace ℝ (Fin n), g ≠ 0 → triggerFunction QG Qe g (-g) < 0)
    {tAct : ℕ → ℝ} {GHat θ eAct : ℝ → EuclideanSpace ℝ (Fin n)}
    (ht : IsTriggerSchedule tAct) (hG0 : GHat 0 = 0) (hθCont : ContinuousOn θ (Ici 0))
    (hθDeriv : ∀ k : ℕ, ∀ s ∈ Ico (tAct k) (tAct (k + 1)),
      HasDerivWithinAt θ (K.toEuclideanLin (GHat s) + K.toEuclideanLin (eAct s)) (Ici s) s)
    (he : ∀ k : ℕ, ∀ s ∈ Ico (tAct k) (tAct (k + 1)), eAct s = GHat (tAct k) - GHat s)
    (hTrig : ∀ k : ℕ, ∀ s ∈ Ico (tAct k) (tAct (k + 1)),
      0 ≤ triggerFunction QG Qe (GHat s) (eAct s)) :
    (0 < tAct 1) ∧ (∀ s ∈ Ico 0 (tAct 1), GHat s = 0) ∧
      (∀ s ∈ Ico 0 (tAct 1), θ s = θ 0) := by
  have ht0 : tAct 0 = 0 := ht.1
  have ht1 : 0 < tAct 1 := ht0 ▸ ht.lt_succ 0
  have hG_zero : ∀ s ∈ Ico 0 (tAct 1), GHat s = 0 := by
    intro s hs
    have hs' : s ∈ Ico (tAct 0) (tAct 1) := by simpa [ht0] using hs
    have hes := he 0 s hs'
    rw [ht0, hG0, zero_sub] at hes
    have hnn := hTrig 0 s hs'
    rw [hes] at hnn
    by_contra hne
    exact absurd hnn (not_le_of_gt (htrig_neg (GHat s) hne))
  have hθ_const : ∀ s ∈ Ico 0 (tAct 1), θ s = θ 0 := by
    intro s hs
    refine constant_on_Ico_of_rightDeriv_zero hθCont (fun u hu ↦ ?_) hs
    have hu' : u ∈ Ico (tAct 0) (tAct 1) := by simpa [ht0] using hu
    have he_u : eAct u = 0 := by
      have heu := he 0 u hu'
      rwa [ht0, hG0, hG_zero u hu, sub_self] at heu
    simpa [hG_zero u hu, he_u] using hθDeriv 0 u hu'
  exact ⟨ht1, hG_zero, hθ_const⟩

/-- **Formal refutation of Theorem 1**:
under ALL standing hypotheses (`n ≥ 1`, `HVerts` positive definite, `W` and `Q̃_G` positive
definite, `η ≥ 0`, `CoDesignLMIFeasible`, `H* ∈ InHessianPolytope`, `a_i ≠ 0`,
`NonResonantFrequencyRatio ω'`, and `ω > 0`), no actual event-triggered closed-loop trajectory
`IsActualClosedLoopTrajectory` can exist on `[0, t_1)`.
The co-design LMI forces `Q_G ≺ Q_e`, while `Ĝ(0) = 0`, which forces `Ĝ ≡ 0` and `θ̃ ≡ θ̃(0)` on
`[0, t_1)`, contradicting `H* ≻ 0` via the Maclaurin expansion as `s → 0⁺`. -/
theorem no_actualClosedLoopTrajectory_of_coDesignLMIFeasible [NeZero n]
    {HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hVertPos : ∀ i : Fin N, (HVerts i).PosDef)
    {W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hQG : QtildeG.PosDef) {η : ℝ} (hη : 0 ≤ η)
    (hLMI : CoDesignLMIFeasible HVerts W Z QtildeE QtildeG η)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hHStar : InHessianPolytope HVerts HStar)
    {QStar : ℝ} {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a.ofLp i ≠ 0)
    {ω' : Fin n → ℚ} (hω' : NonResonantFrequencyRatio ω') {ω : ℝ} (hω : 0 < ω)
    {tAct : ℕ → ℝ} {GHat θTilde eAct : ℝ → EuclideanSpace ℝ (Fin n)}
    (hActTraj : IsActualClosedLoopTrajectory QStar HStar
      (Z * W⁻¹) (QtildeG⁻¹) (W⁻¹ * QtildeE * W⁻¹) a ω' ω tAct GHat θTilde eAct) :
    False := by
  have hHPos : HStar.PosDef := posDef_of_inHessianPolytope hVertPos hHStar
  have hHSymm : HStar.IsSymm := Matrix.isHermitian_iff_isSymm.mp hHPos.isHermitian
  have hVertSymm : ∀ i : Fin N, (HVerts i).IsSymm := fun i ↦
    Matrix.isHermitian_iff_isSymm.mp (hVertPos i).isHermitian
  have htrig_neg := (coDesign_Qe_sub_QG_posDef hVertSymm hW hQG hη hLMI hHStar).2
  have hG0 : GHat 0 = 0 := by
    simpa [deltaScriptH_zero, deltaOsc_zero] using hActTraj.2.2.2.2.2.1 0 le_rfl
  obtain ⟨ht1, hG_zero, hθ_const⟩ := collapse_on_first_interval htrig_neg hActTraj.1 hG0
    hActTraj.2.1 hActTraj.2.2.2.1 hActTraj.2.2.2.2.1 hActTraj.2.2.2.2.2.2
  refine false_of_harmonic_quad_vanishes hHPos (ha 0) (hω'.1 0) hω ht1
    (c := θTilde 0) (Q₀ := QStar) fun s hs ↦ ?_
  have hs_ico : s ∈ Ico 0 (tAct 1) := ⟨hs.1.le, hs.2⟩
  have hGs := hActTraj.2.2.2.2.2.1 s hs.1.le
  rw [hG_zero s hs_ico, hθ_const s hs_ico] at hGs
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp 0) hGs.symm
  simpa [linearizedGHat_ofLp_apply ha hHSymm ω' ω s 0] using hcoord

/-- **Formal refutation of Theorem 1 under the exact nonlinear gradient estimate
(`Eq. (11)`)**: under the identical standing hypotheses, replacing the linearized
gradient estimate `(H* + Δℋ*(t)) θ̃ + Δ(t)` by the exact demodulated gradient estimate
`gradientEstimate QStar θStar (θHat s) a HStar ω' ω s` still forces `Ĝ(0) = 0`, `Ĝ ≡ 0` and
`θ̂ ≡ θ̂(0)` on `[0, t_1)`, contradicting `H* ≻ 0` as `s → 0⁺`. -/
theorem no_exactGradientActualTrajectory_of_coDesignLMIFeasible [NeZero n]
    {HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hVertPos : ∀ i : Fin N, (HVerts i).PosDef)
    {W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hQG : QtildeG.PosDef) {η : ℝ} (hη : 0 ≤ η)
    (hLMI : CoDesignLMIFeasible HVerts W Z QtildeE QtildeG η)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hHStar : InHessianPolytope HVerts HStar)
    {QStar : ℝ} {θStar a : EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a.ofLp i ≠ 0)
    {ω' : Fin n → ℚ} (hω' : NonResonantFrequencyRatio ω') {ω : ℝ} (hω : 0 < ω)
    {tAct : ℕ → ℝ} {GHat θHat eAct : ℝ → EuclideanSpace ℝ (Fin n)}
    (ht : IsTriggerSchedule tAct)
    (hθCont : ContinuousOn θHat (Ici 0))
    (hθDeriv : ∀ k : ℕ, ∀ s ∈ Ico (tAct k) (tAct (k + 1)),
      HasDerivWithinAt θHat
        ((Z * W⁻¹).toEuclideanLin (GHat s) + (Z * W⁻¹).toEuclideanLin (eAct s)) (Ici s) s)
    (he : ∀ k : ℕ, ∀ s ∈ Ico (tAct k) (tAct (k + 1)), eAct s = GHat (tAct k) - GHat s)
    (hGHat : ∀ s ∈ Ici 0, GHat s = gradientEstimate QStar θStar (θHat s) a HStar ω' ω s)
    (hTrig : ∀ k : ℕ, ∀ s ∈ Ico (tAct k) (tAct (k + 1)),
      0 ≤ triggerFunction (QtildeG⁻¹) (W⁻¹ * QtildeE * W⁻¹) (GHat s) (eAct s)) :
    False := by
  have hHPos : HStar.PosDef := posDef_of_inHessianPolytope hVertPos hHStar
  have hVertSymm : ∀ i : Fin N, (HVerts i).IsSymm := fun i ↦
    Matrix.isHermitian_iff_isSymm.mp (hVertPos i).isHermitian
  have htrig_neg := (coDesign_Qe_sub_QG_posDef hVertSymm hW hQG hη hLMI hHStar).2
  have hG0 : GHat 0 = 0 := by simpa [gradientEstimate_zero] using hGHat 0 le_rfl
  obtain ⟨ht1, hG_zero, hθ_const⟩ :=
    collapse_on_first_interval htrig_neg ht hG0 hθCont hθDeriv he hTrig
  let c : EuclideanSpace ℝ (Fin n) := estimationError (θHat 0) θStar
  let Q₀ : ℝ := QStar + (1 / 2 : ℝ) * ⟪c, HStar.toEuclideanLin c⟫_ℝ
  have hsym : LinearMap.IsSymmetric HStar.toEuclideanLin :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hHPos.isHermitian
  refine false_of_harmonic_quad_vanishes hHPos (ha 0) (hω'.1 0) hω ht1 (c := c) (Q₀ := Q₀)
    fun s hs ↦ ?_
  have hs_ico : s ∈ Ico 0 (tAct 1) := ⟨hs.1.le, hs.2⟩
  have hGs := hGHat s hs.1.le
  rw [hG_zero s hs_ico, hθ_const s hs_ico] at hGs
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp 0) hGs.symm
  rw [gradientEstimate_ofLp_apply, PiLp.zero_apply] at hcoord
  have hcross : ⟪probingSignal a ω' ω s, HStar.toEuclideanLin c⟫_ℝ =
      ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ := by
    rw [real_inner_comm, hsym c (probingSignal a ω' ω s)]
  have hexp : QStar + (1 / 2 : ℝ) *
      ⟪c + probingSignal a ω' ω s, HStar.toEuclideanLin (c + probingSignal a ω' ω s)⟫_ℝ =
      Q₀ + ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪probingSignal a ω' ω s,
          HStar.toEuclideanLin (probingSignal a ω' ω s)⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross]
    dsimp [Q₀]; ring
  rwa [hexp] at hcoord

private lemma posDef_toEuclideanLin_ne_zero {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hHPos : HStar.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HStar.toEuclideanLin x ≠ 0 := by
  intro h0
  have hx_lp : x.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact congr_fun h i)
  have hpos : 0 < ⟪x, HStar.toEuclideanLin x⟫_ℝ := by
    simpa [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.toLpLin_apply, dotProduct, mul_comm] using hHPos.dotProduct_mulVec_pos hx_lp
  rw [h0, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- **Formal refutation of `O(1/ω)` gradient averaging proximity (`L_CSS2026.tex:554`)**:
at `t = 0`, both the linearized and exact gradient estimates vanish identically (`Ĝ(0) = 0`)
while `Ĝ_av(0) = H* θ̃(0) ≠ 0` whenever `H* ≻ 0` and `θ̃(0) ≠ 0`. Hence for every constant
`c_G ≥ 0` there exists `ω₀ > 0` such that `c_G / ω < ‖Ĝ(0) - Ĝ_av(0)‖` for all `ω ≥ ω₀`. -/
theorem not_gradientEstimate_averaging_proximity
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hHPos : HStar.PosDef)
    (QStar : ℝ) (θStar θHat0 a : EuclideanSpace ℝ (Fin n))
    (hθ0 : estimationError θHat0 θStar ≠ 0) (ω' : Fin n → ℚ) {cG : ℝ} (hcG : 0 ≤ cG) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ ω : ℝ, ω₀ ≤ ω →
      let GHatLin0 : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 ((HStar + deltaScriptH HStar a ω' ω 0) *ᵥ
          (estimationError θHat0 θStar).ofLp) + deltaOsc QStar HStar a ω' ω 0
      let GHatExact0 : EuclideanSpace ℝ (Fin n) :=
        gradientEstimate QStar θStar θHat0 a HStar ω' ω 0
      let GHatAv0 : EuclideanSpace ℝ (Fin n) :=
        HStar.toEuclideanLin (estimationError θHat0 θStar)
      cG / ω < ‖GHatLin0 - GHatAv0‖ ∧ cG / ω < ‖GHatExact0 - GHatAv0‖ := by
  let g0 : EuclideanSpace ℝ (Fin n) := HStar.toEuclideanLin (estimationError θHat0 θStar)
  have hg0_pos : 0 < ‖g0‖ := norm_pos_iff.mpr (posDef_toEuclideanLin_ne_zero hHPos hθ0)
  have hω₀_pos : 0 < cG / ‖g0‖ + 1 := by linarith [div_nonneg hcG hg0_pos.le]
  refine ⟨cG / ‖g0‖ + 1, hω₀_pos, fun ω hω ↦ ?_⟩
  have hω_pos : 0 < ω := hω₀_pos.trans_le hω
  have hlt : cG / ω < ‖g0‖ := by
    have hmul := (div_lt_iff₀ hg0_pos).mp (by linarith : cG / ‖g0‖ < ω)
    exact (div_lt_iff₀ hω_pos).mpr (by linarith)
  dsimp only
  have hlin0 : WithLp.toLp 2 ((HStar + deltaScriptH HStar a ω' ω 0) *ᵥ
      (estimationError θHat0 θStar).ofLp) + deltaOsc QStar HStar a ω' ω 0 = 0 := by
    simp [deltaScriptH_zero, deltaOsc_zero]
  rw [hlin0, gradientEstimate_zero, zero_sub, norm_neg]
  exact ⟨hlt, hlt⟩

end Theorem1Refutation

/-! ### 4. Constructive Section IV Standing-Hypothesis Non-Vacuity Witness -/

section BenchmarkNonVacuity

private lemma smul_one_toEuclideanLin {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (c • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin x = c • x := by
  ext i; simp

private lemma smul_one_inner {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, (c • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin x⟫_ℝ = c * ‖x‖ ^ 2 := by
  rw [smul_one_toEuclideanLin, inner_smul_right, real_inner_self_eq_norm_sq]

private lemma benchmark_scalar_inverses :
    benchmarkW⁻¹ = (20 / 11 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    benchmarkQtildeG⁻¹ = (20 / 17 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    benchmarkW⁻¹ * benchmarkQtildeE * benchmarkW⁻¹ =
      (920 / 121 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    benchmarkHVerts 0 * (benchmarkZ * benchmarkW⁻¹) =
      (-(92 / 55 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hcert := benchmark_coDesign_sdp_certificate.1
  have hW_def : benchmarkW = (11 / 20 : ℝ) • 1 := rfl
  have hQG_def : benchmarkQtildeG = (17 / 20 : ℝ) • 1 := rfl
  have hQe_def : benchmarkQtildeE = (23 / 10 : ℝ) • 1 := rfl
  have hH0_def : benchmarkHVerts 0 = (1 - 3 / 5 : ℝ) • Matrix.of ![![100, 30], ![30, 20]] := rfl
  have hZ_def : benchmarkZ = Matrix.of ![![-23 / 550, 69 / 1100], ![69 / 1100, -23 / 110]] := rfl
  have hWinv : benchmarkW⁻¹ = (20 / 11 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    let _ : Invertible benchmarkW := hcert.1.isUnit.invertible
    refine Matrix.inv_eq_right_inv ?_
    rw [hW_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hQGinv : benchmarkQtildeG⁻¹ = (20 / 17 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    let _ : Invertible benchmarkQtildeG := hcert.2.2.2.1.isUnit.invertible
    refine Matrix.inv_eq_right_inv ?_
    rw [hQG_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨hWinv, hQGinv, ?_, ?_⟩
  · rw [hWinv, hQe_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hWinv, hH0_def, hZ_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma continuousOn_piecewise_periodic {τ : ℝ} (hτ : 0 < τ)
    (φ : ℝ → ℝ) (aff : ℕ → ℝ → ℝ) (haff : ∀ k : ℕ, Continuous (aff k))
    (hmatch : ∀ (k : ℕ) (s : ℝ), s ∈ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) →
      φ s = aff k s) :
    ContinuousOn φ (Ici 0) := by
  intro s hs
  rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
  · have hmem : Ico (0 : ℝ) τ ∈ 𝓝[Ici (0 : ℝ)] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio τ, isOpen_Iio, hτ, fun _ hu ↦ ⟨hu.2, hu.1⟩⟩
    exact (haff 0).continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun u hu ↦
        hmatch 0 u ⟨by simpa using hu.1, by simpa using hu.2.le⟩)
      (hmatch 0 0 ⟨by simp, by simpa using hτ.le⟩)
  · generalize hk_def : ⌊s / τ⌋₊ = k
    have hk_le : (k : ℝ) * τ ≤ s := by
      rw [← hk_def]; exact (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hs_pos.le hτ.le))
    have hk_lt : s < ((k + 1 : ℕ) : ℝ) * τ := by
      rw [← hk_def, Nat.cast_add, Nat.cast_one]
      exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (s / τ))
    rcases eq_or_lt_of_le hk_le with hsk | hsk
    · have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, Nat.cast_zero, zero_mul] at hsk; linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      have htm : (m : ℝ) * τ < s := by
        rw [← hsk]; exact mul_lt_mul_of_pos_right (by norm_cast; omega) hτ
      have hmemL : Ioc ((m : ℝ) * τ) s ∈ 𝓝[Iic s] s :=
        mem_nhdsWithin.mpr ⟨Ioi ((m : ℝ) * τ), isOpen_Ioi, htm, fun _ hu ↦ ⟨hu.1, hu.2⟩⟩
      have hleft : ContinuousWithinAt φ (Iic s) s :=
        (haff m).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem hmemL fun u hu ↦ hmatch m u ⟨hu.1.le, hsk ▸ hu.2⟩)
          (hmatch m s ⟨htm.le, hsk ▸ le_rfl⟩)
      have hmemR : Ico s (((m + 1 + 1 : ℕ) : ℝ) * τ) ∈ 𝓝[Ici s] s :=
        mem_nhdsWithin.mpr
          ⟨Iio (((m + 1 + 1 : ℕ) : ℝ) * τ), isOpen_Iio, hk_lt, fun _ hu ↦ ⟨hu.2, hu.1⟩⟩
      have hright : ContinuousWithinAt φ (Ici s) s :=
        (haff (m + 1)).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem hmemR fun u hu ↦ hmatch (m + 1) u ⟨hsk.le.trans hu.1, hu.2.le⟩)
          (hmatch (m + 1) s ⟨hsk.le, hk_lt.le⟩)
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hunion.mono (subset_univ _)
    · exact ((haff k).continuousAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hsk hk_lt)
          fun u hu ↦ hmatch k u ⟨hu.1.le, hu.2.le⟩)).continuousWithinAt

/-- **Constructive Section IV standing-hypothesis non-vacuity witness**:
the 2D benchmark (`benchmarkHVerts`, `benchmarkOmegaRatio`, `benchmarkAmp`, `benchmarkW`,
`benchmarkZ`, `benchmarkQ`, `benchmarkQtildeE`, `benchmarkQtildeG`, `η = 1`) jointly satisfies
Assumptions 1–2, `CoDesignSDPFeasible` (hence `CoDesignLMIFeasible`), and admits an explicit
infinite, Zeno-free average closed-loop trajectory `IsAverageClosedLoopTrajectory` starting from
`θ̃(0) = θ̂(0) - θ* = [0.5, 1]ᵀ ≠ 0` with `Ĝ_av(t_k) ≠ 0` and exact triggering `Γ ≤ 0` at every
event instant `t_{k+1}`. -/
theorem benchmark_standing_hypotheses_and_average_trajectory_nonvacuity :
    (∀ i : Fin 2, (benchmarkHVerts i).PosDef) ∧
    NonResonantFrequencyRatio benchmarkOmegaRatio ∧
    (∀ i : Fin 2, benchmarkAmp.ofLp i ≠ 0) ∧
    CoDesignSDPFeasible benchmarkHVerts benchmarkW benchmarkZ benchmarkQ
      benchmarkQtildeE benchmarkQtildeG 1 ∧
    InHessianPolytope benchmarkHVerts (benchmarkHVerts 0) ∧
    ∃ (t : ℕ → ℝ) (GHatAv θTildeAv eAv : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsAverageClosedLoopTrajectory (benchmarkHVerts 0) (benchmarkZ * benchmarkW⁻¹)
        (benchmarkQtildeG⁻¹) (benchmarkW⁻¹ * benchmarkQtildeE * benchmarkW⁻¹)
        t GHatAv θTildeAv eAv ∧
      θTildeAv 0 = estimationError benchmarkThetaHat0 benchmarkThetaStar ∧
      (∀ k : ℕ, GHatAv (t k) ≠ 0) ∧
      (∀ k : ℕ,
        triggerFunction (benchmarkQtildeG⁻¹) (benchmarkW⁻¹ * benchmarkQtildeE * benchmarkW⁻¹)
          (GHatAv (t (k + 1))) (GHatAv (t k) - GHatAv (t (k + 1))) ≤ 0) := by
  have hAmp_def : benchmarkAmp = WithLp.toLp 2 ![1 / 10, 1 / 10] := rfl
  have hAmp : ∀ i : Fin 2, benchmarkAmp.ofLp i ≠ 0 := fun i ↦ by
    rw [hAmp_def]; fin_cases i <;> norm_num
  refine ⟨benchmarkHVerts_posDef, benchmarkOmegaRatio_nonResonant, hAmp,
    benchmark_coDesign_sdp_certificate.1, inHessianPolytope_vertex benchmarkHVerts 0, ?_⟩
  obtain ⟨_, hQGinv, hQe_eq, hHK_eq⟩ := benchmark_scalar_inverses
  let lam : ℝ := 92 / 55
  let β : ℝ := Real.sqrt (782 / 121)
  have hlam : 0 < lam := by norm_num [lam]
  have hβ : 0 < β := Real.sqrt_pos.mpr (by norm_num)
  have hβ_sq : β ^ 2 = 782 / 121 := Real.sq_sqrt (by norm_num)
  let τ : ℝ := 1 / (lam * (1 + β))
  have hτ : 0 < τ := div_pos one_pos (mul_pos hlam (by linarith))
  have hlamτ : lam * τ = 1 / (1 + β) := by
    dsimp [τ]; field_simp [hlam.ne', (by linarith : 1 + β ≠ 0)]
  let r : ℝ := 1 - lam * τ
  have hr_pos : 0 < r := by
    have : r = β / (1 + β) := by
      dsimp [r]; rw [hlamτ]; field_simp [(by linarith : 1 + β ≠ 0)]; ring
    rw [this]; positivity
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ
  let φ : ℝ → ℝ := fun s ↦ r ^ ⌊s / τ⌋₊ * (1 - lam * (s - (⌊s / τ⌋₊ : ℝ) * τ))
  let θTilde0 : EuclideanSpace ℝ (Fin 2) := estimationError benchmarkThetaHat0 benchmarkThetaStar
  let g0 : EuclideanSpace ℝ (Fin 2) := (benchmarkHVerts 0).toEuclideanLin θTilde0
  let GHatAv : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ φ s • g0
  let θTildeAv : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ φ s • θTilde0
  let eAv : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ GHatAv (t ⌊s / τ⌋₊) - GHatAv s
  have hfloor_ico : ∀ (k : ℕ) {s : ℝ}, s ∈ Ico (t k) (t (k + 1)) → ⌊s / τ⌋₊ = k := fun k s hs ↦
    (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ((le_div_iff₀ hτ).mpr hs.1))).mpr
      ⟨(le_div_iff₀ hτ).mpr hs.1, (div_lt_iff₀ hτ).mpr (by simpa [t, Nat.cast_add] using hs.2)⟩
  have hφ_at_t : ∀ k : ℕ, φ (t k) = r ^ k := fun k ↦ by
    have hfl : ⌊t k / τ⌋₊ = k := by
      dsimp [t]; rw [mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]
    dsimp [φ]; rw [hfl]; simp [t]
  have hφ_icc : ∀ (k : ℕ) {s : ℝ}, s ∈ Icc (t k) (t (k + 1)) →
      φ s = r ^ k * (1 - lam * (s - (k : ℝ) * τ)) := fun k s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [hφ_at_t (k + 1), pow_succ, show t (k + 1) - (k : ℝ) * τ = τ by dsimp [t]; push_cast; ring]
    · dsimp [φ]; rw [hfloor_ico k ⟨hs.1, hlt⟩]
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    continuousOn_piecewise_periodic hτ φ (fun k u ↦ r ^ k * (1 - lam * (u - (k : ℝ) * τ)))
      (fun k ↦ continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_id.sub continuous_const))))
      (fun k s hs ↦ hφ_icc k hs)
  have he_eq : ∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)), eAv s = GHatAv (t k) - GHatAv s :=
    fun k s hs ↦ by dsimp [eAv]; rw [hfloor_ico k hs]
  have hG_deriv : ∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)),
      HasDerivWithinAt GHatAv
        ((benchmarkHVerts 0 * (benchmarkZ * benchmarkW⁻¹)).toEuclideanLin (GHatAv s) +
          (benchmarkHVerts 0 * (benchmarkZ * benchmarkW⁻¹)).toEuclideanLin (eAv s))
        (Ici s) s := fun k s hs ↦ by
    have hrhs : (benchmarkHVerts 0 * (benchmarkZ * benchmarkW⁻¹)).toEuclideanLin (GHatAv s) +
        (benchmarkHVerts 0 * (benchmarkZ * benchmarkW⁻¹)).toEuclideanLin (eAv s) =
        (-(r ^ k * lam)) • g0 := by
      rw [← map_add, show GHatAv s + eAv s = GHatAv (t k) by rw [he_eq k s hs]; abel,
        hHK_eq, smul_one_toEuclideanLin]
      dsimp [GHatAv]; rw [hφ_at_t k, smul_smul]; congr 1; dsimp [lam]; ring
    rw [hrhs]
    have hd_scalar : HasDerivAt (fun u ↦ r ^ k * (1 - lam * (u - (k : ℝ) * τ)))
        (-(r ^ k * lam)) s := by
      have h2 : HasDerivAt (fun u ↦ 1 - lam * (u - (k : ℝ) * τ)) (-lam) s := by
        simpa using (((hasDerivAt_id s).sub_const _).const_mul lam).const_sub 1
      simpa [mul_neg] using h2.const_mul (r ^ k)
    have hmem : Ico s (t (k + 1)) ∈ 𝓝[Ici s] s :=
      mem_nhdsWithin.mpr ⟨Iio (t (k + 1)), isOpen_Iio, hs.2, fun _ hu ↦ ⟨hu.2, hu.1⟩⟩
    exact (hd_scalar.smul_const g0).hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun u hu ↦ by
        dsimp [GHatAv]; rw [hφ_icc k ⟨hs.1.trans hu.1, hu.2.le⟩])
      (by dsimp [GHatAv]; rw [hφ_icc k ⟨hs.1, hs.2.le⟩])
  have htrig_form : ∀ (k : ℕ) (u : ℝ),
      triggerFunction (benchmarkQtildeG⁻¹) (benchmarkW⁻¹ * benchmarkQtildeE * benchmarkW⁻¹)
        ((r ^ k * (1 - lam * u)) • g0) ((r ^ k * (lam * u)) • g0) =
      (20 / 17 : ℝ) * ((1 - lam * u) ^ 2 - β ^ 2 * (lam * u) ^ 2) *
        (r ^ k) ^ 2 * ‖g0‖ ^ 2 := fun k u ↦ by
    rw [triggerFunction_def, hQGinv, hQe_eq, smul_one_inner, smul_one_inner, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      show (920 / 121 : ℝ) = (20 / 17 : ℝ) * β ^ 2 by rw [hβ_sq]; norm_num]
    ring
  have hval : (1 + β) * (lam * τ) = 1 := by
    rw [hlamτ]; field_simp [(by linarith : 1 + β ≠ 0)]
  have htrig_ico : ∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)),
      0 ≤ triggerFunction (benchmarkQtildeG⁻¹) (benchmarkW⁻¹ * benchmarkQtildeE * benchmarkW⁻¹)
        (GHatAv s) (eAv s) := fun k s hs ↦ by
    have hG_s : GHatAv s = (r ^ k * (1 - lam * (s - (k : ℝ) * τ))) • g0 := by
      dsimp [GHatAv]; rw [hφ_icc k ⟨hs.1, hs.2.le⟩]
    have he_s : eAv s = (r ^ k * (lam * (s - (k : ℝ) * τ))) • g0 := by
      rw [he_eq k s hs, hG_s]; dsimp [GHatAv]; rw [hφ_at_t k, ← sub_smul]; congr 1; ring
    rw [hG_s, he_s, htrig_form k]
    set u := s - (k : ℝ) * τ
    have hu0 : 0 ≤ u := sub_nonneg.mpr hs.1
    have hs_lt : s < (k : ℝ) * τ + τ := by simpa [t, Nat.cast_add, add_mul] using hs.2
    have hu_le : u ≤ τ := by linarith
    have h1 : β * (lam * u) ≤ 1 - lam * u := by
      nlinarith [mul_le_mul_of_nonneg_left hu_le hlam.le]
    have hdiff_nn : 0 ≤ (1 - lam * u) ^ 2 - β ^ 2 * (lam * u) ^ 2 := by
      nlinarith [mul_self_le_mul_self (mul_nonneg hβ.le (mul_nonneg hlam.le hu0)) h1]
    positivity
  have hθ0_ne : θTilde0 ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    have hθhat_def : benchmarkThetaHat0 = WithLp.toLp 2 ![5 / 2, 5] := rfl
    have hθstar_def : benchmarkThetaStar = WithLp.toLp 2 ![2, 4] := rfl
    change (estimationError benchmarkThetaHat0 benchmarkThetaStar).ofLp 0 =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 at h
    rw [estimationError_def, hθhat_def, hθstar_def] at h
    simp only [PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero] at h
    norm_num at h
  have hg0_ne : g0 ≠ 0 := posDef_toEuclideanLin_ne_zero (benchmarkHVerts_posDef 0) hθ0_ne
  refine ⟨t, GHatAv, θTildeAv, eAv,
    ⟨⟨by simp [t], fun _ _ hab ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hτ,
      tendsto_natCast_atTop_atTop.atTop_mul_const hτ⟩,
      hφ_cont.smul continuousOn_const, hG_deriv, he_eq,
      fun s _ ↦ by dsimp [GHatAv, θTildeAv, g0]; rw [map_smul], htrig_ico⟩, ?_, ?_, ?_⟩
  · simp [θTildeAv, show φ 0 = 1 by simpa [t] using hφ_at_t 0, θTilde0]
  · intro k; dsimp [GHatAv]; rw [hφ_at_t k]
    exact smul_ne_zero (pow_ne_zero k hr_pos.ne') hg0_ne
  · intro k
    have hG1 : GHatAv (t (k + 1)) = (r ^ k * (1 - lam * τ)) • g0 := by
      dsimp [GHatAv]; rw [hφ_at_t (k + 1), pow_succ]
    have he1 : GHatAv (t k) - GHatAv (t (k + 1)) = (r ^ k * (lam * τ)) • g0 := by
      rw [hG1]; dsimp [GHatAv]; rw [hφ_at_t k, ← sub_smul]; congr 1; ring
    rw [he1, hG1, htrig_form k,
      show (1 - lam * τ) ^ 2 - β ^ 2 * (lam * τ) ^ 2 = 0 by
        rw [show 1 - lam * τ = β * (lam * τ) by linarith]; ring]
    simp

end BenchmarkNonVacuity

end

end Papers.arxiv_2608_10246
