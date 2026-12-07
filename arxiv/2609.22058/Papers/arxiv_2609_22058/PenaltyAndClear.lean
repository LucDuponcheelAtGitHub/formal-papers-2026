module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_22058.DefectBounds
public import Papers.arxiv_2609_22058.FormulaSmooth
public import Papers.arxiv_2609_22058.LyapunovLift
public import Papers.arxiv_2609_22058.MonitorBase
public import Papers.arxiv_2609_22058.MonitorODE
public import Papers.arxiv_2609_22058.MonitorRadicals
public import Papers.arxiv_2609_22058.RadicalChain
public import Papers.arxiv_2609_22058.RegisterMachine
public import Papers.arxiv_2609_22058.SymbolicPoly

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Defect Penalty (`prop:G`) and Clearing Denominators (`lem:timechange`)

Formalization of Section 5.4 (`\eqref{eq:penalty}`, `prop:G`) and Section 5.5
(`lem:timechange`) of Milan Korda, *"Lyapunov stability of polynomial vector fields is
undecidable"* (`arXiv:2609.22058v2`), under standard Lean axioms.

## Main declarations

* **Quadratic defect penalty (`\eqref{eq:penalty}`, `prop:G`)**:
  `ratOutputG`, `halting_bound_ratG`, `accumulatedOutput_ratG_lt_top_of_halting`,
  `nonhalt_diverges_ratG`, `accumulatedOutput_ratG_eq_top_of_nonhalt`,
  `accumulatedOutput_ratG_lt_top_iff`.
* **Clearing denominators & time reparametrization (`lem:timechange`)**:
  `commonDenomPowL`, `commonDenomPoly`, `clearedFieldPoly`, `clearedOutputPoly`,
  `one_le_aeval_commonDenomPoly`, `polyField_clearedFieldPoly_eq`,
  `polyEval_clearedOutputPoly_eq`, `accumulatedOutput_clearedPoly_eq`,
  `accumulatedOutput_clearedPoly_lt_top_iff`, `computable_clearedPoly`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Sections 5–6:
  - `\eqref{eq:penalty}`, `\label{prop:G}`: `ratOutputG`, `accumulatedOutput_ratG_lt_top_iff`.
  - `\label{lem:timechange}`: `commonDenomPoly`, `clearedFieldPoly`, `clearedOutputPoly`,
    `accumulatedOutput_clearedPoly_eq`.
  - Uniform degree bounds and computability of `(P_n, b_n)` from Section 6:
    `computable_clearedPoly`.

-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Real Set Topology
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2609_22058

/-! ### 1. Penalized Output `g` and `prop:G` -/

section PenaltyPropG

/-- Penalized rational scalar output `g(x, w) = õ(x, w) - (1 + θ^2) W(x, w)^2 ‖R(x, w)‖^2`
(`\eqref{eq:penalty}`). -/
noncomputable def ratOutputG {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) : ℝ :=
  let rs := compileMonitorRadSystem U n
  let θ := monTheta (WithLp.toLp 2 (RadSystem.projX z))
  let W := MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n)
  rs.tildeO z - (1 + θ ^ 2) * W ^ 2 * ‖rs.defectVec z‖ ^ 2

lemma ratOutputG_def {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) :
    ratOutputG U n z =
      (compileMonitorRadSystem U n).tildeO z -
        (1 + monTheta (WithLp.toLp 2 (RadSystem.projX z)) ^ 2) *
          (MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n)) ^ 2 *
          ‖(compileMonitorRadSystem U n).defectVec z‖ ^ 2 := rfl

lemma continuous_ratOutputG {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    Continuous (ratOutputG U n) := by
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let rs := compileMonitorRadSystem U n
  have hprojX : ∀ α : Fin d₀,
      Continuous (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦ RadSystem.projX z α) := fun α ↦
    PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (d₀ + J) ↦ ℝ) (Fin.castAdd J α)
  have hL : Continuous (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦
      MvPolynomial.aeval (RadSystem.projX z) rs.scaleL) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦
        MvPolynomial.aeval (RadSystem.projX z) rs.scaleL) =
        fun z ↦ MvPolynomial.aeval (WithLp.ofLp z) (liftBase J rs.scaleL) := by
      ext z; simp [liftBase_def, MvPolynomial.aeval_rename]; rfl
    rw [heq]; exact (contDiff_aeval_piLp _).continuous
  have htildeO : Continuous rs.tildeO := by
    have heq : rs.tildeO = fun z ↦
        MvPolynomial.aeval (WithLp.ofLp z) rs.tildeNumO /
          MvPolynomial.aeval (RadSystem.projX z) rs.scaleL ^ rs.outPowL :=
      funext (rs.tildeO_def)
    rw [heq]
    exact (contDiff_aeval_piLp _).continuous.div (hL.pow _) fun z ↦
      (pow_pos (zero_lt_one.trans_le (one_le_aeval_monitorScalePoly U n (RadSystem.projX z)))
        _).ne'
  have hθ : Continuous (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦
      monTheta (WithLp.toLp 2 (RadSystem.projX z))) :=
    hprojX ⟨0, by omega⟩
  have hW : Continuous (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦
      MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n)) :=
    (contDiff_aeval_piLp _).continuous
  have hRsq : Continuous (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦
      ‖rs.defectVec z‖ ^ 2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦ ‖rs.defectVec z‖ ^ 2) =
        fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦ ∑ j : Fin J,
          (z (Fin.natAdd d₀ j) ^ 4 - MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD j)) ^ 2 := by
      ext z; exact rs.norm_sq_defectVec z
    rw [heq]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hw : Continuous (fun z : EuclideanSpace ℝ (Fin (d₀ + J)) ↦ z (Fin.natAdd d₀ j)) :=
      PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (d₀ + J) ↦ ℝ) (Fin.natAdd d₀ j)
    exact ((hw.pow 4).sub (contDiff_aeval_piLp _).continuous).pow 2
  rw [show ratOutputG U n = fun z ↦
      rs.tildeO z -
        (1 + monTheta (WithLp.toLp 2 (RadSystem.projX z)) ^ 2) *
          (MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n)) ^ 2 *
          ‖rs.defectVec z‖ ^ 2 from funext (ratOutputG_def U n)]
  exact htildeO.sub (((continuous_const.add (hθ.pow 2)).mul (hW.pow 2)).mul hRsq)

private lemma radForcing_continuousOn {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {z : ℝ → EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))} {s : Set ℝ}
    (hz : ContinuousOn z s) :
    ContinuousOn (radForcing U n z) s := by
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let rs := compileMonitorRadSystem U n
  have hX : ContinuousOn (fun t ↦ WithLp.toLp 2 (RadSystem.projX (z t))) s :=
    (PiLp.continuous_toLp (2 : ℝ≥0∞) (fun _ : Fin d₀ ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun α ↦
        (PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (d₀ + J) ↦ ℝ)
          (Fin.castAdd J α)).comp_continuousOn hz)
  have htildeF : ∀ α : Fin d₀,
      Continuous (fun w : EuclideanSpace ℝ (Fin (d₀ + J)) ↦ rs.tildeF w α) := fun α ↦ by
    have hc := (rs.contDiff_ratFieldG (one_le_aeval_monitorScalePoly U n)).continuous
    have heq : (fun w ↦ rs.tildeF w α) = fun w ↦ rs.ratFieldG w (Fin.castAdd J α) := by
      ext w; exact (rs.ratFieldG_castAdd w α).symm
    rw [heq]
    exact (PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (d₀ + J) ↦ ℝ)
      (Fin.castAdd J α)).comp hc
  have hf := continuous_monitorField U n
  refine ContinuousOn.prodMk (continuousOn_pi.mpr fun i ↦ ?_) (continuousOn_pi.mpr fun i ↦ ?_)
  · exact ((htildeF ⟨3 + i.val, by omega⟩).comp_continuousOn hz).sub
      (((PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin d₀ ↦ ℝ)
        ⟨3 + i.val, by omega⟩).comp hf).comp_continuousOn hX)
  · exact ((htildeF ⟨3 + (k + 3) + i.val, by omega⟩).comp_continuousOn hz).sub
      (((PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin d₀ ↦ ℝ)
        ⟨3 + (k + 3) + i.val, by omega⟩).comp hf).comp_continuousOn hX)

private lemma isMonitorSol_projX_of_ratFieldG {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {z₀ : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))} {T : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))}
    (hz : ODE.IsLocalForwardODESol (compileMonitorRadSystem U n).ratFieldG univ z₀ T z) :
    IsMonitorSol U n (radForcing U n z) 0 T
      (fun t ↦ WithLp.toLp 2 (RadSystem.projX (z t))) := by
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let rs := compileMonitorRadSystem U n
  let x : ℝ → MonitorState k := fun t ↦ WithLp.toLp 2 (RadSystem.projX (z t))
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    (PiLp.continuous_toLp (2 : ℝ≥0∞) (fun _ : Fin d₀ ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun α ↦
        (PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (d₀ + J) ↦ ℝ)
          (Fin.castAdd J α)).comp_continuousOn hz.continuousOn)
  refine ⟨hz.nonneg, hx_cont, fun t ht ↦ ?_⟩
  have hpi : HasDerivWithinAt (fun u ↦ RadSystem.projX (z u)) (rs.tildeF (z t)) (Icc 0 T) t := by
    rw [hasDerivWithinAt_pi]; intro α
    have hcoord := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (z t) (Fin.castAdd J α)).comp_hasDerivWithinAt
      t (hz.hasDerivWithinAt ht)
    exact hcoord.congr_deriv (rs.ratFieldG_castAdd (z t) α)
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt t hpi).congr_deriv
    (monitorForcedField_radForcing U n z t).symm

/-- **Uniform halting bound for `G`** (`\label{prop:G}`): when `U` halts on `n` in `T_halt` steps,
every finite local forward trajectory of `ratFieldG` has penalized output `∫ g` bounded by a
uniform constant depending only on `T_halt`. -/
theorem halting_bound_ratG {k S : ℕ} {U : RegMachine k S} {n T_halt : ℕ}
    (hT : U.HaltsIn n T_halt)
    (z₀ : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) (T : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)))
    (hz : ODE.IsLocalForwardODESol (compileMonitorRadSystem U n).ratFieldG univ z₀ T z) :
    ∫ t in (0 : ℝ)..T, ratOutputG U n (z t) ≤
      monBound T_halt +
        (monBound T_halt / monitorDelta + 1) * (Real.pi * (monitorEpsilon : ℝ)) +
        Real.pi * (monBound T_halt / monitorDelta + 1) ^ 2 / 4 := by
  let rs := compileMonitorRadSystem U n
  let x : ℝ → MonitorState k := fun t ↦ WithLp.toLp 2 (RadSystem.projX (z t))
  let θ₀ : ℝ := monTheta (x 0)
  let c_n : ℝ := monBound T_halt / monitorDelta + 1
  have hx_mon : IsMonitorSol U n (radForcing U n z) 0 T x :=
    isMonitorSol_projX_of_ratFieldG U n hz
  have hφ_cont : ContinuousOn (radForcing U n z) (Icc 0 T) :=
    radForcing_continuousOn U n hz.continuousOn
  have ho_bound := integral_monitorOutput_le_of_halting hT hx_mon hφ_cont
  have hR_cont : ContinuousOn (fun t ↦
      MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
        ‖rs.defectVec (z t)‖) (Icc 0 T) := by
    refine ((contDiff_aeval_piLp _).continuous.comp_continuousOn hz.continuousOn).mul ?_
    have hcomp : Continuous rs.defectVec := by
      refine (PiLp.continuous_toLp (2 : ℝ≥0∞)
        (fun _ : Fin (monitorNumRads U) ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
      have heq : (fun w : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)) ↦
          rs.defectR w j) =
          fun w : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)) ↦
            w (Fin.natAdd (3 + 2 * (k + 3)) j) ^ 4 -
              MvPolynomial.aeval (WithLp.ofLp w) (rs.scriptD j) :=
        funext fun w ↦ rs.defectR_def w j
      rw [heq]
      exact ((PiLp.continuous_apply (2 : ℝ≥0∞)
        (fun _ : Fin (3 + 2 * (k + 3) + monitorNumRads U) ↦ ℝ)
        (Fin.natAdd (3 + 2 * (k + 3)) j)).pow 4).sub
        (contDiff_aeval_piLp _).continuous
    exact hcomp.norm.comp_continuousOn hz.continuousOn
  have hsig_cont : Continuous fun t : ℝ ↦ monitorSigma (θ₀ + (t - 0)) :=
    continuous_const.div (continuous_const.add ((continuous_const.add
      (continuous_id.sub continuous_const)).pow 2)) fun _ ↦ by dsimp; positivity
  have hinv_cont : Continuous fun t : ℝ ↦ (1 + (θ₀ + (t - 0)) ^ 2)⁻¹ :=
    (continuous_const.add ((continuous_const.add (continuous_id.sub continuous_const)).pow 2)).inv₀
      fun _ ↦ by dsimp; positivity
  have hφ_int : IntervalIntegrable (fun t ↦ forcingNorm (radForcing U n z t)) volume 0 T :=
    ((continuous_forcingNorm.comp_continuousOn hφ_cont).mono
      (by rw [uIcc_of_le hz.nonneg])).intervalIntegrable
  have hg_int : IntervalIntegrable (fun t ↦ ratOutputG U n (z t)) volume 0 T :=
    (((continuous_ratOutputG U n).comp_continuousOn hz.continuousOn).mono
      (by rw [uIcc_of_le hz.nonneg])).intervalIntegrable
  have ho_int : IntervalIntegrable (fun t ↦ monitorOutput k (x t)) volume 0 T :=
    (((continuous_monitorOutput k).comp_continuousOn hx_mon.2.1).mono
      (by rw [uIcc_of_le hz.nonneg])).intervalIntegrable
  have hsig_int : IntervalIntegrable (fun t ↦ monitorSigma (θ₀ + (t - 0))) volume 0 T :=
    hsig_cont.intervalIntegrable 0 T
  have hR_int : IntervalIntegrable (fun t ↦
      MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
        ‖rs.defectVec (z t)‖) volume 0 T :=
    (hR_cont.mono (by rw [uIcc_of_le hz.nonneg])).intervalIntegrable
  have hinv_int : IntervalIntegrable (fun t ↦ c_n ^ 2 / 4 * (1 + (θ₀ + (t - 0)) ^ 2)⁻¹)
      volume 0 T := (continuous_const.mul hinv_cont).intervalIntegrable 0 T
  have hφ_le_int : ∫ t in (0 : ℝ)..T, forcingNorm (radForcing U n z t) ≤
      ∫ t in (0 : ℝ)..T,
        (monitorSigma (θ₀ + (t - 0)) +
          MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
            ‖rs.defectVec (z t)‖) := by
    refine intervalIntegral.integral_mono_on hz.nonneg hφ_int (hsig_int.add hR_int) fun t ht ↦ ?_
    have hθ := monTheta_eq_of_isMonitorSol hx_mon t ht
    have hle := forcingNorm_radForcing_le U n z t
    dsimp only [θ₀, x, rs] at hθ ⊢
    rwa [hθ] at hle
  have hA_nn : 0 ≤ monBound T_halt / monitorDelta :=
    div_nonneg (monBound_nonneg T_halt) monitorDelta_pos.le
  have ho_combined : ∫ t in (0 : ℝ)..T, monitorOutput k (x t) ≤
      monBound T_halt + (monBound T_halt / monitorDelta) *
        ((∫ t in (0 : ℝ)..T, monitorSigma (θ₀ + (t - 0))) +
          ∫ t in (0 : ℝ)..T,
            MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
              ‖rs.defectVec (z t)‖) := by
    rw [← intervalIntegral.integral_add hsig_int hR_int]
    exact ho_bound.trans (by gcongr)
  have hdiff_bd : ∫ t in (0 : ℝ)..T,
      (ratOutputG U n (z t) - monitorOutput k (x t) +
        (monBound T_halt / monitorDelta) *
          (MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
            ‖rs.defectVec (z t)‖)) ≤
      (∫ t in (0 : ℝ)..T, monitorSigma (θ₀ + (t - 0))) +
        ∫ t in (0 : ℝ)..T, c_n ^ 2 / 4 * (1 + (θ₀ + (t - 0)) ^ 2)⁻¹ := by
    have hpt : ∀ t ∈ Icc 0 T,
        ratOutputG U n (z t) - monitorOutput k (x t) +
          (monBound T_halt / monitorDelta) *
            (MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
              ‖rs.defectVec (z t)‖) ≤
          monitorSigma (θ₀ + (t - 0)) + c_n ^ 2 / 4 * (1 + (θ₀ + (t - 0)) ^ 2)⁻¹ := fun t ht ↦ by
      set R := MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
        ‖rs.defectVec (z t)‖
      set D := 1 + (θ₀ + (t - 0)) ^ 2
      have hD : 0 < D := by dsimp [D]; positivity
      have ho_diff := abs_tildeO_sub_monitorOutput_le U n (z t)
      have hθ := monTheta_eq_of_isMonitorSol hx_mon t ht
      have hsig_le : rs.tildeO (z t) - monitorOutput k (x t) ≤
          monitorSigma (θ₀ + (t - 0)) + R := by
        rw [← hθ]; exact (le_abs_self _).trans ho_diff
      have hsq : c_n * R - D * R ^ 2 ≤ c_n ^ 2 / 4 * D⁻¹ := by
        have hmul : (2 * D * R - c_n) ^ 2 =
            4 * D * (D * R ^ 2 - c_n * R + c_n ^ 2 / (4 * D)) := by
          field_simp [hD.ne']; ring
        have hnn : 0 ≤ D * R ^ 2 - c_n * R + c_n ^ 2 / (4 * D) := by
          nlinarith [sq_nonneg (2 * D * R - c_n), hD]
        have hinv_eq : c_n ^ 2 / 4 * D⁻¹ = c_n ^ 2 / (4 * D) := by
          field_simp
        rw [hinv_eq]; linarith
      have hg_def : ratOutputG U n (z t) = rs.tildeO (z t) - D * R ^ 2 := by
        have hxθ : monTheta (WithLp.toLp 2 (RadSystem.projX (z t))) = θ₀ + (t - 0) := by
          simpa [x] using hθ
        rw [ratOutputG_def, hxθ]
        dsimp only [rs, D, R]
        ring
      rw [hg_def]
      dsimp only [c_n] at hsq
      linarith
    rw [← intervalIntegral.integral_add hsig_int hinv_int]
    exact intervalIntegral.integral_mono_on hz.nonneg
      ((hg_int.sub ho_int).add (hR_int.const_mul _)) (hsig_int.add hinv_int) hpt
  have hdiff_split : ∫ t in (0 : ℝ)..T,
      (ratOutputG U n (z t) - monitorOutput k (x t) +
        (monBound T_halt / monitorDelta) *
          (MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
            ‖rs.defectVec (z t)‖)) =
      (∫ t in (0 : ℝ)..T, ratOutputG U n (z t)) - (∫ t in (0 : ℝ)..T, monitorOutput k (x t)) +
        (monBound T_halt / monitorDelta) *
          ∫ t in (0 : ℝ)..T,
            MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
              ‖rs.defectVec (z t)‖ := by
    rw [intervalIntegral.integral_add (hg_int.sub ho_int) (hR_int.const_mul _),
      intervalIntegral.integral_sub hg_int ho_int, intervalIntegral.integral_const_mul]
  have hsig_bd : ∫ t in (0 : ℝ)..T, monitorSigma (θ₀ + (t - 0)) ≤
      Real.pi * (monitorEpsilon : ℝ) :=
    integral_monitorSigma_le θ₀
  have hinv_bd : ∫ t in (0 : ℝ)..T, c_n ^ 2 / 4 * (1 + (θ₀ + (t - 0)) ^ 2)⁻¹ ≤
      Real.pi * c_n ^ 2 / 4 := by
    have hder : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ Real.arctan (θ₀ + (s - 0)))
        ((1 + (θ₀ + (t - 0)) ^ 2)⁻¹) t := fun t _ ↦ by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_arctan' (θ₀ + (t - 0))).comp t
          (((hasDerivAt_id' t).sub_const 0).const_add θ₀)
    have hint : ∫ t in (0 : ℝ)..T, (1 + (θ₀ + (t - 0)) ^ 2)⁻¹ =
        Real.arctan (θ₀ + (T - 0)) - Real.arctan θ₀ := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hinv_cont.intervalIntegrable 0 T)
    have hpi : Real.arctan (θ₀ + (T - 0)) - Real.arctan θ₀ ≤ Real.pi := by
      linarith [Real.arctan_lt_pi_div_two (θ₀ + (T - 0)), Real.neg_pi_div_two_lt_arctan θ₀]
    rw [intervalIntegral.integral_const_mul, hint]
    calc c_n ^ 2 / 4 * (Real.arctan (θ₀ + (T - 0)) - Real.arctan θ₀)
        ≤ c_n ^ 2 / 4 * Real.pi := mul_le_mul_of_nonneg_left hpi (by positivity)
      _ = Real.pi * c_n ^ 2 / 4 := by ring
  rw [hdiff_split] at hdiff_bd
  have hm1 : (monBound T_halt / monitorDelta) *
      ∫ t in (0 : ℝ)..T, monitorSigma (θ₀ + (t - 0)) ≤
      (monBound T_halt / monitorDelta) * (Real.pi * (monitorEpsilon : ℝ)) :=
    mul_le_mul_of_nonneg_left hsig_bd hA_nn
  dsimp only [c_n] at hinv_bd
  linarith

/-- Whenever `U` halts on `n`, `accumulatedOutput (ratFieldG) (ratOutputG) < ⊤`. -/
theorem accumulatedOutput_ratG_lt_top_of_halting {k S : ℕ} {U : RegMachine k S} {n T_halt : ℕ}
    (hT : U.HaltsIn n T_halt) :
    accumulatedOutput (compileMonitorRadSystem U n).ratFieldG (ratOutputG U n) < ⊤ :=
  (accumulatedOutput_lt_top_iff' _ _).mpr ⟨_, fun z₀ T z hz ↦ halting_bound_ratG hT z₀ T z hz⟩

private lemma pderiv_restrictPoly_of_vars {d₀ J m : ℕ} (hm : m ≤ J)
    (w : Fin (d₀ + m)) :
    ∀ (p : MvPolynomial (Fin (d₀ + J)) ℚ), (∀ v ∈ p.vars, v.val < d₀ + m) →
      MvPolynomial.pderiv w
        (MvPolynomial.eval₂ MvPolynomial.C
          (fun v : Fin (d₀ + J) ↦
            if hv : v.val < d₀ + m then MvPolynomial.X ⟨v.val, hv⟩ else 0) p) =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun v : Fin (d₀ + J) ↦
          if hv : v.val < d₀ + m then MvPolynomial.X ⟨v.val, hv⟩ else 0)
        (MvPolynomial.pderiv ⟨w.val, by omega⟩ p) := by
  classical
  let g : Fin (d₀ + J) → MvPolynomial (Fin (d₀ + m)) ℚ := fun v ↦
    if hv : v.val < d₀ + m then MvPolynomial.X ⟨v.val, hv⟩ else 0
  let wJ : Fin (d₀ + J) := ⟨w.val, by omega⟩
  have hX : ∀ u : Fin (d₀ + J), u.val < d₀ + m →
      MvPolynomial.pderiv w (g u) =
        MvPolynomial.eval₂ MvPolynomial.C g (MvPolynomial.pderiv wJ (MvPolynomial.X u)) := by
    intro u hu_lt
    simp only [g, hu_lt, ↓reduceDIte, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases huw : u = wJ
    · subst huw
      have hw_eq : (⟨wJ.val, hu_lt⟩ : Fin (d₀ + m)) = w := Fin.ext rfl
      rw [hw_eq]; simp
    · have hne : (⟨u.val, hu_lt⟩ : Fin (d₀ + m)) ≠ w := fun h ↦
        huw (Fin.ext (by simpa [wJ] using congrArg Fin.val h))
      simp [huw, hne]
  have hprod : ∀ μ : Fin (d₀ + J) →₀ ℕ, (∀ v ∈ μ.support, v.val < d₀ + m) →
      MvPolynomial.pderiv w (μ.prod fun n e ↦ g n ^ e) =
        MvPolynomial.eval₂ MvPolynomial.C g
          (MvPolynomial.pderiv wJ (MvPolynomial.monomial μ 1)) := by
    intro μ
    induction μ using Finsupp.induction with
    | zero => intro _; simp
    | single_add u a μ' hu ha ih =>
      intro hμ
      have hu_lt : u.val < d₀ + m := hμ u (by simp [Finsupp.mem_support_iff, ha])
      have hμ'_lt : ∀ v ∈ μ'.support, v.val < d₀ + m := fun v hv ↦ hμ v (by
        rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply]
        have hpos : 0 < μ' v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        omega)
      have hm_eq : MvPolynomial.monomial (Finsupp.single u a + μ') (1 : ℚ) =
          MvPolynomial.X u ^ a * MvPolynomial.monomial μ' 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      have hlhs : MvPolynomial.eval₂ MvPolynomial.C g (MvPolynomial.monomial μ' 1) =
          μ'.prod fun n e ↦ g n ^ e := by
        rw [MvPolynomial.eval₂_monomial, map_one, one_mul]
      rw [hm_eq, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
        Finsupp.prod_single_index (by simp), MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ih hμ'_lt, ← hlhs]
      have heval_eq : (MvPolynomial.eval₂ MvPolynomial.C g) (MvPolynomial.X u ^ a) = g u ^ a := by
        rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
      have heval_x : (MvPolynomial.eval₂ MvPolynomial.C g) (MvPolynomial.X u) = g u := by
        rw [MvPolynomial.eval₂_X]
      rw [heval_eq, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_natCast, MvPolynomial.eval₂_pow, heval_x,
        hX u hu_lt]
  have hmono : ∀ (μ : Fin (d₀ + J) →₀ ℕ) (c : ℚ),
      (∀ v ∈ μ.support, v.val < d₀ + m) →
      MvPolynomial.pderiv w (MvPolynomial.eval₂ MvPolynomial.C g (MvPolynomial.monomial μ c)) =
        MvPolynomial.eval₂ MvPolynomial.C g
          (MvPolynomial.pderiv wJ (MvPolynomial.monomial μ c)) := by
    intro μ c hμ
    rw [MvPolynomial.eval₂_monomial]
    have hmul_c : MvPolynomial.monomial μ c = MvPolynomial.C c * MvPolynomial.monomial μ 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    have hpd_mon : MvPolynomial.pderiv wJ (MvPolynomial.monomial μ c) =
        MvPolynomial.C c * MvPolynomial.pderiv wJ (MvPolynomial.monomial μ 1) := by
      rw [hmul_c, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
    rw [hpd_mon]
    have heval_mul : MvPolynomial.eval₂ MvPolynomial.C g
        (MvPolynomial.C c * MvPolynomial.pderiv wJ (MvPolynomial.monomial μ 1)) =
        MvPolynomial.C c * MvPolynomial.eval₂ MvPolynomial.C g
          (MvPolynomial.pderiv wJ (MvPolynomial.monomial μ 1)) := by
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    rw [heval_mul]
    have hpd_lhs : MvPolynomial.pderiv w
        (MvPolynomial.C c * (μ.prod fun n e ↦ g n ^ e)) =
        MvPolynomial.C c * MvPolynomial.pderiv w (μ.prod fun n e ↦ g n ^ e) := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
    rw [hpd_lhs, hprod μ hμ]
  intro p hp
  have hp_sum : ∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ) = p :=
    (MvPolynomial.as_sum p).symm
  conv_lhs => rw [← hp_sum, MvPolynomial.eval₂_sum, map_sum]
  conv_rhs => rw [← hp_sum, map_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ hmono μ (p.coeff μ) fun v hv ↦
    hp v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨μ, hμ, hv⟩)

private lemma aeval_restrictPoly {d₀ J m : ℕ}
    {p : MvPolynomial (Fin (d₀ + J)) ℚ} (hp : ∀ v ∈ p.vars, v.val < d₀ + m)
    (Y₁ : Fin (d₀ + J) → ℝ) (Y₂ : Fin (d₀ + m) → ℝ)
    (hY : ∀ (v : Fin (d₀ + J)) (hv : v.val < d₀ + m), Y₁ v = Y₂ ⟨v.val, hv⟩) :
    MvPolynomial.aeval Y₁ p =
      MvPolynomial.aeval Y₂
        (MvPolynomial.eval₂ MvPolynomial.C
          (fun v : Fin (d₀ + J) ↦
            if hv : v.val < d₀ + m then MvPolynomial.X ⟨v.val, hv⟩ else 0) p) := by
  classical
  let g : Fin (d₀ + J) → MvPolynomial (Fin (d₀ + m)) ℚ := fun v ↦
    if hv : v.val < d₀ + m then MvPolynomial.X ⟨v.val, hv⟩ else 0
  have h1 : MvPolynomial.aeval Y₂ (MvPolynomial.eval₂ MvPolynomial.C g p) =
      MvPolynomial.aeval (fun v : Fin (d₀ + J) ↦
        if hv : v.val < d₀ + m then Y₂ ⟨v.val, hv⟩ else 0) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C q => simp
    | add a b ha hb => rw [MvPolynomial.eval₂_add, map_add, map_add, ha, hb]
    | mul_X a v ha =>
      rw [MvPolynomial.eval₂_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X,
        MvPolynomial.eval₂_X]
      congr 1; simp only [g]; split_ifs with hv <;> simp
  rw [h1]
  refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
  have hvlt := hp v hv
  simp only [hvlt, ↓reduceDIte]
  exact hY v hvlt

private lemma mem_vars_pderiv_subset {σ R : Type*} [CommSemiring R]
    {i : σ} {p : MvPolynomial σ R} {v : σ} (hv : v ∈ (MvPolynomial.pderiv i p).vars) :
    v ∈ p.vars := by
  classical
  rw [MvPolynomial.mem_vars_iff_mem_support] at hv ⊢
  obtain ⟨μ, hμ, hvμ⟩ := hv
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hμ
  have hne : p.coeff (μ + Finsupp.single i 1) ≠ 0 := by
    intro h; simp [h] at hμ
  refine ⟨μ + Finsupp.single i 1, MvPolynomial.mem_support_iff.mpr hne, ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply]
  have hpos : 0 < μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvμ)
  omega

private lemma hasDerivWithinAt_sqrt_xiStar {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    {x : ℝ → EuclideanSpace ℝ (Fin d₀)} {x' : ℝ → Fin d₀ → ℝ} {s : Set ℝ}
    (hx : ∀ α : Fin d₀, ∀ t ∈ s,
      HasDerivWithinAt (fun u ↦ x u α) (x' t α) s t)
    (hxt : ∀ t ∈ s, ∀ α : Fin d₀,
      x' t α = rs.tildeF (WithLp.toLp 2 (RadSystem.joinXY (WithLp.ofLp (x t))
        (fun j ↦ Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) j)))) α) :
    ∀ (m : ℕ) (hm : m < J), ∀ t ∈ s,
      HasDerivWithinAt
        (fun u ↦ Real.sqrt (rs.xiStar (WithLp.ofLp (x u)) ⟨m, hm⟩))
        (rs.ratW ⟨m, hm⟩ (WithLp.toLp 2 (RadSystem.joinXY (WithLp.ofLp (x t))
          (fun j ↦ Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) j))))) s t := by
  let z : ℝ → EuclideanSpace ℝ (Fin (d₀ + J)) := fun u ↦
    WithLp.toLp 2 (RadSystem.joinXY (WithLp.ofLp (x u))
      (fun j ↦ Real.sqrt (rs.xiStar (WithLp.ofLp (x u)) j)))
  have hw_sq : ∀ u j, (z u (Fin.natAdd d₀ j)) ^ 2 = rs.xiStar (WithLp.ofLp (x u)) j :=
    fun u j ↦ by
      simp only [z, RadSystem.joinXY_natAdd]
      exact Real.sq_sqrt (zero_le_one.trans (rs.one_le_xiStar hL _ j))
  have hD_eq : ∀ u j, MvPolynomial.aeval (WithLp.ofLp (z u)) (rs.scriptD j) =
      rs.xiStar (WithLp.ofLp (x u)) j ^ 2 := fun u j ↦ by
    rw [RadSystem.scriptD_def, RadSystem.aeval_subSq, rs.xiStar_sq hL]
    have hjoin : RadSystem.joinXY (fun α ↦ z u (Fin.castAdd J α))
        (fun i ↦ z u (Fin.natAdd d₀ i) ^ 2) =
        RadSystem.joinXY (WithLp.ofLp (x u)) (rs.xiStar (WithLp.ofLp (x u))) := by
      ext v; refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
      · simp [z]
      · simp [hw_sq u i]
    rw [hjoin]
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm t ht
    let jm : Fin J := ⟨m, hm⟩
    let pm : MvPolynomial (Fin (d₀ + m)) ℚ :=
      MvPolynomial.eval₂ MvPolynomial.C
        (fun v : Fin (d₀ + J) ↦
          if hv : v.val < d₀ + m then MvPolynomial.X ⟨v.val, hv⟩ else 0) (rs.scriptD jm)
    let zm : ℝ → Fin (d₀ + m) → ℝ := fun u v ↦ z u ⟨v.val, by omega⟩
    let zm' : Fin (d₀ + m) → ℝ := fun v ↦
      if hv : v.val < d₀ then x' t ⟨v.val, hv⟩
      else rs.ratW ⟨v.val - d₀, by omega⟩ (z t)
    have hzm : ∀ v : Fin (d₀ + m), HasDerivWithinAt (fun u ↦ zm u v) (zm' v) s t := by
      intro v
      by_cases hv : v.val < d₀
      · have hveq : (⟨v.val, by omega⟩ : Fin (d₀ + J)) = Fin.castAdd J ⟨v.val, hv⟩ :=
          Fin.ext rfl
        simp only [zm, zm', hv, ↓reduceDIte, hveq, z, RadSystem.joinXY_castAdd]
        exact hx ⟨v.val, hv⟩ t ht
      · have hvJ : v.val - d₀ < J := by omega
        have hvm : v.val - d₀ < m := by omega
        have hveq : (⟨v.val, by omega⟩ : Fin (d₀ + J)) = Fin.natAdd d₀ ⟨v.val - d₀, hvJ⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [zm, zm', hv, ↓reduceDIte, hveq, z, RadSystem.joinXY_natAdd]
        exact ih (v.val - d₀) hvm hvJ t ht
    have hDm_eq : ∀ u, MvPolynomial.aeval (zm u) pm =
        MvPolynomial.aeval (WithLp.ofLp (z u)) (rs.scriptD jm) := fun u ↦
      (aeval_restrictPoly (rs.vars_scriptD jm) (WithLp.ofLp (z u)) (zm u)
        (fun _ _ ↦ rfl)).symm
    have hDm_deriv : HasDerivWithinAt
        (fun u ↦ MvPolynomial.aeval (WithLp.ofLp (z u)) (rs.scriptD jm))
        (rs.ratLambda jm (z t)) s t := by
      have hderiv := (hasDerivWithinAt_aeval pm hzm).congr
        (fun u _ ↦ (hDm_eq u).symm) (hDm_eq t).symm
      refine hderiv.congr_deriv ?_
      change ∑ v : Fin (d₀ + m), MvPolynomial.aeval (zm t) (MvPolynomial.pderiv v pm) * zm' v =
        (∑ α : Fin d₀, MvPolynomial.aeval (WithLp.ofLp (z t))
          (MvPolynomial.pderiv (Fin.castAdd J α) (rs.scriptD jm)) * rs.tildeF (z t) α) +
        (∑ i : Fin jm.val, MvPolynomial.aeval (WithLp.ofLp (z t))
          (MvPolynomial.pderiv (Fin.natAdd d₀ ⟨i.val, lt_trans i.isLt jm.isLt⟩)
            (rs.scriptD jm)) * rs.ratW ⟨i.val, lt_trans i.isLt jm.isLt⟩ (z t))
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hpd := pderiv_restrictPoly_of_vars hm.le (Fin.castAdd m α) (rs.scriptD jm)
          (rs.vars_scriptD jm)
        have hpd_val : MvPolynomial.aeval (zm t) (MvPolynomial.pderiv (Fin.castAdd m α) pm) =
            MvPolynomial.aeval (WithLp.ofLp (z t))
              (MvPolynomial.pderiv (Fin.castAdd J α) (rs.scriptD jm)) := by
          dsimp only [pm]
          rw [hpd]
          exact (aeval_restrictPoly (fun v hv ↦ rs.vars_scriptD jm v
            (mem_vars_pderiv_subset hv)) (WithLp.ofLp (z t)) (zm t)
            (fun _ _ ↦ rfl)).symm
        have hz_eq : zm' (Fin.castAdd m α) = rs.tildeF (z t) α := by
          simp [zm', hxt t ht α, z]
        rw [hpd_val, hz_eq]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpd := pderiv_restrictPoly_of_vars hm.le (Fin.natAdd d₀ i) (rs.scriptD jm)
          (rs.vars_scriptD jm)
        have hpd_val : MvPolynomial.aeval (zm t) (MvPolynomial.pderiv (Fin.natAdd d₀ i) pm) =
            MvPolynomial.aeval (WithLp.ofLp (z t))
              (MvPolynomial.pderiv (Fin.natAdd d₀ ⟨i.val, lt_trans i.isLt hm⟩)
                (rs.scriptD jm)) := by
          dsimp only [pm]
          rw [hpd]
          exact (aeval_restrictPoly (fun v hv ↦ rs.vars_scriptD jm v
            (mem_vars_pderiv_subset hv)) (WithLp.ofLp (z t)) (zm t)
            (fun _ _ ↦ rfl)).symm
        have hz_eq : zm' (Fin.natAdd d₀ i) =
            rs.ratW ⟨i.val, lt_trans i.isLt hm⟩ (z t) := by
          dsimp only [zm']
          rw [dite_eq_right (by simp)]
          have hsub : (Fin.natAdd d₀ i).val - d₀ = i.val := by simp
          congr 1; exact Fin.ext hsub
        rw [hpd_val, hz_eq]
    have hxi_pos : 0 < rs.xiStar (WithLp.ofLp (x t)) jm :=
      zero_lt_one.trans_le (rs.one_le_xiStar hL _ jm)
    have hD_pos : MvPolynomial.aeval (WithLp.ofLp (z t)) (rs.scriptD jm) ≠ 0 := by
      rw [hD_eq t jm]; exact (pow_pos hxi_pos 2).ne'
    have hsqrt_D : HasDerivWithinAt
        (fun u ↦ Real.sqrt (MvPolynomial.aeval (WithLp.ofLp (z u)) (rs.scriptD jm)))
        (rs.ratLambda jm (z t) / (2 * rs.xiStar (WithLp.ofLp (x t)) jm)) s t := by
      refine (hDm_deriv.sqrt hD_pos).congr_deriv ?_
      rw [hD_eq t jm, Real.sqrt_sq hxi_pos.le]
    have hfun_eq : ∀ u, Real.sqrt (rs.xiStar (WithLp.ofLp (x u)) jm) =
        Real.sqrt (Real.sqrt (MvPolynomial.aeval (WithLp.ofLp (z u)) (rs.scriptD jm))) :=
      fun u ↦ by rw [hD_eq u jm, Real.sqrt_sq (zero_le_one.trans (rs.one_le_xiStar hL _ jm))]
    have hsqrt_pos : Real.sqrt (MvPolynomial.aeval (WithLp.ofLp (z t)) (rs.scriptD jm)) ≠ 0 := by
      rw [hD_eq t jm, Real.sqrt_sq hxi_pos.le]; exact hxi_pos.ne'
    refine ((hsqrt_D.sqrt hsqrt_pos).congr (fun u _ ↦ hfun_eq u) (hfun_eq t)).congr_deriv ?_
    have hw_val : z t (Fin.natAdd d₀ jm) = Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) jm) := by
      simp [z]
    rw [rs.ratW_eq jm (z t), hw_val, hD_eq t jm, Real.sqrt_sq hxi_pos.le]
    have hsqr_ne : Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) jm) ≠ 0 :=
      (Real.sqrt_pos.mpr hxi_pos).ne'
    have hxi_sq : Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) jm) ^ 2 =
        rs.xiStar (WithLp.ofLp (x t)) jm := Real.sq_sqrt hxi_pos.le
    calc rs.ratLambda jm (z t) / (2 * rs.xiStar (WithLp.ofLp (x t)) jm) /
          (2 * Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) jm))
        = Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) jm) * rs.ratLambda jm (z t) /
            (4 * Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) jm) ^ 2 *
              rs.xiStar (WithLp.ofLp (x t)) jm) := by
          rw [sq, div_div, div_eq_div_iff (by positivity) (by positivity)]
          ring
      _ = Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) jm) * rs.ratLambda jm (z t) /
            (4 * rs.xiStar (WithLp.ofLp (x t)) jm ^ 2) := by rw [hxi_sq]; ring

/-- **Non-halting global divergence for `G`** (`\label{prop:G}`): when `U` does not halt on `n`,
the global trajectory from `(x_n^*, w_n^*)` with `w^*_{n, j} = \sqrt{\xi^*_j(x_n^*)}` exists
globally, remains on `{R = 0}`, and has `∫_0^T g(z(t)) dt → +∞`. -/
theorem nonhalt_diverges_ratG {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    (hdiv : ¬ U.HaltsOn n) :
    ∃ z₀ : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)),
    ∃ z : ℝ → EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)),
      ODE.IsGlobalForwardODESol (compileMonitorRadSystem U n).ratFieldG univ z₀ z ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, ratOutputG U n (z t)) atTop atTop := by
  let rs := compileMonitorRadSystem U n
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  obtain ⟨x, hx_sol, hx_div⟩ := nonhalt_diverges_smoothedMonitor hdiv
  let z : ℝ → EuclideanSpace ℝ (Fin (d₀ + J)) := fun t ↦
    WithLp.toLp 2 (RadSystem.joinXY (WithLp.ofLp (x t))
      (fun j ↦ Real.sqrt (rs.xiStar (WithLp.ofLp (x t)) j)))
  have hsq : ∀ t j, z t (Fin.natAdd d₀ j) ^ 2 = rs.xiStar (RadSystem.projX (z t)) j :=
    fun t j ↦ by
      have hpx : RadSystem.projX (z t) = WithLp.ofLp (x t) := by
        ext α; simp [z, RadSystem.projX_def]
      rw [hpx]
      simp only [z, RadSystem.joinXY_natAdd]
      exact Real.sq_sqrt
        (zero_le_one.trans (rs.one_le_xiStar (one_le_aeval_monitorScalePoly U n) _ j))
  have hx_coord : ∀ α : Fin d₀, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ x u α)
        (rs.tildeF (z t) α) (Ici 0) t := fun α t ht ↦ by
    have hsm := tildeF_eq_smoothedMonitorField_of_sq_w_eq_xiStar U n (hsq t)
    have hpx : WithLp.toLp 2 (RadSystem.projX (z t)) = x t := by
      ext β; simp [z, RadSystem.projX_def]
    rw [hpx] at hsm
    have hder := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x t) α).comp_hasDerivWithinAt t
      (hx_sol.hasDerivWithinAt ht)
    refine hder.congr_deriv ?_
    exact (congrFun (congrArg WithLp.ofLp hsm) α).symm
  have hw_deriv := hasDerivWithinAt_sqrt_xiStar (one_le_aeval_monitorScalePoly U n) hx_coord
    (fun t _ α ↦ rfl)
  have hz_sol : ODE.IsGlobalForwardODESol rs.ratFieldG univ (z 0) z := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hpi : HasDerivWithinAt (fun u v ↦ z u v) (WithLp.ofLp (rs.ratFieldG (z t))) (Ici 0) t := by
      rw [hasDerivWithinAt_pi]
      intro v
      by_cases hv : v.val < d₀
      · have hveq : v = Fin.castAdd J ⟨v.val, hv⟩ := Fin.ext rfl
        have hfun : (fun u ↦ z u v) = fun u ↦ x u ⟨v.val, hv⟩ := funext fun u ↦ by
          dsimp only [z]
          rw [WithLp.ofLp_toLp]
          exact congrArg (fun idx ↦ RadSystem.joinXY (WithLp.ofLp (x u))
              (fun j ↦ Real.sqrt (rs.xiStar (WithLp.ofLp (x u)) j)) idx) hveq |>.trans
            (RadSystem.joinXY_castAdd _ _ _)
        rw [hfun]
        have hdr := hx_coord ⟨v.val, hv⟩ t ht
        have hrhs : rs.tildeF (z t) ⟨v.val, hv⟩ = rs.ratFieldG (z t) v := by
          conv_rhs => rw [hveq]
          exact (rs.ratFieldG_castAdd (z t) ⟨v.val, hv⟩).symm
        exact hdr.congr_deriv hrhs
      · have hvJ : v.val - d₀ < J := by omega
        have hveq : v = Fin.natAdd d₀ ⟨v.val - d₀, hvJ⟩ := Fin.ext (by dsimp; omega)
        have hfun : (fun u ↦ z u v) =
            fun u ↦ Real.sqrt (rs.xiStar (WithLp.ofLp (x u)) ⟨v.val - d₀, hvJ⟩) :=
          funext fun u ↦ by
            dsimp only [z]
            rw [WithLp.ofLp_toLp]
            exact congrArg (fun idx ↦ RadSystem.joinXY (WithLp.ofLp (x u))
                (fun j ↦ Real.sqrt (rs.xiStar (WithLp.ofLp (x u)) j)) idx) hveq |>.trans
              (RadSystem.joinXY_natAdd _ _ _)
        rw [hfun]
        have hdr := hw_deriv (v.val - d₀) hvJ t ht
        have hrhs : rs.ratW ⟨v.val - d₀, hvJ⟩ (z t) = rs.ratFieldG (z t) v := by
          conv_rhs => rw [hveq]
          exact (rs.ratFieldG_natAdd (z t) ⟨v.val - d₀, hvJ⟩).symm
        exact hdr.congr_deriv hrhs
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt t hpi
  have hg_eq : ∀ t : ℝ, ratOutputG U n (z t) = smoothedMonitorOutput U n (x t) := fun t ↦ by
    have hR : ∀ j : Fin J, rs.defectR (z t) j = 0 := fun j ↦ by
      rw [RadSystem.defectR_def, RadSystem.scriptD_def, RadSystem.aeval_subSq]
      have hjoin : RadSystem.joinXY (fun α ↦ z t (Fin.castAdd J α))
          (fun i ↦ z t (Fin.natAdd d₀ i) ^ 2) =
          RadSystem.joinXY (WithLp.ofLp (x t)) (rs.xiStar (WithLp.ofLp (x t))) := by
        ext v; refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
        · rw [RadSystem.joinXY_castAdd, RadSystem.joinXY_castAdd]
          dsimp only [z]
          rw [WithLp.ofLp_toLp, RadSystem.joinXY_castAdd]
        · have hi := hsq t i
          have hpx : RadSystem.projX (z t) = WithLp.ofLp (x t) := by
            ext α; simp [z, RadSystem.projX_def]
          rw [hpx] at hi
          rw [RadSystem.joinXY_natAdd, RadSystem.joinXY_natAdd]
          exact hi
      rw [hjoin, ← rs.xiStar_sq (one_le_aeval_monitorScalePoly U n)]
      have hsq4 : z t (Fin.natAdd d₀ j) ^ 4 = (z t (Fin.natAdd d₀ j) ^ 2) ^ 2 := by ring
      have hw2 : z t (Fin.natAdd d₀ j) ^ 2 = rs.xiStar (WithLp.ofLp (x t)) j := by
        have hj := hsq t j
        have hpx : RadSystem.projX (z t) = WithLp.ofLp (x t) := by
          ext α; simp [z, RadSystem.projX_def]
        rwa [hpx] at hj
      rw [hsq4, hw2, sub_self]
    have hnorm0 : ‖rs.defectVec (z t)‖ ^ 2 = 0 := by
      rw [RadSystem.norm_sq_defectVec]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hR j]
    have htildeO := tildeO_eq_smoothedMonitorOutput_of_sq_w_eq_xiStar U n (hsq t)
    have hpx : WithLp.toLp 2 (RadSystem.projX (z t)) = x t := by
      ext β; simp [z, RadSystem.projX_def]
    rw [hpx] at htildeO
    rw [ratOutputG_def, hnorm0, mul_zero, sub_zero]
    exact htildeO
  refine ⟨z 0, z, hz_sol, ?_⟩
  simpa only [hg_eq] using hx_div

/-- Whenever `U` does not halt on `n`, `accumulatedOutput (ratFieldG) (ratOutputG) = ⊤`. -/
theorem accumulatedOutput_ratG_eq_top_of_nonhalt {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    (hdiv : ¬ U.HaltsOn n) :
    accumulatedOutput (compileMonitorRadSystem U n).ratFieldG (ratOutputG U n) = ⊤ := by
  rw [eq_top_iff]; refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨M, _, hM⟩ := (accumulatedOutput_lt_top_iff _ _).mp hlt
  obtain ⟨z₀, z, hz, hlim⟩ := nonhalt_diverges_ratG hdiv
  obtain ⟨T, hT0, hT⟩ := ((Filter.tendsto_atTop.mp hlim (M + 1)).and
    (Filter.eventually_ge_atTop (0 : ℝ))).exists
  linarith [hM z₀ T z (hz.restrict_Icc hT)]

/-- **Proposition `prop:G`**: `U` halts on `n` if and only if `accumulatedOutput G g < ⊤`. -/
theorem accumulatedOutput_ratG_lt_top_iff {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    U.HaltsOn n ↔
      accumulatedOutput (compileMonitorRadSystem U n).ratFieldG (ratOutputG U n) < ⊤ :=
  ⟨fun ⟨_, hT⟩ ↦ accumulatedOutput_ratG_lt_top_of_halting hT, fun hlt ↦ by
    by_contra hdiv
    rw [accumulatedOutput_ratG_eq_top_of_nonhalt hdiv] at hlt
    exact lt_irrefl ⊤ hlt⟩

end PenaltyPropG

/-! ### 2. Clearing Denominators and Time Change (`lem:timechange`) -/

section ClearDenominators

private lemma exists_timeReparam_Icc {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg_pos : ∀ t ∈ Icc 0 T, 0 < g t) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ 0 ≤ e T ∧ Continuous e ∧ Continuous e.symm ∧
      (∀ t ∈ Icc 0 T, e t = ∫ u in (0 : ℝ)..t, g u) ∧ MapsTo e (Icc 0 T) (Icc 0 (e T)) ∧
      MapsTo e.symm (Icc 0 (e T)) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt e (g t) (Icc 0 T) t) ∧
      (∀ s ∈ Icc 0 (e T), HasDerivWithinAt e.symm (g (e.symm s))⁻¹ (Icc 0 (e T)) s) ∧
      (∀ t ∈ Icc 0 T, ∀ f : ℝ → ℝ,
        ∫ u in (0 : ℝ)..t, f (e u) * g u = ∫ v in (0 : ℝ)..(e t), f v) := by
  let gExt : ℝ → ℝ := fun u ↦ g (projIcc 0 T hT u)
  have hgExt_cont : Continuous gExt := continuousOn_univ.mp (hg_cont.comp
    (continuous_subtype_val.comp continuous_projIcc).continuousOn fun u _ ↦ (projIcc 0 T hT u).2)
  obtain ⟨m, hm_mem, hm_min⟩ := (isCompact_Icc.image_of_continuousOn hg_cont).exists_isMinOn
    ⟨g 0, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩ continuousOn_id
  obtain ⟨tm, htm, rfl⟩ := hm_mem
  set c : ℝ := g tm; have hc : 0 < c := hg_pos tm htm
  have hgExt_ge : ∀ u : ℝ, c ≤ gExt u := fun u ↦ hm_min ⟨_, (projIcc 0 T hT u).2, rfl⟩
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, gExt u
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (gExt t) t := fun t ↦
    integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
      (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgExt_cont.continuousAt
  have hG_mono : StrictMono G := strictMono_of_deriv_pos fun t ↦ by
    rw [(hG_deriv t).deriv]; exact hc.trans_le (hgExt_ge t)
  have hG_nonneg : ∀ t ≥ 0, c * t ≤ G t := fun t ht ↦ by
    have hle := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (μ := volume))
      (hgExt_cont.intervalIntegrable 0 t) fun u _ ↦ hgExt_ge u
    simpa [G, mul_comm] using hle
  have hG_nonpos : ∀ t ≤ 0, G t ≤ c * t := fun t ht ↦ by
    have hle := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (μ := volume))
      (hgExt_cont.intervalIntegrable t 0) fun u _ ↦ hgExt_ge u
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hle
    rw [show G t = -∫ u in t..(0 : ℝ), gExt u from intervalIntegral.integral_symm t 0]; linarith
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt
  have hG_surj : Surjective G := hG_cont.surjective
    (tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hG_nonneg)
      (tendsto_const_nhds.pos_mul_atTop hc tendsto_id))
    (tendsto_atBot_mono' atBot (eventually_le_atBot (0 : ℝ) |>.mono hG_nonpos)
      (tendsto_const_nhds.pos_mul_atBot hc tendsto_id))
  let e : ℝ ≃o ℝ := hG_mono.orderIsoOfSurjective G hG_surj
  have he0 : e 0 = 0 := by simp [e, G]
  have he_deriv : ∀ u : ℝ, HasDerivAt e (gExt u) u := fun u ↦ by
    simpa [show (e : ℝ → ℝ) = G from rfl] using hG_deriv u
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun t ↦ (he_deriv t).continuousAt
  have he_symm_deriv : ∀ u : ℝ, HasDerivAt e.symm (gExt (e.symm u))⁻¹ u := fun u ↦
    (hG_deriv (e.symm u)).of_local_left_inverse e.symm.continuous.continuousAt
      (hc.trans_le (hgExt_ge (e.symm u))).ne' (Eventually.of_forall fun y ↦ e.apply_symm_apply y)
  have hmaps_symm : MapsTo e.symm (Icc 0 (e T)) (Icc 0 T) := fun s hs ↦
    ⟨by rw [← e.symm_apply_apply 0, he0]; exact e.symm.monotone hs.1,
     by rw [← e.symm_apply_apply T]; exact e.symm.monotone hs.2⟩
  refine ⟨e, he0, by rw [← he0]; exact e.monotone hT, he_cont, e.symm.continuous,
    fun t ht ↦ intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le ht.1] at hu; simp [projIcc_of_mem hT ⟨hu.1, hu.2.trans ht.2⟩],
    fun t ht ↦ ⟨by rw [← he0]; exact e.monotone ht.1, e.monotone ht.2⟩, hmaps_symm,
    fun t ht ↦ by simpa [gExt, projIcc_of_mem hT ht] using (he_deriv t).hasDerivWithinAt,
    fun s hs ↦ by
      simpa [gExt, projIcc_of_mem hT (hmaps_symm hs)] using (he_symm_deriv s).hasDerivWithinAt,
    fun t ht f ↦ ?_⟩
  have hc1 : ∫ u in (0 : ℝ)..t, f (e u) * g u = ∫ u in (0 : ℝ)..t, (f ∘ e) u * gExt u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le ht.1] at hu; simp [gExt, projIcc_of_mem hT ⟨hu.1, hu.2.trans ht.2⟩]
  rw [hc1, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg he_cont.continuousOn
    (fun u _ ↦ he_deriv u) (fun u _ ↦ (hc.trans_le (hgExt_ge u)).le), he0]

/-- Common `scaleL` exponent `E_L = max(K_f, K_o)` covering all denominators of `ratFieldG` and
`ratOutputG`. -/
def commonDenomPowL {d₀ J : ℕ} (rs : RadSystem d₀ J) : ℕ :=
  max rs.maxFieldPowL rs.outPowL

/-- Common polynomial denominator `Q(x, w) = L(x)^{E_L} ∏_{j} D_j(x, w) ≥ 1`. -/
noncomputable def commonDenomPoly {d₀ J : ℕ} (rs : RadSystem d₀ J) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  liftBase J rs.scaleL ^ commonDenomPowL rs * ∏ j : Fin J, rs.scriptD j

lemma commonDenomPoly_def {d₀ J : ℕ} (rs : RadSystem d₀ J) :
    commonDenomPoly rs =
      liftBase J rs.scaleL ^ commonDenomPowL rs * ∏ j : Fin J, rs.scriptD j := rfl

lemma one_le_aeval_commonDenomPoly {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    1 ≤ MvPolynomial.aeval (WithLp.ofLp z) (commonDenomPoly rs) := by
  rw [commonDenomPoly_def, map_mul, map_pow, liftBase_def, MvPolynomial.aeval_rename, map_prod]
  have hL1 : 1 ≤ MvPolynomial.aeval (RadSystem.projX z) rs.scaleL ^ commonDenomPowL rs :=
    one_le_pow₀ (hL (RadSystem.projX z))
  have hD1 : 1 ≤ ∏ j : Fin J, MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD j) :=
    Finset.prod_induction _ (fun x ↦ 1 ≤ x)
      (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun j _ ↦ rs.one_le_aeval_scriptD hL j z
  exact one_le_mul_of_one_le_of_one_le hL1 hD1

/-- Cleared polynomial vector field `P_n = Q · G` in `ℚ[x, w]^{d₀ + J}`. -/
noncomputable def clearedFieldPoly {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (v : Fin (3 + 2 * (k + 3) + monitorNumRads U)) :
    MvPolynomial (Fin (3 + 2 * (k + 3) + monitorNumRads U)) ℚ :=
  let rs := compileMonitorRadSystem U n
  let E_L := commonDenomPowL rs
  Fin.addCases
    (fun α ↦ rs.tildeNumF α * liftBase (monitorNumRads U) rs.scaleL ^ (E_L - rs.fieldPowL α) *
      ∏ r : Fin (monitorNumRads U), rs.scriptD r)
    (fun j ↦ rs.numW j * liftBase (monitorNumRads U) rs.scaleL ^ (E_L - rs.maxFieldPowL) *
      ∏ r : Fin (monitorNumRads U), if j.val < r.val then rs.scriptD r else 1)
    v

/-- Cleared polynomial scalar output `b_n = Q · g` in `ℚ[x, w]`. -/
noncomputable def clearedOutputPoly {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    MvPolynomial (Fin (3 + 2 * (k + 3) + monitorNumRads U)) ℚ :=
  let rs := compileMonitorRadSystem U n
  let E_L := commonDenomPowL rs
  let Q := commonDenomPoly rs
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let θPoly : MvPolynomial (Fin (d₀ + J)) ℚ := MvPolynomial.X (Fin.castAdd J ⟨0, by omega⟩)
  let RvecSq : MvPolynomial (Fin (d₀ + J)) ℚ :=
    ∑ j : Fin J, (MvPolynomial.X (Fin.natAdd d₀ j) ^ 4 - rs.scriptD j) ^ 2
  rs.tildeNumO * liftBase J rs.scaleL ^ (E_L - rs.outPowL) * ∏ r : Fin J, rs.scriptD r -
    Q * (1 + θPoly ^ 2) * monitorDefectWeightPoly U n ^ 2 * RvecSq

lemma polyField_clearedFieldPoly_eq {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) :
    polyField (clearedFieldPoly U n) z =
      MvPolynomial.aeval (WithLp.ofLp z) (commonDenomPoly (compileMonitorRadSystem U n)) •
        (compileMonitorRadSystem U n).ratFieldG z := by
  let rs := compileMonitorRadSystem U n
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let Lx := MvPolynomial.aeval (RadSystem.projX z) rs.scaleL
  have hLx_pos : 0 < Lx := zero_lt_one.trans_le (one_le_aeval_monitorScalePoly U n _)
  have hD_pos : ∀ j : Fin J, 0 < MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD j) := fun j ↦
    zero_lt_one.trans_le (rs.one_le_aeval_scriptD (one_le_aeval_monitorScalePoly U n) j z)
  have hLlift : MvPolynomial.aeval (WithLp.ofLp z) (liftBase J rs.scaleL) = Lx := by
    simp [liftBase_def, MvPolynomial.aeval_rename]; rfl
  ext v
  simp only [polyField_def, clearedFieldPoly, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_toLp]
  refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) v
  · rw [Fin.addCases_left, rs.ratFieldG_castAdd, rs.tildeF_def, commonDenomPoly_def]
    simp only [map_mul, map_pow, map_prod]
    rw [hLlift]
    let a := MvPolynomial.aeval (WithLp.ofLp z) (rs.tildeNumF α)
    let kpow := rs.fieldPowL α
    let E := commonDenomPowL rs
    let Dprod := ∏ r : Fin J, MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD r)
    have hle : kpow ≤ E :=
      le_trans (Finset.le_sup (Finset.mem_univ α) (f := rs.fieldPowL)) (le_max_left _ _)
    have hpow : Lx ^ kpow * Lx ^ (E - kpow) = Lx ^ E := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hden_ne : Lx ^ kpow ≠ 0 := (pow_pos hLx_pos kpow).ne'
    change a * Lx ^ (E - kpow) * Dprod = Lx ^ E * Dprod * (a / Lx ^ kpow)
    rw [mul_div_assoc', eq_div_iff hden_ne]
    calc a * Lx ^ (E - kpow) * Dprod * Lx ^ kpow
        = a * (Lx ^ kpow * Lx ^ (E - kpow)) * Dprod := by ring
      _ = Lx ^ E * Dprod * a := by rw [hpow]; ring
  · rw [Fin.addCases_right, rs.ratFieldG_natAdd,
      rs.ratW_eq_div_poly (one_le_aeval_monitorScalePoly U n), commonDenomPoly_def]
    simp only [map_mul, map_pow, map_prod]
    rw [hLlift]
    let K := rs.maxFieldPowL
    let E := commonDenomPowL rs
    let Wnum := MvPolynomial.aeval (WithLp.ofLp z) (rs.numW j)
    let Dprod := ∏ r : Fin J, MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD r)
    let Dle := ∏ r : Fin (j.val + 1),
      MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD ⟨r.val, by omega⟩)
    let Dgt := ∏ r : Fin J, MvPolynomial.aeval (WithLp.ofLp z)
      (if j.val < r.val then rs.scriptD r else 1)
    have hle : K ≤ E := le_max_left _ _
    have hpow : Lx ^ K * Lx ^ (E - K) = Lx ^ E := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hprod_split : Dprod = Dle * Dgt := by
      let fD : Fin J → ℝ := fun r ↦ MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD r)
      have hpart : (∏ r : Fin J, fD r) =
          (∏ r : Fin J, if r.val ≤ j.val then fD r else 1) *
          (∏ r : Fin J, if j.val < r.val then fD r else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hle' : r.val ≤ j.val
        · simp [hle', show ¬ j.val < r.val by omega]
        · simp [hle', show j.val < r.val by omega]
      have hle_eq : (∏ r : Fin J, if r.val ≤ j.val then fD r else 1) = Dle := by
        rw [← Finset.prod_filter (p := fun r : Fin J ↦ r.val ≤ j.val)]
        refine Finset.prod_nbij' (fun r ↦ ⟨min r.val j.val, by omega⟩)
          (fun r ↦ ⟨r.val, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ r.isLt⟩)
          (fun r hr ↦ Fin.ext (Nat.min_eq_left (Finset.mem_filter.mp hr).2))
          (fun r _ ↦ Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ r.isLt)))
          (fun r hr ↦ by
            dsimp only [fD]
            exact congrArg (fun idx ↦ MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD idx))
              (Fin.ext (Nat.min_eq_left (Finset.mem_filter.mp hr).2).symm))
      have hgt_eq : (∏ r : Fin J, if j.val < r.val then fD r else 1) = Dgt :=
        Finset.prod_congr rfl fun r _ ↦ by
          dsimp only [fD]; split_ifs with h <;> simp
      calc Dprod = ∏ r : Fin J, fD r := rfl
        _ = (∏ r : Fin J, if r.val ≤ j.val then fD r else 1) *
            (∏ r : Fin J, if j.val < r.val then fD r else 1) := hpart
        _ = Dle * Dgt := by rw [hle_eq, hgt_eq]
    have hDle_ne : Dle ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hD_pos ⟨r.val, by omega⟩).ne'
    have hden_ne : Lx ^ K * Dle ≠ 0 := mul_ne_zero (pow_pos hLx_pos K).ne' hDle_ne
    change Wnum * Lx ^ (E - K) * Dgt = Lx ^ E * Dprod * (Wnum / (Lx ^ K * Dle))
    rw [mul_div_assoc', eq_div_iff hden_ne]
    calc Wnum * Lx ^ (E - K) * Dgt * (Lx ^ K * Dle)
        = Wnum * (Lx ^ K * Lx ^ (E - K)) * (Dle * Dgt) := by ring
      _ = Lx ^ E * Dprod * Wnum := by rw [hpow, ← hprod_split]; ring

lemma polyEval_clearedOutputPoly_eq {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) :
    polyEval (clearedOutputPoly U n) z =
      MvPolynomial.aeval (WithLp.ofLp z) (commonDenomPoly (compileMonitorRadSystem U n)) *
        ratOutputG U n z := by
  let rs := compileMonitorRadSystem U n
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let Lx := MvPolynomial.aeval (RadSystem.projX z) rs.scaleL
  have hLx_pos : 0 < Lx := zero_lt_one.trans_le (one_le_aeval_monitorScalePoly U n _)
  have hLlift : MvPolynomial.aeval (WithLp.ofLp z) (liftBase J rs.scaleL) = Lx := by
    simp [liftBase_def, MvPolynomial.aeval_rename]; rfl
  have hRsq : MvPolynomial.aeval (WithLp.ofLp z)
      (∑ j : Fin J,
        (MvPolynomial.X (R := ℚ) (Fin.natAdd d₀ j) ^ 4 - rs.scriptD j) ^ 2) =
      ‖rs.defectVec z‖ ^ 2 := by
    rw [map_sum, RadSystem.norm_sq_defectVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RadSystem.defectR_def]; rfl
  have hθ : MvPolynomial.aeval (WithLp.ofLp z)
      (MvPolynomial.X (R := ℚ) (Fin.castAdd J (⟨0, by omega⟩ : Fin d₀))) =
      monTheta (WithLp.toLp 2 (RadSystem.projX z)) := by
    simp [monTheta_def, RadSystem.projX_def]; rfl
  rw [polyEval_def, clearedOutputPoly, ratOutputG_def, RadSystem.tildeO_def]
  simp only [map_sub, map_mul, map_add, map_one, map_pow, map_prod]
  rw [hLlift, hRsq, hθ]
  let E := commonDenomPowL rs
  let op := rs.outPowL
  let Dprod := ∏ r : Fin J, MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD r)
  let oNum := MvPolynomial.aeval (WithLp.ofLp z) rs.tildeNumO
  let pen := (1 + monTheta (WithLp.toLp 2 (RadSystem.projX z)) ^ 2) *
    MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) ^ 2 *
    ‖rs.defectVec z‖ ^ 2
  let Qval := MvPolynomial.aeval (WithLp.ofLp z) (commonDenomPoly rs)
  have hle : op ≤ E := le_max_right _ _
  have hpow : Lx ^ op * Lx ^ (E - op) = Lx ^ E := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have hQ_def : Qval = Lx ^ E * Dprod := by
    dsimp only [Qval]; rw [commonDenomPoly_def, map_mul, map_pow, hLlift, map_prod]
  have hden_ne : Lx ^ op ≠ 0 := (pow_pos hLx_pos op).ne'
  have hpen_eq : MvPolynomial.aeval (WithLp.ofLp z) (commonDenomPoly rs) *
      (1 + monTheta (WithLp.toLp 2 (RadSystem.projX z)) ^ 2) *
      MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) ^ 2 *
      ‖rs.defectVec z‖ ^ 2 = Qval * pen := by
    dsimp only [Qval, pen]; ring
  change oNum * Lx ^ (E - op) * Dprod - _ = Qval * (oNum / Lx ^ op - pen)
  rw [hpen_eq, mul_sub, sub_left_inj, mul_div_assoc', eq_div_iff hden_ne, hQ_def]
  calc oNum * Lx ^ (E - op) * Dprod * Lx ^ op
      = oNum * (Lx ^ op * Lx ^ (E - op)) * Dprod := by ring
    _ = Lx ^ E * Dprod * oNum := by rw [hpow]; ring

/-- **Lemma `lem:timechange`**: clearing denominators preserves `accumulatedOutput`:
`B(P_n, b_n) = B(G_n, g_n)`. -/
theorem accumulatedOutput_clearedPoly_eq {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    accumulatedOutput (polyField (clearedFieldPoly U n)) (polyEval (clearedOutputPoly U n)) =
      accumulatedOutput (compileMonitorRadSystem U n).ratFieldG (ratOutputG U n) := by
  let rs := compileMonitorRadSystem U n
  let Q : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)) → ℝ := fun z ↦
    MvPolynomial.aeval (WithLp.ofLp z) (commonDenomPoly rs)
  have hQ_cont : Continuous Q := (contDiff_aeval_piLp _).continuous
  have hQ_pos : ∀ z, 0 < Q z := fun z ↦
    zero_lt_one.trans_le (one_le_aeval_commonDenomPoly (one_le_aeval_monitorScalePoly U n) z)
  apply le_antisymm
  · refine sSup_le ?_; rintro r ⟨z₀, S, Y, hY, rfl⟩
    have hQ_cont_on : ContinuousOn (fun s ↦ Q (Y s)) (Icc 0 S) :=
      (hQ_cont.comp_continuousOn hY.continuousOn)
    obtain ⟨e, he0, hT_nn, _, _, _, _, hmaps_symm, _, he_symm_deriv, hcov⟩ :=
      exists_timeReparam_Icc (g := fun s ↦ Q (Y s)) hY.nonneg hQ_cont_on
        fun s _ ↦ hQ_pos (Y s)
    let T : ℝ := e S
    let X : ℝ → EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)) :=
      fun t ↦ Y (e.symm t)
    have hX_sol : ODE.IsLocalForwardODESol rs.ratFieldG univ z₀ T X := by
      refine ⟨hT_nn, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      · have hsym0 : e.symm 0 = 0 := by nth_rw 1 [← he0]; exact e.symm_apply_apply 0
        simp [X, hsym0, hY.apply_zero]
      · have hst : e.symm t ∈ Icc 0 S := hmaps_symm ht
        have hY' := (hY.hasDerivWithinAt hst).congr_deriv
          (polyField_clearedFieldPoly_eq U n (Y (e.symm t)))
        refine (hY'.scomp t (he_symm_deriv t ht) hmaps_symm).congr_deriv ?_
        rw [smul_smul, inv_mul_cancel₀ (hQ_pos _).ne', one_smul]
    have hint : ∫ s in (0 : ℝ)..S, polyEval (clearedOutputPoly U n) (Y s) =
        ∫ t in (0 : ℝ)..T, ratOutputG U n (X t) := by
      have heq : ∫ s in (0 : ℝ)..S, polyEval (clearedOutputPoly U n) (Y s) =
          ∫ s in (0 : ℝ)..S, ratOutputG U n (X (e s)) * Q (Y s) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          have hXeq : X (e s) = Y s := by simp [X, e.symm_apply_apply s]
          rw [hXeq, polyEval_clearedOutputPoly_eq, mul_comm]
      rw [heq, hcov S ⟨hY.nonneg, le_rfl⟩ (fun t ↦ ratOutputG U n (X t))]
    rw [hint]; exact le_sSup ⟨z₀, T, X, hX_sol, rfl⟩
  · refine sSup_le ?_; rintro r ⟨z₀, T, X, hX, rfl⟩
    have hQ_cont_on : ContinuousOn (fun t ↦ (Q (X t))⁻¹) (Icc 0 T) :=
      (hQ_cont.comp_continuousOn hX.continuousOn).inv₀ fun t _ ↦ (hQ_pos (X t)).ne'
    obtain ⟨e, he0, hS_nn, _, _, _, _, hmaps_symm, _, he_symm_deriv, hcov⟩ :=
      exists_timeReparam_Icc (g := fun t ↦ (Q (X t))⁻¹) hX.nonneg hQ_cont_on
        fun t _ ↦ inv_pos.mpr (hQ_pos (X t))
    let S : ℝ := e T
    let Y : ℝ → EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)) :=
      fun s ↦ X (e.symm s)
    have hY_sol : ODE.IsLocalForwardODESol (polyField (clearedFieldPoly U n)) univ z₀ S Y := by
      refine ⟨hS_nn, ?_, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      · have hsym0 : e.symm 0 = 0 := by nth_rw 1 [← he0]; exact e.symm_apply_apply 0
        simp [Y, hsym0, hX.apply_zero]
      · have hts : e.symm s ∈ Icc 0 T := hmaps_symm hs
        have hX' := hX.hasDerivWithinAt hts
        refine (hX'.scomp s (he_symm_deriv s hs) hmaps_symm).congr_deriv ?_
        rw [inv_inv, polyField_clearedFieldPoly_eq]
    have hint : ∫ t in (0 : ℝ)..T, ratOutputG U n (X t) =
        ∫ s in (0 : ℝ)..S, polyEval (clearedOutputPoly U n) (Y s) := by
      have heq : ∫ t in (0 : ℝ)..T, ratOutputG U n (X t) =
          ∫ t in (0 : ℝ)..T, polyEval (clearedOutputPoly U n) (Y (e t)) * (Q (X t))⁻¹ :=
        intervalIntegral.integral_congr fun t _ ↦ by
          have hYeq : Y (e t) = X t := by simp [Y, e.symm_apply_apply t]
          rw [hYeq, polyEval_clearedOutputPoly_eq, mul_comm (Q (X t)) _, mul_assoc,
            mul_inv_cancel₀ (hQ_pos (X t)).ne', mul_one]
      rw [heq, hcov T ⟨hX.nonneg, le_rfl⟩ (fun s ↦ polyEval (clearedOutputPoly U n) (Y s))]
    rw [hint]; exact le_sSup ⟨z₀, S, Y, hY_sol, rfl⟩

/-- `U` halts on `n` if and only if `accumulatedOutput (polyField P_n) (polyEval b_n) < ⊤`. -/
theorem accumulatedOutput_clearedPoly_lt_top_iff {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    U.HaltsOn n ↔
      accumulatedOutput (polyField (clearedFieldPoly U n)) (polyEval (clearedOutputPoly U n)) <
        ⊤ := by
  rw [accumulatedOutput_clearedPoly_eq, accumulatedOutput_ratG_lt_top_iff]

private lemma computable_clearedPoly_aux {k S : ℕ} (U : RegMachine k S)
    (rs : ℕ → RadSystem (3 + 2 * (k + 3)) (monitorNumRads U))
    (hrs : rs = compileMonitorRadSystem U)
    (hfp : ∀ (n : ℕ) (α : Fin (3 + 2 * (k + 3))), (rs n).fieldPowL α = (rs 0).fieldPowL α)
    (hop : ∀ n : ℕ, (rs n).outPowL = (rs 0).outPowL)
    (hcL : Computable (fun n ↦ (rs n).scaleL))
    (hBL_ex : ∃ B : ℕ, ∀ n, (rs n).scaleL.totalDegree ≤ B)
    (hsD : ∀ j : Fin (monitorNumRads U),
      Computable (fun n ↦ (rs n).scriptD j) ∧
      ∃ B : ℕ, ∀ n, ((rs n).scriptD j).totalDegree ≤ B)
    (htF : ∀ α : Fin (3 + 2 * (k + 3)),
      Computable (fun n ↦ (rs n).tildeNumF α) ∧
      ∃ B : ℕ, ∀ n, ((rs n).tildeNumF α).totalDegree ≤ B)
    (htO : Computable (fun n ↦ (rs n).tildeNumO) ∧
      ∃ B : ℕ, ∀ n, (rs n).tildeNumO.totalDegree ≤ B)
    (hnumW : ∀ j : Fin (monitorNumRads U),
      Computable (fun n ↦ (rs n).numW j) ∧
      ∃ B : ℕ, ∀ n, ((rs n).numW j).totalDegree ≤ B)
    (hcW : Computable (monitorDefectWeightPoly U))
    (hBW_ex : ∃ B : ℕ, ∀ n : ℕ, (monitorDefectWeightPoly U n).totalDegree ≤ B) :
    (∀ v : Fin (3 + 2 * (k + 3) + monitorNumRads U),
      Computable (fun n ↦ clearedFieldPoly U n v) ∧
      ∃ B : ℕ, ∀ n : ℕ, (clearedFieldPoly U n v).totalDegree ≤ B) ∧
    (Computable (clearedOutputPoly U) ∧
      ∃ B : ℕ, ∀ n : ℕ, (clearedOutputPoly U n).totalDegree ≤ B) := by
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  obtain ⟨BL, hBL⟩ := hBL_ex
  obtain ⟨BW, hBW⟩ := hBW_ex
  have hK_eq : ∀ n, (rs n).maxFieldPowL = (rs 0).maxFieldPowL := fun n ↦ by
    simp only [RadSystem.maxFieldPowL_def]
    exact Finset.sup_congr rfl fun α _ ↦ hfp n α
  have hEL_eq : ∀ n, commonDenomPowL (rs n) = commonDenomPowL (rs 0) := fun n ↦ by
    rw [commonDenomPowL, commonDenomPowL, hK_eq n, hop n]
  have hLlift_c : Computable (fun n ↦ liftBase J (rs n).scaleL) :=
    (MvPolynomial.computable_rename_fin (Fin.castAdd J)).comp hcL
  have hLlift_deg : ∀ n, (liftBase J (rs n).scaleL).totalDegree ≤ BL :=
    fun n ↦ (MvPolynomial.totalDegree_rename_le _ _).trans (hBL n)
  obtain ⟨hcDprod, BDprod, hBDprod⟩ := computable_degree_fin_prod
    (g := fun (r : Fin J) n ↦ (rs n).scriptD r)
    (fun r ↦ (hsD r).1) (fun r ↦ (hsD r).2)
  let E₀ : ℕ := commonDenomPowL (rs 0)
  let K₀ : ℕ := (rs 0).maxFieldPowL
  let fp₀ : Fin d₀ → ℕ := (rs 0).fieldPowL
  let op₀ : ℕ := (rs 0).outPowL
  constructor
  · intro v
    refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) v
    · have hc : Computable (fun n ↦
          (rs n).tildeNumF α * liftBase J (rs n).scaleL ^ (E₀ - fp₀ α) *
            ∏ r : Fin J, (rs n).scriptD r) :=
        ((htF α).1.mul (hLlift_c.pow (Computable.const _))).mul hcDprod
      obtain ⟨BtF, hBtF⟩ := (htF α).2
      refine ⟨hc.of_eq fun n ↦ ?_, ⟨BtF + (E₀ - fp₀ α) * BL + BDprod, fun n ↦ ?_⟩⟩
      · change (rs n).tildeNumF α * liftBase J (rs n).scaleL ^ (E₀ - fp₀ α) *
            ∏ r : Fin J, (rs n).scriptD r = clearedFieldPoly U n (Fin.castAdd J α)
        rw [clearedFieldPoly, Fin.addCases_left, ← hrs]
        rw [hEL_eq n, hfp n α]
      · rw [clearedFieldPoly, Fin.addCases_left, ← hrs]
        rw [hEL_eq n, hfp n α]
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hBDprod n))
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hBtF n) ?_)
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hLlift_deg n))
    · obtain ⟨hcProd_gt, Bgt, hBgt⟩ := computable_degree_fin_prod
        (g := fun (r : Fin J) n ↦ if j.val < r.val then (rs n).scriptD r else 1)
        (fun r ↦ by
          split_ifs
          · exact (hsD r).1
          · exact Computable.const 1)
        (fun r ↦ by
          split_ifs
          · exact (hsD r).2
          · exact ⟨0, fun _ ↦ by simp⟩)
      have hc : Computable (fun n ↦
          (rs n).numW j * liftBase J (rs n).scaleL ^ (E₀ - K₀) *
            ∏ r : Fin J, if j.val < r.val then (rs n).scriptD r else 1) :=
        ((hnumW j).1.mul (hLlift_c.pow (Computable.const _))).mul hcProd_gt
      obtain ⟨BnW, hBnW⟩ := (hnumW j).2
      refine ⟨hc.of_eq fun n ↦ ?_, ⟨BnW + (E₀ - K₀) * BL + Bgt, fun n ↦ ?_⟩⟩
      · change (rs n).numW j * liftBase J (rs n).scaleL ^ (E₀ - K₀) *
            ∏ r : Fin J, (if j.val < r.val then (rs n).scriptD r else 1) =
          clearedFieldPoly U n (Fin.natAdd d₀ j)
        rw [clearedFieldPoly, Fin.addCases_right, ← hrs]
        rw [hEL_eq n, hK_eq n]
      · rw [clearedFieldPoly, Fin.addCases_right, ← hrs]
        rw [hEL_eq n, hK_eq n]
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hBgt n))
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hBnW n) ?_)
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hLlift_deg n))
  · have hcQ : Computable (fun n ↦ commonDenomPoly (rs n)) :=
      ((hLlift_c.pow (Computable.const E₀)).mul hcDprod).of_eq fun n ↦ by
        rw [commonDenomPoly_def, hEL_eq n]
    have hBQ : ∀ n, (commonDenomPoly (rs n)).totalDegree ≤ E₀ * BL + BDprod := fun n ↦ by
      rw [commonDenomPoly_def, hEL_eq n]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
        ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hLlift_deg n)))
        (hBDprod n))
    let θPoly : MvPolynomial (Fin (d₀ + J)) ℚ := MvPolynomial.X (Fin.castAdd J ⟨0, by omega⟩)
    obtain ⟨hcRsq, BRsq, hBRsq⟩ := computable_degree_fin_sum
      (g := fun (j : Fin J) n ↦
        (MvPolynomial.X (R := ℚ) (Fin.natAdd d₀ j) ^ 4 - (rs n).scriptD j) ^ 2)
      (fun j ↦ ((Computable.const (MvPolynomial.X (R := ℚ) (Fin.natAdd d₀ j) ^ 4)).sub
        (hsD j).1).pow (Computable.const 2))
      (fun j ↦ by
        obtain ⟨BsD, hBsD⟩ := (hsD j).2
        refine ⟨2 * max 4 BsD, fun n ↦ ?_⟩
        refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 ?_)
        rw [sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        rw [← neg_one_smul ℚ]
        exact (MvPolynomial.totalDegree_smul_le (-1 : ℚ) _).trans
          ((hBsD n).trans (le_max_right 4 BsD)))
    have hc1 : Computable (fun n ↦
        (rs n).tildeNumO * liftBase J (rs n).scaleL ^ (E₀ - op₀) *
          ∏ r : Fin J, (rs n).scriptD r) :=
      (htO.1.mul (hLlift_c.pow (Computable.const _))).mul hcDprod
    have hc2 : Computable (fun n ↦
        commonDenomPoly (rs n) * (1 + θPoly ^ 2) * monitorDefectWeightPoly U n ^ 2 *
          ∑ j : Fin J,
            (MvPolynomial.X (R := ℚ) (Fin.natAdd d₀ j) ^ 4 - (rs n).scriptD j) ^ 2) :=
      ((hcQ.mul (Computable.const ((1 : MvPolynomial (Fin (d₀ + J)) ℚ) + θPoly ^ 2))).mul
        (hcW.pow (Computable.const 2))).mul hcRsq
    obtain ⟨BtO, hBtO⟩ := htO.2
    refine ⟨(hc1.sub hc2).of_eq fun n ↦ ?_,
      ⟨max (BtO + (E₀ - op₀) * BL + BDprod) ((E₀ * BL + BDprod) + 2 + 2 * BW + BRsq), fun n ↦ ?_⟩⟩
    · rw [clearedOutputPoly, ← hrs, hEL_eq n, hop n]
    · rw [clearedOutputPoly, ← hrs, hEL_eq n, hop n, sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le_max ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hBDprod n))
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hBtO n) ?_)
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hLlift_deg n))
      · rw [← neg_one_smul ℚ]
        refine (MvPolynomial.totalDegree_smul_le (-1 : ℚ) _).trans ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hBRsq n))
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_
          ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hBW n))))
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hBQ n) ?_)
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))

/-- Both `n ↦ clearedFieldPoly U n` and `n ↦ clearedOutputPoly U n` are computable with degrees
bounded independently of `n` (Section 6). -/
theorem computable_clearedPoly {k S : ℕ} (U : RegMachine k S) :
    (∀ v : Fin (3 + 2 * (k + 3) + monitorNumRads U),
      Computable (fun n ↦ clearedFieldPoly U n v) ∧
      ∃ B : ℕ, ∀ n : ℕ, (clearedFieldPoly U n v).totalDegree ≤ B) ∧
    (Computable (clearedOutputPoly U) ∧
      ∃ B : ℕ, ∀ n : ℕ, (clearedOutputPoly U n).totalDegree ≤ B) := by
  obtain ⟨hfp, hop, _, ⟨hcL, BL, hBL⟩, _, _, _, _, hsD, htF, htO, hnumW⟩ :=
    compileMonitorRadSystem_effective U
  obtain ⟨hcW, BW, hBW⟩ := computable_monitorDefectWeightPoly U
  exact computable_clearedPoly_aux U (compileMonitorRadSystem U) rfl hfp hop hcL ⟨BL, hBL⟩ hsD htF
    htO hnumW hcW ⟨BW, hBW⟩

end ClearDenominators

end Papers.arxiv_2609_22058
