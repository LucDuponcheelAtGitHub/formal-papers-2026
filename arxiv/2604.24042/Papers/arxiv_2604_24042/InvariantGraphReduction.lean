module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "Lobe Dynamics,
   Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat
   Qubit", arXiv:2604.24042 (v1), https://arxiv.org/abs/2604.24042. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_24042.Model
public import Papers.arxiv_2604_24042.VariationalDichotomy

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Invariant-Graph Reduction, Quintic Normal Form, and Post-Threshold Moving Branches

Formalizes Sections 4.2, 4.3, and the reduced-equation diagnostics of Appendix A.1 and B.1 of
Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the
Nonautonomous Kerr-Cat Qubit* (`arXiv:2604.24042v1`) under standard Lean axioms:

1. **Local invariant-graph PDE residual and cubic matching** (`invariantGraphAnsatz`,
   `graphInvarianceResidual`, `graphInvarianceRem`): exact `x^3` / `x^5` decomposition and
   equivalence between `o(x^3)` residual decay and `a₃'(t) + (4 p(t) - κ) a₃(t) = -K`.
2. **Nonautonomous coefficient ODE** (`qCoeff`, `qIntegral`, `a3Forward`): IVP uniqueness,
   closed-form logistic ramp integrating factor, exponential forgetting, asymptotic convergence to
   `-K / (4 pMax - κ)`, and eventual negativity `a₃(t) < 0` for `K > 0`.
3. **Quintic reduced normal form and post-threshold moving branches** (`reducedCoeffMu`,
   `reducedCoeffB`, `reducedQuinticRHS`, `reducedW`, `movingBranch`): `O(x^7)` substitution error
   in `planarKpoField`, sign preservation, the `w = x^(-4)` transform and `x = ±w^(-1/4)` converse,
   exponential forgetting, graph-transient insensitivity, and convergence to `(μ∞ / b∞)^(1/4)`.
4. **Frozen-time algebraic roots** (`reducedFrozenRoot`): zeros of `reducedQuinticRHS`, proof
   that `±reducedFrozenRoot` fail the nonautonomous ODE whenever `(μ / b)' ≠ 0`, and convergence
   to the same limiting amplitude `(μ∞ / b∞)^(1/4)`.

## Source correspondence

- `Kerr_cat_qubit_Arxiv.tex:594-655`: `invariantGraphAnsatz`, `graphInvarianceResidual`,
  `graphInvarianceRem`, `graphInvarianceResidual_eq`, `graphInvarianceResidual_isBigO_pow_five`,
  `coeff_ode_of_graphInvarianceResidual_isLittleO`, `graphInvarianceResidual_isLittleO_iff`.
- `Kerr_cat_qubit_Arxiv.tex:656-788`: `qCoeff`, `qIntegral`, `a3Forward`, `a3Forward_at_T`,
  `hasDerivAt_a3Forward`, `a3Forward_unique`, `logistic_qIntegral`, `exp_neg_logistic_qIntegral`,
  `a3Forward_logistic`, `abs_a3Forward_diff_le`, `tendsto_a3Forward_atTop`,
  `a3Forward_eventually_neg`.
- `Kerr_cat_qubit_Arxiv.tex:789-934`: `reducedCoeffMu`, `reducedCoeffB`, `reducedQuinticRHS`,
  `invariantGraph_planarKpoField_fst_eq`, `invariantGraph_planarKpoField_fst_isBigO_pow_seven`,
  `zero_isReducedSol`, `reducedSol_pos_of_pos`, `reducedSol_neg_of_neg`,
  `hasDerivAt_inv_pow_four`, `hasDerivAt_rpow_neg_quarter_of_w`, `reducedW`, `movingBranch`,
  `reducedW_pos`, `hasDerivAt_reducedW`, `hasDerivAt_pos_movingBranch`,
  `hasDerivAt_neg_movingBranch`, `abs_reducedW_diff_le`, `abs_movingBranch_diff_le`,
  `abs_reducedW_graph_diff_le`, `tendsto_reducedW_atTop`, `tendsto_movingBranch_atTop`.
- `Kerr_cat_qubit_Arxiv.tex:1397-1425`: `reducedFrozenRoot`, `reducedQuinticRHS_reducedFrozenRoot`,
  `not_solution_reducedFrozenRoot`, `tendsto_reducedFrozenRoot_atTop`,
  `tendsto_movingBranch_sub_reducedFrozenRoot_atTop`.
-/

public section

namespace Papers.arxiv_2604_24042

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Private Helpers -/

private lemma isBigO_const_one (c : ℝ) : (fun _ : ℝ ↦ c) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  continuousAt_const.isBigO

private lemma isBigO_id_one : (fun x : ℝ ↦ x) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (continuousAt_id (x := (0 : ℝ))).isBigO

private lemma isBigO_pow_one (n : ℕ) : (fun x : ℝ ↦ x ^ n) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (continuousAt_id.pow n).isBigO

private lemma isBigO_mul_one {f₁ f₂ : ℝ → ℝ} (h₁ : f₁ =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))
    (h₂ : f₂ =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun x ↦ f₁ x * f₂ x) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [mul_one] using h₁.mul h₂

private lemma pow_five_isLittleO_pow_three :
    (fun x : ℝ ↦ x ^ 5) =o[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
  have h2 : (fun x : ℝ ↦ x ^ 2) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isLittleO_one_iff]; simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
  rw [show (fun x : ℝ ↦ x ^ 5) = fun x : ℝ ↦ x ^ 3 * x ^ 2 by funext x; ring]
  simpa only [mul_one] using (isBigO_refl (fun x : ℝ ↦ x ^ 3) (𝓝 0)).mul_isLittleO h2

private lemma continuous_intervalIntegral_right {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    Continuous (fun t ↦ ∫ u in s..t, g u) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ := volume) s t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt).continuousAt

private lemma intervalIntegral_sub_left {g : ℝ → ℝ} (hg : Continuous g) (T τ t : ℝ) :
    ∫ u in τ..t, g u = (∫ u in T..t, g u) - ∫ u in T..τ, g u := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) T τ) (hg.intervalIntegrable (μ := volume) τ t)
  linarith

private lemma continuous_intervalIntegral_left {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    Continuous (fun τ ↦ ∫ u in τ..t, g u) := by
  rw [show (fun τ ↦ ∫ u in τ..t, g u) = fun τ ↦ (∫ u in (0 : ℝ)..t, g u) - ∫ u in 0..τ, g u from
    funext fun τ ↦ intervalIntegral_sub_left hg 0 τ t]
  exact continuous_const.sub (continuous_intervalIntegral_right hg 0)

private noncomputable def linScalarFwd (α f : ℝ → ℝ) (T yT t : ℝ) : ℝ :=
  yT * Real.exp (-∫ u in T..t, α u) + ∫ τ in T..t, f τ * Real.exp (-∫ u in τ..t, α u)

private lemma linScalarFwd_at_T (α f : ℝ → ℝ) (T yT : ℝ) :
    linScalarFwd α f T yT T = yT := by simp [linScalarFwd]

private lemma linScalarFwd_factored {α f : ℝ → ℝ} (hα : Continuous α) (T yT t : ℝ) :
    linScalarFwd α f T yT t =
      Real.exp (-∫ u in T..t, α u) * (yT + ∫ τ in T..t, f τ * Real.exp (∫ u in T..τ, α u)) := by
  have hsub : (fun τ ↦ f τ * Real.exp (-∫ u in τ..t, α u)) =
      fun τ ↦ Real.exp (-∫ u in T..t, α u) * (f τ * Real.exp (∫ u in T..τ, α u)) := funext
    fun τ ↦ by rw [intervalIntegral_sub_left hα T τ t, neg_sub, sub_eq_add_neg, Real.exp_add]; ring
  rw [linScalarFwd, hsub, intervalIntegral.integral_const_mul]; ring

private lemma hasDerivAt_linScalarFwd {α f : ℝ → ℝ} (hα : Continuous α) (hf : Continuous f)
    (T yT t : ℝ) :
    HasDerivAt (linScalarFwd α f T yT) (-α t * linScalarFwd α f T yT t + f t) t := by
  have heq : linScalarFwd α f T yT = fun s ↦
      Real.exp (-∫ u in T..s, α u) * (yT + ∫ τ in T..s, f τ * Real.exp (∫ u in T..τ, α u)) :=
    funext (linScalarFwd_factored hα T yT)
  have hd1 := (intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable (μ := volume) T t)
    (hα.stronglyMeasurableAtFilter volume (𝓝 t)) hα.continuousAt).neg.exp
  have hc : Continuous (fun τ ↦ f τ * Real.exp (∫ u in T..τ, α u)) :=
    hf.mul (Real.continuous_exp.comp (continuous_intervalIntegral_right hα T))
  have hd2 := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) T t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).const_add yT
  rw [heq]; refine (hd1.mul hd2).congr_deriv ?_
  have hexp : Real.exp (-∫ u in T..t, α u) * Real.exp (∫ u in T..t, α u) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  dsimp only; linear_combination f t * hexp

private lemma linScalarFwd_unique_of_ge {α f y : ℝ → ℝ} (hα : Continuous α) (hf : Continuous f)
    {T yT : ℝ} (hyT : y T = yT) (hy : ∀ t ≥ T, HasDerivAt y (-α t * y t + f t) t)
    {t : ℝ} (ht : T ≤ t) : y t = linScalarFwd α f T yT t := by
  let d : ℝ → ℝ := fun s ↦ Real.exp (∫ u in T..s, α u) * (y s - linScalarFwd α f T yT s)
  have hy_cont : ContinuousOn y (Icc T t) := fun s hs ↦ (hy s hs.1).continuousAt.continuousWithinAt
  have hfwd_cont : Continuous (linScalarFwd α f T yT) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_linScalarFwd hα hf T yT s).continuousAt
  have hd_cont : ContinuousOn d (Icc T t) :=
    (Real.continuous_exp.comp (continuous_intervalIntegral_right hα T)).continuousOn.mul
      (hy_cont.sub hfwd_cont.continuousOn)
  have hd_deriv : ∀ s ∈ Ioo T t, HasDerivAt d 0 s := fun s hs ↦ by
    have hd_exp := (intervalIntegral.integral_hasDerivAt_right
      (hα.intervalIntegrable (μ := volume) T s) (hα.stronglyMeasurableAtFilter volume (𝓝 s))
      hα.continuousAt).exp
    refine (hd_exp.mul ((hy s hs.1.le).sub (hasDerivAt_linScalarFwd hα hf T yT s))).congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hd_cont hd_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hdT : d T = 0 := by simp [d, hyT, linScalarFwd_at_T]
  have hdt : d t = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdt).resolve_left (Real.exp_pos _).ne')

private lemma abs_linScalarFwd_diff_le {α f : ℝ → ℝ} (hα : Continuous α)
    {T δ t : ℝ} (ht : T ≤ t) (hbound : ∀ u ∈ Icc T t, δ ≤ α u) (yT₁ yT₂ : ℝ) :
    |linScalarFwd α f T yT₁ t - linScalarFwd α f T yT₂ t| ≤
      |yT₁ - yT₂| * Real.exp (-δ * (t - T)) := by
  have heq : linScalarFwd α f T yT₁ t - linScalarFwd α f T yT₂ t =
      (yT₁ - yT₂) * Real.exp (-∫ u in T..t, α u) := by simp only [linScalarFwd]; ring
  have hint := intervalIntegral.integral_mono_on ht intervalIntegrable_const
    (hα.intervalIntegrable (μ := volume) T t) hbound
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - T)] at hint
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)

private lemma abs_linScalarFwd_forcing_diff_le {α f₁ f₂ : ℝ → ℝ} (hα : Continuous α)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) {T δ δf M t : ℝ} (hδ : 0 < δ) (hδf : 0 < δf)
    (hM : 0 ≤ M) (ht : T ≤ t) (hα_lo : ∀ u ∈ Icc T t, δ ≤ α u)
    (hf_diff : ∀ τ ∈ Icc T t, |f₁ τ - f₂ τ| ≤ M * Real.exp (-δf * (τ - T))) (yT : ℝ) :
    |linScalarFwd α f₁ T yT t - linScalarFwd α f₂ T yT t| ≤
      (2 * M / min δ δf) * Real.exp (-(min δ δf / 2) * (t - T)) := by
  let r : ℝ := min δ δf / 2
  have hr_pos : 0 < r := half_pos (lt_min hδ hδf)
  have hr_le_δ : r ≤ δ := (half_le_self (lt_min hδ hδf).le).trans (min_le_left _ _)
  have h2r_le_δf : 2 * r ≤ δf := by dsimp [r]; linarith [min_le_right δ δf]
  let E : ℝ → ℝ := fun τ ↦ Real.exp (-∫ u in τ..t, α u)
  have hcE : Continuous E := Real.continuous_exp.comp (continuous_intervalIntegral_left hα t).neg
  have hdiff : linScalarFwd α f₁ T yT t - linScalarFwd α f₂ T yT t =
      ∫ τ in T..t, (f₁ τ - f₂ τ) * E τ := by
    rw [linScalarFwd, linScalarFwd, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (f := fun τ ↦ f₁ τ * E τ) (g := fun τ ↦ f₂ τ * E τ)
        ((hf₁.mul hcE).intervalIntegrable (μ := volume) T t)
        ((hf₂.mul hcE).intervalIntegrable (μ := volume) T t)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have hnorm : |linScalarFwd α f₁ T yT t - linScalarFwd α f₂ T yT t| ≤
      ∫ τ in T..t, |(f₁ τ - f₂ τ) * E τ| := by
    rw [hdiff]; simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm ht (f := fun τ ↦ (f₁ τ - f₂ τ) * E τ)
  have hc_rhs : Continuous (fun τ ↦ M * Real.exp (-r * (t - T)) * Real.exp (-r * (τ - T))) :=
    (Real.continuous_exp.comp ((continuous_id.sub continuous_const).const_mul (-r))).const_mul _
  have hmono : ∫ τ in T..t, |(f₁ τ - f₂ τ) * E τ| ≤
      ∫ τ in T..t, M * Real.exp (-r * (t - T)) * Real.exp (-r * (τ - T)) := by
    refine intervalIntegral.integral_mono_on ht
      (((hf₁.sub hf₂).mul hcE).abs.intervalIntegrable (μ := volume) T t)
      (hc_rhs.intervalIntegrable (μ := volume) T t) fun τ hτ ↦ ?_
    have hm := intervalIntegral.integral_mono_on hτ.2 intervalIntegrable_const
      (hα.intervalIntegrable (μ := volume) τ t) fun u hu ↦ hα_lo u ⟨hτ.1.trans hu.1, hu.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - τ)] at hm
    have hα_int : r * (t - τ) ≤ ∫ u in τ..t, α u := by nlinarith [sub_nonneg.mpr hτ.2]
    have hf_le : |f₁ τ - f₂ τ| ≤ M * Real.exp (-(2 * r) * (τ - T)) := (hf_diff τ hτ).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hτ.1])) hM)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |f₁ τ - f₂ τ| * E τ
        ≤ (M * Real.exp (-(2 * r) * (τ - T))) * Real.exp (-r * (t - τ)) :=
          mul_le_mul hf_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = M * Real.exp (-r * (t - T)) * Real.exp (-r * (τ - T)) := by
          rw [mul_assoc M, ← Real.exp_add, mul_assoc M, ← Real.exp_add]; congr 2; ring
  have hG : ∀ τ ∈ uIcc T t,
      HasDerivAt (fun s ↦ -(1 / r) * Real.exp (-r * (s - T))) (Real.exp (-r * (τ - T))) τ :=
    fun τ _ ↦ (((((hasDerivAt_id' τ).sub_const T).const_mul (-r)).exp).const_mul
      (-(1 / r))).congr_deriv (by field_simp [hr_pos.ne'])
  have hiG : IntervalIntegrable (fun τ ↦ Real.exp (-r * (τ - T))) volume T t :=
    (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).const_mul (-r))).intervalIntegrable (μ := volume) T t
  have hcomp : ∫ τ in T..t, M * Real.exp (-r * (t - T)) * Real.exp (-r * (τ - T)) =
      (M * Real.exp (-r * (t - T))) * ((1 - Real.exp (-r * (t - T))) / r) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hG hiG,
      sub_self, mul_zero, Real.exp_zero]; field_simp [hr_pos.ne']; ring
  have h1_le : (1 - Real.exp (-r * (t - T))) / r ≤ 1 / r :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-r * (t - T))]) hr_pos.le
  calc |linScalarFwd α f₁ T yT t - linScalarFwd α f₂ T yT t|
      ≤ M * Real.exp (-r * (t - T)) * ((1 - Real.exp (-r * (t - T))) / r) :=
        hnorm.trans (hmono.trans_eq hcomp)
    _ ≤ M * Real.exp (-r * (t - T)) * (1 / r) := mul_le_mul_of_nonneg_left h1_le (by positivity)
    _ = (2 * M / min δ δf) * Real.exp (-(min δ δf / 2) * (t - T)) := by
        dsimp [r]; field_simp [hr_pos.ne']

private lemma tendsto_exp_neg_integral_atTop {α : ℝ → ℝ} {αLim : ℝ} (hα : Continuous α)
    (hlim : Tendsto α atTop (𝓝 αLim)) (hαLim : 0 < αLim) (T₀ : ℝ) :
    Tendsto (fun t ↦ Real.exp (-∫ u in T₀..t, α u)) atTop (𝓝 0) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim.eventually (Ici_mem_nhds (half_lt_self hαLim)))
  let T₂ : ℝ := max T₀ T₁; let C : ℝ := ∫ u in T₀..T₂, α u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun t ↦ Real.exp (-C) * Real.exp (-(αLim / 2) * (t - T₂))) ?_
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
  · have hlin : Tendsto (fun t : ℝ ↦ -(αLim / 2) * (t - T₂)) atTop atBot :=
      ((tendsto_atTop_add_const_right atTop (-T₂) tendsto_id).congr
        (fun t ↦ by simp [sub_eq_add_neg])).const_mul_atTop_of_neg (by linarith)
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (Real.exp (-C))
  · filter_upwards [eventually_ge_atTop T₂] with t ht
    have hsplit : ∫ u in T₀..t, α u = C + ∫ u in T₂..t, α u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hα.intervalIntegrable (μ := volume) T₀ T₂)
        (hα.intervalIntegrable (μ := volume) T₂ t)).symm
    have hlow := intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (hα.intervalIntegrable (μ := volume) T₂ t) fun u hu ↦ hT₁ u ((le_max_right T₀ T₁).trans hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - T₂)] at hlow
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

private lemma integral_coeff_exp_neg_integral {α : ℝ → ℝ} (hα : Continuous α) (S t : ℝ) :
    ∫ τ in S..t, α τ * Real.exp (-∫ u in τ..t, α u) = 1 - Real.exp (-∫ u in S..t, α u) := by
  rw [show (fun τ ↦ α τ * Real.exp (-∫ u in τ..t, α u)) =
      fun τ ↦ Real.exp (-∫ u in S..t, α u) * (α τ * Real.exp (∫ u in S..τ, α u)) from
    funext fun τ ↦ by
      rw [intervalIntegral_sub_left hα S τ t, neg_sub, sub_eq_add_neg, Real.exp_add]; ring,
    intervalIntegral.integral_const_mul]
  have hd : ∀ τ ∈ uIcc S t, HasDerivAt (fun s ↦ Real.exp (∫ u in S..s, α u))
      (α τ * Real.exp (∫ u in S..τ, α u)) τ := fun τ _ ↦
    ((intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable (μ := volume) S τ)
      (hα.stronglyMeasurableAtFilter volume (𝓝 τ)) hα.continuousAt).exp).congr_deriv (by ring)
  have hi := (hα.mul (Real.continuous_exp.comp
    (continuous_intervalIntegral_right hα S))).intervalIntegrable (μ := volume) S t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, intervalIntegral.integral_same,
    Real.exp_zero, mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma tendsto_linScalarFwd_atTop {α f : ℝ → ℝ} {αLim fLim : ℝ} (hα : Continuous α)
    (hf : Continuous f) (hα_lim : Tendsto α atTop (𝓝 αLim)) (hαLim : 0 < αLim)
    (hf_lim : Tendsto f atTop (𝓝 fLim)) (T yT : ℝ) :
    Tendsto (linScalarFwd α f T yT) atTop (𝓝 (fLim / αLim)) := by
  let L : ℝ := fLim / αLim; let g : ℝ → ℝ := fun τ ↦ f τ - L * α τ
  have hg_cont : Continuous g := hf.sub (hα.const_mul L)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h0 : fLim - L * αLim = 0 := by dsimp [L]; field_simp [hαLim.ne']; ring
    simpa only [h0] using hf_lim.sub (hα_lim.const_mul L)
  have hg_int_lim :
      Tendsto (fun t ↦ ∫ τ in T..t, g τ * Real.exp (-∫ u in τ..t, α u)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨Tα, hTα⟩ := eventually_atTop.mp (hα_lim.eventually (Ici_mem_nhds (half_lt_self hαLim)))
    obtain ⟨Tg, hTg⟩ := eventually_atTop.mp
      (hg_lim.eventually (Metric.ball_mem_nhds 0 (show 0 < ε * αLim / 4 by positivity)))
    let T₁ : ℝ := max T (max Tα Tg)
    let Chead : ℝ := |∫ τ in T..T₁, g τ * Real.exp (-∫ u in τ..T₁, α u)|
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (((by simpa only [zero_mul] using
      (tendsto_exp_neg_integral_atTop hα hα_lim hαLim T₁).mul_const Chead) :
        Tendsto (fun t ↦ Real.exp (-∫ u in T₁..t, α u) * Chead) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (half_pos hε)))
    refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have ht_T₁ : T₁ ≤ t := (le_max_left T₁ T₂).trans ht
    let E : ℝ → ℝ → ℝ := fun s τ ↦ Real.exp (-∫ u in τ..s, α u)
    have hcE : ∀ s, Continuous (E s) := fun s ↦
      Real.continuous_exp.comp (continuous_intervalIntegral_left hα s).neg
    have hsplit : ∫ τ in T..t, g τ * E t τ =
        (∫ τ in T..T₁, g τ * E t τ) + ∫ τ in T₁..t, g τ * E t τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mul (hcE t)).intervalIntegrable (μ := volume) T T₁)
        ((hg_cont.mul (hcE t)).intervalIntegrable (μ := volume) T₁ t)).symm
    have hhead_abs : |∫ τ in T..T₁, g τ * E t τ| < ε / 2 := by
      rw [show ∫ τ in T..T₁, g τ * E t τ = E t T₁ * ∫ τ in T..T₁, g τ * E T₁ τ by
        rw [show (fun τ ↦ g τ * E t τ) = fun τ ↦ E t T₁ * (g τ * E T₁ τ) from funext fun τ ↦ by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hα.intervalIntegrable (μ := volume) τ T₁) (hα.intervalIntegrable (μ := volume) T₁ t)
          dsimp [E]; rw [← hadd, neg_add, Real.exp_add]; ring, intervalIntegral.integral_const_mul],
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact hT₂ t ((le_max_right T₁ T₂).trans ht)
    have htail_bound : |∫ τ in T₁..t, g τ * E t τ| ≤ ε / 2 := by
      have hnorm : |∫ τ in T₁..t, g τ * E t τ| ≤ ∫ τ in T₁..t, |g τ * E t τ| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm ht_T₁ (f := fun τ ↦ g τ * E t τ)
      have hmono1 : ∫ τ in T₁..t, |g τ * E t τ| ≤ (ε * αLim / 4) * ∫ τ in T₁..t, E t τ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht_T₁
          ((hg_cont.mul (hcE t)).abs.intervalIntegrable (μ := volume) T₁ t)
          (((hcE t).const_mul _).intervalIntegrable (μ := volume) T₁ t) fun τ hτ ↦ ?_
        have hg_abs : |g τ| ≤ ε * αLim / 4 := by
          simpa [Real.dist_eq] using (mem_ball_zero_iff.mp
            (hTg τ (((le_max_right Tα Tg).trans (le_max_right T _)).trans hτ.1))).le
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right hg_abs (Real.exp_pos _).le
      have hint_exp : ∫ τ in T₁..t, E t τ ≤ 2 / αLim := by
        have hmono2 : ∫ τ in T₁..t, (αLim / 2) * E t τ ≤ ∫ τ in T₁..t, α τ * E t τ :=
          intervalIntegral.integral_mono_on ht_T₁
            (((hcE t).const_mul _).intervalIntegrable (μ := volume) T₁ t)
            ((hα.mul (hcE t)).intervalIntegrable (μ := volume) T₁ t) fun τ hτ ↦
              mul_le_mul_of_nonneg_right (hTα τ (((le_max_left Tα Tg).trans
                (le_max_right T _)).trans hτ.1)) (Real.exp_pos _).le
        rw [intervalIntegral.integral_const_mul, integral_coeff_exp_neg_integral hα T₁ t] at hmono2
        have hle1 : (αLim / 2) * ∫ τ in T₁..t, E t τ ≤ 1 :=
          hmono2.trans (by linarith [Real.exp_pos (-∫ u in T₁..t, α u)])
        rw [le_div_iff₀ hαLim]; linarith
      calc |∫ τ in T₁..t, g τ * E t τ|
          ≤ (ε * αLim / 4) * ∫ τ in T₁..t, E t τ := hnorm.trans hmono1
        _ ≤ (ε * αLim / 4) * (2 / αLim) := mul_le_mul_of_nonneg_left hint_exp (by positivity)
        _ = ε / 2 := by field_simp [hαLim.ne']; ring
    rw [Real.dist_eq, sub_zero, hsplit]; exact (abs_add_le _ _).trans_lt (by linarith)
  have hcomb : (fun t ↦ linScalarFwd α f T yT t - L) = fun t ↦
      (yT - L) * Real.exp (-∫ u in T..t, α u) +
        ∫ τ in T..t, g τ * Real.exp (-∫ u in τ..t, α u) := funext fun t ↦ by
    have hc_exp : Continuous (fun τ ↦ Real.exp (-∫ u in τ..t, α u)) :=
      Real.continuous_exp.comp (continuous_intervalIntegral_left hα t).neg
    have hsub : ∫ τ in T..t, g τ * Real.exp (-∫ u in τ..t, α u) =
        (∫ τ in T..t, f τ * Real.exp (-∫ u in τ..t, α u)) -
          L * ∫ τ in T..t, α τ * Real.exp (-∫ u in τ..t, α u) := by
      rw [show (fun τ ↦ g τ * Real.exp (-∫ u in τ..t, α u)) =
          fun τ ↦ f τ * Real.exp (-∫ u in τ..t, α u) -
            L * (α τ * Real.exp (-∫ u in τ..t, α u)) from funext fun τ ↦ by dsimp [g]; ring,
        intervalIntegral.integral_sub (f := fun τ ↦ f τ * Real.exp (-∫ u in τ..t, α u))
          (g := fun τ ↦ L * (α τ * Real.exp (-∫ u in τ..t, α u)))
          ((hf.mul hc_exp).intervalIntegrable (μ := volume) T t)
          (((hα.mul hc_exp).const_mul L).intervalIntegrable (μ := volume) T t),
        intervalIntegral.integral_const_mul]
    rw [linScalarFwd, hsub, integral_coeff_exp_neg_integral hα T t]; ring
  have hdiff_lim : Tendsto (fun t ↦ linScalarFwd α f T yT t - L) atTop (𝓝 0) := by
    rw [hcomb]; simpa only [mul_zero, add_zero] using
      ((tendsto_exp_neg_integral_atTop hα hα_lim hαLim T).const_mul (yT - L)).add hg_int_lim
  simpa using hdiff_lim.add_const L

/-! ### 1. Local Invariant-Graph PDE Residual and Cubic Matching -/

section InvariantGraphPDE

/-- Odd cubic local invariant-graph ansatz `h(t, x) = a₃(t) x^3 + x^5 R(t, x)`. -/
noncomputable def invariantGraphAnsatz (a₃ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  a₃ t * x ^ 3 + x ^ 5 * R t x

/-- Defining function equation for `invariantGraphAnsatz`. -/
theorem invariantGraphAnsatz_def (a₃ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (t : ℝ) :
    invariantGraphAnsatz a₃ R t = fun x ↦ a₃ t * x ^ 3 + x ^ 5 * R t x := by
  unfold invariantGraphAnsatz; rfl

/-- Applied evaluation formula for `invariantGraphAnsatz`. -/
@[simp]
theorem invariantGraphAnsatz_apply (a₃ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (t x : ℝ) :
    invariantGraphAnsatz a₃ R t x = a₃ t * x ^ 3 + x ^ 5 * R t x := by
  unfold invariantGraphAnsatz; rfl

/-- When `R(t, ·)` is even in `x`, `invariantGraphAnsatz` is odd in `x`. -/
theorem invariantGraphAnsatz_neg_x {a₃ : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {t x : ℝ}
    (hR : R t (-x) = R t x) :
    invariantGraphAnsatz a₃ R t (-x) = -invariantGraphAnsatz a₃ R t x := by
  rw [invariantGraphAnsatz_apply, invariantGraphAnsatz_apply, hR]; ring

/-- Time derivative of `invariantGraphAnsatz` at fixed `x`. -/
theorem hasDerivAt_invariantGraphAnsatz_t {a₃ : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {t x da₃ dR : ℝ}
    (ha₃ : HasDerivAt a₃ da₃ t) (hR : HasDerivAt (fun s ↦ R s x) dR t) :
    HasDerivAt (fun s ↦ invariantGraphAnsatz a₃ R s x) (da₃ * x ^ 3 + x ^ 5 * dR) t := by
  rw [show (fun s ↦ invariantGraphAnsatz a₃ R s x) = fun s ↦ a₃ s * x ^ 3 + x ^ 5 * R s x from
    funext fun s ↦ invariantGraphAnsatz_apply a₃ R s x]
  exact (ha₃.mul_const (x ^ 3)).add (hR.const_mul (x ^ 5))

/-- Spatial derivative of `invariantGraphAnsatz` at fixed `t`. -/
theorem hasDerivAt_invariantGraphAnsatz_x {a₃ : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {t x dR : ℝ}
    (hR : HasDerivAt (fun ξ ↦ R t ξ) dR x) :
    HasDerivAt (invariantGraphAnsatz a₃ R t)
      (3 * a₃ t * x ^ 2 + 5 * x ^ 4 * R t x + x ^ 5 * dR) x := by
  rw [invariantGraphAnsatz_def]
  exact (((hasDerivAt_pow 3 x).const_mul (a₃ t)).add
    ((hasDerivAt_pow 5 x).mul hR)).congr_deriv (by ring)

/-- Nonautonomous graph-invariance PDE residual `ẏ - (∂h/∂t + (∂h/∂x) ẋ)` along
`y = a₃(t) x^3 + x^5 R(t, x)` for the resonant field `planarKpoField κ 0 K (p t)`. -/
noncomputable def graphInvarianceResidual
    (κ K : ℝ) (p a₃ : ℝ → ℝ) (R dtR dxR : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  let y := a₃ t * x ^ 3 + x ^ 5 * R t x; let vf := planarKpoField κ 0 K (p t) (x, y)
  vf.2 - (deriv a₃ t * x ^ 3 + x ^ 5 * dtR t x +
    (3 * a₃ t * x ^ 2 + 5 * x ^ 4 * R t x + x ^ 5 * dxR t x) * vf.1)

/-- Defining function equation for `graphInvarianceResidual`. -/
theorem graphInvarianceResidual_def
    (κ K : ℝ) (p a₃ : ℝ → ℝ) (R dtR dxR : ℝ → ℝ → ℝ) (t : ℝ) :
    graphInvarianceResidual κ K p a₃ R dtR dxR t = fun x ↦
      let y := a₃ t * x ^ 3 + x ^ 5 * R t x; let vf := planarKpoField κ 0 K (p t) (x, y)
      vf.2 - (deriv a₃ t * x ^ 3 + x ^ 5 * dtR t x +
        (3 * a₃ t * x ^ 2 + 5 * x ^ 4 * R t x + x ^ 5 * dxR t x) * vf.1) := by
  unfold graphInvarianceResidual; rfl

/-- Applied evaluation formula for `graphInvarianceResidual`. -/
theorem graphInvarianceResidual_apply
    (κ K : ℝ) (p a₃ : ℝ → ℝ) (R dtR dxR : ℝ → ℝ → ℝ) (t x : ℝ) :
    graphInvarianceResidual κ K p a₃ R dtR dxR t x =
      let y := a₃ t * x ^ 3 + x ^ 5 * R t x; let vf := planarKpoField κ 0 K (p t) (x, y)
      vf.2 - (deriv a₃ t * x ^ 3 + x ^ 5 * dtR t x +
        (3 * a₃ t * x ^ 2 + 5 * x ^ 4 * R t x + x ^ 5 * dxR t x) * vf.1) := by
  unfold graphInvarianceResidual; rfl

/-- Explicit `x^5`-normalized remainder factor `rem(t, x)` in `graphInvarianceResidual`. -/
noncomputable def graphInvarianceRem
    (κ K : ℝ) (p a₃ : ℝ → ℝ) (R dtR dxR : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  let y := a₃ t * x ^ 3 + x ^ 5 * R t x
  let q := a₃ t + x ^ 2 * R t x; let dR := 5 * R t x + x * dxR t x;
  -(p t + κ / 2) * R t x - K * x ^ 2 * q ^ 2 - dtR t x -
    3 * a₃ t * K * q * (x ^ 2 + y ^ 2) -
    dR * ((p t - κ / 2) + K * x ^ 2 * q * (x ^ 2 + y ^ 2))

/-- Defining function equation for `graphInvarianceRem`. -/
theorem graphInvarianceRem_def
    (κ K : ℝ) (p a₃ : ℝ → ℝ) (R dtR dxR : ℝ → ℝ → ℝ) (t : ℝ) :
    graphInvarianceRem κ K p a₃ R dtR dxR t = fun x ↦
      let y := a₃ t * x ^ 3 + x ^ 5 * R t x
      let q := a₃ t + x ^ 2 * R t x; let dR := 5 * R t x + x * dxR t x;
      -(p t + κ / 2) * R t x - K * x ^ 2 * q ^ 2 - dtR t x -
        3 * a₃ t * K * q * (x ^ 2 + y ^ 2) -
        dR * ((p t - κ / 2) + K * x ^ 2 * q * (x ^ 2 + y ^ 2)) := by
  unfold graphInvarianceRem; rfl

/-- Applied evaluation formula for `graphInvarianceRem`. -/
theorem graphInvarianceRem_apply
    (κ K : ℝ) (p a₃ : ℝ → ℝ) (R dtR dxR : ℝ → ℝ → ℝ) (t x : ℝ) :
    graphInvarianceRem κ K p a₃ R dtR dxR t x =
      let y := a₃ t * x ^ 3 + x ^ 5 * R t x
      let q := a₃ t + x ^ 2 * R t x; let dR := 5 * R t x + x * dxR t x;
      -(p t + κ / 2) * R t x - K * x ^ 2 * q ^ 2 - dtR t x -
        3 * a₃ t * K * q * (x ^ 2 + y ^ 2) -
        dR * ((p t - κ / 2) + K * x ^ 2 * q * (x ^ 2 + y ^ 2)) := by
  unfold graphInvarianceRem; rfl

/-- Exact algebraic decomposition of `graphInvarianceResidual` into the cubic matching
coefficient and an explicit `x^5`-divisible remainder. -/
theorem graphInvarianceResidual_eq
    (κ K : ℝ) (p a₃ : ℝ → ℝ) (R dtR dxR : ℝ → ℝ → ℝ) (t x : ℝ) :
    graphInvarianceResidual κ K p a₃ R dtR dxR t x =
      -(deriv a₃ t + (4 * p t - κ) * a₃ t + K) * x ^ 3 +
        x ^ 5 * graphInvarianceRem κ K p a₃ R dtR dxR t x := by
  rw [graphInvarianceResidual_apply, graphInvarianceRem_apply]
  dsimp only; rw [planarKpoField_apply]; dsimp only; ring

/-- Along any planar trajectory `(x, y)` on `y(s) = invariantGraphAnsatz a₃ R s (x s)`,
the graph-invariance PDE residual vanishes. -/
theorem graphInvarianceResidual_eq_zero_along_sol {κ K : ℝ} {p a₃ x y : ℝ → ℝ}
    {R dtR dxR : ℝ → ℝ → ℝ} {t : ℝ}
    (hxy : HasDerivAt (fun s ↦ (x s, y s)) (planarKpoField κ 0 K (p t) (x t, y t)) t)
    (hy : ∀ s, y s = invariantGraphAnsatz a₃ R s (x s))
    (hchain : HasDerivAt (fun s ↦ invariantGraphAnsatz a₃ R s (x s))
      (deriv a₃ t * x t ^ 3 + x t ^ 5 * dtR t (x t) +
        (3 * a₃ t * x t ^ 2 + 5 * x t ^ 4 * R t (x t) + x t ^ 5 * dxR t (x t)) *
          (planarKpoField κ 0 K (p t) (x t, y t)).1) t) :
    graphInvarianceResidual κ K p a₃ R dtR dxR t (x t) = 0 := by
  have hy_deriv : HasDerivAt y (planarKpoField κ 0 K (p t) (x t, y t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxy
  have hchain' : HasDerivAt y
      (deriv a₃ t * x t ^ 3 + x t ^ 5 * dtR t (x t) +
        (3 * a₃ t * x t ^ 2 + 5 * x t ^ 4 * R t (x t) + x t ^ 5 * dxR t (x t)) *
          (planarKpoField κ 0 K (p t) (x t, y t)).1) t := by simpa only [funext hy] using hchain
  rw [graphInvarianceResidual_apply, show a₃ t * x t ^ 3 + x t ^ 5 * R t (x t) = y t by
    simpa [invariantGraphAnsatz_apply] using (hy t).symm]
  exact sub_eq_zero.mpr (hy_deriv.unique hchain')

/-- Local boundedness (`=O[𝓝 0] 1`) of `R`, `dtR`, `dxR` implies `graphInvarianceRem` is `O(1)`. -/
theorem graphInvarianceRem_isBigO_one {κ K : ℝ} {p a₃ : ℝ → ℝ} {R dtR dxR : ℝ → ℝ → ℝ} {t : ℝ}
    (hR : R t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) (hdtR : dtR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hdxR : dxR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) :
    graphInvarianceRem κ K p a₃ R dtR dxR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hy := (isBigO_mul_one (isBigO_const_one (a₃ t)) (isBigO_pow_one 3)).add
    (isBigO_mul_one (isBigO_pow_one 5) hR)
  have hq := (isBigO_const_one (a₃ t)).add (isBigO_mul_one (isBigO_pow_one 2) hR)
  have hr2 : (fun x : ℝ ↦ x ^ 2 + (a₃ t * x ^ 3 + x ^ 5 * R t x) ^ 2) =O[𝓝 0]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_pow_one 2).add (by simpa only [pow_two] using isBigO_mul_one hy hy)
  have hdR := (isBigO_mul_one (isBigO_const_one 5) hR).add (isBigO_mul_one isBigO_id_one hdxR)
  have hKqx := isBigO_mul_one (isBigO_mul_one (isBigO_mul_one (isBigO_const_one K)
    (isBigO_pow_one 2)) hq) hr2
  have ht2 : (fun x : ℝ ↦ K * x ^ 2 * (a₃ t + x ^ 2 * R t x) ^ 2) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
    simpa only [pow_two] using
      isBigO_mul_one (isBigO_mul_one (isBigO_const_one K) (isBigO_pow_one 2)) (isBigO_mul_one hq hq)
  rw [graphInvarianceRem_def]
  exact ((((isBigO_mul_one (isBigO_const_one (-(p t + κ / 2))) hR).sub ht2).sub hdtR).sub
    (isBigO_mul_one (isBigO_mul_one (isBigO_const_one (3 * a₃ t * K)) hq) hr2)).sub
    (isBigO_mul_one hdR ((isBigO_const_one (p t - κ / 2)).add hKqx))

/-- Matching `a₃'(t) + (4 p(t) - κ) a₃(t) = -K` yields `O(x^5)` PDE residual as `x → 0`. -/
theorem graphInvarianceResidual_isBigO_pow_five {κ K : ℝ} {p a₃ : ℝ → ℝ}
    {R dtR dxR : ℝ → ℝ → ℝ} {t : ℝ} (hode : deriv a₃ t + (4 * p t - κ) * a₃ t = -K)
    (hR : R t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) (hdtR : dtR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hdxR : dxR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) :
    graphInvarianceResidual κ K p a₃ R dtR dxR t =O[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
  rw [show graphInvarianceResidual κ K p a₃ R dtR dxR t =
      fun x ↦ x ^ 5 * graphInvarianceRem κ K p a₃ R dtR dxR t x from
    funext fun x ↦ by rw [graphInvarianceResidual_eq, hode]; ring]
  simpa only [mul_one] using (isBigO_refl (fun x : ℝ ↦ x ^ 5) (𝓝 0)).mul
    (graphInvarianceRem_isBigO_one (κ := κ) (K := K) (p := p) (a₃ := a₃) hR hdtR hdxR)

/-- Matching the `x^3` coefficient implies `graphInvarianceResidual` is `o(x^3)` as `x → 0`. -/
theorem graphInvarianceResidual_isLittleO_pow_three {κ K : ℝ} {p a₃ : ℝ → ℝ}
    {R dtR dxR : ℝ → ℝ → ℝ} {t : ℝ} (hode : deriv a₃ t + (4 * p t - κ) * a₃ t = -K)
    (hR : R t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) (hdtR : dtR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hdxR : dxR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) :
    graphInvarianceResidual κ K p a₃ R dtR dxR t =o[𝓝 0] (fun x : ℝ ↦ x ^ 3) :=
  (graphInvarianceResidual_isBigO_pow_five hode hR hdtR hdxR).trans_isLittleO
    pow_five_isLittleO_pow_three

/-- Conversely, `o(x^3)` PDE residual decay forces `a₃'(t) + (4 p(t) - κ) a₃(t) = -K`. -/
theorem coeff_ode_of_graphInvarianceResidual_isLittleO {κ K : ℝ} {p a₃ : ℝ → ℝ}
    {R dtR dxR : ℝ → ℝ → ℝ} {t : ℝ} (hR : R t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hdtR : dtR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) (hdxR : dxR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hres : graphInvarianceResidual κ K p a₃ R dtR dxR t =o[𝓝 0] (fun x : ℝ ↦ x ^ 3)) :
    deriv a₃ t + (4 * p t - κ) * a₃ t = -K := by
  let c : ℝ := -(deriv a₃ t + (4 * p t - κ) * a₃ t + K)
  have hrem_O : (fun x : ℝ ↦ x ^ 5 * graphInvarianceRem κ K p a₃ R dtR dxR t x) =O[𝓝 0]
      (fun x : ℝ ↦ x ^ 5) := by
    simpa only [mul_one] using (isBigO_refl (fun x : ℝ ↦ x ^ 5) (𝓝 0)).mul
      (graphInvarianceRem_isBigO_one (κ := κ) (K := K) (p := p) (a₃ := a₃) hR hdtR hdxR)
  have hc_o : (fun x : ℝ ↦ c * x ^ 3) =o[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
    rw [show (fun x : ℝ ↦ c * x ^ 3) = fun x ↦
        graphInvarianceResidual κ K p a₃ R dtR dxR t x -
          x ^ 5 * graphInvarianceRem κ K p a₃ R dtR dxR t x from
      funext fun x ↦ by rw [graphInvarianceResidual_eq]; dsimp [c]; ring]
    exact hres.sub (hrem_O.trans_isLittleO pow_five_isLittleO_pow_three)
  have hc0 : c = 0 := by
    by_contra hne
    obtain ⟨δ, hδ, hx⟩ := Metric.eventually_nhds_iff.mp
      (hc_o.bound (show (0 : ℝ) < |c| / 2 by positivity))
    have hle := hx (show dist (δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (half_pos hδ)] at hle
    nlinarith [abs_pos.mpr hne, pow_pos (half_pos hδ) 3]
  dsimp [c] at hc0; linarith

/-- Equivalence between `o(x^3)` PDE residual decay and `a₃'(t) + (4 p(t) - κ) a₃(t) = -K`. -/
theorem graphInvarianceResidual_isLittleO_iff {κ K : ℝ} {p a₃ : ℝ → ℝ}
    {R dtR dxR : ℝ → ℝ → ℝ} {t : ℝ} (hR : R t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hdtR : dtR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) (hdxR : dxR t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) :
    graphInvarianceResidual κ K p a₃ R dtR dxR t =o[𝓝 0] (fun x : ℝ ↦ x ^ 3) ↔
      deriv a₃ t + (4 * p t - κ) * a₃ t = -K :=
  ⟨coeff_ode_of_graphInvarianceResidual_isLittleO hR hdtR hdxR,
    fun hode ↦ graphInvarianceResidual_isLittleO_pow_three hode hR hdtR hdxR⟩

/-- Convenience `ContinuousAt` form of `graphInvarianceResidual_isLittleO_iff`. -/
theorem graphInvarianceResidual_isLittleO_iff_of_continuousAt {κ K : ℝ} {p a₃ : ℝ → ℝ}
    {R dtR dxR : ℝ → ℝ → ℝ} {t : ℝ} (hR : ContinuousAt (R t) 0) (hdtR : ContinuousAt (dtR t) 0)
    (hdxR : ContinuousAt (dxR t) 0) :
    graphInvarianceResidual κ K p a₃ R dtR dxR t =o[𝓝 0] (fun x : ℝ ↦ x ^ 3) ↔
      deriv a₃ t + (4 * p t - κ) * a₃ t = -K :=
  graphInvarianceResidual_isLittleO_iff hR.isBigO hdtR.isBigO hdxR.isBigO

end InvariantGraphPDE

/-! ### 2. Nonautonomous Coefficient ODE for `a₃(t)` -/

section CubicCoefficientODE

/-- Coefficient `q(t) = 4 p(t) - κ` in the nonautonomous cubic-graph ODE `a₃' + q a₃ = -K`. -/
noncomputable def qCoeff (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ := 4 * p t - κ

/-- Defining function equation for `qCoeff`. -/
theorem qCoeff_def (κ : ℝ) (p : ℝ → ℝ) : qCoeff κ p = fun t ↦ 4 * p t - κ := by unfold qCoeff; rfl

/-- Applied evaluation formula for `qCoeff`. -/
@[simp]
theorem qCoeff_apply (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) : qCoeff κ p t = 4 * p t - κ := by
  unfold qCoeff; rfl

/-- Continuity of `qCoeff κ p` whenever `p` is continuous. -/
theorem continuous_qCoeff {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) : Continuous (qCoeff κ p) := by
  rw [qCoeff_def]; exact (hp.const_mul 4).sub continuous_const

/-- Cumulative exponent `Q(t, s) = ∫ u in s..t, (4 p(u) - κ) du`. -/
noncomputable def qIntegral (κ : ℝ) (p : ℝ → ℝ) (t s : ℝ) : ℝ := ∫ u in s..t, qCoeff κ p u

/-- Defining function equation for `qIntegral`. -/
theorem qIntegral_def (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    qIntegral κ p t = fun s ↦ ∫ u in s..t, qCoeff κ p u := by unfold qIntegral; rfl

/-- Applied evaluation formula for `qIntegral`. -/
theorem qIntegral_apply (κ : ℝ) (p : ℝ → ℝ) (t s : ℝ) :
    qIntegral κ p t s = ∫ u in s..t, qCoeff κ p u := by unfold qIntegral; rfl

/-- Diagonal vanishing `Q(t, t) = 0`. -/
@[simp]
theorem qIntegral_self (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) : qIntegral κ p t t = 0 := by
  rw [qIntegral_apply, intervalIntegral.integral_same]

/-- Antisymmetry `Q(s, t) = -Q(t, s)`. -/
theorem qIntegral_symm (κ : ℝ) (p : ℝ → ℝ) (s t : ℝ) :
    qIntegral κ p s t = -qIntegral κ p t s := by
  rw [qIntegral_apply, qIntegral_apply, intervalIntegral.integral_symm]

/-- Additivity `Q(t, s) + Q(s, r) = Q(t, r)` when `p` is continuous. -/
theorem qIntegral_add {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) (t s r : ℝ) :
    qIntegral κ p t s + qIntegral κ p s r = qIntegral κ p t r := by
  rw [qIntegral_apply, qIntegral_apply, qIntegral_apply, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((continuous_qCoeff hp).intervalIntegrable (μ := volume) r s)
    ((continuous_qCoeff hp).intervalIntegrable (μ := volume) s t)

/-- Exact variation-of-constants forward solution
`a₃(t) = exp(-Q(t, T)) a_T - K ∫ τ in T..t, exp(-Q(t, τ)) dτ` to `a₃' + (4 p - κ) a₃ = -K`. -/
noncomputable def a3Forward (κ K : ℝ) (p : ℝ → ℝ) (T aT t : ℝ) : ℝ :=
  Real.exp (-qIntegral κ p t T) * aT - K * ∫ τ in T..t, Real.exp (-qIntegral κ p t τ)

/-- Defining function equation for `a3Forward`. -/
theorem a3Forward_def (κ K : ℝ) (p : ℝ → ℝ) (T aT : ℝ) :
    a3Forward κ K p T aT = fun t ↦
      Real.exp (-qIntegral κ p t T) * aT - K * ∫ τ in T..t, Real.exp (-qIntegral κ p t τ) := by
  unfold a3Forward; rfl

/-- Applied evaluation formula for `a3Forward`. -/
theorem a3Forward_apply (κ K : ℝ) (p : ℝ → ℝ) (T aT t : ℝ) :
    a3Forward κ K p T aT t =
      Real.exp (-qIntegral κ p t T) * aT - K * ∫ τ in T..t, Real.exp (-qIntegral κ p t τ) := by
  unfold a3Forward; rfl

private lemma a3Forward_eq_linScalarFwd (κ K : ℝ) (p : ℝ → ℝ) (T aT t : ℝ) :
    a3Forward κ K p T aT t = linScalarFwd (qCoeff κ p) (fun _ ↦ -K) T aT t := by
  rw [a3Forward_apply, linScalarFwd, qIntegral_apply,
    show (fun τ ↦ -K * Real.exp (-∫ u in τ..t, qCoeff κ p u)) =
      fun τ ↦ -K * Real.exp (-qIntegral κ p t τ) from funext fun τ ↦ by rw [qIntegral_apply],
    intervalIntegral.integral_const_mul]; ring

/-- Initial value `a3Forward κ K p T aT T = aT`. -/
@[simp]
theorem a3Forward_at_T (κ K : ℝ) (p : ℝ → ℝ) (T aT : ℝ) :
    a3Forward κ K p T aT T = aT := by simp [a3Forward_apply]

/-- Derivative of `a3Forward κ K p T aT`: solves `a₃'(t) = -(4 p(t) - κ) a₃(t) - K`. -/
theorem hasDerivAt_a3Forward {κ K : ℝ} {p : ℝ → ℝ} (hp : Continuous p) (T aT t : ℝ) :
    HasDerivAt (a3Forward κ K p T aT) (-(4 * p t - κ) * a3Forward κ K p T aT t - K) t := by
  rw [show a3Forward κ K p T aT = linScalarFwd (qCoeff κ p) (fun _ ↦ -K) T aT from
    funext (a3Forward_eq_linScalarFwd κ K p T aT)]
  simpa only [qCoeff_apply, sub_eq_add_neg] using
    hasDerivAt_linScalarFwd (continuous_qCoeff hp) continuous_const T aT t

/-- Sum form `deriv (a3Forward ...) t + (4 p t - κ) * a3Forward ... t = -K`. -/
theorem deriv_a3Forward_add {κ K : ℝ} {p : ℝ → ℝ} (hp : Continuous p) (T aT t : ℝ) :
    deriv (a3Forward κ K p T aT) t + (4 * p t - κ) * a3Forward κ K p T aT t = -K := by
  rw [(hasDerivAt_a3Forward hp T aT t).deriv]; ring

/-- Forward IVP uniqueness on `[T, ∞)` for `a'(t) = -(4 p(t) - κ) a(t) - K`. -/
theorem a3Forward_unique {κ K : ℝ} {p a : ℝ → ℝ} (hp : Continuous p) {T aT : ℝ}
    (haT : a T = aT) (ha : ∀ t ≥ T, HasDerivAt a (-(4 * p t - κ) * a t - K) t)
    {t : ℝ} (ht : T ≤ t) : a t = a3Forward κ K p T aT t := by
  rw [a3Forward_eq_linScalarFwd]
  refine linScalarFwd_unique_of_ge (continuous_qCoeff hp) continuous_const haT (fun s hs ↦ ?_) ht
  simpa only [qCoeff_apply, sub_eq_add_neg] using ha s hs

/-- Closed-form integral `Q(t, s)` for `logisticPump pMax γ tc` when `γ ≠ 0`. -/
theorem logistic_qIntegral (pMax γ tc κ t s : ℝ) (hγ : γ ≠ 0) :
    qIntegral κ (logisticPump pMax γ tc) t s =
      (4 * pMax - κ) * (t - s) +
        (4 * pMax / γ) * Real.log ((1 + Real.exp (-γ * (t - tc))) /
          (1 + Real.exp (-γ * (s - tc)))) := by
  rw [qIntegral_apply, show (fun u ↦ qCoeff κ (logisticPump pMax γ tc) u) =
      fun u ↦ 4 * (logisticPump pMax γ tc u - (κ / 2) / 2) from
      funext fun u ↦ by rw [qCoeff_apply]; ring,
    intervalIntegral.integral_const_mul, logistic_sub_half_integral pMax γ tc (κ / 2) s t hγ]
  ring

/-- Closed-form exponential integrating factor `exp(-Q(t, s))` for `logisticPump pMax γ tc`. -/
theorem exp_neg_logistic_qIntegral (pMax γ tc κ t s : ℝ) (hγ : γ ≠ 0) :
    Real.exp (-qIntegral κ (logisticPump pMax γ tc) t s) =
      Real.exp (-(4 * pMax - κ) * (t - s)) *
        ((1 + Real.exp (-γ * (s - tc))) / (1 + Real.exp (-γ * (t - tc)))) ^ (4 * pMax / γ) := by
  rw [logistic_qIntegral pMax γ tc κ t s hγ, neg_add, Real.exp_add]
  have hpt : 0 < 1 + Real.exp (-γ * (t - tc)) := by positivity
  have hps : 0 < 1 + Real.exp (-γ * (s - tc)) := by positivity
  have hlog : -((4 * pMax / γ) * Real.log ((1 + Real.exp (-γ * (t - tc))) /
        (1 + Real.exp (-γ * (s - tc))))) =
      (4 * pMax / γ) * Real.log ((1 + Real.exp (-γ * (s - tc))) /
        (1 + Real.exp (-γ * (t - tc)))) := by
    rw [Real.log_div hpt.ne' hps.ne', Real.log_div hps.ne' hpt.ne']; ring
  rw [hlog, mul_comm (4 * pMax / γ), ← Real.rpow_def_of_pos (div_pos hps hpt), neg_mul_eq_neg_mul]

/-- Closed-form representation of `a3Forward` for the logistic ramp when `γ ≠ 0`. -/
theorem a3Forward_logistic (κ K pMax γ tc T aT t : ℝ) (hγ : γ ≠ 0) :
    a3Forward κ K (logisticPump pMax γ tc) T aT t =
      Real.exp (-qIntegral κ (logisticPump pMax γ tc) t T) * aT -
        K * ∫ τ in T..t, Real.exp (-(4 * pMax - κ) * (t - τ)) *
          ((1 + Real.exp (-γ * (τ - tc))) / (1 + Real.exp (-γ * (t - tc)))) ^
            (4 * pMax / γ) := by
  rw [a3Forward_apply]; congr 2
  exact intervalIntegral.integral_congr fun τ _ ↦ exp_neg_logistic_qIntegral pMax γ tc κ t τ hγ

/-- Exact difference between two `a3Forward` solutions with initial values `aT₁, aT₂` at `T`. -/
theorem a3Forward_diff_eq (κ K : ℝ) (p : ℝ → ℝ) (T aT₁ aT₂ t : ℝ) :
    a3Forward κ K p T aT₁ t - a3Forward κ K p T aT₂ t =
      Real.exp (-qIntegral κ p t T) * (aT₁ - aT₂) := by simp only [a3Forward_apply]; ring

/-- Exponential forgetting of `a₃(T)` whenever `δ ≤ 4 p(u) - κ` on `[T, t]`. -/
theorem abs_a3Forward_diff_le {κ K : ℝ} {p : ℝ → ℝ} (hp : Continuous p) {T δ t : ℝ} (ht : T ≤ t)
    (hbound : ∀ u ∈ Icc T t, δ ≤ 4 * p u - κ) (aT₁ aT₂ : ℝ) :
    |a3Forward κ K p T aT₁ t - a3Forward κ K p T aT₂ t| ≤
      Real.exp (-δ * (t - T)) * |aT₁ - aT₂| := by
  rw [a3Forward_eq_linScalarFwd, a3Forward_eq_linScalarFwd, mul_comm (Real.exp _)]
  exact abs_linScalarFwd_diff_le (continuous_qCoeff hp) ht
    (fun u hu ↦ by simpa only [qCoeff_apply] using hbound u hu) aT₁ aT₂

/-- Monotone post-threshold lower bound on `qCoeff` for the logistic pump. -/
theorem logistic_qCoeff_ge_of_ge {κ pMax γ : ℝ} (hpMax : 0 < pMax) (hγ : 0 < γ) (tc T : ℝ)
    {u : ℝ} (hu : T ≤ u) :
    4 * logisticPump pMax γ tc T - κ ≤ 4 * logisticPump pMax γ tc u - κ := by
  linarith [(strictMono_logisticPump hpMax hγ tc).monotone hu]

/-- Long-time convergence of `a3Forward` to `-K / (4 pMax - κ)` when `p(t) → pMax > κ / 4`. -/
theorem tendsto_a3Forward_atTop {κ K pMax : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hlim : Tendsto p atTop (𝓝 pMax)) (hpMax : κ / 4 < pMax) (T aT : ℝ) :
    Tendsto (a3Forward κ K p T aT) atTop (𝓝 (-K / (4 * pMax - κ))) := by
  rw [show a3Forward κ K p T aT = linScalarFwd (qCoeff κ p) (fun _ ↦ -K) T aT from
    funext (a3Forward_eq_linScalarFwd κ K p T aT)]
  have hq_lim : Tendsto (qCoeff κ p) atTop (𝓝 (4 * pMax - κ)) := by
    rw [qCoeff_def]; exact (hlim.const_mul 4).sub_const κ
  exact tendsto_linScalarFwd_atTop (continuous_qCoeff hp) continuous_const hq_lim
    (by linarith) tendsto_const_nhds T aT

/-- Eventual negativity of `a₃(t)` for `0 < K` and `p(t) → pMax > κ / 4`. -/
theorem a3Forward_eventually_neg {κ K pMax : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hlim : Tendsto p atTop (𝓝 pMax)) (hpMax : κ / 4 < pMax) (hK : 0 < K) (T aT : ℝ) :
    ∃ T₁ ≥ T, ∀ t ≥ T₁, a3Forward κ K p T aT t < 0 := by
  have hneg : -K / (4 * pMax - κ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hK) (by linarith)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((tendsto_a3Forward_atTop (K := K) hp hlim hpMax T aT).eventually (Iio_mem_nhds hneg))
  exact ⟨max T T₀, le_max_left _ _, fun t ht ↦ hT₀ t ((le_max_right T T₀).trans ht)⟩

/-- Long-time convergence of `a3Forward` for the logistic ramp when `0 < γ` and `κ / 4 < pMax`. -/
theorem tendsto_a3Forward_logistic_atTop {κ K pMax γ tc : ℝ} (hγ : 0 < γ)
    (hpMax : κ / 4 < pMax) (T aT : ℝ) :
    Tendsto (a3Forward κ K (logisticPump pMax γ tc) T aT) atTop (𝓝 (-K / (4 * pMax - κ))) :=
  tendsto_a3Forward_atTop (continuous_logisticPump pMax γ tc)
    (tendsto_logisticPump_atTop hγ) hpMax T aT

/-- Eventual negativity of `a3Forward` for the logistic ramp (`0 < γ`, `κ / 4 < pMax`, `0 < K`). -/
theorem a3Forward_logistic_eventually_neg {κ K pMax γ tc : ℝ} (hγ : 0 < γ)
    (hpMax : κ / 4 < pMax) (hK : 0 < K) (T aT : ℝ) :
    ∃ T₁ ≥ T, ∀ t ≥ T₁, a3Forward κ K (logisticPump pMax γ tc) T aT t < 0 :=
  a3Forward_eventually_neg (continuous_logisticPump pMax γ tc)
    (tendsto_logisticPump_atTop hγ) hpMax hK T aT

end CubicCoefficientODE

/-! ### 3. Quintic Reduced Normal Form and Substitution -/

section QuinticNormalForm

/-- Linear growth rate `μ(t) = p(t) - κ / 2` in the reduced critical equation. -/
noncomputable def reducedCoeffMu (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ := p t - κ / 2

/-- Defining function equation for `reducedCoeffMu`. -/
theorem reducedCoeffMu_def (κ : ℝ) (p : ℝ → ℝ) :
    reducedCoeffMu κ p = fun t ↦ p t - κ / 2 := by unfold reducedCoeffMu; rfl

/-- Applied evaluation formula for `reducedCoeffMu`. -/
@[simp]
theorem reducedCoeffMu_apply (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    reducedCoeffMu κ p t = p t - κ / 2 := by unfold reducedCoeffMu; rfl

/-- Continuity of `reducedCoeffMu κ p` when `p` is continuous. -/
theorem continuous_reducedCoeffMu {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) :
    Continuous (reducedCoeffMu κ p) := by rw [reducedCoeffMu_def]; exact hp.sub continuous_const

/-- Quintic restoring coefficient `b(t) = -K * a₃(t)` induced by the slaved transverse graph. -/
noncomputable def reducedCoeffB (K : ℝ) (a₃ : ℝ → ℝ) (t : ℝ) : ℝ := -K * a₃ t

/-- Defining function equation for `reducedCoeffB`. -/
theorem reducedCoeffB_def (K : ℝ) (a₃ : ℝ → ℝ) :
    reducedCoeffB K a₃ = fun t ↦ -K * a₃ t := by unfold reducedCoeffB; rfl

/-- Applied evaluation formula for `reducedCoeffB`. -/
@[simp]
theorem reducedCoeffB_apply (K : ℝ) (a₃ : ℝ → ℝ) (t : ℝ) :
    reducedCoeffB K a₃ t = -K * a₃ t := by unfold reducedCoeffB; rfl

/-- Continuity of `reducedCoeffB K a₃` when `a₃` is continuous. -/
theorem continuous_reducedCoeffB {K : ℝ} {a₃ : ℝ → ℝ} (ha₃ : Continuous a₃) :
    Continuous (reducedCoeffB K a₃) := by rw [reducedCoeffB_def]; exact ha₃.const_mul (-K)

/-- Quintic reduced normal form vector field `μ(t) x - b(t) x^5` along the critical direction. -/
noncomputable def reducedQuinticRHS (μ b : ℝ → ℝ) (t x : ℝ) : ℝ := μ t * x - b t * x ^ 5

/-- Defining function equation for `reducedQuinticRHS`. -/
theorem reducedQuinticRHS_def (μ b : ℝ → ℝ) (t : ℝ) :
    reducedQuinticRHS μ b t = fun x ↦ μ t * x - b t * x ^ 5 := by unfold reducedQuinticRHS; rfl

/-- Applied evaluation formula for `reducedQuinticRHS`. -/
@[simp]
theorem reducedQuinticRHS_apply (μ b : ℝ → ℝ) (t x : ℝ) :
    reducedQuinticRHS μ b t x = μ t * x - b t * x ^ 5 := by unfold reducedQuinticRHS; rfl

/-- The reduced quintic vector field vanishes at `x = 0`. -/
theorem reducedQuinticRHS_zero (μ b : ℝ → ℝ) (t : ℝ) : reducedQuinticRHS μ b t 0 = 0 := by simp

/-- Odd inversion symmetry `μ(t) (-x) - b(t) (-x)^5 = -(μ(t) x - b(t) x^5)`. -/
theorem reducedQuinticRHS_neg (μ b : ℝ → ℝ) (t x : ℝ) :
    reducedQuinticRHS μ b t (-x) = -reducedQuinticRHS μ b t x := by
  simp only [reducedQuinticRHS_apply]; ring

/-- Exact substitution of `y = invariantGraphAnsatz a₃ R t x` into `(planarKpoField ...).1`. -/
theorem invariantGraph_planarKpoField_fst_eq
    (κ K : ℝ) (p a₃ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (t x : ℝ) :
    (planarKpoField κ 0 K (p t) (x, invariantGraphAnsatz a₃ R t x)).1 =
      reducedQuinticRHS (reducedCoeffMu κ p) (reducedCoeffB K a₃) t x +
        x ^ 7 * (K * R t x + K * x ^ 2 * (a₃ t + x ^ 2 * R t x) ^ 3) := by
  rw [invariantGraphAnsatz_apply, planarKpoField_apply, reducedQuinticRHS_apply,
    reducedCoeffMu_apply, reducedCoeffB_apply]
  dsimp only; ring

/-- Substituting `y = a₃(t) x^3 + x^5 R(t, x)` into `(planarKpoField κ 0 K (p t) (x, y)).1`
agrees with `reducedQuinticRHS` up to `O(x^7)` as `x → 0`. -/
theorem invariantGraph_planarKpoField_fst_isBigO_pow_seven
    {κ K : ℝ} {p a₃ : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {t : ℝ} (hR : R t =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun x : ℝ ↦ (planarKpoField κ 0 K (p t) (x, invariantGraphAnsatz a₃ R t x)).1 -
        reducedQuinticRHS (reducedCoeffMu κ p) (reducedCoeffB K a₃) t x) =O[𝓝 0]
      (fun x : ℝ ↦ x ^ 7) := by
  rw [show (fun x : ℝ ↦ (planarKpoField κ 0 K (p t) (x, invariantGraphAnsatz a₃ R t x)).1 -
        reducedQuinticRHS (reducedCoeffMu κ p) (reducedCoeffB K a₃) t x) =
      fun x : ℝ ↦ x ^ 7 * (K * R t x + K * x ^ 2 * (a₃ t + x ^ 2 * R t x) ^ 3) from
    funext fun x ↦ by rw [invariantGraph_planarKpoField_fst_eq]; ring]
  have hq := (isBigO_const_one (a₃ t)).add (isBigO_mul_one (isBigO_pow_one 2) hR)
  have hq3 : (fun x : ℝ ↦ (a₃ t + x ^ 2 * R t x) ^ 3) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [pow_succ, pow_zero, one_mul] using isBigO_mul_one (isBigO_mul_one hq hq) hq
  have hrem := (isBigO_mul_one (isBigO_const_one K) hR).add
    (isBigO_mul_one (isBigO_mul_one (isBigO_const_one K) (isBigO_pow_one 2)) hq3)
  simpa only [mul_one] using (isBigO_refl (fun x : ℝ ↦ x ^ 7) (𝓝 0)).mul hrem

/-- Late-time positivity and uniform lower bounds for `μ(t)` and `b(t)` when `0 ≤ κ`, `0 < K`,
and `p(t) → pMax > κ / 2`. -/
theorem exists_lateTime_pos_reducedCoeffs {κ K pMax : ℝ} {p : ℝ → ℝ} (hκ : 0 ≤ κ)
    (hp : Continuous p) (hlim : Tendsto p atTop (𝓝 pMax)) (hpMax : κ / 2 < pMax)
    (hK : 0 < K) (T₀ aT₀ : ℝ) :
    Tendsto (reducedCoeffMu κ p) atTop (𝓝 (pMax - κ / 2)) ∧
      Tendsto (reducedCoeffB K (a3Forward κ K p T₀ aT₀)) atTop (𝓝 (K ^ 2 / (4 * pMax - κ))) ∧
      ∃ T₁ ≥ T₀, ∀ t ≥ T₁,
        (pMax - κ / 2) / 2 ≤ reducedCoeffMu κ p t ∧
          K ^ 2 / (2 * (4 * pMax - κ)) ≤ reducedCoeffB K (a3Forward κ K p T₀ aT₀) t := by
  have hκ4 : κ / 4 < pMax := by linarith
  have hμ_lim : Tendsto (reducedCoeffMu κ p) atTop (𝓝 (pMax - κ / 2)) := by
    rw [reducedCoeffMu_def]; exact hlim.sub_const (κ / 2)
  have hb_lim : Tendsto (reducedCoeffB K (a3Forward κ K p T₀ aT₀)) atTop
      (𝓝 (K ^ 2 / (4 * pMax - κ))) := by
    rw [reducedCoeffB_def]
    simpa only [show -K * (-K / (4 * pMax - κ)) = K ^ 2 / (4 * pMax - κ) by ring] using
      (tendsto_a3Forward_atTop (K := K) hp hlim hκ4 T₀ aT₀).const_mul (-K)
  obtain ⟨Tμ, hTμ⟩ := eventually_atTop.mp
    (hμ_lim.eventually (Ici_mem_nhds (half_lt_self (sub_pos.mpr hpMax))))
  obtain ⟨Tb, hTb⟩ := eventually_atTop.mp (hb_lim.eventually (Ici_mem_nhds
    (half_lt_self (div_pos (sq_pos_of_pos hK) (by linarith)))))
  refine ⟨hμ_lim, hb_lim, max T₀ (max Tμ Tb), le_max_left _ _, fun t ht ↦
    ⟨hTμ t (((le_max_left Tμ Tb).trans (le_max_right T₀ _)).trans ht), ?_⟩⟩
  have hb_t := hTb t (((le_max_right Tμ Tb).trans (le_max_right T₀ _)).trans ht)
  rwa [div_div, mul_comm (4 * pMax - κ) 2] at hb_t

end QuinticNormalForm

/-! ### 4. Sign Preservation, `w = x^(-4)` Transform, and Post-Threshold Moving Branches -/

section ReducedBranches

/-- The zero trajectory `x ≡ 0` is an exact solution of the quintic reduced equation. -/
theorem zero_isReducedSol (μ b : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (reducedQuinticRHS μ b t 0) t := by
  rw [reducedQuinticRHS_zero]; exact hasDerivAt_const t 0

/-- Exact integrating-factor identity for `x' = μ(t) x - b(t) x^5` on `[T, ∞)`. -/
theorem reducedSol_eq_mul_exp {μ b x : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b) {T : ℝ}
    (hx : ∀ t ≥ T, HasDerivAt x (reducedQuinticRHS μ b t (x t)) t) {t : ℝ} (ht : T ≤ t) :
    x t = x T * Real.exp (∫ u in T..t, (μ u - b u * x u ^ 4)) := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  let c : ℝ → ℝ := fun u ↦ μ u - b u * x (max T (min t u)) ^ 4
  have hx_cont : ContinuousOn x (Ici T) := fun s hs ↦ (hx s hs).continuousAt.continuousWithinAt
  have hc_cont : Continuous c := hμ.sub (hb.mul ((hx_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦ le_max_left T _).pow 4))
  have hclamp : ∀ u ∈ Icc T t, max T (min t u) = u := fun u hu ↦ by
    rw [min_eq_right hu.2, max_eq_right hu.1]
  let z : ℝ → ℝ := fun s ↦ x s * Real.exp (-∫ u in T..s, c u)
  have hz_cont : ContinuousOn z (Icc T t) := (hx_cont.mono Icc_subset_Ici_self).mul
    (Real.continuous_exp.comp (continuous_intervalIntegral_right hc_cont T).neg).continuousOn
  have hz_deriv : ∀ s ∈ Ioo T t, HasDerivAt z 0 s := fun s hs ↦ by
    have hd_exp := (intervalIntegral.integral_hasDerivAt_right
      (hc_cont.intervalIntegrable (μ := volume) T s)
      (hc_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hc_cont.continuousAt).neg.exp
    refine ((hx s hs.1.le).mul hd_exp).congr_deriv ?_
    rw [reducedQuinticRHS_apply]; dsimp [c]; rw [hclamp s (Ioo_subset_Icc_self hs)]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hz_cont hz_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hzT : z T = x T := by simp [z]
  have hzt : z t = x T := by linarith
  have hcongr : ∫ u in T..t, c u = ∫ u in T..t, (μ u - b u * x u ^ 4) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le ht] at hu; dsimp [c]; rw [hclamp u hu]
  dsimp [z] at hzt; rw [hcongr] at hzt
  rw [← hzt, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Forward sign preservation on `[T, ∞)`: `x(T) > 0 → ∀ t ≥ T, x(t) > 0`. -/
theorem reducedSol_pos_of_pos {μ b x : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b) {T : ℝ}
    (hx : ∀ t ≥ T, HasDerivAt x (reducedQuinticRHS μ b t (x t)) t) (hxT : 0 < x T)
    {t : ℝ} (ht : T ≤ t) : 0 < x t := by
  rw [reducedSol_eq_mul_exp hμ hb hx ht]; exact mul_pos hxT (Real.exp_pos _)

/-- Forward sign preservation on `[T, ∞)`: `x(T) < 0 → ∀ t ≥ T, x(t) < 0`. -/
theorem reducedSol_neg_of_neg {μ b x : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b) {T : ℝ}
    (hx : ∀ t ≥ T, HasDerivAt x (reducedQuinticRHS μ b t (x t)) t) (hxT : x T < 0)
    {t : ℝ} (ht : T ≤ t) : x t < 0 := by
  rw [reducedSol_eq_mul_exp hμ hb hx ht]; exact mul_neg_of_neg_of_pos hxT (Real.exp_pos _)

/-- Uniqueness at the origin: any solution with `x(T) = 0` vanishes for all `t ≥ T`. -/
theorem reducedSol_eq_zero_of_zero {μ b x : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b) {T : ℝ}
    (hx : ∀ t ≥ T, HasDerivAt x (reducedQuinticRHS μ b t (x t)) t) (hxT : x T = 0)
    {t : ℝ} (ht : T ≤ t) : x t = 0 := by
  rw [reducedSol_eq_mul_exp hμ hb hx ht, hxT, zero_mul]

/-- The transform `w = x^(-4)` maps `x' = μ(t) x - b(t) x^5` to `w' = -4 μ(t) w + 4 b(t)`. -/
theorem hasDerivAt_inv_pow_four {μ b x : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (reducedQuinticRHS μ b t (x t)) t) (hx_ne : x t ≠ 0) :
    HasDerivAt (fun s ↦ (x s) ^ (-4 : ℤ)) (-4 * μ t * (x t) ^ (-4 : ℤ) + 4 * b t) t := by
  have hzm : ∀ r : ℝ, r ^ (-4 : ℤ) = (r ^ 4)⁻¹ := fun r ↦ by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  rw [show (fun s ↦ (x s) ^ (-4 : ℤ)) = fun s ↦ ((x s) ^ 4)⁻¹ from funext fun s ↦ hzm (x s)]
  refine ((hx.pow 4).inv (pow_ne_zero 4 hx_ne)).congr_deriv ?_
  rw [reducedQuinticRHS_apply, hzm (x t)]; field_simp [hx_ne]; simp only [Pi.pow_apply]; ring

/-- Real-power form of `hasDerivAt_inv_pow_four` on the positive branch `x(t) > 0`. -/
theorem hasDerivAt_rpow_neg_four {μ b x : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (reducedQuinticRHS μ b t (x t)) t) (hx_pos : 0 < x t) :
    HasDerivAt (fun s ↦ (x s) ^ (-4 : ℝ)) (-4 * μ t * (x t) ^ (-4 : ℝ) + 4 * b t) t := by
  refine (hx.rpow_const (Or.inl hx_pos.ne')).congr_deriv ?_
  rw [reducedQuinticRHS_apply]
  have h5 : x t ^ (-5 : ℝ) * x t ^ (5 : ℝ) = 1 := by rw [← Real.rpow_add hx_pos]; norm_num
  have h1' : x t ^ (-5 : ℝ) * x t = x t ^ (-4 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (x t)]
    rw [← Real.rpow_add hx_pos]; norm_num
  rw [show ((-4 : ℝ) - 1) = (-5 : ℝ) by norm_num, ← Real.rpow_natCast (x t) 5]
  linear_combination 4 * b t * h5 - 4 * μ t * h1'

/-- Inverse transform: if `w(t) > 0` solves `w' = -4 μ(t) w + 4 b(t)`, then `x(s) = w(s)^(-1/4)`
solves `x' = μ(t) x - b(t) x^5` at `t`. -/
theorem hasDerivAt_rpow_neg_quarter_of_w {μ b w : ℝ → ℝ} {t : ℝ}
    (hw : HasDerivAt w (-4 * μ t * w t + 4 * b t) t) (hw_pos : 0 < w t) :
    HasDerivAt (fun s ↦ (w s) ^ (-(1 / 4 : ℝ)))
      (reducedQuinticRHS μ b t ((w t) ^ (-(1 / 4 : ℝ)))) t := by
  refine (hw.rpow_const (Or.inl hw_pos.ne')).congr_deriv ?_
  rw [reducedQuinticRHS_apply]
  have hpow5 : ((w t) ^ (-(1 / 4 : ℝ))) ^ 5 = (w t) ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]; norm_num
  have hw1 : (w t) ^ (-(5 / 4 : ℝ)) * w t = (w t) ^ (-(1 / 4 : ℝ)) := by
    conv_lhs => rhs; rw [← Real.rpow_one (w t)]
    rw [← Real.rpow_add hw_pos]; norm_num
  rw [show (-(1 / 4 : ℝ) - 1) = -(5 / 4 : ℝ) by norm_num, hpow5]; linear_combination μ t * hw1

/-- Negative-branch inverse transform: `-w(s)^(-1/4)` also solves `x' = μ(t) x - b(t) x^5`. -/
theorem hasDerivAt_neg_rpow_neg_quarter_of_w {μ b w : ℝ → ℝ} {t : ℝ}
    (hw : HasDerivAt w (-4 * μ t * w t + 4 * b t) t) (hw_pos : 0 < w t) :
    HasDerivAt (fun s ↦ -((w s) ^ (-(1 / 4 : ℝ))))
      (reducedQuinticRHS μ b t (-((w t) ^ (-(1 / 4 : ℝ))))) t := by
  rw [reducedQuinticRHS_neg]; exact (hasDerivAt_rpow_neg_quarter_of_w hw hw_pos).neg

/-- Exact forward solution `w(t; T, w_T)` to `w' = -4 μ(t) w + 4 b(t)` with `w(T) = w_T`. -/
noncomputable def reducedW (μ b : ℝ → ℝ) (T wT t : ℝ) : ℝ :=
  wT * Real.exp (-4 * ∫ s in T..t, μ s) +
    ∫ τ in T..t, 4 * b τ * Real.exp (-4 * ∫ s in τ..t, μ s)

/-- Defining function equation for `reducedW`. -/
theorem reducedW_def (μ b : ℝ → ℝ) (T wT : ℝ) :
    reducedW μ b T wT = fun t ↦ wT * Real.exp (-4 * ∫ s in T..t, μ s) +
      ∫ τ in T..t, 4 * b τ * Real.exp (-4 * ∫ s in τ..t, μ s) := by unfold reducedW; rfl

/-- Applied evaluation formula for `reducedW`. -/
theorem reducedW_apply (μ b : ℝ → ℝ) (T wT t : ℝ) :
    reducedW μ b T wT t = wT * Real.exp (-4 * ∫ s in T..t, μ s) +
      ∫ τ in T..t, 4 * b τ * Real.exp (-4 * ∫ s in τ..t, μ s) := by unfold reducedW; rfl

/-- Initial value `reducedW μ b T wT T = wT`. -/
@[simp]
theorem reducedW_at_T (μ b : ℝ → ℝ) (T wT : ℝ) : reducedW μ b T wT T = wT := by
  simp [reducedW_apply]

private lemma reducedW_eq_linScalarFwd (μ b : ℝ → ℝ) (T wT t : ℝ) :
    reducedW μ b T wT t = linScalarFwd (fun s ↦ 4 * μ s) (fun τ ↦ 4 * b τ) T wT t := by
  rw [reducedW_apply, linScalarFwd, intervalIntegral.integral_const_mul 4 μ,
    show (fun τ ↦ 4 * b τ * Real.exp (-∫ s in τ..t, 4 * μ s)) =
      fun τ ↦ 4 * b τ * Real.exp (-4 * ∫ s in τ..t, μ s) from
      funext fun τ ↦ by rw [intervalIntegral.integral_const_mul, neg_mul], neg_mul]

/-- Positivity of `reducedW μ b T wT t` for `wT > 0`, `t ≥ T`, and `b ≥ 0` on `[T, t]`. -/
theorem reducedW_pos {μ b : ℝ → ℝ} {T wT t : ℝ} (hwT : 0 < wT) (ht : T ≤ t)
    (hb_nonneg : ∀ τ ∈ Icc T t, 0 ≤ b τ) : 0 < reducedW μ b T wT t := by
  rw [reducedW_apply]
  have h1 : 0 < wT * Real.exp (-4 * ∫ s in T..t, μ s) := mul_pos hwT (Real.exp_pos _)
  have h2 : 0 ≤ ∫ τ in T..t, 4 * b τ * Real.exp (-4 * ∫ s in τ..t, μ s) :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦
      mul_nonneg (mul_nonneg (by norm_num) (hb_nonneg τ hτ)) (Real.exp_pos _).le
  linarith

/-- Derivative of `reducedW μ b T wT`: solves `w' = -4 μ(t) w + 4 b(t)`. -/
theorem hasDerivAt_reducedW {μ b : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b) (T wT t : ℝ) :
    HasDerivAt (reducedW μ b T wT) (-4 * μ t * reducedW μ b T wT t + 4 * b t) t := by
  rw [show reducedW μ b T wT = linScalarFwd (fun s ↦ 4 * μ s) (fun τ ↦ 4 * b τ) T wT from
    funext (reducedW_eq_linScalarFwd μ b T wT)]
  simpa only [neg_mul] using hasDerivAt_linScalarFwd (hμ.const_mul 4) (hb.const_mul 4) T wT t

/-- Forward IVP uniqueness on `[T, ∞)` for `w' = -4 μ(t) w + 4 b(t)`. -/
theorem reducedW_unique {μ b w : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b) {T wT : ℝ}
    (hwT : w T = wT) (hw : ∀ t ≥ T, HasDerivAt w (-4 * μ t * w t + 4 * b t) t)
    {t : ℝ} (ht : T ≤ t) : w t = reducedW μ b T wT t := by
  rw [reducedW_eq_linScalarFwd]
  refine linScalarFwd_unique_of_ge (hμ.const_mul 4) (hb.const_mul 4) hwT (fun s hs ↦ ?_) ht
  simpa only [neg_mul] using hw s hs

/-- Positive moving branch `ρ(t) = w(t; T, w_*)^(-1/4)` of the quintic reduced normal form. -/
noncomputable def movingBranch (μ b : ℝ → ℝ) (T wStar t : ℝ) : ℝ :=
  (reducedW μ b T wStar t) ^ (-(1 / 4 : ℝ))

/-- Defining function equation for `movingBranch`. -/
theorem movingBranch_def (μ b : ℝ → ℝ) (T wStar : ℝ) :
    movingBranch μ b T wStar = fun t ↦ (reducedW μ b T wStar t) ^ (-(1 / 4 : ℝ)) := by
  unfold movingBranch; rfl

/-- Applied evaluation formula for `movingBranch`. -/
@[simp]
theorem movingBranch_apply (μ b : ℝ → ℝ) (T wStar t : ℝ) :
    movingBranch μ b T wStar t = (reducedW μ b T wStar t) ^ (-(1 / 4 : ℝ)) := by
  unfold movingBranch; rfl

/-- Initial value `movingBranch μ b T wStar T = wStar^(-1/4)`. -/
theorem movingBranch_at_T (μ b : ℝ → ℝ) (T wStar : ℝ) :
    movingBranch μ b T wStar T = wStar ^ (-(1 / 4 : ℝ)) := by simp

/-- Strict positivity of `movingBranch` whenever `reducedW` is positive. -/
theorem movingBranch_pos {μ b : ℝ → ℝ} {T wStar t : ℝ} (hw : 0 < reducedW μ b T wStar t) :
    0 < movingBranch μ b T wStar t := by rw [movingBranch_apply]; exact Real.rpow_pos_of_pos hw _

/-- `movingBranch` solves `x' = μ(t) x - b(t) x^5` on every post-threshold interval with `b ≥ 0`. -/
theorem hasDerivAt_pos_movingBranch {μ b : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b)
    {T wStar t : ℝ} (hwStar : 0 < wStar) (ht : T ≤ t) (hb_nonneg : ∀ τ ∈ Icc T t, 0 ≤ b τ) :
    HasDerivAt (movingBranch μ b T wStar)
      (reducedQuinticRHS μ b t (movingBranch μ b T wStar t)) t := by
  rw [movingBranch_def]
  exact hasDerivAt_rpow_neg_quarter_of_w (hasDerivAt_reducedW hμ hb T wStar t)
    (reducedW_pos hwStar ht hb_nonneg)

/-- `-movingBranch` solves `x' = μ(t) x - b(t) x^5` when `b ≥ 0` on `[T, t]`. -/
theorem hasDerivAt_neg_movingBranch {μ b : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b)
    {T wStar t : ℝ} (hwStar : 0 < wStar) (ht : T ≤ t) (hb_nonneg : ∀ τ ∈ Icc T t, 0 ≤ b τ) :
    HasDerivAt (fun s ↦ -movingBranch μ b T wStar s)
      (reducedQuinticRHS μ b t (-movingBranch μ b T wStar t)) t := by
  rw [reducedQuinticRHS_neg]; exact (hasDerivAt_pos_movingBranch hμ hb hwStar ht hb_nonneg).neg

private lemma abs_eq_rpow_neg_quarter_zpow_neg_four {y : ℝ} :
    |y| = (y ^ (-4 : ℤ)) ^ (-(1 / 4 : ℝ)) := by
  have hz : y ^ (-4 : ℤ) = |y| ^ (-4 : ℝ) := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      Real.rpow_neg (abs_nonneg y), show (4 : ℝ) = ((4 : ℕ) : ℝ) from by norm_num,
      Real.rpow_natCast]
    congr 1; rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, ← sq_abs y]; ring
  rw [hz, ← Real.rpow_mul (abs_nonneg y)]; norm_num

/-- Every positive reduced solution `x(t)` with `x(T) > 0` equals `movingBranch` at `x(T)^(-4)`. -/
theorem reducedSol_eq_movingBranch_of_pos {μ b x : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b)
    {T : ℝ} (hx : ∀ t ≥ T, HasDerivAt x (reducedQuinticRHS μ b t (x t)) t)
    (hxT : 0 < x T) {t : ℝ} (ht : T ≤ t) :
    x t = movingBranch μ b T ((x T) ^ (-4 : ℤ)) t := by
  have hw := reducedW_unique hμ hb rfl (fun s hs ↦
    hasDerivAt_inv_pow_four (hx s hs) (reducedSol_pos_of_pos hμ hb hx hxT hs).ne') ht
  have hx_pos := reducedSol_pos_of_pos hμ hb hx hxT ht
  rw [movingBranch_apply, ← hw, ← abs_eq_rpow_neg_quarter_zpow_neg_four, abs_of_pos hx_pos]

/-- Every negative reduced solution `x(t)` with `x(T) < 0` equals `-movingBranch` at `x(T)^(-4)`. -/
theorem reducedSol_eq_neg_movingBranch_of_neg {μ b x : ℝ → ℝ} (hμ : Continuous μ)
    (hb : Continuous b) {T : ℝ} (hx : ∀ t ≥ T, HasDerivAt x (reducedQuinticRHS μ b t (x t)) t)
    (hxT : x T < 0) {t : ℝ} (ht : T ≤ t) :
    x t = -movingBranch μ b T ((x T) ^ (-4 : ℤ)) t := by
  have hw := reducedW_unique hμ hb rfl (fun s hs ↦
    hasDerivAt_inv_pow_four (hx s hs) (reducedSol_neg_of_neg hμ hb hx hxT hs).ne) ht
  have hx_neg := reducedSol_neg_of_neg hμ hb hx hxT ht
  rw [movingBranch_apply, ← hw, ← abs_eq_rpow_neg_quarter_zpow_neg_four,
    abs_of_neg hx_neg, neg_neg]

/-- Exact difference between two `reducedW` solutions initialized at `w₁, w₂` at time `T`. -/
theorem reducedW_diff_eq (μ b : ℝ → ℝ) (T w₁ w₂ t : ℝ) :
    reducedW μ b T w₁ t - reducedW μ b T w₂ t =
      (w₁ - w₂) * Real.exp (-4 * ∫ s in T..t, μ s) := by simp only [reducedW_apply]; ring

/-- Exponential forgetting in `w`: `|w(t; T, w₁) - w(t; T, w₂)| ≤ |w₁ - w₂| exp(-4 δ (t - T))`. -/
theorem abs_reducedW_diff_le {μ b : ℝ → ℝ} (hμ : Continuous μ) {T δ t : ℝ} (ht : T ≤ t)
    (hbound : ∀ u ∈ Icc T t, δ ≤ μ u) (w₁ w₂ : ℝ) :
    |reducedW μ b T w₁ t - reducedW μ b T w₂ t| ≤ |w₁ - w₂| * Real.exp (-4 * δ * (t - T)) := by
  rw [reducedW_eq_linScalarFwd, reducedW_eq_linScalarFwd]
  simpa only [neg_mul, mul_assoc] using abs_linScalarFwd_diff_le (f := fun τ ↦ 4 * b τ)
    (hμ.const_mul 4) (δ := 4 * δ) ht (fun u hu ↦ by linarith [hbound u hu]) w₁ w₂

private lemma abs_rpow_neg_quarter_sub_le_of_le {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (h₁ : w₀ ≤ w₁)
    (hle : w₁ ≤ w₂) :
    |w₁ ^ (-(1 / 4 : ℝ)) - w₂ ^ (-(1 / 4 : ℝ))| ≤ (1 / 4) * w₀ ^ (-(5 / 4 : ℝ)) * |w₁ - w₂| := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hc : ContinuousOn (fun w : ℝ ↦ w ^ (-(1 / 4 : ℝ))) (Icc w₁ w₂) :=
    continuousOn_id.rpow_const fun w hw ↦ Or.inl (hw₀.trans_le (h₁.trans hw.1)).ne'
  have hd : ∀ w ∈ Ioo w₁ w₂,
      HasDerivAt (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) (-(1 / 4 : ℝ) * w ^ (-(5 / 4 : ℝ))) w :=
    fun w hw ↦ ((hasDerivAt_id w).rpow_const
      (Or.inl (hw₀.trans_le (h₁.trans hw.1.le)).ne')).congr_deriv (by norm_num)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ)))
    (-(1 / 4 : ℝ) * · ^ (-(5 / 4 : ℝ))) hlt hc hd
  have hsub : w₁ ^ (-(1 / 4 : ℝ)) - w₂ ^ (-(1 / 4 : ℝ)) =
      (1 / 4) * ξ ^ (-(5 / 4 : ℝ)) * (w₂ - w₁) := by
    have hne : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'; field_simp [hne] at hslope; linarith
  have hξ_pos : 0 < ξ := hw₀.trans_le (h₁.trans hξ.1.le)
  have hrpow : ξ ^ (-(5 / 4 : ℝ)) ≤ w₀ ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hw₀ (h₁.trans hξ.1.le) (by norm_num)
  rw [hsub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    abs_of_pos (Real.rpow_pos_of_pos hξ_pos _), abs_sub_comm w₂ w₁]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by norm_num)) (abs_nonneg _)

private lemma abs_rpow_neg_quarter_sub_le {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (h₁ : w₀ ≤ w₁)
    (h₂ : w₀ ≤ w₂) :
    |w₁ ^ (-(1 / 4 : ℝ)) - w₂ ^ (-(1 / 4 : ℝ))| ≤ (1 / 4) * w₀ ^ (-(5 / 4 : ℝ)) * |w₁ - w₂| := by
  rcases le_total w₁ w₂ with hle | hle
  · exact abs_rpow_neg_quarter_sub_le_of_le hw₀ h₁ hle
  · simpa only [abs_sub_comm] using abs_rpow_neg_quarter_sub_le_of_le hw₀ h₂ hle

/-- Uniform lower bound `min wT (bMin / μMax) ≤ reducedW μ b T wT t` on `[T, t]`. -/
theorem reducedW_ge_min {μ b : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b) {T μMax bMin wT t : ℝ}
    (ht : T ≤ t) (hμMax : 0 < μMax) (hbMin : 0 ≤ bMin) (hμ_nn : ∀ u ∈ Icc T t, 0 ≤ μ u)
    (hμ_hi : ∀ u ∈ Icc T t, μ u ≤ μMax) (hb_lo : ∀ u ∈ Icc T t, bMin ≤ b u) :
    min wT (bMin / μMax) ≤ reducedW μ b T wT t := by
  let E : ℝ := Real.exp (-4 * ∫ s in T..t, μ s)
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith [intervalIntegral.integral_nonneg (μ := volume) ht hμ_nn])
  have hc_exp : Continuous (fun τ ↦ Real.exp (-4 * ∫ s in τ..t, μ s)) :=
    Real.continuous_exp.comp ((continuous_intervalIntegral_left hμ t).const_mul (-4))
  have hc_lo : Continuous (fun τ ↦ (bMin / μMax) * (4 * μ τ * Real.exp (-4 * ∫ s in τ..t, μ s))) :=
    ((hμ.const_mul 4).mul hc_exp).const_mul (bMin / μMax)
  have hc_hi : Continuous (fun τ ↦ 4 * b τ * Real.exp (-4 * ∫ s in τ..t, μ s)) :=
    (hb.const_mul 4).mul hc_exp
  have hmono : ∫ τ in T..t, (bMin / μMax) * (4 * μ τ * Real.exp (-4 * ∫ s in τ..t, μ s)) ≤
      ∫ τ in T..t, 4 * b τ * Real.exp (-4 * ∫ s in τ..t, μ s) := by
    refine intervalIntegral.integral_mono_on ht (hc_lo.intervalIntegrable (μ := volume) T t)
      (hc_hi.intervalIntegrable (μ := volume) T t) fun τ hτ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hμ_hi τ hτ) (div_nonneg hbMin hμMax.le)
    rw [div_mul_cancel₀ bMin hμMax.ne'] at h1
    have h4e : 0 ≤ 4 * Real.exp (-4 * ∫ s in τ..t, μ s) := by positivity
    calc (bMin / μMax) * (4 * μ τ * Real.exp (-4 * ∫ s in τ..t, μ s))
        = ((bMin / μMax) * μ τ) * (4 * Real.exp (-4 * ∫ s in τ..t, μ s)) := by ring
      _ ≤ b τ * (4 * Real.exp (-4 * ∫ s in τ..t, μ s)) :=
          mul_le_mul_of_nonneg_right (h1.trans (hb_lo τ hτ)) h4e
      _ = 4 * b τ * Real.exp (-4 * ∫ s in τ..t, μ s) := by ring
  have hid : ∫ τ in T..t, 4 * μ τ * Real.exp (-4 * ∫ s in τ..t, μ s) = 1 - E := by
    dsimp [E]; simpa only [intervalIntegral.integral_const_mul, neg_mul] using
      integral_coeff_exp_neg_integral (hμ.const_mul 4) T t
  rw [intervalIntegral.integral_const_mul, hid] at hmono
  have h1 : min wT (bMin / μMax) * E ≤ wT * E :=
    mul_le_mul_of_nonneg_right (min_le_left wT (bMin / μMax)) (Real.exp_pos _).le
  have h2 : min wT (bMin / μMax) * (1 - E) ≤ (bMin / μMax) * (1 - E) :=
    mul_le_mul_of_nonneg_right (min_le_right wT (bMin / μMax)) (sub_nonneg.mpr hE_le)
  rw [reducedW_apply]; linarith

/-- Induced exponential convergence of moving branches `|ρ₁(t) - ρ₂(t)|`. -/
theorem abs_movingBranch_diff_le {μ b : ℝ → ℝ} (hμ : Continuous μ) (hb : Continuous b)
    {T δ μMax bMin t : ℝ} (ht : T ≤ t) (hδ : 0 < δ) (hμMax : 0 < μMax) (hbMin : 0 < bMin)
    (hμ_lo : ∀ u ∈ Icc T t, δ ≤ μ u) (hμ_hi : ∀ u ∈ Icc T t, μ u ≤ μMax)
    (hb_lo : ∀ u ∈ Icc T t, bMin ≤ b u) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    |movingBranch μ b T w₁ t - movingBranch μ b T w₂ t| ≤
      ((1 / 4) * (min (min w₁ w₂) (bMin / μMax)) ^ (-(5 / 4 : ℝ)) * |w₁ - w₂|) *
        Real.exp (-4 * δ * (t - T)) := by
  let w₀ : ℝ := min (min w₁ w₂) (bMin / μMax)
  have hw₀ : 0 < w₀ := lt_min (lt_min hw₁ hw₂) (div_pos hbMin hμMax)
  have hμ_nn : ∀ u ∈ Icc T t, 0 ≤ μ u := fun u hu ↦ hδ.le.trans (hμ_lo u hu)
  have h1 := (min_le_min_right _ (min_le_left w₁ w₂)).trans
    (reducedW_ge_min hμ hb ht hμMax hbMin.le hμ_nn hμ_hi hb_lo)
  have h2 := (min_le_min_right _ (min_le_right w₁ w₂)).trans
    (reducedW_ge_min hμ hb ht hμMax hbMin.le hμ_nn hμ_hi hb_lo)
  rw [movingBranch_apply, movingBranch_apply]
  calc |reducedW μ b T w₁ t ^ (-(1 / 4 : ℝ)) - reducedW μ b T w₂ t ^ (-(1 / 4 : ℝ))|
      ≤ (1 / 4) * w₀ ^ (-(5 / 4 : ℝ)) * |reducedW μ b T w₁ t - reducedW μ b T w₂ t| :=
        abs_rpow_neg_quarter_sub_le hw₀ h1 h2
    _ ≤ (1 / 4) * w₀ ^ (-(5 / 4 : ℝ)) * (|w₁ - w₂| * Real.exp (-4 * δ * (t - T))) :=
        mul_le_mul_of_nonneg_left (abs_reducedW_diff_le hμ ht hμ_lo w₁ w₂) (by positivity)
    _ = ((1 / 4) * w₀ ^ (-(5 / 4 : ℝ)) * |w₁ - w₂|) * Real.exp (-4 * δ * (t - T)) := by ring

/-- Exponential insensitivity of `reducedW` to transient graph differences `|b₁ τ - b₂ τ|`. -/
theorem abs_reducedW_graph_diff_le {μ b₁ b₂ : ℝ → ℝ} (hμ : Continuous μ) (hb₁ : Continuous b₁)
    (hb₂ : Continuous b₂) {T δμ δb M t : ℝ} (hδμ : 0 < δμ) (hδb : 0 < δb) (hM : 0 ≤ M)
    (ht : T ≤ t) (hμ_lo : ∀ u ∈ Icc T t, δμ ≤ μ u)
    (hb_diff : ∀ τ ∈ Icc T t, |b₁ τ - b₂ τ| ≤ M * Real.exp (-δb * (τ - T))) (wStar : ℝ) :
    |reducedW μ b₁ T wStar t - reducedW μ b₂ T wStar t| ≤
      (8 * M / min (4 * δμ) δb) * Real.exp (-(min (4 * δμ) δb / 2) * (t - T)) := by
  rw [reducedW_eq_linScalarFwd, reducedW_eq_linScalarFwd]
  have h := abs_linScalarFwd_forcing_diff_le (hμ.const_mul 4) (hb₁.const_mul 4) (hb₂.const_mul 4)
    (M := 4 * M) (show 0 < 4 * δμ by positivity) hδb (by positivity) ht
    (fun u hu ↦ by linarith [hμ_lo u hu]) (fun τ hτ ↦ by
      rw [show 4 * b₁ τ - 4 * b₂ τ = 4 * (b₁ τ - b₂ τ) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hb_diff τ hτ]) wStar
  simpa only [show 2 * (4 * M) = 8 * M by ring] using h

/-- Exponential insensitivity of `movingBranch` to transient graph differences in `b`. -/
theorem abs_movingBranch_graph_diff_le {μ b₁ b₂ : ℝ → ℝ} (hμ : Continuous μ) (hb₁ : Continuous b₁)
    (hb₂ : Continuous b₂) {T δμ μMax bMin δb M t : ℝ} (ht : T ≤ t) (hδμ : 0 < δμ) (hμMax : 0 < μMax)
    (hbMin : 0 < bMin) (hδb : 0 < δb) (hM : 0 ≤ M) (hμ_lo : ∀ u ∈ Icc T t, δμ ≤ μ u)
    (hμ_hi : ∀ u ∈ Icc T t, μ u ≤ μMax) (hb₁_lo : ∀ u ∈ Icc T t, bMin ≤ b₁ u)
    (hb₂_lo : ∀ u ∈ Icc T t, bMin ≤ b₂ u)
    (hb_diff : ∀ τ ∈ Icc T t, |b₁ τ - b₂ τ| ≤ M * Real.exp (-δb * (τ - T)))
    {wStar : ℝ} (hwStar : 0 < wStar) :
    |movingBranch μ b₁ T wStar t - movingBranch μ b₂ T wStar t| ≤
      ((2 * M / min (4 * δμ) δb) * (min wStar (bMin / μMax)) ^ (-(5 / 4 : ℝ))) *
        Real.exp (-(min (4 * δμ) δb / 2) * (t - T)) := by
  let w₀ : ℝ := min wStar (bMin / μMax)
  have hw₀ : 0 < w₀ := lt_min hwStar (div_pos hbMin hμMax)
  have hμ_nn : ∀ u ∈ Icc T t, 0 ≤ μ u := fun u hu ↦ hδμ.le.trans (hμ_lo u hu)
  have h1 := reducedW_ge_min hμ hb₁ (wT := wStar) ht hμMax hbMin.le hμ_nn hμ_hi hb₁_lo
  have h2 := reducedW_ge_min hμ hb₂ (wT := wStar) ht hμMax hbMin.le hμ_nn hμ_hi hb₂_lo
  have hr_pos : 0 < min (4 * δμ) δb := lt_min (by positivity) hδb
  rw [movingBranch_apply, movingBranch_apply]
  calc |reducedW μ b₁ T wStar t ^ (-(1 / 4 : ℝ)) - reducedW μ b₂ T wStar t ^ (-(1 / 4 : ℝ))|
      ≤ (1 / 4) * w₀ ^ (-(5 / 4 : ℝ)) * |reducedW μ b₁ T wStar t - reducedW μ b₂ T wStar t| :=
        abs_rpow_neg_quarter_sub_le hw₀ h1 h2
    _ ≤ (1 / 4) * w₀ ^ (-(5 / 4 : ℝ)) *
          ((8 * M / min (4 * δμ) δb) * Real.exp (-(min (4 * δμ) δb / 2) * (t - T))) :=
        mul_le_mul_of_nonneg_left
          (abs_reducedW_graph_diff_le hμ hb₁ hb₂ hδμ hδb hM ht hμ_lo hb_diff wStar) (by positivity)
    _ = ((2 * M / min (4 * δμ) δb) * w₀ ^ (-(5 / 4 : ℝ))) *
          Real.exp (-(min (4 * δμ) δb / 2) * (t - T)) := by field_simp [hr_pos.ne']; ring

/-- Exponential insensitivity of `movingBranch` to admissible graph initializations `a₃(T)`. -/
theorem abs_movingBranch_a3Forward_diff_le {κ K : ℝ} {p μ : ℝ → ℝ} (hp : Continuous p)
    (hμ : Continuous μ) {T δμ μMax δq bMin t : ℝ} (ht : T ≤ t) (hδμ : 0 < δμ) (hμMax : 0 < μMax)
    (hδq : 0 < δq) (hbMin : 0 < bMin) (hμ_lo : ∀ u ∈ Icc T t, δμ ≤ μ u)
    (hμ_hi : ∀ u ∈ Icc T t, μ u ≤ μMax) (hq_lo : ∀ u ∈ Icc T t, δq ≤ 4 * p u - κ)
    {aT₁ aT₂ wStar : ℝ} (hwStar : 0 < wStar)
    (hb₁_lo : ∀ u ∈ Icc T t, bMin ≤ reducedCoeffB K (a3Forward κ K p T aT₁) u)
    (hb₂_lo : ∀ u ∈ Icc T t, bMin ≤ reducedCoeffB K (a3Forward κ K p T aT₂) u) :
    |movingBranch μ (reducedCoeffB K (a3Forward κ K p T aT₁)) T wStar t -
        movingBranch μ (reducedCoeffB K (a3Forward κ K p T aT₂)) T wStar t| ≤
      ((2 * (|K| * |aT₁ - aT₂|) / min (4 * δμ) δq) *
          (min wStar (bMin / μMax)) ^ (-(5 / 4 : ℝ))) *
        Real.exp (-(min (4 * δμ) δq / 2) * (t - T)) := by
  have ha1 : Continuous (a3Forward κ K p T aT₁) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_a3Forward hp T aT₁ s).continuousAt
  have ha2 : Continuous (a3Forward κ K p T aT₂) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_a3Forward hp T aT₂ s).continuousAt
  refine abs_movingBranch_graph_diff_le hμ (continuous_reducedCoeffB ha1)
    (continuous_reducedCoeffB ha2) ht hδμ hμMax hbMin hδq (by positivity)
    hμ_lo hμ_hi hb₁_lo hb₂_lo (fun τ hτ ↦ ?_) hwStar
  rw [reducedCoeffB_apply, reducedCoeffB_apply, show -K * a3Forward κ K p T aT₁ τ -
    -K * a3Forward κ K p T aT₂ τ = -K * (a3Forward κ K p T aT₁ τ - a3Forward κ K p T aT₂ τ) by
      ring, abs_mul, abs_neg]
  calc |K| * |a3Forward κ K p T aT₁ τ - a3Forward κ K p T aT₂ τ|
      ≤ |K| * (Real.exp (-δq * (τ - T)) * |aT₁ - aT₂|) := mul_le_mul_of_nonneg_left
        (abs_a3Forward_diff_le hp hτ.1 (fun u hu ↦ hq_lo u ⟨hu.1, hu.2.trans hτ.2⟩) aT₁ aT₂)
        (abs_nonneg K)
    _ = (|K| * |aT₁ - aT₂|) * Real.exp (-δq * (τ - T)) := by ring

/-- Long-time convergence of `reducedW` to the asymptotic equilibrium `bLim / μLim`. -/
theorem tendsto_reducedW_atTop {μ b : ℝ → ℝ} {μLim bLim : ℝ} (hμ : Continuous μ)
    (hb : Continuous b) (hμ_lim : Tendsto μ atTop (𝓝 μLim)) (hμLim : 0 < μLim)
    (hb_lim : Tendsto b atTop (𝓝 bLim)) (T wT : ℝ) :
    Tendsto (reducedW μ b T wT) atTop (𝓝 (bLim / μLim)) := by
  rw [show reducedW μ b T wT = linScalarFwd (fun s ↦ 4 * μ s) (fun τ ↦ 4 * b τ) T wT from
    funext (reducedW_eq_linScalarFwd μ b T wT)]
  simpa only [show (4 * bLim) / (4 * μLim) = bLim / μLim by field_simp] using
    tendsto_linScalarFwd_atTop (hμ.const_mul 4) (hb.const_mul 4)
      (hμ_lim.const_mul 4) (by positivity) (hb_lim.const_mul 4) T wT

/-- Long-time convergence of the positive moving branch `ρ(t)` to `(μLim / bLim)^(1/4)`. -/
theorem tendsto_movingBranch_atTop {μ b : ℝ → ℝ} {μLim bLim : ℝ} (hμ : Continuous μ)
    (hb : Continuous b) (hμ_lim : Tendsto μ atTop (𝓝 μLim)) (hμLim : 0 < μLim)
    (hb_lim : Tendsto b atTop (𝓝 bLim)) (hbLim : 0 < bLim) (T wStar : ℝ) :
    Tendsto (movingBranch μ b T wStar) atTop (𝓝 ((μLim / bLim) ^ (1 / 4 : ℝ))) := by
  have hw := tendsto_reducedW_atTop hμ hb hμ_lim hμLim hb_lim T wStar
  have heq : (bLim / μLim) ^ (-(1 / 4 : ℝ)) = (μLim / bLim) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_neg (div_pos hbLim hμLim).le, ← Real.inv_rpow (div_pos hbLim hμLim).le, inv_div]
  rw [movingBranch_def, ← heq]; exact hw.rpow_const (Or.inl (div_pos hbLim hμLim).ne')

/-- Long-time convergence of the negative moving branch `-ρ(t)` to `-(μLim / bLim)^(1/4)`. -/
theorem tendsto_neg_movingBranch_atTop {μ b : ℝ → ℝ} {μLim bLim : ℝ} (hμ : Continuous μ)
    (hb : Continuous b) (hμ_lim : Tendsto μ atTop (𝓝 μLim)) (hμLim : 0 < μLim)
    (hb_lim : Tendsto b atTop (𝓝 bLim)) (hbLim : 0 < bLim) (T wStar : ℝ) :
    Tendsto (fun t ↦ -movingBranch μ b T wStar t) atTop (𝓝 (-((μLim / bLim) ^ (1 / 4 : ℝ)))) :=
  (tendsto_movingBranch_atTop hμ hb hμ_lim hμLim hb_lim hbLim T wStar).neg

/-- Any two moving branches converge toward each other as `t → ∞`. -/
theorem tendsto_movingBranch_diff_atTop {μ b : ℝ → ℝ} {μLim bLim : ℝ} (hμ : Continuous μ)
    (hb : Continuous b) (hμ_lim : Tendsto μ atTop (𝓝 μLim)) (hμLim : 0 < μLim)
    (hb_lim : Tendsto b atTop (𝓝 bLim)) (hbLim : 0 < bLim) (T w₁ w₂ : ℝ) :
    Tendsto (fun t ↦ movingBranch μ b T w₁ t - movingBranch μ b T w₂ t) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_movingBranch_atTop hμ hb hμ_lim hμLim hb_lim hbLim T w₁).sub
      (tendsto_movingBranch_atTop hμ hb hμ_lim hμLim hb_lim hbLim T w₂)

/-- Long-time convergence of the KPO reduced moving branch to
`((pMax - κ/2) * (4 pMax - κ) / K^2)^(1/4)`. -/
theorem tendsto_movingBranch_kpo_atTop {κ K pMax : ℝ} {p : ℝ → ℝ} (hκ : 0 ≤ κ)
    (hp : Continuous p) (hlim : Tendsto p atTop (𝓝 pMax)) (hpMax : κ / 2 < pMax)
    (hK : 0 < K) (T₀ aT₀ T wStar : ℝ) :
    Tendsto (movingBranch (reducedCoeffMu κ p)
        (reducedCoeffB K (a3Forward κ K p T₀ aT₀)) T wStar)
      atTop (𝓝 (((pMax - κ / 2) * (4 * pMax - κ) / K ^ 2) ^ (1 / 4 : ℝ))) := by
  obtain ⟨hμ_lim, hb_lim, _⟩ := exists_lateTime_pos_reducedCoeffs hκ hp hlim hpMax hK T₀ aT₀
  have ha3_cont : Continuous (a3Forward κ K p T₀ aT₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_a3Forward hp T₀ aT₀ s).continuousAt
  have hdiv : (pMax - κ / 2) / (K ^ 2 / (4 * pMax - κ)) =
      (pMax - κ / 2) * (4 * pMax - κ) / K ^ 2 := by rw [div_div_eq_mul_div]
  simpa only [hdiv] using tendsto_movingBranch_atTop (continuous_reducedCoeffMu hp)
    (continuous_reducedCoeffB ha3_cont) hμ_lim (sub_pos.mpr hpMax) hb_lim
    (div_pos (sq_pos_of_pos hK) (by linarith)) T wStar

end ReducedBranches

/-! ### 5. Instantaneous Frozen-Time Algebraic Roots of the Reduced Equation -/

section FrozenReducedRoots

/-- Instantaneous frozen-time algebraic root `x_eq^red(t) = (μ(t) / b(t))^(1/4)`. -/
noncomputable def reducedFrozenRoot (μ b : ℝ → ℝ) (t : ℝ) : ℝ := (μ t / b t) ^ (1 / 4 : ℝ)

/-- Defining function equation for `reducedFrozenRoot`. -/
theorem reducedFrozenRoot_def (μ b : ℝ → ℝ) :
    reducedFrozenRoot μ b = fun t ↦ (μ t / b t) ^ (1 / 4 : ℝ) := by unfold reducedFrozenRoot; rfl

/-- Applied evaluation formula for `reducedFrozenRoot`. -/
@[simp]
theorem reducedFrozenRoot_apply (μ b : ℝ → ℝ) (t : ℝ) :
    reducedFrozenRoot μ b t = (μ t / b t) ^ (1 / 4 : ℝ) := by unfold reducedFrozenRoot; rfl

/-- Positivity of `reducedFrozenRoot μ b t` when `μ(t) > 0` and `b(t) > 0`. -/
theorem reducedFrozenRoot_pos {μ b : ℝ → ℝ} {t : ℝ} (hμ : 0 < μ t) (hb : 0 < b t) :
    0 < reducedFrozenRoot μ b t := by
  rw [reducedFrozenRoot_apply]; exact Real.rpow_pos_of_pos (div_pos hμ hb) _

/-- `reducedFrozenRoot μ b t` zeros `reducedQuinticRHS` when `μ(t) ≥ 0` and `b(t) > 0`. -/
theorem reducedQuinticRHS_reducedFrozenRoot {μ b : ℝ → ℝ} {t : ℝ} (hμ : 0 ≤ μ t)
    (hb : 0 < b t) : reducedQuinticRHS μ b t (reducedFrozenRoot μ b t) = 0 := by
  rw [reducedQuinticRHS_apply, reducedFrozenRoot_apply]
  have h4 : ((μ t / b t) ^ (1 / 4 : ℝ)) ^ 4 = μ t / b t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hμ hb.le)]; norm_num
  have h5 : ((μ t / b t) ^ (1 / 4 : ℝ)) ^ 5 =
      (μ t / b t) ^ (1 / 4 : ℝ) * ((μ t / b t) ^ (1 / 4 : ℝ)) ^ 4 := by ring
  rw [h5, h4, show b t * ((μ t / b t) ^ (1 / 4 : ℝ) * (μ t / b t)) =
    (μ t / b t) ^ (1 / 4 : ℝ) * (b t * (μ t / b t)) by ring, mul_div_cancel₀ _ hb.ne']; ring

/-- `-reducedFrozenRoot μ b t` also zeros `reducedQuinticRHS`. -/
theorem reducedQuinticRHS_neg_reducedFrozenRoot {μ b : ℝ → ℝ} {t : ℝ} (hμ : 0 ≤ μ t)
    (hb : 0 < b t) : reducedQuinticRHS μ b t (-reducedFrozenRoot μ b t) = 0 := by
  rw [reducedQuinticRHS_neg, reducedQuinticRHS_reducedFrozenRoot hμ hb, neg_zero]

/-- Complete classification of instantaneous roots of `reducedQuinticRHS` for
`μ(t) > 0` and `b(t) > 0`. -/
theorem reducedQuinticRHS_eq_zero_iff {μ b : ℝ → ℝ} {t x : ℝ} (hμ : 0 < μ t) (hb : 0 < b t) :
    reducedQuinticRHS μ b t x = 0 ↔
      x = 0 ∨ x = reducedFrozenRoot μ b t ∨ x = -reducedFrozenRoot μ b t := by
  constructor
  · intro h; rw [reducedQuinticRHS_apply] at h
    rcases mul_eq_zero.mp (show x * (μ t - b t * x ^ 4) = 0 by linarith) with rfl | hx4
    · exact Or.inl rfl
    · right
      have hx4_eq : x ^ 4 = μ t / b t := by rw [eq_div_iff hb.ne']; linarith
      have habs : |x| = reducedFrozenRoot μ b t := by
        have heq : x ^ 4 = |x| ^ 4 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring
        rw [reducedFrozenRoot_apply, ← hx4_eq, heq, ← Real.rpow_natCast |x| 4,
          ← Real.rpow_mul (abs_nonneg x)]; norm_num
      rcases le_or_gt 0 x with hx_nn | hx_neg
      · left; rwa [abs_of_nonneg hx_nn] at habs
      · right; rw [abs_of_neg hx_neg] at habs; linarith
  · rintro (rfl | rfl | rfl)
    exacts [reducedQuinticRHS_zero μ b t, reducedQuinticRHS_reducedFrozenRoot hμ.le hb,
      reducedQuinticRHS_neg_reducedFrozenRoot hμ.le hb]

/-- `reducedFrozenRoot` is NOT a solution of the nonautonomous reduced ODE when
`(μ / b)'(t) ≠ 0`. -/
theorem not_hasDerivAt_reducedFrozenRoot_of_deriv_ne_zero {μ b : ℝ → ℝ} {t d : ℝ}
    (hμ : 0 < μ t) (hb : 0 < b t) (hd : HasDerivAt (fun s ↦ μ s / b s) d t) (hd_ne : d ≠ 0) :
    ¬ HasDerivAt (reducedFrozenRoot μ b)
        (reducedQuinticRHS μ b t (reducedFrozenRoot μ b t)) t := by
  intro hsol; rw [reducedQuinticRHS_reducedFrozenRoot hμ.le hb] at hsol
  have hpow4_0 : HasDerivAt (fun s ↦ (reducedFrozenRoot μ b s) ^ 4) 0 t := by
    simpa only [Function.comp_def, mul_zero] using
      (hasDerivAt_pow 4 (reducedFrozenRoot μ b t)).comp t hsol
  have hpow4_eq : (fun s ↦ (reducedFrozenRoot μ b s) ^ 4) =ᶠ[𝓝 t] fun s ↦ μ s / b s := by
    filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds (div_pos hμ hb))] with s hs
    rw [reducedFrozenRoot_apply, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  exact hd_ne ((hd.congr_of_eventuallyEq hpow4_eq).unique hpow4_0)

/-- Quotient-rule form: `reducedFrozenRoot` is not a reduced ODE solution when `μ' b - μ b' ≠ 0`. -/
theorem not_solution_reducedFrozenRoot {μ b : ℝ → ℝ} {t dμ db : ℝ} (hμ : 0 < μ t) (hb : 0 < b t)
    (hdμ : HasDerivAt μ dμ t) (hdb : HasDerivAt b db t) (hne : dμ * b t - μ t * db ≠ 0) :
    ¬ HasDerivAt (reducedFrozenRoot μ b)
        (reducedQuinticRHS μ b t (reducedFrozenRoot μ b t)) t :=
  not_hasDerivAt_reducedFrozenRoot_of_deriv_ne_zero hμ hb (hdμ.div hdb hb.ne')
    (div_ne_zero hne (pow_ne_zero 2 hb.ne'))

/-- Symmetric form: `-reducedFrozenRoot` is not a reduced ODE solution when `μ' b - μ b' ≠ 0`. -/
theorem not_solution_neg_reducedFrozenRoot {μ b : ℝ → ℝ} {t dμ db : ℝ}
    (hμ : 0 < μ t) (hb : 0 < b t) (hdμ : HasDerivAt μ dμ t) (hdb : HasDerivAt b db t)
    (hne : dμ * b t - μ t * db ≠ 0) :
    ¬ HasDerivAt (fun s ↦ -reducedFrozenRoot μ b s)
        (reducedQuinticRHS μ b t (-reducedFrozenRoot μ b t)) t := by
  intro hneg
  rw [reducedQuinticRHS_neg, reducedQuinticRHS_reducedFrozenRoot hμ.le hb, neg_zero] at hneg
  refine not_solution_reducedFrozenRoot hμ hb hdμ hdb hne ?_
  rw [reducedQuinticRHS_reducedFrozenRoot hμ.le hb]
  exact (hneg.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (neg_neg _).symm)).congr_deriv (by simp)

/-- Long-time convergence of `reducedFrozenRoot` to `(μLim / bLim)^(1/4)`. -/
theorem tendsto_reducedFrozenRoot_atTop {μ b : ℝ → ℝ} {μLim bLim : ℝ}
    (hμ_lim : Tendsto μ atTop (𝓝 μLim)) (hb_lim : Tendsto b atTop (𝓝 bLim)) (hbLim : 0 < bLim) :
    Tendsto (reducedFrozenRoot μ b) atTop (𝓝 ((μLim / bLim) ^ (1 / 4 : ℝ))) := by
  have hrpow : ContinuousAt (fun u : ℝ ↦ u ^ (1 / 4 : ℝ)) (μLim / bLim) :=
    continuousAt_id.rpow_const (Or.inr (by norm_num))
  rw [reducedFrozenRoot_def]
  exact (hrpow.tendsto.comp (hμ_lim.div hb_lim hbLim.ne')).congr fun t ↦ by simp [Pi.div_apply]

/-- Both `movingBranch` and `reducedFrozenRoot` approach `(μLim / bLim)^(1/4)`, so their difference
vanishes as `t → ∞`. -/
theorem tendsto_movingBranch_sub_reducedFrozenRoot_atTop {μ b : ℝ → ℝ} {μLim bLim : ℝ}
    (hμ : Continuous μ) (hb : Continuous b) (hμ_lim : Tendsto μ atTop (𝓝 μLim)) (hμLim : 0 < μLim)
    (hb_lim : Tendsto b atTop (𝓝 bLim)) (hbLim : 0 < bLim) (T wStar : ℝ) :
    Tendsto (fun t ↦ movingBranch μ b T wStar t - reducedFrozenRoot μ b t) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_movingBranch_atTop hμ hb hμ_lim hμLim hb_lim hbLim T wStar).sub
      (tendsto_reducedFrozenRoot_atTop hμ_lim hb_lim hbLim)

end FrozenReducedRoots

end Papers.arxiv_2604_24042
