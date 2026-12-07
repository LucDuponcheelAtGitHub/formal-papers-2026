module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2604_02518.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Viscosity Solutions of the Singular Integro-Differential Equation

Integro-differential operator $\mathcal{L}$ on $C^2((0, \infty)) \cap C_b([0, \infty))$, upper and
lower semicontinuous envelopes $w^*$ and $w_*$ on $[0, \infty)$, one-sided touching conditions,
viscosity subsolutions, supersolutions, and solutions (`\label{def:viscosity_sol}`), boundary value
problem viscosity solutions (`\label{def:viscosity_bvp_sol}`), and classical $C^2$ consistency.

## Main declarations

* `Papers.«arxiv-2604.02518».IsTestFunction`, `Papers.«arxiv-2604.02518».ideOperator`,
  `Papers.«arxiv-2604.02518».ideOperator_eq_sub_lam`,
  `Papers.«arxiv-2604.02518».continuousOn_ideOperator`.
* `Papers.«arxiv-2604.02518».uscEnv`, `Papers.«arxiv-2604.02518».lscEnv`,
  `Papers.«arxiv-2604.02518».lscEnv_le_apply`, `Papers.«arxiv-2604.02518».apply_le_uscEnv`,
  `Papers.«arxiv-2604.02518».upperSemicontinuousOn_uscEnv`,
  `Papers.«arxiv-2604.02518».lowerSemicontinuousOn_lscEnv`,
  `Papers.«arxiv-2604.02518».continuousOn_of_uscEnv_le_lscEnv`,
  `Papers.«arxiv-2604.02518».exists_seq_tendsto_uscEnv`,
  `Papers.«arxiv-2604.02518».exists_seq_tendsto_lscEnv`.
* `Papers.«arxiv-2604.02518».IsViscositySubsolution`,
  `Papers.«arxiv-2604.02518».IsViscositySupersolution`,
  `Papers.«arxiv-2604.02518».IsViscositySolution`,
  `Papers.«arxiv-2604.02518».isViscositySolution_of_classical`,
  `Papers.«arxiv-2604.02518».SatisfiesBoundaryConditions`,
  `Papers.«arxiv-2604.02518».IsViscosityBVPSolution`.

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:viscosity_definition}`):
  - `\label{eq:boundary_conditions}`: `SatisfiesBoundaryConditions`.
  - `\label{def:viscosity_sol}`: `IsViscositySubsolution`, `IsViscositySupersolution`,
    `IsViscositySolution`.
  - Remark 2: `isViscositySolution_of_classical`.
  - `\label{def:viscosity_bvp_sol}`: `IsViscosityBVPSolution`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_02518

/-- Admissible test function class `C^2((0, ∞)) ∩ C_b([0, ∞))` for the integro-differential
operator `ideOperator`. -/
def IsTestFunction (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Ioi 0) ∧ ContinuousOn φ (Ici 0) ∧
    ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |φ x| ≤ M

/-- Definitional unfolding of `IsTestFunction`. -/
theorem isTestFunction_def (φ : ℝ → ℝ) :
    IsTestFunction φ =
      (ContDiffOn ℝ 2 φ (Ioi 0) ∧ ContinuousOn φ (Ici 0) ∧
        ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |φ x| ≤ M) := by
  rw [IsTestFunction]

/-- Constant functions are admissible test functions. -/
theorem isTestFunction_const (k : ℝ) : IsTestFunction (fun _ ↦ k) :=
  ⟨contDiffOn_const, continuousOn_const, ⟨|k|, fun _ _ ↦ le_rfl⟩⟩

/-- Sum of two admissible test functions is an admissible test function. -/
theorem IsTestFunction.add {φ ψ : ℝ → ℝ} (hφ : IsTestFunction φ) (hψ : IsTestFunction ψ) :
    IsTestFunction (fun x ↦ φ x + ψ x) := by
  rcases hφ with ⟨hφ2, hφc, M₁, hM₁⟩
  rcases hψ with ⟨hψ2, hψc, M₂, hM₂⟩
  refine ⟨hφ2.add hψ2, hφc.add hψc, ⟨M₁ + M₂, fun x hx ↦ ?_⟩⟩
  exact (abs_add_le _ _).trans (add_le_add (hM₁ x hx) (hM₂ x hx))

/-- Scalar multiple of an admissible test function is an admissible test function. -/
theorem IsTestFunction.const_mul {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (k : ℝ) :
    IsTestFunction (fun x ↦ k * φ x) := by
  rcases hφ with ⟨hφ2, hφc, M, hM⟩
  refine ⟨contDiffOn_const.mul hφ2, continuousOn_const.mul hφc, ⟨|k| * M, fun x hx ↦ ?_⟩⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg k)

/-- Difference of two admissible test functions is an admissible test function. -/
theorem IsTestFunction.sub {φ ψ : ℝ → ℝ} (hφ : IsTestFunction φ) (hψ : IsTestFunction ψ) :
    IsTestFunction (fun x ↦ φ x - ψ x) := by
  simpa [sub_eq_add_neg] using hφ.add (hψ.const_mul (-1))

/-- Linear integro-differential operator
`L φ(u) = (σ^2 u^2 / 2) φ''(u) + (a u - c) φ'(u) + λ ∫_{(0, ∞)} (φ(u + y) - φ(u)) dF(y)`. -/
def ideOperator (p : ModelParams) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv φ) u + (p.a * u - p.c) * deriv φ u +
    p.lam * ∫ y in Ioi (0 : ℝ), (φ (u + y) - φ u) ∂p.jumpMeasure

/-- Definitional unfolding of `ideOperator`. -/
theorem ideOperator_def (p : ModelParams) (φ : ℝ → ℝ) (u : ℝ) :
    ideOperator p φ u =
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv φ) u + (p.a * u - p.c) * deriv φ u +
        p.lam * ∫ y in Ioi (0 : ℝ), (φ (u + y) - φ u) ∂p.jumpMeasure := by
  rw [ideOperator]

/-- The jump measure restricts to a probability measure on `(0, ∞)`. -/
theorem jumpMeasure_Ioi_eq_one (p : ModelParams) :
    p.jumpMeasure (Ioi (0 : ℝ)) = 1 := by
  have hcompl : (Iic (0 : ℝ))ᶜ = Ioi (0 : ℝ) := Set.compl_Iic
  rw [← hcompl, prob_compl_eq_one_sub measurableSet_Iic, p.jumpMeasure_nonpos_eq_zero]
  simp

/-- Any bounded function on `[0, ∞)` that is continuous on `[0, ∞)` is integrable on `(0, ∞)`
against `p.jumpMeasure`. -/
theorem integrableOn_Ioi_of_continuousOn_bdd (p : ModelParams) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) {M : ℝ} (hM : ∀ x : ℝ, 0 ≤ x → |g x| ≤ M) :
    IntegrableOn g (Ioi (0 : ℝ)) p.jumpMeasure := by
  have hmeas : AEStronglyMeasurable g (p.jumpMeasure.restrict (Ioi 0)) :=
    (hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.of_bound hmeas (max 0 M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs]
  exact (hM y (le_of_lt hy)).trans (le_max_right 0 M)

/-- Separated zero-order form of `ideOperator` for admissible test functions on `[0, ∞)`:
`L φ(u) = (σ^2 u^2 / 2) φ''(u) + (a u - c) φ'(u) - λ φ(u) + λ ∫_{(0, ∞)} φ(u + y) dF(y)`. -/
theorem ideOperator_eq_sub_lam (p : ModelParams) {φ : ℝ → ℝ} (hφ : IsTestFunction φ)
    {u : ℝ} (hu : 0 ≤ u) :
    ideOperator p φ u =
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv φ) u + (p.a * u - p.c) * deriv φ u -
        p.lam * φ u + p.lam * ∫ y in Ioi (0 : ℝ), φ (u + y) ∂p.jumpMeasure := by
  rcases hφ with ⟨_, hφc, M, hM⟩
  have hshift_cont : ContinuousOn (fun y : ℝ ↦ φ (u + y)) (Ici 0) :=
    hφc.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦
      mem_Ici.mpr (add_nonneg hu hy)
  have hint1 : IntegrableOn (fun y : ℝ ↦ φ (u + y)) (Ioi (0 : ℝ)) p.jumpMeasure :=
    integrableOn_Ioi_of_continuousOn_bdd p hshift_cont fun y hy ↦ hM (u + y) (add_nonneg hu hy)
  have hint2 : IntegrableOn (fun _ : ℝ ↦ φ u) (Ioi (0 : ℝ)) p.jumpMeasure :=
    integrableOn_Ioi_of_continuousOn_bdd p continuousOn_const fun _ _ ↦ hM u hu
  rw [ideOperator_def, integral_sub hint1 hint2, integral_const]
  have hreal : (p.jumpMeasure.restrict (Ioi (0 : ℝ))).real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, jumpMeasure_Ioi_eq_one p]
    simp
  rw [hreal, smul_eq_mul, one_mul]
  ring

/-- Continuity of `ideOperator p φ` on `(0, ∞)` for any admissible test function `φ`. -/
theorem continuousOn_ideOperator (p : ModelParams) {φ : ℝ → ℝ} (hφ : IsTestFunction φ) :
    ContinuousOn (ideOperator p φ) (Ioi (0 : ℝ)) := by
  rcases hφ with ⟨hφ2, hφc, M, hM⟩
  have hord : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hd1 : ContinuousOn (deriv φ) (Ioi 0) :=
    (hφ2.deriv_of_isOpen isOpen_Ioi hord).continuousOn
  have hd2 : ContinuousOn (deriv (deriv φ)) (Ioi 0) :=
    ((hφ2.deriv_of_isOpen isOpen_Ioi hord).deriv_of_isOpen isOpen_Ioi
      (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn
  have h_int_cont : ContinuousOn (fun u : ℝ ↦ ∫ y in Ioi (0 : ℝ), (φ (u + y) - φ u) ∂p.jumpMeasure)
      (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated
      (F := fun (u : Ioi (0 : ℝ)) (y : ℝ) ↦ φ ((u : ℝ) + y) - φ (u : ℝ))
      (bound := fun _ ↦ 2 * M) ?_ ?_ ?_ ?_
    · intro u
      have hsub_cont : ContinuousOn (fun y : ℝ ↦ φ ((u : ℝ) + y) - φ (u : ℝ)) (Ici 0) :=
        (hφc.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦
          mem_Ici.mpr (add_nonneg (le_of_lt u.2) hy)).sub continuousOn_const
      exact (hsub_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · intro u
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs]
      calc |φ ((u : ℝ) + y) - φ (u : ℝ)|
          ≤ |φ ((u : ℝ) + y)| + |φ (u : ℝ)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM _ (add_nonneg (le_of_lt u.2) (le_of_lt hy)))
              (hM _ (le_of_lt u.2))
        _ = 2 * M := by ring
    · exact integrableOn_const (hs := measure_ne_top p.jumpMeasure _) (hC := ENNReal.coe_ne_top)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have h1 : Continuous (fun u : Ioi (0 : ℝ) ↦ φ ((u : ℝ) + y)) := by
        refine hφc.comp_continuous (continuous_subtype_val.add continuous_const) fun u ↦ ?_
        exact mem_Ici.mpr (add_nonneg (le_of_lt u.2) (le_of_lt hy0))
      have h2 : Continuous (fun u : Ioi (0 : ℝ) ↦ φ (u : ℝ)) :=
        hφc.comp_continuous continuous_subtype_val fun u ↦ mem_Ici.mpr (le_of_lt u.2)
      exact h1.sub h2
  have h1 : ContinuousOn (fun u : ℝ ↦ (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv φ) u) (Ioi 0) :=
    ((continuous_const.mul (continuous_pow 2)).div_const 2).continuousOn.mul hd2
  have h2 : ContinuousOn (fun u : ℝ ↦ (p.a * u - p.c) * deriv φ u) (Ioi 0) :=
    ((continuous_const.mul continuous_id).sub continuous_const).continuousOn.mul hd1
  have h_eq : ideOperator p φ = fun u : ℝ ↦
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv φ) u + (p.a * u - p.c) * deriv φ u +
        p.lam * ∫ y in Ioi (0 : ℝ), (φ (u + y) - φ u) ∂p.jumpMeasure :=
    funext (ideOperator_def p φ)
  rw [h_eq]
  exact (h1.add h2).add (continuousOn_const.mul h_int_cont)

/-- Upper semicontinuous envelope `w^*(x) = limsup_{y → x, y ≥ 0} w(y)` on `[0, ∞)`. -/
def uscEnv (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.limsup w (𝓝[Ici 0] x)

/-- Definitional unfolding of `uscEnv`. -/
theorem uscEnv_def (w : ℝ → ℝ) (x : ℝ) :
    uscEnv w x = Filter.limsup w (𝓝[Ici 0] x) := by
  rw [uscEnv]

/-- Pointwise evaluation of `uscEnv`. -/
@[simp, grind =]
theorem uscEnv_apply (w : ℝ → ℝ) (x : ℝ) :
    uscEnv w x = Filter.limsup w (𝓝[Ici 0] x) := by
  rw [uscEnv_def]

/-- Lower semicontinuous envelope `w_*(x) = liminf_{y → x, y ≥ 0} w(y)` on `[0, ∞)`. -/
def lscEnv (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.liminf w (𝓝[Ici 0] x)

/-- Definitional unfolding of `lscEnv`. -/
theorem lscEnv_def (w : ℝ → ℝ) (x : ℝ) :
    lscEnv w x = Filter.liminf w (𝓝[Ici 0] x) := by
  rw [lscEnv]

/-- Pointwise evaluation of `lscEnv`. -/
@[simp, grind =]
theorem lscEnv_apply (w : ℝ → ℝ) (x : ℝ) :
    lscEnv w x = Filter.liminf w (𝓝[Ici 0] x) := by
  rw [lscEnv_def]

private lemma isBoundedUnder_le_nhdsWithin_Ici {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) (x : ℝ) :
    IsBoundedUnder (· ≤ ·) (𝓝[Ici 0] x) w := by
  refine ⟨M, eventually_map.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (le_abs_self _).trans (hM y hy)

private lemma isBoundedUnder_ge_nhdsWithin_Ici {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) (x : ℝ) :
    IsBoundedUnder (· ≥ ·) (𝓝[Ici 0] x) w := by
  refine ⟨-M, eventually_map.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  linarith [(neg_le_abs _).trans (hM y hy)]

/-- For any bounded function `w` on `[0, ∞)` and `x ≥ 0`, `w(x) ≤ w^*(x)`. -/
theorem apply_le_uscEnv {w : ℝ → ℝ} {M : ℝ} (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    w x ≤ uscEnv w x := by
  have hfreq : ∃ᶠ y in 𝓝[Ici 0] x, w x ≤ w y :=
    fun hev ↦ hev.self_of_nhdsWithin hx le_rfl
  rw [uscEnv_apply]
  exact Filter.le_limsup_of_frequently_le hfreq (isBoundedUnder_le_nhdsWithin_Ici hM x)

/-- For any bounded function `w` on `[0, ∞)` and `x ≥ 0`, `w_*(x) ≤ w(x)`. -/
theorem lscEnv_le_apply {w : ℝ → ℝ} {M : ℝ} (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    lscEnv w x ≤ w x := by
  have hfreq : ∃ᶠ y in 𝓝[Ici 0] x, w y ≤ w x :=
    fun hev ↦ hev.self_of_nhdsWithin hx le_rfl
  rw [lscEnv_apply]
  exact Filter.liminf_le_of_frequently_le hfreq (isBoundedUnder_ge_nhdsWithin_Ici hM x)

/-- Ordering `w_*(x) ≤ w^*(x)` for any bounded function `w` on `[0, ∞)` at `x ≥ 0`. -/
theorem lscEnv_le_uscEnv {w : ℝ → ℝ} {M : ℝ} (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    lscEnv w x ≤ uscEnv w x :=
  (lscEnv_le_apply hM hx).trans (apply_le_uscEnv hM hx)

/-- Bound `|w^*(x)| ≤ M` inherited from `|w(y)| ≤ M` on `[0, ∞)`. -/
theorem abs_uscEnv_le {w : ℝ → ℝ} {M : ℝ} (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    |uscEnv w x| ≤ M := by
  have hne : (𝓝[Ici (0 : ℝ)] x).NeBot := nhdsWithin_Ici_neBot hx
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -M ≤ w x := by linarith [(neg_le_abs (w x)).trans (hM x hx)]
    exact h1.trans (apply_le_uscEnv hM hx)
  · rw [uscEnv_apply]
    refine Filter.limsup_le_of_le (isBoundedUnder_ge_nhdsWithin_Ici hM x).isCoboundedUnder_le ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (le_abs_self _).trans (hM y hy)

/-- Bound `|w_*(x)| ≤ M` inherited from `|w(y)| ≤ M` on `[0, ∞)`. -/
theorem abs_lscEnv_le {w : ℝ → ℝ} {M : ℝ} (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    |lscEnv w x| ≤ M := by
  have hne : (𝓝[Ici (0 : ℝ)] x).NeBot := nhdsWithin_Ici_neBot hx
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [lscEnv_apply]
    refine Filter.le_liminf_of_le (isBoundedUnder_le_nhdsWithin_Ici hM x).isCoboundedUnder_ge ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    linarith [(neg_le_abs (w y)).trans (hM y hy)]
  · exact (lscEnv_le_apply hM hx).trans ((le_abs_self _).trans (hM x hx))

/-- `uscEnv w` is upper semicontinuous on `[0, ∞)` when `w` is bounded on `[0, ∞)`. -/
theorem upperSemicontinuousOn_uscEnv {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) :
    UpperSemicontinuousOn (uscEnv w) (Ici 0) := by
  intro x hx c hc
  rw [uscEnv_apply] at hc
  obtain ⟨b, hxb, hbc⟩ := exists_between hc
  have hev : ∀ᶠ z in 𝓝[Ici 0] x, w z < b :=
    eventually_lt_of_limsup_lt hxb (isBoundedUnder_le_nhdsWithin_Ici hM x)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy hy0
  have hne : (𝓝[Ici (0 : ℝ)] y).NeBot := nhdsWithin_Ici_neBot hy0
  rw [uscEnv_apply]
  refine (Filter.limsup_le_of_le
    (isBoundedUnder_ge_nhdsWithin_Ici hM y).isCoboundedUnder_le ?_).trans_lt hbc
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz hz0
  exact (hr_sub hz hz0).le

/-- `lscEnv w` is lower semicontinuous on `[0, ∞)` when `w` is bounded on `[0, ∞)`. -/
theorem lowerSemicontinuousOn_lscEnv {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) :
    LowerSemicontinuousOn (lscEnv w) (Ici 0) := by
  intro x hx c hc
  rw [lscEnv_apply] at hc
  obtain ⟨b, hcb, hbx⟩ := exists_between hc
  have hev : ∀ᶠ z in 𝓝[Ici 0] x, b < w z :=
    eventually_lt_of_lt_liminf hbx (isBoundedUnder_ge_nhdsWithin_Ici hM x)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy hy0
  have hne : (𝓝[Ici (0 : ℝ)] y).NeBot := nhdsWithin_Ici_neBot hy0
  rw [lscEnv_apply]
  refine hcb.trans_le (Filter.le_liminf_of_le
    (isBoundedUnder_le_nhdsWithin_Ici hM y).isCoboundedUnder_ge ?_)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz hz0
  exact (hr_sub hz hz0).le

/-- If `w` is upper semicontinuous at `x ≥ 0` within `[0, ∞)`, then `w^*(x) = w(x)`. -/
theorem uscEnv_eq_of_upperSemicontinuousWithinAt {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) {x : ℝ} (hx : 0 ≤ x)
    (husc : UpperSemicontinuousWithinAt w (Ici 0) x) :
    uscEnv w x = w x := by
  have hne : (𝓝[Ici (0 : ℝ)] x).NeBot := nhdsWithin_Ici_neBot hx
  refine le_antisymm ?_ (apply_le_uscEnv hM hx)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [uscEnv_apply]
  refine Filter.limsup_le_of_le (isBoundedUnder_ge_nhdsWithin_Ici hM x).isCoboundedUnder_le ?_
  filter_upwards [husc (w x + ε) (by linarith)] with y hy
  exact hy.le

/-- If `w` is lower semicontinuous at `x ≥ 0` within `[0, ∞)`, then `w_*(x) = w(x)`. -/
theorem lscEnv_eq_of_lowerSemicontinuousWithinAt {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) {x : ℝ} (hx : 0 ≤ x)
    (hlsc : LowerSemicontinuousWithinAt w (Ici 0) x) :
    lscEnv w x = w x := by
  have hne : (𝓝[Ici (0 : ℝ)] x).NeBot := nhdsWithin_Ici_neBot hx
  refine le_antisymm (lscEnv_le_apply hM hx) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsub : w x ≤ lscEnv w x + ε := by
    have h1 : w x - ε ≤ lscEnv w x := by
      rw [lscEnv_apply]
      refine Filter.le_liminf_of_le (isBoundedUnder_le_nhdsWithin_Ici hM x).isCoboundedUnder_ge ?_
      filter_upwards [hlsc (w x - ε) (by linarith)] with y hy
      exact hy.le
    linarith
  exact hsub

/-- Idempotence `(w^*)^* = w^*` on `[0, ∞)` for any bounded function `w`. -/
theorem uscEnv_uscEnv_eq {w : ℝ → ℝ} {M : ℝ} (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    uscEnv (uscEnv w) x = uscEnv w x :=
  uscEnv_eq_of_upperSemicontinuousWithinAt (fun _ hy ↦ abs_uscEnv_le hM hy) hx
    (upperSemicontinuousOn_uscEnv hM x hx)

/-- Idempotence `(w_*)_* = w_*` on `[0, ∞)` for any bounded function `w`. -/
theorem lscEnv_lscEnv_eq {w : ℝ → ℝ} {M : ℝ} (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    lscEnv (lscEnv w) x = lscEnv w x :=
  lscEnv_eq_of_lowerSemicontinuousWithinAt (fun _ hy ↦ abs_lscEnv_le hM hy) hx
    (lowerSemicontinuousOn_lscEnv hM x hx)

/-- If `w_* = w^*` on `[0, ∞)` for a bounded function `w`, then `w` is continuous on `[0, ∞)`. -/
theorem continuousOn_of_uscEnv_le_lscEnv {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M)
    (hle : ∀ x : ℝ, 0 ≤ x → uscEnv w x ≤ lscEnv w x) :
    ContinuousOn w (Ici 0) := by
  intro x hx
  have heq : lscEnv w x = uscEnv w x := le_antisymm (lscEnv_le_uscEnv hM hx) (hle x hx)
  have hwx : w x = uscEnv w x :=
    le_antisymm (apply_le_uscEnv hM hx) (heq ▸ lscEnv_le_apply hM hx)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hu : ∀ᶠ y in 𝓝[Ici 0] x, uscEnv w y < w x + ε :=
    upperSemicontinuousOn_uscEnv hM x hx (w x + ε) (by linarith)
  have hl : ∀ᶠ y in 𝓝[Ici 0] x, w x - ε < lscEnv w y :=
    lowerSemicontinuousOn_lscEnv hM x hx (w x - ε) (by linarith [heq, hwx])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hu.and hl))
  refine ⟨δ, hδ_pos, fun y hy0 hdist ↦ ?_⟩
  rcases hδ_sub hdist hy0 with ⟨hy_u, hy_l⟩
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · linarith [lscEnv_le_apply hM hy0]
  · linarith [apply_le_uscEnv hM hy0]

/-- If `w 0 = 0` and `w(u) → 0` as `u → 0⁺`, then `w^*(0) = 0` and `w_*(0) = 0`. -/
theorem uscEnv_zero_eq_zero_of_tendsto {w : ℝ → ℝ} (hw0 : w 0 = 0)
    (htend : Tendsto w (𝓝[>] 0) (𝓝 0)) :
    uscEnv w 0 = 0 ∧ lscEnv w 0 = 0 := by
  have hcont : ContinuousWithinAt w (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff, hw0]
    intro ε hε
    have htend' := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp htend ε hε)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp htend'
    refine ⟨δ, hδ_pos, fun y hy0 hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hy0) with rfl | hy_pos
    · rw [hw0, Real.dist_eq, sub_zero, abs_zero]
      exact hε
    · exact hδ_sub hdist hy_pos
  have hne : (𝓝[Ici (0 : ℝ)] 0).NeBot := nhdsWithin_Ici_neBot le_rfl
  have hlim : Tendsto w (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa [hw0] using hcont.tendsto
  exact ⟨by rw [uscEnv_apply, hlim.limsup_eq], by rw [lscEnv_apply, hlim.liminf_eq]⟩

/-- If `w(u) → L` as `u → ∞`, then both `w^*(u) → L` and `w_*(u) → L` as `u → ∞`. -/
theorem tendsto_uscEnv_and_lscEnv_atTop {w : ℝ → ℝ} {M L : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) (htend : Tendsto w atTop (𝓝 L)) :
    Tendsto (uscEnv w) atTop (𝓝 L) ∧ Tendsto (lscEnv w) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at htend
  rw [Metric.tendsto_atTop, Metric.tendsto_atTop]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
    refine ⟨max N 1 + 1, fun x hx ↦ ?_⟩
    have hx_pos : 0 ≤ x := by linarith [le_max_right N 1]
    have hne : (𝓝[Ici (0 : ℝ)] x).NeBot := nhdsWithin_Ici_neBot hx_pos
    have hev : ∀ᶠ y in 𝓝[Ici 0] x, L - ε / 2 ≤ w y ∧ w y ≤ L + ε / 2 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one)] with y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hyN : N ≤ y := by linarith [le_max_left N 1, hy.1]
      have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hN y hyN)
      exact ⟨by linarith, by linarith⟩
    have hup : uscEnv w x ≤ L + ε / 2 := by
      rw [uscEnv_apply]
      exact Filter.limsup_le_of_le (isBoundedUnder_ge_nhdsWithin_Ici hM x).isCoboundedUnder_le
        (hev.mono fun _ h ↦ h.2)
    have hlo : L - ε / 2 ≤ uscEnv w x := by
      rw [uscEnv_apply]
      exact Filter.le_limsup_of_frequently_le (hev.mono fun _ h ↦ h.1).frequently
        (isBoundedUnder_le_nhdsWithin_Ici hM x)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
    refine ⟨max N 1 + 1, fun x hx ↦ ?_⟩
    have hx_pos : 0 ≤ x := by linarith [le_max_right N 1]
    have hne : (𝓝[Ici (0 : ℝ)] x).NeBot := nhdsWithin_Ici_neBot hx_pos
    have hev : ∀ᶠ y in 𝓝[Ici 0] x, L - ε / 2 ≤ w y ∧ w y ≤ L + ε / 2 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one)] with y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hyN : N ≤ y := by linarith [le_max_left N 1, hy.1]
      have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hN y hyN)
      exact ⟨by linarith, by linarith⟩
    have hup : lscEnv w x ≤ L + ε / 2 := by
      rw [lscEnv_apply]
      exact Filter.liminf_le_of_frequently_le (hev.mono fun _ h ↦ h.2).frequently
        (isBoundedUnder_ge_nhdsWithin_Ici hM x)
    have hlo : L - ε / 2 ≤ lscEnv w x := by
      rw [lscEnv_apply]
      exact Filter.le_liminf_of_le (isBoundedUnder_le_nhdsWithin_Ici hM x).isCoboundedUnder_ge
        (hev.mono fun _ h ↦ h.1)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- Sequential realization of `uscEnv w x₀` at `x₀ > 0`: there exists a sequence `x_n > 0` with
`x_n → x₀` and `w(x_n) → w^*(x₀)`. -/
theorem exists_seq_tendsto_uscEnv {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, 0 < x n) ∧ Tendsto x atTop (𝓝 x₀) ∧
      Tendsto (fun n ↦ w (x n)) atTop (𝓝 (uscEnv w x₀)) := by
  have hne : (𝓝[Ici (0 : ℝ)] x₀).NeBot := nhdsWithin_Ici_neBot hx₀.le
  have hex : ∀ n : ℕ, ∃ z : ℝ, 0 < z ∧ |z - x₀| < 1 / ((n : ℝ) + 1) ∧
      uscEnv w x₀ - 1 / ((n : ℝ) + 1) < w z := by
    intro n
    have hlt : uscEnv w x₀ - 1 / ((n : ℝ) + 1) < Filter.limsup w (𝓝[Ici 0] x₀) := by
      rw [← uscEnv_apply]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hfreq : ∃ᶠ z in 𝓝[Ici 0] x₀, uscEnv w x₀ - 1 / ((n : ℝ) + 1) < w z :=
      Filter.frequently_lt_of_lt_limsup
        (isBoundedUnder_ge_nhdsWithin_Ici hM x₀).isCoboundedUnder_le hlt
    have hev : ∀ᶠ z in 𝓝[Ici 0] x₀, 0 < z ∧ |z - x₀| < 1 / ((n : ℝ) + 1) := by
      have r_pos : 0 < min (x₀ / 2) (1 / ((n : ℝ) + 1)) :=
        lt_min (half_pos hx₀) (by positivity)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ r_pos)] with z hz
      rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt] at hz
      exact ⟨by linarith, hz.2⟩
    obtain ⟨z, hz1, hz2⟩ := (Filter.Eventually.and_frequently hev hfreq).exists
    exact ⟨z, hz1.1, hz1.2, hz2⟩
  choose x hx_pos hx_dist hx_val using hex
  refine ⟨x, hx_pos, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hn1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    have hdiv : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)] at hn1 ⊢
      linarith
    exact (hx_dist n).trans hdiv
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hev_up : ∀ᶠ z in 𝓝[Ici 0] x₀, w z < uscEnv w x₀ + ε :=
      eventually_lt_of_limsup_lt (by rw [← uscEnv_apply]; linarith)
        (isBoundedUnder_le_nhdsWithin_Ici hM x₀)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_up)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min ε δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : 1 / min ε δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    have hdiv : 1 / ((n : ℝ) + 1) < min ε δ := by
      rw [div_lt_iff₀ (by positivity)] at hn1 ⊢
      linarith
    have h1 : |x n - x₀| < δ := (hx_dist n).trans (hdiv.trans_le (min_le_right _ _))
    have h2 : 1 / ((n : ℝ) + 1) < ε := hdiv.trans_le (min_le_left _ _)
    have h_up : w (x n) < uscEnv w x₀ + ε :=
      hδ_sub (by simpa [Real.dist_eq] using h1) (hx_pos n).le
    rw [Real.dist_eq, abs_lt]
    refine ⟨by linarith [hx_val n], by linarith⟩

/-- Sequential realization of `lscEnv w x₀` at `x₀ > 0`: there exists a sequence `x_n > 0` with
`x_n → x₀` and `w(x_n) → w_*(x₀)`. -/
theorem exists_seq_tendsto_lscEnv {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, 0 < x n) ∧ Tendsto x atTop (𝓝 x₀) ∧
      Tendsto (fun n ↦ w (x n)) atTop (𝓝 (lscEnv w x₀)) := by
  have hne : (𝓝[Ici (0 : ℝ)] x₀).NeBot := nhdsWithin_Ici_neBot hx₀.le
  have hex : ∀ n : ℕ, ∃ z : ℝ, 0 < z ∧ |z - x₀| < 1 / ((n : ℝ) + 1) ∧
      w z < lscEnv w x₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hgt : Filter.liminf w (𝓝[Ici 0] x₀) < lscEnv w x₀ + 1 / ((n : ℝ) + 1) := by
      rw [← lscEnv_apply]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hfreq : ∃ᶠ z in 𝓝[Ici 0] x₀, w z < lscEnv w x₀ + 1 / ((n : ℝ) + 1) :=
      Filter.frequently_lt_of_liminf_lt
        (isBoundedUnder_le_nhdsWithin_Ici hM x₀).isCoboundedUnder_ge hgt
    have hev : ∀ᶠ z in 𝓝[Ici 0] x₀, 0 < z ∧ |z - x₀| < 1 / ((n : ℝ) + 1) := by
      have r_pos : 0 < min (x₀ / 2) (1 / ((n : ℝ) + 1)) :=
        lt_min (half_pos hx₀) (by positivity)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ r_pos)] with z hz
      rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt] at hz
      exact ⟨by linarith, hz.2⟩
    obtain ⟨z, hz1, hz2⟩ := (Filter.Eventually.and_frequently hev hfreq).exists
    exact ⟨z, hz1.1, hz1.2, hz2⟩
  choose x hx_pos hx_dist hx_val using hex
  refine ⟨x, hx_pos, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hn1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    have hdiv : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)] at hn1 ⊢
      linarith
    exact (hx_dist n).trans hdiv
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hev_lo : ∀ᶠ z in 𝓝[Ici 0] x₀, lscEnv w x₀ - ε < w z :=
      eventually_lt_of_lt_liminf (by rw [← lscEnv_apply]; linarith)
        (isBoundedUnder_ge_nhdsWithin_Ici hM x₀)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_lo)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min ε δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : 1 / min ε δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    have hdiv : 1 / ((n : ℝ) + 1) < min ε δ := by
      rw [div_lt_iff₀ (by positivity)] at hn1 ⊢
      linarith
    have h1 : |x n - x₀| < δ := (hx_dist n).trans (hdiv.trans_le (min_le_right _ _))
    have h2 : 1 / ((n : ℝ) + 1) < ε := hdiv.trans_le (min_le_left _ _)
    have h_lo : lscEnv w x₀ - ε < w (x n) :=
      hδ_sub (by simpa [Real.dist_eq] using h1) (hx_pos n).le
    rw [Real.dist_eq, abs_lt]
    refine ⟨by linarith, by linarith [hx_val n]⟩

/-- Viscosity subsolution of `L w = 0` in `(0, ∞)` (`\label{def:viscosity_sol}`):
for any `x₀ > 0` and any test function `φ ∈ C^2((0, ∞)) ∩ C_b([0, ∞))` touching `w^*` from above
locally at `x₀` and globally on `[x₀, ∞)`, `L φ(x₀) ≥ 0`. -/
def IsViscositySubsolution (p : ModelParams) (w : ℝ → ℝ) : Prop :=
  ∀ x₀ : ℝ, 0 < x₀ → ∀ φ : ℝ → ℝ, IsTestFunction φ → uscEnv w x₀ = φ x₀ →
    (∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), 0 ≤ x → uscEnv w x ≤ φ x) ∧
      (∀ x : ℝ, x₀ ≤ x → uscEnv w x ≤ φ x)) →
    0 ≤ ideOperator p φ x₀

/-- Definitional unfolding of `IsViscositySubsolution`. -/
theorem isViscositySubsolution_def (p : ModelParams) (w : ℝ → ℝ) :
    IsViscositySubsolution p w =
      (∀ x₀ : ℝ, 0 < x₀ → ∀ φ : ℝ → ℝ, IsTestFunction φ → uscEnv w x₀ = φ x₀ →
        (∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), 0 ≤ x → uscEnv w x ≤ φ x) ∧
          (∀ x : ℝ, x₀ ≤ x → uscEnv w x ≤ φ x)) →
        0 ≤ ideOperator p φ x₀) := by
  rw [IsViscositySubsolution]

/-- Viscosity supersolution of `L w = 0` in `(0, ∞)` (`\label{def:viscosity_sol}`):
for any `x₀ > 0` and any test function `φ ∈ C^2((0, ∞)) ∩ C_b([0, ∞))` touching `w_*` from below
locally at `x₀` and globally on `[x₀, ∞)`, `L φ(x₀) ≤ 0`. -/
def IsViscositySupersolution (p : ModelParams) (w : ℝ → ℝ) : Prop :=
  ∀ x₀ : ℝ, 0 < x₀ → ∀ φ : ℝ → ℝ, IsTestFunction φ → lscEnv w x₀ = φ x₀ →
    (∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), 0 ≤ x → φ x ≤ lscEnv w x) ∧
      (∀ x : ℝ, x₀ ≤ x → φ x ≤ lscEnv w x)) →
    ideOperator p φ x₀ ≤ 0

/-- Definitional unfolding of `IsViscositySupersolution`. -/
theorem isViscositySupersolution_def (p : ModelParams) (w : ℝ → ℝ) :
    IsViscositySupersolution p w =
      (∀ x₀ : ℝ, 0 < x₀ → ∀ φ : ℝ → ℝ, IsTestFunction φ → lscEnv w x₀ = φ x₀ →
        (∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), 0 ≤ x → φ x ≤ lscEnv w x) ∧
          (∀ x : ℝ, x₀ ≤ x → φ x ≤ lscEnv w x)) →
        ideOperator p φ x₀ ≤ 0) := by
  rw [IsViscositySupersolution]

/-- Viscosity solution of `L w = 0` in `(0, ∞)` (`\label{def:viscosity_sol}`):
simultaneously a viscosity subsolution and a viscosity supersolution. -/
def IsViscositySolution (p : ModelParams) (w : ℝ → ℝ) : Prop :=
  IsViscositySubsolution p w ∧ IsViscositySupersolution p w

/-- Definitional unfolding of `IsViscositySolution`. -/
theorem isViscositySolution_def (p : ModelParams) (w : ℝ → ℝ) :
    IsViscositySolution p w = (IsViscositySubsolution p w ∧ IsViscositySupersolution p w) := by
  rw [IsViscositySolution]

/-- For any bounded `w` on `[0, ∞)`, `w` is a viscosity subsolution iff `w^*` is. -/
theorem isViscositySubsolution_uscEnv_iff {p : ModelParams} {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) :
    IsViscositySubsolution p (uscEnv w) ↔ IsViscositySubsolution p w := by
  simp only [isViscositySubsolution_def]
  constructor <;> intro h x₀ hx₀ φ hφ heq htouch
  · apply h x₀ hx₀ φ hφ (by rwa [uscEnv_uscEnv_eq hM hx₀.le])
    rcases htouch with ⟨ε, hε, hloc, hglob⟩
    refine ⟨ε, hε, fun x hx hx0 ↦ ?_, fun x hx ↦ ?_⟩
    · rw [uscEnv_uscEnv_eq hM hx0]; exact hloc x hx hx0
    · rw [uscEnv_uscEnv_eq hM (hx₀.le.trans hx)]; exact hglob x hx
  · apply h x₀ hx₀ φ hφ (by rwa [uscEnv_uscEnv_eq hM hx₀.le] at heq)
    rcases htouch with ⟨ε, hε, hloc, hglob⟩
    refine ⟨ε, hε, fun x hx hx0 ↦ ?_, fun x hx ↦ ?_⟩
    · have := hloc x hx hx0; rwa [uscEnv_uscEnv_eq hM hx0] at this
    · have := hglob x hx; rwa [uscEnv_uscEnv_eq hM (hx₀.le.trans hx)] at this

/-- For any bounded `w` on `[0, ∞)`, `w` is a viscosity supersolution iff `w_*` is. -/
theorem isViscositySupersolution_lscEnv_iff {p : ModelParams} {w : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → |w y| ≤ M) :
    IsViscositySupersolution p (lscEnv w) ↔ IsViscositySupersolution p w := by
  simp only [isViscositySupersolution_def]
  constructor <;> intro h x₀ hx₀ φ hφ heq htouch
  · apply h x₀ hx₀ φ hφ (by rwa [lscEnv_lscEnv_eq hM hx₀.le])
    rcases htouch with ⟨ε, hε, hloc, hglob⟩
    refine ⟨ε, hε, fun x hx hx0 ↦ ?_, fun x hx ↦ ?_⟩
    · rw [lscEnv_lscEnv_eq hM hx0]; exact hloc x hx hx0
    · rw [lscEnv_lscEnv_eq hM (hx₀.le.trans hx)]; exact hglob x hx
  · apply h x₀ hx₀ φ hφ (by rwa [lscEnv_lscEnv_eq hM hx₀.le] at heq)
    rcases htouch with ⟨ε, hε, hloc, hglob⟩
    refine ⟨ε, hε, fun x hx hx0 ↦ ?_, fun x hx ↦ ?_⟩
    · have := hloc x hx hx0; rwa [lscEnv_lscEnv_eq hM hx0] at this
    · have := hglob x hx; rwa [lscEnv_lscEnv_eq hM (hx₀.le.trans hx)] at this

/-- Classical consistency: any `w ∈ C^2((0, ∞)) ∩ C_b([0, ∞))` satisfying `L w(x) = 0`
pointwise on `(0, ∞)` is a viscosity solution of `L w = 0`. -/
theorem isViscositySolution_of_classical (p : ModelParams) {w : ℝ → ℝ} (hw : IsTestFunction w)
    (hpt : ∀ x : ℝ, 0 < x → ideOperator p w x = 0) :
    IsViscositySolution p w := by
  rcases hw with ⟨hw2, hwc, M, hM⟩
  have husc : ∀ x : ℝ, 0 ≤ x → uscEnv w x = w x := fun x hx ↦
    uscEnv_eq_of_upperSemicontinuousWithinAt hM hx (hwc x hx).upperSemicontinuousWithinAt
  have hlsc : ∀ x : ℝ, 0 ≤ x → lscEnv w x = w x := fun x hx ↦
    lscEnv_eq_of_lowerSemicontinuousWithinAt hM hx (hwc x hx).lowerSemicontinuousWithinAt
  refine ⟨?_, ?_⟩
  · intro x₀ hx₀ φ hφ heq ⟨ε, hε, hloc, hglob⟩
    rw [husc x₀ hx₀.le] at heq
    have hdiff_le : ∀ x ∈ Ioo (max 0 (x₀ - ε)) (x₀ + ε), w x - φ x ≤ 0 := fun x hx ↦ by
      have hx0 : 0 ≤ x := le_of_lt (lt_of_le_of_lt (le_max_left 0 _) hx.1)
      have hx_mem : x ∈ Ioo (x₀ - ε) (x₀ + ε) :=
        ⟨lt_of_le_of_lt (le_max_right 0 _) hx.1, hx.2⟩
      have h1 := hloc x hx_mem hx0
      rw [husc x hx0] at h1
      linarith
    have hmax : IsLocalMax (fun x ↦ w x - φ x) x₀ := by
      filter_upwards [(isOpen_Ioo (a := max 0 (x₀ - ε)) (b := x₀ + ε)).mem_nhds
        ⟨max_lt hx₀ (by linarith), by linarith⟩] with x hx
      simpa [heq] using hdiff_le x hx
    have hord : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
    have hw_c2 : ContDiffAt ℝ 2 w x₀ := hw2.contDiffAt (isOpen_Ioi.mem_nhds hx₀)
    have hφ_c2 : ContDiffAt ℝ 2 φ x₀ := hφ.1.contDiffAt (isOpen_Ioi.mem_nhds hx₀)
    have hw_d1 : DifferentiableAt ℝ w x₀ := hw_c2.differentiableAt (by norm_num)
    have hφ_d1 : DifferentiableAt ℝ φ x₀ := hφ_c2.differentiableAt (by norm_num)
    have hgrad0 : deriv (fun x ↦ w x - φ x) x₀ = 0 := hmax.deriv_eq_zero
    have hd1_eq : deriv w x₀ = deriv φ x₀ := by
      have hsub : deriv (fun x ↦ w x - φ x) x₀ = deriv w x₀ - deriv φ x₀ :=
        deriv_sub hw_d1 hφ_d1
      linarith
    have hdiff_cont : ContinuousAt (fun x ↦ w x - φ x) x₀ :=
      (hw_c2.sub hφ_c2).continuousAt
    have hhess_le : deriv (deriv (fun x ↦ w x - φ x)) x₀ ≤ 0 :=
      TauCeti.deriv_deriv_nonpos_of_isLocalMax hdiff_cont hmax
    have hw_d1_diff : DifferentiableAt ℝ (deriv w) x₀ :=
      ((hw2.deriv_of_isOpen isOpen_Ioi hord).contDiffAt
        (isOpen_Ioi.mem_nhds hx₀)).differentiableAt one_ne_zero
    have hφ_d1_diff : DifferentiableAt ℝ (deriv φ) x₀ :=
      ((hφ.1.deriv_of_isOpen isOpen_Ioi hord).contDiffAt
        (isOpen_Ioi.mem_nhds hx₀)).differentiableAt one_ne_zero
    have hd2_le : deriv (deriv w) x₀ ≤ deriv (deriv φ) x₀ := by
      have hsub_fn : deriv (fun x ↦ w x - φ x) =ᶠ[𝓝 x₀] fun x ↦ deriv w x - deriv φ x := by
        filter_upwards [(hw2.contDiffAt (isOpen_Ioi.mem_nhds hx₀)).eventually (by norm_num),
          (hφ.1.contDiffAt (isOpen_Ioi.mem_nhds hx₀)).eventually (by norm_num)] with x hxw hxφ
        exact deriv_sub (hxw.differentiableAt (by norm_num)) (hxφ.differentiableAt (by norm_num))
      have hsub2 : deriv (fun x ↦ deriv w x - deriv φ x) x₀ =
          deriv (deriv w) x₀ - deriv (deriv φ) x₀ :=
        deriv_sub hw_d1_diff hφ_d1_diff
      rw [hsub_fn.deriv_eq, hsub2] at hhess_le
      linarith
    have hint_le : ∫ y in Ioi (0 : ℝ), (w (x₀ + y) - w x₀) ∂p.jumpMeasure ≤
        ∫ y in Ioi (0 : ℝ), (φ (x₀ + y) - φ x₀) ∂p.jumpMeasure := by
      have hM_φ := hφ.2.2.choose_spec
      have hint_w : IntegrableOn (fun y : ℝ ↦ w (x₀ + y) - w x₀) (Ioi (0 : ℝ)) p.jumpMeasure := by
        refine integrableOn_Ioi_of_continuousOn_bdd p (M := M + M) ?_ fun y hy ↦ ?_
        · exact (hwc.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦
            mem_Ici.mpr (add_nonneg hx₀.le hy)).sub continuousOn_const
        · exact (abs_sub _ _).trans (add_le_add (hM _ (add_nonneg hx₀.le hy)) (hM _ hx₀.le))
      have hint_φ : IntegrableOn (fun y : ℝ ↦ φ (x₀ + y) - φ x₀) (Ioi (0 : ℝ)) p.jumpMeasure := by
        refine integrableOn_Ioi_of_continuousOn_bdd p
          (M := hφ.2.2.choose + hφ.2.2.choose) ?_ fun y hy ↦ ?_
        · exact (hφ.2.1.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦
            mem_Ici.mpr (add_nonneg hx₀.le hy)).sub continuousOn_const
        · exact (abs_sub _ _).trans (add_le_add (hM_φ _ (add_nonneg hx₀.le hy)) (hM_φ _ hx₀.le))
      refine setIntegral_mono_on hint_w hint_φ measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 ≤ x₀ + y := add_nonneg hx₀.le (le_of_lt hy)
      have h1 := hglob (x₀ + y) (le_add_of_nonneg_right (le_of_lt hy))
      rw [husc (x₀ + y) hy0] at h1
      linarith
    have hL_le : ideOperator p w x₀ ≤ ideOperator p φ x₀ := by
      rw [ideOperator_def, ideOperator_def, hd1_eq]
      have hdiff_coeff : 0 ≤ p.σ ^ 2 * x₀ ^ 2 / 2 := by positivity
      gcongr
      exact p.lam_pos.le
    rw [hpt x₀ hx₀] at hL_le
    exact hL_le
  · intro x₀ hx₀ φ hφ heq ⟨ε, hε, hloc, hglob⟩
    rw [hlsc x₀ hx₀.le] at heq
    have hdiff_ge : ∀ x ∈ Ioo (max 0 (x₀ - ε)) (x₀ + ε), 0 ≤ w x - φ x := fun x hx ↦ by
      have hx0 : 0 ≤ x := le_of_lt (lt_of_le_of_lt (le_max_left 0 _) hx.1)
      have hx_mem : x ∈ Ioo (x₀ - ε) (x₀ + ε) :=
        ⟨lt_of_le_of_lt (le_max_right 0 _) hx.1, hx.2⟩
      have h1 := hloc x hx_mem hx0
      rw [hlsc x hx0] at h1
      linarith
    have hmin : IsLocalMin (fun x ↦ w x - φ x) x₀ := by
      filter_upwards [(isOpen_Ioo (a := max 0 (x₀ - ε)) (b := x₀ + ε)).mem_nhds
        ⟨max_lt hx₀ (by linarith), by linarith⟩] with x hx
      simpa [heq] using hdiff_ge x hx
    have hord : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
    have hw_c2 : ContDiffAt ℝ 2 w x₀ := hw2.contDiffAt (isOpen_Ioi.mem_nhds hx₀)
    have hφ_c2 : ContDiffAt ℝ 2 φ x₀ := hφ.1.contDiffAt (isOpen_Ioi.mem_nhds hx₀)
    have hw_d1 : DifferentiableAt ℝ w x₀ := hw_c2.differentiableAt (by norm_num)
    have hφ_d1 : DifferentiableAt ℝ φ x₀ := hφ_c2.differentiableAt (by norm_num)
    have hgrad0 : deriv (fun x ↦ w x - φ x) x₀ = 0 := hmin.deriv_eq_zero
    have hd1_eq : deriv w x₀ = deriv φ x₀ := by
      have hsub : deriv (fun x ↦ w x - φ x) x₀ = deriv w x₀ - deriv φ x₀ :=
        deriv_sub hw_d1 hφ_d1
      linarith
    have hdiff_cont : ContinuousAt (fun x ↦ w x - φ x) x₀ :=
      (hw_c2.sub hφ_c2).continuousAt
    have hhess_ge : 0 ≤ deriv (deriv (fun x ↦ w x - φ x)) x₀ :=
      TauCeti.deriv_deriv_nonneg_of_isLocalMin hdiff_cont hmin
    have hw_d1_diff : DifferentiableAt ℝ (deriv w) x₀ :=
      ((hw2.deriv_of_isOpen isOpen_Ioi hord).contDiffAt
        (isOpen_Ioi.mem_nhds hx₀)).differentiableAt one_ne_zero
    have hφ_d1_diff : DifferentiableAt ℝ (deriv φ) x₀ :=
      ((hφ.1.deriv_of_isOpen isOpen_Ioi hord).contDiffAt
        (isOpen_Ioi.mem_nhds hx₀)).differentiableAt one_ne_zero
    have hd2_ge : deriv (deriv φ) x₀ ≤ deriv (deriv w) x₀ := by
      have hsub_fn : deriv (fun x ↦ w x - φ x) =ᶠ[𝓝 x₀] fun x ↦ deriv w x - deriv φ x := by
        filter_upwards [(hw2.contDiffAt (isOpen_Ioi.mem_nhds hx₀)).eventually (by norm_num),
          (hφ.1.contDiffAt (isOpen_Ioi.mem_nhds hx₀)).eventually (by norm_num)] with x hxw hxφ
        exact deriv_sub (hxw.differentiableAt (by norm_num)) (hxφ.differentiableAt (by norm_num))
      have hsub2 : deriv (fun x ↦ deriv w x - deriv φ x) x₀ =
          deriv (deriv w) x₀ - deriv (deriv φ) x₀ :=
        deriv_sub hw_d1_diff hφ_d1_diff
      rw [hsub_fn.deriv_eq, hsub2] at hhess_ge
      linarith
    have hint_ge : ∫ y in Ioi (0 : ℝ), (φ (x₀ + y) - φ x₀) ∂p.jumpMeasure ≤
        ∫ y in Ioi (0 : ℝ), (w (x₀ + y) - w x₀) ∂p.jumpMeasure := by
      have hM_φ := hφ.2.2.choose_spec
      have hint_w : IntegrableOn (fun y : ℝ ↦ w (x₀ + y) - w x₀) (Ioi (0 : ℝ)) p.jumpMeasure := by
        refine integrableOn_Ioi_of_continuousOn_bdd p (M := M + M) ?_ fun y hy ↦ ?_
        · exact (hwc.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦
            mem_Ici.mpr (add_nonneg hx₀.le hy)).sub continuousOn_const
        · exact (abs_sub _ _).trans (add_le_add (hM _ (add_nonneg hx₀.le hy)) (hM _ hx₀.le))
      have hint_φ : IntegrableOn (fun y : ℝ ↦ φ (x₀ + y) - φ x₀) (Ioi (0 : ℝ)) p.jumpMeasure := by
        refine integrableOn_Ioi_of_continuousOn_bdd p
          (M := hφ.2.2.choose + hφ.2.2.choose) ?_ fun y hy ↦ ?_
        · exact (hφ.2.1.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦
            mem_Ici.mpr (add_nonneg hx₀.le hy)).sub continuousOn_const
        · exact (abs_sub _ _).trans (add_le_add (hM_φ _ (add_nonneg hx₀.le hy)) (hM_φ _ hx₀.le))
      refine setIntegral_mono_on hint_φ hint_w measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 ≤ x₀ + y := add_nonneg hx₀.le (le_of_lt hy)
      have h1 := hglob (x₀ + y) (le_add_of_nonneg_right (le_of_lt hy))
      rw [hlsc (x₀ + y) hy0] at h1
      linarith
    have hL_ge : ideOperator p φ x₀ ≤ ideOperator p w x₀ := by
      rw [ideOperator_def, ideOperator_def, hd1_eq]
      have hdiff_coeff : 0 ≤ p.σ ^ 2 * x₀ ^ 2 / 2 := by positivity
      gcongr
      exact p.lam_pos.le
    rw [hpt x₀ hx₀] at hL_ge
    exact hL_ge

/-- Boundary conditions (`\label{eq:boundary_conditions}`):
`w(0) = 0` and `lim_{u → ∞} w(u) = 1`. -/
def SatisfiesBoundaryConditions (w : ℝ → ℝ) : Prop :=
  w 0 = 0 ∧ Tendsto w atTop (𝓝 1)

/-- Definitional unfolding of `SatisfiesBoundaryConditions`. -/
theorem satisfiesBoundaryConditions_def (w : ℝ → ℝ) :
    SatisfiesBoundaryConditions w = (w 0 = 0 ∧ Tendsto w atTop (𝓝 1)) := by
  rw [SatisfiesBoundaryConditions]

/-- Viscosity solution of the boundary value problem (`\label{def:viscosity_bvp_sol}`): a function
mapping `[0, ∞)` into `[0, 1]` that is a viscosity solution of `L w = 0` on `(0, ∞)` and satisfies
the boundary conditions `w(0) = 0` and `lim_{u → ∞} w(u) = 1`. -/
def IsViscosityBVPSolution (p : ModelParams) (w : ℝ → ℝ) : Prop :=
  (∀ u : ℝ, 0 ≤ u → 0 ≤ w u ∧ w u ≤ 1) ∧
    IsViscositySolution p w ∧ SatisfiesBoundaryConditions w

/-- Definitional unfolding of `IsViscosityBVPSolution`. -/
theorem isViscosityBVPSolution_def (p : ModelParams) (w : ℝ → ℝ) :
    IsViscosityBVPSolution p w =
      ((∀ u : ℝ, 0 ≤ u → 0 ≤ w u ∧ w u ≤ 1) ∧
        IsViscositySolution p w ∧ SatisfiesBoundaryConditions w) := by
  rw [IsViscosityBVPSolution]

end Papers.arxiv_2604_02518
