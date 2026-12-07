module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masakazu Kato, Hiroyuki Takamura, Kyouhei
   Wakasa, "A revisit via slicing method on a quadratic semilinear wave equation in two space
   dimensions", arXiv:2605.07290 (v2), https://arxiv.org/abs/2605.07290. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.Planar.Duhamel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions, Scaling, and Slicing Sequences for 2D Quadratic Semilinear Wave Blow-Up

This module formalizes the foundational definitions, Section 1 exponent comparisons, lifespan
scale `a(ε)`, and Section 2 slicing/iteration sequences from Kato–Takamura–Wakasa,
"A revisit via slicing method on a quadratic semilinear wave equation in two space dimensions"
(`arXiv:2605.07290v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_07290.IsQuadraticWaveSol`, `Papers.arxiv_2605_07290.lifespan`, and
  `Papers.arxiv_2605_07290.lifespan_zero`: classical `C²(ℝ² × [0, T))` solutions to
  `∂ₜ² u - Δₓ u = u²` with Cauchy data `(ε f, ε g)` and the `ℝ≥0∞`-valued
  lifespan `T(ε)` (`T(ε) = ⊤` for zero Cauchy data).
* `Papers.arxiv_2605_07290.straussGamma`, `Papers.arxiv_2605_07290.straussExponent2D`,
  `Papers.arxiv_2605_07290.strauss_heat_lt_wave_iff`,
  `Papers.arxiv_2605_07290.strauss_heat_lt_wave_iff_of_lt_straussExponent2D`, and
  `Papers.arxiv_2605_07290.strauss_heat_lt_wave_counterexample`:
  the two-dimensional Strauss quadratic `\label{gamma}`, `p_S(2) = (3 + √17) / 2`, and the
  heat-like vs. wave-like lifespan exponent comparison (including the `p > 3` sign boundary
  witness `p = 7 / 2`).
* `Papers.arxiv_2605_07290.lifespanScale`: the critical lifespan scale `a(ε)` uniquely solving
  `a² ε² log (1 + a) = 1` for `ε > 0`, together with strict antitonicity,
  surjectivity onto `(0, ∞)`, and `a(ε) → ∞` as `ε → 0⁺`.
* `Papers.arxiv_2605_07290.slicer`, `Papers.arxiv_2605_07290.slicedDomain`,
  `Papers.arxiv_2605_07290.limitSlicedDomain`, `Papers.arxiv_2605_07290.iterExpA`,
  `Papers.arxiv_2605_07290.iterExpB`, `Papers.arxiv_2605_07290.iterSeriesWeight`, and
  `Papers.arxiv_2605_07290.iterConst`: the slicing sequence `l_j`, nested sliced domains `Σ_j`
  and `Σ_∞`, iteration exponents `a_j, b_j`, d'Alembert series weight `S_j ≤ 4`, and iteration
  constants `C_j` with exact closed form and exponential lower bound.

## Source correspondence

* `Japan-Spain_KTW_arxiv_revised.tex` (`arXiv:2605.07290v2`):
  `\label{IVP}`, `\label{est:j}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07290

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ENNReal

/-! ### Classical solutions and lifespan of the 2D quadratic wave IVP -/

section SolutionAndLifespan

/-- A classical solution `u ∈ C²(ℝ² × [0, T))` of the two-dimensional quadratic semilinear
wave initial value problem `∂ₜ² u - Δₓ u = u²` with `u(x, 0) = ε f(x)` and
`∂ₜ u(x, 0) = ε g(x)`. -/
def IsQuadraticWaveSol (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (ε T : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T) ∧
    (∀ x, u x 0 = ε * f x) ∧
    (∀ x, derivWithin (u x) (Set.Ici 0) 0 = ε * g x) ∧
    (∀ x, ∀ t ∈ Set.Ioo 0 T,
      deriv (deriv (u x)) t - Δ (fun y ↦ u y t) x = u x t ^ 2)

/-- Unapplied definitional equality for `IsQuadraticWaveSol`. -/
theorem isQuadraticWaveSol_def (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (ε T : ℝ) :
    IsQuadraticWaveSol f g ε T = fun u ↦
      ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T) ∧
        (∀ x, u x 0 = ε * f x) ∧
        (∀ x, derivWithin (u x) (Set.Ici 0) 0 = ε * g x) ∧
        (∀ x, ∀ t ∈ Set.Ioo 0 T,
          deriv (deriv (u x)) t - Δ (fun y ↦ u y t) x = u x t ^ 2) := by rfl

@[simp]
theorem isQuadraticWaveSol_iff (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (ε T : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsQuadraticWaveSol f g ε T u ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T) ∧
        (∀ x, u x 0 = ε * f x) ∧
        (∀ x, derivWithin (u x) (Set.Ici 0) 0 = ε * g x) ∧
        (∀ x, ∀ t ∈ Set.Ioo 0 T,
          deriv (deriv (u x)) t - Δ (fun y ↦ u y t) x = u x t ^ 2) := by
  exact Iff.rfl

/-- The lifespan `T(ε) ∈ [0, ∞]` (`ℝ≥0∞`) of classical solutions to the 2D quadratic wave IVP
with data `(ε f, ε g)`, defined as `sup {ENNReal.ofReal T : T > 0, ∃ u, IsQuadraticWaveSol ...}`
so global existence is faithfully represented by `lifespan f g ε = ⊤`. -/
def lifespan (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sSup {τ : ℝ≥0∞ | ∃ T : ℝ, 0 < T ∧ τ = ENNReal.ofReal T ∧ ∃ u, IsQuadraticWaveSol f g ε T u}

/-- Definitional unfolding of `lifespan`. -/
theorem lifespan_def (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) :
    lifespan f g ε =
      sSup {τ : ℝ≥0∞ | ∃ T : ℝ, 0 < T ∧ τ = ENNReal.ofReal T ∧
        ∃ u, IsQuadraticWaveSol f g ε T u} := by rfl

/-- If `IsQuadraticWaveSol f g ε T u` holds for `T > 0`, then `ENNReal.ofReal T ≤ lifespan f g ε`.
-/
theorem le_lifespan_of_isQuadraticWaveSol {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hT : 0 < T) (hu : IsQuadraticWaveSol f g ε T u) :
    ENNReal.ofReal T ≤ lifespan f g ε := by
  rw [lifespan_def]
  exact le_sSup ⟨T, hT, rfl, u, hu⟩

/-- Upper bound criterion for `lifespan`: if no classical solution exists for `T > B`, then
`lifespan f g ε ≤ ENNReal.ofReal B`. -/
theorem lifespan_le_of_forall_not_exists {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε B : ℝ}
    (hno : ∀ T : ℝ, B < T → ¬ ∃ u, IsQuadraticWaveSol f g ε T u) :
    lifespan f g ε ≤ ENNReal.ofReal B := by
  rw [lifespan_def]
  refine sSup_le ?_
  rintro τ ⟨T, _, rfl, u, hu⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hBT
  exact hno T hBT ⟨u, hu⟩

/-- Global existence benchmark: for zero Cauchy data `(0, 0)`, the zero function solves the 2D
quadratic wave IVP on `[0, T)` for every `T > 0`, so `lifespan 0 0 ε = ⊤`. -/
theorem lifespan_zero (ε : ℝ) :
    lifespan (0 : EuclideanSpace ℝ (Fin 2) → ℝ) 0 ε = ⊤ := by
  by_contra hne
  lift lifespan (0 : EuclideanSpace ℝ (Fin 2) → ℝ) 0 ε to NNReal using hne with r hr
  have hT : 0 < (r : ℝ) + 1 := by positivity
  have hzero_sol : IsQuadraticWaveSol 0 0 ε ((r : ℝ) + 1) (fun _ _ ↦ 0) := by
    rw [isQuadraticWaveSol_iff]
    refine ⟨contDiffOn_const, fun _ ↦ by simp, fun _ ↦ by simp, fun x t _ ↦ ?_⟩
    have hd : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) t = 0 := by simp
    have hlap : Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 := by
      rw [TauCeti.laplacian_eq_traceL]
      simp
    rw [hd, hlap]
    norm_num
  have hle : ENNReal.ofReal ((r : ℝ) + 1) ≤ (r : ℝ≥0∞) := by
    rw [hr]
    exact le_lifespan_of_isQuadraticWaveSol hT hzero_sol
  have hlt : (r : ℝ≥0∞) < ENNReal.ofReal ((r : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr (by linarith)
  exact (hlt.trans_le hle).false

end SolutionAndLifespan

/-! ### 2D Strauss exponent and heat-like vs. wave-like exponent comparison -/

section StraussExponent

/-- The two-dimensional Strauss polynomial `γ(2, p) = 1 + (3/2) p - (1/2) p²`. -/
def straussGamma (p : ℝ) : ℝ := 1 + (3 / 2 : ℝ) * p - (1 / 2 : ℝ) * p ^ 2

/-- Definitional unfolding of `straussGamma`. -/
theorem straussGamma_def (p : ℝ) :
    straussGamma p = 1 + (3 / 2 : ℝ) * p - (1 / 2 : ℝ) * p ^ 2 := by rfl

/-- The two-dimensional Strauss critical exponent `p_S(2) = (3 + √17) / 2`. -/
def straussExponent2D : ℝ := (3 + Real.sqrt 17) / 2

/-- Definitional unfolding of `straussExponent2D`. -/
theorem straussExponent2D_def :
    straussExponent2D = (3 + Real.sqrt 17) / 2 := by rfl

/-- `straussExponent2D` is the positive root of `straussGamma p = 0`. -/
theorem straussGamma_straussExponent2D : straussGamma straussExponent2D = 0 := by
  rw [straussGamma_def, straussExponent2D_def]
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  linarith [show (1 + (3 / 2 : ℝ) * ((3 + Real.sqrt 17) / 2) -
    (1 / 2 : ℝ) * ((3 + Real.sqrt 17) / 2) ^ 2) =
    (17 - Real.sqrt 17 ^ 2) / 8 by ring]

/-- At the quadratic exponent `p = 2`, `γ(2, 2) = 2`. -/
theorem straussGamma_two : straussGamma 2 = 2 := by
  rw [straussGamma_def]
  norm_num

/-- Positivity of `straussGamma p` on `[0, p_S(2))`. -/
theorem straussGamma_pos {p : ℝ} (hp0 : 0 ≤ p) (hpS : p < straussExponent2D) :
    0 < straussGamma p := by
  rw [straussGamma_def]
  rw [straussExponent2D_def] at hpS
  have h17 : (3 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have habs : |p - 3 / 2| < Real.sqrt 17 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlt : (p - 3 / 2) ^ 2 < (Real.sqrt 17 / 2) ^ 2 := by
    simpa [sq_abs] using sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
  nlinarith

/-- Heat-like vs. wave-like exponent comparison for `1 < p < 3`:
`(p - 1) / (3 - p) < p(p - 1) / γ(2, p) ↔ p < 2`. -/
theorem strauss_heat_lt_wave_iff {p : ℝ} (hp1 : 1 < p) (hp3 : p < 3) :
    (p - 1) / (3 - p) < p * (p - 1) / straussGamma p ↔ p < 2 := by
  have hp0 : 0 ≤ p := by linarith
  have hpS : p < straussExponent2D := by
    rw [straussExponent2D_def]
    have h17 : (3 : ℝ) < Real.sqrt 17 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hg : 0 < straussGamma p := straussGamma_pos hp0 hpS
  have h3p : 0 < 3 - p := sub_pos.mpr hp3
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  rw [div_lt_div_iff₀ h3p hg]
  have hfac : p * (p - 1) * (3 - p) - (p - 1) * straussGamma p =
      -(1 / 2 : ℝ) * (p - 1) ^ 2 * (p - 2) := by
    rw [straussGamma_def]
    ring
  constructor
  · intro hlt
    have hpos : 0 < -(1 / 2 : ℝ) * (p - 1) ^ 2 * (p - 2) := by linarith
    have hsq_pos : 0 < (p - 1) ^ 2 := sq_pos_of_pos hp1_pos
    nlinarith
  · intro hp2
    have hsq_pos : 0 < (p - 1) ^ 2 := sq_pos_of_pos hp1_pos
    have hneg : p - 2 < 0 := sub_neg.mpr hp2
    have hpos : 0 < -(1 / 2 : ℝ) * (p - 1) ^ 2 * (p - 2) := by nlinarith
    linarith

/-- Full characterization of `(p - 1) / (3 - p) < p(p - 1) / γ(2, p)` on `(1, p_S(2)) \ {3}`
(where both denominators `3 - p` and `γ(2, p)` are nonzero): the inequality holds if and only if
`p < 2` or `3 < p`. -/
theorem strauss_heat_lt_wave_iff_of_lt_straussExponent2D {p : ℝ} (hp1 : 1 < p)
    (hpS : p < straussExponent2D) (hp3 : p ≠ 3) :
    (p - 1) / (3 - p) < p * (p - 1) / straussGamma p ↔ p < 2 ∨ 3 < p := by
  rcases lt_trichotomy p 3 with hlt3 | rfl | hgt3
  · rw [strauss_heat_lt_wave_iff hp1 hlt3]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact absurd h (not_lt_of_gt hlt3)
  · exact absurd rfl hp3
  · have hg : 0 < straussGamma p := straussGamma_pos (by linarith) hpS
    have hrhs : 0 < p * (p - 1) / straussGamma p := by positivity
    have hlhs : (p - 1) / (3 - p) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    exact iff_of_true (hlhs.trans hrhs) (Or.inr hgt3)

/-- Counterexample at `p = 7 / 2 ∈ (3, p_S(2))` showing that
`(p - 1) / (3 - p) < p(p - 1) / γ(2, p)` holds with nonzero denominators `3 - p = -1 / 2` and
`γ(2, p) = 1 / 8` even though `p ≥ 2`. -/
theorem strauss_heat_lt_wave_counterexample :
    1 < (7 / 2 : ℝ) ∧ (7 / 2 : ℝ) < straussExponent2D ∧
      3 - (7 / 2 : ℝ) ≠ 0 ∧ straussGamma (7 / 2 : ℝ) ≠ 0 ∧
      ((7 / 2 : ℝ) - 1) / (3 - (7 / 2 : ℝ)) <
        (7 / 2 : ℝ) * ((7 / 2 : ℝ) - 1) / straussGamma (7 / 2 : ℝ) ∧
      ¬ ((7 / 2 : ℝ) < 2) := by
  have hS : (7 / 2 : ℝ) < straussExponent2D := by
    rw [straussExponent2D_def]
    have h17 : (4 : ℝ) < Real.sqrt 17 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hG : straussGamma (7 / 2 : ℝ) = 1 / 8 := by
    rw [straussGamma_def]
    norm_num
  refine ⟨by norm_num, hS, by norm_num, ?_, ?_, by norm_num⟩ <;> rw [hG] <;> norm_num

end StraussExponent

/-! ### Lifespan scale `a(ε)` solving `a² ε² log(1 + a) = 1` -/

section LifespanScale

private def scaleAux (a : ℝ) : ℝ := a ^ 2 * Real.log (1 + a)

private lemma scaleAux_zero : scaleAux 0 = 0 := by
  simp [scaleAux]

private lemma scaleAux_pos {a : ℝ} (ha : 0 < a) : 0 < scaleAux a := by
  refine mul_pos (sq_pos_of_pos ha) (Real.log_pos (by linarith))

private lemma scaleAux_strictMonoOn : StrictMonoOn scaleAux (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [scaleAux_zero]
    exact scaleAux_pos (ha.trans_lt hab)
  · have hsq : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) hab
    have hlog : Real.log (1 + a) < Real.log (1 + b) :=
      Real.log_lt_log (by linarith) (by linarith)
    exact mul_lt_mul' hsq.le hlog (Real.log_pos (by linarith)).le
      (sq_pos_of_pos (ha_pos.trans hab))

private lemma scaleAux_continuousOn : ContinuousOn scaleAux (Set.Ici 0) := by
  refine (continuous_pow 2).continuousOn.mul ?_
  refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hx
  linarith

private lemma tendsto_scaleAux_atTop : Tendsto scaleAux atTop atTop := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hbase : Tendsto (fun a : ℝ ↦ a ^ 2 * Real.log 3) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const hlog3)
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with a ha
  have hle : Real.log 3 ≤ Real.log (1 + a) :=
    Real.log_le_log (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg a)

theorem existsUnique_lifespanScale {ε : ℝ} (hε : 0 < ε) :
    ∃! a : ℝ, 0 < a ∧ a ^ 2 * ε ^ 2 * Real.log (1 + a) = 1 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨R, hR, hR0⟩ := ((Filter.tendsto_atTop.mp tendsto_scaleAux_atTop (ε ^ 2)⁻¹).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hivt : (ε ^ 2)⁻¹ ∈ Set.Icc (scaleAux 0) (scaleAux R) := by
    rw [scaleAux_zero]
    exact ⟨(inv_pos.mpr hε2).le, hR⟩
  obtain ⟨a, haIcc, haeq⟩ :=
    intermediate_value_Icc hR0 (scaleAux_continuousOn.mono Set.Icc_subset_Ici_self) hivt
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le haIcc.1 with rfl | hlt
    · rw [scaleAux_zero] at haeq
      exact absurd haeq.symm (inv_pos.mpr hε2).ne'
    · exact hlt
  refine ⟨a, ⟨ha_pos, ?_⟩, ?_⟩
  · calc a ^ 2 * ε ^ 2 * Real.log (1 + a)
        = scaleAux a * ε ^ 2 := by rw [scaleAux]; ring
      _ = (ε ^ 2)⁻¹ * ε ^ 2 := by rw [haeq]
      _ = 1 := inv_mul_cancel₀ hε2.ne'
  · rintro b ⟨hb_pos, hbeq⟩
    have hba : scaleAux b = scaleAux a := by
      have h1 : scaleAux b * ε ^ 2 = 1 := by rw [scaleAux]; linarith
      have h2 : scaleAux b = (ε ^ 2)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h1)
      exact h2.trans haeq.symm
    exact scaleAux_strictMonoOn.injOn hb_pos.le ha_pos.le hba

/-- The critical lifespan scale `a(ε)` solving `a(ε)² ε² log(1 + a(ε)) = 1` for `ε > 0`,
and `0` for `ε ≤ 0`. -/
def lifespanScale (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (existsUnique_lifespanScale h).exists else 0

theorem lifespanScale_of_nonpos {ε : ℝ} (hε : ε ≤ 0) : lifespanScale ε = 0 := by
  rw [lifespanScale, dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hε)]

theorem lifespanScale_pos {ε : ℝ} (hε : 0 < ε) : 0 < lifespanScale ε := by
  rw [lifespanScale, dite_eq_left hε]
  exact (Classical.choose_spec (existsUnique_lifespanScale hε).exists).1

theorem lifespanScale_spec {ε : ℝ} (hε : 0 < ε) :
    lifespanScale ε ^ 2 * ε ^ 2 * Real.log (1 + lifespanScale ε) = 1 := by
  rw [lifespanScale, dite_eq_left hε]
  exact (Classical.choose_spec (existsUnique_lifespanScale hε).exists).2

theorem lifespanScale_eq_of_spec {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hspec : a ^ 2 * ε ^ 2 * Real.log (1 + a) = 1) : lifespanScale ε = a :=
  (existsUnique_lifespanScale hε).unique ⟨lifespanScale_pos hε, lifespanScale_spec hε⟩
    ⟨ha, hspec⟩

theorem lifespanScale_strictAntiOn : StrictAntiOn lifespanScale (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have h1 : 0 < ε₁ := hε₁
  have h2 : 0 < ε₂ := hε₂
  by_contra! hle
  have h1pos : 0 < lifespanScale ε₁ := lifespanScale_pos h1
  have h2pos : 0 < lifespanScale ε₂ := lifespanScale_pos h2
  have haux : scaleAux (lifespanScale ε₁) ≤ scaleAux (lifespanScale ε₂) :=
    scaleAux_strictMonoOn.monotoneOn h1pos.le h2pos.le hle
  have haux_pos : 0 < scaleAux (lifespanScale ε₁) := scaleAux_pos h1pos
  have heps : ε₁ ^ 2 < ε₂ ^ 2 := sq_lt_sq' (by linarith) hlt
  have hprod : scaleAux (lifespanScale ε₁) * ε₁ ^ 2 < scaleAux (lifespanScale ε₂) * ε₂ ^ 2 :=
    mul_lt_mul' haux heps (sq_pos_of_pos h1).le (haux_pos.trans_le haux)
  have hs1 : scaleAux (lifespanScale ε₁) * ε₁ ^ 2 = 1 := by
    rw [scaleAux]; linarith [lifespanScale_spec h1]
  have hs2 : scaleAux (lifespanScale ε₂) * ε₂ ^ 2 = 1 := by
    rw [scaleAux]; linarith [lifespanScale_spec h2]
  linarith

theorem lifespanScale_antitone {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) :
    lifespanScale ε₂ ≤ lifespanScale ε₁ :=
  lifespanScale_strictAntiOn.antitoneOn hε₁ (hε₁.trans_le h) h

theorem exists_lifespanScale_eq {A : ℝ} (hA : 0 < A) :
    ∃ ε > 0, lifespanScale ε = A := by
  have hlog : 0 < Real.log (1 + A) := Real.log_pos (by linarith)
  have hsqrt : 0 < Real.sqrt (Real.log (1 + A)) := Real.sqrt_pos.mpr hlog
  refine ⟨(A * Real.sqrt (Real.log (1 + A)))⁻¹, by positivity, ?_⟩
  refine lifespanScale_eq_of_spec (by positivity) hA ?_
  have hsq : Real.sqrt (Real.log (1 + A)) ^ 2 = Real.log (1 + A) := Real.sq_sqrt hlog.le
  field_simp [hA.ne', hsqrt.ne', hlog.ne']
  rw [hsq]

theorem tendsto_lifespanScale_atTop :
    Tendsto lifespanScale (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  set A : ℝ := max 1 B
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  obtain ⟨ε₀, hε₀_pos, hε₀_eq⟩ := exists_lifespanScale_eq hA
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Iio_mem_nhds hε₀_pos] with ε hε_lt hε_pos
  have hε0 : 0 < ε := hε_pos
  have hle : A ≤ lifespanScale ε := by
    rw [← hε₀_eq]
    exact lifespanScale_antitone hε0 hε_lt.le
  exact (le_max_right 1 B).trans hle

end LifespanScale

/-! ### Slicer sequence and nested slicing domains -/

section SlicingDomains

/-- The slicing sequence `l_j = ∑_{i=0}^j 2^{-i} = 2 - 2^{-j}` (`j ∈ ℕ`). -/
def slicer (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ i

theorem slicer_def (j : ℕ) :
    slicer j = ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ i := by rfl

@[simp]
theorem slicer_zero : slicer 0 = 1 := by
  simp [slicer_def]

theorem slicer_succ (j : ℕ) : slicer (j + 1) = slicer j + (1 / 2 : ℝ) ^ (j + 1) := by
  simp [slicer_def, Finset.sum_range_succ]

theorem slicer_eq (j : ℕ) : slicer j = 2 - (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero =>
    rw [slicer_zero]
    norm_num
  | succ j ih =>
    rw [slicer_succ, ih, pow_succ]
    ring

theorem slicer_ge_one (j : ℕ) : 1 ≤ slicer j := by
  rw [slicer_eq]
  have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem slicer_lt_two (j : ℕ) : slicer j < 2 := by
  rw [slicer_eq]
  have hpow : 0 < (1 / 2 : ℝ) ^ j := by positivity
  linarith

theorem slicer_mono : Monotone slicer := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [slicer_succ]
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
  linarith

theorem one_sub_slicer_div_succ_eq (j : ℕ) :
    1 - slicer j / slicer (j + 1) = (2 ^ (j + 1) * slicer (j + 1))⁻¹ := by
  have hpos : 0 < slicer (j + 1) := lt_of_lt_of_le zero_lt_one (slicer_ge_one (j + 1))
  have hdiff : slicer (j + 1) - slicer j = ((2 : ℝ) ^ (j + 1))⁻¹ := by
    rw [slicer_succ, add_sub_cancel_left, one_div, inv_pow]
  calc 1 - slicer j / slicer (j + 1)
      = (slicer (j + 1) - slicer j) / slicer (j + 1) := by field_simp [hpos.ne']
    _ = ((2 : ℝ) ^ (j + 1))⁻¹ / slicer (j + 1) := by rw [hdiff]
    _ = (2 ^ (j + 1) * slicer (j + 1))⁻¹ := by rw [div_eq_mul_inv, mul_inv_rev, mul_comm]

theorem one_sub_slicer_div_succ_ge (j : ℕ) :
    1 / 2 ^ (j + 2) ≤ 1 - slicer j / slicer (j + 1) := by
  rw [one_sub_slicer_div_succ_eq]
  have hpos : 0 < 2 ^ (j + 1) * slicer (j + 1) :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (slicer_ge_one (j + 1)))
  have hle : 2 ^ (j + 1) * slicer (j + 1) ≤ (2 : ℝ) ^ (j + 2) := by
    have h2 : slicer (j + 1) ≤ 2 := (slicer_lt_two (j + 1)).le
    calc 2 ^ (j + 1) * slicer (j + 1) ≤ (2 : ℝ) ^ (j + 1) * 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℝ) ^ (j + 2) := (pow_succ (2 : ℝ) (j + 1)).symm
  rw [one_div]
  exact inv_anti₀ hpos hle

/-- The `j`-th sliced domain `Σ_j = {(r, t) ∈ (0, ∞) × [0, T) : l_j M ≤ t - r ≤ r}`. -/
def slicedDomain (M T : ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < T ∧ slicer j * M ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ p.1}

theorem slicedDomain_def (M T : ℝ) (j : ℕ) :
    slicedDomain M T j =
      {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < T ∧ slicer j * M ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ p.1} := by rfl

@[simp]
theorem mem_slicedDomain {M T : ℝ} {j : ℕ} {p : ℝ × ℝ} :
    p ∈ slicedDomain M T j ↔
      0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < T ∧ slicer j * M ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ p.1 := by
  exact Iff.rfl

theorem slicedDomain_succ_subset {M T : ℝ} (hM : 0 ≤ M) (j : ℕ) :
    slicedDomain M T (j + 1) ⊆ slicedDomain M T j := by
  intro p hp
  rw [mem_slicedDomain] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2⟩
  exact (mul_le_mul_of_nonneg_right (slicer_mono (Nat.le_succ j)) hM).trans hp.2.2.2.1

theorem slicedDomain_antitone {M T : ℝ} (hM : 0 ≤ M) : Antitone (slicedDomain M T) :=
  antitone_nat_of_succ_le (slicedDomain_succ_subset hM)

/-- The limiting sliced domain `Σ_∞ = {(r, t) ∈ (0, ∞) × [0, T) : 2M ≤ t - r ≤ r}`. -/
def limitSlicedDomain (M T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < T ∧ 2 * M ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ p.1}

theorem limitSlicedDomain_def (M T : ℝ) :
    limitSlicedDomain M T =
      {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < T ∧ 2 * M ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ p.1} := by rfl

@[simp]
theorem mem_limitSlicedDomain {M T : ℝ} {p : ℝ × ℝ} :
    p ∈ limitSlicedDomain M T ↔
      0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < T ∧ 2 * M ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ p.1 := by
  exact Iff.rfl

theorem limitSlicedDomain_subset_slicedDomain {M T : ℝ} (hM : 0 ≤ M) (j : ℕ) :
    limitSlicedDomain M T ⊆ slicedDomain M T j := by
  intro p hp
  rw [mem_limitSlicedDomain] at hp
  rw [mem_slicedDomain]
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2⟩
  exact (mul_le_mul_of_nonneg_right (slicer_lt_two j).le hM).trans hp.2.2.2.1

end SlicingDomains

/-! ### Iteration exponents, d'Alembert series weight, and iteration constants -/

section IterationSequences

/-- The algebraic exponent `a_j = 2^j - 3/2` in `\label{est:j}` (`a_1 = 1/2`). -/
def iterExpA (j : ℕ) : ℝ := (2 : ℝ) ^ j - 3 / 2

theorem iterExpA_def (j : ℕ) : iterExpA j = (2 : ℝ) ^ j - 3 / 2 := by rfl

theorem iterExpA_one : iterExpA 1 = 1 / 2 := by
  rw [iterExpA_def]
  norm_num

theorem iterExpA_succ (j : ℕ) : iterExpA (j + 1) = 2 * iterExpA j + 3 / 2 := by
  rw [iterExpA_def, iterExpA_def, pow_succ']
  ring

/-- The logarithmic exponent `b_j = 2^{j-1}` in `\label{est:j}` (`b_1 = 1`). -/
def iterExpB (j : ℕ) : ℝ := (2 : ℝ) ^ (j - 1)

theorem iterExpB_def (j : ℕ) : iterExpB j = (2 : ℝ) ^ (j - 1) := by rfl

@[simp]
theorem iterExpB_one : iterExpB 1 = 1 := by
  rw [iterExpB_def]
  norm_num

theorem iterExpB_succ {j : ℕ} (hj : 1 ≤ j) : iterExpB (j + 1) = 2 * iterExpB j := by
  rw [iterExpB_def, iterExpB_def]
  have hsub : j + 1 - 1 = j - 1 + 1 := by omega
  rw [hsub, pow_succ']

/-- Partial sum `S_j = ∑_{m=1}^j m / 2^{m-1}` of the d'Alembert series bounding the `4`-power
loss in `C_{j+1}`. -/
def iterSeriesWeight (j : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 j, (m : ℝ) / (2 : ℝ) ^ (m - 1)

theorem iterSeriesWeight_def (j : ℕ) :
    iterSeriesWeight j = ∑ m ∈ Finset.Icc 1 j, (m : ℝ) / (2 : ℝ) ^ (m - 1) := by rfl

@[simp]
theorem iterSeriesWeight_zero : iterSeriesWeight 0 = 0 := by
  simp [iterSeriesWeight_def]

theorem iterSeriesWeight_succ (j : ℕ) :
    iterSeriesWeight (j + 1) = iterSeriesWeight j + ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by
  rw [iterSeriesWeight_def, iterSeriesWeight_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
  simp

theorem iterSeriesWeight_nonneg (j : ℕ) : 0 ≤ iterSeriesWeight j := by
  rw [iterSeriesWeight_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma iterSeriesWeight_eq_four_sub {j : ℕ} (hj : 1 ≤ j) :
    iterSeriesWeight j = 4 - ((j : ℝ) + 2) / (2 : ℝ) ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [iterSeriesWeight_def]
    norm_num
  | succ k hk ih =>
    rw [iterSeriesWeight_succ, ih]
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have hk1 : k = k - 1 + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, hpow]
    have h2 : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    push_cast
    field_simp [h2]
    ring

theorem iterSeriesWeight_le_four (j : ℕ) : iterSeriesWeight j ≤ 4 := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · rw [iterSeriesWeight_zero]
    norm_num
  · rw [iterSeriesWeight_eq_four_sub hj]
    have hpos : 0 < ((j : ℝ) + 2) / (2 : ℝ) ^ (j - 1) := by positivity
    linarith

/-- The iteration constant sequence `C_0 = 0`, `C_1 = C₁`, `C_{j+1} = (E / 4^j) C_j^2`. -/
def iterConst (E C₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => C₁
  | j + 2 => (E / 4 ^ (j + 1)) * iterConst E C₁ (j + 1) ^ 2

@[simp]
theorem iterConst_zero (E C₁ : ℝ) : iterConst E C₁ 0 = 0 := by rfl

@[simp]
theorem iterConst_one (E C₁ : ℝ) : iterConst E C₁ 1 = C₁ := by rfl

theorem iterConst_succ (E C₁ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    iterConst E C₁ (j + 1) = (E / 4 ^ j) * iterConst E C₁ j ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

theorem iterConst_pos {E C₁ : ℝ} (hE : 0 < E) (hC₁ : 0 < C₁) {j : ℕ} (hj : 1 ≤ j) :
    0 < iterConst E C₁ j := by
  induction j, hj using Nat.le_induction with
  | base => simpa using hC₁
  | succ k hk ih =>
    rw [iterConst_succ E C₁ hk]
    positivity

private lemma sum_Icc_mul_two_pow_succ (j : ℕ) :
    ∑ m ∈ Finset.Icc 1 (j + 1), m * 2 ^ (j + 1 - m) =
      (j + 1) + 2 * ∑ m ∈ Finset.Icc 1 j, m * 2 ^ (j - m) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), Nat.sub_self, pow_zero, mul_one, add_comm,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hsub : j + 1 - m = j - m + 1 := by omega
  rw [hsub, pow_succ']
  ring

theorem iterConst_closed_form (E C₁ : ℝ) (j : ℕ) :
    iterConst E C₁ (j + 1) =
      E ^ (2 ^ j - 1) * C₁ ^ (2 ^ j) /
        (4 : ℝ) ^ (∑ m ∈ Finset.Icc 1 j, m * 2 ^ (j - m)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterConst_succ E C₁ (by omega : 1 ≤ j + 1), ih]
    rw [sum_Icc_mul_two_pow_succ]
    have hexpE : (2 ^ j - 1) * 2 + 1 = 2 ^ (j + 1) - 1 := by
      have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hexpC : 2 ^ j * 2 = 2 ^ (j + 1) := (pow_succ 2 j).symm
    have hEpow : E ^ (2 ^ (j + 1) - 1) = E ^ ((2 ^ j - 1) * 2) * E := by
      rw [← hexpE, pow_add, pow_one]
    have h4pow :
        (4 : ℝ) ^ (j + 1 + 2 * ∑ m ∈ Finset.Icc 1 j, m * 2 ^ (j - m)) =
          (4 : ℝ) ^ (j + 1) * (4 : ℝ) ^ ((∑ m ∈ Finset.Icc 1 j, m * 2 ^ (j - m)) * 2) := by
      rw [pow_add, Nat.mul_comm 2 _]
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, hexpC, hEpow, h4pow,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

private lemma two_pow_sub_one_mul_iterSeriesWeight {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ (j - 1) * iterSeriesWeight j =
      ((∑ m ∈ Finset.Icc 1 j, m * 2 ^ (j - m) : ℕ) : ℝ) := by
  rw [iterSeriesWeight_def, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hsub : j - 1 = (m - 1) + (j - m) := by omega
  rw [hsub, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  field_simp [h2]

theorem four_rpow_iterSeriesWeight_le {j : ℕ} (hj : 1 ≤ j) :
    (4 : ℝ) ^ ((2 : ℝ) ^ (j - 1) * iterSeriesWeight j) ≤ (4 : ℝ) ^ (2 ^ (j + 1)) := by
  have hexp : (2 : ℝ) ^ (j - 1) * iterSeriesWeight j ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (j - 1) * iterSeriesWeight j
        ≤ (2 : ℝ) ^ (j - 1) * 4 :=
          mul_le_mul_of_nonneg_left (iterSeriesWeight_le_four j) (by positivity)
      _ = (2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ 2 := by norm_num
      _ = (2 : ℝ) ^ ((j - 1) + 2) := by rw [← pow_add]
      _ = ((2 ^ (j + 1) : ℕ) : ℝ) := by
          have hsub : j - 1 + 2 = j + 1 := by omega
          rw [hsub]
          norm_cast
  calc (4 : ℝ) ^ ((2 : ℝ) ^ (j - 1) * iterSeriesWeight j)
      ≤ (4 : ℝ) ^ ((2 ^ (j + 1) : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (4 : ℝ) ^ (2 ^ (j + 1)) := Real.rpow_natCast 4 (2 ^ (j + 1))

theorem iterConst_eq_rpow (E C₁ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    iterConst E C₁ (j + 1) =
      E ^ (2 ^ j - 1) * C₁ ^ (2 ^ j) /
        (4 : ℝ) ^ ((2 : ℝ) ^ (j - 1) * iterSeriesWeight j) := by
  rw [iterConst_closed_form, two_pow_sub_one_mul_iterSeriesWeight hj, Real.rpow_natCast]

theorem iterConst_ge {E C₁ : ℝ} (hE : 0 ≤ E) (hC₁ : 0 ≤ C₁) (j : ℕ) :
    E ^ (2 ^ j - 1) * C₁ ^ (2 ^ j) / (4 : ℝ) ^ (2 ^ (j + 1)) ≤ iterConst E C₁ (j + 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · rw [iterConst_one]
    simp only [pow_zero, Nat.sub_self, one_mul, pow_one, zero_add]
    have h16 : (1 : ℝ) ≤ (4 : ℝ) ^ 2 := by norm_num
    exact div_le_self hC₁ h16
  · rw [iterConst_eq_rpow E C₁ hj]
    have hnum : 0 ≤ E ^ (2 ^ j - 1) * C₁ ^ (2 ^ j) := by positivity
    have hden : 0 < (4 : ℝ) ^ ((2 : ℝ) ^ (j - 1) * iterSeriesWeight j) := by positivity
    exact div_le_div_of_nonneg_left hnum hden (four_rpow_iterSeriesWeight_le hj)

end IterationSequences

end Papers.arxiv_2605_07290
