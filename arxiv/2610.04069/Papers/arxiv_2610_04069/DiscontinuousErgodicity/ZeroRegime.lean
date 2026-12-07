module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Papers.arxiv_2610_04069.DiscontinuousErgodicity.Kernel
public import TauCeti.Probability.MarkovChain.Period

import TauCeti.Probability.Kernel.Invariance

/-!
# Parametric Transition Kernel with Discontinuous Ergodic Regime: `θ = 0` Regime

Formalizes the `θ = 0` behavior of `paramEscapeKernel 0` from Proposition 1.1 (`prop:no-continuity`,
`sec-introduction.tex:136-160`) in `arXiv:2610.04069v1`:

* Ambient-`ℤ` counting-measure boundary behavior: states `x` with `|x| ≥ 2` are never reached
  at positive times (`not_isIrreducible_paramEscapeKernel_zero`,
  `not_isAperiodic_paramEscapeKernel_zero`, `isTransient_paramEscapeKernel_zero_of_abs_ge_two`,
  `not_isPositiveRecurrent_paramEscapeKernel_zero_two`).
* Global Doeblin minorization by `(1 / 2) δ_0` on `ℤ`, `δ_0`- and `π_0`-irreducibility on `ℤ`
  (`isIrreducible_dirac_zero_paramEscapeKernel_zero`,
  `isIrreducible_invariant_paramEscapeKernel_zero`), uniform geometric total-variation mixing
  `tvDist ((paramEscapeKernel 0 ^ n) ∘ₘ μ) paramEscapeInvariant₀ ≤ 2 * (1 / 2)^n`, and uniqueness
  of `paramEscapeInvariant₀ = (1 / 6) δ_{-1} + (2 / 3) δ_0 + (1 / 6) δ_1`
  (`paramEscapeInvariant₀_def`).
* Restriction `paramEscapeSupportKernel` to the closed support `ParamEscapeSupport = {-1, 0, 1}`,
  which is counting-measure irreducible, aperiodic, positive recurrent, Doeblin-minorized, and
  uniquely stationary.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2610_04069

private lemma dirac_singleton_of_ne' {a b : ℤ} (h : a ≠ b) :
    (Measure.dirac a : Measure ℤ) {b} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton b),
    Set.indicator_of_notMem (fun hab ↦ h (Set.mem_singleton_iff.mp hab))]

/-! ### Ambient `ℤ` boundary behavior at `θ = 0` -/

private lemma paramEscapeKernel_zero_apply_eq_zero_of_abs_ge_two (x : ℤ) {y : ℤ} (hy : 2 ≤ |y|) :
    paramEscapeKernel 0 x {y} = 0 := by
  have hy_neg1 : (-1 : ℤ) ≠ y := by intro h; subst h; norm_num at hy
  have hy_0 : (0 : ℤ) ≠ y := by intro h; subst h; norm_num at hy
  have hy_1 : (1 : ℤ) ≠ y := by intro h; subst h; norm_num at hy
  by_cases hx : x = 0
  · subst hx
    rw [paramEscapeKernel_zero_state, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, _root_.smul_apply, dirac_singleton_of_ne' hy_neg1,
      dirac_singleton_of_ne' hy_0, dirac_singleton_of_ne' hy_1]
    simp
  · rw [paramEscapeKernel_zero_param_ne_zero hx, dirac_singleton_of_ne' hy_0]

private lemma paramEscapeKernel_zero_pow_apply_eq_zero_of_abs_ge_two {n : ℕ} (hn : 0 < n) (x : ℤ)
    {y : ℤ} (hy : 2 ≤ |y|) :
    (paramEscapeKernel 0 ^ n) x {y} = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one, add_comm m 1, Kernel.pow_add (paramEscapeKernel 0) 1 m, pow_one,
    Kernel.comp_apply, Measure.bind_apply (measurableSet_singleton y)
      (paramEscapeKernel 0).aemeasurable]
  simp [paramEscapeKernel_zero_apply_eq_zero_of_abs_ge_two _ hy]

/-- At `θ = 0`, `paramEscapeKernel 0` is **not** irreducible with respect to counting measure on the
ambient lattice `ℤ`: states with `|y| ≥ 2` (such as `2 : ℤ`) cannot be reached from `0`. -/
theorem not_isIrreducible_paramEscapeKernel_zero :
    ¬ (paramEscapeKernel 0).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro hall
  obtain ⟨n, hn⟩ := (Kernel.reaches_def 0 (2 : ℤ)).mp (hall 0 2)
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      dirac_singleton_of_ne' (by decide : (0 : ℤ) ≠ 2)] at hn
    exact lt_irrefl 0 hn
  · rw [paramEscapeKernel_zero_pow_apply_eq_zero_of_abs_ge_two hpos 0 (by norm_num)] at hn
    exact lt_irrefl 0 hn

/-- At `θ = 0`, `paramEscapeKernel 0` is **not** globally aperiodic on `ℤ`, because every state `x`
with `|x| ≥ 2` has empty positive return-length set and hence period `0 ≠ 1`. -/
theorem not_isAperiodic_paramEscapeKernel_zero :
    ¬ (paramEscapeKernel 0).IsAperiodic := by
  intro hap
  have hp : (paramEscapeKernel 0).period (2 : ℤ) = 0 := by
    rw [Kernel.period_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
    intro n hn
    rw [Kernel.mem_returnLengths] at hn
    rw [paramEscapeKernel_zero_pow_apply_eq_zero_of_abs_ge_two hn.1 2 (by norm_num)] at hn
    exact lt_irrefl 0 hn.2
  have hp1 : (paramEscapeKernel 0).period (2 : ℤ) = 1 := Kernel.isAperiodic_iff.mp hap 2
  omega

/-- At `θ = 0`, every integer state `x : ℤ` satisfying `2 ≤ |x|` is never revisited at positive
times and is therefore transient for `paramEscapeKernel 0`. -/
theorem isTransient_paramEscapeKernel_zero_of_abs_ge_two {x : ℤ} (hx : 2 ≤ |x|) :
    (paramEscapeKernel 0).IsTransient x := by
  rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff_tsum_eq_top]
  rw [tsum_eq_single 0]
  · rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply_of_mem rfl]
    exact ENNReal.one_ne_top
  · intro n hn
    exact paramEscapeKernel_zero_pow_apply_eq_zero_of_abs_ge_two (Nat.pos_of_ne_zero hn) x hx

/-- At `θ = 0`, no integer state `x : ℤ` with `2 ≤ |x|` is positive recurrent for
`paramEscapeKernel 0`. -/
theorem not_isPositiveRecurrent_paramEscapeKernel_zero_of_abs_ge_two {x : ℤ} (hx : 2 ≤ |x|) :
    ¬ (paramEscapeKernel 0).IsPositiveRecurrent x :=
  (isTransient_paramEscapeKernel_zero_of_abs_ge_two hx).not_isPositiveRecurrent

/-- Concrete counterexample on ambient `ℤ` at `θ = 0`: state `2 : ℤ` is not positive recurrent for
`paramEscapeKernel 0`. -/
theorem not_isPositiveRecurrent_paramEscapeKernel_zero_two :
    ¬ (paramEscapeKernel 0).IsPositiveRecurrent (2 : ℤ) :=
  not_isPositiveRecurrent_paramEscapeKernel_zero_of_abs_ge_two (by norm_num)

/-! ### Global Doeblin minorization, geometric mixing, and stationary law on `ℤ` at `θ = 0` -/

/-- Explicit stationary probability distribution of `paramEscapeKernel 0` on `ℤ`:
`π_0 = (1 / 6) δ_{-1} + (2 / 3) δ_0 + (1 / 6) δ_1`. -/
def paramEscapeInvariant₀ : Measure ℤ :=
  (1 / 6 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
    (2 / 3 : ℝ≥0∞) • Measure.dirac (0 : ℤ) +
    (1 / 6 : ℝ≥0∞) • Measure.dirac (1 : ℤ)

/-- Definitional unfolding of `paramEscapeInvariant₀`. -/
theorem paramEscapeInvariant₀_def :
    paramEscapeInvariant₀ =
      (1 / 6 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (2 / 3 : ℝ≥0∞) • Measure.dirac (0 : ℤ) +
        (1 / 6 : ℝ≥0∞) • Measure.dirac (1 : ℤ) := by rfl

/-- Mass assigned to `-1` by `paramEscapeInvariant₀`. -/
@[simp, grind =]
theorem paramEscapeInvariant₀_singleton_neg_one : paramEscapeInvariant₀ {-1} = 1 / 6 := by
  simp [paramEscapeInvariant₀_def]

/-- Mass assigned to `0` by `paramEscapeInvariant₀`. -/
@[simp, grind =]
theorem paramEscapeInvariant₀_singleton_zero : paramEscapeInvariant₀ {0} = 2 / 3 := by
  simp [paramEscapeInvariant₀_def]

/-- Mass assigned to `1` by `paramEscapeInvariant₀`. -/
@[simp, grind =]
theorem paramEscapeInvariant₀_singleton_one : paramEscapeInvariant₀ {1} = 1 / 6 := by
  simp [paramEscapeInvariant₀_def]

/-- `paramEscapeInvariant₀` assigns zero mass to every integer `x` with `2 ≤ |x|`. -/
theorem paramEscapeInvariant₀_singleton_of_abs_ge_two {x : ℤ} (hx : 2 ≤ |x|) :
    paramEscapeInvariant₀ {x} = 0 := by
  have hx_neg1 : (-1 : ℤ) ≠ x := by intro h; subst h; norm_num at hx
  have hx_0 : (0 : ℤ) ≠ x := by intro h; subst h; norm_num at hx
  have hx_1 : (1 : ℤ) ≠ x := by intro h; subst h; norm_num at hx
  rw [paramEscapeInvariant₀_def, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, _root_.smul_apply, dirac_singleton_of_ne' hx_neg1,
    dirac_singleton_of_ne' hx_0, dirac_singleton_of_ne' hx_1]
  simp

/-- `paramEscapeInvariant₀` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasureParamEscapeInvariant₀ :
    IsProbabilityMeasure paramEscapeInvariant₀ where
  measure_univ := by
    simp only [paramEscapeInvariant₀_def, _root_.add_apply, _root_.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    apply (ENNReal.toReal_eq_one_iff _).mp
    have h6 : (1 / 6 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
    have h23 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h6, h23⟩) h6, ENNReal.toReal_add h6 h23,
      ENNReal.toReal_div]
    norm_num

/-- `paramEscapeInvariant₀` is invariant under `paramEscapeKernel 0` on `ℤ`. -/
theorem invariant_paramEscapeInvariant₀ :
    (paramEscapeKernel 0).Invariant paramEscapeInvariant₀ := by
  rw [Kernel.Invariant]
  ext B _hB
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ B) (measure_ne_top _ B)).mp
  have hcomp : ((paramEscapeKernel 0) ∘ₘ paramEscapeInvariant₀) B =
      (1 / 6 : ℝ≥0∞) * Measure.dirac (0 : ℤ) B +
        (2 / 3 : ℝ≥0∞) * ((1 / 4 : ℝ≥0∞) * Measure.dirac (-1 : ℤ) B +
          (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : ℤ) B +
          (1 / 4 : ℝ≥0∞) * Measure.dirac (1 : ℤ) B) +
        (1 / 6 : ℝ≥0∞) * Measure.dirac (0 : ℤ) B := by
    rw [paramEscapeInvariant₀_def]
    simp only [Measure.comp_add, Measure.comp_smul,
      Measure.dirac_bind (paramEscapeKernel 0).measurable,
      paramEscapeKernel_zero_param_ne_zero (by decide : (-1 : ℤ) ≠ 0),
      paramEscapeKernel_zero_param_ne_zero (by decide : (1 : ℤ) ≠ 0),
      paramEscapeKernel_zero_state, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hrhs : paramEscapeInvariant₀ B =
      (1 / 6 : ℝ≥0∞) * Measure.dirac (-1 : ℤ) B +
        (2 / 3 : ℝ≥0∞) * Measure.dirac (0 : ℤ) B +
        (1 / 6 : ℝ≥0∞) * Measure.dirac (1 : ℤ) B := by
    simp [paramEscapeInvariant₀_def]
  have h6 : (1 / 6 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have h23 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have h4 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have h2 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have hd_m1 : Measure.dirac (-1 : ℤ) B ≠ ⊤ := measure_ne_top _ B
  have hd_0 : Measure.dirac (0 : ℤ) B ≠ ⊤ := measure_ne_top _ B
  have hd_1 : Measure.dirac (1 : ℤ) B ≠ ⊤ := measure_ne_top _ B
  have hsub1 : (1 / 4 : ℝ≥0∞) * Measure.dirac (-1 : ℤ) B +
      (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : ℤ) B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h4 hd_m1, ENNReal.mul_ne_top h2 hd_0⟩
  have hsub2 : (1 / 4 : ℝ≥0∞) * Measure.dirac (-1 : ℤ) B +
      (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : ℤ) B +
      (1 / 4 : ℝ≥0∞) * Measure.dirac (1 : ℤ) B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hsub1, ENNReal.mul_ne_top h4 hd_1⟩
  rw [hcomp, hrhs,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h6 hd_0,
      ENNReal.mul_ne_top h23 hsub2⟩) (ENNReal.mul_ne_top h6 hd_0),
    ENNReal.toReal_add (ENNReal.mul_ne_top h6 hd_0) (ENNReal.mul_ne_top h23 hsub2),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h6 hd_m1,
      ENNReal.mul_ne_top h23 hd_0⟩) (ENNReal.mul_ne_top h6 hd_1),
    ENNReal.toReal_add (ENNReal.mul_ne_top h6 hd_m1) (ENNReal.mul_ne_top h23 hd_0)]
  simp only [ENNReal.toReal_mul]
  rw [ENNReal.toReal_add hsub1 (ENNReal.mul_ne_top h4 hd_1),
    ENNReal.toReal_add (ENNReal.mul_ne_top h4 hd_m1) (ENNReal.mul_ne_top h2 hd_0)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

/-- Pointwise Doeblin lower bound `δ_0(B) ≤ 2 * P_0(B | x)` on `ℤ` for every `x : ℤ` and measurable
`B : Set ℤ`. -/
theorem dirac_zero_le_two_mul_paramEscapeKernel_zero (x : ℤ) ⦃B : Set ℤ⦄
    (_hB : MeasurableSet B) :
    Measure.dirac (0 : ℤ) B ≤ 2 * paramEscapeKernel 0 x B := by
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ B)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ B))).mp ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  by_cases hx : x = 0
  · subst hx
    have h4 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
    have h2 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
    have hsub : (1 / 4 : ℝ≥0∞) * Measure.dirac (-1 : ℤ) B +
        (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : ℤ) B ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h4 (measure_ne_top _ B),
        ENNReal.mul_ne_top h2 (measure_ne_top _ B)⟩
    rw [paramEscapeKernel_zero_state, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add hsub (ENNReal.mul_ne_top h4 (measure_ne_top _ B)),
      ENNReal.toReal_add (ENNReal.mul_ne_top h4 (measure_ne_top _ B))
        (ENNReal.mul_ne_top h2 (measure_ne_top _ B))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hm1 : 0 ≤ (Measure.dirac (-1 : ℤ) B).toReal := ENNReal.toReal_nonneg
    have h1 : 0 ≤ (Measure.dirac (1 : ℤ) B).toReal := ENNReal.toReal_nonneg
    linarith
  · rw [paramEscapeKernel_zero_param_ne_zero hx]
    have h0 : 0 ≤ (Measure.dirac (0 : ℤ) B).toReal := ENNReal.toReal_nonneg
    linarith

/-- Global Doeblin minorization of `paramEscapeKernel 0` on `ℤ` with weight `1 / 2` and reference
measure `Measure.dirac 0`. -/
theorem isDoeblinMinorized_paramEscapeKernel_zero :
    IsDoeblinMinorized (paramEscapeKernel 0) (1 / 2) (Measure.dirac 0) := by
  rw [isDoeblinMinorized_iff]
  refine ⟨by norm_num, inferInstance, fun x B hB ↦ ?_⟩
  have hle := dirac_zero_le_two_mul_paramEscapeKernel_zero x hB
  refine (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B))
    (measure_ne_top _ B)).mp ?_
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ B)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  linarith

/-- At `θ = 0`, `paramEscapeKernel 0` is `δ_0`-irreducible on ambient `ℤ` in the Meyn–Tweedie
sense (`sec-introduction.tex:157-160`). -/
theorem isIrreducible_dirac_zero_paramEscapeKernel_zero :
    (paramEscapeKernel 0).IsIrreducible (Measure.dirac 0) := by
  refine ⟨fun A hA hpos x ↦ ⟨1, ?_⟩⟩
  rw [pow_one]
  have h0 : (0 : ℤ) ∈ A := by
    by_contra h0
    rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0] at hpos
    exact lt_irrefl 0 hpos
  have h1 : (1 : ℝ≥0∞) ≤ 2 * paramEscapeKernel 0 x A := by
    simpa [Measure.dirac_apply_of_mem h0] using dirac_zero_le_two_mul_paramEscapeKernel_zero x hA
  by_contra hle
  simp only [not_lt, nonpos_iff_eq_zero] at hle
  rw [hle, mul_zero] at h1
  exact not_le.mpr zero_lt_one h1

/-- At `θ = 0`, `paramEscapeKernel 0` is `π_0`-irreducible on ambient `ℤ` with respect to its
unique stationary distribution `paramEscapeInvariant₀`. -/
theorem isIrreducible_invariant_paramEscapeKernel_zero :
    (paramEscapeKernel 0).IsIrreducible paramEscapeInvariant₀ := by
  refine ⟨fun A hA hpos x ↦ ?_⟩
  have hmem : (-1 : ℤ) ∈ A ∨ (0 : ℤ) ∈ A ∨ (1 : ℤ) ∈ A := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hm1, h0, h1⟩
    rw [paramEscapeInvariant₀_def, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, _root_.smul_apply, Measure.dirac_apply' _ hA,
      Set.indicator_of_notMem hm1, Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0,
      Measure.dirac_apply' _ hA, Set.indicator_of_notMem h1] at hpos
    simp at hpos
  have hx0 : (0 : ℝ≥0∞) < paramEscapeKernel 0 x {0} := by
    have hle : (1 : ℝ≥0∞) ≤ 2 * paramEscapeKernel 0 x {0} := by
      simpa [Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℤ))] using
        dirac_zero_le_two_mul_paramEscapeKernel_zero x (measurableSet_singleton 0)
    by_contra hle0
    simp only [not_lt, nonpos_iff_eq_zero] at hle0
    rw [hle0, mul_zero] at hle
    exact not_le.mpr zero_lt_one hle
  have hrestrict : (paramEscapeKernel 0 0 A) * (paramEscapeKernel 0 x {0}) ≤
      ∫⁻ y, paramEscapeKernel 0 y A ∂(paramEscapeKernel 0 x) := by
    calc (paramEscapeKernel 0 0 A) * (paramEscapeKernel 0 x {0})
        = ∫⁻ _ in ({0} : Set ℤ), paramEscapeKernel 0 0 A ∂(paramEscapeKernel 0 x) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      _ ≤ ∫⁻ y in ({0} : Set ℤ), paramEscapeKernel 0 y A ∂(paramEscapeKernel 0 x) :=
            lintegral_mono_ae ((ae_restrict_mem (measurableSet_singleton (0 : ℤ))).mono
              fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy])
      _ ≤ ∫⁻ y, paramEscapeKernel 0 y A ∂(paramEscapeKernel 0 x) :=
            lintegral_mono' Measure.restrict_le_self le_rfl
  rcases hmem with hm1 | h0 | h1
  · refine ⟨2, ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ hA]
    have h0m1 : (0 : ℝ≥0∞) < paramEscapeKernel 0 0 A := by
      rw [paramEscapeKernel_zero_state, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, Measure.dirac_apply_of_mem hm1, mul_one]
      have h4 : (0 : ℝ≥0∞) < 1 / 4 := by norm_num
      exact lt_of_lt_of_le h4 (le_self_add.trans le_self_add)
    exact lt_of_lt_of_le (ENNReal.mul_pos h0m1.ne' hx0.ne') hrestrict
  · exact isIrreducible_dirac_zero_paramEscapeKernel_zero.irreducible hA
      (by simp [Measure.dirac_apply_of_mem h0]) x
  · refine ⟨2, ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ hA]
    have h01 : (0 : ℝ≥0∞) < paramEscapeKernel 0 0 A := by
      rw [paramEscapeKernel_zero_state, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, Measure.dirac_apply_of_mem h1, mul_one]
      have h4 : (0 : ℝ≥0∞) < 1 / 4 := by norm_num
      exact lt_of_lt_of_le h4 le_add_self
    exact lt_of_lt_of_le (ENNReal.mul_pos h01.ne' hx0.ne') hrestrict

/-- Uniform geometric total-variation mixing of `paramEscapeKernel 0` on `ℤ`: for every initial
probability measure `μ` and step `n : ℕ`,
`tvDist ((paramEscapeKernel 0 ^ n) ∘ₘ μ) paramEscapeInvariant₀ ≤ 2 * (1 / 2 : ℝ) ^ n`. -/
theorem tvDist_pow_comp_paramEscapeKernel_zero_le (n : ℕ) (μ : Measure ℤ)
    [IsProbabilityMeasure μ] :
    tvDist ((paramEscapeKernel 0 ^ n) ∘ₘ μ) paramEscapeInvariant₀ ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have hbound :=
    isDoeblinMinorized_paramEscapeKernel_zero.tvDist_pow_comp_le
      (μ := μ) (μ' := paramEscapeInvariant₀) n
  rw [invariant_paramEscapeInvariant₀.pow_comp n] at hbound
  norm_num at hbound ⊢
  exact hbound

/-- Uniform statewise geometric contraction bound on `ℤ` at `θ = 0`:
`(⨆ x : ℤ, tvDist ((paramEscapeKernel 0 ^ n) x) paramEscapeInvariant₀) ≤ 2 * (1 / 2 : ℝ) ^ n`. -/
theorem iSup_tvDist_pow_paramEscapeKernel_zero_le (n : ℕ) :
    (⨆ x : ℤ, tvDist ((paramEscapeKernel 0 ^ n) x) paramEscapeInvariant₀) ≤
      2 * (1 / 2 : ℝ) ^ n := by
  refine ciSup_le fun x ↦ ?_
  simpa only [Measure.dirac_bind (paramEscapeKernel 0 ^ n).measurable] using
    tvDist_pow_comp_paramEscapeKernel_zero_le n (Measure.dirac x)

/-- Uniform ergodicity of `paramEscapeKernel 0` in total variation across all initial states on `ℤ`:
`⨆ x : ℤ, tvDist ((paramEscapeKernel 0 ^ n) x) paramEscapeInvariant₀ → 0` as `n → ∞`. -/
theorem tendsto_iSup_tvDist_pow_paramEscapeKernel_zero :
    Tendsto (fun n : ℕ ↦ ⨆ x : ℤ, tvDist ((paramEscapeKernel 0 ^ n) x) paramEscapeInvariant₀)
      atTop (𝓝 0) := by
  have hnonneg : ∀ n : ℕ,
      0 ≤ ⨆ x : ℤ, tvDist ((paramEscapeKernel 0 ^ n) x) paramEscapeInvariant₀ := by
    intro n
    have hbdd : BddAbove
        (Set.range fun x : ℤ ↦ tvDist ((paramEscapeKernel 0 ^ n) x) paramEscapeInvariant₀) := by
      refine ⟨2 * (1 / 2 : ℝ) ^ n, Set.forall_mem_range.mpr fun x ↦ ?_⟩
      simpa only [Measure.dirac_bind (paramEscapeKernel 0 ^ n).measurable] using
        tvDist_pow_comp_paramEscapeKernel_zero_le n (Measure.dirac x)
    exact tvDist_nonneg.trans (le_ciSup hbdd 0)
  have hgeom : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul 2
  exact squeeze_zero hnonneg iSup_tvDist_pow_paramEscapeKernel_zero_le hgeom

/-- Every invariant probability measure of `paramEscapeKernel 0` on `ℤ` equals
`paramEscapeInvariant₀`. -/
theorem eq_paramEscapeInvariant₀_of_invariant {π : Measure ℤ} [IsProbabilityMeasure π]
    (hπ : (paramEscapeKernel 0).Invariant π) :
    π = paramEscapeInvariant₀ :=
  isDoeblinMinorized_paramEscapeKernel_zero.eq_of_invariant (by norm_num) hπ
    invariant_paramEscapeInvariant₀

/-- `paramEscapeKernel 0` admits a unique invariant probability measure on `ℤ`. -/
theorem existsUnique_invariant_paramEscapeKernel_zero :
    ∃! π : Measure ℤ, IsProbabilityMeasure π ∧ (paramEscapeKernel 0).Invariant π :=
  ⟨paramEscapeInvariant₀, ⟨inferInstance, invariant_paramEscapeInvariant₀⟩,
    fun _ ⟨hprob, hinv⟩ ↦ by have := hprob; exact eq_paramEscapeInvariant₀_of_invariant hinv⟩

/-! ### Restriction of `paramEscapeKernel 0` to the closed support `{-1, 0, 1}` -/

/-- Closed three-state support subtype `{-1, 0, 1} ⊆ ℤ` of `paramEscapeKernel 0`. -/
abbrev ParamEscapeSupport : Type := {x : ℤ // x ∈ ({-1, 0, 1} : Set ℤ)}

/-- Measurability of the three-state support set `{-1, 0, 1} ⊆ ℤ`. -/
theorem measurableSet_paramEscapeSupport :
    MeasurableSet ({-1, 0, 1} : Set ℤ) :=
  (Set.to_countable _).measurableSet

/-- The three-state set `{-1, 0, 1} ⊆ ℤ` is closed under transitions of `paramEscapeKernel 0`. -/
theorem isClosedSet_paramEscapeKernel_zero_support :
    (paramEscapeKernel 0).IsClosedSet ({-1, 0, 1} : Set ℤ) := by
  rw [Kernel.isClosedSet_iff_forall_apply_eq_one measurableSet_paramEscapeSupport]
  intro x _
  by_cases hx : x = 0
  · subst hx
    simp only [paramEscapeKernel_zero_state, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply_of_mem (by simp), Measure.dirac_apply_of_mem (by simp),
      Measure.dirac_apply_of_mem (by simp)]
    simp only [mul_one]
    have h4 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
    have h2 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h4, h2⟩) h4, ENNReal.toReal_add h4 h2]
    norm_num
  · rw [paramEscapeKernel_zero_param_ne_zero hx]
    exact Measure.dirac_apply_of_mem (by simp)

/-- Restriction of `paramEscapeKernel 0` to its closed three-state support `ParamEscapeSupport`. -/
def paramEscapeSupportKernel : Kernel ParamEscapeSupport ParamEscapeSupport :=
  (paramEscapeKernel 0).subtype measurableSet_paramEscapeSupport

/-- Definitional unfolding of `paramEscapeSupportKernel`. -/
theorem paramEscapeSupportKernel_def :
    paramEscapeSupportKernel =
      (paramEscapeKernel 0).subtype measurableSet_paramEscapeSupport := by rfl

/-- Singleton transition probabilities of `paramEscapeSupportKernel` agree with those of
`paramEscapeKernel 0` on `ℤ`. -/
@[simp, grind =]
theorem paramEscapeSupportKernel_apply_singleton (x y : ParamEscapeSupport) :
    paramEscapeSupportKernel x {y} = paramEscapeKernel 0 x.1 {y.1} :=
  Kernel.subtype_apply_singleton (paramEscapeKernel 0) measurableSet_paramEscapeSupport x y

/-- `paramEscapeSupportKernel` is a Markov kernel on `ParamEscapeSupport`. -/
instance instIsMarkovKernelParamEscapeSupportKernel :
    IsMarkovKernel paramEscapeSupportKernel := by
  rw [paramEscapeSupportKernel_def, Kernel.isMarkovKernel_subtype_iff_isClosedSet]
  exact isClosedSet_paramEscapeKernel_zero_support

/-- Pushforward along `Subtype.val` intertwines `paramEscapeSupportKernel` with
`paramEscapeKernel 0`. -/
theorem map_paramEscapeSupportKernel :
    paramEscapeSupportKernel.map Subtype.val =
      (paramEscapeKernel 0).comap Subtype.val measurable_subtype_coe :=
  Kernel.map_subtype (paramEscapeKernel 0) measurableSet_paramEscapeSupport
    isClosedSet_paramEscapeKernel_zero_support

/-- Pushforward along `Subtype.val` intertwines all powers `paramEscapeSupportKernel ^ n` with
`paramEscapeKernel 0 ^ n`. -/
theorem map_paramEscapeSupportKernel_pow (n : ℕ) :
    (paramEscapeSupportKernel ^ n).map Subtype.val =
      (paramEscapeKernel 0 ^ n).comap Subtype.val measurable_subtype_coe :=
  Kernel.map_subtype_pow (paramEscapeKernel 0) measurableSet_paramEscapeSupport
    isClosedSet_paramEscapeKernel_zero_support n

/-- For every state `x : ParamEscapeSupport`, pushing `paramEscapeSupportKernel x` forward to `ℤ`
recovers `paramEscapeKernel 0 x.1`. -/
@[simp, grind =]
theorem map_paramEscapeSupportKernel_apply (x : ParamEscapeSupport) :
    (paramEscapeSupportKernel x).map Subtype.val = paramEscapeKernel 0 x.1 := by
  have h := congrArg (fun η : Kernel ParamEscapeSupport ℤ ↦ η x) map_paramEscapeSupportKernel
  simpa only [Kernel.map_apply _ measurable_subtype_coe, Kernel.comap_apply] using h

private lemma communicates_zero_support {x : ℤ} (hx : x ∈ ({-1, 0, 1} : Set ℤ)) :
    (paramEscapeKernel 0).Communicates 0 x := by
  rcases hx with rfl | rfl | rfl
  · rw [Kernel.communicates_def]
    refine ⟨Kernel.reaches_of_pos ?_, Kernel.reaches_of_pos ?_⟩
    · simp
    · rw [paramEscapeKernel_zero_param_ne_zero (by decide : (-1 : ℤ) ≠ 0)]
      simp
  · exact Kernel.Communicates.refl 0
  · rw [Kernel.communicates_def]
    refine ⟨Kernel.reaches_of_pos ?_, Kernel.reaches_of_pos ?_⟩
    · simp
    · rw [paramEscapeKernel_zero_param_ne_zero (by decide : (1 : ℤ) ≠ 0)]
      simp

/-- `paramEscapeSupportKernel` is irreducible with respect to counting measure on
`ParamEscapeSupport = {-1, 0, 1}`. -/
instance instIsIrreducibleParamEscapeSupportKernel :
    paramEscapeSupportKernel.IsIrreducible Measure.count := by
  rw [paramEscapeSupportKernel_def,
    Kernel.isIrreducible_subtype_iff measurableSet_paramEscapeSupport
      isClosedSet_paramEscapeKernel_zero_support]
  intro x hx y hy
  exact (communicates_zero_support hx).symm.trans (communicates_zero_support hy)

/-- Theorem form of counting-measure irreducibility of `paramEscapeSupportKernel` on
`ParamEscapeSupport`. -/
theorem isIrreducible_paramEscapeSupportKernel :
    paramEscapeSupportKernel.IsIrreducible Measure.count :=
  inferInstance

/-- `paramEscapeSupportKernel` is aperiodic on `ParamEscapeSupport`. -/
theorem isAperiodic_paramEscapeSupportKernel :
    paramEscapeSupportKernel.IsAperiodic := by
  rw [Kernel.isAperiodic_iff_period_eq_one (⟨0, by simp⟩ : ParamEscapeSupport)]
  apply Kernel.period_eq_one_of_pos_apply
  simp

/-- Every state of `ParamEscapeSupport` is positive recurrent for `paramEscapeSupportKernel`. -/
theorem isPositiveRecurrent_paramEscapeSupportKernel (x : ParamEscapeSupport) :
    paramEscapeSupportKernel.IsPositiveRecurrent x :=
  paramEscapeSupportKernel.isPositiveRecurrent_of_finite x

/-- Global Doeblin minorization of `paramEscapeSupportKernel` on `ParamEscapeSupport` with weight
`1 / 2` and reference point mass at `0`. -/
theorem isDoeblinMinorized_paramEscapeSupportKernel :
    IsDoeblinMinorized paramEscapeSupportKernel (1 / 2) (Measure.dirac ⟨0, by simp⟩) := by
  rw [isDoeblinMinorized_iff]
  refine ⟨by norm_num, inferInstance, fun x B hB ↦ ?_⟩
  rw [paramEscapeSupportKernel_def, Kernel.subtype_apply']
  have himg : MeasurableSet (Subtype.val '' B) :=
    (MeasurableEmbedding.subtype_coe measurableSet_paramEscapeSupport).measurableSet_image.mpr hB
  have hdirac : Measure.dirac (⟨0, by simp⟩ : ParamEscapeSupport) B =
      Measure.dirac (0 : ℤ) (Subtype.val '' B) := by
    rw [Measure.dirac_apply' _ hB, Measure.dirac_apply' _ himg]
    by_cases h0 : (⟨0, by simp⟩ : ParamEscapeSupport) ∈ B <;> simp [h0]
  rw [hdirac]
  exact isDoeblinMinorized_paramEscapeKernel_zero.le_apply x.1 himg

/-- `paramEscapeSupportKernel` admits a unique invariant probability measure on
`ParamEscapeSupport`. -/
theorem existsUnique_invariant_paramEscapeSupportKernel :
    ∃! π : Measure ParamEscapeSupport,
      IsProbabilityMeasure π ∧ paramEscapeSupportKernel.Invariant π := by
  have : Nonempty ParamEscapeSupport := ⟨⟨0, by simp⟩⟩
  exact Kernel.existsUnique_invariant_probabilityMeasure paramEscapeSupportKernel

end Papers.arxiv_2610_04069

end

end
