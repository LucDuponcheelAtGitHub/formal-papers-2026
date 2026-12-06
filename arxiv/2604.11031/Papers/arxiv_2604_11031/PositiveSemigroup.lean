module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import PaperLib.Analysis.Semigroups.Spectral
public import PaperLib.Analysis.UnboundedOperator.Complexification
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Semigroups.Complexification

import PaperLib.Analysis.Semigroups.KorevaarNewman
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Positive Semigroups, Resolvent Positivity, and Weis's AL-Space Theorem

This module formalizes the Banach-lattice and positive-semigroup foundations under standard
Lean axioms for `Papers/arxiv_2604_11031`:

1. **`L¹` Banach-lattice products (`WithLp 1 (E × F)`)**: solid-norm and abstract `L`-norm
   (`HasALNorm`) scoped instances together with coordinatewise order and norm simp lemmas.
2. **Growth bounds, spectral bounds, and positive `C₀`-semigroups**: classical domain growth bound
   $\omega_1(T)$ (`classicalGrowthBound`), exponential stability (`IsExponentiallyStable`),
   spectrum-determined growth (`HasSpectrumDeterminedGrowth`), the general inequality chain
   $s(A_{\mathbb{C}}) \le \omega_1(T) \le \omega_0(T) < +\infty$, resolvent positivity
   (`IsResolventPositive`) and Pringsheim continuation down to `spectralBound A`, coincidence of
   real and complex spectral bounds and classical growth bound
   ($s(A_{\mathbb{C}}) = s_{\mathbb{R}}(A) = \omega_1(T)$) for positive `C₀`-semigroups on Banach
   lattices, and Weis's spectrum-determined growth theorem ($\omega_0(T) = s(A)$) on abstract
   `L`-spaces (`[HasALNorm X]`).

## Main declarations

* `Papers.arxiv_2604_11031.instHasSolidNormWithLpOneProd`,
  `Papers.arxiv_2604_11031.instHasALNormWithLpOneProd`,
  `Papers.arxiv_2604_11031.norm_toLp_one_prod`,
  `Papers.arxiv_2604_11031.toLp_prod_nonneg_iff`
* `Papers.arxiv_2604_11031.classicalGrowthBound`,
  `Papers.arxiv_2604_11031.IsExponentiallyStable`,
  `Papers.arxiv_2604_11031.HasSpectrumDeterminedGrowth`,
  `Papers.arxiv_2604_11031.complexSpectralBound_complexify_le_classicalGrowthBound`,
  `Papers.arxiv_2604_11031.classicalGrowthBound_le_growthBound`
* `Papers.arxiv_2604_11031.IsResolventPositive`,
  `Papers.arxiv_2604_11031.IsResolventPositive.mem_resolventSet_and_resolvent_nonneg`,
  `Papers.arxiv_2604_11031.spectralBound_eq_complexSpectralBound_of_isPositive`,
  `Papers.arxiv_2604_11031.classicalGrowthBound_eq_spectralBound_of_isPositive`,
  `Papers.arxiv_2604_11031.growthBound_eq_spectralBound_of_isPositive_hasALNorm`

## Source correspondence

* `Yassine_ISS.tex`, Notation & Section 2.1 (lines 310–360):
  Banach-lattice conventions, spectral bound $s(A)$, growth bounds $\omega_0(T)$ and $\omega_1(T)$,
  resolvent positivity, $s(A) = \omega_1(T)$, and Weis's theorem on $L^1$ / `AL`-spaces.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11031

open TauCeti TauCeti.Complexification TauCeti.Semigroups

/-! ### 1. `WithLp 1 (E × F)` Banach-Lattice & `HasALNorm` Scoped Instances -/

section WithLpOneProd

variable {E F : Type*}

/-- Norm formula `‖WithLp.toLp 1 (x, y)‖ = ‖x‖ + ‖y‖` on `L¹` binary products. -/
@[simp, grind =]
theorem norm_toLp_one_prod [Norm E] [Norm F] (x : E) (y : F) :
    ‖WithLp.toLp 1 (x, y)‖ = ‖x‖ + ‖y‖ := by
  simpa using WithLp.prod_norm_eq_add (p := 1) (by simp) (WithLp.toLp 1 (x, y))

/-- Coordinatewise nonnegativity characterization on `WithLp p (E × F)`. -/
@[simp, grind =]
theorem nonneg_withLp_prod_iff {p : ℝ≥0∞} [AddCommGroup E] [Lattice E]
    [AddCommGroup F] [Lattice F] (z : WithLp p (E × F)) :
    0 ≤ z ↔ 0 ≤ z.fst ∧ 0 ≤ z.snd := by
  rfl

/-- Coordinatewise nonnegativity of `WithLp.toLp p (x, y)`. -/
theorem toLp_prod_nonneg_iff {p : ℝ≥0∞} [AddCommGroup E] [Lattice E]
    [AddCommGroup F] [Lattice F] (x : E) (y : F) :
    0 ≤ WithLp.toLp p (x, y) ↔ 0 ≤ x ∧ 0 ≤ y := by
  rfl

/-- First coordinate of `|z|` in `WithLp p (E × F)`. -/
@[simp]
theorem abs_fst_withLp_prod {p : ℝ≥0∞} [AddCommGroup E] [Lattice E]
    [AddCommGroup F] [Lattice F] (z : WithLp p (E × F)) : |z|.fst = |z.fst| := rfl

/-- Second coordinate of `|z|` in `WithLp p (E × F)`. -/
@[simp]
theorem abs_snd_withLp_prod {p : ℝ≥0∞} [AddCommGroup E] [Lattice E]
    [AddCommGroup F] [Lattice F] (z : WithLp p (E × F)) : |z|.snd = |z.snd| := rfl

/-- `WithLp 1 (E × F)` inherits a solid norm from solid norms on `E` and `F`. -/
scoped instance instHasSolidNormWithLpOneProd
    [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
    [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] :
    HasSolidNorm (WithLp 1 (E × F)) where
  solid x y h := by
    rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1]
    have h' : (|x.fst|, |x.snd|) ≤ (|y.fst|, |y.snd|) := h
    exact add_le_add (HasSolidNorm.solid h'.1) (HasSolidNorm.solid h'.2)

/-- `WithLp 1 (E × F)` inherits an abstract `L`-norm (`HasALNorm`) from `E` and `F`. -/
scoped instance instHasALNormWithLpOneProd
    [SeminormedAddCommGroup E] [Lattice E] [HasALNorm E]
    [SeminormedAddCommGroup F] [Lattice F] [HasALNorm F] :
    HasALNorm (WithLp 1 (E × F)) where
  norm_add_eq_add x y hx hy := by
    have hx' : 0 ≤ x.fst ∧ 0 ≤ x.snd := hx
    have hy' : 0 ≤ y.fst ∧ 0 ≤ y.snd := hy
    rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1,
      WithLp.add_fst, WithLp.add_snd,
      HasALNorm.norm_add_eq_add hx'.1 hy'.1, HasALNorm.norm_add_eq_add hx'.2 hy'.2]
    ring

end WithLpOneProd

/-! ### 2. Classical Growth Bound, Exponential Stability & General Spectral Inequalities -/

section GrowthAndSpectrum

private lemma ereal_le_of_forall_lt_coe {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  induction b with
  | top => exact le_top
  | bot =>
    rw [le_bot_iff, EReal.eq_bot_iff_forall_lt]
    exact fun r ↦ (h (r - 1) (EReal.bot_lt_coe (r - 1))).trans_lt
      (EReal.coe_lt_coe_iff.mpr (sub_one_lt r))
  | coe x =>
    induction a with
    | bot => exact bot_le
    | top =>
      exact False.elim ((EReal.coe_lt_top (x + 1)).not_ge
        (h (x + 1) (EReal.coe_lt_coe_iff.mpr (lt_add_one x))))
    | coe y =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦
        EReal.coe_le_coe_iff.mp (h (x + ε) (EReal.coe_lt_coe_iff.mpr (by linarith)))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Classical domain growth bound $\omega_1(T)$ of a `C₀`-semigroup `T`:
`inf {ω ∈ ℝ | ∀ x ∈ D(A), ∃ M ≥ 1, ∀ t ≥ 0, ‖T(t) x‖ ≤ M * exp (ω * t) * ‖x‖}`, valued in
`EReal`. -/
noncomputable def classicalGrowthBound (T : StronglyContinuousSemigroup X) : EReal :=
  sInf ((fun ω : ℝ ↦ (ω : EReal)) ''
    {ω : ℝ | ∀ x ∈ T.generator.domain, ∃ M : ℝ, 1 ≤ M ∧
      ∀ t : ℝ, 0 ≤ t → ‖T.realOperator t x‖ ≤ M * Real.exp (ω * t) * ‖x‖})

/-- Definitional equation for `classicalGrowthBound`. -/
theorem classicalGrowthBound_def (T : StronglyContinuousSemigroup X) :
    classicalGrowthBound T =
      sInf ((fun ω : ℝ ↦ (ω : EReal)) ''
        {ω : ℝ | ∀ x ∈ T.generator.domain, ∃ M : ℝ, 1 ≤ M ∧
          ∀ t : ℝ, 0 ≤ t → ‖T.realOperator t x‖ ≤ M * Real.exp (ω * t) * ‖x‖}) := by rfl

/-- Upper bound criterion for `classicalGrowthBound T`. -/
theorem classicalGrowthBound_le_of_bound {T : StronglyContinuousSemigroup X} {ω : ℝ}
    (h : ∀ x ∈ T.generator.domain, ∃ M : ℝ, 1 ≤ M ∧
      ∀ t : ℝ, 0 ≤ t → ‖T.realOperator t x‖ ≤ M * Real.exp (ω * t) * ‖x‖) :
    classicalGrowthBound T ≤ (ω : EReal) :=
  sInf_le ⟨ω, h, rfl⟩

/-- Every real `ω` strictly above `classicalGrowthBound T` is a valid domain growth exponent. -/
theorem exists_domain_bound_of_classicalGrowthBound_lt {T : StronglyContinuousSemigroup X} {ω : ℝ}
    (h : classicalGrowthBound T < (ω : EReal)) :
    ∀ x ∈ T.generator.domain, ∃ M : ℝ, 1 ≤ M ∧
      ∀ t : ℝ, 0 ≤ t → ‖T.realOperator t x‖ ≤ M * Real.exp (ω * t) * ‖x‖ := by
  obtain ⟨_, ⟨ω', hω', rfl⟩, hlt⟩ := sInf_lt_iff.mp h
  have hle : ω' ≤ ω := (EReal.coe_lt_coe_iff.mp hlt).le
  intro x hx
  obtain ⟨M, hM1, hM⟩ := hω' x hx
  refine ⟨M, hM1, fun t ht ↦ (hM t ht).trans ?_⟩
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  gcongr

/-- A `C₀`-semigroup `T` is *exponentially stable* (on classical solutions) if
`classicalGrowthBound T < 0`. -/
def IsExponentiallyStable (T : StronglyContinuousSemigroup X) : Prop :=
  classicalGrowthBound T < 0

/-- Definitional unfolding of `IsExponentiallyStable`. -/
theorem isExponentiallyStable_def (T : StronglyContinuousSemigroup X) :
    IsExponentiallyStable T = (classicalGrowthBound T < 0) := by rfl

/-- Logical equivalence for `IsExponentiallyStable`. -/
@[simp, grind =]
theorem isExponentiallyStable_iff (T : StronglyContinuousSemigroup X) :
    IsExponentiallyStable T ↔ classicalGrowthBound T < 0 := by rfl

/-- A `C₀`-semigroup `T` satisfies the *spectrum-determined growth property* if
`T.growthBound = complexSpectralBound T.generator.complexify`. -/
def HasSpectrumDeterminedGrowth (T : StronglyContinuousSemigroup X) : Prop :=
  T.growthBound = complexSpectralBound T.generator.complexify

/-- Definitional unfolding of `HasSpectrumDeterminedGrowth`. -/
theorem hasSpectrumDeterminedGrowth_def (T : StronglyContinuousSemigroup X) :
    HasSpectrumDeterminedGrowth T =
      (T.growthBound = complexSpectralBound T.generator.complexify) := by rfl

/-- Logical equivalence for `HasSpectrumDeterminedGrowth`. -/
@[simp, grind =]
theorem hasSpectrumDeterminedGrowth_iff (T : StronglyContinuousSemigroup X) :
    HasSpectrumDeterminedGrowth T ↔
      T.growthBound = complexSpectralBound T.generator.complexify := by rfl

/-- For any real partial linear operator `A`, its real spectral bound is at most the complex
spectral bound of `A.complexify`. -/
theorem spectralBound_le_complexSpectralBound_complexify (A : X →ₗ.[ℝ] X) :
    spectralBound A ≤ complexSpectralBound A.complexify := by
  rw [spectralBound_def, sSup_le_iff]
  rintro _ ⟨μ, hμ, rfl⟩
  have hμC : (μ : ℂ) ∈ A.complexify.spectrum := by
    rw [LinearPMap.mem_spectrum_iff, LinearPMap.ofReal_mem_resolventSet_complexify_iff]
    exact (LinearPMap.mem_spectrum_iff A μ).mp hμ
  simpa only [Complex.ofReal_re] using le_complexSpectralBound_of_mem_spectrum hμC

/-- Identification of the complex generator of `T.complexify` with `T.generator.complexify`. -/
theorem complexify_complexGenerator_eq (T : StronglyContinuousSemigroup X) :
    T.complexify.complexGenerator T.isComplexLinear_complexify = T.generator.complexify := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨z, w⟩
  exact (T.mem_complexify_complexGenerator_graph_iff z w).trans
    (T.generator.mem_graph_complexify_iff z w).symm

/-- Classical domain growth bound is bounded above by the uniform growth bound:
`classicalGrowthBound T ≤ T.growthBound`. -/
theorem classicalGrowthBound_le_growthBound (T : StronglyContinuousSemigroup X) :
    classicalGrowthBound T ≤ T.growthBound := by
  rw [T.growthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  refine classicalGrowthBound_le_of_bound fun x _ ↦ ⟨M, hb.one_le, fun t ht ↦ ?_⟩
  exact ((T.realOperator t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x))

/-- Uniform exponential stability implies classical exponential stability. -/
theorem IsUniformlyExponentiallyStable.isExponentiallyStable
    {T : StronglyContinuousSemigroup X} (h : T.IsUniformlyExponentiallyStable) :
    IsExponentiallyStable T :=
  (classicalGrowthBound_le_growthBound T).trans_lt
    (T.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mp h)

/-- On a Banach space, the complex spectral bound of `T.generator.complexify` is bounded above by
`classicalGrowthBound T` ($s(A_{\mathbb{C}}) \le \omega_1(T)$). -/
theorem complexSpectralBound_complexify_le_classicalGrowthBound [CompleteSpace X]
    (T : StronglyContinuousSemigroup X) :
    complexSpectralBound T.generator.complexify ≤ classicalGrowthBound T := by
  rw [classicalGrowthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, hω, rfl⟩
  rw [complexSpectralBound_def, sSup_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra! hlt
  obtain ⟨ω₀, M₀, hb₀⟩ := T.existsGrowthBound
  set μ : ℝ := max ω₀ (max ω z.re) + 1
  have hμ_ω₀ : ω₀ < μ := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hμ_real : μ ∈ T.generator.resolventSet := T.mem_resolventSet_generator hb₀ hμ_ω₀
  let Tc := T.complexify
  have hTc : Tc.IsComplexLinear := T.isComplexLinear_complexify
  have hgen : Tc.complexGenerator hTc = T.generator.complexify := complexify_complexGenerator_eq T
  have hμC_gen : (μ : ℂ) ∈ (Tc.complexGenerator hTc).resolventSet :=
    hgen ▸ LinearPMap.ofReal_mem_resolventSet_complexify_iff.mpr hμ_real
  let Rμ : Complexification X →L[ℂ] Complexification X :=
    (Tc.complexGenerator hTc).resolvent (μ : ℂ)
  have hRμ_eq : Rμ = (T.generator.resolvent μ).complexify := by
    dsimp only [Rμ]; rw [hgen, LinearPMap.resolvent_complexify_ofReal hμ_real]
  let F : {t : ℝ // 0 ≤ t} → Complexification X →L[ℂ] Complexification X := fun t ↦
    (Real.exp (-(ω * t.1)) : ℂ) • ((Tc.complexLinearOperator hTc t.1.toNNReal).comp Rμ)
  have hF_pt : ∀ w : Complexification X, ∃ C : ℝ, ∀ t : {t : ℝ // 0 ≤ t}, ‖F t w‖ ≤ C := by
    intro w
    obtain ⟨M₁, _, hM₁⟩ := hω _ (LinearPMap.resolvent_mem_domain hμ_real w.re)
    obtain ⟨M₂, _, hM₂⟩ := hω _ (LinearPMap.resolvent_mem_domain hμ_real w.im)
    refine ⟨M₁ * ‖T.generator.resolvent μ w.re‖ + M₂ * ‖T.generator.resolvent μ w.im‖, fun t ↦ ?_⟩
    have hRw : Rμ w = ⟨T.generator.resolvent μ w.re, T.generator.resolvent μ w.im⟩ := by
      rw [hRμ_eq]; exact Complexification.ext (ContinuousLinearMap.complexify_apply_re _ _)
        (ContinuousLinearMap.complexify_apply_im _ _)
    have hTc_app : Tc.realOperator t.1 (Rμ w) =
        ⟨T.realOperator t.1 (T.generator.resolvent μ w.re),
         T.realOperator t.1 (T.generator.resolvent μ w.im)⟩ := by
      rw [hRw, T.complexify_realOperator]
      exact Complexification.ext (ContinuousLinearMap.complexify_apply_re _ _)
        (ContinuousLinearMap.complexify_apply_im _ _)
    have happ : F t w = Real.exp (-(ω * t.1)) • Tc.realOperator t.1 (Rμ w) := by
      simp only [F, smul_apply, ContinuousLinearMap.comp_apply, Complex.coe_smul,
        Tc.realOperator_def, Tc.complexLinearOperator_apply hTc]
    rw [happ, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hbd : ‖Tc.realOperator t.1 (Rμ w)‖ ≤
        (M₁ * ‖T.generator.resolvent μ w.re‖ + M₂ * ‖T.generator.resolvent μ w.im‖) *
          Real.exp (ω * t.1) := by
      calc ‖Tc.realOperator t.1 (Rμ w)‖
          ≤ ‖(Tc.realOperator t.1 (Rμ w)).re‖ + ‖(Tc.realOperator t.1 (Rμ w)).im‖ :=
            norm_le_norm_re_add_norm_im _
        _ ≤ M₁ * Real.exp (ω * t.1) * ‖T.generator.resolvent μ w.re‖ +
              M₂ * Real.exp (ω * t.1) * ‖T.generator.resolvent μ w.im‖ := by
            rw [hTc_app]; exact add_le_add (hM₁ t.1 t.2) (hM₂ t.1 t.2)
        _ = _ := by ring
    calc Real.exp (-(ω * t.1)) * ‖Tc.realOperator t.1 (Rμ w)‖
        ≤ Real.exp (-(ω * t.1)) * ((M₁ * ‖T.generator.resolvent μ w.re‖ +
            M₂ * ‖T.generator.resolvent μ w.im‖) * Real.exp (ω * t.1)) :=
          mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = (M₁ * ‖T.generator.resolvent μ w.re‖ + M₂ * ‖T.generator.resolvent μ w.im‖) *
            (Real.exp (-(ω * t.1)) * Real.exp (ω * t.1)) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  obtain ⟨K, hK⟩ := banach_steinhaus hF_pt
  set K' : ℝ := max K 0
  have hnorm_le : ∀ t : ℝ, 0 ≤ t → ∀ w : Complexification X,
      ‖Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ w)‖ ≤
        K' * ‖w‖ * Real.exp (-((z.re - ω) * t)) := by
    intro t ht w
    have hFt : Real.exp (-(ω * t)) * ‖Tc.realOperator t (Rμ w)‖ ≤ K' * ‖w‖ := by
      have happ : F ⟨t, ht⟩ w = Real.exp (-(ω * t)) • Tc.realOperator t (Rμ w) := by
        simp only [F, smul_apply, ContinuousLinearMap.comp_apply, Complex.coe_smul,
          Tc.realOperator_def, Tc.complexLinearOperator_apply hTc]
      simpa only [happ, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
        ((F ⟨t, ht⟩).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right ((hK ⟨t, ht⟩).trans (le_max_left K 0)) (norm_nonneg w))
    rw [norm_smul, Complex.norm_exp, show (-(z * (t : ℂ))).re = -(z.re * t) by simp]
    calc Real.exp (-(z.re * t)) * ‖Tc.realOperator t (Rμ w)‖
        = Real.exp (-((z.re - ω) * t)) * (Real.exp (-(ω * t)) * ‖Tc.realOperator t (Rμ w)‖) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-((z.re - ω) * t)) * (K' * ‖w‖) :=
          mul_le_mul_of_nonneg_left hFt (Real.exp_pos _).le
      _ = K' * ‖w‖ * Real.exp (-((z.re - ω) * t)) := by ring
  have hpos : 0 < z.re - ω := sub_pos.mpr hlt
  have hint : ∀ w : Complexification X,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ w))
        (Ioi 0) := fun w ↦
    Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hpos).integrable.const_mul (K' * ‖w‖))
      (ContinuousOn.aestronglyMeasurable
        ((show Continuous (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) by fun_prop)
          |>.continuousOn.smul ((Tc.realOperator_continuousOn_Ici (Rμ w)).mono Ioi_subset_Ici_self))
        measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        simpa only [neg_mul] using hnorm_le t ht.le w)
  let J : Complexification X →L[ℂ] Complexification X :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ ∫ t in Ioi (0 : ℝ),
          Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ w)
        map_add' := fun w₁ w₂ ↦ by
          simp only [map_add, smul_add]
          exact integral_add (hint w₁).integrable (hint w₂).integrable
        map_smul' := fun c w ↦ by
          simp only [RingHom.id_apply]
          have hpt : ∀ t : ℝ, Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ (c • w)) =
              c • (Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ w)) := fun t ↦ by
            rw [map_smul, hTc.realOperator_map_smul, smul_comm]
          simp_rw [hpt]; exact integral_smul c _ }
      (K' / (z.re - ω))
      (fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ w)‖
            ≤ ∫ t in Ioi (0 : ℝ), K' * ‖w‖ * Real.exp (-(z.re - ω) * t) :=
              norm_integral_le_of_norm_le
                ((exp_neg_integrableOn_Ioi 0 hpos).integrable.const_mul (K' * ‖w‖))
                ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
                  simpa only [neg_mul] using hnorm_le t ht.le w)
          _ = K' / (z.re - ω) * ‖w‖ := by
              rw [integral_const_mul]
              have heval : ∫ t in Ioi (0 : ℝ), Real.exp (-(z.re - ω) * t) = (z.re - ω)⁻¹ := by
                simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one,
                  one_div, neg_mul, zero_add] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hpos
              rw [heval, div_eq_mul_inv]; ring)
  let L : Complexification X →L[ℂ] Complexification X := Rμ + ((μ : ℂ) - z) • J
  have hJ_left : ∀ u : (Tc.complexGenerator hTc).domain,
      J (z • (u : Complexification X) - Tc.complexGenerator hTc u) =
        Rμ (u : Complexification X) := by
    intro u
    let v : Complexification X := z • (u : Complexification X) - Tc.complexGenerator hTc u
    have hRμu_dom : Rμ (u : Complexification X) ∈ (Tc.complexGenerator hTc).domain :=
      LinearPMap.resolvent_mem_domain hμC_gen _
    have hRμv : Rμ v = z • Rμ (u : Complexification X) -
        Tc.complexGenerator hTc ⟨Rμ (u : Complexification X), hRμu_dom⟩ := by
      simp only [v, map_sub, map_smul]
      congr 1
      exact (LinearPMap.resolvent_apply_comm hμC_gen u)
    have htend0 : Tendsto
        (fun τ : ℝ ↦ Complex.exp (-(z * (τ : ℂ))) • Tc.realOperator τ (Rμ u))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ hnorm_le τ hτ u) ?_
      have htend_exp : Tendsto (fun τ : ℝ ↦ Real.exp (-((z.re - ω) * τ))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
      simpa only [mul_zero] using htend_exp.const_mul (K' * ‖(u : Complexification X)‖)
    have hftc_τ : ∀ τ : ℝ, 0 ≤ τ →
        ∫ t in (0 : ℝ)..τ, Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ v) =
          Rμ (u : Complexification X) -
            Complex.exp (-(z * (τ : ℂ))) • Tc.realOperator τ (Rμ (u : Complexification X)) := by
      intro τ hτ
      have h1 := StronglyContinuousSemigroup.exp_neg_smul_realOperator_sub_eq_integral
        Tc hTc z hτ ⟨Rμ (u : Complexification X), hRμu_dom⟩
      have hneg : ∀ t : ℝ, Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ v) =
          -(Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t
              (Tc.complexGenerator hTc ⟨Rμ (u : Complexification X), hRμu_dom⟩ -
                z • Rμ (u : Complexification X))) := fun t ↦ by
        rw [hRμv, ← neg_sub (Tc.complexGenerator hTc _) (z • _), map_neg, smul_neg]
      simp_rw [hneg]; rw [intervalIntegral.integral_neg, ← h1]; abel
    have htend_int : Tendsto
        (fun τ : ℝ ↦ ∫ t in (0 : ℝ)..τ, Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ v))
        atTop (𝓝 (J v)) :=
      intervalIntegral_tendsto_integral_Ioi 0 (hint v) tendsto_id
    have htend_rhs : Tendsto (fun τ : ℝ ↦ Rμ (u : Complexification X) -
          Complex.exp (-(z * (τ : ℂ))) • Tc.realOperator τ (Rμ (u : Complexification X)))
        atTop (𝓝 (Rμ (u : Complexification X))) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub htend0
    exact tendsto_nhds_unique htend_int
      (htend_rhs.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ (hftc_τ τ hτ).symm))
  have hL_left : ∀ u : (Tc.complexGenerator hTc).domain,
      L (z • (u : Complexification X) - Tc.complexGenerator hTc u) =
        (u : Complexification X) := by
    intro u
    simp only [L, add_apply, smul_apply, hJ_left u]
    have hsplit : z • (u : Complexification X) - Tc.complexGenerator hTc u =
        ((μ : ℂ) • (u : Complexification X) - Tc.complexGenerator hTc u) -
          ((μ : ℂ) - z) • (u : Complexification X) := by module
    rw [hsplit, map_sub, map_smul, LinearPMap.resolvent_smul_sub_apply hμC_gen u]; abel
  have hJ_comm_Rμ : ∀ w : Complexification X, J (Rμ w) = Rμ (J w) := fun w ↦ by
    change (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ (Rμ w))) =
      Rμ (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • Tc.realOperator t (Rμ w))
    rw [← Rμ.integral_comp_comm (hint w).integrable]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [map_smul, StronglyContinuousSemigroup.realOperator_resolvent_comm Tc hTc hμC_gen t (Rμ w)]
  have hsurj : Function.Surjective
      (fun u : (Tc.complexGenerator hTc).domain ↦
        z • (u : Complexification X) - Tc.complexGenerator hTc u) := by
    intro w
    let u₀ : (Tc.complexGenerator hTc).domain := ⟨Rμ w, LinearPMap.resolvent_mem_domain hμC_gen w⟩
    have hJw : J w = Rμ (Rμ w + ((μ : ℂ) - z) • J w) := by
      have h1 := hJ_left u₀
      have h2 : z • (u₀ : Complexification X) - Tc.complexGenerator hTc u₀ =
          w + (z - (μ : ℂ)) • Rμ w := by
        dsimp only [u₀, Rμ]; rw [LinearPMap.apply_resolvent hμC_gen w]; module
      rw [h2, map_add, map_smul, hJ_comm_Rμ w] at h1
      have h3 : J w = Rμ (Rμ w) - (z - (μ : ℂ)) • Rμ (J w) := eq_sub_of_add_eq h1
      have hneg : -((z - (μ : ℂ)) • Rμ (J w)) = ((μ : ℂ) - z) • Rμ (J w) := by
        rw [← neg_smul, neg_sub]
      rw [sub_eq_add_neg, hneg, ← map_smul, ← map_add] at h3
      exact h3
    set v : Complexification X := w + ((μ : ℂ) - z) • (Rμ w + ((μ : ℂ) - z) • J w)
    have hLw : L w = Rμ v := by
      change Rμ w + ((μ : ℂ) - z) • J w = Rμ (w + ((μ : ℂ) - z) • (Rμ w + ((μ : ℂ) - z) • J w))
      conv_lhs => rw [hJw]
      rw [← map_smul, ← map_add]
    refine ⟨⟨Rμ v, LinearPMap.resolvent_mem_domain hμC_gen v⟩, ?_⟩
    dsimp only [Rμ]; rw [LinearPMap.apply_resolvent hμC_gen v]
    change z • Rμ v - ((μ : ℂ) • Rμ v - v) = w
    have hexp : z • Rμ v - ((μ : ℂ) • Rμ v - v) = v - ((μ : ℂ) - z) • Rμ v := by module
    rw [hexp, ← hLw]
    change (w + ((μ : ℂ) - z) • (Rμ w + ((μ : ℂ) - z) • J w)) -
      ((μ : ℂ) - z) • (Rμ w + ((μ : ℂ) - z) • J w) = w
    abel
  have hz_res : z ∈ T.generator.complexify.resolventSet := by
    rw [← hgen]
    exact LinearPMap.IsResolventAt.mem_resolventSet
      (LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub.mpr ⟨hsurj, hL_left⟩)
  exact (LinearPMap.mem_spectrum_iff _ z).mp hz hz_res

/-- Full growth and spectral inequality chain on a Banach space:
`spectralBound T.generator ≤ complexSpectralBound T.generator.complexify`,
`complexSpectralBound T.generator.complexify ≤ classicalGrowthBound T`,
`classicalGrowthBound T ≤ T.growthBound`, and `T.growthBound < ⊤`. -/
theorem spectral_and_growth_chain [CompleteSpace X] (T : StronglyContinuousSemigroup X) :
    spectralBound T.generator ≤ complexSpectralBound T.generator.complexify ∧
      complexSpectralBound T.generator.complexify ≤ classicalGrowthBound T ∧
      classicalGrowthBound T ≤ T.growthBound ∧
      T.growthBound < ⊤ :=
  ⟨spectralBound_le_complexSpectralBound_complexify T.generator,
    complexSpectralBound_complexify_le_classicalGrowthBound T,
    classicalGrowthBound_le_growthBound T,
    T.growthBound_lt_top⟩

end GrowthAndSpectrum

/-! ### 2b. Resolvent Positivity, Positive Semigroups & Weis's AL-Space Theorem -/

section ResolventPositiveAndWeis

/-- A real unbounded operator `A : X →ₗ.[ℝ] X` on a partially ordered normed space is
*resolvent positive* if there exists `ω : ℝ` such that `(ω, ∞) ⊆ A.resolventSet` and
`A.resolvent μ` is positive for every `μ > ω`. -/
def IsResolventPositive {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
    (A : X →ₗ.[ℝ] X) : Prop :=
  ∃ ω : ℝ, ∀ μ : ℝ, ω < μ → μ ∈ A.resolventSet ∧ ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent μ x

/-- Definitional unfolding of `IsResolventPositive`. -/
theorem isResolventPositive_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] (A : X →ₗ.[ℝ] X) :
    IsResolventPositive A =
      (∃ ω : ℝ, ∀ μ : ℝ, ω < μ →
        μ ∈ A.resolventSet ∧ ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent μ x) := by rfl

/-- Logical equivalence for `IsResolventPositive`. -/
@[simp, grind =]
theorem isResolventPositive_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] (A : X →ₗ.[ℝ] X) :
    IsResolventPositive A ↔
      ∃ ω : ℝ, ∀ μ : ℝ, ω < μ →
        μ ∈ A.resolventSet ∧ ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent μ x := by rfl

/-- Every resolvent-positive operator is automatically closed. -/
theorem IsResolventPositive.isClosed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] {A : X →ₗ.[ℝ] X} (hA : IsResolventPositive A) : A.IsClosed := by
  obtain ⟨ω, hω⟩ := hA
  exact LinearPMap.isClosed_of_mem_resolventSet (hω (ω + 1) (lt_add_one ω)).1

private lemma pow_apply_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] {T : X →L[ℝ] X} (hT : ∀ x : X, 0 ≤ x → 0 ≤ T x) :
    ∀ (k : ℕ) {x : X}, 0 ≤ x → 0 ≤ (T ^ k) x := by
  intro k
  induction k with
  | zero => intro x hx; simpa [ContinuousLinearMap.one_def] using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hT _ (ih hx)

section BanachLatticePositivity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- **Pringsheim continuation for resolvent-positive operators**: if `A` is resolvent positive on
a Banach lattice `X`, then for *every* real `μ` with `spectralBound A < μ`, we have
`μ ∈ A.resolventSet` and `A.resolvent μ` is positive (`0 ≤ x → 0 ≤ A.resolvent μ x`). -/
theorem IsResolventPositive.mem_resolventSet_and_resolvent_nonneg {A : X →ₗ.[ℝ] X}
    (hA : IsResolventPositive A) {μ : ℝ} (hμ : spectralBound A < (μ : EReal)) :
    μ ∈ A.resolventSet ∧ ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent μ x := by
  have hres_ge : ∀ ν : ℝ, μ ≤ ν → ν ∈ A.resolventSet := fun ν hμν ↦
    mem_resolventSet_of_spectralBound_lt (hμ.trans_le (EReal.coe_le_coe_iff.mpr hμν))
  refine ⟨hres_ge μ le_rfl, ?_⟩
  obtain ⟨ω₀, hω₀⟩ := hA
  set lam1 : ℝ := max μ ω₀ + 1
  let S : Set ℝ := {α : ℝ | μ ≤ α ∧ ∀ ν : ℝ, α ≤ ν → ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent ν x}
  have hlam1_S : lam1 ∈ S := ⟨by dsimp [lam1]; linarith [le_max_left μ ω₀],
    fun ν hν x hx ↦ (hω₀ ν (by dsimp [lam1] at hν; linarith [le_max_right μ ω₀])).2 x hx⟩
  have hbdd : BddBelow S := ⟨μ, fun α hα ↦ hα.1⟩
  have hne : S.Nonempty := ⟨lam1, hlam1_S⟩
  set α₀ : ℝ := sInf S
  have hμ_le_α₀ : μ ≤ α₀ := le_csInf hne fun α hα ↦ hα.1
  have hα₀_res : α₀ ∈ A.resolventSet := hres_ge α₀ hμ_le_α₀
  have hgt_nonneg : ∀ ν : ℝ, α₀ < ν → ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent ν x := by
    intro ν hν x hx
    obtain ⟨α, hαS, hαν⟩ := (csInf_lt_iff hbdd hne).mp hν
    exact hαS.2 ν hαν.le x hx
  have hα₀_nonneg : ∀ x : X, 0 ≤ x → 0 ≤ A.resolvent α₀ x := by
    intro x hx
    set K : ℝ := 2 * (‖A.resolvent α₀‖ + 1)
    let seq : ℕ → ℝ := fun n ↦ α₀ + 1 / ((n : ℝ) + K)
    have hseq_gt : ∀ n : ℕ, α₀ < seq n := fun n ↦ by
      dsimp [seq]; linarith [div_pos one_pos (show (0 : ℝ) < (n : ℝ) + K by positivity)]
    have htend : Tendsto (fun n : ℕ ↦ A.resolvent (seq n) x) atTop (𝓝 (A.resolvent α₀ x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
          Tendsto (fun n : ℕ ↦ 2 * ‖A.resolvent α₀‖ ^ 2 * ‖x‖ / ((n : ℝ) + K)) atTop (𝓝 0))
      have hdenom_pos : 0 < (n : ℝ) + K := by positivity
      have hdiff : ‖seq n - α₀‖ = 1 / ((n : ℝ) + K) := by
        dsimp [seq]
        rw [add_sub_cancel_left]
        simpa only [Real.norm_eq_abs] using abs_of_pos (div_pos one_pos hdenom_pos)
      have hq_le : ‖seq n - α₀‖ * ‖A.resolvent α₀‖ ≤ 1 / 2 := by
        rw [hdiff, div_mul_eq_mul_div, one_mul, div_le_iff₀ hdenom_pos]
        dsimp [K]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hnr : 0 ≤ ‖A.resolvent α₀‖ := norm_nonneg _
        linarith
      have htrunc := LinearPMap.norm_resolvent_sub_sum_le hα₀_res
        (hq_le.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)) 1
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, zero_add, pow_one,
        one_smul] at htrunc
      calc ‖A.resolvent (seq n) x - A.resolvent α₀ x‖
          ≤ ‖A.resolvent (seq n) - A.resolvent α₀‖ * ‖x‖ := by
            rw [← sub_apply]; exact (A.resolvent (seq n) - A.resolvent α₀).le_opNorm x
        _ ≤ (‖A.resolvent α₀‖ * (‖seq n - α₀‖ * ‖A.resolvent α₀‖) /
              (1 - ‖seq n - α₀‖ * ‖A.resolvent α₀‖)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right htrunc (norm_nonneg x)
        _ ≤ (‖A.resolvent α₀‖ * (‖seq n - α₀‖ * ‖A.resolvent α₀‖) / (1 / 2)) * ‖x‖ := by
            gcongr; linarith
        _ = 2 * ‖A.resolvent α₀‖ ^ 2 * ‖x‖ / ((n : ℝ) + K) := by rw [hdiff]; ring
    exact isClosed_nonneg.mem_of_tendsto htend
      (Eventually.of_forall fun n ↦ hgt_nonneg (seq n) (hseq_gt n) x hx)
  have hα₀_S : α₀ ∈ S := ⟨hμ_le_α₀, fun ν hν x hx ↦
    hν.eq_or_lt.elim (fun h ↦ h ▸ hα₀_nonneg x hx) (fun h ↦ hgt_nonneg ν h x hx)⟩
  have hα₀_eq : α₀ = μ := by
    by_contra hne_μ
    have hlt_μ : μ < α₀ := hμ_le_α₀.lt_of_ne' hne_μ
    set δ : ℝ := min ((α₀ - μ) / 2) (1 / (2 * (‖A.resolvent α₀‖ + 1)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    set β : ℝ := α₀ - δ
    have hβ_S : β ∈ S := by
      have hμ_le_β : μ ≤ β := by
        dsimp [β]
        linarith [min_le_left ((α₀ - μ) / 2) (1 / (2 * (‖A.resolvent α₀‖ + 1)))]
      refine ⟨hμ_le_β, fun ν hν x hx ↦ ?_⟩
      rcases le_or_gt α₀ ν with hge | hlt_ν
      · exact hα₀_S.2 ν hge x hx
      · have hsub_pos : 0 < α₀ - ν := sub_pos.mpr hlt_ν
        have hnorm_lt : ‖ν - α₀‖ * ‖A.resolvent α₀‖ < 1 := by
          rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos hsub_pos]
          have h1 : (α₀ - ν) * ‖A.resolvent α₀‖ ≤
              (1 / (2 * (‖A.resolvent α₀‖ + 1))) * ‖A.resolvent α₀‖ :=
            mul_le_mul_of_nonneg_right
              ((show α₀ - ν ≤ δ by dsimp [β] at hν; linarith).trans (min_le_right _ _))
              (norm_nonneg _)
          have h2 : (1 / (2 * (‖A.resolvent α₀‖ + 1))) * ‖A.resolvent α₀‖ < 1 := by
            rw [one_div_mul_eq_div, div_lt_one (by positivity)]
            linarith [norm_nonneg (A.resolvent α₀)]
          exact h1.trans_lt h2
        have htend : Tendsto
            (fun N : ℕ ↦ (∑ n ∈ Finset.range N, (α₀ - ν) ^ n • A.resolvent α₀ ^ (n + 1)) x)
            atTop (𝓝 (A.resolvent ν x)) :=
          ((ContinuousLinearMap.apply ℝ X x).continuous.tendsto _).comp
            (LinearPMap.hasSum_resolvent hα₀_res hnorm_lt).tendsto_sum_nat
        refine isClosed_nonneg.mem_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
        change 0 ≤ (∑ n ∈ Finset.range N, (α₀ - ν) ^ n • A.resolvent α₀ ^ (n + 1)) x
        rw [sum_apply]
        exact Finset.sum_nonneg fun n _ ↦ by
          rw [smul_apply]
          exact smul_nonneg (pow_nonneg hsub_pos.le n) (pow_apply_nonneg hα₀_nonneg (n + 1) hx)
    have hle := csInf_le hbdd hβ_S
    change α₀ ≤ α₀ - δ at hle
    linarith
  exact (hα₀_eq ▸ hα₀_S).2 μ le_rfl

/-- **Antitone monotonicity of the resolvent on `(spectralBound A, ∞)`**: for a resolvent-positive
operator `A` on a Banach lattice, `spectralBound A < μ ≤ lam` and `0 ≤ x` imply
`0 ≤ A.resolvent lam x ≤ A.resolvent μ x`. -/
theorem IsResolventPositive.resolvent_antitone {A : X →ₗ.[ℝ] X}
    (hA : IsResolventPositive A) {μ lam : ℝ} (hμ : spectralBound A < (μ : EReal))
    (hμlam : μ ≤ lam) {x : X} (hx : 0 ≤ x) :
    0 ≤ A.resolvent lam x ∧ A.resolvent lam x ≤ A.resolvent μ x := by
  have hμ' := hA.mem_resolventSet_and_resolvent_nonneg hμ
  have hlam' := hA.mem_resolventSet_and_resolvent_nonneg
    (hμ.trans_le (EReal.coe_le_coe_iff.mpr hμlam))
  refine ⟨hlam'.2 x hx, ?_⟩
  rw [← sub_nonneg, LinearPMap.resolvent_sub_resolvent_apply hμ'.1 hlam'.1 x]
  exact smul_nonneg (sub_nonneg.mpr hμlam) (hμ'.2 _ (hlam'.2 x hx))

/-- Every positive `C₀`-semigroup on a Banach lattice has a resolvent-positive generator. -/
theorem isResolventPositive_generator_of_isPositive {T : StronglyContinuousSemigroup X}
    (hT : T.IsPositive) : IsResolventPositive T.generator := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  exact ⟨ω, fun μ hμ ↦ ⟨T.mem_resolventSet_generator hb hμ,
    fun x hx ↦ hT.resolvent_nonneg isClosed_nonneg hb hμ hx⟩⟩

/-- For a positive `C₀`-semigroup `T` on a Banach lattice, every real `μ` strictly above
`spectralBound T.generator` belongs to `T.generator.resolventSet` with `R(μ, A) ≥ 0`. -/
theorem mem_resolventSet_and_resolvent_nonneg_of_isPositive {T : StronglyContinuousSemigroup X}
    (hT : T.IsPositive) {μ : ℝ} (hμ : spectralBound T.generator < (μ : EReal)) :
    μ ∈ T.generator.resolventSet ∧ ∀ x : X, 0 ≤ x → 0 ≤ T.generator.resolvent μ x :=
  (isResolventPositive_generator_of_isPositive hT).mem_resolventSet_and_resolvent_nonneg hμ

/-- Antitone resolvent monotonicity on `(spectralBound T.generator, ∞)` for any positive
`C₀`-semigroup `T` on a Banach lattice. -/
theorem resolvent_antitone_of_isPositive {T : StronglyContinuousSemigroup X}
    (hT : T.IsPositive) {μ lam : ℝ} (hμ : spectralBound T.generator < (μ : EReal))
    (hμlam : μ ≤ lam) {x : X} (hx : 0 ≤ x) :
    0 ≤ T.generator.resolvent lam x ∧
      T.generator.resolvent lam x ≤ T.generator.resolvent μ x :=
  (isResolventPositive_generator_of_isPositive hT).resolvent_antitone hμ hμlam hx

private lemma integral_nonneg_of_ae_nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → X} (hf : Integrable f ν) (hnn : ∀ᵐ a ∂ν, 0 ≤ f a) :
    0 ≤ ∫ a, f a ∂ν := by
  by_contra hnot
  have hconv : Convex ℝ {x : X | 0 ≤ x} := fun _ hx _ hy _ _ ha hb _ ↦
    add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  obtain ⟨φ, u, hφ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv isClosed_nonneg hnot
  have hu_pos : 0 < u := by simpa only [map_zero] using hφ_lt 0 le_rfl
  have hφ_nonpos (y : X) (hy : 0 ≤ y) : φ y ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlt := hφ_lt (((u + 1) / φ y) • y) (smul_nonneg (div_nonneg (by linarith) hpos.le) hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
    linarith
  have hint_nonpos : ∫ a, φ (f a) ∂ν ≤ 0 :=
    integral_nonpos_of_ae (hnn.mono fun a ha ↦ hφ_nonpos (f a) ha)
  rw [φ.integral_comp_comm hf] at hint_nonpos
  linarith

private lemma intervalIntegral_mono_on_nonneg {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → X}
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hle : ∀ s ∈ Icc 0 t, f s ≤ g s) :
    (∫ s in (0 : ℝ)..t, f s) ≤ ∫ s in (0 : ℝ)..t, g s := by
  rw [← sub_nonneg, ← intervalIntegral.integral_sub hg hf, intervalIntegral.integral_of_le ht]
  exact integral_nonneg_of_ae_nonneg (hg.sub hf).1
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ sub_nonneg.mpr (hle s ⟨hs.1.le, hs.2⟩))

omit [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] in
private lemma exp_neg_smul_realOperator_sub_eq_integral_real (T : StronglyContinuousSemigroup X)
    (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : T.generator.domain) :
    Real.exp (-(lam * t)) • T.realOperator t (x : X) - (x : X) =
      ∫ s in (0 : ℝ)..t,
        Real.exp (-(lam * s)) • T.realOperator s (T.generator x - lam • (x : X)) := by
  let Ax : X := T.generator x
  let f : ℝ → X := fun s ↦ Real.exp (-(lam * s)) • T.realOperator s (x : X)
  let f' : ℝ → X := fun s ↦ Real.exp (-(lam * s)) • T.realOperator s (Ax - lam • (x : X))
  have hx_dom : (x : X) ∈ T.domain := by rw [← T.generator_domain]; exact x.property
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (show Continuous (fun s : ℝ ↦ Real.exp (-(lam * s))) by fun_prop).continuousOn.smul
      ((T.realOperator_continuousOn_Ici (x : X)).mono fun _ hs ↦ hs.1)
  have hf'_int : IntervalIntegrable f' volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht]
    exact (show Continuous (fun s : ℝ ↦ Real.exp (-(lam * s))) by fun_prop).continuousOn.smul
      ((T.realOperator_continuousOn_Ici _).mono fun _ hs ↦ hs.1)
  have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(lam * r)))
        (-lam * Real.exp (-(lam * s))) s := by
      have h := (Real.hasDerivAt_exp (s * -lam)).comp s (hasDerivAt_mul_const (-lam))
      have heq : (fun r : ℝ ↦ Real.exp (r * -lam)) = fun r ↦ Real.exp (-(lam * r)) := by
        funext r; congr 1; ring
      rw [← heq]; exact h.congr_deriv (by ring_nf)
    have horbit : HasDerivAt (fun r : ℝ ↦ T.realOperator r (x : X)) (T.realOperator s Ax) s := by
      have h1 := (T.realOperator_hasDerivWithinAt_Ici ⟨(x : X), hx_dom⟩ hs.1.le).hasDerivAt
        (Ici_mem_nhds hs.1)
      rwa [T.realOperator_generator_map ⟨(x : X), hx_dom⟩] at h1
    refine (hexp.smul horbit).congr_deriv ?_
    simp only [f', map_sub, map_smul, smul_sub, smul_smul]; module
  simpa only [f, f', Ax, mul_zero, neg_zero, Real.exp_zero, one_smul, T.realOperator_zero_apply]
    using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf_cont hf_deriv hf'_int).symm

/-- Finite-horizon Laplace integral upper bound against the resolvent on the positive cone:
for `T.IsPositive`, `spectralBound T.generator < lam`, `0 ≤ t`, and `0 ≤ w`,
`0 ≤ ∫ s in 0..t, exp (-(lam * s)) • T(s) w ≤ R(lam, A) w`. -/
theorem intervalIntegral_exp_realOperator_le_resolvent_of_isPositive
    {T : StronglyContinuousSemigroup X} (hT : T.IsPositive) {lam t : ℝ}
    (hlam : spectralBound T.generator < (lam : EReal)) (ht : 0 ≤ t) {w : X} (hw : 0 ≤ w) :
    0 ≤ (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) • T.realOperator s w) ∧
      (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) • T.realOperator s w) ≤
        T.generator.resolvent lam w := by
  obtain ⟨hlam_res, hlam_pos⟩ := mem_resolventSet_and_resolvent_nonneg_of_isPositive hT hlam
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-(lam * s)) • T.realOperator s w) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht]
    exact (show Continuous (fun s : ℝ ↦ Real.exp (-(lam * s))) by fun_prop).continuousOn.smul
      ((T.realOperator_continuousOn_Ici w).mono fun _ hs ↦ hs.1)
  have h0_le : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) • T.realOperator s w := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral_mono_on_nonneg ht intervalIntegrable_const hint fun s _ ↦
        smul_nonneg (Real.exp_pos _).le (hT.realOperator_nonneg s hw)
  refine ⟨h0_le, ?_⟩
  let u : T.generator.domain := ⟨T.generator.resolvent lam w,
    LinearPMap.resolvent_mem_domain hlam_res w⟩
  have hftc := exp_neg_smul_realOperator_sub_eq_integral_real T lam ht u
  have hAu : T.generator u - lam • (u : X) = -w := by
    dsimp [u]; rw [LinearPMap.apply_resolvent hlam_res w]; abel
  simp only [hAu, map_neg, smul_neg, intervalIntegral.integral_neg] at hftc
  have heq : (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) • T.realOperator s w) =
      T.generator.resolvent lam w -
        Real.exp (-(lam * t)) • T.realOperator t (T.generator.resolvent lam w) := by
    dsimp [u] at hftc
    exact eq_sub_of_add_eq (by
      have h1 : (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) • T.realOperator s w) +
          (Real.exp (-(lam * t)) • T.realOperator t (T.generator.resolvent lam w) -
            T.generator.resolvent lam w) = 0 := by
        rw [hftc, add_neg_cancel]
      rw [← sub_eq_zero, ← h1]
      abel)
  rw [heq, sub_le_self_iff]
  exact smul_nonneg (Real.exp_pos _).le (hT.realOperator_nonneg t (hlam_pos w hw))

/-- For any positive `C₀`-semigroup `T` on a Banach lattice, `classicalGrowthBound T` equals
`spectralBound T.generator` ($\omega_1(T) = s(A)$). -/
theorem classicalGrowthBound_eq_spectralBound_of_isPositive {T : StronglyContinuousSemigroup X}
    (hT : T.IsPositive) :
    classicalGrowthBound T = spectralBound T.generator := by
  refine le_antisymm ?_
    ((spectralBound_le_complexSpectralBound_complexify T.generator).trans
      (complexSpectralBound_complexify_le_classicalGrowthBound T))
  refine ereal_le_of_forall_lt_coe fun lam hlam ↦ ?_
  refine classicalGrowthBound_le_of_bound fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · exact ⟨1, le_rfl, fun t _ ↦ by rw [hx0, map_zero, norm_zero, mul_zero]⟩
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : T.generator.domain := ⟨x, hx⟩
    let v : X := T.generator u - lam • x
    set M : ℝ := max 1 (1 + ‖T.generator.resolvent lam‖ * ‖v‖ / ‖x‖)
    refine ⟨M, le_max_left _ _, fun t ht ↦ ?_⟩
    have hftc := exp_neg_smul_realOperator_sub_eq_integral_real T lam ht u
    have hint_w : ∀ w : X, IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-(lam * s)) • T.realOperator s w) volume 0 t := fun w ↦ by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht]
      exact (show Continuous (fun s : ℝ ↦ Real.exp (-(lam * s))) by fun_prop).continuousOn.smul
        ((T.realOperator_continuousOn_Ici w).mono fun _ hs ↦ hs.1)
    have hmono_T : ∀ s : ℝ, Monotone (T.realOperator s) := fun s a b hab ↦ by
      rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hT.realOperator_nonneg s hab
    have habs_int : |∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) • T.realOperator s v| ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) • T.realOperator s |v| :=
      sup_le
        (intervalIntegral_mono_on_nonneg ht (hint_w v) (hint_w |v|) fun s _ ↦
          smul_le_smul_of_nonneg_left (hmono_T s (le_abs_self v)) (Real.exp_pos _).le)
        (by rw [← intervalIntegral.integral_neg]
            exact intervalIntegral_mono_on_nonneg ht (hint_w v).neg (hint_w |v|) fun s _ ↦ by
              rw [← smul_neg, ← map_neg]
              exact smul_le_smul_of_nonneg_left (hmono_T s (neg_le_abs v)) (Real.exp_pos _).le)
    obtain ⟨h0_absv, hle_res⟩ :=
      intervalIntegral_exp_realOperator_le_resolvent_of_isPositive hT hlam ht (abs_nonneg v)
    have hnorm_int : ‖∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) • T.realOperator s v‖ ≤
        ‖T.generator.resolvent lam‖ * ‖v‖ :=
      ((HasSolidNorm.solid (habs_int.trans_eq (abs_of_nonneg h0_absv).symm)).trans
        (norm_le_norm_of_nonneg_of_le h0_absv hle_res)).trans
        (((T.generator.resolvent lam).le_opNorm |v|).trans_eq (by rw [norm_abs_eq_norm]))
    have hnorm_orbit : Real.exp (-(lam * t)) * ‖T.realOperator t x‖ ≤ M * ‖x‖ := by
      have heq := eq_add_of_sub_eq' hftc
      calc Real.exp (-(lam * t)) * ‖T.realOperator t x‖
          = ‖Real.exp (-(lam * t)) • T.realOperator t x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ ‖x‖ + ‖T.generator.resolvent lam‖ * ‖v‖ := by
            rw [heq]; exact (norm_add_le _ _).trans (add_le_add_right hnorm_int ‖x‖)
        _ = (1 + ‖T.generator.resolvent lam‖ * ‖v‖ / ‖x‖) * ‖x‖ := by field_simp [hx_pos.ne']
        _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le
    calc ‖T.realOperator t x‖
        = Real.exp (lam * t) * (Real.exp (-(lam * t)) * ‖T.realOperator t x‖) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (lam * t) * (M * ‖x‖) :=
          mul_le_mul_of_nonneg_left hnorm_orbit (Real.exp_pos _).le
      _ = M * Real.exp (lam * t) * ‖x‖ := by ring

/-- For any positive `C₀`-semigroup `T` on a Banach lattice, the real spectral bound of
`T.generator` coincides with the complex spectral bound of `T.generator.complexify`. -/
theorem spectralBound_eq_complexSpectralBound_of_isPositive {T : StronglyContinuousSemigroup X}
    (hT : T.IsPositive) :
    spectralBound T.generator = complexSpectralBound T.generator.complexify :=
  le_antisymm (spectralBound_le_complexSpectralBound_complexify T.generator)
    ((complexSpectralBound_complexify_le_classicalGrowthBound T).trans_eq
      (classicalGrowthBound_eq_spectralBound_of_isPositive hT))

/-- For any positive `C₀`-semigroup `T` on a Banach lattice,
`classicalGrowthBound T = complexSpectralBound T.generator.complexify`. -/
theorem classicalGrowthBound_eq_complexSpectralBound_of_isPositive
    {T : StronglyContinuousSemigroup X} (hT : T.IsPositive) :
    classicalGrowthBound T = complexSpectralBound T.generator.complexify := by
  rw [classicalGrowthBound_eq_spectralBound_of_isPositive hT,
    spectralBound_eq_complexSpectralBound_of_isPositive hT]

private def alNormFunctional [HasALNorm X] : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ‖x⁺‖ - ‖x⁻‖
      map_add' := fun x y ↦ by
        have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
          sub_eq_sub_iff_add_eq_add.mp <| by
            rw [posPart_sub_negPart]
            conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
            abel
        have hnorm := congrArg norm h
        rw [HasALNorm.norm_add_eq_add (posPart_nonneg _)
              (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
          HasALNorm.norm_add_eq_add (negPart_nonneg x) (negPart_nonneg y),
          HasALNorm.norm_add_eq_add (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
            (negPart_nonneg _),
          HasALNorm.norm_add_eq_add (posPart_nonneg x) (posPart_nonneg y)] at hnorm
        linarith
      map_smul' := fun c x ↦ by
        have hpos : ∀ {a : ℝ}, 0 ≤ a → ∀ z : X, (a • z)⁺ = a • z⁺ := fun {a} ha z ↦
          ha.eq_or_lt.elim (fun h ↦ by subst h; simp) fun hapos ↦ by
            simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
              ((OrderIso.smulRight (β := X) hapos).map_sup z 0).symm
        have hneg : ∀ {a : ℝ}, 0 ≤ a → ∀ z : X, (a • z)⁻ = a • z⁻ := fun {a} ha z ↦ by
          rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · rw [hpos hc, hneg hc, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_sub]
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
            norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnc]; ring }
    1
    (fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
      calc |‖x⁺‖ - ‖x⁻‖| ≤ ‖x⁺‖ + ‖x⁻‖ :=
            abs_le.mpr ⟨by linarith [norm_nonneg x⁺], by linarith [norm_nonneg x⁻]⟩
        _ = ‖x‖ := by
            rw [← HasALNorm.norm_add_eq_add (posPart_nonneg x) (negPart_nonneg x),
              posPart_add_negPart, norm_abs_eq_norm])

omit [CompleteSpace X] in
private lemma alNormFunctional_of_nonneg [HasALNorm X] {x : X} (hx : 0 ≤ x) :
    alNormFunctional x = ‖x‖ := by
  change ‖x⁺‖ - ‖x⁻‖ = ‖x‖
  rw [posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx, norm_zero, sub_zero]

omit [CompleteSpace X] in
private lemma alNormFunctional_mono [HasALNorm X] : Monotone (alNormFunctional (X := X)) :=
  fun x y hxy ↦ sub_nonneg.mp <| by
    rw [← map_sub, alNormFunctional_of_nonneg (sub_nonneg.mpr hxy)]; exact norm_nonneg _

/-- **Weis's AL-space spectrum-determined growth theorem**: on any Banach lattice `X` carrying an
abstract `L`-norm (`[HasALNorm X]`), every positive `C₀`-semigroup `T` satisfies
`T.growthBound = spectralBound T.generator`. -/
theorem growthBound_eq_spectralBound_of_isPositive_hasALNorm [HasALNorm X]
    {T : StronglyContinuousSemigroup X} (hT : T.IsPositive) :
    T.growthBound = spectralBound T.generator := by
  refine le_antisymm ?_ T.spectralBound_generator_le_growthBound
  refine ereal_le_of_forall_lt_coe fun lam hlam ↦ ?_
  obtain ⟨_, hres_pos⟩ := mem_resolventSet_and_resolvent_nonneg_of_isPositive hT hlam
  have hint_L1 : ∀ {τ : ℝ}, 0 ≤ τ → ∀ {x : X}, 0 ≤ x →
      ∫ s in (0 : ℝ)..τ, Real.exp (-(lam * s)) * ‖T.realOperator s x‖ ≤
        ‖T.generator.resolvent lam‖ * ‖x‖ := by
    intro τ hτ x hx
    have hvec_int : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-(lam * s)) • T.realOperator s x) volume 0 τ := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hτ]
      exact (show Continuous (fun s : ℝ ↦ Real.exp (-(lam * s))) by fun_prop).continuousOn.smul
        ((T.realOperator_continuousOn_Ici x).mono fun _ hs ↦ hs.1)
    have happly := alNormFunctional_mono
      (intervalIntegral_exp_realOperator_le_resolvent_of_isPositive hT hlam hτ hx).2
    rw [alNormFunctional_of_nonneg (hres_pos x hx),
      ← ContinuousLinearMap.intervalIntegral_comp_comm alNormFunctional hvec_int] at happly
    have hcongr : (∫ s in (0 : ℝ)..τ,
          alNormFunctional (Real.exp (-(lam * s)) • T.realOperator s x)) =
        ∫ s in (0 : ℝ)..τ, Real.exp (-(lam * s)) * ‖T.realOperator s x‖ :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [alNormFunctional_of_nonneg
          (smul_nonneg (Real.exp_pos _).le (hT.realOperator_nonneg s hx)),
          norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (hcongr ▸ happly).trans ((T.generator.resolvent lam).le_opNorm x)
  obtain ⟨ω₀, M₀, hb₀⟩ := T.existsGrowthBound
  set B₁ : ℝ := M₀ * Real.exp (max (ω₀ - lam) 0)
  have hB₁_pos : 0 < B₁ := mul_pos (zero_lt_one.trans_le hb₀.one_le) (Real.exp_pos _)
  have hshort : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ y : X,
      Real.exp (-(lam * r)) * ‖T.realOperator r y‖ ≤ B₁ * ‖y‖ := by
    intro r hr0 hr1 y
    have hexp_le : (ω₀ - lam) * r ≤ max (ω₀ - lam) 0 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0).trans
        ((mul_le_mul_of_nonneg_left hr1 (le_max_right _ _)).trans_eq (mul_one _))
    calc Real.exp (-(lam * r)) * ‖T.realOperator r y‖
        ≤ Real.exp (-(lam * r)) * (M₀ * Real.exp (ω₀ * r) * ‖y‖) :=
          mul_le_mul_of_nonneg_left (((T.realOperator r).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right (hb₀.bound r hr0) (norm_nonneg y))) (Real.exp_pos _).le
      _ = M₀ * Real.exp ((ω₀ - lam) * r) * ‖y‖ := by
          rw [show (ω₀ - lam) * r = -(lam * r) + ω₀ * r by ring, Real.exp_add]; ring
      _ ≤ B₁ * ‖y‖ := by dsimp [B₁]; have := zero_le_one.trans hb₀.one_le; gcongr
  set M : ℝ := max 1 (max B₁ (B₁ * ‖T.generator.resolvent lam‖))
  have hcone_bound : ∀ t : ℝ, 0 ≤ t → ∀ x : X, 0 ≤ x →
      ‖T.realOperator t x‖ ≤ (M * Real.exp (lam * t)) * ‖x‖ := by
    intro t ht x hx
    suffices hweighted : Real.exp (-(lam * t)) * ‖T.realOperator t x‖ ≤ M * ‖x‖ by
      calc ‖T.realOperator t x‖
          = Real.exp (lam * t) * (Real.exp (-(lam * t)) * ‖T.realOperator t x‖) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (lam * t) * (M * ‖x‖) :=
            mul_le_mul_of_nonneg_left hweighted (Real.exp_pos _).le
        _ = (M * Real.exp (lam * t)) * ‖x‖ := by ring
    rcases le_or_gt t 1 with ht1 | ht1
    · exact (hshort ht ht1 x).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg x))
    · have ht_sub : 0 ≤ t - 1 := by linarith
      have hcont_g : ContinuousOn
          (fun s : ℝ ↦ Real.exp (-(lam * s)) * ‖T.realOperator s x‖) (Icc 0 t) :=
        (show Continuous (fun s : ℝ ↦ Real.exp (-(lam * s))) by fun_prop).continuousOn.mul
          (ContinuousOn.norm ((T.realOperator_continuousOn_Ici x).mono
            (fun _ hs ↦ hs.1 : Icc 0 t ⊆ Ici 0)))
      have hint_sub_t : IntervalIntegrable
          (fun s : ℝ ↦ Real.exp (-(lam * s)) * ‖T.realOperator s x‖) volume (t - 1) t := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by linarith : t - 1 ≤ t)]
        exact hcont_g.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
      have hint_0_sub : IntervalIntegrable
          (fun s : ℝ ↦ Real.exp (-(lam * s)) * ‖T.realOperator s x‖) volume 0 (t - 1) := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht_sub]
        exact hcont_g.mono fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
      have hint_le := intervalIntegral.integral_mono_on (by linarith : t - 1 ≤ t)
        intervalIntegrable_const (hint_sub_t.const_mul B₁) fun s hs ↦ by
          have hs0 : 0 ≤ s := by linarith [hs.1]
          have hts0 : 0 ≤ t - s := by linarith [hs.2]
          have hdecomp : T.realOperator t x = T.realOperator (t - s) (T.realOperator s x) := by
            rw [← T.realOperator_add_apply (t - s) s hts0 hs0, sub_add_cancel]
          calc Real.exp (-(lam * t)) * ‖T.realOperator t x‖
              = Real.exp (-(lam * s)) *
                  (Real.exp (-(lam * (t - s))) *
                    ‖T.realOperator (t - s) (T.realOperator s x)‖) := by
                rw [hdecomp, ← mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ Real.exp (-(lam * s)) * (B₁ * ‖T.realOperator s x‖) :=
                mul_le_mul_of_nonneg_left (hshort hts0 (by linarith [hs.1]) _) (Real.exp_pos _).le
            _ = B₁ * (Real.exp (-(lam * s)) * ‖T.realOperator s x‖) := by ring
      simp only [intervalIntegral.integral_const, sub_sub_cancel, one_smul,
        intervalIntegral.integral_const_mul] at hint_le
      have h0_part : 0 ≤ ∫ s in (0 : ℝ)..(t - 1),
          Real.exp (-(lam * s)) * ‖T.realOperator s x‖ :=
        intervalIntegral.integral_nonneg ht_sub fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0_sub hint_sub_t
      have hL1 : B₁ * ∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * ‖T.realOperator s x‖ ≤
          B₁ * (‖T.generator.resolvent lam‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hint_L1 ht hx) hB₁_pos.le
      calc Real.exp (-(lam * t)) * ‖T.realOperator t x‖
          ≤ B₁ * ∫ s in (t - 1)..t, Real.exp (-(lam * s)) * ‖T.realOperator s x‖ := hint_le
        _ ≤ B₁ * ∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * ‖T.realOperator s x‖ :=
            mul_le_mul_of_nonneg_left (by linarith) hB₁_pos.le
        _ ≤ (B₁ * ‖T.generator.resolvent lam‖) * ‖x‖ := by linarith
        _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg x)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hgb : T.HasGrowthBound lam M :=
    StronglyContinuousSemigroup.hasGrowthBound_of_bound hM1 fun t ht ↦ by
      rw [ContinuousLinearMap.opNorm_eq_sSup_nonneg_closedBall (T.realOperator t)
        (fun x hx ↦ hT.realOperator_nonneg t hx)]
      refine csSup_le (ContinuousLinearMap.nonempty_norm_image_nonneg_closedBall _) ?_
      rintro _ ⟨x, hx, hx1, rfl⟩
      have hM_nn : 0 ≤ M * Real.exp (lam * t) :=
        mul_nonneg (zero_le_one.trans hM1) (Real.exp_pos _).le
      exact (hcone_bound t ht x hx).trans (mul_le_of_le_one_right hM_nn hx1)
  exact T.growthBound_le_of_hasGrowthBound hgb

/-- **Weis's theorem (spectrum-determined growth form)**: every positive `C₀`-semigroup on an
`AL`-Banach lattice satisfies `HasSpectrumDeterminedGrowth`. -/
theorem hasSpectrumDeterminedGrowth_of_isPositive_hasALNorm [HasALNorm X]
    {T : StronglyContinuousSemigroup X} (hT : T.IsPositive) :
    HasSpectrumDeterminedGrowth T := by
  rw [hasSpectrumDeterminedGrowth_iff, growthBound_eq_spectralBound_of_isPositive_hasALNorm hT,
    spectralBound_eq_complexSpectralBound_of_isPositive hT]

end BanachLatticePositivity

end ResolventPositiveAndWeis


end Papers.arxiv_2604_11031

end
