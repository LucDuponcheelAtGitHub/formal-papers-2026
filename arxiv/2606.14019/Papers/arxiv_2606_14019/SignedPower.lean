module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Cecilia
   Castro, "Tail representations for absolute, signed-power, inverse, and logarithmic moments",
   arXiv:2606.14019 (v2), https://arxiv.org/abs/2606.14019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Tail Representations for Absolute and Signed-Power Moments

This module formalizes Section 2 (`\label{sec:general}`) and the absolute and signed-power
moment rows of Section 6 (`\label{sec:summary}`) of Roberto Vila, Eduardo Nakano, and Cecilia
Castro, *Tail representations for absolute, signed-power, inverse, and logarithmic moments*
(`arXiv:2606.14019v2`).

## Main definitions and results

* `signedPower`: the signed power $x^{\langle p \rangle} = \mathrm{sgn}(x)|x|^p$ (Definition 2.1),
  paired with Mathlib's canonical positive and negative parts $x^+ = x \sqcup 0$ and
  $x^- = (-x) \sqcup 0$ (`Mathlib.Algebra.Order.Group.PosPart`).
* `posMomentENNReal`, `negMomentENNReal`, `absMomentENNReal`, `posMoment`, `negMoment`,
  `absMoment`, `signedMoment`: one-sided, absolute, and signed-power moment functionals in
  $[0, \infty]$ and $\mathbb{R}$ (Definition 2.1).
* `lintegral_rpow_eq_tail_integral`, `integral_rpow_eq_tail_integral`: the layer-cake identity
  for nonnegative random variables (Proposition 2.2).
* `posMomentENNReal_eq_lintegral_cdf`, `negMomentENNReal_eq_lintegral_leftLim_cdf`,
  `absMomentENNReal_eq_lintegral_cdf`, `posMoment_eq_integral_cdf`,
  `negMoment_eq_integral_leftLim_cdf`, `absMoment_eq_integral_cdf`,
  `signedMoment_eq_integral_cdf`: two-sided tail representations in terms of the cumulative
  distribution function $F_X$ and its left limit $F_X(x^-)$ (Theorem 2.3), together with
  continuous-CDF and Lebesgue-almost-everywhere specializations replacing $F_X((-t)^-)$ by
  $F_X(-t)$ (Sections 2 and 6).
* `integrable_abs_rpow_iff_tail_integrals`, `absMomentENNReal_lt_top_iff`: necessary and
  sufficient tail-integral criteria for finite absolute moments (Corollary 2.4 and Table 2).
* `pow_eq_abs_rpow_of_even`, `pow_eq_signedPower_of_odd`, `oddRoot_pow_eq_self`,
  `eq_oddRoot_of_pow_eq`, `pow_eq_abs_rpow_of_pow_eq`, `pow_eq_signedPower_of_pow_eq`,
  `oddRootRatPower`: consistency with ordinary integer and odd-denominator rational powers
  (Remark 2.5).
* `centered_absMomentENNReal_eq_lintegral_cdf`, `centered_absMoment_eq_integral_cdf`,
  `centered_signedMoment_eq_integral_cdf`, `integral_abs_eq_integral_cdf`,
  `integral_eq_integral_cdf`: centered tail representations around $a \in \mathbb{R}$ and
  first-moment specializations (Corollary 2.6).
* `cdf_uniformMeasure_neg_one_three`, `negMoment_uniformMeasure_neg_one_three`,
  `posMoment_uniformMeasure_neg_one_three`, `signedMoment_uniformMeasure_neg_one_three`,
  `absMoment_uniformMeasure_neg_one_three`, `integral_cdf_uniformMeasure_neg_one_zero`,
  `integral_one_sub_cdf_uniformMeasure_zero_three`: explicit evaluation and Figure 1 CDF area
  identities for $X \sim \mathrm{Unif}(-1, 3)$ (Example 2.7 and Figure 1).

All proofs are complete under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal

namespace Papers.arxiv_2606_14019

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Section 2.1: Positive and negative parts and Definition 2.1 (`def:signed-power`) -/

private theorem posPart_le_abs (x : ℝ) : x⁺ ≤ |x| := by
  rw [← posPart_add_negPart x]
  exact le_add_of_nonneg_right (negPart_nonneg x)

private theorem negPart_le_abs (x : ℝ) : x⁻ ≤ |x| := by
  rw [← posPart_add_negPart x]
  exact le_add_of_nonneg_left (posPart_nonneg x)

/-- The signed power $x^{\langle p \rangle} = \mathrm{sgn}(x)|x|^p$ of a real number $x$
with $\mathrm{sgn}(0) = 0$. -/
def signedPower (p x : ℝ) : ℝ := Real.sign x * |x| ^ p

theorem signedPower_def (p x : ℝ) : signedPower p x = Real.sign x * |x| ^ p := by rfl

@[simp]
theorem signedPower_zero (p : ℝ) : signedPower p 0 = 0 := by
  simp [signedPower]

theorem signedPower_of_pos {p x : ℝ} (hx : 0 < x) : signedPower p x = x ^ p := by
  rw [signedPower, Real.sign_of_pos hx, one_mul, abs_of_pos hx]

theorem signedPower_of_neg {p x : ℝ} (hx : x < 0) : signedPower p x = -((-x) ^ p) := by
  rw [signedPower, Real.sign_of_neg hx, neg_one_mul, abs_of_neg hx]

@[simp]
theorem signedPower_one (x : ℝ) : signedPower 1 x = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPower_of_neg hx, Real.rpow_one, neg_neg]
  · exact signedPower_zero 1
  · rw [signedPower_of_pos hx, Real.rpow_one]

/-- For $p > 0$, $|x|^p = (x^+)^p + (x^-)^p$. -/
theorem abs_rpow_eq_posPart_rpow_add_negPart_rpow {p : ℝ} (hp : 0 < p) (x : ℝ) :
    |x| ^ p = x⁺ ^ p + x⁻ ^ p := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_of_nonneg hx, negPart_of_nonneg hx, abs_of_nonneg hx,
      Real.zero_rpow hp.ne', add_zero]
  · rw [posPart_of_nonpos hx, negPart_of_nonpos hx, abs_of_nonpos hx,
      Real.zero_rpow hp.ne', zero_add]

/-- For $p > 0$, $x^{\langle p \rangle} = (x^+)^p - (x^-)^p$. -/
theorem signedPower_eq_posPart_rpow_sub_negPart_rpow {p : ℝ} (hp : 0 < p) (x : ℝ) :
    signedPower p x = x⁺ ^ p - x⁻ ^ p := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPower_of_neg hx, posPart_of_nonpos hx.le, negPart_of_nonpos hx.le,
      Real.zero_rpow hp.ne', zero_sub]
  · rw [signedPower_zero, posPart_zero, negPart_zero, sub_self]
  · rw [signedPower_of_pos hx, posPart_of_nonneg hx.le, negPart_of_nonneg hx.le,
      Real.zero_rpow hp.ne', sub_zero]

theorem abs_signedPower {p : ℝ} (hp : 0 < p) (x : ℝ) :
    |signedPower p x| = |x| ^ p := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPower_of_neg hx, abs_neg, abs_of_neg hx,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx.le) p)]
  · rw [signedPower_zero, abs_zero, Real.zero_rpow hp.ne']
  · rw [signedPower_of_pos hx, abs_of_pos hx,
      abs_of_nonneg (Real.rpow_nonneg hx.le p)]

/-- The extended-valued positive-part moment $M_p^+(X) = \mathbb{E}[X_+^p] \in [0, \infty]$. -/
def posMomentENNReal (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((X ω)⁺ ^ p) ∂P

/-- The extended-valued negative-part moment $M_p^-(X) = \mathbb{E}[X_-^p] \in [0, \infty]$. -/
def negMomentENNReal (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((X ω)⁻ ^ p) ∂P

/-- The extended-valued absolute moment $A_p(X) = \mathbb{E}[|X|^p] \in [0, \infty]$. -/
def absMomentENNReal (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P

/-- The real-valued positive-part moment $M_p^+(X) = \mathbb{E}[X_+^p]$. -/
def posMoment (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ :=
  ∫ ω, (X ω)⁺ ^ p ∂P

/-- The real-valued negative-part moment $M_p^-(X) = \mathbb{E}[X_-^p]$. -/
def negMoment (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ :=
  ∫ ω, (X ω)⁻ ^ p ∂P

/-- The real-valued absolute moment $A_p(X) = \mathbb{E}[|X|^p]$. -/
def absMoment (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ :=
  ∫ ω, |X ω| ^ p ∂P

/-- The real-valued signed-power moment $S_p(X) = \mathbb{E}[X^{\langle p \rangle}]$. -/
def signedMoment (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ :=
  ∫ ω, signedPower p (X ω) ∂P

theorem posMomentENNReal_def (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) :
    posMomentENNReal P X p = ∫⁻ ω, ENNReal.ofReal ((X ω)⁺ ^ p) ∂P := by rfl

theorem negMomentENNReal_def (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) :
    negMomentENNReal P X p = ∫⁻ ω, ENNReal.ofReal ((X ω)⁻ ^ p) ∂P := by rfl

theorem absMomentENNReal_def (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) :
    absMomentENNReal P X p = ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P := by rfl

theorem posMoment_def (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) :
    posMoment P X p = ∫ ω, (X ω)⁺ ^ p ∂P := by rfl

theorem negMoment_def (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) :
    negMoment P X p = ∫ ω, (X ω)⁻ ^ p ∂P := by rfl

theorem absMoment_def (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) :
    absMoment P X p = ∫ ω, |X ω| ^ p ∂P := by rfl

theorem signedMoment_def (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) :
    signedMoment P X p = ∫ ω, signedPower p (X ω) ∂P := by rfl

theorem aemeasurable_posPart {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) :
    AEMeasurable (fun ω ↦ (X ω)⁺) P :=
  hX.sup aemeasurable_const

theorem aemeasurable_negPart {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) :
    AEMeasurable (fun ω ↦ (X ω)⁻) P :=
  hX.neg.sup aemeasurable_const

/-- In $[0, \infty]$, $A_p(X) = M_p^+(X) + M_p^-(X)$ for $p > 0$. -/
theorem absMomentENNReal_eq_add {P : Measure Ω} {X : Ω → ℝ} {p : ℝ}
    (hX : AEMeasurable X P) (hp : 0 < p) :
    absMomentENNReal P X p = posMomentENNReal P X p + negMomentENNReal P X p := by
  rw [absMomentENNReal_def, posMomentENNReal_def, negMomentENNReal_def]
  have hpoint : ∀ ω, ENNReal.ofReal (|X ω| ^ p) =
      ENNReal.ofReal ((X ω)⁺ ^ p) + ENNReal.ofReal ((X ω)⁻ ^ p) := by
    intro ω
    rw [abs_rpow_eq_posPart_rpow_add_negPart_rpow hp,
      ENNReal.ofReal_add (Real.rpow_nonneg (posPart_nonneg _) p)
        (Real.rpow_nonneg (negPart_nonneg _) p)]
  simp_rw [hpoint]
  exact lintegral_add_left' (((aemeasurable_posPart hX).pow_const p).ennreal_ofReal) _

theorem integrable_posPart_rpow {P : Measure Ω} {X : Ω → ℝ} {p : ℝ}
    (hX : AEMeasurable X P) (hp : 0 < p) (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    Integrable (fun ω ↦ (X ω)⁺ ^ p) P := by
  refine hInt.mono' ((aemeasurable_posPart hX).pow_const p).aestronglyMeasurable ?_
  refine ae_of_all P fun ω ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) p)]
  exact Real.rpow_le_rpow (posPart_nonneg _) (posPart_le_abs _) hp.le

theorem integrable_negPart_rpow {P : Measure Ω} {X : Ω → ℝ} {p : ℝ}
    (hX : AEMeasurable X P) (hp : 0 < p) (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    Integrable (fun ω ↦ (X ω)⁻ ^ p) P := by
  refine hInt.mono' ((aemeasurable_negPart hX).pow_const p).aestronglyMeasurable ?_
  refine ae_of_all P fun ω ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (negPart_nonneg _) p)]
  exact Real.rpow_le_rpow (negPart_nonneg _) (negPart_le_abs _) hp.le

theorem integrable_abs_rpow_iff {P : Measure Ω} {X : Ω → ℝ} {p : ℝ}
    (hX : AEMeasurable X P) (hp : 0 < p) :
    Integrable (fun ω ↦ |X ω| ^ p) P ↔
      Integrable (fun ω ↦ (X ω)⁺ ^ p) P ∧ Integrable (fun ω ↦ (X ω)⁻ ^ p) P := by
  refine ⟨fun h ↦ ⟨integrable_posPart_rpow hX hp h, integrable_negPart_rpow hX hp h⟩, ?_⟩
  rintro ⟨hpos, hneg⟩
  have hsum : (fun ω ↦ |X ω| ^ p) = fun ω ↦ (X ω)⁺ ^ p + (X ω)⁻ ^ p :=
    funext fun ω ↦ abs_rpow_eq_posPart_rpow_add_negPart_rpow hp (X ω)
  rw [hsum]
  exact hpos.add hneg

theorem integrable_signedPower {P : Measure Ω} {X : Ω → ℝ} {p : ℝ}
    (hX : AEMeasurable X P) (hp : 0 < p) (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    Integrable (fun ω ↦ signedPower p (X ω)) P := by
  have hsub : (fun ω ↦ signedPower p (X ω)) = fun ω ↦ (X ω)⁺ ^ p - (X ω)⁻ ^ p :=
    funext fun ω ↦ signedPower_eq_posPart_rpow_sub_negPart_rpow hp (X ω)
  rw [hsub]
  exact (integrable_posPart_rpow hX hp hInt).sub (integrable_negPart_rpow hX hp hInt)

/-- When $\mathbb{E}[|X|^p] < \infty$ and $p > 0$,
$A_p(X) = M_p^+(X) + M_p^-(X)$ in $\mathbb{R}$. -/
theorem absMoment_eq_add {P : Measure Ω} {X : Ω → ℝ} {p : ℝ}
    (hX : AEMeasurable X P) (hp : 0 < p) (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    absMoment P X p = posMoment P X p + negMoment P X p := by
  rw [absMoment_def, posMoment_def, negMoment_def]
  simp_rw [abs_rpow_eq_posPart_rpow_add_negPart_rpow hp]
  exact integral_add (integrable_posPart_rpow hX hp hInt) (integrable_negPart_rpow hX hp hInt)

/-- When $\mathbb{E}[|X|^p] < \infty$ and $p > 0$,
$S_p(X) = M_p^+(X) - M_p^-(X)$ in $\mathbb{R}$. -/
theorem signedMoment_eq_sub {P : Measure Ω} {X : Ω → ℝ} {p : ℝ}
    (hX : AEMeasurable X P) (hp : 0 < p) (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    signedMoment P X p = posMoment P X p - negMoment P X p := by
  rw [signedMoment_def, posMoment_def, negMoment_def]
  simp_rw [signedPower_eq_posPart_rpow_sub_negPart_rpow hp]
  exact integral_sub (integrable_posPart_rpow hX hp hInt) (integrable_negPart_rpow hX hp hInt)

/-! ### Section 2.2: Layer-cake identity (Proposition 2.2, `prop:layer-cake`) -/

/-- **Proposition 2.2 (`prop:layer-cake`, extended-valued form).**
For $Y \ge 0$ almost everywhere and $p > 0$,
$\mathbb{E}[Y^p] = p \int_0^\infty t^{p-1} \mathbb{P}(Y > t)\,dt$ in $[0, \infty]$. -/
theorem lintegral_rpow_eq_tail_integral {P : Measure Ω} {Y : Ω → ℝ} {p : ℝ}
    (hY_nn : 0 ≤ᵐ[P] Y) (hY : AEMeasurable Y P) (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * P {ω | t < Y ω} := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P hY_nn hY hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- **Proposition 2.2 (`prop:layer-cake`, Bochner integral form).**
On a finite measure space, if $Y \ge 0$ almost everywhere, $p > 0$, and $Y^p$ is integrable, then
$\mathbb{E}[Y^p] = p \int_0^\infty t^{p-1} \mathbb{P}(Y > t)\,dt$ in $\mathbb{R}$. -/
theorem integral_rpow_eq_tail_integral {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} {p : ℝ}
    (hY_nn : 0 ≤ᵐ[P] Y) (hY : AEMeasurable Y P) (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ Y ω ^ p) P) :
    ∫ ω, Y ω ^ p ∂P = p * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * P.real {ω | t < Y ω} := by
  have hpow_nn : 0 ≤ᵐ[P] fun ω ↦ Y ω ^ p := hY_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p
  rw [integral_eq_lintegral_of_nonneg_ae hpow_nn hInt.aestronglyMeasurable,
    lintegral_rpow_eq_lintegral_meas_lt_mul P hY_nn hY hp]
  have hcongr : (∫⁻ t in Ioi (0 : ℝ), P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1) * P.real {ω | t < Y ω}) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [mul_comm (t ^ (p - 1)), ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  have htail_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ t ^ (p - 1) * P.real {ω | t < Y ω} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) measureReal_nonneg
  have htail_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (p - 1) * P.real {ω | t < Y ω})
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hm := TauCeti.measurable_weighted_tail (μ := P) Y p
    have heq : (fun t : ℝ ↦ t ^ (p - 1) * P.real {ω | t < Y ω}) =
        fun t : ℝ ↦ P.real {ω | t < Y ω} * t ^ (p - 1) := funext fun _ ↦ mul_comm _ _
    rw [heq]
    exact hm.aestronglyMeasurable
  rw [hcongr, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
    integral_eq_lintegral_of_nonneg_ae htail_nn htail_meas]

/-! ### Section 2.3: Two-sided tail representations (Theorem 2.3, `thm:two-sided`) -/

omit [MeasurableSpace Ω] in
/-- For $t \ge 0$, $\{ω \mid t < X_+(ω)\} = \{ω \mid t < X(ω)\}$. -/
theorem setOf_lt_posPart_eq {X : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    {ω | t < (X ω)⁺} = {ω | t < X ω} := by
  ext ω
  simp only [mem_ofPred_eq, posPart_def, lt_sup_iff]
  exact ⟨fun h ↦ h.resolve_right (not_lt.mpr ht), Or.inl⟩

omit [MeasurableSpace Ω] in
/-- For $t \ge 0$, $\{ω \mid t < X_-(ω)\} = \{ω \mid X(ω) < -t\}$. -/
theorem setOf_lt_negPart_eq {X : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    {ω | t < (X ω)⁻} = {ω | X ω < -t} := by
  ext ω
  simp only [mem_ofPred_eq, negPart_def, lt_sup_iff, lt_neg]
  exact ⟨fun h ↦ h.resolve_right (not_lt.mpr ht), Or.inl⟩

/-- For $t \ge 0$, $\mathbb{P}(X_+ > t) = 1 - F_X(t)$. -/
theorem measureReal_posPart_gt {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < (X ω)⁺} = 1 - cdf (P.map X) t := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [setOf_lt_posPart_eq ht]
  change P.real (X ⁻¹' Ioi t) = 1 - cdf (P.map X) t
  rw [← map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi,
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- For $t \ge 0$, $\mathbb{P}(X_+ > t) = \mathrm{ofReal}(1 - F_X(t))$
in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem measure_posPart_gt {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < (X ω)⁺} = ENNReal.ofReal (1 - cdf (P.map X) t) := by
  rw [← measureReal_posPart_gt hX ht, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- For $t \ge 0$, $\mathbb{P}(X_- > t) = F_X((-t)^-)$. -/
theorem measureReal_negPart_gt {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < (X ω)⁻} = leftLim (cdf (P.map X)) (-t) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [setOf_lt_negPart_eq ht]
  change P.real (X ⁻¹' Iio (-t)) = leftLim (cdf (P.map X)) (-t)
  rw [← map_measureReal_apply_of_aemeasurable hX measurableSet_Iio,
    Measure.leftLim_cdf]

/-- For $t \ge 0$, $\mathbb{P}(X_- > t) = \mathrm{ofReal}(F_X((-t)^-))$
in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem measure_negPart_gt {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < (X ω)⁻} = ENNReal.ofReal (leftLim (cdf (P.map X)) (-t)) := by
  rw [← measureReal_negPart_gt hX ht, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]

private theorem leftLim_cdf_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    0 ≤ leftLim (cdf ν) x := by
  rw [Measure.leftLim_cdf]
  exact measureReal_nonneg

private theorem sub_cdf_nonneg (ν : Measure ℝ) (x : ℝ) :
    0 ≤ 1 - cdf ν x :=
  sub_nonneg.mpr (cdf_le_one ν x)

/-- **Theorem 2.3 (`eq:positive-part`, extended-valued form).**
For every real-valued random variable $X$ and $p > 0$,
$M_p^+(X) = p \int_0^\infty t^{p-1} \{1 - F_X(t)\}\,dt$ in $[0, \infty]$. -/
theorem posMomentENNReal_eq_lintegral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    posMomentENNReal P X p =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1) * (1 - cdf (P.map X) t)) := by
  rw [posMomentENNReal_def,
    lintegral_rpow_eq_tail_integral (ae_of_all P fun ω ↦ posPart_nonneg (X ω))
      (aemeasurable_posPart hX) hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [measure_posPart_gt hX ht.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]

/-- **Theorem 2.3 (`eq:negative-part`, extended-valued form).**
For every real-valued random variable $X$ and $p > 0$,
$M_p^-(X) = p \int_0^\infty t^{p-1} F_X((-t)^-)\,dt$ in $[0, \infty]$. -/
theorem negMomentENNReal_eq_lintegral_leftLim_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    negMomentENNReal P X p =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1) * leftLim (cdf (P.map X)) (-t)) := by
  rw [negMomentENNReal_def,
    lintegral_rpow_eq_tail_integral (ae_of_all P fun ω ↦ negPart_nonneg (X ω))
      (aemeasurable_negPart hX) hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [measure_negPart_gt hX ht.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]

/-- **Theorem 2.3 (`eq:absolute-moment`, extended-valued form).**
For every real-valued random variable $X$ and $p > 0$,
$A_p(X) = p \int_0^\infty t^{p-1} \{1 - F_X(t) + F_X((-t)^-)\}\,dt$ in $[0, \infty]$. -/
theorem absMomentENNReal_eq_lintegral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    absMomentENNReal P X p =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1) * (1 - cdf (P.map X) t + leftLim (cdf (P.map X)) (-t))) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [absMomentENNReal_eq_add hX hp, posMomentENNReal_eq_lintegral_cdf hX hp,
    negMomentENNReal_eq_lintegral_leftLim_cdf hX hp, ← mul_add]
  congr 1
  have hm1 : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 1) * (1 - cdf (P.map X) t)) := by
    refine Measurable.ennreal_ofReal ((measurable_id.pow_const (p - 1)).mul ?_)
    exact measurable_const.sub (monotone_cdf (P.map X)).measurable
  rw [← lintegral_add_left hm1]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have h1 : 0 ≤ t ^ (p - 1) * (1 - cdf (P.map X) t) :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (sub_cdf_nonneg _ _)
  have h2 : 0 ≤ t ^ (p - 1) * leftLim (cdf (P.map X)) (-t) :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (leftLim_cdf_nonneg _ _)
  rw [← ENNReal.ofReal_add h1 h2, ← mul_add]

/-- **Theorem 2.3 (`eq:positive-part`, real-valued Bochner form).** -/
theorem posMoment_eq_integral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ (X ω)⁺ ^ p) P) :
    posMoment P X p =
      p * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (1 - cdf (P.map X) t) := by
  rw [posMoment_def,
    integral_rpow_eq_tail_integral (ae_of_all P fun ω ↦ posPart_nonneg (X ω))
      (aemeasurable_posPart hX) hp hInt]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [measureReal_posPart_gt hX ht.le]

/-- **Theorem 2.3 (`eq:negative-part`, real-valued Bochner form).** -/
theorem negMoment_eq_integral_leftLim_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ (X ω)⁻ ^ p) P) :
    negMoment P X p =
      p * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * leftLim (cdf (P.map X)) (-t) := by
  rw [negMoment_def,
    integral_rpow_eq_tail_integral (ae_of_all P fun ω ↦ negPart_nonneg (X ω))
      (aemeasurable_negPart hX) hp hInt]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [measureReal_negPart_gt hX ht.le]

/-- **Corollary 2.4 (`cor:existence`, positive-tail integrability).** -/
theorem integrable_posPart_rpow_iff_tail_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ (X ω)⁺ ^ p) P ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - cdf (P.map X) t)) (Ioi 0) := by
  rw [TauCeti.integrable_rpow_iff_integrableOn_weighted_tail (aemeasurable_posPart hX)
    (ae_of_all P fun ω ↦ posPart_nonneg (X ω)) hp]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [measureReal_posPart_gt hX ht.le, mul_comm]

/-- **Corollary 2.4 (`cor:existence`, negative-tail integrability).** -/
theorem integrable_negPart_rpow_iff_tail_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ (X ω)⁻ ^ p) P ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * leftLim (cdf (P.map X)) (-t)) (Ioi 0) := by
  rw [TauCeti.integrable_rpow_iff_integrableOn_weighted_tail (aemeasurable_negPart hX)
    (ae_of_all P fun ω ↦ negPart_nonneg (X ω)) hp]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [measureReal_negPart_gt hX ht.le, mul_comm]

/-- **Corollary 2.4 (`cor:existence`, two-sided moment existence criterion).**
For $p > 0$, $\mathbb{E}[|X|^p] < \infty$ if and only if
$\int_0^\infty t^{p-1}\{1 - F_X(t)\}\,dt < \infty$ and
$\int_0^\infty t^{p-1} F_X((-t)^-)\,dt < \infty$. -/
theorem integrable_abs_rpow_iff_tail_integrals {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ |X ω| ^ p) P ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - cdf (P.map X) t)) (Ioi 0) ∧
        IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * leftLim (cdf (P.map X)) (-t)) (Ioi 0) := by
  rw [integrable_abs_rpow_iff hX hp, integrable_posPart_rpow_iff_tail_integral hX hp,
    integrable_negPart_rpow_iff_tail_integral hX hp]

/-- **Corollary 2.4 (`cor:existence`, extended-valued finiteness criterion).** -/
theorem absMomentENNReal_lt_top_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    absMomentENNReal P X p < ⊤ ↔
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1) * (1 - cdf (P.map X) t))) < ⊤ ∧
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1) * leftLim (cdf (P.map X)) (-t))) < ⊤ := by
  have hmul (z : ℝ≥0∞) : ENNReal.ofReal p * z < ⊤ ↔ z < ⊤ := by
    rw [ENNReal.mul_lt_top_iff]
    simp only [ENNReal.ofReal_lt_top, true_and, ENNReal.ofReal_eq_zero, not_le.mpr hp, false_or]
    exact ⟨fun h ↦ h.elim id fun hz ↦ hz ▸ ENNReal.zero_lt_top, Or.inl⟩
  rw [absMomentENNReal_eq_add hX hp, ENNReal.add_lt_top,
    posMomentENNReal_eq_lintegral_cdf hX hp, negMomentENNReal_eq_lintegral_leftLim_cdf hX hp,
    hmul, hmul]

/-- **Theorem 2.3 (`eq:absolute-moment`, real-valued Bochner form).**
If $A_p(X) < \infty$, then
$A_p(X) = p \int_0^\infty t^{p-1} \{1 - F_X(t) + F_X((-t)^-)\}\,dt$. -/
theorem absMoment_eq_integral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    absMoment P X p =
      p * ∫ t in Ioi (0 : ℝ),
        t ^ (p - 1) * (1 - cdf (P.map X) t + leftLim (cdf (P.map X)) (-t)) := by
  have hpos := integrable_posPart_rpow hX hp hInt
  have hneg := integrable_negPart_rpow hX hp hInt
  have hpos_tail := (integrable_posPart_rpow_iff_tail_integral hX hp).mp hpos
  have hneg_tail := (integrable_negPart_rpow_iff_tail_integral hX hp).mp hneg
  rw [absMoment_eq_add hX hp hInt, posMoment_eq_integral_cdf hX hp hpos,
    negMoment_eq_integral_leftLim_cdf hX hp hneg, ← mul_add, ← integral_add hpos_tail hneg_tail]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- **Theorem 2.3 (`eq:signed-moment`, real-valued Bochner form).**
If $A_p(X) < \infty$, then
$S_p(X) = p \int_0^\infty t^{p-1} \{1 - F_X(t) - F_X((-t)^-)\}\,dt$. -/
theorem signedMoment_eq_integral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    signedMoment P X p =
      p * ∫ t in Ioi (0 : ℝ),
        t ^ (p - 1) * (1 - cdf (P.map X) t - leftLim (cdf (P.map X)) (-t)) := by
  have hpos := integrable_posPart_rpow hX hp hInt
  have hneg := integrable_negPart_rpow hX hp hInt
  have hpos_tail := (integrable_posPart_rpow_iff_tail_integral hX hp).mp hpos
  have hneg_tail := (integrable_negPart_rpow_iff_tail_integral hX hp).mp hneg
  rw [signedMoment_eq_sub hX hp hInt, posMoment_eq_integral_cdf hX hp hpos,
    negMoment_eq_integral_leftLim_cdf hX hp hneg, ← mul_sub, ← integral_sub hpos_tail hneg_tail]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-! ### Continuous-CDF and Lebesgue-a.e. interchangeability of $F_X((-t)^-)$ and $F_X(-t)$ -/

/-- When $F_X$ is continuous (in particular when the law of $X$ is atomless),
$F_X((-t)^-) = F_X(-t)$ pointwise for every $t \in \mathbb{R}$. -/
theorem leftLim_cdf_eq_of_continuous {ν : Measure ℝ} (hcont : Continuous (cdf ν)) (x : ℝ) :
    leftLim (cdf ν) x = cdf ν x :=
  ((cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim.mp hcont.continuousAt).trans
    ((cdf ν).right_continuous x).rightLim_eq

/-- When $F_X$ is continuous, $F_X((-t)^-) = F_X(-t)$ pointwise in Theorem 2.3's signed-power
representation (Section 2, lines 260–261). -/
theorem signedMoment_eq_integral_cdf_of_continuous {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hcont : Continuous (cdf (P.map X)))
    {p : ℝ} (hp : 0 < p) (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    signedMoment P X p =
      p * ∫ t in Ioi (0 : ℝ),
        t ^ (p - 1) * (1 - cdf (P.map X) t - cdf (P.map X) (-t)) := by
  rw [signedMoment_eq_integral_cdf hX hp hInt]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [leftLim_cdf_eq_of_continuous hcont (-t)]

/-- For any real probability law $\nu$, $F((-t)^-) = F(-t)$ for Lebesgue-almost every
$t \in \mathbb{R}$ (Section 6, lines 851–853), since a monotone function has at most countably
many jump points. -/
theorem leftLim_cdf_neg_ae_eq_cdf_neg (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (fun t : ℝ ↦ leftLim (cdf ν) (-t)) =ᵐ[volume] fun t : ℝ ↦ cdf ν (-t) := by
  have hae := meas_le_ae_eq_meas_lt ν volume (fun x : ℝ ↦ -x)
  filter_upwards [hae] with t ht
  have hlt : {x : ℝ | t < -x} = Iio (-t) := by ext x; simp [lt_neg]
  have hle : {x : ℝ | t ≤ -x} = Iic (-t) := by ext x; simp [le_neg]
  rw [Measure.leftLim_cdf, cdf_eq_real, measureReal_def, measureReal_def, ← hlt, ← hle, ht]

/-- **Section 6 Lebesgue-integral interchangeability (`negMomentENNReal`).**
In the Lebesgue integral representation of $M_p^-(X)$, $F_X((-t)^-)$ may be replaced by
$F_X(-t)$ without any continuity assumption on $F_X$. -/
theorem negMomentENNReal_eq_lintegral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    negMomentENNReal P X p =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1) * cdf (P.map X) (-t)) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [negMomentENNReal_eq_lintegral_leftLim_cdf hX hp]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [leftLim_cdf_neg_ae_eq_cdf_neg (P.map X)] with t ht
  rw [ht]

/-- **Section 6 Lebesgue-integral interchangeability (`absMomentENNReal`).** -/
theorem absMomentENNReal_eq_lintegral_cdf_without_leftLim {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    absMomentENNReal P X p =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1) * (1 - cdf (P.map X) t + cdf (P.map X) (-t))) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [absMomentENNReal_eq_lintegral_cdf hX hp]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [leftLim_cdf_neg_ae_eq_cdf_neg (P.map X)] with t ht
  rw [ht]

/-- **Section 6 Lebesgue-integral interchangeability (`negMoment`).** -/
theorem negMoment_eq_integral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ (X ω)⁻ ^ p) P) :
    negMoment P X p =
      p * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * cdf (P.map X) (-t) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [negMoment_eq_integral_leftLim_cdf hX hp hInt]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [leftLim_cdf_neg_ae_eq_cdf_neg (P.map X)] with t ht
  rw [ht]

/-- **Section 6 Lebesgue-integral interchangeability (`absMoment`).** -/
theorem absMoment_eq_integral_cdf_without_leftLim {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    absMoment P X p =
      p * ∫ t in Ioi (0 : ℝ),
        t ^ (p - 1) * (1 - cdf (P.map X) t + cdf (P.map X) (-t)) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [absMoment_eq_integral_cdf hX hp hInt]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [leftLim_cdf_neg_ae_eq_cdf_neg (P.map X)] with t ht
  rw [ht]

/-- **Section 6 Lebesgue-integral interchangeability (`signedMoment`).** -/
theorem signedMoment_eq_integral_cdf_without_leftLim {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    signedMoment P X p =
      p * ∫ t in Ioi (0 : ℝ),
        t ^ (p - 1) * (1 - cdf (P.map X) t - cdf (P.map X) (-t)) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [signedMoment_eq_integral_cdf hX hp hInt]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [leftLim_cdf_neg_ae_eq_cdf_neg (P.map X)] with t ht
  rw [ht]

/-! ### Section 2.4: Relation to ordinary powers (Remark 2.5, `rem:ordinary-powers`) -/

/-- **Remark 2.5 (`rem:ordinary-powers`, even integer powers).**
For an even natural number $n$, $x^n = |x|^n$. -/
theorem pow_eq_abs_rpow_of_even {n : ℕ} (hn : Even n) (x : ℝ) :
    x ^ n = |x| ^ (n : ℝ) := by
  rw [Real.rpow_natCast, hn.pow_abs]

/-- **Remark 2.5 (`rem:ordinary-powers`, odd integer powers).**
For an odd natural number $n$, $x^n = x^{\langle n \rangle}$. -/
theorem pow_eq_signedPower_of_odd {n : ℕ} (hn : Odd n) (x : ℝ) :
    x ^ n = signedPower (n : ℝ) x := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hn
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPower_of_neg hx, Real.rpow_natCast, hn.neg_pow, neg_neg]
  · rw [signedPower_zero, zero_pow hn0]
  · rw [signedPower_of_pos hx, Real.rpow_natCast]

/-- Raw even integer moments coincide with absolute moments $A_n(X)$. -/
theorem integral_pow_eq_absMoment_of_even {P : Measure Ω} (X : Ω → ℝ) {n : ℕ} (hn : Even n) :
    (∫ ω, X ω ^ n ∂P) = absMoment P X (n : ℝ) := by
  rw [absMoment_def]
  congr 1 with ω
  exact pow_eq_abs_rpow_of_even hn (X ω)

/-- Raw odd integer moments coincide with signed-power moments $S_n(X)$. -/
theorem integral_pow_eq_signedMoment_of_odd {P : Measure Ω} (X : Ω → ℝ) {n : ℕ} (hn : Odd n) :
    (∫ ω, X ω ^ n ∂P) = signedMoment P X (n : ℝ) := by
  rw [signedMoment_def]
  congr 1 with ω
  exact pow_eq_signedPower_of_odd hn (X ω)

/-- The rational power $x^{m/n}$ defined via the real odd $n$th root
$\mathrm{sgn}(x)|x|^{1/n}$ raised to the $m$th power (Remark 2.5). -/
def oddRootRatPower (m n : ℕ) (x : ℝ) : ℝ :=
  (Real.sign x * |x| ^ (1 / (n : ℝ))) ^ m

theorem oddRootRatPower_def (m n : ℕ) (x : ℝ) :
    oddRootRatPower m n x = (Real.sign x * |x| ^ (1 / (n : ℝ))) ^ m := by rfl

/-- For odd $n$, $\mathrm{sgn}(x)|x|^{1/n}$ is a real $n$th root of $x$ (Remark 2.5). -/
theorem oddRoot_pow_eq_self {n : ℕ} (hn : Odd n) (x : ℝ) :
    (Real.sign x * |x| ^ (1 / (n : ℝ))) ^ n = x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [mul_pow, ← Real.rpow_natCast (|x| ^ (1 / (n : ℝ))) n, ← Real.rpow_mul (abs_nonneg x),
    one_div_mul_cancel hn_cast, Real.rpow_one]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, hn.neg_one_pow, abs_of_neg hx, neg_one_mul, neg_neg]
  · rw [Real.sign_zero, zero_pow hn0, abs_zero, mul_zero]
  · rw [Real.sign_of_pos hx, one_pow, abs_of_pos hx, one_mul]

/-- Uniqueness of the real odd $n$th root: if $n$ is odd and $y^n = x$, then
$y = \mathrm{sgn}(x)|x|^{1/n}$ (Remark 2.5). -/
theorem eq_oddRoot_of_pow_eq {n : ℕ} (hn : Odd n) {x y : ℝ} (hy : y ^ n = x) :
    y = Real.sign x * |x| ^ (1 / (n : ℝ)) := by
  subst hy
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [abs_pow, ← Real.rpow_natCast |y| n, ← Real.rpow_mul (abs_nonneg y),
    mul_one_div_cancel hn_cast, Real.rpow_one]
  rcases lt_trichotomy y 0 with hy_lt | rfl | hy_gt
  · have hneg : y ^ n < 0 := by
      have hpos : 0 < (-y) ^ n := pow_pos (neg_pos.mpr hy_lt) n
      have hpow : (-y) ^ n = -(y ^ n) := by simpa using hn.neg_pow y
      linarith
    rw [Real.sign_of_neg hneg, abs_of_neg hy_lt, neg_one_mul, neg_neg]
  · rw [zero_pow hn0, Real.sign_zero, abs_zero, mul_zero]
  · rw [Real.sign_of_pos (pow_pos hy_gt n), abs_of_pos hy_gt, one_mul]

/-- **Remark 2.5 (`rem:ordinary-powers`, rational power via real odd $n$th root, even $m$).**
If $n$ is odd, $y^n = x$, and $m > 0$ is even, then $y^m = |x|^{m/n}$. -/
theorem pow_eq_abs_rpow_of_pow_eq {m n : ℕ} (hm : Even m) (hm_pos : 0 < m) (hn : Odd n)
    {x y : ℝ} (hy : y ^ n = x) :
    y ^ m = |x| ^ ((m : ℝ) / n) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hmn_pos : 0 < (m : ℝ) / n := by positivity
  rw [eq_oddRoot_of_pow_eq hn hy, mul_pow, ← Real.rpow_natCast (|x| ^ (1 / (n : ℝ))) m,
    ← Real.rpow_mul (abs_nonneg x), one_div_mul_eq_div]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, hm.neg_one_pow, one_mul]
  · rw [Real.sign_zero, abs_zero, zero_pow hm_pos.ne', Real.zero_rpow hmn_pos.ne', zero_mul]
  · rw [Real.sign_of_pos hx, one_pow, one_mul]

/-- **Remark 2.5 (`rem:ordinary-powers`, rational power via real odd $n$th root, odd $m$).**
If $n$ is odd, $y^n = x$, and $m$ is odd, then $y^m = x^{\langle m/n \rangle}$. -/
theorem pow_eq_signedPower_of_pow_eq {m n : ℕ} (hm : Odd m) (hn : Odd n)
    {x y : ℝ} (hy : y ^ n = x) :
    y ^ m = signedPower ((m : ℝ) / n) x := by
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  rw [eq_oddRoot_of_pow_eq hn hy, signedPower, mul_pow,
    ← Real.rpow_natCast (|x| ^ (1 / (n : ℝ))) m, ← Real.rpow_mul (abs_nonneg x),
    one_div_mul_eq_div]
  congr 1
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, hm.neg_one_pow]
  · rw [Real.sign_zero, zero_pow hm0]
  · rw [Real.sign_of_pos hx, one_pow]

/-- **Remark 2.5 (`rem:ordinary-powers`, `oddRootRatPower` with even numerator).**
For $p = m / n > 0$ with $n$ odd and $m > 0$ even, `oddRootRatPower m n x` equals $|x|^{m/n}$. -/
theorem oddRootRatPower_eq_abs_rpow_of_even {m n : ℕ} (hm : Even m) (hm_pos : 0 < m)
    (hn : Odd n) (x : ℝ) :
    oddRootRatPower m n x = |x| ^ ((m : ℝ) / n) :=
  pow_eq_abs_rpow_of_pow_eq hm hm_pos hn (oddRoot_pow_eq_self hn x)

/-- **Remark 2.5 (`rem:ordinary-powers`, `oddRootRatPower` with odd numerator).**
For $p = m / n > 0$ with $n$ odd and $m$ odd, `oddRootRatPower m n x` equals
$x^{\langle m/n \rangle}$. -/
theorem oddRootRatPower_eq_signedPower_of_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) (x : ℝ) :
    oddRootRatPower m n x = signedPower ((m : ℝ) / n) x :=
  pow_eq_signedPower_of_pow_eq hm hn (oddRoot_pow_eq_self hn x)

/-! ### Section 2.5: Centered representations and $p = 1$ mean formulas (Corollary 2.6) -/

/-- Shifting $X$ by $a$ shifts its CDF argument by $a$: $F_{X-a}(t) = F_X(a + t)$. -/
theorem cdf_map_sub_const {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (a t : ℝ) :
    cdf (P.map (fun ω ↦ X ω - a)) t = cdf (P.map X) (a + t) := by
  rw [Measure.cdf_map P (fun ω ↦ X ω - a) (hX.sub_const a) t,
    Measure.cdf_map P X hX (a + t)]
  congr 1
  ext ω
  simp [add_comm]

/-- Shifting $X$ by $a$ shifts the left limit of its CDF at $-t$ to $a - t$:
$F_{X-a}((-t)^-) = F_X((a - t)^-)$. -/
theorem leftLim_cdf_map_sub_const {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (a t : ℝ) :
    leftLim (cdf (P.map (fun ω ↦ X ω - a))) (-t) = leftLim (cdf (P.map X)) (a - t) := by
  have : IsProbabilityMeasure (P.map (fun ω ↦ X ω - a)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.sub_const a)).mpr inferInstance
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [Measure.leftLim_cdf, Measure.leftLim_cdf,
    map_measureReal_apply_of_aemeasurable (hX.sub_const a) measurableSet_Iio,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Iio]
  congr 1
  ext ω
  simp only [mem_preimage, mem_Iio]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Corollary 2.6 (`cor:centered`, `eq:centered-absolute`, extended-valued form).**
For $a \in \mathbb{R}$ and $p > 0$,
$\mathbb{E}[|X - a|^p] = p \int_0^\infty t^{p-1}\{1 - F_X(a + t) + F_X((a - t)^-)\}\,dt$
in $[0, \infty]$. -/
theorem centered_absMomentENNReal_eq_lintegral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (a : ℝ) {p : ℝ} (hp : 0 < p) :
    absMomentENNReal P (fun ω ↦ X ω - a) p =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal
          (t ^ (p - 1) * (1 - cdf (P.map X) (a + t) + leftLim (cdf (P.map X)) (a - t))) := by
  rw [absMomentENNReal_eq_lintegral_cdf (hX.sub_const a) hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cdf_map_sub_const hX a t, leftLim_cdf_map_sub_const hX a t]

/-- **Corollary 2.6 (`cor:centered`, `eq:centered-absolute`, real-valued Bochner form).** -/
theorem centered_absMoment_eq_integral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (a : ℝ) {p : ℝ} (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ |X ω - a| ^ p) P) :
    absMoment P (fun ω ↦ X ω - a) p =
      p * ∫ t in Ioi (0 : ℝ),
        t ^ (p - 1) * (1 - cdf (P.map X) (a + t) + leftLim (cdf (P.map X)) (a - t)) := by
  rw [absMoment_eq_integral_cdf (hX.sub_const a) hp hInt]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cdf_map_sub_const hX a t, leftLim_cdf_map_sub_const hX a t]

/-- **Corollary 2.6 (`cor:centered`, `eq:centered-signed`, real-valued Bochner form).**
If $\mathbb{E}[|X - a|^p] < \infty$, then
$\mathbb{E}[(X - a)^{\langle p \rangle}] =
  p \int_0^\infty t^{p-1}\{1 - F_X(a + t) - F_X((a - t)^-)\}\,dt$. -/
theorem centered_signedMoment_eq_integral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (a : ℝ) {p : ℝ} (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ |X ω - a| ^ p) P) :
    signedMoment P (fun ω ↦ X ω - a) p =
      p * ∫ t in Ioi (0 : ℝ),
        t ^ (p - 1) * (1 - cdf (P.map X) (a + t) - leftLim (cdf (P.map X)) (a - t)) := by
  rw [signedMoment_eq_integral_cdf (hX.sub_const a) hp hInt]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cdf_map_sub_const hX a t, leftLim_cdf_map_sub_const hX a t]

/-- **Equation (`eq:mean-absolute`): tail representation of $\mathbb{E}[|X|]$ ($p = 1$).** -/
theorem integral_abs_eq_integral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hInt : Integrable X P) :
    (∫ ω, |X ω| ∂P) =
      ∫ t in Ioi (0 : ℝ), (1 - cdf (P.map X) t + leftLim (cdf (P.map X)) (-t)) := by
  have hInt1 : Integrable (fun ω ↦ |X ω| ^ (1 : ℝ)) P := by
    simpa only [Real.rpow_one] using hInt.abs
  have h := absMoment_eq_integral_cdf hInt.aemeasurable zero_lt_one hInt1
  simp only [absMoment_def, Real.rpow_one, sub_self, Real.rpow_zero, one_mul] at h
  exact h

/-- **Equation (`eq:mean-signed`): integrated-tail representation of $\mathbb{E}[X]$ ($p = 1$).** -/
theorem integral_eq_integral_cdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hInt : Integrable X P) :
    (∫ ω, X ω ∂P) =
      ∫ t in Ioi (0 : ℝ), (1 - cdf (P.map X) t - leftLim (cdf (P.map X)) (-t)) := by
  have hInt1 : Integrable (fun ω ↦ |X ω| ^ (1 : ℝ)) P := by
    simpa only [Real.rpow_one] using hInt.abs
  have h := signedMoment_eq_integral_cdf hInt.aemeasurable zero_lt_one hInt1
  simp only [signedMoment_def, signedPower_one, sub_self, Real.rpow_zero, one_mul] at h
  exact h

/-! ### Section 2.6: Continuous two-sided uniform distribution (Example 2.7, `ex:uniform`) -/

private theorem neg_one_lt_three : (-1 : ℝ) < 3 := by norm_num

/-- **Example 2.7 (`ex:uniform`, piecewise CDF formula).**
For $X \sim \mathrm{Unif}(-1, 3)$, $F_X(x) = 0$ for $x < -1$, $(x + 1)/4$ for $-1 \le x < 3$,
and $1$ for $x \ge 3$. -/
theorem cdf_uniformMeasure_neg_one_three (x : ℝ) :
    cdf (uniformMeasure (-1) 3) x =
      if x < -1 then 0 else if x < 3 then (x + 1) / 4 else 1 := by
  rw [cdf_uniformMeasure neg_one_lt_three x]
  by_cases hlt : x < -1
  · rw [ite_eq_left hlt.le, ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    by_cases hle : x ≤ -1
    · have hx : x = -1 := le_antisymm hle (not_lt.mp hlt)
      subst hx
      norm_num
    · rw [ite_eq_right hle]
      by_cases h3 : x < 3
      · rw [ite_eq_right (not_le.mpr h3), ite_eq_left h3]
        ring
      · rw [ite_eq_left (not_lt.mp h3), ite_eq_right h3]

/-- The negative-tail area integral $\int_0^1 \frac{1 - t}{4}\,dt = \frac{1}{8}$ in Example 2.7. -/
theorem integral_neg_tail_area_uniform :
    (∫ t in (0 : ℝ)..1, (1 - t) / 4) = 1 / 8 := by
  have h : (fun t : ℝ ↦ (1 - t) / 4) = fun t : ℝ ↦ (1 / 4 : ℝ) * (1 - t) := by
    ext t; ring
  rw [h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- The positive-tail area integral $\int_0^3 \frac{3 - t}{4}\,dt = \frac{9}{8}$ in Example 2.7. -/
theorem integral_pos_tail_area_uniform :
    (∫ t in (0 : ℝ)..3, (3 - t) / 4) = 9 / 8 := by
  have h : (fun t : ℝ ↦ (3 - t) / 4) = fun t : ℝ ↦ (1 / 4 : ℝ) * (3 - t) := by
    ext t; ring
  rw [h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- **Example 2.7 (`ex:uniform`, negative first moment $M_1^-(X) = 1/8$).** -/
theorem negMoment_uniformMeasure_neg_one_three :
    negMoment (uniformMeasure (-1) 3) id 1 = 1 / 8 := by
  rw [negMoment_def, integral_uniformMeasure neg_one_lt_three.le]
  simp only [id_eq, Real.rpow_one, smul_eq_mul]
  have hsplit : (∫ x in (-1 : ℝ)..3, x⁻) =
      (∫ x in (-1 : ℝ)..0, x⁻) + ∫ x in (0 : ℝ)..3, x⁻ := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact (continuous_neg.sup continuous_const).intervalIntegrable _ _
    · exact (continuous_neg.sup continuous_const).intervalIntegrable _ _
  have h1 : (∫ x in (-1 : ℝ)..0, x⁻) = ∫ x in (-1 : ℝ)..0, -x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    exact negPart_of_nonpos hx.2
  have h2 : (∫ x in (0 : ℝ)..3, x⁻) = ∫ x in (0 : ℝ)..3, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hx
    exact negPart_of_nonneg hx.1
  rw [hsplit, h1, h2, intervalIntegral.integral_neg, integral_id,
    intervalIntegral.integral_zero]
  norm_num

/-- **Example 2.7 (`ex:uniform`, positive first moment $M_1^+(X) = 9/8$).** -/
theorem posMoment_uniformMeasure_neg_one_three :
    posMoment (uniformMeasure (-1) 3) id 1 = 9 / 8 := by
  rw [posMoment_def, integral_uniformMeasure neg_one_lt_three.le]
  simp only [id_eq, Real.rpow_one, smul_eq_mul]
  have hsplit : (∫ x in (-1 : ℝ)..3, x⁺) =
      (∫ x in (-1 : ℝ)..0, x⁺) + ∫ x in (0 : ℝ)..3, x⁺ := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact (continuous_id.sup continuous_const).intervalIntegrable _ _
    · exact (continuous_id.sup continuous_const).intervalIntegrable _ _
  have h1 : (∫ x in (-1 : ℝ)..0, x⁺) = ∫ x in (-1 : ℝ)..0, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    exact posPart_of_nonpos hx.2
  have h2 : (∫ x in (0 : ℝ)..3, x⁺) = ∫ x in (0 : ℝ)..3, x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hx
    exact posPart_of_nonneg hx.1
  rw [hsplit, h1, h2, intervalIntegral.integral_zero, integral_id]
  norm_num

private theorem integrable_abs_id_uniformMeasure_neg_one_three :
    Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ)) (uniformMeasure (-1) 3) := by
  simp only [Real.rpow_one]
  exact integrable_uniformMeasure continuous_abs.integrableOn_Ioc

/-- **Example 2.7 (`ex:uniform`, signed first moment $S_1(X) = 9/8 - 1/8 = 1$).** -/
theorem signedMoment_uniformMeasure_neg_one_three :
    signedMoment (uniformMeasure (-1) 3) id 1 = 1 := by
  rw [signedMoment_eq_sub aemeasurable_id zero_lt_one
      integrable_abs_id_uniformMeasure_neg_one_three,
    posMoment_uniformMeasure_neg_one_three, negMoment_uniformMeasure_neg_one_three]
  norm_num

/-- **Example 2.7 (`ex:uniform`, mean $\mathbb{E}[X] = 1$).** -/
theorem integral_id_uniformMeasure_neg_one_three :
    (∫ x, x ∂uniformMeasure (-1) 3) = 1 := by
  rw [integral_id_uniformMeasure neg_one_lt_three]
  norm_num

/-- **Example 2.7 (`ex:uniform`, absolute first moment $A_1(X) = 9/8 + 1/8 = 5/4$).** -/
theorem absMoment_uniformMeasure_neg_one_three :
    absMoment (uniformMeasure (-1) 3) id 1 = 5 / 4 := by
  rw [absMoment_eq_add aemeasurable_id zero_lt_one
      integrable_abs_id_uniformMeasure_neg_one_three,
    posMoment_uniformMeasure_neg_one_three, negMoment_uniformMeasure_neg_one_three]
  norm_num

/-- **Figure 1 (`fig:uniform`, blue area $\int_{-1}^0 F_X(t)\,dt = M_1^-(X) = 1/8$).** -/
theorem integral_cdf_uniformMeasure_neg_one_zero :
    (∫ t in (-1 : ℝ)..0, cdf (uniformMeasure (-1) 3) t) =
      negMoment (uniformMeasure (-1) 3) id 1 := by
  have hcongr : EqOn (fun t : ℝ ↦ cdf (uniformMeasure (-1) 3) t)
      (fun t : ℝ ↦ (t + 1) / 4) (Ioc (-1) 0) := by
    intro t ht
    dsimp only
    rw [cdf_uniformMeasure_neg_one_three, ite_eq_right (not_lt.mpr ht.1.le),
      ite_eq_left (ht.2.trans_lt (by norm_num))]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
    setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
  have h : (fun t : ℝ ↦ (t + 1) / 4) = fun t : ℝ ↦ (1 / 4 : ℝ) * (t + 1) := by ext t; ring
  rw [h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, negMoment_uniformMeasure_neg_one_three]
  norm_num

/-- **Figure 1 (`fig:uniform`, red area $\int_0^3 \{1 - F_X(t)\}\,dt = M_1^+(X) = 9/8$).** -/
theorem integral_one_sub_cdf_uniformMeasure_zero_three :
    (∫ t in (0 : ℝ)..3, (1 - cdf (uniformMeasure (-1) 3) t)) =
      posMoment (uniformMeasure (-1) 3) id 1 := by
  have hcongr : EqOn (fun t : ℝ ↦ 1 - cdf (uniformMeasure (-1) 3) t)
      (fun t : ℝ ↦ (3 - t) / 4) (Ioo 0 3) := by
    intro t ht
    dsimp only
    rw [cdf_uniformMeasure_neg_one_three, ite_eq_right (by linarith [ht.1]), ite_eq_left ht.2]
    ring
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
    integral_pos_tail_area_uniform, posMoment_uniformMeasure_neg_one_three]

end Papers.arxiv_2606_14019

end
