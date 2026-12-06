module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2604_04162.Defs
public import Papers.arxiv_2604_04162.Polarity
public import Papers.arxiv_2604_04162.TransitionHolomorphic

import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralInversion
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralStieltjes
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralStrip
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# The Riemann Zeta Example (`ex_zeta_function`)

Formalization of Example 5.1 (Section 5, L532–673) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- $\Omega_{1,\infty}$ (`eq:zetamu`): `zetaMuRight` induces $\sum_{n \ge 1} \delta_{\log n}$
  (`stieltjesMeasure_zetaMuRight`) and co-positive definiteness of `riemannZeta`.
- Growth & pole (`eq:zetagrowth`): `satisfiesPLCondition_riemannZeta`,
  `isPoleOfOrderAt_riemannZeta_one`, `residue_riemannZeta_one`.
- $\Omega_{0,1}$ (`eq:mul`, `eq:zeroone`): `zetaMu01` satisfies
  `zetaMuRight t - zetaMu01 t = exp t - 1`, forms a Laplace pair across $\mathrm{Re}\,s = 1$
  (`transition_riemannZeta_one`), refutes co-positive/co-negative definiteness on $\Omega_{0,1}$,
  and diverges for $\mathrm{Re}\,s \le 0$.
- $\zeta(s)/s$ (`eq:zetasobres01`, `eq:minusonezero`, `eq:zetasobresmenosum`): `zetaFn01` and
  `zetaFnNeg10` form an `IsAbsContLaplacePair` across $\mathrm{Re}\,s = 0$ with residue $-1/2$,
  and diverge for $\mathrm{Re}\,s \le -1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Shared Normalization, Bounded-Variation, and Integral Helpers -/

private lemma locallyBoundedVariationOn_ofReal_monotone {μ : ℝ → ℝ} (hμ : Monotone μ) :
    LocallyBoundedVariationOn (fun t : ℝ ↦ (μ t : ℂ)) univ :=
  Complex.isometry_ofReal.lipschitzWith.comp_locallyBoundedVariationOn
    (hμ.monotoneOn univ).locallyBoundedVariationOn

private lemma isMidpointNormalized_ofReal {μ : ℝ → ℝ}
    (hLBV : LocallyBoundedVariationOn μ univ) (hnorm : Function.IsMidpointNormalized μ) :
    Function.IsMidpointNormalized (fun t : ℝ ↦ (μ t : ℂ)) :=
  (Function.isMidpointNormalized_iff _).2 ⟨by simp [hnorm.zero], fun t ↦ by
    have hR : Function.rightLim (fun u : ℝ ↦ (μ u : ℂ)) t = ↑(Function.rightLim μ t) :=
      _root_.rightLim_eq_of_tendsto
        ((Complex.continuous_ofReal.tendsto _).comp (hLBV.tendsto_rightLim t))
    have hL : Function.leftLim (fun u : ℝ ↦ (μ u : ℂ)) t = ↑(Function.leftLim μ t) :=
      _root_.leftLim_eq_of_tendsto
        ((Complex.continuous_ofReal.tendsto _).comp (hLBV.tendsto_leftLim t))
    rw [hR, hL, Complex.real_smul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by simpa [smul_eq_mul] using hnorm.apply_eq t)⟩

private lemma locallyIntegrable_cexp_mul {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) (s : ℂ) :
    LocallyIntegrable (fun t : ℝ ↦ Complex.exp (-s * t) * f t) volume := by
  simpa only [mul_comm] using
    hf.continuous_mul (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t))

private lemma integral_split_zero {f : ℝ → ℂ} (hf : Integrable f volume) :
    ∫ t : ℝ, f t = (∫ t in Iic (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t := by
  rw [← setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
    hf.integrableOn hf.integrableOn, Iic_union_Ioi, setIntegral_univ]

private lemma norm_cexp_neg_mul (s : ℂ) (t : ℝ) :
    ‖Complex.exp (-s * t)‖ = Real.exp (-s.re * t) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]

private lemma aestronglyMeasurable_cpow_Ioi (w : ℂ) :
    AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ w) (volume.restrict (Ioi (1 : ℝ))) :=
  ContinuousOn.aestronglyMeasurable (fun u hu ↦ (Complex.continuousAt_ofReal_cpow_const u w
    (Or.inr (zero_lt_one.trans hu).ne')).continuousWithinAt) measurableSet_Ioi

private lemma integral_Iic_cexp_neg_mul {s : ℂ} (hs : s.re < 0) :
    ∫ t in Iic (0 : ℝ), Complex.exp (-s * t) = -s⁻¹ := by
  simpa [mul_comm (-s), inv_neg] using
    integral_exp_mul_complex_Iic (a := -s) (by simpa using neg_pos.2 hs) 0

private lemma measurable_fract : Measurable (fun u : ℝ ↦ u - (Nat.floor u : ℝ)) :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)

/-! ### Determining Function `zetaMuRight` on $\Omega_{1,\infty}$ -/

/-- Midpoint-normalized determining function $\mu_{1,\infty}$ for $\zeta(s)$ on
$\Omega_{1,\infty}$ (`eq:zetamu`). -/
def zetaMuRight (t : ℝ) : ℝ :=
  if t < 0 then -(1 / 2 : ℝ)
  else if Real.exp t = (Nat.floor (Real.exp t) : ℝ) then (Nat.floor (Real.exp t) : ℝ) - 1
  else (Nat.floor (Real.exp t) : ℝ) - 1 / 2

/-- Function-level unfolding of `zetaMuRight`. -/
theorem zetaMuRight_def : zetaMuRight = fun t : ℝ ↦ if t < 0 then -(1 / 2 : ℝ)
    else if Real.exp t = (Nat.floor (Real.exp t) : ℝ) then (Nat.floor (Real.exp t) : ℝ) - 1
    else (Nat.floor (Real.exp t) : ℝ) - 1 / 2 := by unfold zetaMuRight; rfl

/-- Pointwise evaluation of `zetaMuRight`. -/
@[simp, grind =]
theorem zetaMuRight_apply (t : ℝ) : zetaMuRight t = if t < 0 then -(1 / 2 : ℝ)
    else if Real.exp t = (Nat.floor (Real.exp t) : ℝ) then (Nat.floor (Real.exp t) : ℝ) - 1
    else (Nat.floor (Real.exp t) : ℝ) - 1 / 2 := by unfold zetaMuRight; rfl

/-- On negative inputs, `zetaMuRight` equals $-1/2$. -/
theorem zetaMuRight_neg {t : ℝ} (ht : t < 0) : zetaMuRight t = -(1 / 2 : ℝ) := by simp [ht]

/-- At $t = 0$, `zetaMuRight` vanishes. -/
theorem zetaMuRight_zero : zetaMuRight 0 = 0 := by simp

/-- At jump points $t = \log(n + 1)$ ($n \in \mathbb{N}$), `zetaMuRight` equals $n$. -/
theorem zetaMuRight_log_nat_succ (n : ℕ) : zetaMuRight (Real.log (n + 1 : ℝ)) = n := by
  have hexp : Real.exp (Real.log (n + 1 : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
    rw [Real.exp_log (by positivity)]; push_cast; ring
  simp only [zetaMuRight_apply, not_lt.2 (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + 1)),
    ↓reduceIte, hexp, Nat.floor_natCast]; push_cast; ring

/-- On $t > 0$ away from $\log \mathbb{N}$, `zetaMuRight t` equals $\lfloor e^t \rfloor - 1/2$. -/
theorem zetaMuRight_of_pos_of_ne_nat {t : ℝ} (ht : 0 < t) (hne : ∀ n : ℕ, Real.exp t ≠ n) :
    zetaMuRight t = (Nat.floor (Real.exp t) : ℝ) - 1 / 2 := by
  simp [zetaMuRight_apply, not_lt.2 ht.le, hne (Nat.floor (Real.exp t))]

private lemma zetaMuRight_eq_on_Ioo {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : u ∈ Ioo (Real.log (n : ℝ)) (Real.log ((n + 1 : ℕ) : ℝ))) :
    zetaMuRight u = (n : ℝ) - 1 / 2 := by
  have h1 := (Real.exp_log (Nat.cast_pos.2 hn)).symm.trans_lt (Real.exp_lt_exp.2 hu.1)
  have hfl : Nat.floor (Real.exp u) = n := (Nat.floor_eq_iff (Real.exp_pos _).le).2
    ⟨h1.le, by simpa using (Real.exp_lt_exp.2 hu.2).trans_eq (Real.exp_log (by positivity))⟩
  simp [not_lt.2 ((Real.log_nonneg (by exact_mod_cast hn)).trans hu.1.le), hfl, h1.ne']

/-- `zetaMuRight` is monotone non-decreasing on $\mathbb{R}$. -/
theorem monotone_zetaMuRight : Monotone zetaMuRight := fun t₁ t₂ hle ↦ by
  rcases lt_or_ge t₂ 0 with ht₂ | ht₂
  · rw [zetaMuRight_neg (hle.trans_lt ht₂), zetaMuRight_neg ht₂]
  · rcases lt_or_ge t₁ 0 with ht₁ | ht₁
    · rw [zetaMuRight_neg ht₁, zetaMuRight_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 ht₂)]
      split_ifs <;> linarith [show (1 : ℝ) ≤ Nat.floor (Real.exp t₂) from
        by exact_mod_cast (Nat.one_le_floor_iff _).2 (Real.one_le_exp ht₂)]
    · have hexp := Real.exp_le_exp.2 hle
      simp only [zetaMuRight_apply, not_lt.2 ht₁, not_lt.2 ht₂, ↓reduceIte]
      rcases eq_or_lt_of_le (Nat.floor_mono hexp) with heq | hlt
      · rw [heq]; by_cases h₁ : Real.exp t₁ = (Nat.floor (Real.exp t₂) : ℝ)
        · simp only [h₁, ↓reduceIte]; split_ifs <;> linarith
        · simp only [h₁, ↓reduceIte]; split_ifs with h₂
          · exact absurd (le_antisymm (h₂ ▸ hexp) (heq ▸ Nat.floor_le (Real.exp_pos _).le)) h₁
          · rfl
      · split_ifs <;> linarith [show (Nat.floor (Real.exp t₁) : ℝ) + 1 ≤
          Nat.floor (Real.exp t₂) from by exact_mod_cast Nat.succ_le_of_lt hlt]

private noncomputable def zetaRightCount (t : ℝ) : ℕ :=
  if t < 0 then 0 else Nat.floor (Real.exp t)

private lemma zetaRightCount_spec (n : ℕ) (t : ℝ) :
    Real.log (n + 1 : ℝ) ≤ t ↔ n < zetaRightCount t := by
  by_cases ht : t < 0
  · simp [zetaRightCount, ht,
      not_le.2 (ht.trans_le (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + 1)))]
  · rw [zetaRightCount, ite_eq_right_iff.mpr fun h ↦ absurd h ht, Real.log_le_iff_le_exp
      (by positivity), show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
      ← Nat.le_floor_iff (Real.exp_pos t).le, ← Nat.lt_iff_add_one_le]

private lemma rightLim_zetaMuRight (t : ℝ) :
    Function.rightLim zetaMuRight t = (zetaRightCount t : ℝ) - 1 / 2 := by
  refine _root_.rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  by_cases ht : t < 0
  · simp only [zetaRightCount, ht, ↓reduceIte, Nat.cast_zero, zero_sub]
    exact Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds ht)) fun _ hu ↦
      (zetaMuRight_neg hu).symm
  · set k := Nat.floor (Real.exp t)
    have hk : 1 ≤ k := (Nat.one_le_floor_iff _).2 (Real.one_le_exp (le_of_not_gt ht))
    have hlog : t < Real.log ((k + 1 : ℕ) : ℝ) := (Real.lt_log_iff_exp_lt
      (by exact_mod_cast Nat.succ_pos k)).2 (by push_cast; exact Nat.lt_floor_add_one _)
    simp only [zetaRightCount, ht, ↓reduceIte]
    exact Eventually.mono (Ioo_mem_nhdsGT hlog) fun _ hu ↦
      (zetaMuRight_eq_on_Ioo hk ⟨((Real.log_le_iff_le_exp (by exact_mod_cast hk)).2
        (Nat.floor_le (Real.exp_pos t).le)).trans_lt hu.1, hu.2⟩).symm

private lemma leftLim_zetaMuRight (t : ℝ) :
    Function.leftLim zetaMuRight t =
      if t ≤ 0 then -(1 / 2 : ℝ)
      else if Real.exp t = (Nat.floor (Real.exp t) : ℝ) then (Nat.floor (Real.exp t) : ℝ) - 3 / 2
      else (Nat.floor (Real.exp t) : ℝ) - 1 / 2 := by
  refine _root_.leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  rcases le_or_gt t 0 with ht | ht
  · simp only [ht, ↓reduceIte]
    exact Eventually.mono self_mem_nhdsWithin fun _ hu ↦ (zetaMuRight_neg (hu.trans_le ht)).symm
  · set k := Nat.floor (Real.exp t)
    have hk : 1 ≤ k := (Nat.one_le_floor_iff _).2 (Real.one_le_exp ht.le)
    simp only [not_le.2 ht, ↓reduceIte]; by_cases heq : Real.exp t = (k : ℝ)
    · have hk2 : 2 ≤ k := Nat.succ_le_of_lt <| lt_of_le_of_ne hk fun h1 ↦ by
        rw [← h1, Nat.cast_one] at heq; linarith [Real.one_lt_exp_iff.2 ht]
      have ht_eq : t = Real.log (k : ℝ) := heq ▸ (Real.log_exp t).symm
      simp only [heq, ↓reduceIte]
      refine Eventually.mono (Ioo_mem_nhdsLT ((Real.log_lt_log (Nat.cast_pos.2 (by omega))
        (Nat.cast_lt.2 (Nat.sub_lt hk zero_lt_one))).trans_eq ht_eq.symm)) fun _ hu ↦ ?_
      rw [zetaMuRight_eq_on_Ioo (n := k - 1) (by omega)
        ⟨hu.1, hu.2.trans_eq (by rw [ht_eq, Nat.sub_add_cancel hk])⟩, Nat.cast_sub hk]; simp; ring
    · simp only [heq, ↓reduceIte]
      exact Eventually.mono (Ioo_mem_nhdsLT ((Real.log_lt_iff_lt_exp (by exact_mod_cast hk)).2
        (lt_of_le_of_ne (Nat.floor_le (Real.exp_pos t).le) (Ne.symm heq)))) fun _ hu ↦
        (zetaMuRight_eq_on_Ioo hk ⟨hu.1, hu.2.trans ((Real.lt_log_iff_exp_lt
          (by positivity)).2 (by push_cast; exact Nat.lt_floor_add_one _))⟩).symm

/-- `zetaMuRight` is midpoint-normalized as a complex-valued determining function
(`eq:zetamu`). -/
theorem isMidpointNormalized_zetaMuRight :
    Function.IsMidpointNormalized (fun t : ℝ ↦ (zetaMuRight t : ℂ)) := by
  refine isMidpointNormalized_ofReal
    (monotone_zetaMuRight.monotoneOn univ).locallyBoundedVariationOn
    ((Function.isMidpointNormalized_iff _).2 ⟨zetaMuRight_zero, fun t ↦ ?_⟩)
  rw [rightLim_zetaMuRight, leftLim_zetaMuRight, zetaMuRight_apply, smul_eq_mul]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [zetaRightCount, ht, ht.le]; ring
  · simp [zetaRightCount]; ring
  · simp only [zetaRightCount, not_lt.2 ht.le, not_le.2 ht, ↓reduceIte]; split_ifs <;> ring

/-- The Stieltjes measure associated with `zetaMuRight` is the countable sum of unit Dirac masses
at $\log(n + 1)$ for $n \in \mathbb{N}$ (`eq:zetamu`). -/
theorem stieltjesMeasure_zetaMuRight :
    monotone_zetaMuRight.stieltjesFunction.measure =
      Measure.sum (fun n : ℕ ↦ Measure.dirac (Real.log (n + 1 : ℝ))) := by
  refine MeasureTheory.Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  have hKab : zetaRightCount a ≤ zetaRightCount b := by_contra fun hlt ↦ (lt_irrefl _)
    ((zetaRightCount_spec _ b).1
      (((zetaRightCount_spec _ a).2 (Nat.lt_of_not_ge hlt)).trans hab.le))
  have hmem (n : ℕ) : Real.log (n + 1 : ℝ) ∈ Ioc a b ↔
      n ∈ Finset.Ico (zetaRightCount a) (zetaRightCount b) := by
    rw [mem_Ioc, ← not_le (a := Real.log (n + 1 : ℝ)), zetaRightCount_spec, zetaRightCount_spec,
      Finset.mem_Ico]; omega
  rw [monotone_zetaMuRight.stieltjesFunction.measure_Ioc,
    monotone_zetaMuRight.stieltjesFunction_eq, monotone_zetaMuRight.stieltjesFunction_eq,
    rightLim_zetaMuRight, rightLim_zetaMuRight,
    show ((zetaRightCount b : ℝ) - 1 / 2) - ((zetaRightCount a : ℝ) - 1 / 2) =
      ((zetaRightCount b - zetaRightCount a : ℕ) : ℝ) by rw [Nat.cast_sub hKab]; ring,
    ENNReal.ofReal_natCast, Measure.sum_apply _ measurableSet_Ioc]
  simp_rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_apply, Pi.one_apply, hmem]
  rw [tsum_eq_sum (s := Finset.Ico (zetaRightCount a) (zetaRightCount b))
      fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn,
    Finset.sum_congr rfl fun _ hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h,
    Finset.sum_const, nsmul_one, Nat.card_Ico]

private lemma integrable_exp_stieltjesMeasure_zetaMuRight {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun t : ℝ ↦ Real.exp (-s.re * t))
      monotone_zetaMuRight.stieltjesFunction.measure := by
  rw [stieltjesMeasure_zetaMuRight, integrable_sum_measure_iff]
  refine ⟨fun _ ↦ integrable_dirac (by simp), ?_⟩
  simp_rw [integral_dirac, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg]
  refine (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hs) |>.congr fun n ↦ ?_
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)), mul_comm s.re, one_div]
  push_cast; rfl

private lemma complexTwoSidedLaplace_zetaMuRight_eq {s : ℂ} (hs : 1 < s.re) :
    complexTwoSidedLaplace monotone_zetaMuRight.stieltjesFunction.measure s = riemannZeta s := by
  have hintC : Integrable (fun t : ℝ ↦ Complex.exp (-s * t))
      monotone_zetaMuRight.stieltjesFunction.measure :=
    (integrable_exp_stieltjesMeasure_zetaMuRight hs).mono'
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [norm_cexp_neg_mul])
  rw [complexTwoSidedLaplace_apply, stieltjesMeasure_zetaMuRight,
    integral_sum_measure (stieltjesMeasure_zetaMuRight ▸ hintC)]
  simp_rw [integral_dirac, neg_mul, Complex.exp_neg, ← one_div]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; refine tsum_congr fun n ↦ ?_
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < n + 1).ne'),
    ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_log (by positivity), mul_comm s]

/-- `riemannZeta` is co-positive definite on the right half-plane $\Omega_{1,\infty}$
(`eq:zetamu`). -/
theorem isCoPositiveDefinite_riemannZeta_right : IsCoPositiveDefinite riemannZeta 1 ⊤ :=
  isCoPositiveDefinite_of_monotone_of_integrable monotone_zetaMuRight
    (fun _ hs ↦ integrable_exp_stieltjesMeasure_zetaMuRight
      (EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs).1))
    (fun _ hs ↦ (complexTwoSidedLaplace_zetaMuRight_eq
      (EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs).1)).symm)

/-- `zetaMuRight` represents `riemannZeta` bilaterally on $\Omega_{1,\infty}$ (`eq:zetamu`). -/
theorem hasBilateralLaplaceOnStrip_riemannZeta_right :
    BilateralLaplace.HasBilateralLaplaceOnStrip (fun t : ℝ ↦ (zetaMuRight t : ℂ)) 1 ⊤
      riemannZeta :=
  (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hs1 _ ↦ by
    have hs : 1 < s.re := EReal.coe_lt_coe_iff.1 hs1
    rw [← complexTwoSidedLaplace_zetaMuRight_eq hs]
    exact BilateralLaplace.hasBilateralLaplace_of_monotone_of_integrable monotone_zetaMuRight
      (integrable_exp_stieltjesMeasure_zetaMuRight hs)

/-! ### Phragmén–Lindelöf Bound and Simple Pole at $s = 1$ -/

private lemma meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact (((MeromorphicAt.id 1 |>.sub (MeromorphicAt.const 1 1)).inv).add
      (differentiable_riemannZeta₀.analyticAt 1).meromorphicAt).congr
      (eventually_nhdsWithin_of_forall fun _ hz ↦ (riemannZeta_eq_inv_sub_add hz).symm)
  · exact (analyticOn_riemannZeta s hs).meromorphicAt

/-- `riemannZeta` satisfies the Phragmén–Lindelöf growth condition on every vertical strip
$\Omega_{a, b}$ whose boundary lines avoid $s = 1$ (`eq:zetagrowth`). -/
theorem satisfiesPLCondition_riemannZeta {a b : ℝ} (hab : a < b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    SatisfiesPLCondition riemannZeta a b where
  hab := hab; meromorphicOn := fun s _ ↦ meromorphicAt_riemannZeta s
  continuousOn_boundary := fun _ hs ↦ (differentiableAt_riemannZeta fun h1 ↦ by
    rw [h1, Complex.one_re] at hs; rcases hs with h | h <;> tauto).continuousAt.continuousWithinAt
  exists_bound := by
    obtain ⟨C, A_exp, hC, _, hbd⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip a b
    let K : ℝ := Real.pi / (2 * (b - a)); let n : ℕ := Nat.ceil A_exp
    have hK_pos : 0 < K := div_pos Real.pi_pos (by linarith)
    have hK_lt : K < Real.pi / |b - a| := by
      rw [abs_of_pos (sub_pos.2 hab)]
      exact div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)
    refine ⟨C * (2 / K) ^ n * (n.factorial : ℝ), by positivity, 1, zero_lt_one, 1, zero_lt_one,
      K, hK_pos, hK_lt, fun x hx y hy ↦ (hbd ((x : ℂ) + (y : ℂ) * Complex.I)
        (by simpa using hx.1.le) (by simpa using hx.2.le) (by simpa using hy)).trans ?_⟩
    have h2t : (2 / K) * (K * |y|) = 2 * |y| := by field_simp [hK_pos.ne']
    have hpow : (1 + |y|) ^ A_exp ≤ ((2 / K) * (K * |y|)) ^ n :=
      ((Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil _)).trans_eq
        (Real.rpow_natCast _ _)).trans (pow_le_pow_left₀ (by positivity)
          (by linarith [show (1 : ℝ) ≤ |y| by simpa using hy, h2t]) n)
    have hdiv := Real.pow_div_factorial_le_exp (Real.exp (K * |y|)) (Real.exp_pos _).le n
    rw [div_le_iff₀ (by positivity), mul_comm (Real.exp _)] at hdiv
    have hexp : (K * |y|) ^ n ≤ (n.factorial : ℝ) * Real.exp (Real.exp (K * |y|)) :=
      (pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (K * |y|)]) n).trans hdiv
    have h1 : C * (1 + |y|) ^ A_exp ≤ C * (2 / K) ^ n * (K * |y|) ^ n := by
      rw [mul_assoc, ← mul_pow]; exact mul_le_mul_of_nonneg_left hpow hC.le
    have h2 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ C * (2 / K) ^ n)
    simpa [one_mul, mul_assoc] using h1.trans h2

private lemma satisfiesPLCondition_riemannZeta_div_id {a b : ℝ} (hab : a < b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    SatisfiesPLCondition (fun s : ℂ ↦ riemannZeta s / s) a b where
  hab := hab; meromorphicOn := fun s _ ↦ (meromorphicAt_riemannZeta s).div (MeromorphicAt.id s)
  continuousOn_boundary := fun _ hs ↦ ((differentiableAt_riemannZeta fun h1 ↦ by
    rw [h1, Complex.one_re] at hs; rcases hs with h | h <;> tauto).continuousAt.div
      continuousAt_id fun h0 ↦ by rw [id_eq] at h0; rw [h0, Complex.zero_re] at hs
                                  rcases hs with h | h <;> tauto).continuousWithinAt
  exists_bound := by
    obtain ⟨A, hA, B, hB, Y, _, K, hK0, hK, hbd⟩ :=
      (satisfiesPLCondition_riemannZeta hab ha1 hb1).exists_bound
    refine ⟨A, hA, B, hB, max Y 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), K, hK0, hK,
      fun x hx y hy ↦ ((norm_div (riemannZeta _) _).symm ▸ div_le_self (norm_nonneg _)
        ((le_max_right Y 1).trans hy |>.trans
          (by simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)))).trans
        (hbd x hx y ((le_max_left Y 1).trans hy))⟩

private lemma isPoleOfOrderAt_of_zpow_smul {f g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hg0 : g z₀ ≠ 0) (hfg : f =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ (-1 : ℤ) • g z) :
    Complex.IsPoleOfOrderAt f z₀ 1 :=
  let hm := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.2 ⟨-1, g, hg, hfg⟩
  Complex.isPoleOfOrderAt_iff.2
    ⟨one_pos, hm, (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, hg, hg0, hfg⟩⟩

private lemma riemannZeta_eventuallyEq_zpow_smul :
    riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)] fun z ↦ (z - 1) ^ (-1 : ℤ) • riemannZeta₁ z :=
  eventually_nhdsWithin_of_forall fun _ hz ↦ by
    dsimp only; rw [riemannZeta_eq_inv_sub_mul hz, smul_eq_mul, zpow_neg_one]

/-- `riemannZeta` has a simple pole at $s = 1$. -/
theorem isPoleOfOrderAt_riemannZeta_one : Complex.IsPoleOfOrderAt riemannZeta 1 1 :=
  isPoleOfOrderAt_of_zpow_smul (differentiable_riemannZeta₁.analyticAt 1) (by simp)
    riemannZeta_eventuallyEq_zpow_smul

/-- The residue of `riemannZeta` at $s = 1$ equals $1$. -/
theorem residue_riemannZeta_one : TauCeti.Contour.residue riemannZeta 1 = 1 := by
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul le_rfl
    (differentiable_riemannZeta₁.analyticAt 1) riemannZeta_eventuallyEq_zpow_smul]; simp

/-! ### Determining Function `zetaMu01` and Critical-Strip Transition ($\Omega_{0,1}$) -/

/-- Midpoint-normalized determining function $\mu_{0,1}$ for $\zeta(s)$ on $\Omega_{0,1}$
(`eq:mul`). -/
def zetaMu01 (t : ℝ) : ℝ :=
  if t < 0 then 1 / 2 - Real.exp t
  else if Real.exp t = (Nat.floor (Real.exp t) : ℝ) then (Nat.floor (Real.exp t) : ℝ) - Real.exp t
  else 1 / 2 - (Real.exp t - (Nat.floor (Real.exp t) : ℝ))

/-- Function-level unfolding of `zetaMu01`. -/
theorem zetaMu01_def : zetaMu01 = fun t : ℝ ↦ if t < 0 then 1 / 2 - Real.exp t
    else if Real.exp t = (Nat.floor (Real.exp t) : ℝ) then
      (Nat.floor (Real.exp t) : ℝ) - Real.exp t
    else 1 / 2 - (Real.exp t - (Nat.floor (Real.exp t) : ℝ)) := by unfold zetaMu01; rfl

/-- Pointwise evaluation of `zetaMu01`. -/
@[simp, grind =]
theorem zetaMu01_apply (t : ℝ) : zetaMu01 t = if t < 0 then 1 / 2 - Real.exp t
    else if Real.exp t = (Nat.floor (Real.exp t) : ℝ) then
      (Nat.floor (Real.exp t) : ℝ) - Real.exp t
    else 1 / 2 - (Real.exp t - (Nat.floor (Real.exp t) : ℝ)) := by unfold zetaMu01; rfl

/-- Pointwise jump identity $\mu_{1,\infty}(t) - \mu_{0,1}(t) = e^t - 1$ (`eq:mul`). -/
theorem zetaMuRight_sub_zetaMu01 (t : ℝ) : zetaMuRight t - zetaMu01 t = Real.exp t - 1 := by
  rw [zetaMuRight_apply, zetaMu01_apply]; split_ifs <;> ring

private lemma zetaMu01_eq_sub_complex :
    (fun t : ℝ ↦ (zetaMu01 t : ℂ)) =
      (fun t : ℝ ↦ (zetaMuRight t : ℂ)) - fun t : ℝ ↦ ((Real.exp t - 1 : ℝ) : ℂ) := by
  ext t; rw [Pi.sub_apply, ← Complex.ofReal_sub]; congr 1; linarith [zetaMuRight_sub_zetaMu01 t]

private lemma norm_zetaMu01_le (t : ℝ) : ‖(zetaMu01 t : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, zetaMu01_apply]; split_ifs with h1 h2
  · rw [abs_le]; exact ⟨by linarith [Real.exp_lt_one_iff.2 h1], by linarith [Real.exp_pos t]⟩
  · rw [← h2, sub_self, abs_zero]; norm_num
  · rw [abs_le]; exact ⟨by linarith [Nat.lt_floor_add_one (Real.exp t)],
      by linarith [Nat.floor_le (Real.exp_pos t).le]⟩

/-- `zetaMu01` has locally bounded variation on $\mathbb{R}$. -/
theorem locallyBoundedVariationOn_zetaMu01 :
    LocallyBoundedVariationOn (fun t : ℝ ↦ (zetaMu01 t : ℂ)) univ :=
  zetaMu01_eq_sub_complex ▸ (locallyBoundedVariationOn_ofReal_monotone monotone_zetaMuRight).sub
    (locallyBoundedVariationOn_ofReal_monotone fun _ _ h ↦
      sub_le_sub_right (Real.exp_le_exp.2 h) 1)

/-- `zetaMu01` is midpoint-normalized on $\mathbb{R}$ (`eq:mul`). -/
theorem isMidpointNormalized_zetaMu01 :
    Function.IsMidpointNormalized (fun t : ℝ ↦ (zetaMu01 t : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ ((Real.exp t - 1 : ℝ) : ℂ)
  have hLBV_r := locallyBoundedVariationOn_ofReal_monotone monotone_zetaMuRight
  have hcont : Continuous g := by fun_prop
  refine (Function.isMidpointNormalized_iff _).2 ⟨by simp [zetaMu01_apply], fun t ↦ ?_⟩
  have hR : Function.rightLim ((fun u : ℝ ↦ (zetaMuRight u : ℂ)) - g) t =
      Function.rightLim (fun u : ℝ ↦ (zetaMuRight u : ℂ)) t - g t := _root_.rightLim_eq_of_tendsto
    ((hLBV_r.tendsto_rightLim t).sub (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hL : Function.leftLim ((fun u : ℝ ↦ (zetaMuRight u : ℂ)) - g) t =
      Function.leftLim (fun u : ℝ ↦ (zetaMuRight u : ℂ)) t - g t := _root_.leftLim_eq_of_tendsto
    ((hLBV_r.tendsto_leftLim t).sub (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  rw [congrFun zetaMu01_eq_sub_complex t, zetaMu01_eq_sub_complex, hR, hL, Pi.sub_apply,
    isMidpointNormalized_zetaMuRight.apply_eq t]
  dsimp only [g]; simp only [Complex.real_smul]; push_cast; ring

/-! ### Absolutely Continuous Density `zetaFn01` on $\Omega_{0,1}$ (`eq:zetasobres01`) -/

/-- Density $f_{0,1}$ for the bilateral Laplace representation of $\zeta(s)/s$ on $\Omega_{0,1}$
(`eq:zetasobres01`). -/
def zetaFn01 (t : ℝ) : ℂ :=
  if 0 ≤ t then -((Real.exp t - (Nat.floor (Real.exp t) : ℝ) : ℝ) : ℂ) else -(Real.exp t : ℂ)

/-- Function-level unfolding of `zetaFn01`. -/
theorem zetaFn01_def : zetaFn01 = fun t : ℝ ↦ if 0 ≤ t then
    -((Real.exp t - (Nat.floor (Real.exp t) : ℝ) : ℝ) : ℂ) else -(Real.exp t : ℂ) := by
  unfold zetaFn01; rfl

/-- Pointwise evaluation of `zetaFn01`. -/
@[simp, grind =]
theorem zetaFn01_apply (t : ℝ) : zetaFn01 t = if 0 ≤ t then
    -((Real.exp t - (Nat.floor (Real.exp t) : ℝ) : ℝ) : ℂ) else -(Real.exp t : ℂ) := by
  unfold zetaFn01; rfl

/-- Density $f_{-1,0}$ for the bilateral Laplace representation of $\zeta(s)/s$ on $\Omega_{-1,0}$
(`eq:zetasobresmenosum`). -/
def zetaFnNeg10 (t : ℝ) : ℂ :=
  if 0 ≤ t then ((1 / 2 - (Real.exp t - (Nat.floor (Real.exp t) : ℝ)) : ℝ) : ℂ)
  else ((1 / 2 - Real.exp t : ℝ) : ℂ)

/-- Function-level unfolding of `zetaFnNeg10`. -/
theorem zetaFnNeg10_def : zetaFnNeg10 = fun t : ℝ ↦ if 0 ≤ t then
    ((1 / 2 - (Real.exp t - (Nat.floor (Real.exp t) : ℝ)) : ℝ) : ℂ)
  else ((1 / 2 - Real.exp t : ℝ) : ℂ) := by unfold zetaFnNeg10; rfl

/-- Pointwise evaluation of `zetaFnNeg10`. -/
@[simp, grind =]
theorem zetaFnNeg10_apply (t : ℝ) : zetaFnNeg10 t = if 0 ≤ t then
    ((1 / 2 - (Real.exp t - (Nat.floor (Real.exp t) : ℝ)) : ℝ) : ℂ)
  else ((1 / 2 - Real.exp t : ℝ) : ℂ) := by unfold zetaFnNeg10; rfl

/-- Transition identity $f_{0,1}(t) + 1/2 = f_{-1,0}(t)$ (`eq:minusonezero`). -/
theorem zetaFn01_add_half (t : ℝ) : zetaFn01 t + 1 / 2 = zetaFnNeg10 t := by
  by_cases ht : 0 ≤ t <;> simp [zetaFn01_apply, zetaFnNeg10_apply, ht] <;> ring

private lemma norm_zetaFn01_le (t : ℝ) : ‖zetaFn01 t‖ ≤ 1 := by
  rw [zetaFn01_apply]; split_ifs <;> rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  · rw [abs_of_nonneg (sub_nonneg.2 (Nat.floor_le (Real.exp_pos _).le))]
    linarith [Nat.lt_floor_add_one (Real.exp t)]
  · rw [abs_of_pos (Real.exp_pos _)]; exact (Real.exp_lt_one_iff.2 (lt_of_not_ge ‹_›)).le

/-- `zetaFn01` is locally integrable on $\mathbb{R}$. -/
theorem locallyIntegrable_zetaFn01 : LocallyIntegrable zetaFn01 volume :=
  locallyIntegrable_iff.2 fun _ hK ↦ IntegrableOn.of_bound hK.measure_lt_top
    ((Complex.continuous_ofReal.measurable.comp (measurable_fract.comp
      Real.continuous_exp.measurable)).neg.ite measurableSet_Ici (by fun_prop :
      Continuous fun t : ℝ ↦ -(Real.exp t : ℂ)).measurable).aestronglyMeasurable
    1 (ae_of_all _ norm_zetaFn01_le)

/-- `zetaFnNeg10` is locally integrable on $\mathbb{R}$. -/
theorem locallyIntegrable_zetaFnNeg10 : LocallyIntegrable zetaFnNeg10 volume :=
  (locallyIntegrable_zetaFn01.add (locallyIntegrable_const (1 / 2 : ℂ))).congr
    (ae_of_all _ zetaFn01_add_half)

private lemma integrableOn_Iic_cexp_mul_zetaFn01 {s : ℂ} (hs1 : s.re < 1) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * zetaFn01 t) (Iic (0 : ℝ)) := by
  refine (integrableOn_exp_mul_Iic (sub_pos.2 hs1) 0).mono'
    ((locallyIntegrable_cexp_mul locallyIntegrable_zetaFn01 s).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [norm_mul, norm_cexp_neg_mul]; rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  · rw [zetaFn01_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 ht0), norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))

private lemma integrable_cexp_mul_zetaFn01 {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * zetaFn01 t) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine (integrableOn_Iic_cexp_mul_zetaFn01 hs1).union ((integrableOn_exp_mul_Ioi
    (neg_lt_zero.2 hs0) 0).mono' ((locallyIntegrable_cexp_mul
      locallyIntegrable_zetaFn01 s).aestronglyMeasurable.restrict) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, norm_cexp_neg_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_zetaFn01_le t)

private lemma integral_Iic_cexp_mul_zetaFn01 {s : ℂ} (hs1 : s.re < 1) :
    ∫ t in Iic (0 : ℝ), Complex.exp (-s * t) * zetaFn01 t = 1 / (s - 1) := by
  have heq : EqOn (fun t : ℝ ↦ Complex.exp (-s * t) * zetaFn01 t)
      (fun t : ℝ ↦ -(Complex.exp (-(s - 1) * t))) (Iio (0 : ℝ)) := fun t ht ↦ by
    dsimp only; rw [zetaFn01_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 ht), mul_neg,
      Complex.ofReal_exp, ← Complex.exp_add]; congr 2; ring
  rw [integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio heq,
    ← integral_Iic_eq_integral_Iio, integral_neg,
    integral_Iic_cexp_neg_mul (s := s - 1) (by simpa using sub_neg.2 hs1), neg_neg, one_div]

private lemma intervalIntegral_cexp_mul_comp_exp (s : ℂ) {B : ℝ} (f : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..B, Complex.exp (-s * t) * f (Real.exp t) =
      ∫ u in (1 : ℝ)..Real.exp B, f u * (u : ℂ) ^ (-(s + 1)) := by
  rw [← Real.exp_zero, ← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := (0 : ℝ))
    (b := B) (f := Real.exp) (f' := Real.exp) (g := fun u ↦ f u * (u : ℂ) ^ (-(s + 1)))
    Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    (fun x _ ↦ (Real.exp_pos x).le)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hpow : (Real.exp t : ℂ) * (Real.exp t : ℂ) ^ (-(s + 1)) = Complex.exp (-s * t) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, Complex.ofReal_exp,
      ← Complex.exp_add]; congr 1; ring
  simp only [Function.comp_apply, Complex.real_smul, ← hpow]; ring

private lemma integrableOn_sawtooth_Ioi {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ ((u - (Nat.floor u : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
      (Ioi (1 : ℝ)) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) zero_lt_one).mono'
    ((Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable.mul
      (aestronglyMeasurable_cpow_Ioi (-(s + 1)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := zero_lt_one.trans hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 (Nat.floor_le hu0.le)),
    Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, Complex.add_re, Complex.one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) (by linarith [Nat.lt_floor_add_one u])

private lemma integral_Ioi_cexp_mul_zetaFn01 {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * zetaFn01 t =
      -∫ u in Ioi (1 : ℝ), ((u - (Nat.floor u : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
  refine tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi 0
    (integrable_cexp_mul_zetaFn01 hs0 hs1).integrableOn tendsto_id).congr' ?_)
    (intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_sawtooth_Ioi hs0)
      Real.tendsto_exp_atTop).neg
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
  rw [← intervalIntegral.integral_neg]; simp_rw [← neg_mul]
  rw [← intervalIntegral_cexp_mul_comp_exp]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [id_eq, uIcc_of_le hB] at ht; simp only [zetaFn01_apply, ht.1, ↓reduceIte]

/-- On $\Omega_{0,1}$, `t ↦ exp (-s * t) * zetaFn01 t` integrates over $\mathbb{R}$ to
$\zeta(s)/s$ (`eq:zetasobres01`). -/
theorem integral_cexp_mul_zetaFn01 {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t : ℝ, Complex.exp (-s * t) * zetaFn01 t = riemannZeta s / s := by
  rw [integral_split_zero (integrable_cexp_mul_zetaFn01 hs0 hs1),
    integral_Iic_cexp_mul_zetaFn01 hs1, integral_Ioi_cexp_mul_zetaFn01 hs0 hs1]
  have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs1
  have hzeta := RiemannZeta.riemannZeta_eq_sum_add_div_sub_mul_integral (N := 1) le_rfl hs0 hs_ne1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow] at hzeta
  rw [hzeta, show (1 : ℂ) + 1 / (s - 1) = s * (1 / (s - 1)) by
    field_simp [sub_ne_zero.2 hs_ne1]; ring]; field_simp [hs_ne0]; ring

/-- Bilateral Laplace representation of $\zeta(s)/s$ on $\Omega_{0,1}$ via `zetaFn01`
(`eq:zetasobres01`). -/
theorem hasBilateralLaplace_zetaFn01_zero_one {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    BilateralLaplace.HasBilateralLaplace (absContPrimitive zetaFn01) s (riemannZeta s / s) := by
  rw [← integral_cexp_mul_zetaFn01 hs0 hs1]
  exact hasBilateralLaplace_absContPrimitive_of_integrable locallyIntegrable_zetaFn01
    (integrable_cexp_mul_zetaFn01 hs0 hs1)

/-- Bilateral Laplace representation of `riemannZeta` on $\Omega_{0,1}$ via `zetaMu01`
(`eq:zeroone`). -/
theorem hasBilateralLaplaceOnStrip_riemannZeta_zero_one :
    BilateralLaplace.HasBilateralLaplaceOnStrip (fun t : ℝ ↦ (zetaMu01 t : ℂ)) 0 1
      riemannZeta :=
  (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hs0 hs1 ↦ by
    have hs0' := EReal.coe_lt_coe_iff.1 hs0; have hs1' := EReal.coe_lt_coe_iff.1 hs1
    have hL := (hasBilateralLaplace_absContPrimitive_iff locallyIntegrable_zetaFn01 s
      (riemannZeta s / s)).1 (hasBilateralLaplace_zetaFn01_zero_one hs0' hs1')
    have hae : (fun t : ℝ ↦ (zetaMu01 t : ℂ) - 1 / 2) =ᵐ[volume] zetaFn01 := by
      filter_upwards [compl_mem_ae_iff.2 ((Set.countable_range
        fun n : ℕ ↦ Real.log (n + 1 : ℝ)).measure_zero volume)] with t ht
      by_cases h0 : t < 0
      · simp [zetaMu01_apply, zetaFn01_apply, h0, not_le.2 h0]
      · have hne : Real.exp t ≠ (Nat.floor (Real.exp t) : ℝ) := fun heq ↦ ht
          ⟨Nat.floor (Real.exp t) - 1, by
            dsimp; rw [Nat.cast_sub ((Nat.one_le_floor_iff _).2 (Real.one_le_exp
              (le_of_not_gt h0))), Nat.cast_one, sub_add_cancel, ← heq, Real.log_exp]⟩
        simp [zetaMu01_apply, zetaFn01_apply, h0, le_of_not_gt h0, hne]
    have hbd_top : Tendsto (fun B : ℝ ↦ Complex.exp (-s * B) * ((zetaMu01 B : ℂ) - 1 / 2))
        atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun B ↦ by
        rw [norm_mul, norm_cexp_neg_mul]
        exact mul_le_of_le_one_right (Real.exp_pos _).le <| (norm_sub_le _ _).trans <| by
          linarith [norm_zetaMu01_le B, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num])
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hs0')))
    have hbd_bot : Tendsto (fun A : ℝ ↦ Complex.exp (-s * A) * ((zetaMu01 A : ℂ) - 1 / 2))
        atBot (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <| (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (sub_pos.2 hs1')).2 tendsto_id)).congr' (by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with A hA
        rw [zetaMu01_apply, ite_eq_left_iff.mpr fun h ↦ absurd hA h,
          show ((1 / 2 - Real.exp A : ℝ) : ℂ) - 1 / 2 = -(Real.exp A : ℂ) by push_cast; ring,
          norm_mul, norm_neg, norm_cexp_neg_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), ← Real.exp_add]; exact congrArg Real.exp (by dsimp; ring))
    have hcomb := ((hbd_top.comp tendsto_snd).sub (hbd_bot.comp tendsto_fst)).add (hL.const_mul s)
    rw [sub_zero, zero_add, mul_div_cancel₀ _ fun h ↦ by simp [h] at hs0'] at hcomb
    exact (BilateralLaplace.hasBilateralLaplace_iff _ _ _).2 (hcomb.congr fun p ↦ by
      dsimp only [Function.comp_def]
      rw [show ∫ t in p.1..p.2, Complex.exp (-s * t) * zetaFn01 t =
          ∫ t in p.1..p.2, Complex.exp (-s * t) * ((zetaMu01 t : ℂ) - 1 / 2) from
          intervalIntegral.integral_congr_ae (by filter_upwards [hae] with t ht _; rw [ht]),
        ← BilateralLaplace.riemannStieltjesCExp_sub_const (1 / 2 : ℂ) s
          (locallyBoundedVariationOn_zetaMu01.intervalIntegrable p.1 p.2),
        BilateralLaplace.riemannStieltjesCExp_apply])

private lemma isLaplacePair_shrink_right {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ} {a : EReal} {c : ℝ}
    {b b' : EReal} (hLP : IsLaplacePair F μ_l μ_r a c b) (hc : (c : EReal) < b') (hb' : b' ≤ b) :
    IsLaplacePair F μ_l μ_r a c b' where
  hac := hLP.hac; hcb := hc; lbv_left := hLP.lbv_left; lbv_right := hLP.lbv_right
  norm_left := hLP.norm_left; norm_right := hLP.norm_right; rep_left := hLP.rep_left
  meromorphicOn := fun s hs ↦ let ⟨h1, h2⟩ := (mem_verticalStrip_iff _ _ _).1 hs
    hLP.meromorphicOn s ((mem_verticalStrip_iff _ _ _).2 ⟨h1, lt_of_lt_of_le h2 hb'⟩)
  rep_right := (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun _ hs0 hs1 ↦
    hLP.rep_right.apply hs0 (lt_of_lt_of_le hs1 hb')

/-- `(zetaMu01, zetaMuRight)` forms a Laplace pair for `riemannZeta` on $\Omega_{0,\infty}$
across the separatrix $\mathrm{Re}\,s = 1$. -/
theorem isLaplacePair_riemannZeta_one :
    IsLaplacePair riemannZeta (fun t : ℝ ↦ (zetaMu01 t : ℂ)) (fun t : ℝ ↦ (zetaMuRight t : ℂ))
      0 1 ⊤ where
  hac := (by norm_num); hcb := EReal.coe_lt_top 1
  meromorphicOn := fun s _ ↦ meromorphicAt_riemannZeta s
  lbv_left := locallyBoundedVariationOn_zetaMu01
  lbv_right := locallyBoundedVariationOn_ofReal_monotone monotone_zetaMuRight
  norm_left := isMidpointNormalized_zetaMu01; norm_right := isMidpointNormalized_zetaMuRight
  rep_left := hasBilateralLaplaceOnStrip_riemannZeta_zero_one
  rep_right := hasBilateralLaplaceOnStrip_riemannZeta_right

/-- Residue of $(e^{s t} - 1)\zeta(s)/s$ at the separatrix pole $s = 1$ equals $e^t - 1$. -/
theorem residue_separatrix_riemannZeta_one (t : ℝ) :
    TauCeti.Contour.residue
      (fun s : ℂ ↦ (Complex.exp (s * t) - 1) * riemannZeta s / s) 1 = Complex.exp t - 1 := by
  let g : ℂ → ℂ := fun s ↦ ((Complex.exp (s * t) - 1) / s) * riemannZeta₁ s
  have hdiff : DifferentiableOn ℂ g (Metric.ball (1 : ℂ) (1 / 2)) := fun z hz ↦
    (((differentiable_id.mul_const (t : ℂ)).cexp.sub_const 1 z).div differentiableAt_id
      (fun h0 ↦ by simp [show z = 0 from h0] at hz; norm_num at hz)
      |>.mul (differentiable_riemannZeta₁ z)).differentiableWithinAt
  have hfg : (fun s : ℂ ↦ (Complex.exp (s * t) - 1) * riemannZeta s / s) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s ↦ (s - 1) ^ (-1 : ℤ) • g s := eventually_nhdsWithin_of_forall fun s hs ↦ by
    dsimp only [g]; rw [riemannZeta_eq_inv_sub_mul hs, smul_eq_mul, zpow_neg_one]; ring
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul le_rfl ((hdiff.analyticOnNhd
    Metric.isOpen_ball) 1 (Metric.mem_ball_self (by norm_num))) hfg]; simp [g]

/-- Verification of the finite-pole transition formula `cor_finitepoles_of_separatrix` at
$\mathrm{Re}\,s = 1$ (`eq:zetamu`, `eq:mul`). -/
theorem transition_riemannZeta_one (t : ℝ) :
    (zetaMuRight t : ℂ) - (zetaMu01 t : ℂ) =
      TauCeti.Contour.residue
        (fun s : ℂ ↦ (Complex.exp (s * t) - 1) * riemannZeta s / s) 1 := by
  simpa using cor_finitepoles_of_separatrix (a := 0) (c := 1) (b := 2) (by norm_num) (by norm_num)
    (isLaplacePair_shrink_right isLaplacePair_riemannZeta_one
      (EReal.coe_lt_coe_iff.2 (by norm_num : (1 : ℝ) < 2)) le_top)
    (satisfiesPLCondition_riemannZeta (by norm_num) (by norm_num) (by norm_num))
    (P := ({0} : Finset ℝ)) (fun s _ hp ↦ analyticOn_riemannZeta s fun h1 ↦
      hp 0 (Finset.mem_singleton_self 0) (by rw [h1]; simp)) t

/-! ### Loss of Polarity on $\Omega_{0,1}$ and Non-Representability on $\Omega_{a, 0}$ -/

private lemma zetaMu01_log_of_Ioo {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx1 : (n : ℝ) < x)
    (hx2 : x < n + 1) : zetaMu01 (Real.log x) = 1 / 2 - (x - n) := by
  have hx_ge : 1 ≤ x := by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  have hfl : Nat.floor x = n := (Nat.floor_eq_iff (by positivity)).2 ⟨hx1.le, hx2⟩
  rw [zetaMu01_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 (Real.log_nonneg hx_ge)),
    Real.exp_log (by positivity), hfl, ite_eq_right_iff.mpr fun h ↦ absurd h hx1.ne']

/-- `zetaMu01` is not monotone non-decreasing on $\mathbb{R}$. -/
theorem not_monotone_zetaMu01 : ¬ Monotone zetaMu01 := fun hmono ↦ by
  have h0 : zetaMu01 0 = 0 := by simp [zetaMu01_apply]
  have h1 := zetaMu01_log_of_Ioo (n := 1) le_rfl (7 / 4) (by norm_num) (by norm_num)
  linarith [hmono (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7 / 4))]

/-- `zetaMu01` is not antitone non-increasing on $\mathbb{R}$. -/
theorem not_antitone_zetaMu01 : ¬ Antitone zetaMu01 := fun hanti ↦ by
  have h1 := zetaMu01_log_of_Ioo (n := 1) le_rfl (7 / 4) (by norm_num) (by norm_num)
  have h2 := zetaMu01_log_of_Ioo (n := 2) (by decide) (9 / 4) (by norm_num) (by norm_num)
  linarith [hanti (Real.log_le_log (by norm_num) (by norm_num : (7 / 4 : ℝ) ≤ 9 / 4))]

private lemma eq_zetaMu01_of_rep {μ : ℝ → ℝ} (hLBV : LocallyBoundedVariationOn μ univ)
    (hnorm : Function.IsMidpointNormalized μ)
    (hrep : BilateralLaplace.HasBilateralLaplaceOnStrip (fun t : ℝ ↦ (μ t : ℂ)) 0 1
      riemannZeta) : μ = zetaMu01 := by
  ext t; refine Complex.ofReal_injective ?_
  have inv₀ {ν : ℝ → ℂ} (hL : LocallyBoundedVariationOn ν univ)
      (hn : Function.IsMidpointNormalized ν)
      (hF : BilateralLaplace.HasBilateralLaplaceOnStrip ν 0 1 riemannZeta) := by
    have inv (u : ℝ) := BilateralLaplace.tendsto_inversion_of_pos_of_isMidpointNormalized
      hL hn hF (c := 1 / 2) (by norm_num) (EReal.coe_pos.2 (by norm_num))
      (EReal.coe_lt_coe_iff.2 (by norm_num)) u
    simpa [hn.zero, sub_sub_sub_cancel_right] using (inv t).sub (inv 0)
  exact tendsto_nhds_unique
    (inv₀ (Complex.isometry_ofReal.lipschitzWith.comp_locallyBoundedVariationOn hLBV)
      (isMidpointNormalized_ofReal hLBV hnorm) hrep)
    (inv₀ locallyBoundedVariationOn_zetaMu01 isMidpointNormalized_zetaMu01
      hasBilateralLaplaceOnStrip_riemannZeta_zero_one)

/-- `riemannZeta` is not co-positive definite on the critical strip $\Omega_{0,1}$. -/
theorem not_isCoPositiveDefinite_riemannZeta_zero_one :
    ¬ IsCoPositiveDefinite riemannZeta 0 1 := fun hpos ↦ by
  obtain ⟨μ, hmono, hnorm, hrep⟩ := hpos.exists_monotone_normalized_rep
  exact not_monotone_zetaMu01
    (eq_zetaMu01_of_rep (hmono.monotoneOn univ).locallyBoundedVariationOn hnorm hrep ▸ hmono)

/-- `riemannZeta` is not co-negative definite on the critical strip $\Omega_{0,1}$. -/
theorem not_isCoNegativeDefinite_riemannZeta_zero_one :
    ¬ IsCoNegativeDefinite riemannZeta 0 1 := by
  rw [isCoNegativeDefinite_iff]; intro hneg
  obtain ⟨μ, hmono, hnorm, hrep⟩ := hneg.exists_monotone_normalized_rep
  let μ' : ℝ → ℝ := fun t ↦ -μ t
  have hLBV' : LocallyBoundedVariationOn μ' univ :=
    (isometry_neg : Isometry (Neg.neg : ℝ → ℝ)).lipschitzWith.comp_locallyBoundedVariationOn
      (hmono.monotoneOn univ).locallyBoundedVariationOn
  have hnorm' : Function.IsMidpointNormalized μ' :=
    (Function.isMidpointNormalized_iff _).2 ⟨by simp [μ', hnorm.zero], fun t ↦ by
      rw [show Function.rightLim μ' t = -Function.rightLim μ t from
            _root_.rightLim_eq_of_tendsto (hmono.tendsto_rightLim t).neg,
          show Function.leftLim μ' t = -Function.leftLim μ t from
            _root_.leftLim_eq_of_tendsto (hmono.tendsto_leftLim t).neg]
      dsimp only [μ']; rw [hnorm.apply_eq t]; simp only [smul_eq_mul]; ring⟩
  have hrep' : BilateralLaplace.HasBilateralLaplaceOnStrip (fun t : ℝ ↦ (μ' t : ℂ)) 0 1
      riemannZeta := (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2
    fun _ hs0 hs1 ↦ (BilateralLaplace.hasBilateralLaplace_iff _ _ _).2
      ((neg_neg (riemannZeta _) ▸ ((BilateralLaplace.hasBilateralLaplace_iff _ _ _).1
        (hrep.apply hs0 hs1)).neg).congr fun _ ↦ by
        rw [show (fun t : ℝ ↦ (μ' t : ℂ)) = -(fun t : ℝ ↦ (μ t : ℂ)) from by ext; simp [μ'],
          BilateralLaplace.riemannStieltjesCExp_neg])
  exact not_antitone_zetaMu01
    (eq_zetaMu01_of_rep hLBV' hnorm' hrep' ▸ fun _ _ hxy ↦ neg_le_neg (hmono hxy))

/-- `riemannZeta` is not polar on $\Omega_{0,1}$ (`ex_zeta_function`, L638). -/
theorem not_isPolar_riemannZeta_zero_one : ¬ IsPolar riemannZeta 0 1 := by
  rw [isPolar_iff]
  exact not_or.2 ⟨not_isCoPositiveDefinite_riemannZeta_zero_one,
    not_isCoNegativeDefinite_riemannZeta_zero_one⟩

/-- `zetaMu01` fails to converge bilaterally at any point with $\mathrm{Re}\,s \le 0$. -/
theorem not_hasBilateralLaplace_zetaMu01_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) {L : ℂ} :
    ¬ BilateralLaplace.HasBilateralLaplace (fun t : ℝ ↦ (zetaMu01 t : ℂ)) s L := by
  intro hL
  obtain ⟨Lp, _, htop, _, _⟩ := hL.exists_tendsto_atTop_atBot locallyBoundedVariationOn_zetaMu01
  obtain ⟨B₀, hB₀⟩ := (htop.eventually (Metric.ball_mem_nhds Lp
    (by norm_num : (0 : ℝ) < 1 / 4))).exists_forall_of_atTop
  let k : ℕ := Nat.ceil (Real.exp (max B₀ 0 + 1)) + 1; let t₀ : ℝ := Real.log (k + 1 : ℝ)
  let RS := BilateralLaplace.riemannStieltjesCExp (fun t : ℝ ↦ (zetaMu01 t : ℂ)) s
  have hkB : B₀ + 1 ≤ t₀ := (Real.le_log_iff_exp_le (by positivity)).2 <|
    (Real.exp_le_exp.2 (by linarith [le_max_left B₀ 0] : B₀ + 1 ≤ max B₀ 0 + 1)).trans
      ((Nat.le_ceil _).trans (by push_cast [k]; linarith))
  have hdiff : ∀ δ ∈ Ioo (0 : ℝ) 1, ‖RS (t₀ - δ) (t₀ + δ)‖ < 1 / 2 := fun δ hδ ↦ by
    rw [show RS (t₀ - δ) (t₀ + δ) = (RS 0 (t₀ + δ) - Lp) - (RS 0 (t₀ - δ) - Lp) by
      dsimp only [RS]; rw [← BilateralLaplace.riemannStieltjesCExp_add (s := s)
        (locallyBoundedVariationOn_zetaMu01.intervalIntegrable 0 (t₀ - δ))
        (locallyBoundedVariationOn_zetaMu01.intervalIntegrable (t₀ - δ) (t₀ + δ))]; ring]
    exact (norm_sub_le _ _).trans_lt (by
      linarith [(dist_eq_norm _ _).symm.trans_lt (hB₀ (t₀ + δ) (by linarith [hkB, hδ.1])),
        (dist_eq_norm _ _).symm.trans_lt (hB₀ (t₀ - δ) (by linarith [hkB, hδ.2]))])
  have hdiff_lim : Tendsto (fun δ : ℝ ↦
      Complex.exp (-s * ((t₀ + δ : ℝ) : ℂ)) * (zetaMu01 (t₀ + δ) : ℂ) -
        Complex.exp (-s * ((t₀ - δ : ℝ) : ℂ)) * (zetaMu01 (t₀ - δ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-s * t₀))) := by
    let g : ℝ → ℂ := fun δ ↦ Complex.exp (-s * ((t₀ + δ : ℝ) : ℂ)) * (((k : ℂ) + 1 / 2) -
      ((Real.exp (t₀ + δ) - 1 : ℝ) : ℂ)) - Complex.exp (-s * ((t₀ - δ : ℝ) : ℂ)) *
      (((k : ℂ) - 1 / 2) - ((Real.exp (t₀ - δ) - 1 : ℝ) : ℂ))
    refine ((show g 0 = Complex.exp (-s * t₀) by simp only [g, add_zero, sub_zero]; ring) ▸
      (by fun_prop : Continuous g).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Real.log_lt_log (by positivity)
        (by push_cast; linarith : (k : ℝ) + 1 < ((k + 1) + 1 : ℕ)))),
      Ioo_mem_nhdsGT (sub_pos.2 (Real.log_lt_log (Nat.cast_pos.2 (by omega))
        (by linarith : (k : ℝ) < k + 1)))] with δ hδ1 hδ2
    rw [congrFun zetaMu01_eq_sub_complex _, congrFun zetaMu01_eq_sub_complex _, Pi.sub_apply,
      Pi.sub_apply, zetaMuRight_eq_on_Ioo (n := k + 1) (by omega)
        ⟨by simpa [t₀] using lt_add_of_pos_right t₀ hδ1.1, by linarith [hδ1.2]⟩,
      zetaMuRight_eq_on_Ioo (n := k) (by omega)
        ⟨by linarith [hδ2.2], by simpa [t₀] using sub_lt_self t₀ hδ2.1⟩]
    dsimp only [g]; push_cast; ring
  have hint0 : Tendsto (fun δ : ℝ ↦ ∫ t in (t₀ - δ)..(t₀ + δ),
      Complex.exp (-s * t) * (zetaMu01 t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let C : ℝ := Real.exp (-s.re * (t₀ + 1)) * (1 / 2)
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero'
      (g := fun δ : ℝ ↦ C * (2 * δ)) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀ - δ)
            (b := t₀ + δ) (f := fun t : ℝ ↦ Complex.exp (-s * t) * (zetaMu01 t : ℂ))
            (C := C) fun t ht ↦ by
              rw [uIoc_of_le (by linarith [hδ.1])] at ht; rw [norm_mul, norm_cexp_neg_mul]
              exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                (ht.2.trans (by linarith [hδ.2])) (neg_nonneg.2 hs)))
                (norm_zetaMu01_le t) (norm_nonneg _) (Real.exp_pos _).le
          rwa [show (t₀ + δ) - (t₀ - δ) = 2 * δ by ring, abs_of_pos (by linarith [hδ.1])] at hle)
      (by simpa using ((by fun_prop : Continuous fun δ : ℝ ↦ C * (2 * δ)).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hjump : Tendsto (fun δ : ℝ ↦ RS (t₀ - δ) (t₀ + δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (-s * t₀))) := by
    simpa [RS, BilateralLaplace.riemannStieltjesCExp_apply] using
      hdiff_lim.add (hint0.const_mul s)
  have hle_half : Real.exp (-s.re * t₀) ≤ 1 / 2 := norm_cexp_neg_mul s t₀ ▸ le_of_tendsto
    hjump.norm (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun δ hδ ↦ (hdiff δ hδ).le)
  linarith [Real.one_le_exp
    (mul_nonneg (neg_nonneg.2 hs) (Real.log_nonneg (by linarith) : 0 ≤ t₀))]

/-- `riemannZeta` admits no Laplace pair extending `zetaMu01` to any left strip $\Omega_{a, 0}$
($a < 0$). -/
theorem not_exists_isLaplacePair_riemannZeta_zero {a : ℝ} (ha : a < 0) :
    ¬ ∃ μ_l : ℝ → ℂ, IsLaplacePair riemannZeta μ_l (fun t : ℝ ↦ (zetaMu01 t : ℂ))
      (a : EReal) 0 1 := by
  rintro ⟨μ_l, hLP⟩
  have heq := eq_of_isLaplacePair_of_differentiableOn ha (by norm_num : (0 : ℝ) < 1 / 2)
    (isLaplacePair_shrink_right hLP (EReal.coe_lt_coe_iff.2 (by norm_num : (0 : ℝ) < 1 / 2))
      (EReal.coe_le_coe_iff.2 (by norm_num)))
    (satisfiesPLCondition_riemannZeta (by linarith) (by linarith) (by norm_num)) fun s hs ↦
      (differentiableAt_riemannZeta fun h1 ↦ by
        linarith [EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs).2,
          show s.re = 1 by simp [h1]]).differentiableWithinAt
  exact not_hasBilateralLaplace_zetaMu01_of_re_nonpos (by simp; linarith) (heq ▸
    hLP.rep_left.apply (EReal.coe_lt_coe_iff.2 (by simp; linarith : ((a / 2 : ℝ) : ℂ).re > a))
      (EReal.coe_lt_coe_iff.2 (by simp; linarith : ((a / 2 : ℝ) : ℂ).re < 0)))

/-! ### Simple Pole at $s = 0$ and $\Omega_{-1,0}$ Representation of $\zeta(s)/s$ -/

private lemma riemannZeta_div_id_eventuallyEq_zpow_smul :
    (fun s : ℂ ↦ riemannZeta s / s) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s ↦ (s - 0) ^ (-1 : ℤ) • riemannZeta s :=
  eventually_nhdsWithin_of_forall fun _ _ ↦ by
    dsimp only; rw [sub_zero, zpow_neg_one, smul_eq_mul, div_eq_inv_mul]

/-- $\zeta(s)/s$ has a simple pole at $s = 0$. -/
theorem isPoleOfOrderAt_riemannZeta_div_id_zero :
    Complex.IsPoleOfOrderAt (fun s : ℂ ↦ riemannZeta s / s) 0 1 :=
  isPoleOfOrderAt_of_zpow_smul (analyticOn_riemannZeta 0 (by norm_num))
    (by simp [riemannZeta_zero]) riemannZeta_div_id_eventuallyEq_zpow_smul

/-- The residue of $\zeta(s)/s$ at $s = 0$ equals $\zeta(0) = -1/2$. -/
theorem residue_riemannZeta_div_id_zero :
    TauCeti.Contour.residue (fun s : ℂ ↦ riemannZeta s / s) 0 = -(1 / 2 : ℂ) := by
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul le_rfl
    (analyticOn_riemannZeta 0 (by norm_num)) riemannZeta_div_id_eventuallyEq_zpow_smul]
  simp [riemannZeta_zero]; ring

private noncomputable def sawtoothPrim (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u - (Nat.floor u : ℝ)) * (1 - (u - (Nat.floor u : ℝ)))

private lemma sawtoothPrim_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ sawtoothPrim u :=
  mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (Nat.floor_le hu)))
    (by linarith [Nat.lt_floor_add_one u])

private lemma sawtoothPrim_le (u : ℝ) : sawtoothPrim u ≤ 1 / 8 := by
  have := sq_nonneg ((u - (Nat.floor u : ℝ)) - 1 / 2); dsimp only [sawtoothPrim]; linarith

private lemma intervalIntegrable_cexp_mul_zetaFnNeg10 (s : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-s * t) * zetaFnNeg10 t) volume a b :=
  ((locallyIntegrable_cexp_mul locallyIntegrable_zetaFnNeg10 s).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

private lemma continuousOn_sawtoothPrim : ContinuousOn sawtoothPrim (Ici (0 : ℝ)) := fun x hx ↦ by
  have hx0 : 0 ≤ x := mem_Ici.1 hx; let k := Nat.floor x
  by_cases heq : x = (k : ℝ)
  · refine Metric.continuousWithinAt_iff.2 fun ε hε ↦
      ⟨min (1 / 2) ε, by positivity, fun y hy hxy ↦ ?_⟩
    have hy0 : 0 ≤ y := mem_Ici.1 hy; rw [Real.dist_eq, heq] at hxy ⊢
    rw [show sawtoothPrim (k : ℝ) = 0 by simp [sawtoothPrim], sub_zero,
      abs_of_nonneg (sawtoothPrim_nonneg hy0)]
    have h1 := hxy.trans_le (min_le_left _ _); have h2 := hxy.trans_le (min_le_right _ _)
    rcases le_or_gt (k : ℝ) y with hky | hyk <;> dsimp only [sawtoothPrim]
    · rw [(Nat.floor_eq_iff hy0).2 ⟨hky, by linarith [(abs_lt.1 h1).2]⟩]
      nlinarith [sub_nonneg.2 hky, abs_of_nonneg (sub_nonneg.2 hky)]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by simp [h0] at hyk; linarith
      have hs : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [(Nat.floor_eq_iff hy0).2
        ⟨by rw [hs]; linarith [(abs_lt.1 h1).1], by rw [hs]; linarith⟩, hs]
      nlinarith [sub_nonneg.2 hyk.le, abs_of_neg (sub_neg.2 hyk)]
  · exact ((by fun_prop : ContinuousAt (fun u ↦ (1 / 2 : ℝ) * (u - (k : ℝ)) *
      (1 - (u - (k : ℝ)))) x).congr (Filter.EventuallyEq.symm (by
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne (Nat.floor_le hx0) (Ne.symm heq))
        (Nat.lt_floor_add_one x)] with y hy
      dsimp only [sawtoothPrim]
      rw [(Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hy.1.le)).2 ⟨hy.1.le, hy.2⟩])
      )).continuousWithinAt

private lemma hasDerivWithinAt_sawtoothPrim (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun u : ℝ ↦ (sawtoothPrim u : ℂ))
      (((1 / 2 - (x - (Nat.floor x : ℝ)) : ℝ) : ℂ)) (Ioi x) x := by
  let k := Nat.floor x
  have hg : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u - k) * (1 - (u - k)))
      (1 / 2 - (x - k)) x :=
    ((((hasDerivAt_id x).sub_const (k : ℝ)).const_mul (1 / 2 : ℝ)).mul
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).sub_const (k : ℝ)))).congr_deriv
      (by dsimp only [Pi.sub_apply, id_eq]; ring)
  refine hg.ofReal_comp.hasDerivWithinAt.congr_of_eventuallyEq ?_ rfl
  filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one x)] with u hu
  dsimp only [sawtoothPrim]
  rw [(Nat.floor_eq_iff (hx.trans hu.1.le)).2 ⟨(Nat.floor_le hx).trans hu.1.le, hu.2⟩]

private lemma intervalIntegral_sawtoothNeg_ibp {s : ℂ} (hs : -1 < s.re) {X : ℝ} (hX : 1 ≤ X) :
    ∫ u in (1 : ℝ)..X, ((1 / 2 - (u - (Nat.floor u : ℝ)) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) =
      (sawtoothPrim X : ℂ) * (X : ℂ) ^ (-(s + 1)) +
        (s + 1) * ∫ u in (1 : ℝ)..X, (sawtoothPrim u : ℂ) * (u : ℂ) ^ (-(s + 2)) := by
  have hs_ne : -(s + 1) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hc (w : ℂ) : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ w) (uIcc 1 X) := uIcc_of_le hX ▸
    fun x hx ↦ (Complex.continuousAt_ofReal_cpow_const x w
      (Or.inr (zero_lt_one.trans_le hx.1).ne')).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (uIcc_of_le hX ▸ Complex.continuous_ofReal.comp_continuousOn (continuousOn_sawtoothPrim.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 zero_le_one)))) (hc (-(s + 1)))
    (fun x hx ↦ hasDerivWithinAt_sawtoothPrim x (by linarith [min_eq_left hX ▸ hx.1]))
    (fun x hx ↦ (show -(s + 1) - 1 = -(s + 2) by ring) ▸ (hasDerivAt_ofReal_cpow_const
      (by linarith [min_eq_left hX ▸ hx.1] : x ≠ 0) hs_ne).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hX).2 <| IntegrableOn.of_bound
      isCompact_Icc.measure_lt_top (Complex.continuous_ofReal.measurable.comp
        (measurable_const.sub measurable_fract)).aestronglyMeasurable
      1 (ae_restrict_mem measurableSet_Icc |>.mono fun x hx ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Nat.lt_floor_add_one x],
          by linarith [Nat.floor_le (zero_le_one.trans hx.1)]⟩))
    (ContinuousOn.intervalIntegrable (continuousOn_const.mul (hc (-(s + 2)))))
  simp only [Pi.mul_apply] at hibp
  rw [show (sawtoothPrim 1 : ℂ) = 0 by simp [sawtoothPrim, Nat.floor_one], zero_mul, sub_zero,
    show (fun u : ℝ ↦ (sawtoothPrim u : ℂ) * (-(s + 1) * (u : ℂ) ^ (-(s + 2)))) =
      fun u ↦ -(s + 1) * ((sawtoothPrim u : ℂ) * (u : ℂ) ^ (-(s + 2))) from by ext; ring,
    intervalIntegral.integral_const_mul] at hibp
  linear_combination hibp

private noncomputable def sawtoothPrimTail (u : ℝ) : ℂ :=
  if 1 ≤ u then (sawtoothPrim u : ℂ) else 0

private lemma measurable_sawtoothPrim : Measurable (fun u : ℝ ↦ (sawtoothPrim u : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp
    ((measurable_const.mul measurable_fract).mul (measurable_const.sub measurable_fract))

private lemma integrableOn_sawtoothPrim_Ioi {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (sawtoothPrim u : ℂ) * (u : ℂ) ^ (-(s + 2))) (Ioi (1 : ℝ)) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 2)) (by linarith) zero_lt_one).mono'
    (measurable_sawtoothPrim.aestronglyMeasurable.mul
      (aestronglyMeasurable_cpow_Ioi (-(s + 2)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := zero_lt_one.trans hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sawtoothPrim_nonneg hu0.le),
    Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, Complex.add_re, Complex.re_ofNat]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _)
    ((sawtoothPrim_le u).trans (by norm_num))

private noncomputable def sawtoothPrimMellin (s : ℂ) : ℂ :=
  (s + 1) * mellin sawtoothPrimTail (-(s + 1))

private lemma sawtoothPrimMellin_eq (s : ℂ) :
    sawtoothPrimMellin s =
      (s + 1) * ∫ u in Ioi (1 : ℝ), (sawtoothPrim u : ℂ) * (u : ℂ) ^ (-(s + 2)) := by
  rw [sawtoothPrimMellin, mellin, setIntegral_congr_fun measurableSet_Ioi
    (g := (Ici (1 : ℝ)).indicator fun u : ℝ ↦ (sawtoothPrim u : ℂ) * (u : ℂ) ^ (-(s + 2)))
    (fun u _ ↦ by
      by_cases h : (1 : ℝ) ≤ u
      · simp only [sawtoothPrimTail, h, ↓reduceIte, smul_eq_mul, Set.indicator_of_mem,
          Set.mem_Ici]
        rw [mul_comm]; congr 2; ring
      · simp [sawtoothPrimTail, h]),
    setIntegral_indicator measurableSet_Ici, inter_eq_right.2 (Ici_subset_Ioi.2 zero_lt_one),
    integral_Ici_eq_integral_Ioi]

private lemma norm_sawtoothPrimTail_le (u : ℝ) : ‖sawtoothPrimTail u‖ ≤ 1 / 8 := by
  simp only [sawtoothPrimTail]; split_ifs with hu1
  · rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sawtoothPrim_nonneg (zero_le_one.trans hu1))]; exact sawtoothPrim_le u
  · norm_num

private lemma differentiableOn_sawtoothPrimMellin :
    DifferentiableOn ℂ sawtoothPrimMellin {s : ℂ | -1 < s.re} := fun s (hs : -1 < s.re) ↦ by
  have hloc : LocallyIntegrableOn sawtoothPrimTail (Ioi 0) := (locallyIntegrable_iff.2 fun _ hK ↦
    IntegrableOn.of_bound hK.measure_lt_top (measurable_sawtoothPrim.ite measurableSet_Ici
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun u ↦
        (norm_sawtoothPrimTail_le u).trans (by norm_num))).locallyIntegrableOn _
  exact ((differentiableAt_id.add_const 1).mul ((mellin_differentiableAt_of_isBigO_rpow (a := 0)
    (b := -s.re - 2) hloc (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun u ↦ by
      rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
      exact (norm_sawtoothPrimTail_le u).trans (by norm_num))) (by simp; linarith)
    (Asymptotics.IsBigO.of_bound 0 <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      simp [sawtoothPrimTail, not_le.2 hu.2])
    (by simp; linarith)).comp s (differentiableAt_id.add_const 1).neg)).differentiableWithinAt

private lemma tendsto_integral_zero_B_zetaFnNeg10 {s : ℂ} (hs : -1 < s.re) :
    Tendsto (fun B : ℝ ↦ ∫ t in (0 : ℝ)..B, Complex.exp (-s * t) * zetaFnNeg10 t)
      atTop (𝓝 (sawtoothPrimMellin s)) := by
  have hbd0 : Tendsto (fun B : ℝ ↦ (sawtoothPrim (Real.exp B) : ℂ) *
      (Real.exp B : ℂ) ^ (-(s + 1))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun B : ℝ ↦ (1 / 8 : ℝ) * (Real.exp B) ^ (-(s.re + 1))) (fun B ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sawtoothPrim_nonneg (Real.exp_pos B).le),
          Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos B), Complex.neg_re, Complex.add_re,
          Complex.one_re]
        exact mul_le_mul_of_nonneg_right (sawtoothPrim_le _)
          (Real.rpow_nonneg (Real.exp_pos B).le _))
      (by simpa [neg_add] using ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1)).comp
        Real.tendsto_exp_atTop).const_mul (1 / 8 : ℝ))
  have hcomb := hbd0.add ((intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_sawtoothPrim_Ioi hs) Real.tendsto_exp_atTop).const_mul (s + 1))
  rw [zero_add, ← sawtoothPrimMellin_eq] at hcomb
  refine hcomb.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun B hB ↦ ?_)
  rw [← intervalIntegral_sawtoothNeg_ibp hs (Real.one_le_exp hB),
    ← intervalIntegral_cexp_mul_comp_exp]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le hB] at ht; rw [zetaFnNeg10_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]

private lemma sawtoothPrimMellin_eq_on_zero_one {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    sawtoothPrimMellin s = riemannZeta s / s + 1 / (2 * s) - 1 / (s - 1) := by
  have hint_h := (integrableOn_exp_mul_complex_Ioi (a := -s)
    (by simpa using neg_lt_zero.2 hs0) 0).mul_const (1 / 2 : ℂ)
  have hint_01 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * zetaFn01 t) (Ioi 0) :=
    (integrable_cexp_mul_zetaFn01 hs0 hs1).integrableOn
  have h_half : ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (1 / 2 : ℂ) = 1 / (2 * s) := by
    rw [integral_mul_const, show ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) = s⁻¹ by
      simpa [mul_comm (-s), neg_neg] using integral_exp_mul_complex_Ioi (a := -s)
        (by simpa using neg_lt_zero.2 hs0) 0]
    field_simp [show s ≠ 0 from fun h ↦ by simp [h] at hs0]
  have h_01 : ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * zetaFn01 t =
      riemannZeta s / s - 1 / (s - 1) := by
    have h1 := integral_cexp_mul_zetaFn01 hs0 hs1
    rw [integral_split_zero (integrable_cexp_mul_zetaFn01 hs0 hs1),
      integral_Iic_cexp_mul_zetaFn01 hs1] at h1; linear_combination h1
  have h_sum : Tendsto (fun B : ℝ ↦ ∫ t in (0 : ℝ)..B, Complex.exp (-s * t) * zetaFnNeg10 t)
      atTop (𝓝 ((riemannZeta s / s - 1 / (s - 1)) + 1 / (2 * s))) := by
    refine (h_01 ▸ h_half ▸ (intervalIntegral_tendsto_integral_Ioi 0 hint_01 tendsto_id).add
      (intervalIntegral_tendsto_integral_Ioi 0 hint_h tendsto_id)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun B hB ↦ ?_)
    have hiI {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) : IntervalIntegrable g volume 0 B :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).2 (hg.mono_set Ioc_subset_Ioi_self)
    dsimp only [id_eq]; rw [← intervalIntegral.integral_add (hiI hint_01) (hiI hint_h)]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [← zetaFn01_add_half t]; ring
  linear_combination
    tendsto_nhds_unique (tendsto_integral_zero_B_zetaFnNeg10 (by linarith)) h_sum

private lemma sawtoothPrimMellin_eq_on_neg_one_zero {s : ℂ} (hs0 : -1 < s.re) (hs1 : s.re < 0) :
    sawtoothPrimMellin s = riemannZeta s / s + 1 / (2 * s) - 1 / (s - 1) := by
  let K : ℂ → ℂ := fun z ↦ riemannZeta z / z + 1 / (2 * z) - 1 / (z - 1)
  have hK : DifferentiableOn ℂ K ({0, 1} : Set ℂ)ᶜ := fun w hw ↦ by
    have h0 : w ≠ 0 := fun h ↦ hw (by simp [h]); have h1 : w ≠ 1 := fun h ↦ hw (by simp [h])
    exact (((differentiableAt_riemannZeta h1).div differentiableAt_id h0).add
      ((differentiableAt_const _).div (differentiableAt_id.const_mul 2)
        (mul_ne_zero two_ne_zero h0))).sub ((differentiableAt_const _).div
      (differentiableAt_id.sub_const 1) (sub_ne_zero.2 h1)) |>.differentiableWithinAt
  have hExt {S : Set ℂ} (hSo : IsOpen S) (hSc : Convex ℝ S)
      (hS : ∀ z ∈ S, -1 < z.re ∧ z ≠ 0 ∧ z ≠ 1) {z₀ : ℂ} (hz₀ : z₀ ∈ S)
      (hev : sawtoothPrimMellin =ᶠ[𝓝 z₀] K) : EqOn sawtoothPrimMellin K S :=
    ((differentiableOn_sawtoothPrimMellin.mono fun z hz ↦ (hS z hz).1).analyticOnNhd
      hSo).eqOn_of_preconnected_of_eventuallyEq (fun z hz ↦ (hK.analyticOnNhd
        ({0, 1} : Set ℂ).toFinite.isClosed.isOpen_compl) z
        (by simp [(hS z hz).2.1, (hS z hz).2.2])) hSc.isPreconnected hz₀ hev
  have hUp : IsOpen {z : ℂ | -1 < z.re ∧ 0 < z.im} := (isOpen_lt continuous_const
    Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hStrip (a b : ℝ) : IsOpen {z : ℂ | a < z.re ∧ z.re < b} := (isOpen_lt continuous_const
    Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hEq_Up : EqOn sawtoothPrimMellin K {z : ℂ | -1 < z.re ∧ 0 < z.im} := hExt hUp
    ((convex_halfSpace_gt Complex.reCLM.isLinear (-1 : ℝ)).inter
      (convex_halfSpace_gt Complex.imCLM.isLinear (0 : ℝ)))
    (fun z hz ↦ ⟨hz.1, fun h ↦ by simp [h] at hz, fun h ↦ by simp [h] at hz⟩)
    (by simp; norm_num : ((1 / 2 : ℂ) + Complex.I) ∈ _) (Filter.Eventually.mono
      ((hStrip 0 1).mem_nhds (by simp; norm_num))
      fun _ hz ↦ sawtoothPrimMellin_eq_on_zero_one hz.1 hz.2)
  exact hExt (hStrip (-1) 0) ((convex_halfSpace_gt Complex.reCLM.isLinear (-1 : ℝ)).inter
      (convex_halfSpace_lt Complex.reCLM.isLinear (0 : ℝ)))
    (fun z hz ↦ ⟨hz.1, fun h ↦ by simp [h] at hz, fun h ↦ by rw [h] at hz; simp at hz; linarith⟩)
    (by simp; norm_num : (-(1 / 2 : ℂ) + Complex.I) ∈ _)
    (Filter.Eventually.mono (hUp.mem_nhds (by simp; norm_num)) fun _ hz ↦ hEq_Up hz) ⟨hs0, hs1⟩

/-- Bilateral Laplace representation of $\zeta(s)/s$ on $\Omega_{-1,0}$ via `zetaFnNeg10`
(`eq:zetasobresmenosum`). -/
theorem hasBilateralLaplace_zetaFnNeg10_neg_one_zero {s : ℂ} (hs0 : -1 < s.re) (hs1 : s.re < 0) :
    BilateralLaplace.HasBilateralLaplace (absContPrimitive zetaFnNeg10) s
      (riemannZeta s / s) := by
  rw [hasBilateralLaplace_absContPrimitive_iff locallyIntegrable_zetaFnNeg10]
  have hint_h := (integrableOn_exp_mul_complex_Iic (a := -s)
    (by simpa using neg_pos.2 hs1) 0).mul_const (1 / 2 : ℂ)
  have hint_01 := integrableOn_Iic_cexp_mul_zetaFn01 (by linarith : s.re < 1)
  have heq : EqOn (fun t : ℝ ↦ Complex.exp (-s * t) * zetaFnNeg10 t)
      (fun t : ℝ ↦ Complex.exp (-s * t) * zetaFn01 t + Complex.exp (-s * t) * (1 / 2 : ℂ))
      (Iic 0) := fun t _ ↦ by dsimp only; rw [← zetaFn01_add_half t]; ring
  have hIic : ∫ t in Iic (0 : ℝ), Complex.exp (-s * t) * zetaFnNeg10 t =
      -(1 / (2 * s)) + 1 / (s - 1) := by
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_add hint_01 hint_h,
      integral_Iic_cexp_mul_zetaFn01 (by linarith), integral_mul_const,
      integral_Iic_cexp_neg_mul hs1]
    field_simp [show s ≠ 0 from fun h ↦ by simp [h] at hs1]; ring
  have hcomb := ((hIic ▸ intervalIntegral_tendsto_integral_Iic 0 ((hint_01.add hint_h).congr_fun
      (fun t ht ↦ (heq ht).symm) measurableSet_Iic) tendsto_id).comp tendsto_fst).add
    (((sawtoothPrimMellin_eq_on_neg_one_zero hs0 hs1) ▸
      tendsto_integral_zero_B_zetaFnNeg10 hs0).comp tendsto_snd)
  rw [show -(1 / (2 * s)) + 1 / (s - 1) + (riemannZeta s / s + 1 / (2 * s) - 1 / (s - 1)) =
      riemannZeta s / s by ring] at hcomb
  exact hcomb.congr fun p ↦ intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cexp_mul_zetaFnNeg10 s p.1 0)
    (intervalIntegrable_cexp_mul_zetaFnNeg10 s 0 p.2)

/-- `(zetaFnNeg10, zetaFn01)` forms an absolutely continuous Laplace pair for $\zeta(s)/s$ on
$\Omega_{-1, 1}$ across the separatrix $\mathrm{Re}\,s = 0$ (`eq:zetasobres01`,
`eq:zetasobresmenosum`). -/
theorem isAbsContLaplacePair_riemannZeta_div_id :
    IsAbsContLaplacePair (fun s : ℂ ↦ riemannZeta s / s) zetaFnNeg10 zetaFn01 (-1) 0 1 where
  hac := (by norm_num); hcb := (by norm_num)
  meromorphicOn := fun s _ ↦ (meromorphicAt_riemannZeta s).div (MeromorphicAt.id s)
  locInt_left := locallyIntegrable_zetaFnNeg10; locInt_right := locallyIntegrable_zetaFn01
  rep_left := fun _ hs ↦ let ⟨h1, h2⟩ := (mem_verticalStrip_iff _ _ _).1 hs
    (hasBilateralLaplace_absContPrimitive_iff locallyIntegrable_zetaFnNeg10 _ _).1
      (hasBilateralLaplace_zetaFnNeg10_neg_one_zero (EReal.coe_lt_coe_iff.1 h1)
        (EReal.coe_lt_coe_iff.1 h2))
  rep_right := fun _ hs ↦ let ⟨h1, h2⟩ := (mem_verticalStrip_iff _ _ _).1 hs
    (hasBilateralLaplace_absContPrimitive_iff locallyIntegrable_zetaFn01 _ _).1
      (hasBilateralLaplace_zetaFn01_zero_one (EReal.coe_lt_coe_iff.1 h1)
        (EReal.coe_lt_coe_iff.1 h2))

/-- The bilateral Laplace integral of `zetaFnNeg10` diverges whenever $\mathrm{Re}\,s \le -1$. -/
theorem not_hasBilateralLaplace_zetaFnNeg10_of_re_le_neg_one {s : ℂ} (hs : s.re ≤ -1) {L : ℂ} :
    ¬ BilateralLaplace.HasBilateralLaplace (absContPrimitive zetaFnNeg10) s L := by
  rw [hasBilateralLaplace_absContPrimitive_iff locallyIntegrable_zetaFnNeg10]; intro hL
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    Filter.mem_prod_iff.1 ((Metric.tendsto_nhds.1 hL) (1 / 100) (by norm_num))
  obtain ⟨A₀, hA₀⟩ := Filter.mem_atBot_sets.1 hU; obtain ⟨B₀, hB₀⟩ := Filter.mem_atTop_sets.1 hV
  let N : ℕ := Nat.ceil (max (Real.exp B₀) |s.im|) + 4
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hceil : max (Real.exp B₀) |s.im| ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 4)
  let B₁ : ℝ := Real.log (N : ℝ); let B₂ : ℝ := Real.log ((N : ℝ) + 1 / 4)
  have hB₀B₁ : B₀ ≤ B₁ := (Real.le_log_iff_exp_le hN_pos).2 ((le_max_left _ _).trans hceil)
  have hB₁₂ : B₁ ≤ B₂ := Real.log_le_log hN_pos (by linarith)
  have hlt_50 : ‖∫ t in B₁..B₂, Complex.exp (-s * t) * zetaFnNeg10 t‖ < 1 / 50 := by
    have hd {B : ℝ} (hB : B₀ ≤ B) :=
      (dist_eq_norm _ _).symm.trans_lt (hUV (Set.mk_mem_prod (hA₀ A₀ le_rfl) (hB₀ B hB)))
    rw [show ∫ t in B₁..B₂, Complex.exp (-s * t) * zetaFnNeg10 t =
        ((∫ t in A₀..B₂, Complex.exp (-s * t) * zetaFnNeg10 t) - L) -
          ((∫ t in A₀..B₁, Complex.exp (-s * t) * zetaFnNeg10 t) - L) by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_cexp_mul_zetaFnNeg10 s A₀ B₁)
          (intervalIntegrable_cexp_mul_zetaFnNeg10 s B₁ B₂)]; ring]
    exact (norm_sub_le _ _).trans_lt (by linarith [hd hB₀B₁, hd (hB₀B₁.trans hB₁₂)])
  have hB₂₁_eq : B₂ - B₁ = Real.log (((N : ℝ) + 1 / 4) / N) :=
    (Real.log_div (by positivity : (0 : ℝ) < (N : ℝ) + 1 / 4).ne' hN_pos.ne').symm
  have hB₂₁_ge : 1 / (5 * (N : ℝ)) ≤ B₂ - B₁ := hB₂₁_eq ▸
    (show 1 / (5 * (N : ℝ)) ≤ 1 - (((N : ℝ) + 1 / 4) / N)⁻¹ by
      rw [inv_div, one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (4 : ℝ) ≤ N from by exact_mod_cast (by omega : 4 ≤ N)]).trans
      (Real.one_sub_inv_le_log_of_pos (by positivity))
  have hB₂₁_le : B₂ - B₁ ≤ 1 / (4 * (N : ℝ)) := (hB₂₁_eq ▸ Real.log_le_sub_one_of_pos
    (by positivity)).trans_eq (by field_simp [hN_pos.ne']; ring)
  let θ₀ : ℂ := Complex.exp (((s.im * B₁ : ℝ) : ℂ) * Complex.I)
  have hpt : ∀ t ∈ Icc B₁ B₂,
      (N : ℝ) / 8 ≤ (θ₀ * (Complex.exp (-s * t) * zetaFnNeg10 t)).re := fun t ht ↦ by
    have hfl : Nat.floor (Real.exp t) = N := (Nat.floor_eq_iff (Real.exp_pos t).le).2
      ⟨(Real.exp_log hN_pos).symm.trans_le (Real.exp_le_exp.2 ht.1),
        by linarith [(Real.exp_le_exp.2 ht.2).trans_eq (Real.exp_log (by positivity))]⟩
    have ht0 : 0 ≤ t := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).le.trans ht.1
    rw [zetaFnNeg10_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht0 h, hfl, ← mul_assoc,
      Complex.re_mul_ofReal, show (θ₀ * Complex.exp (-s * t)).re =
        Real.exp (-s.re * t) * Real.cos (s.im * (t - B₁)) by
        dsimp only [θ₀]; rw [← Complex.exp_add, Complex.exp_re,
          show (((s.im * B₁ : ℝ) : ℂ) * Complex.I + -s * t).re = -s.re * t by simp,
          show (((s.im * B₁ : ℝ) : ℂ) * Complex.I + -s * t).im = -(s.im * (t - B₁)) by simp; ring,
          Real.cos_neg]]
    have h1 : |s.im| * (t - B₁) ≤ 1 / 4 := (mul_le_mul ((le_max_right _ _).trans hceil)
      (by linarith [ht.2] : t - B₁ ≤ 1 / (4 * (N : ℝ))) (sub_nonneg.2 ht.1) hN_pos.le).trans_eq
      (by field_simp [hN_pos.ne'])
    have habs : |s.im * (t - B₁)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [Real.pi_gt_three]
    have hcos : 1 / 2 ≤ Real.cos (s.im * (t - B₁)) := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
    have hexp_ge : (N : ℝ) ≤ Real.exp (-s.re * t) :=
      (Real.exp_log hN_pos).symm.trans_le (Real.exp_le_exp.2 (by nlinarith [hs, ht.1, ht0]))
    nlinarith [mul_le_mul hexp_ge hcos (by norm_num) (Real.exp_pos _).le,
      (Real.exp_le_exp.2 ht.2).trans_eq (Real.exp_log (by positivity : (0 : ℝ) < N + 1 / 4)),
      hN_pos]
  have hint_rot := (intervalIntegrable_cexp_mul_zetaFnNeg10 s B₁ B₂).const_mul θ₀
  have hmono := intervalIntegral.integral_mono_on hB₁₂ intervalIntegrable_const
    ⟨Complex.reCLM.integrable_comp hint_rot.1, Complex.reCLM.integrable_comp hint_rot.2⟩ hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    ← (Complex.reCLM.intervalIntegral_comp_comm hint_rot).symm, Complex.reCLM_apply,
    intervalIntegral.integral_const_mul] at hmono
  linarith [((show (1 / 40 : ℝ) ≤ (B₂ - B₁) * ((N : ℝ) / 8) by
    rw [show (1 / 40 : ℝ) = (1 / (5 * (N : ℝ))) * ((N : ℝ) / 8) by field_simp [hN_pos.ne']; ring]
    gcongr).trans hmono).trans
    ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))]

/-- $\zeta(s)/s$ admits no Laplace pair extending `absContPrimitive zetaFnNeg10` to any left
strip $\Omega_{a, -1}$ ($a < -1$). -/
theorem not_exists_isLaplacePair_riemannZeta_div_id_neg_one {a : ℝ} (ha : a < -1) :
    ¬ ∃ μ_l : ℝ → ℂ, IsLaplacePair (fun s : ℂ ↦ riemannZeta s / s) μ_l
      (absContPrimitive zetaFnNeg10) (a : EReal) (-1) 0 := by
  rintro ⟨μ_l, hLP⟩
  have heq := eq_of_isLaplacePair_of_differentiableOn ha (by norm_num : (-1 : ℝ) < -1 / 2)
    (isLaplacePair_shrink_right hLP (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < -1 / 2))
      (by norm_num)) (satisfiesPLCondition_riemannZeta_div_id (by linarith) (by linarith)
      (by norm_num) (by linarith) (by norm_num)) fun s hs ↦ by
    have hre : s.re < -1 / 2 := EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs).2
    exact ((differentiableAt_riemannZeta fun h1 ↦ by linarith [show s.re = 1 by simp [h1]]).div
      differentiableAt_id fun h0 ↦ by
        rw [id_eq] at h0; linarith [show s.re = 0 by simp [h0]]).differentiableWithinAt
  exact not_hasBilateralLaplace_zetaFnNeg10_of_re_le_neg_one (by simp; linarith)
    (heq ▸ hLP.rep_left.apply (EReal.coe_lt_coe_iff.2 (by simp; linarith :
      (((a - 1) / 2 : ℝ) : ℂ).re > a)) (EReal.coe_lt_coe_iff.2 (by simp; linarith)))

/-- $\zeta(s)/s$ admits no absolutely continuous Laplace pair extending `zetaFnNeg10` to any left
strip $\Omega_{a, -1}$ ($a < -1$). -/
theorem not_exists_isAbsContLaplacePair_riemannZeta_div_id_neg_one {a : ℝ} (ha : a < -1) :
    ¬ ∃ f_l : ℝ → ℂ, IsAbsContLaplacePair (fun s : ℂ ↦ riemannZeta s / s) f_l zetaFnNeg10
      (a : EReal) (-1) 0 := fun ⟨_, hAC⟩ ↦
  not_exists_isLaplacePair_riemannZeta_div_id_neg_one ha ⟨_, hAC.toIsLaplacePair⟩

end Papers.arxiv_2604_04162

end
