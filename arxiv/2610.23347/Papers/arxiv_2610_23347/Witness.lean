module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet:the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23347.Defs
public import Papers.arxiv_2610_23347.OneParamRate

import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
import PaperLib.Probability.Cdf.RationalGrid
import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Joint Non-Vacuity Witness for Brownian Sheet and Uniform Transport Realization

Constructs under standard Lean axioms (zero `sorry`, zero megatheorems):

1. `exists_isBrownianSheet`: a genuine Brownian sheet `W : ℝ≥0 × ℝ≥0 → Ω → ℝ` on a probability
   space `(Ω, P)` with `IsBrownianSheet W P` and `Var[W (1, 1); P] = 1`, built by Lévy–Ciesielski
   dyadic tent expansion of independent standard Brownian motions on `[0, 1] × ℝ≥0` and countable
   horizontal gluing across strips `[m, m + 1] × ℝ≥0`.
2. `exists_isUniformTransportApprox_of_isBrownianSheet`: given any Brownian sheet `W` and
   `λ > 0`, enriches `(Ω, P)` by an independent product space of `Exp(2 n^2)` clocks and builds
   `wtWn` via `skorohodTransport`, preserving the Brownian sheet via `Prod.fst` and satisfying
   every field of `IsUniformTransportApprox` (`(H1)–(H3)` and `HasUniformTransportLaw`).
3. `exists_isBrownianSheet_and_isUniformTransportApprox`: joint realization of `IsBrownianSheet`,
   `Var[W (1, 1); P] = 1`, and `IsUniformTransportApprox`.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2610_23347

/-! ### Part 1: Dyadic Parseval identity for Lévy–Ciesielski tents -/

section DyadicParseval

private lemma continuous_dyadicTent (r k : ℕ) : Continuous (dyadicTent r k) := by
  rw [dyadicTent_def, dyadicOverlap_def, dyadicOverlap_def]; fun_prop

private lemma max_zero_min_two_mul {a h : ℝ} (hh : 0 ≤ h) :
    max 0 (min a (2 * h)) = max 0 (min a h) + max 0 (min (a - h) h) := by
  rcases le_total a 0 with h0 | h0
  · rw [min_eq_left (by linarith), max_eq_left h0, min_eq_left (by linarith), max_eq_left h0,
      min_eq_left (by linarith), max_eq_left (by linarith), add_zero]
  · rcases le_total a h with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_right h0, min_eq_left h1, max_eq_right h0,
        min_eq_left (by linarith), max_eq_left (by linarith), add_zero]
    · rcases le_total a (2 * h) with h2 | h2
      · rw [min_eq_left h2, max_eq_right h0, min_eq_right h1, max_eq_right hh,
          min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_right h2, max_eq_right (by linarith), min_eq_right h1, max_eq_right hh,
          min_eq_right (by linarith), max_eq_right hh]; ring

private lemma dyadicOverlap_eq_max_min (r k : ℕ) (x : ℝ) :
    dyadicOverlap r k x = max 0 (min (x - (k : ℝ) * (2 : ℝ)⁻¹ ^ r) ((2 : ℝ)⁻¹ ^ r)) := by
  rw [dyadicOverlap_apply, ← min_sub_sub_right]
  congr 2; ring

private lemma dyadicOverlap_split (r k : ℕ) (x : ℝ) :
    dyadicOverlap r k x =
      dyadicOverlap (r + 1) (2 * k) x + dyadicOverlap (r + 1) (2 * k + 1) x := by
  rw [dyadicOverlap_eq_max_min, dyadicOverlap_eq_max_min, dyadicOverlap_eq_max_min]
  set h : ℝ := (2 : ℝ)⁻¹ ^ (r + 1)
  have h2 : (2 : ℝ)⁻¹ ^ r = 2 * h := by simp only [h, pow_succ]; ring
  have hL : (k : ℝ) * (2 : ℝ)⁻¹ ^ r = ((2 * k : ℕ) : ℝ) * h := by push_cast; rw [h2]; ring
  have hR : ((2 * k + 1 : ℕ) : ℝ) * h = ((2 * k : ℕ) : ℝ) * h + h := by push_cast; ring
  rw [hL, h2, hR, show x - (((2 * k : ℕ) : ℝ) * h + h) = x - ((2 * k : ℕ) : ℝ) * h - h by ring]
  exact max_zero_min_two_mul (by positivity)

private def dyadicCovApprox (N : ℕ) (x y : ℝ) : ℝ :=
  (2 : ℝ) ^ N * ∑ m ∈ Finset.range (2 ^ N), dyadicOverlap N m x * dyadicOverlap N m y

private lemma sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range (2 * M), f m = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]; ring

private lemma dyadicCovApprox_eq_sum_tents (N : ℕ) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    x * y + ∑ r ∈ Finset.range N, (2 : ℝ) ^ r *
        ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k x * dyadicTent r k y =
      dyadicCovApprox N x y := by
  induction N with
  | zero =>
    unfold dyadicCovApprox
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, one_mul, Finset.range_one,
      Finset.sum_singleton]
    rw [show dyadicOverlap 0 0 x = x by
        simpa using dyadicOverlap_of_mem_Icc (r := 0) (k := 0) (by simpa using hx),
      show dyadicOverlap 0 0 y = y by
        simpa using dyadicOverlap_of_mem_Icc (r := 0) (k := 0) (by simpa using hy)]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold dyadicCovApprox
    rw [show 2 ^ (N + 1) = 2 * 2 ^ N by ring, sum_range_two_mul, pow_succ, mul_assoc, ← mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dyadicOverlap_split N k x, dyadicOverlap_split N k y,
      dyadicTent_apply N k x, dyadicTent_apply N k y]; ring

private lemma abs_dyadicCovApprox_sub_of_le (N : ℕ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    |dyadicCovApprox N x y - x| ≤ (2 : ℝ)⁻¹ ^ N := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h2inv : (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hov_nn (m : ℕ) (z : ℝ) : 0 ≤ dyadicOverlap N m z := by
    rw [dyadicOverlap_apply]; exact le_max_left _ _
  have hov_le (m : ℕ) (z : ℝ) : dyadicOverlap N m z ≤ (2 : ℝ)⁻¹ ^ N := by
    rw [dyadicOverlap_apply]
    exact max_le (by positivity) (by linarith [min_le_right z (((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N)])
  by_cases hx1 : x = 1
  · have hy_eq : y = 1 := le_antisymm hy1 (hx1 ▸ hxy)
    subst hx1; subst hy_eq; unfold dyadicCovApprox
    have hterm : ∀ m ∈ Finset.range (2 ^ N),
        dyadicOverlap N m 1 * dyadicOverlap N m 1 = (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N := fun m hm ↦ by
      have hm_le : (m : ℝ) + 1 ≤ (2 : ℝ) ^ N := by exact_mod_cast Finset.mem_range.mp hm
      rw [dyadicOverlap_of_right_le
        ((mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq h2inv)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) ^ N * ((2 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N)) =
        ((2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N) * ((2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N) by ring,
      h2inv, one_mul, sub_self, abs_zero]
    positivity
  · have hx_lt : x < 1 := lt_of_le_of_ne (hxy.trans hy1) hx1
    set m₀ : ℕ := ⌊(2 : ℝ) ^ N * x⌋₊
    have hm₀_lt : m₀ < 2 ^ N := by
      rw [Nat.floor_lt (by positivity)]; simpa using mul_lt_mul_of_pos_left hx_lt h2pos
    have hm₀_le : (m₀ : ℝ) * (2 : ℝ)⁻¹ ^ N ≤ x :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
        (by rw [mul_right_comm, h2inv, one_mul])
    have hx_lt_succ : x < ((m₀ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N :=
      (by rw [mul_right_comm, h2inv, one_mul] : x = ((2 : ℝ) ^ N * x) * (2 : ℝ)⁻¹ ^ N) ▸
        mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by positivity)
    have hsplit : ∑ m ∈ Finset.range (2 ^ N), dyadicOverlap N m x * dyadicOverlap N m y =
        (m₀ : ℝ) * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N) +
          dyadicOverlap N m₀ x * dyadicOverlap N m₀ y := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hm₀_lt), Finset.sum_range_succ]
      have hhead : ∑ m ∈ Finset.range m₀, dyadicOverlap N m x * dyadicOverlap N m y =
          (m₀ : ℝ) * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N) := by
        rw [Finset.sum_congr rfl fun m hm ↦ ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hle : (m : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
        have hrx : ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N ≤ x :=
          (mul_le_mul_of_nonneg_right hle (by positivity)).trans hm₀_le
        rw [dyadicOverlap_of_right_le hrx, dyadicOverlap_of_right_le (hrx.trans hxy)]
      have htail : ∑ m ∈ Finset.Ico (m₀ + 1) (2 ^ N),
          dyadicOverlap N m x * dyadicOverlap N m y = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hle : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
          rw [dyadicOverlap_of_le_left
            (hx_lt_succ.le.trans (mul_le_mul_of_nonneg_right hle (by positivity))), zero_mul]
      rw [hhead, htail, add_zero]
    have hcov : dyadicCovApprox N x y =
        (m₀ : ℝ) * (2 : ℝ)⁻¹ ^ N +
          (2 : ℝ) ^ N * (dyadicOverlap N m₀ x * dyadicOverlap N m₀ y) := by
      unfold dyadicCovApprox; rw [hsplit, mul_add]
      congr 1
      rw [show (2 : ℝ) ^ N * ((m₀ : ℝ) * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N)) =
        (m₀ : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ N by ring, h2inv, mul_one]
    have hrem_nn : 0 ≤ (2 : ℝ) ^ N * (dyadicOverlap N m₀ x * dyadicOverlap N m₀ y) :=
      mul_nonneg (by positivity) (mul_nonneg (hov_nn m₀ x) (hov_nn m₀ y))
    have hrem_le : (2 : ℝ) ^ N * (dyadicOverlap N m₀ x * dyadicOverlap N m₀ y) ≤ (2 : ℝ)⁻¹ ^ N :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (hov_le m₀ x) (hov_le m₀ y) (hov_nn m₀ y) (by positivity))
        (by positivity)).trans_eq (by rw [← mul_assoc, h2inv, one_mul])
    rw [hcov, abs_le]; constructor <;> linarith

private lemma tendsto_dyadicCovApprox {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N ↦ dyadicCovApprox N x y) atTop (𝓝 (min x y)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1))
  rw [Real.norm_eq_abs]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]; exact abs_dyadicCovApprox_sub_of_le N hx.1 hxy hy.2
  · rw [min_eq_right hyx, show dyadicCovApprox N x y = dyadicCovApprox N y x by
      unfold dyadicCovApprox; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)]
    exact abs_dyadicCovApprox_sub_of_le N hy.1 hyx hx.2

end DyadicParseval

/-! ### Part 2: Unit-strip Brownian sheet on `[0, 1] × ℝ≥0` -/

section UnitStripSheet

private abbrev WienerSpace : Type := ℕ → C(I, ℝ)
private abbrev StripIdx : Type := Option (Σ _ : ℕ, ℕ)
private abbrev StripSpace : Type := StripIdx → WienerSpace

private def stripMeasure : Measure StripSpace :=
  Measure.infinitePi (fun _ : StripIdx ↦ stdWienerInfinitePi)

private def stripLevelTerm (r : ℕ) (p : I × ℝ≥0) (ω : StripSpace) : ℝ :=
  √((2 : ℝ) ^ r) *
    ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k (p.1 : ℝ) * gluedWienerProcess p.2 (ω (some ⟨r, k⟩))

private def stripPartialSum (N : ℕ) (p : I × ℝ≥0) (ω : StripSpace) : ℝ :=
  (p.1 : ℝ) * gluedWienerProcess p.2 (ω none) + ∑ r ∈ Finset.range N, stripLevelTerm r p ω

private def stripBadEvent (K r : ℕ) : Set StripSpace :=
  {ω | ∃ k ∈ Finset.range (2 ^ r),
    2 * √(((K : ℝ) + 1) * ((r : ℝ) + 1)) <
      incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) (ω (some ⟨r, k⟩))}

private def stripGoodSet : Set StripSpace :=
  {ω | ∀ K : ℕ, ∃ J : ℕ, ∀ r ≥ J, ∀ k ∈ Finset.range (2 ^ r),
    incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) (ω (some ⟨r, k⟩)) ≤
      2 * √(((K : ℝ) + 1) * ((r : ℝ) + 1))}

private lemma measurableSet_stripGoodSet : MeasurableSet stripGoodSet := by
  have heq : stripGoodSet =
      ⋂ K : ℕ, ⋃ J : ℕ, ⋂ r : ℕ, ⋂ (_ : J ≤ r), ⋂ k : ℕ, ⋂ (_ : k ∈ Finset.range (2 ^ r)),
        {ω : StripSpace |
          incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) (ω (some ⟨r, k⟩)) ≤
            2 * √(((K : ℝ) + 1) * ((r : ℝ) + 1))} := by ext ω; simp [stripGoodSet]
  rw [heq]
  refine MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun J ↦
    MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le ?_ measurable_const
  exact (measurable_incrementRunningMaxAbs measurable_gluedWienerProcess
    continuous_gluedWienerProcess 0 ((K : ℝ≥0) + 1)).comp
    (measurable_pi_apply (some ⟨r, k⟩ : StripIdx))

private lemma stripMeasure_badEvent_le (K r : ℕ) :
    stripMeasure (stripBadEvent K r) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) := by
  have : IsProbabilityMeasure stripMeasure := by unfold stripMeasure; infer_instance
  have hunion : stripBadEvent K r =
      ⋃ k ∈ Finset.range (2 ^ r),
        {ω : StripSpace | 2 * √(((K : ℝ) + 1) * ((r : ℝ) + 1)) <
          incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) (ω (some ⟨r, k⟩))} := by
    ext ω; simp [stripBadEvent]
  have hmeas_inc := measurable_incrementRunningMaxAbs measurable_gluedWienerProcess
    continuous_gluedWienerProcess 0 ((K : ℝ≥0) + 1)
  have hsingle (k : ℕ) :
      stripMeasure {ω : StripSpace | 2 * √(((K : ℝ) + 1) * ((r : ℝ) + 1)) <
        incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) (ω (some ⟨r, k⟩))} ≤
      ENNReal.ofReal (4 * Real.exp (-(2 * ((r : ℝ) + 1)))) := by
    let S : Set WienerSpace := {w | 2 * √(((K : ℝ) + 1) * ((r : ℝ) + 1)) <
      incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) w}
    have hmp : MeasurePreserving (fun ω : StripSpace ↦ ω (some ⟨r, k⟩))
        stripMeasure stdWienerInfinitePi :=
      measurePreserving_eval_infinitePi (fun _ : StripIdx ↦ stdWienerInfinitePi) (some ⟨r, k⟩)
    change stripMeasure ((fun ω : StripSpace ↦ ω (some ⟨r, k⟩)) ⁻¹' S) ≤ _
    rw [hmp.measure_preimage (measurableSet_lt measurable_const hmeas_inc).nullMeasurableSet,
      ← ENNReal.ofReal_toReal (measure_ne_top stdWienerInfinitePi S)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htail := isPreBrownianReal_gluedWienerProcess.measureReal_lt_incrementRunningMaxAbs_le
      (fun u ↦ (measurable_gluedWienerProcess u).stronglyMeasurable)
      continuous_gluedWienerProcess (s := (0 : ℝ≥0)) (t := (K : ℝ≥0) + 1) (by positivity)
      (r := 2 * √(((K : ℝ) + 1) * ((r : ℝ) + 1))) (by positivity)
    rw [Measure.real_def] at htail
    simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_zero, sub_zero]
      at htail
    have hsq : -(2 * √(((K : ℝ) + 1) * ((r : ℝ) + 1))) ^ 2 / (2 * ((K : ℝ) + 1)) =
        -(2 * ((r : ℝ) + 1)) := by
      have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hKpos.ne']
    rwa [hsq] at htail
  have hexp2 : 4 * Real.exp (-2 : ℝ) ≤ 1 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he1 he1 (by norm_num) (by positivity)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right he2 (by positivity)).trans_eq
      (mul_inv_cancel₀ (Real.exp_pos 2).ne')
  have hbound_real : (2 ^ r : ℝ) * (4 * Real.exp (-(2 * ((r : ℝ) + 1)))) ≤ (2 : ℝ)⁻¹ ^ r := by
    have h1 : Real.exp (-(2 * ((r : ℝ) + 1))) = Real.exp (-2 : ℝ) * (Real.exp (-2 : ℝ)) ^ r := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    calc (2 ^ r : ℝ) * (4 * Real.exp (-(2 * ((r : ℝ) + 1))))
        = (4 * Real.exp (-2 : ℝ)) * ((2 : ℝ) * Real.exp (-2 : ℝ)) ^ r := by
          rw [h1, mul_pow]; ring
      _ ≤ 1 * ((2 : ℝ)⁻¹) ^ r :=
          mul_le_mul hexp2 (pow_le_pow_left₀ (by positivity) (by linarith) r) (by positivity)
            zero_le_one
      _ = (2 : ℝ)⁻¹ ^ r := one_mul _
  calc stripMeasure (stripBadEvent K r)
      ≤ ∑ k ∈ Finset.range (2 ^ r),
          stripMeasure {ω : StripSpace | 2 * √(((K : ℝ) + 1) * ((r : ℝ) + 1)) <
            incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) (ω (some ⟨r, k⟩))} := by
        rw [hunion]; exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range (2 ^ r), ENNReal.ofReal (4 * Real.exp (-(2 * ((r : ℝ) + 1)))) :=
        Finset.sum_le_sum fun k _ ↦ hsingle k
    _ = ENNReal.ofReal ((2 ^ r : ℝ) * (4 * Real.exp (-(2 * ((r : ℝ) + 1))))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) := ENNReal.ofReal_le_ofReal hbound_real

private lemma ae_mem_stripGoodSet : ∀ᵐ ω ∂stripMeasure, ω ∈ stripGoodSet := by
  have hK : ∀ K : ℕ, stripMeasure (limsup (stripBadEvent K) atTop) = 0 := fun K ↦ by
    refine measure_limsup_atTop_eq_zero ?_
    have hsum := tsum_le_tsum (stripMeasure_badEvent_le K)
    have hs : Summable (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ r) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hfin : (∑' r : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]; exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hsum
  have hcompl : stripGoodSetᶜ = ⋃ K : ℕ, limsup (stripBadEvent K) atTop := by
    ext ω
    simp only [Set.mem_compl_iff, stripGoodSet, Set.mem_ofPred_eq, not_forall, not_exists,
      not_le, Set.mem_iUnion, Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop,
      stripBadEvent]
    exact ⟨fun ⟨K, h⟩ ↦ ⟨K, fun J ↦ let ⟨r, hr, k, hk, hlt⟩ := h J; ⟨r, hr, k, hk, hlt⟩⟩,
      fun ⟨K, h⟩ ↦ ⟨K, fun J ↦ let ⟨r, hr, k, hk, hlt⟩ := h J; ⟨r, hr, k, hk, hlt⟩⟩⟩
  rw [ae_iff, show {ω | ¬ω ∈ stripGoodSet} = stripGoodSetᶜ from rfl, hcompl]
  exact measure_iUnion_null hK

private lemma sqrt_pow_of_nonneg {a : ℝ} (ha : 0 ≤ a) (r : ℕ) : √(a ^ r) = (√a) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha r), ih, pow_succ]

private lemma abs_stripLevelTerm_le (r K : ℕ) {p : I × ℝ≥0} (hp : p.2 ≤ (K : ℝ≥0) + 1)
    {ω : StripSpace} {B : ℝ} (hB : 0 ≤ B)
    (hω : ∀ k ∈ Finset.range (2 ^ r),
      incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) (ω (some ⟨r, k⟩)) ≤ B) :
    |stripLevelTerm r p ω| ≤ (√(2 : ℝ))⁻¹ ^ r * (B / 2) := by
  unfold stripLevelTerm
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  set k₀ : ℕ := ⌊(2 : ℝ) ^ r * (p.1 : ℝ)⌋₊
  have hfloor : ⌊(2 : ℝ) ^ r * (p.1 : ℝ)⌋ = (k₀ : ℤ) :=
    (Int.natCast_floor_eq_floor (mul_nonneg (by positivity) p.1.2.1)).symm
  have hsum_le : |∑ k ∈ Finset.range (2 ^ r),
      dyadicTent r k (p.1 : ℝ) * gluedWienerProcess p.2 (ω (some ⟨r, k⟩))| ≤
      (2 : ℝ)⁻¹ ^ (r + 1) * B := by
    by_cases hk₀ : k₀ ∈ Finset.range (2 ^ r)
    · rw [Finset.sum_eq_single k₀]
      · rw [abs_mul, abs_of_nonneg (dyadicTent_nonneg r k₀ (p.1 : ℝ))]
        have hinc : |gluedWienerProcess p.2 (ω (some ⟨r, k₀⟩))| ≤
            incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) (ω (some ⟨r, k₀⟩)) := by
          simpa [gluedWienerProcess_zero] using le_incrementRunningMaxAbs_of_mem_Icc
            (continuous_gluedWienerProcess (ω (some ⟨r, k₀⟩)))
            (s := (0 : ℝ≥0)) (u := p.2) (t := (K : ℝ≥0) + 1) ⟨zero_le, hp⟩
        exact mul_le_mul (dyadicTent_le r k₀ (p.1 : ℝ)) (hinc.trans (hω k₀ hk₀))
          (abs_nonneg _) (by positivity)
      · intro k _ hne
        rw [dyadicTent_eq_zero_of_floor_ne (by rw [hfloor]; exact_mod_cast hne.symm), zero_mul]
      · exact fun h ↦ absurd hk₀ h
    · rw [Finset.sum_eq_zero fun k hk ↦ by
          have hne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hk)
          rw [dyadicTent_eq_zero_of_floor_ne (by rw [hfloor]; exact_mod_cast hne.symm), zero_mul],
        abs_zero]; positivity
  calc √((2 : ℝ) ^ r) * |∑ k ∈ Finset.range (2 ^ r),
        dyadicTent r k (p.1 : ℝ) * gluedWienerProcess p.2 (ω (some ⟨r, k⟩))|
      ≤ √((2 : ℝ) ^ r) * ((2 : ℝ)⁻¹ ^ (r + 1) * B) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
    _ = (√(2 : ℝ))⁻¹ ^ r * (B / 2) := by
        have hpow : √((2 : ℝ) ^ r) * (2 : ℝ)⁻¹ ^ r = (√(2 : ℝ))⁻¹ ^ r := by
          rw [sqrt_pow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← mul_pow]; congr 1
          have hs : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hs]; linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [pow_succ, show √((2 : ℝ) ^ r) * ((2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ * B) =
          (√((2 : ℝ) ^ r) * (2 : ℝ)⁻¹ ^ r) * (B / 2) by ring, hpow]

private lemma summable_stripLevel_bound (K : ℕ) :
    Summable (fun r : ℕ ↦ (√(2 : ℝ))⁻¹ ^ r * √(((K : ℝ) + 1) * ((r : ℝ) + 1))) := by
  have hgeo : Summable (fun r : ℕ ↦ (√((K : ℝ) + 1) * √2) * (√(3 / 4 : ℝ)) ^ r) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg _)
      (by rw [Real.sqrt_lt' one_pos]; norm_num)).mul_left _
  have hlin : ∀ r : ℕ, (r : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ r := fun r ↦ by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rcases r with _ | r
      · norm_num
      · have : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        rw [pow_succ]; push_cast at ih ⊢; linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) hgeo
  have hr : √((r : ℝ) + 1) ≤ √2 * (√(3 / 2 : ℝ)) ^ r := by
    calc √((r : ℝ) + 1) ≤ √(2 * (3 / 2 : ℝ) ^ r) := Real.sqrt_le_sqrt (hlin r)
      _ = √2 * (√(3 / 2 : ℝ)) ^ r := by
          rw [Real.sqrt_mul (by norm_num), sqrt_pow_of_nonneg (by norm_num)]
  have hmul : (√(2 : ℝ))⁻¹ ^ r * (√(3 / 2 : ℝ)) ^ r = (√(3 / 4 : ℝ)) ^ r := by
    rw [← mul_pow]; congr 1; rw [← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num)]; norm_num
  rw [Real.sqrt_mul (by positivity : 0 ≤ (K : ℝ) + 1)]
  calc (√(2 : ℝ))⁻¹ ^ r * (√((K : ℝ) + 1) * √((r : ℝ) + 1))
      ≤ (√(2 : ℝ))⁻¹ ^ r * (√((K : ℝ) + 1) * (√2 * (√(3 / 2 : ℝ)) ^ r)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)) (by positivity)
    _ = (√((K : ℝ) + 1) * √2) * (√(3 / 4 : ℝ)) ^ r := by rw [← hmul]; ring

private def unitStripSheet (p : I × ℝ≥0) (ω : StripSpace) : ℝ :=
  stripGoodSet.indicator
    (fun ω' ↦ (p.1 : ℝ) * gluedWienerProcess p.2 (ω' none) + ∑' r : ℕ, stripLevelTerm r p ω') ω

private lemma tendsto_stripPartialSum_of_mem_goodSet {ω : StripSpace} (hω : ω ∈ stripGoodSet)
    (p : I × ℝ≥0) :
    Tendsto (fun N ↦ stripPartialSum N p ω) atTop (𝓝 (unitStripSheet p ω)) := by
  unfold stripPartialSum unitStripSheet
  rw [Set.indicator_of_mem hω]
  set K : ℕ := ⌊(p.2 : ℝ)⌋₊
  have hp : p.2 ≤ (K : ℝ≥0) + 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; exact (Nat.lt_floor_add_one (p.2 : ℝ)).le
  obtain ⟨J, hJ⟩ := hω K
  have hsum : Summable (fun r : ℕ ↦ stripLevelTerm r p ω) := by
    refine (summable_stripLevel_bound K).of_norm_bounded_eventually_nat ?_
    filter_upwards [Filter.eventually_ge_atTop J] with r hr
    rw [Real.norm_eq_abs]; linarith [abs_stripLevelTerm_le r K hp (by positivity) (hJ r hr)]
  exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat

private lemma unitStripSheet_zero_left (t : ℝ≥0) (ω : StripSpace) :
    unitStripSheet (0, t) ω = 0 := by
  unfold unitStripSheet
  by_cases hω : ω ∈ stripGoodSet
  · rw [Set.indicator_of_mem hω]
    have hterm : ∀ r, stripLevelTerm r (0, t) ω = 0 := fun r ↦ by
      unfold stripLevelTerm
      rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [dyadicTent_eq_zero_of_le_left (by positivity), zero_mul], mul_zero]
    simp [hterm]
  · exact Set.indicator_of_notMem hω _

private lemma unitStripSheet_zero_right (s : I) (ω : StripSpace) :
    unitStripSheet (s, 0) ω = 0 := by
  unfold unitStripSheet
  by_cases hω : ω ∈ stripGoodSet
  · rw [Set.indicator_of_mem hω]
    have hterm : ∀ r, stripLevelTerm r (s, 0) ω = 0 := fun r ↦ by
      unfold stripLevelTerm; simp [gluedWienerProcess_zero]
    simp [gluedWienerProcess_zero, hterm]
  · exact Set.indicator_of_notMem hω _

private lemma continuous_unitStripSheet (ω : StripSpace) :
    Continuous (fun p : I × ℝ≥0 ↦ unitStripSheet p ω) := by
  by_cases hω : ω ∈ stripGoodSet
  · rw [continuous_iff_continuousAt]; intro p₀
    set K : ℕ := ⌊(p₀.2 : ℝ)⌋₊
    let U : Set (I × ℝ≥0) := Set.univ ×ˢ Set.Iio ((K : ℝ≥0) + 1)
    have hp₀_mem : p₀ ∈ U := ⟨Set.mem_univ _, by
      rw [Set.mem_Iio, ← NNReal.coe_lt_coe]; push_cast; exact Nat.lt_floor_add_one (p₀.2 : ℝ)⟩
    obtain ⟨J, hJ⟩ := hω K
    let fK (r k : ℕ) : ℝ :=
      incrementRunningMaxAbs gluedWienerProcess 0 ((K : ℝ≥0) + 1) (ω (some ⟨r, k⟩))
    let M : ℕ → ℝ := fun r ↦
      if r < J then
        (√(2 : ℝ))⁻¹ ^ r *
          ((Finset.range (2 ^ r)).sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩ (fK r) / 2)
      else (√(2 : ℝ))⁻¹ ^ r * √(((K : ℝ) + 1) * ((r : ℝ) + 1))
    have hM_sum : Summable M := by
      rw [← summable_nat_add_iff J]
      refine ((summable_stripLevel_bound K).comp_injective (add_left_injective J)).congr fun n ↦ ?_
      have hnot : ¬ (n + J < J) := by omega
      simp [M, hnot]
    have hbound : ∀ r p, p ∈ U → ‖stripLevelTerm r p ω‖ ≤ M r := fun r p hpU ↦ by
      have hp : p.2 ≤ (K : ℝ≥0) + 1 := (Set.mem_Iio.mp hpU.2).le
      rw [Real.norm_eq_abs]
      by_cases hr : r < J
      · simp only [M, hr, ↓reduceIte]
        have hB_nn : 0 ≤ (Finset.range (2 ^ r)).sup'
            ⟨0, Finset.mem_range.mpr (by positivity)⟩ (fK r) :=
          (incrementRunningMaxAbs_nonneg (continuous_gluedWienerProcess _) (by positivity)).trans
            (Finset.le_sup' (f := fK r) (Finset.mem_range.mpr (by positivity)))
        exact abs_stripLevelTerm_le r K hp hB_nn fun k hk ↦ Finset.le_sup' (f := fK r) hk
      · simp only [M, hr, ↓reduceIte]
        linarith [abs_stripLevelTerm_le r K hp (by positivity) (hJ r (not_lt.mp hr))]
    have hcont_term (r : ℕ) : Continuous (fun p : I × ℝ≥0 ↦ stripLevelTerm r p ω) := by
      unfold stripLevelTerm
      refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
      exact ((continuous_dyadicTent r k).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_gluedWienerProcess (ω (some ⟨r, k⟩))).comp continuous_snd)
    have hcont_tsum := continuousOn_tsum (fun r ↦ (hcont_term r).continuousOn) hM_sum hbound
    have hcont_first : Continuous (fun p : I × ℝ≥0 ↦
        (p.1 : ℝ) * gluedWienerProcess p.2 (ω none)) :=
      (continuous_subtype_val.comp continuous_fst).mul
        ((continuous_gluedWienerProcess (ω none)).comp continuous_snd)
    rw [show (fun p : I × ℝ≥0 ↦ unitStripSheet p ω) = fun p ↦
        (p.1 : ℝ) * gluedWienerProcess p.2 (ω none) + ∑' r : ℕ, stripLevelTerm r p ω from
      funext fun p ↦ by simp [unitStripSheet, hω]]
    exact hcont_first.continuousAt.add
      (hcont_tsum.continuousAt ((isOpen_univ.prod isOpen_Iio).mem_nhds hp₀_mem))
  · rw [show (fun p : I × ℝ≥0 ↦ unitStripSheet p ω) = fun _ ↦ 0 from
      funext fun p ↦ by simp [unitStripSheet, hω]]
    exact continuous_const

private lemma measurable_stripPartialSum (N : ℕ) (p : I × ℝ≥0) :
    Measurable (stripPartialSum N p) := by
  unfold stripPartialSum stripLevelTerm
  refine (measurable_const.mul ((measurable_gluedWienerProcess p.2).comp
    (measurable_pi_apply (none : StripIdx)))).add ?_
  refine Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_gluedWienerProcess p.2).comp
      (measurable_pi_apply (some ⟨r, k⟩ : StripIdx))))

private lemma measurable_unitStripSheet (p : I × ℝ≥0) :
    Measurable (unitStripSheet p) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N ↦ stripGoodSet.indicator (stripPartialSum N p))
    (fun N ↦ (measurable_stripPartialSum N p).indicator measurableSet_stripGoodSet) ?_
  rw [tendsto_pi_nhds]; intro ω
  by_cases hω : ω ∈ stripGoodSet
  · simp_rw [Set.indicator_of_mem hω]; exact tendsto_stripPartialSum_of_mem_goodSet hω p
  · simp_rw [Set.indicator_of_notMem hω]
    rw [show unitStripSheet p ω = 0 by simp [unitStripSheet, hω]]; exact tendsto_const_nhds

private lemma hasGaussianLaw_comp_measurePreserving {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [MeasurableSpace E] {P : Measure Ω} {Q : Measure Ω'} {f : Ω → Ω'} {X : Ω' → E}
    (hX : HasGaussianLaw X Q) (hf : MeasurePreserving f P Q) :
    HasGaussianLaw (X ∘ f) P := by
  refine ⟨hX.aemeasurable.comp_quasiMeasurePreserving hf.quasiMeasurePreserving, ?_⟩
  have h1 : P.map (X ∘ f) = (P.map f).map X :=
    (AEMeasurable.map_map_of_aemeasurable (hf.map_eq.symm ▸ hX.aemeasurable)
      hf.measurable.aemeasurable).symm
  rw [h1, hf.map_eq]
  exact hX.isGaussian_map

private lemma gluedWiener_linearComb_props {ι : Type*} [Fintype ι] (a : ι → ℝ) (t : ι → ℝ≥0) :
    HasGaussianLaw (fun w : WienerSpace ↦ ∑ i : ι, a i * gluedWienerProcess (t i) w)
      stdWienerInfinitePi ∧
    stdWienerInfinitePi[fun w : WienerSpace ↦ ∑ i : ι, a i * gluedWienerProcess (t i) w] = 0 ∧
    Var[fun w : WienerSpace ↦ ∑ i : ι, a i * gluedWienerProcess (t i) w; stdWienerInfinitePi] =
      ∑ i : ι, ∑ j : ι, a i * a j * min (t i : ℝ) (t j : ℝ) := by
  classical
  have hW1 : IsWienerMeasure 1 (stdWienerMeasure : Measure C(I, ℝ)) :=
    isWienerMeasure_wienerMeasure 1
  have hGP : IsGaussianProcess gluedWienerProcess stdWienerInfinitePi := by
    rw [stdWienerInfinitePi_def]; exact hW1.isGaussianProcess_gluedWienerProcess
  have hgauss : HasGaussianLaw (fun w ↦ ∑ i : ι, a i * gluedWienerProcess (t i) w)
      stdWienerInfinitePi := by
    let J : Finset ℝ≥0 := Finset.univ.image t
    let L : (J → ℝ) →L[ℝ] ℝ :=
      { toFun x := ∑ i : ι, a i * x ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
        map_add' x y := by
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        map_smul' c x := by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    exact ((hGP.hasGaussianLaw J).map L).congr (.of_forall fun _ ↦ rfl)
  have hmean : stdWienerInfinitePi[fun w ↦ ∑ i : ι, a i * gluedWienerProcess (t i) w] = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hGP.hasGaussianLaw_eval (t i)).integrable.const_mul (a i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, stdWienerInfinitePi_def, hW1.integral_gluedWienerProcess, mul_zero]
  have hvar : Var[fun w ↦ ∑ i : ι, a i * gluedWienerProcess (t i) w; stdWienerInfinitePi] =
      ∑ i : ι, ∑ j : ι, a i * a j * min (t i : ℝ) (t j : ℝ) := by
    have hmem (i : ι) : MemLp (fun w ↦ a i * gluedWienerProcess (t i) w) 2 stdWienerInfinitePi :=
      (hGP.hasGaussianLaw_eval (t i)).memLp_two.const_mul (a i)
    rw [← covariance_self hgauss.aemeasurable,
      covariance_fun_sum_fun_sum' (fun i _ ↦ hmem i) (fun j _ ↦ hmem j)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      stdWienerInfinitePi_def, hW1.covariance_gluedWienerProcess]
    simp [mul_assoc]
  exact ⟨hgauss, hmean, hvar⟩

private lemma stripPartialSum_linearComb_props {ι : Type*} [Fintype ι]
    (N : ℕ) (c : ι → ℝ) (p : ι → I × ℝ≥0) :
    HasGaussianLaw (fun ω : StripSpace ↦ ∑ i : ι, c i * stripPartialSum N (p i) ω) stripMeasure ∧
    stripMeasure[fun ω : StripSpace ↦ ∑ i : ι, c i * stripPartialSum N (p i) ω] = 0 ∧
    Var[fun ω : StripSpace ↦ ∑ i : ι, c i * stripPartialSum N (p i) ω; stripMeasure] =
      ∑ i : ι, ∑ j : ι, c i * c j * dyadicCovApprox N (p i).1 (p j).1 *
        min ((p i).2 : ℝ) ((p j).2 : ℝ) := by
  classical
  have : IsProbabilityMeasure stripMeasure := by unfold stripMeasure; infer_instance
  let Idx : Finset StripIdx :=
    insert none (((Finset.range N).sigma fun r ↦ Finset.range (2 ^ r)).map
      ⟨some, Option.some_injective _⟩)
  let coeff (idx : StripIdx) (i : ι) : ℝ :=
    match idx with
    | none => c i * ((p i).1 : ℝ)
    | some ⟨r, k⟩ => c i * √((2 : ℝ) ^ r) * dyadicTent r k ((p i).1 : ℝ)
  let Z0 (idx : StripIdx) (w : WienerSpace) : ℝ :=
    ∑ i : ι, coeff idx i * gluedWienerProcess (p i).2 w
  let Z (idx : Idx) (ω : StripSpace) : ℝ := Z0 idx.1 (ω idx.1)
  have hZ0_meas (idx : StripIdx) : Measurable (Z0 idx) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_gluedWienerProcess (p i).2)
  have hmp (idx : StripIdx) : MeasurePreserving (fun ω : StripSpace ↦ ω idx)
      stripMeasure stdWienerInfinitePi :=
    measurePreserving_eval_infinitePi (fun _ : StripIdx ↦ stdWienerInfinitePi) idx
  have hZ_gauss (idx : Idx) : HasGaussianLaw (Z idx) stripMeasure :=
    hasGaussianLaw_comp_measurePreserving (X := Z0 idx.1)
      (gluedWiener_linearComb_props (coeff idx.1) (fun i ↦ (p i).2)).1 (hmp idx.1)
  have hZ_indep : iIndepFun Z stripMeasure :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : StripIdx ↦ stdWienerInfinitePi)).precomp
      (Subtype.val_injective (p := (· ∈ Idx)))).comp (fun idx ↦ Z0 idx.1) (fun idx ↦ hZ0_meas idx.1)
  have hsum_gauss : HasGaussianLaw (fun ω ↦ ∑ idx : Idx, Z idx ω) stripMeasure :=
    hZ_indep.hasGaussianLaw_fun_sum hZ_gauss
  have hsum_idx (F : StripIdx → ℝ) :
      ∑ idx : Idx, F idx.1 =
        F none + ∑ r ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ r), F (some ⟨r, k⟩) := by
    rw [Finset.sum_coe_sort Idx F, Finset.sum_insert (by simp), Finset.sum_map,
      Finset.sum_sigma]
    rfl
  have hsum_eq : (fun ω : StripSpace ↦ ∑ i : ι, c i * stripPartialSum N (p i) ω) =
      fun ω ↦ ∑ idx : Idx, Z idx ω := by
    ext ω; rw [hsum_idx (fun idx ↦ Z0 idx (ω idx))]
    unfold stripPartialSum stripLevelTerm Z0
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, coeff]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hmean : stripMeasure[fun ω ↦ ∑ idx : Idx, Z idx ω] = 0 := by
    rw [integral_finsetSum _ fun idx _ ↦ (hZ_gauss idx).integrable]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    change ∫ ω, Z0 idx.1 (ω idx.1) ∂stripMeasure = 0
    rw [← integral_map (hmp idx.1).measurable.aemeasurable (hZ0_meas idx.1).aestronglyMeasurable,
      (hmp idx.1).map_eq]
    exact (gluedWiener_linearComb_props (coeff idx.1) (fun i ↦ (p i).2)).2.1
  have hvar : Var[fun ω ↦ ∑ idx : Idx, Z idx ω; stripMeasure] =
      ∑ i : ι, ∑ j : ι, c i * c j * dyadicCovApprox N (p i).1 (p j).1 *
        min ((p i).2 : ℝ) ((p j).2 : ℝ) := by
    rw [← covariance_self hsum_gauss.aemeasurable,
      covariance_fun_sum_fun_sum' (fun idx _ ↦ (hZ_gauss idx).memLp_two)
        (fun idx _ ↦ (hZ_gauss idx).memLp_two)]
    have hdiag (idx : Idx) :
        ∑ idx' : Idx, cov[Z idx, Z idx'; stripMeasure] =
          ∑ i : ι, ∑ j : ι, coeff idx.1 i * coeff idx.1 j *
            min ((p i).2 : ℝ) ((p j).2 : ℝ) := by
      rw [Finset.sum_eq_single idx]
      · rw [(hmp idx.1).hasLaw.covariance_fun_comp (hZ0_meas idx.1).aemeasurable
          (hZ0_meas idx.1).aemeasurable, covariance_self (hZ0_meas idx.1).aemeasurable]
        exact (gluedWiener_linearComb_props (coeff idx.1) (fun i ↦ (p i).2)).2.2
      · intro idx' _ hne
        exact (hZ_indep.indepFun hne.symm).covariance_eq_zero
          (hZ_gauss idx).memLp_two (hZ_gauss idx').memLp_two
      · exact fun h ↦ absurd (Finset.mem_univ idx) h
    simp_rw [hdiag]
    rw [hsum_idx (fun idx ↦
      ∑ i : ι, ∑ j : ι, coeff idx i * coeff idx j * min ((p i).2 : ℝ) ((p j).2 : ℝ))]
    have hinner (r : ℕ) : ∑ k ∈ Finset.range (2 ^ r), ∑ i : ι, ∑ j : ι,
        coeff (some ⟨r, k⟩) i * coeff (some ⟨r, k⟩) j * min ((p i).2 : ℝ) ((p j).2 : ℝ) =
        ∑ i : ι, ∑ j : ι, c i * c j * ((2 : ℝ) ^ r *
          ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k (p i).1 * dyadicTent r k (p j).1) *
          min ((p i).2 : ℝ) ((p j).2 : ℝ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul, coeff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : √((2 : ℝ) ^ r) * √((2 : ℝ) ^ r) = (2 : ℝ) ^ r :=
        Real.mul_self_sqrt (by positivity)
      calc c i * √((2 : ℝ) ^ r) * dyadicTent r k (p i).1 *
            (c j * √((2 : ℝ) ^ r) * dyadicTent r k (p j).1) * min ((p i).2 : ℝ) ((p j).2 : ℝ)
          = c i * c j * ((√((2 : ℝ) ^ r) * √((2 : ℝ) ^ r)) *
              (dyadicTent r k (p i).1 * dyadicTent r k (p j).1)) *
              min ((p i).2 : ℝ) ((p j).2 : ℝ) := by ring
        _ = _ := by rw [hsq]
    simp_rw [hinner]
    have hswap2 : ∑ r ∈ Finset.range N, ∑ i : ι, ∑ j : ι,
        c i * c j * ((2 : ℝ) ^ r * ∑ k ∈ Finset.range (2 ^ r),
          dyadicTent r k (p i).1 * dyadicTent r k (p j).1) * min ((p i).2 : ℝ) ((p j).2 : ℝ) =
        ∑ i : ι, ∑ j : ι, ∑ r ∈ Finset.range N,
          c i * c j * ((2 : ℝ) ^ r * ∑ k ∈ Finset.range (2 ^ r),
            dyadicTent r k (p i).1 * dyadicTent r k (p j).1) * min ((p i).2 : ℝ) ((p j).2 : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← dyadicCovApprox_eq_sum_tents N (p i).1.2 (p j).1.2]
    simp only [coeff]; ring
  rw [hsum_eq]; exact ⟨hsum_gauss, hmean, hvar⟩

private lemma unitStripSheet_linearComb_law {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (p : ι → I × ℝ≥0) :
    HasLaw (fun ω : StripSpace ↦ ∑ i : ι, c i * unitStripSheet (p i) ω)
      (gaussianReal 0
        (∑ i : ι, ∑ j : ι, c i * c j * min ((p i).1 : ℝ) ((p j).1 : ℝ) *
          min ((p i).2 : ℝ) ((p j).2 : ℝ)).toNNReal)
      stripMeasure := by
  have : IsProbabilityMeasure stripMeasure := by unfold stripMeasure; infer_instance
  let Y (N : ℕ) (ω : StripSpace) : ℝ := ∑ i : ι, c i * stripPartialSum N (p i) ω
  let Z (ω : StripSpace) : ℝ := ∑ i : ι, c i * unitStripSheet (p i) ω
  let vN (N : ℕ) : ℝ :=
    ∑ i : ι, ∑ j : ι, c i * c j * dyadicCovApprox N (p i).1 (p j).1 *
      min ((p i).2 : ℝ) ((p j).2 : ℝ)
  let v : ℝ :=
    ∑ i : ι, ∑ j : ι, c i * c j * min ((p i).1 : ℝ) ((p j).1 : ℝ) *
      min ((p i).2 : ℝ) ((p j).2 : ℝ)
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_unitStripSheet (p i))
  have hY_meas (N : ℕ) : Measurable (Y N) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_stripPartialSum N (p i))
  have hv_tendsto : Tendsto vN atTop (𝓝 v) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      (tendsto_const_nhds.mul (tendsto_dyadicCovApprox (p i).1.2 (p j).1.2)).mul tendsto_const_nhds
  have hvN_nonneg (N : ℕ) : 0 ≤ vN N := by
    dsimp only [vN]
    rw [← (stripPartialSum_linearComb_props N c p).2.2]
    exact variance_nonneg _ _
  have hv_nonneg : 0 ≤ v := ge_of_tendsto' hv_tendsto hvN_nonneg
  have hae_tendsto : ∀ᵐ ω ∂stripMeasure, Tendsto (fun N ↦ Y N ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [ae_mem_stripGoodSet] with ω hω
    exact tendsto_finsetSum _ fun i _ ↦
      tendsto_const_nhds.mul (tendsto_stripPartialSum_of_mem_goodSet hω (p i))
  have hcf_eq : charFun (stripMeasure.map Z) = charFun (gaussianReal 0 v.toNNReal) := by
    ext u
    have h1 : Tendsto (fun N ↦ charFun (stripMeasure.map (Y N)) u) atTop
        (𝓝 (charFun (stripMeasure.map Z) u)) := by
      have hcf_Y (N : ℕ) : charFun (stripMeasure.map (Y N)) u =
          ∫ ω, Complex.exp ((u * Y N ω : ℝ) * Complex.I) ∂stripMeasure := by
        rw [charFun_apply_real, integral_map (hY_meas N).aemeasurable (by fun_prop)]
        simp [mul_comm]
      have hcf_Z : charFun (stripMeasure.map Z) u =
          ∫ ω, Complex.exp ((u * Z ω : ℝ) * Complex.I) ∂stripMeasure := by
        rw [charFun_apply_real, integral_map hZ_meas.aemeasurable (by fun_prop)]; simp [mul_comm]
      simp_rw [hcf_Y, hcf_Z]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (by fun_prop : Measurable fun ω ↦
          Complex.exp ((u * Y N ω : ℝ) * Complex.I)).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
      filter_upwards [hae_tendsto] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((u * x : ℝ) * Complex.I)).tendsto (Z ω)).comp hω
    have h2 : Tendsto (fun N ↦ charFun (stripMeasure.map (Y N)) u) atTop
        (𝓝 (charFun (gaussianReal 0 v.toNNReal) u)) := by
      have hcf_law (N : ℕ) : charFun (stripMeasure.map (Y N)) u =
          Complex.exp (-((vN N : ℂ) * (u : ℂ) ^ 2 / 2)) := by
        obtain ⟨hg, hm, hv⟩ := stripPartialSum_linearComb_props N c p
        rw [hg.map_eq_gaussianReal, hm, hv, charFun_gaussianReal,
          Real.coe_toNNReal _ (hvN_nonneg N)]
        simp
      have hcf_lim : charFun (gaussianReal 0 v.toNNReal) u =
          Complex.exp (-((v : ℂ) * (u : ℂ) ^ 2 / 2)) := by
        rw [charFun_gaussianReal, Real.coe_toNNReal _ hv_nonneg]; simp
      simp_rw [hcf_law, hcf_lim]
      exact ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-((x : ℂ) * (u : ℂ) ^ 2 / 2))).tendsto v).comp hv_tendsto
    exact tendsto_nhds_unique h1 h2
  have : IsProbabilityMeasure (stripMeasure.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  exact ⟨hZ_meas.aemeasurable, Measure.ext_of_charFun hcf_eq⟩

private lemma isGaussianProcess_unitStripSheet :
    IsGaussianProcess unitStripSheet stripMeasure where
  hasGaussianLaw J := by
    classical
    have : IsProbabilityMeasure stripMeasure := by unfold stripMeasure; infer_instance
    have hmeas : Measurable (fun ω : StripSpace ↦ J.restrict (unitStripSheet · ω)) :=
      Measurable.of_eval fun p : J ↦ measurable_unitStripSheet p.1
    refine ⟨hmeas.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : J → ℝ := fun p ↦ L (Pi.single p 1)
    have hL : ∀ x : J → ℝ, L x = ∑ p : J, c p * x p := fun x ↦ by
      conv_lhs => rw [show x = ∑ p : J, x p • Pi.single p (1 : ℝ) by
        ext q; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨0, (∑ i : J, ∑ j : J, c i * c j * min ((i.1.1 : ℝ)) ((j.1.1 : ℝ)) *
      min ((i.1.2 : ℝ)) ((j.1.2 : ℝ))).toNNReal, ?_⟩
    rw [Measure.map_map L.continuous.measurable hmeas,
      show (⇑L ∘ fun ω : StripSpace ↦ J.restrict (unitStripSheet · ω)) =
        fun ω ↦ ∑ p : J, c p * unitStripSheet p.1 ω from funext fun ω ↦ hL _]
    exact (unitStripSheet_linearComb_law c (fun p : J ↦ p.1)).map_eq

private lemma integral_unitStripSheet (p : I × ℝ≥0) :
    stripMeasure[unitStripSheet p] = 0 := by
  have hlaw := unitStripSheet_linearComb_law (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ p)
  rw [show (fun ω : StripSpace ↦ ∑ _ : Unit, (1 : ℝ) * unitStripSheet p ω) =
    unitStripSheet p by ext ω; simp] at hlaw
  exact hlaw.integral_eq.trans integral_id_gaussianReal

private lemma covariance_unitStripSheet (p q : I × ℝ≥0) :
    cov[unitStripSheet p, unitStripSheet q; stripMeasure] =
      min (p.1 : ℝ) (q.1 : ℝ) * min (p.2 : ℝ) (q.2 : ℝ) := by
  have : IsProbabilityMeasure stripMeasure := by unfold stripMeasure; infer_instance
  have hvar (r : I × ℝ≥0) : Var[unitStripSheet r; stripMeasure] = (r.1 : ℝ) * (r.2 : ℝ) := by
    have hlaw := unitStripSheet_linearComb_law (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ r)
    rw [show (fun ω : StripSpace ↦ ∑ _ : Unit, (1 : ℝ) * unitStripSheet r ω) =
      unitStripSheet r by ext ω; simp] at hlaw
    rw [hlaw.variance_eq, variance_id_gaussianReal]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul, min_self]
    exact Real.coe_toNNReal _ (mul_nonneg r.1.2.1 r.2.coe_nonneg)
  have hlaw := unitStripSheet_linearComb_law (fun _ : Bool ↦ (1 : ℝ)) (fun b ↦ if b then p else q)
  rw [show (fun ω : StripSpace ↦ ∑ b : Bool, (1 : ℝ) * unitStripSheet (if b then p else q) ω) =
    unitStripSheet p + unitStripSheet q by ext ω; simp] at hlaw
  have hv_add : Var[unitStripSheet p + unitStripSheet q; stripMeasure] =
      (p.1 : ℝ) * (p.2 : ℝ) + (q.1 : ℝ) * (q.2 : ℝ) +
        2 * (min (p.1 : ℝ) (q.1 : ℝ) * min (p.2 : ℝ) (q.2 : ℝ)) := by
    rw [hlaw.variance_eq, variance_id_gaussianReal]
    have hsum : ∑ i : Bool, ∑ j : Bool, (1 : ℝ) * 1 *
        min (((if i then p else q).1 : ℝ)) (((if j then p else q).1 : ℝ)) *
        min (((if i then p else q).2 : ℝ)) (((if j then p else q).2 : ℝ)) =
        (p.1 : ℝ) * (p.2 : ℝ) + (q.1 : ℝ) * (q.2 : ℝ) +
          2 * (min (p.1 : ℝ) (q.1 : ℝ) * min (p.2 : ℝ) (q.2 : ℝ)) := by
      simp only [Fintype.sum_bool, ite_true, one_mul, min_self]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [min_comm (q.1 : ℝ) (p.1 : ℝ), min_comm (q.2 : ℝ) (p.2 : ℝ)]; ring
    rw [hsum, Real.coe_toNNReal]
    have h1 : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := mul_nonneg p.1.2.1 p.2.coe_nonneg
    have h2 : 0 ≤ (q.1 : ℝ) * (q.2 : ℝ) := mul_nonneg q.1.2.1 q.2.coe_nonneg
    have h3 : 0 ≤ min (p.1 : ℝ) (q.1 : ℝ) := le_min p.1.2.1 q.1.2.1
    have h4 : 0 ≤ min (p.2 : ℝ) (q.2 : ℝ) := le_min p.2.coe_nonneg q.2.coe_nonneg
    nlinarith
  have hv_exp := variance_add (isGaussianProcess_unitStripSheet.hasGaussianLaw_eval p).memLp_two
    (isGaussianProcess_unitStripSheet.hasGaussianLaw_eval q).memLp_two
  rw [hvar p, hvar q] at hv_exp; linarith

end UnitStripSheet

/-! ### Part 3: Countable horizontal gluing to `ℝ≥0 × ℝ≥0` -/

section HorizontalGluing

private abbrev SheetSpace : Type := ℕ → StripSpace

private def sheetMeasure : Measure SheetSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ stripMeasure)

private def stripLocalCoord (m : ℕ) (s : ℝ≥0) : I :=
  ⟨max 0 (min 1 ((s : ℝ) - (m : ℝ))),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma stripLocalCoord_zero_of_le {m : ℕ} {s : ℝ≥0} (hs : (s : ℝ) ≤ (m : ℝ)) :
    stripLocalCoord m s = 0 := by
  ext; change max (0 : ℝ) (min 1 ((s : ℝ) - (m : ℝ))) = 0
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma stripLocalCoord_mono (m : ℕ) : Monotone (stripLocalCoord m) := fun _ _ hs ↦
  max_le_max_left 0 (min_le_min_left 1 (by linarith [NNReal.coe_le_coe.mpr hs]))

private lemma sum_max_zero_min_one_sub {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    ∑ m ∈ Finset.range N, max (0 : ℝ) (min 1 (u - (m : ℝ))) = min u (N : ℝ) := by
  induction N with
  | zero => simp [min_eq_right hu]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]; push_cast
    rcases le_total u (N : ℝ) with h1 | h1
    · have hsub : u - (N : ℝ) ≤ 0 := by linarith
      rw [min_eq_left h1, min_eq_left (by linarith : u ≤ (N : ℝ) + 1),
        min_eq_right (by linarith : u - (N : ℝ) ≤ 1), max_eq_left hsub, add_zero]
    · rcases le_total u ((N : ℝ) + 1) with h2 | h2
      · rw [min_eq_right h1, min_eq_left h2, min_eq_right (by linarith),
          max_eq_right (by linarith)]; ring
      · rw [min_eq_right h1, min_eq_right h2, min_eq_left (by linarith),
          max_eq_right zero_le_one]

private def gluedSheet (p : ℝ≥0 × ℝ≥0) (ω : SheetSpace) : ℝ :=
  ∑ m ∈ Finset.range (⌊(p.1 : ℝ)⌋₊ + 1),
    unitStripSheet (stripLocalCoord m p.1, p.2) (ω m)

private lemma gluedSheet_eq_sum_range {N : ℕ} {p : ℝ≥0 × ℝ≥0} (hN : (p.1 : ℝ) ≤ (N : ℝ))
    (ω : SheetSpace) :
    gluedSheet p ω =
      ∑ m ∈ Finset.range N, unitStripSheet (stripLocalCoord m p.1, p.2) (ω m) := by
  unfold gluedSheet
  have hle : ⌊(p.1 : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le hN
  by_cases hlt : ⌊(p.1 : ℝ)⌋₊ + 1 ≤ N
  · rw [← Finset.sum_range_add_sum_Ico _ hlt, eq_comm, add_eq_left]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_ge : (⌊(p.1 : ℝ)⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    rw [stripLocalCoord_zero_of_le ((Nat.lt_floor_add_one (p.1 : ℝ)).le.trans hm_ge),
      unitStripSheet_zero_left]
  · rw [show ⌊(p.1 : ℝ)⌋₊ = N by omega, Finset.sum_range_succ, add_eq_left,
      stripLocalCoord_zero_of_le hN, unitStripSheet_zero_left]

private lemma isBrownianSheet_gluedSheet : IsBrownianSheet gluedSheet sheetMeasure where
  isGaussianProcess := ⟨fun J ↦ by
    classical
    have : IsProbabilityMeasure stripMeasure := by unfold stripMeasure; infer_instance
    have : IsProbabilityMeasure sheetMeasure := by unfold sheetMeasure; infer_instance
    let N : ℕ := J.sup (fun p ↦ ⌊(p.1 : ℝ)⌋₊ + 1)
    have hN : ∀ p ∈ J, (p.1 : ℝ) ≤ (N : ℝ) := fun p hp ↦ by
      have h1 : (⌊(p.1 : ℝ)⌋₊ : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun q : ℝ≥0 × ℝ≥0 ↦ ⌊(q.1 : ℝ)⌋₊ + 1) hp
      linarith [Nat.lt_floor_add_one (p.1 : ℝ)]
    let Y (m : Fin N) (ω : SheetSpace) : J → ℝ :=
      fun p ↦ unitStripSheet (stripLocalCoord m.1 p.1.1, p.1.2) (ω m.1)
    have hY_gauss (m : Fin N) : HasGaussianLaw (Y m) sheetMeasure := by
      let Jm : Finset (I × ℝ≥0) := J.image fun p ↦ (stripLocalCoord m.1 p.1, p.2)
      let L : (Jm → ℝ) →L[ℝ] (J → ℝ) :=
        { toFun x p := x ⟨(stripLocalCoord m.1 p.1.1, p.1.2), Finset.mem_image_of_mem _ p.2⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      have h1 := hasGaussianLaw_comp_measurePreserving
        (isGaussianProcess_unitStripSheet.hasGaussianLaw Jm)
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stripMeasure) m.1)
      exact (h1.map L).congr (.of_forall fun _ ↦ rfl)
    have hY_indep : iIndepFun Y sheetMeasure :=
      ((TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ stripMeasure)).precomp (Fin.val_injective (n := N))).comp
        (fun m (w : StripSpace) (p : J) ↦ unitStripSheet (stripLocalCoord m.1 p.1.1, p.1.2) w)
        (fun _ ↦ Measurable.of_eval fun _ ↦ measurable_unitStripSheet _)
    refine (hY_indep.hasGaussianLaw_fun_sum hY_gauss).congr (.of_forall fun ω ↦ ?_)
    ext p
    simp only [Finset.sum_apply, Y]
    change ∑ m : Fin N, unitStripSheet (stripLocalCoord m.1 p.1.1, p.1.2) (ω m.1) =
      gluedSheet p.1 ω
    rw [gluedSheet_eq_sum_range (hN p.1 p.2) ω,
      Fin.sum_univ_eq_sum_range (fun m ↦ unitStripSheet (stripLocalCoord m p.1.1, p.1.2) (ω m))]⟩
  measurable p := by
    unfold gluedSheet
    exact Finset.measurable_sum _ fun m _ ↦
      (measurable_unitStripSheet _).comp (measurable_pi_apply m)
  integral_eval p := by
    have : IsProbabilityMeasure stripMeasure := by unfold stripMeasure; infer_instance
    have : IsProbabilityMeasure sheetMeasure := by unfold sheetMeasure; infer_instance
    unfold gluedSheet
    have hmp (m : ℕ) : MeasurePreserving (Function.eval m) sheetMeasure stripMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stripMeasure) m
    have hint (m : ℕ) : Integrable (fun ω : SheetSpace ↦
        unitStripSheet (stripLocalCoord m p.1, p.2) (ω m)) sheetMeasure :=
      (hasGaussianLaw_comp_measurePreserving
        (X := unitStripSheet (stripLocalCoord m p.1, p.2))
        (isGaussianProcess_unitStripSheet.hasGaussianLaw_eval _) (hmp m)).integrable
    rw [integral_finsetSum _ fun m _ ↦ hint m]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    change ∫ ω, unitStripSheet (stripLocalCoord m p.1, p.2) (ω m) ∂sheetMeasure = 0
    rw [← integral_map (hmp m).measurable.aemeasurable
      (measurable_unitStripSheet _).aestronglyMeasurable, (hmp m).map_eq, integral_unitStripSheet]
  covariance_eval p q := by
    have : IsProbabilityMeasure stripMeasure := by unfold stripMeasure; infer_instance
    have : IsProbabilityMeasure sheetMeasure := by unfold sheetMeasure; infer_instance
    let N : ℕ := max ⌊(p.1 : ℝ)⌋₊ ⌊(q.1 : ℝ)⌋₊ + 1
    have hpN : (p.1 : ℝ) ≤ (N : ℝ) := by
      have h2 : (⌊(p.1 : ℝ)⌋₊ : ℝ) ≤ (max ⌊(p.1 : ℝ)⌋₊ ⌊(q.1 : ℝ)⌋₊ : ℕ) := by
        exact_mod_cast le_max_left ⌊(p.1 : ℝ)⌋₊ ⌊(q.1 : ℝ)⌋₊
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith [Nat.lt_floor_add_one (p.1 : ℝ)]
    have hqN : (q.1 : ℝ) ≤ (N : ℝ) := by
      have h2 : (⌊(q.1 : ℝ)⌋₊ : ℝ) ≤ (max ⌊(p.1 : ℝ)⌋₊ ⌊(q.1 : ℝ)⌋₊ : ℕ) := by
        exact_mod_cast le_max_right ⌊(p.1 : ℝ)⌋₊ ⌊(q.1 : ℝ)⌋₊
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith [Nat.lt_floor_add_one (q.1 : ℝ)]
    have hmp (m : ℕ) : MeasurePreserving (Function.eval m) sheetMeasure stripMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stripMeasure) m
    have hmem (r : ℝ≥0 × ℝ≥0) (m : ℕ) :
        MemLp (fun ω : SheetSpace ↦ unitStripSheet (stripLocalCoord m r.1, r.2) (ω m))
          2 sheetMeasure :=
      (hasGaussianLaw_comp_measurePreserving
        (X := unitStripSheet (stripLocalCoord m r.1, r.2))
        (isGaussianProcess_unitStripSheet.hasGaussianLaw_eval _) (hmp m)).memLp_two
    have hind := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ stripMeasure)
    rw [funext fun ω ↦ gluedSheet_eq_sum_range hpN ω, funext fun ω ↦ gluedSheet_eq_sum_range hqN ω,
      covariance_fun_sum_fun_sum' (fun m _ ↦ hmem p m) (fun m _ ↦ hmem q m)]
    have hinner (m : ℕ) (hm : m ∈ Finset.range N) :
        ∑ m' ∈ Finset.range N,
          cov[fun ω : SheetSpace ↦ unitStripSheet (stripLocalCoord m p.1, p.2) (ω m),
            fun ω : SheetSpace ↦ unitStripSheet (stripLocalCoord m' q.1, q.2) (ω m');
            sheetMeasure] =
        (stripLocalCoord m (min p.1 q.1) : ℝ) * (min p.2 q.2 : ℝ) := by
      rw [Finset.sum_eq_single m]
      · rw [(hmp m).hasLaw.covariance_fun_comp (measurable_unitStripSheet _).aemeasurable
          (measurable_unitStripSheet _).aemeasurable, covariance_unitStripSheet]
        have hmin : min (stripLocalCoord m p.1 : ℝ) (stripLocalCoord m q.1 : ℝ) =
            (stripLocalCoord m (min p.1 q.1) : ℝ) := by
          rcases le_total p.1 q.1 with hle | hle
          · rw [min_eq_left hle,
              min_eq_left (Subtype.coe_le_coe.mpr (stripLocalCoord_mono m hle))]
          · rw [min_eq_right hle,
              min_eq_right (Subtype.coe_le_coe.mpr (stripLocalCoord_mono m hle))]
        rw [hmin]
      · intro m' _ hne
        exact ((hind.indepFun hne.symm).comp (measurable_unitStripSheet _)
          (measurable_unitStripSheet _)).covariance_eq_zero (hmem p m) (hmem q m')
      · exact fun h ↦ absurd hm h
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    change (∑ m ∈ Finset.range N, max (0 : ℝ) (min 1 (min (p.1 : ℝ) (q.1 : ℝ) - (m : ℝ)))) *
      (min p.2 q.2 : ℝ) = _
    rw [sum_max_zero_min_one_sub (le_min p.1.coe_nonneg q.1.coe_nonneg) N,
      min_eq_left ((min_le_left (p.1 : ℝ) (q.1 : ℝ)).trans hpN)]
  continuous ω := by
    rw [continuous_iff_continuousAt]; intro p₀
    set N : ℕ := ⌊(p₀.1 : ℝ)⌋₊ + 2
    let U : Set (ℝ≥0 × ℝ≥0) := Set.Iio (N : ℝ≥0) ×ˢ Set.univ
    have hp₀_mem : p₀ ∈ U := ⟨by
      rw [Set.mem_Iio, ← NNReal.coe_lt_coe]
      change (p₀.1 : ℝ) < ((⌊(p₀.1 : ℝ)⌋₊ + 2 : ℕ) : ℝ)
      push_cast; linarith [Nat.lt_floor_add_one (p₀.1 : ℝ)], Set.mem_univ _⟩
    have hcont_coord (m : ℕ) : Continuous (stripLocalCoord m) :=
      Continuous.subtype_mk
        (continuous_const.max (continuous_const.min (NNReal.continuous_coe.sub continuous_const))) _
    have hcont : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦
        ∑ m ∈ Finset.range N, unitStripSheet (stripLocalCoord m p.1, p.2) (ω m)) :=
      continuous_finsetSum _ fun m _ ↦
        (continuous_unitStripSheet (ω m)).comp
          (((hcont_coord m).comp continuous_fst).prodMk continuous_snd)
    have hEq : Set.EqOn (gluedSheet · ω)
        (fun p ↦ ∑ m ∈ Finset.range N, unitStripSheet (stripLocalCoord m p.1, p.2) (ω m)) U :=
      fun p hp ↦ gluedSheet_eq_sum_range (by exact_mod_cast (Set.mem_Iio.mp hp.1).le) ω
    exact hcont.continuousAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_Iio.prod isOpen_univ).mem_nhds hp₀_mem) hEq)
  zero_left t ω := by rw [gluedSheet_eq_sum_range (N := 0) (by simp) ω]; simp
  zero_right s ω := by
    unfold gluedSheet; exact Finset.sum_eq_zero fun _ _ ↦ unitStripSheet_zero_right _ _

/-- **Existence of a genuine Brownian sheet**: there exist a probability space `(Ω, P)` and a
two-parameter process `W : ℝ≥0 × ℝ≥0 → Ω → ℝ` satisfying `IsBrownianSheet W P` and
`Var[W (1, 1); P] = 1`. -/
theorem exists_isBrownianSheet :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 × ℝ≥0 → Ω → ℝ),
      IsBrownianSheet W P ∧ Var[W (1, 1); P] = 1 := by
  refine ⟨SheetSpace, inferInstance, sheetMeasure, gluedSheet, isBrownianSheet_gluedSheet, ?_⟩
  rw [isBrownianSheet_gluedSheet.variance_eval (1, 1)]; simp

end HorizontalGluing

/-! ### Part 4: Skorohod uniform transport witness on any Brownian sheet -/

section SkorohodWitness

universe u

private lemma iIndepFun_prod_of_iIndepFun
    {Ω₁ Ω₂ ι : Type*} {α β : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω₁} {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    {X : ∀ i, Ω₁ → α i} {Y : ∀ i, Ω₂ → β i}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hX : iIndepFun X P) (hY : iIndepFun Y Q) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ (X i p.1, Y i p.2)) (P.prod Q) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S f hf
  let Z (i : ι) (p : Ω₁ × Ω₂) : α i × β i := (X i p.1, Y i p.2)
  have hZ_meas (i : ι) : Measurable (Z i) :=
    ((hX_meas i).comp measurable_fst).prodMk ((hY_meas i).comp measurable_snd)
  have h_inter_meas : MeasurableSet (⋂ i ∈ S, Z i ⁻¹' f i) :=
    S.measurableSet_biInter fun i hi ↦ (hf i hi).preimage (hZ_meas i)
  let g (i : ι) (a : α i) (b : β i) : ℝ≥0∞ :=
    if hi : i ∈ S then (f i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) else 1
  let H (i : ι) (a : α i) : ℝ≥0∞ := ∫⁻ ω₂, g i a (Y i ω₂) ∂Q
  have hH_meas (i : ι) : Measurable (H i) := by
    by_cases hi : i ∈ S
    · have hg : Measurable (fun q : α i × Ω₂ ↦ g i q.1 (Y i q.2)) := by
        simp only [g, hi, ↓reduceDIte]
        exact measurable_const.indicator
          ((hf i hi).preimage (measurable_fst.prodMk ((hY_meas i).comp measurable_snd)))
      exact hg.lintegral_prod_right'
    · simp only [H, g, hi, ↓reduceDIte, lintegral_const, measure_univ, mul_one]
      exact measurable_const
  have hH_eq (i : ι) (hi : i ∈ S) (ω₁ : Ω₁) :
      H i (X i ω₁) = Q (Prod.mk ω₁ ⁻¹' (Z i ⁻¹' f i)) := by
    have hs : MeasurableSet (Y i ⁻¹' {b | (X i ω₁, b) ∈ f i}) :=
      ((hf i hi).preimage measurable_prodMk_left).preimage (hY_meas i)
    have hind : (fun ω₂ ↦ g i (X i ω₁) (Y i ω₂)) =
        (Y i ⁻¹' {b | (X i ω₁, b) ∈ f i}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω₂
      simp [g, hi, Set.indicator_apply]
    change ∫⁻ ω₂, g i (X i ω₁) (Y i ω₂) ∂Q = _
    rw [hind, lintegral_indicator hs, setLIntegral_one]
    rfl
  have h_slice (ω₁ : Ω₁) :
      Q (Prod.mk ω₁ ⁻¹' ⋂ i ∈ S, Z i ⁻¹' f i) = ∏ i ∈ S, H i (X i ω₁) := by
    have hpre : Prod.mk ω₁ ⁻¹' (⋂ i ∈ S, Z i ⁻¹' f i) =
        ⋂ i ∈ S, Y i ⁻¹' {b | (X i ω₁, b) ∈ f i} := by
      ext ω₂; simp [Z]
    have hs (i : ι) (hi : i ∈ S) : MeasurableSet {b | (X i ω₁, b) ∈ f i} :=
      (hf i hi).preimage measurable_prodMk_left
    rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY) S hs]
    exact Finset.prod_congr rfl fun i hi ↦ (hH_eq i hi ω₁).symm
  have hH_indep : iIndepFun (fun i ω₁ ↦ H i (X i ω₁)) P := hX.comp H hH_meas
  rw [Measure.prod_apply h_inter_meas]
  simp_rw [h_slice]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i ω₁ ↦ H i (X i ω₁)) hH_indep
    (fun i ↦ (hH_meas i).comp (hX_meas i))]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp_rw [hH_eq i hi]
  exact (Measure.prod_apply ((hf i hi).preimage (hZ_meas i))).symm

private abbrev AuxExpSpace : Type := (ℕ × ℕ) → ℕ → ℝ≥0

private def auxExpRate (n : ℕ) : ℝ :=
  if n = 0 then 1 else 2 * (n : ℝ) ^ 2

private lemma auxExpRate_pos (n : ℕ) : 0 < auxExpRate n := by
  unfold auxExpRate
  split_ifs <;> positivity

private def auxExpMeasure : Measure AuxExpSpace :=
  Measure.infinitePi fun p : ℕ × ℕ ↦
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (auxExpRate p.1)

private lemma isProbabilityMeasure_auxExpMeasure : IsProbabilityMeasure auxExpMeasure := by
  have h1 (n : ℕ) : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (auxExpRate n)) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (auxExpRate_pos n)
  unfold auxExpMeasure
  infer_instance

private lemma isBrownianSheet_comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {f : Ω' → Ω}
    (hW : IsBrownianSheet W P) (hf : MeasurePreserving f P' P) :
    IsBrownianSheet (fun p ω' ↦ W p (f ω')) P' where
  isGaussianProcess := ⟨fun J ↦
    (hasGaussianLaw_comp_measurePreserving (hW.isGaussianProcess.hasGaussianLaw J) hf).congr
      (.of_forall fun _ ↦ rfl)⟩
  measurable p := (hW.measurable p).comp hf.measurable
  integral_eval p := by
    change ∫ ω', W p (f ω') ∂P' = 0
    rw [← integral_map hf.measurable.aemeasurable (hW.measurable p).aestronglyMeasurable,
      hf.map_eq]
    exact hW.integral_eval p
  covariance_eval p q := by
    rw [hf.hasLaw.covariance_fun_comp (hW.measurable p).aemeasurable
      (hW.measurable q).aemeasurable]
    exact hW.covariance_eval p q
  continuous ω' := hW.continuous (f ω')
  zero_left t ω' := hW.zero_left t (f ω')
  zero_right s ω' := hW.zero_right s (f ω')

private lemma iIndepFun_auxClock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (n k : ℕ) :
    iIndepFun (fun m (ω' : Ω × AuxExpSpace) ↦ ω'.2 (n, k) m) (P.prod auxExpMeasure) := by
  have : IsProbabilityMeasure auxExpMeasure := isProbabilityMeasure_auxExpMeasure
  have h1 (r : ℕ) : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (auxExpRate r)) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (auxExpRate_pos r)
  have hf_mp : MeasurePreserving (fun ω' : Ω × AuxExpSpace ↦ ω'.2 (n, k)) (P.prod auxExpMeasure)
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (auxExpRate n)) :=
    (measurePreserving_eval_infinitePi
      (fun p : ℕ × ℕ ↦ Measure.infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (auxExpRate p.1))) (n, k)).comp
      MeasureTheory.measurePreserving_snd
  have hind := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (auxExpRate n))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hpre : (⋂ m ∈ S, (fun ω' : Ω × AuxExpSpace ↦ ω'.2 (n, k) m) ⁻¹' sets m) =
      (fun ω' : Ω × AuxExpSpace ↦ ω'.2 (n, k)) ⁻¹'
        (⋂ m ∈ S, (fun x : ℕ → ℝ≥0 ↦ x m) ⁻¹' sets m) := by
    ext ω'; simp
  have hms : MeasurableSet (⋂ m ∈ S, (fun x : ℕ → ℝ≥0 ↦ x m) ⁻¹' sets m) :=
    S.measurableSet_biInter fun m hm ↦ (hsets m hm).preimage (measurable_pi_apply m)
  rw [hpre, hf_mp.measure_preimage hms.nullMeasurableSet, hind S hsets]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  exact (hf_mp.measure_preimage
    ((hsets m hm).preimage (measurable_pi_apply m)).nullMeasurableSet).symm

private lemma hasLaw_auxClock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (k m : ℕ) :
    HasLaw (fun ω' : Ω × AuxExpSpace ↦ (ω'.2 (n, k) m : ℝ))
      (expMeasure (2 * (n : ℝ) ^ 2)) (P.prod auxExpMeasure) := by
  have : IsProbabilityMeasure auxExpMeasure := isProbabilityMeasure_auxExpMeasure
  have h1 (r : ℕ) : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (auxExpRate r)) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (auxExpRate_pos r)
  have hrate : auxExpRate n = 2 * (n : ℝ) ^ 2 := by simp [auxExpRate, hn.ne']
  have hf_mp : MeasurePreserving (fun ω' : Ω × AuxExpSpace ↦ ω'.2 (n, k) m)
      (P.prod auxExpMeasure) (TauCeti.Probability.nnrealExpMeasure (2 * (n : ℝ) ^ 2)) := by
    have hmp₁ := measurePreserving_eval_infinitePi
      (fun p : ℕ × ℕ ↦ Measure.infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (auxExpRate p.1))) (n, k)
    have hmp₂ := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (auxExpRate n)) m
    rw [← hrate]
    exact (hmp₂.comp hmp₁).comp MeasureTheory.measurePreserving_snd
  have hg_meas : Measurable (fun ω' : Ω × AuxExpSpace ↦ ω'.2 (n, k) m) := hf_mp.measurable
  refine ⟨(measurable_coe_nnreal_real.comp hg_meas).aemeasurable, ?_⟩
  change (P.prod auxExpMeasure).map
      (((↑) : ℝ≥0 → ℝ) ∘ fun ω' : Ω × AuxExpSpace ↦ ω'.2 (n, k) m) = _
  rw [← Measure.map_map measurable_coe_nnreal_real hg_meas, hf_mp.map_eq,
    TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure (2 * (n : ℝ) ^ 2)] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (2 * (n : ℝ) ^ 2)] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

private lemma indepFun_rescaledStripBM_auxClock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P)
    (lam : ℝ) (n k : ℕ) :
    IndepFun (fun (ω' : Ω × AuxExpSpace) (t : ℝ≥0) ↦
        rescaledStripBM (fun p ω'' ↦ W p ω''.1) lam n k t ω')
      (fun (ω' : Ω × AuxExpSpace) (m : ℕ) ↦ ω'.2 (n, k) m) (P.prod auxExpMeasure) := by
  have : IsProbabilityMeasure auxExpMeasure := isProbabilityMeasure_auxExpMeasure
  have hfst : IndepFun (Prod.fst : Ω × AuxExpSpace → Ω) (Prod.snd : Ω × AuxExpSpace → AuxExpSpace)
      (P.prod auxExpMeasure) := indepFun_prod measurable_id measurable_id
  have hm₁ : Measurable (fun (ω : Ω) (t : ℝ≥0) ↦ rescaledStripBM W lam n k t ω) :=
    measurable_pi_iff.mpr fun t ↦ hW.measurable_rescaledStripBM lam n k t
  have hm₂ : Measurable (fun (ω₂ : AuxExpSpace) (m : ℕ) ↦ ω₂ (n, k) m) :=
    measurable_pi_iff.mpr fun m ↦ (measurable_pi_apply m).comp (measurable_pi_apply (n, k))
  have heq : (fun (ω' : Ω × AuxExpSpace) (t : ℝ≥0) ↦
      rescaledStripBM (fun p ω'' ↦ W p ω''.1) lam n k t ω') =
      fun (ω' : Ω × AuxExpSpace) (t : ℝ≥0) ↦ rescaledStripBM W lam n k t ω'.1 := by
    ext ω' t
    simp only [rescaledStripBM_apply, stripIncrement_apply]
  rw [heq]
  exact hfst.comp hm₁ hm₂

private lemma measurable_skorohodPair (n : ℕ) (hn : n ≠ 0) :
    Measurable (fun (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0)) (t : ℝ≥0) ↦
      (p.1 t, skorohodTransport n (fun u q ↦ evalCont q.1 u) (fun m q ↦ q.2 m) t p)) := by
  let W₀ : ℝ≥0 → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → ℝ := fun t q ↦ evalCont q.1 t
  let τ₀ : ℕ → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → ℝ≥0 := fun m q ↦ q.2 m
  have hinc₀ (m : ℕ) : Measurable (skorohodIncrement W₀ τ₀ m) := by
    have harr (j : ℕ) : Measurable (TauCeti.Probability.arrival τ₀ j) :=
      TauCeti.Probability.measurable_arrival (fun i ↦ (measurable_pi_apply i).comp measurable_snd) j
    have heq : skorohodIncrement W₀ τ₀ m = fun p ↦
        evalCont p.1 (TauCeti.Probability.arrival τ₀ (m + 1) p) -
          evalCont p.1 (TauCeti.Probability.arrival τ₀ m p) := by
      ext p
      simp only [skorohodIncrement_apply, skorohodArrival_apply]
      rfl
    rw [heq]
    exact (measurable_evalCont.comp (measurable_fst.prodMk (harr (m + 1)))).sub
      (measurable_evalCont.comp (measurable_fst.prodMk (harr m)))
  have hsig₀ (m : ℕ) : Measurable (skorohodSign W₀ τ₀ m) := by
    have heq : skorohodSign W₀ τ₀ m =
        fun p ↦ if skorohodIncrement W₀ τ₀ m p < 0 then true else false := by
      ext p; simp [skorohodSign_apply]
    rw [heq]
    exact Measurable.ite (measurableSet_lt (hinc₀ m) measurable_const)
      measurable_const measurable_const
  have hdur₀ (m : ℕ) : Measurable (skorohodDuration n W₀ τ₀ m) := by
    simp_rw [funext (skorohodDuration_apply n W₀ τ₀ m)]
    exact measurable_real_toNNReal.comp
      ((continuous_abs.measurable.comp (hinc₀ m)).div_const (n : ℝ))
  refine measurable_pi_iff.mpr fun t ↦ ((measurable_pi_apply t).comp measurable_fst).prodMk ?_
  have htr :
      skorohodTransport n (fun u q ↦ evalCont q.1 u) (fun m q ↦ q.2 m) t =
        piecewiseTransport n (skorohodSign W₀ τ₀) (skorohodDuration n W₀ τ₀) (t : ℝ) := by
    ext p
    change skorohodTransport n W₀ τ₀ t p = _
    simp only [skorohodTransport_apply, hn, ↓reduceIte]
  rw [htr]
  exact measurable_piecewiseTransport n hsig₀ hdur₀ (t : ℝ)

/-- Given any Brownian sheet `W` under `P` and any `λ > 0`, adjoining an independent sequence of
`Exp(2 n^2)` clocks realizes a measure-preserving extension `(Ω', P', proj)` carrying the
pulled-back Brownian sheet and a Skorohod uniform transport approximation family `wtWn` satisfying
`IsUniformTransportApprox` (`(H1)–(H3)` and `HasUniformTransportLaw`). -/
theorem exists_isUniformTransportApprox_of_isBrownianSheet {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (proj : Ω' → Ω)
      (wtWn : ℕ → ℕ → ℝ≥0 → Ω' → ℝ),
      MeasurePreserving proj P' P ∧
      IsBrownianSheet (fun p ω' ↦ W p (proj ω')) P' ∧
      IsUniformTransportApprox (fun p ω' ↦ W p (proj ω')) wtWn lam P' := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have : IsProbabilityMeasure auxExpMeasure := isProbabilityMeasure_auxExpMeasure
  have h1 (r : ℕ) : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure (auxExpRate r)) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (auxExpRate_pos r)
  let Ω' : Type u := Ω × AuxExpSpace
  let P' : Measure Ω' := P.prod auxExpMeasure
  have : IsProbabilityMeasure P' := inferInstance
  let proj : Ω' → Ω := Prod.fst
  have hproj : MeasurePreserving proj P' P := MeasureTheory.measurePreserving_fst
  let W' : ℝ≥0 × ℝ≥0 → Ω' → ℝ := fun p ω' ↦ W p (proj ω')
  have hW' : IsBrownianSheet W' P' := isBrownianSheet_comp_measurePreserving hW hproj
  let τ : ℕ → ℕ → ℕ → Ω' → ℝ≥0 := fun n k m ω' ↦ ω'.2 (n, k) m
  let wtWn : ℕ → ℕ → ℝ≥0 → Ω' → ℝ :=
    fun n k t ω' ↦ skorohodTransport n (rescaledStripBM W' lam n k) (τ n k) t ω'
  have hτ_meas (n k m : ℕ) : Measurable (τ n k m) :=
    (measurable_pi_apply m).comp ((measurable_pi_apply (n, k)).comp measurable_snd)
  have h1_indep (n : ℕ) :
      iIndepFun (fun (k : {k : ℕ // 1 ≤ k ∧ k ≤ stripCount lam n}) ω' (t : ℝ≥0) ↦
        (rescaledStripBM W' lam n k.1 t ω', wtWn n k.1 t ω')) P' := by
    by_cases hn : n = 0
    · subst hn
      have hL0 : stripCount lam 0 = 0 := by
        rw [stripCount_def, Nat.cast_zero, Real.zero_rpow hlam.ne', Nat.floor_zero]
      have : IsEmpty {k : ℕ // 1 ≤ k ∧ k ≤ stripCount lam 0} := ⟨fun k ↦ by omega⟩
      rw [iIndepFun_iff]; intro s _ _; simp [Finset.eq_empty_of_isEmpty s]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let K := {k : ℕ // 1 ≤ k ∧ k ≤ stripCount lam n}
      let X (k : K) (ω : Ω) (u : ℝ≥0) : ℝ := rescaledStripBM W lam n k.1 u ω
      let Y (k : K) (ω₂ : AuxExpSpace) : ℕ → ℝ≥0 := ω₂ (n, k.1)
      have hX_meas (k : K) : Measurable (X k) :=
        measurable_pi_iff.mpr fun u ↦ hW.measurable_rescaledStripBM lam n k.1 u
      have hY_meas (k : K) : Measurable (Y k) := measurable_pi_apply (n, k.1)
      let embX : K → {k : ℕ // 1 ≤ k} := fun k ↦ ⟨k.1, k.2.1⟩
      have hembX : Function.Injective embX := fun _ _ h ↦
        Subtype.ext (congrArg (fun x : {k : ℕ // 1 ≤ k} ↦ x.1) h)
      have hX_ind : iIndepFun X P :=
        (hW.iIndepFun_rescaledStripBM lam hn_pos).precomp hembX
      let embY : K → ℕ × ℕ := fun k ↦ (n, k.1)
      have hembY : Function.Injective embY := fun _ _ h ↦
        Subtype.ext (congrArg Prod.snd h)
      have hY_ind : iIndepFun Y auxExpMeasure :=
        (TauCeti.Probability.iIndepFun_eval_infinitePi _).precomp hembY
      have hXY := iIndepFun_prod_of_iIndepFun hX_meas hY_meas hX_ind hY_ind
      let Φ : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) → (ℝ≥0 → ℝ × ℝ) := fun p t ↦
        (p.1 t, skorohodTransport n (fun u q ↦ evalCont q.1 u) (fun m q ↦ q.2 m) t p)
      have hcomp := hXY.comp (fun _ ↦ Φ) (fun _ ↦ measurable_skorohodPair n hn)
      refine hcomp.congr fun k ↦ Eventually.of_forall fun ω' ↦ ?_
      ext t
      · simp only [Function.comp_apply, Φ, X, rescaledStripBM_apply, stripIncrement_apply, W',
          proj]
      · dsimp only [Function.comp_apply, Φ, wtWn]
        have harr (m : ℕ) :
            TauCeti.Probability.arrival (fun m q ↦ q.2 m) m (X k ω'.1, Y k ω'.2) =
              TauCeti.Probability.arrival (τ n k.1) m ω' := by
          simp only [TauCeti.Probability.arrival_def, Y, τ]
        have hres (u : ℝ≥0) : X k ω'.1 u = rescaledStripBM W' lam n k.1 u ω' := by
          simp only [X, rescaledStripBM_apply, stripIncrement_apply, W', proj]
        have hX_cont : Continuous (X k ω'.1) := hW.continuous_rescaledStripBM lam n k.1 ω'.1
        have hinc (m : ℕ) :
            skorohodIncrement (fun u q ↦ evalCont q.1 u) (fun m q ↦ q.2 m) m
                (X k ω'.1, Y k ω'.2) =
              skorohodIncrement (rescaledStripBM W' lam n k.1) (τ n k.1) m ω' := by
          rw [skorohodIncrement_apply, skorohodIncrement_apply, skorohodArrival_apply,
            skorohodArrival_apply, skorohodArrival_apply, skorohodArrival_apply, harr, harr]
          dsimp only
          rw [evalCont_eq_of_continuous hX_cont, evalCont_eq_of_continuous hX_cont, hres, hres]
        have hsig (m : ℕ) :
            skorohodSign (fun u q ↦ evalCont q.1 u) (fun m q ↦ q.2 m) m (X k ω'.1, Y k ω'.2) =
              skorohodSign (rescaledStripBM W' lam n k.1) (τ n k.1) m ω' := by
          simp only [skorohodSign_apply, hinc]
        have hdur (m : ℕ) :
            skorohodDuration n (fun u q ↦ evalCont q.1 u) (fun m q ↦ q.2 m) m
                (X k ω'.1, Y k ω'.2) =
              skorohodDuration n (rescaledStripBM W' lam n k.1) (τ n k.1) m ω' := by
          simp only [skorohodDuration_apply, hinc]
        simp only [skorohodTransport_apply, hn, ↓reduceIte, piecewiseTransport_apply]
        congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        have harr2 (m : ℕ) :
            TauCeti.Probability.arrival (skorohodDuration n (fun u q ↦ evalCont q.1 u)
              (fun m q ↦ q.2 m)) m (X k ω'.1, Y k ω'.2) =
              TauCeti.Probability.arrival (skorohodDuration n (rescaledStripBM W' lam n k.1)
                (τ n k.1)) m ω' := by
          simp only [TauCeti.Probability.arrival_def, hdur]
        have hrc :
            TauCeti.Probability.renewalCountNat (skorohodDuration n (fun u q ↦ evalCont q.1 u)
              (fun m q ↦ q.2 m)) r.toNNReal (X k ω'.1, Y k ω'.2) =
              TauCeti.Probability.renewalCountNat (skorohodDuration n (rescaledStripBM W' lam n k.1)
                (τ n k.1)) r.toNNReal ω' := by
          have harr2_fun :
              (fun m ↦ TauCeti.Probability.arrival
                (skorohodDuration n (fun u q ↦ evalCont q.1 u) (fun m q ↦ q.2 m)) m
                (X k ω'.1, Y k ω'.2)) =
                fun m ↦ TauCeti.Probability.arrival
                  (skorohodDuration n (rescaledStripBM W' lam n k.1) (τ n k.1)) m ω' :=
            funext harr2
          simp_rw [TauCeti.Probability.renewalCountNat_def,
            TauCeti.Probability.renewalCount_def]
          rw [harr2_fun]
          simp only [harr2]
        rw [hrc, hsig]
  refine ⟨Ω', inferInstance, P', proj, wtWn, hproj, hW', ?_⟩
  refine
    { measurable_approx := fun n k t ↦
        measurable_skorohodTransport n (hW'.measurable_rescaledStripBM lam n k)
          (hW'.continuous_rescaledStripBM lam n k) (hτ_meas n k) t
      continuous_approx := fun n k ω' ↦ continuous_skorohodTransport n _ _ ω'
      h1_indep := h1_indep
      h1_ident := fun n k hk1 hkL ↦ by
        have hn_pos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          have hL0 : stripCount lam 0 = 0 := by
            rw [stripCount_def, Nat.cast_zero, Real.zero_rpow hlam.ne', Nat.floor_zero]
          omega
        exact identDistrib_pair_skorohodTransport
          (hW'.isBrownianReal_rescaledStripBM lam hn_pos hk1)
          (hW'.measurable_rescaledStripBM lam n k) (hW'.continuous_rescaledStripBM lam n k)
          (iIndepFun_auxClock n k) (fun hn' m ↦ hasLaw_auxClock hn' k m)
          (indepFun_rescaledStripBM_auxClock hW lam n k)
          (hW'.isBrownianReal_rescaledStripBM lam hn_pos le_rfl)
          (hW'.measurable_rescaledStripBM lam n 1) (hW'.continuous_rescaledStripBM lam n 1)
          (iIndepFun_auxClock n 1) (fun hn' m ↦ hasLaw_auxClock hn' 1 m)
          (indepFun_rescaledStripBM_auxClock hW lam n 1)
      h2_mean := fun n k hk1 _ t ht ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp [wtWn]
        · exact integral_skorohodTransport_eq_zero
            (hW'.isBrownianReal_rescaledStripBM lam hn_pos hk1)
            (hW'.measurable_rescaledStripBM lam n k) (hW'.continuous_rescaledStripBM lam n k)
            (hτ_meas n k) (iIndepFun_auxClock n k) (fun hn' m ↦ hasLaw_auxClock hn' k m)
            (indepFun_rescaledStripBM_auxClock hW lam n k) ht
      h2_bound := fun n k _ _ ↦
        Eventually.of_forall fun ω' t ht ↦ abs_skorohodTransport_le n _ _ ht ω'
      h2_lipschitz := fun n k _ _ ↦
        Eventually.of_forall fun ω' t t' _ _ ↦ abs_skorohodTransport_sub_le n _ _ t t' ω'
      h3_rate := fun q hq ↦ by
        obtain ⟨α_q, n_q, hα_pos, hn3, hrate⟩ := prob_sup_abs_skorohodTransport_sub_gt_le q hq
        refine ⟨α_q, n_q, hα_pos, hn3, fun n hn k hk1 _ ↦ ?_⟩
        have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (hn3.trans hn)
        simp only [stripApproxError_apply]
        exact hrate n hn (hW'.isBrownianReal_rescaledStripBM lam hn_pos hk1)
          (hW'.measurable_rescaledStripBM lam n k) (hW'.continuous_rescaledStripBM lam n k)
          (hτ_meas n k) (iIndepFun_auxClock n k) (fun m ↦ hasLaw_auxClock hn_pos k m)
          (indepFun_rescaledStripBM_auxClock hW lam n k)
      hasUniformTransportLaw := fun n k hk1 _ ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · have hzero : wtWn 0 k = fun _ _ ↦ 0 := by
            ext t ω'; simp [wtWn]
          rw [hzero]
          exact hasUniformTransportLawOnHalfLine_zero.hasUniformTransportLaw
        · exact hasUniformTransportLaw_skorohodTransport
            (hW'.isBrownianReal_rescaledStripBM lam hn_pos hk1)
            (hW'.measurable_rescaledStripBM lam n k) (hW'.continuous_rescaledStripBM lam n k)
            (hτ_meas n k) (iIndepFun_auxClock n k) (fun hn' m ↦ hasLaw_auxClock hn' k m)
            (indepFun_rescaledStripBM_auxClock hW lam n k) }

/-- **Joint non-vacuity witness for `IsBrownianSheet` and `IsUniformTransportApprox`**:
for every `λ > 0`, there exist a probability space `(Ω, P)`, a genuine Brownian sheet `W` with
`Var[W (1, 1); P] = 1`, and a family `wtWn` of genuine uniform transport processes realizing
`(H1)–(H3)` and `HasUniformTransportLaw`. -/
theorem exists_isBrownianSheet_and_isUniformTransportApprox {lam : ℝ} (hlam : 0 < lam) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ),
      IsBrownianSheet W P ∧ Var[W (1, 1); P] = 1 ∧ IsUniformTransportApprox W wtWn lam P := by
  obtain ⟨Ω, _, P, W, hW, _⟩ := exists_isBrownianSheet
  obtain ⟨Ω', _, P', proj, wtWn, _, hW', happrox⟩ :=
    exists_isUniformTransportApprox_of_isBrownianSheet hW hlam
  have hvar' : Var[(fun ω' ↦ W (1, 1) (proj ω')); P'] = 1 := by
    rw [hW'.variance_eval (1, 1)]; simp
  exact ⟨Ω', inferInstance, P', fun p ω' ↦ W p (proj ω'), wtWn, hW', hvar', happrox⟩

end SkorohodWitness

end Papers.arxiv_2610_23347
