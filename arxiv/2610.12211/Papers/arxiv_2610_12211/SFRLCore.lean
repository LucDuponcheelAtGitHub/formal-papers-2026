module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Alphabet Strong Functional Representation Lemma

Proves the finite-alphabet Strong Functional Representation Lemma (`sfrl_finite`, matching
Li & El Gamal 2018, Theorem 1) strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- Order-statistics functional representation on a finite product of unit-rate exponential laws
  (`Measure.pi (fun _ ↦ expMeasure 1)`), with closed-form Fubini bounds on the marginal
  probabilities and conditional expected rank `E[K | Θ = θ, L = ℓ] ≤ 1 + W(ℓ | θ) / μ(ℓ)`.
- Zeta-prior KL bound (`discreteKLDiv_nonneg` against `k^{-(1 + α)} / Z`) yielding
  `H_2(L | V) ≤ I(Θ; L) + log_2(I(Θ; L) + 1) + 2 / log 2 + 1`.
- Carathéodory discretization (`eq_pos_convex_span_of_mem_convexHull`) reducing the auxiliary
  alphabet `V` to cardinality `|V| ≤ |Θ|(|L| - 1) + 2`.
- Perturbation limit extending `sfrl_finite` to arbitrary priors `q : PMF Θ`, plus the
  conditional mutual-information decomposition
  `sfrlCondEntropy_eq_channelMutualInfo_add_condMutualInfo` and `sfrl_finite_condMI`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2610_12211

section PublicAPI

/-- Base-2 conditional entropy $H_2(g(\Theta, V) \mid V) =
\sum_v p_V(v) H_2(g(\cdot, v)_\# q)$ in bits when $V$ is independent of $\Theta$. -/
def sfrlCondEntropy {Θ V L : Type*} [Fintype V] [Fintype L]
    (q : PMF Θ) (pV : PMF V) (g : Θ → V → L) : ℝ :=
  ∑ v : V, (pV v).toReal * pmfEntropyBase 2 (q.map fun θ ↦ g θ v)

lemma sfrlCondEntropy_def {Θ V L : Type*} [Fintype V] [Fintype L]
    (q : PMF Θ) (pV : PMF V) (g : Θ → V → L) :
    sfrlCondEntropy q pV g =
      ∑ v : V, (pV v).toReal * pmfEntropyBase 2 (q.map fun θ ↦ g θ v) := by rfl

lemma sfrlCondEntropy_nonneg {Θ V L : Type*} [Fintype V] [Fintype L]
    (q : PMF Θ) (pV : PMF V) (g : Θ → V → L) : 0 ≤ sfrlCondEntropy q pV g := by
  rw [sfrlCondEntropy_def]
  exact sum_nonneg fun v _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfEntropyBase_nonneg _ _)

lemma pmf_map_toReal_eq {V L : Type*} [Fintype V] [DecidableEq L]
    (pV : PMF V) (g : V → L) (ℓ : L) :
    (pV.map g ℓ).toReal = ∑ v : V with g v = ℓ, (pV v).toReal := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun v _ ↦ by split_ifs <;> simp [pV.apply_ne_top], sum_filter]
  exact sum_congr rfl fun v _ ↦ by by_cases h : g v = ℓ <;> [simp [h]; simp [h, Ne.symm h]]

end PublicAPI

section ElementaryHelpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_lt_one : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]

private lemma two_div_log_two_add_one_lt_four : 2 / Real.log 2 + 1 < 4 := by
  have h1 := div_lt_div_of_pos_left (a := (2 : ℝ)) (by norm_num) (by norm_num) Real.log_two_gt_d9
  linarith

private lemma toReal_pos_of_ne_zero {α : Type*} {p : PMF α} {x : α} (hx : p x ≠ 0) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos hx (p.apply_ne_top x)

private lemma pmfEntropyBase_map_le {X Y : Type*} [Fintype X] [Fintype Y] (D : ℕ)
    (p : PMF X) (f : X → Y) :
    pmfEntropyBase D (p.map f) ≤ pmfEntropyBase D p := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def]
  rcases eq_or_ne D 0 with rfl | _
  · simp
  · exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le p f) (Real.log_natCast_nonneg D)

private lemma r_mul_logb_one_add_le {r : ℝ} (hr : 0 < r) :
    r * Real.logb 2 (1 + r) ≤ r * Real.logb 2 r + 1 / Real.log 2 := by
  have hdiv : Real.log ((1 + r) / r) ≤ 1 / r :=
    (Real.log_le_sub_one_of_pos (div_pos (by positivity) hr)).trans_eq
      (by field_simp [hr.ne']; ring)
  have hmul : r * Real.log ((1 + r) / r) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hdiv hr.le).trans_eq (by field_simp [hr.ne'])
  rw [Real.log_div (by positivity) hr.ne', mul_sub] at hmul
  rw [Real.logb, Real.logb, mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le

private lemma sum_logb_le_logb_sum {ι : Type*} (s : Finset ι) {p : ι → ℝ} {a : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (ha : ∀ i ∈ s, 0 < a i) :
    ∑ i ∈ s, p i * Real.logb 2 (a i) ≤ Real.logb 2 (∑ i ∈ s, p i * a i) := by
  let M : ℝ := ∑ i ∈ s, p i * a i
  have hMpos : 0 < M := by
    by_contra hMle
    have hsum0 : ∑ i ∈ s, p i * a i = 0 :=
      le_antisymm (not_lt.mp hMle) (sum_nonneg fun i hi ↦ mul_nonneg (hp0 i hi) (ha i hi).le)
    have hzero := (sum_eq_zero_iff_of_nonneg fun i hi ↦
      mul_nonneg (hp0 i hi) (ha i hi).le).mp hsum0
    have hpzero : ∀ i ∈ s, p i = 0 := fun i hi ↦
      (mul_eq_zero.mp (hzero i hi)).resolve_right (ha i hi).ne'
    rw [sum_eq_zero hpzero] at hp1; linarith
  have hsum : ∑ i ∈ s, p i * (Real.log (a i) - Real.log M) ≤ ∑ i ∈ s, p i * (a i / M - 1) :=
    sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (by
      rw [← Real.log_div (ha i hi).ne' hMpos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (ha i hi) hMpos)) (hp0 i hi)
  have hlhs : ∑ i ∈ s, p i * (Real.log (a i) - Real.log M) =
      (∑ i ∈ s, p i * Real.log (a i)) - Real.log M := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
  have hrhs : ∑ i ∈ s, p i * (a i / M - 1) = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, ← mul_div_assoc, ← sum_div]
    change M / M - ∑ i ∈ s, p i = 0; rw [div_self hMpos.ne', hp1, sub_self]
  simp_rw [Real.logb, ← mul_div_assoc, ← sum_div]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le

private lemma sum_inv_pow_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ k ∈ range N, ((k : ℝ) + 1) ^ (-(1 + α)) ≤ 1 + 1 / α := by
  cases N with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, zero_add, Real.one_rpow]
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    have ha_le : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by dsimp [a]; push_cast; linarith
    have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp [a]; positivity
    have hint_k : ∀ k : ℕ,
        IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 + α))) volume (a k) (a (k + 1)) := fun k ↦ by
      refine ContinuousOn.intervalIntegrable
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_)
      rw [Set.uIcc_of_le (ha_le k)] at ht
      exact Or.inl ((ha_pos k).trans_le ht.1).ne'
    have hstep : ∀ k ∈ range n, (a (k + 1)) ^ (-(1 + α)) ≤
        ∫ t in a k..a (k + 1), t ^ (-(1 + α)) := fun k _ ↦ by
      have hdiff : a (k + 1) - a k = 1 := by dsimp [a]; push_cast; ring
      have hconst : (a (k + 1)) ^ (-(1 + α)) =
          ∫ _ in a k..a (k + 1), (a (k + 1)) ^ (-(1 + α)) := by
        rw [intervalIntegral.integral_const, hdiff, smul_eq_mul, one_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (ha_le k) intervalIntegrable_const (hint_k k)
        fun t ht ↦ Real.rpow_le_rpow_of_nonpos ((ha_pos k).trans_le ht.1) ht.2 (by linarith)
    have hcomb : ∑ k ∈ range n, ∫ t in a k..a (k + 1), t ^ (-(1 + α)) =
        ∫ t in a 0..a n, t ^ (-(1 + α)) :=
      intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hint_k k)
    have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (a 0) (a n) := by
      rw [Set.uIcc_of_le (by dsimp [a]; simp : a 0 ≤ a n)]
      exact fun hmem ↦ by linarith [hmem.1, ha_pos 0]
    have hrpow : ∫ t in a 0..a n, t ^ (-(1 + α)) = ((a n) ^ (-α) - 1) / (-α) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩), show -(1 + α) + 1 = -α by ring]
      simp [a]
    have hrpow_le : ((a n) ^ (-α) - 1) / (-α) ≤ 1 / α := by
      have hnn : 0 ≤ (a n) ^ (-α) := Real.rpow_nonneg (ha_pos n).le _
      rw [show ((a n) ^ (-α) - 1) / (-α) = (1 - (a n) ^ (-α)) / α by field_simp [hα.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    have hsum_le : ∑ k ∈ range n, (((k + 1 : ℕ) : ℝ) + 1) ^ (-(1 + α)) ≤ 1 / α :=
      (sum_le_sum hstep).trans (by rw [hcomb, hrpow]; exact hrpow_le)
    linarith

private lemma pmfEntropyBase_le_logb_plus_of_sum_logb_le {N : ℕ} [NeZero N]
    (P : PMF (Fin N)) {I : ℝ} (hI : 0 ≤ I)
    (hlog : ∑ k : Fin N, (P k).toReal * Real.logb 2 ((k : ℝ) + 1) ≤ I + 1 / Real.log 2) :
    pmfEntropyBase 2 P ≤ I + Real.logb 2 (I + 1) + (2 / Real.log 2 + 1) := by
  let α : ℝ := 1 / (I + 1)
  have hα : 0 < α := div_pos one_pos (by linarith)
  let wQ : Fin N → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-(1 + α))
  have hwQ_pos : ∀ k, 0 < wQ k := fun k ↦ Real.rpow_pos_of_pos (by positivity) _
  let Z : ℝ := ∑ k : Fin N, wQ k
  have hZ_pos : 0 < Z := lt_of_lt_of_le (hwQ_pos ⟨0, NeZero.pos N⟩)
    (single_le_sum (fun k _ ↦ (hwQ_pos k).le) (Finset.mem_univ (⟨0, NeZero.pos N⟩ : Fin N)))
  have hZ_le : Z ≤ I + 2 := by
    have hsum : Z = ∑ k ∈ range N, ((k : ℝ) + 1) ^ (-(1 + α)) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 + α))) N
    have hinv : 1 + 1 / α = I + 2 := by dsimp [α]; field_simp [(by linarith : I + 1 ≠ 0)]; ring
    linarith [sum_inv_pow_le hα N]
  let Q : PMF (Fin N) := PMF.ofFintype (fun k ↦ ENNReal.ofReal (wQ k / Z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ div_nonneg (hwQ_pos k).le hZ_pos.le,
      ← sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one])
  have hQ_toReal : ∀ k : Fin N, (Q k).toReal = wQ k / Z := fun k ↦ by
    simp only [Q, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (hwQ_pos k).le hZ_pos.le)]
  have hkl : 0 ≤ discreteKLDiv (fun k ↦ (P k).toReal) (fun k ↦ (Q k).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      P.sum_toReal_eq_one Q.sum_toReal_eq_one fun k hk0 ↦ by
        rw [hQ_toReal] at hk0; exact absurd hk0 (div_pos (hwQ_pos k) hZ_pos).ne'
  rw [discreteKLDiv_eq_sum] at hkl
  have hkl_bits : 0 ≤ ∑ k : Fin N, (P k).toReal * Real.logb 2 ((P k).toReal / (Q k).toReal) := by
    have h1 := div_nonneg hkl log_two_pos.le
    rw [sum_div] at h1
    exact h1.trans_eq (sum_congr rfl fun k _ ↦ by rw [Real.logb, mul_div_assoc])
  have hterm : ∀ k : Fin N,
      (P k).toReal * Real.logb 2 ((P k).toReal / (Q k).toReal) =
        -(Real.negMulLog (P k).toReal / Real.log 2) +
          (1 + α) * ((P k).toReal * Real.logb 2 ((k : ℝ) + 1)) +
          (P k).toReal * Real.logb 2 Z := fun k ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P k)) with hP0 | hPpos
    · rw [← hP0]; simp
    · have hQk_pos : 0 < (Q k).toReal := by rw [hQ_toReal]; exact div_pos (hwQ_pos k) hZ_pos
      have hlog_Q : Real.log (Q k).toReal = -(1 + α) * Real.log ((k : ℝ) + 1) - Real.log Z := by
        rw [hQ_toReal, Real.log_div (hwQ_pos k).ne' hZ_pos.ne']
        dsimp [wQ]; rw [Real.log_rpow (by positivity)]
      rw [Real.logb, Real.logb, Real.logb, Real.log_div hPpos.ne' hQk_pos.ne', hlog_Q,
        Real.negMulLog_def]; ring
  simp_rw [hterm, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← sum_mul, P.sum_toReal_eq_one,
    one_mul, ← sum_div] at hkl_bits
  have hEnt : pmfEntropyBase 2 P ≤ (1 + α) * (I + 1 / Real.log 2) + Real.logb 2 Z := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat]
    have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1 + α)
    linarith
  have h1 : 1 ≤ 1 / Real.log 2 := (one_le_div log_two_pos).mpr log_two_lt_one.le
  have hfrac : (I + 1 / Real.log 2) / (I + 1) ≤ 1 / Real.log 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have halpha_mul : (1 + α) * (I + 1 / Real.log 2) ≤ I + 2 / Real.log 2 := by
    have hexp : (1 + α) * (I + 1 / Real.log 2) =
        I + 1 / Real.log 2 + (I + 1 / Real.log 2) / (I + 1) := by dsimp [α]; ring
    have h2 : 1 / Real.log 2 + 1 / Real.log 2 = 2 / Real.log 2 := by ring
    linarith
  have hlogZ : Real.logb 2 Z ≤ Real.logb 2 (I + 1) + 1 := by
    have hdiv : Real.log Z / Real.log 2 ≤ (Real.log 2 + Real.log (I + 1)) / Real.log 2 := by
      refine div_le_div_of_nonneg_right ?_ log_two_pos.le
      exact (Real.log_le_log hZ_pos (by linarith)).trans_eq
        (Real.log_mul (by norm_num) (by linarith))
    rw [Real.logb, Real.logb]; rw [add_div, div_self log_two_pos.ne'] at hdiv; linarith
  linarith

end ElementaryHelpers

section OrderStatsRace

private lemma measureReal_insert_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (x : α) (s : Set α) (hx : μ {x} = 0) :
    μ (insert x s) = μ s := by
  refine le_antisymm ?_ (measure_mono (Set.subset_insert x s))
  rw [Set.insert_eq]; exact (measure_union_le {x} s).trans_eq (by rw [hx, zero_add])

private lemma measureReal_Iio_expMeasure_one {c : ℝ} (hc : 0 ≤ c) :
    (expMeasure 1).real (Set.Iio c) = 1 - Real.exp (-c) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hci : Set.Ici c = insert c (Set.Ioi c) := by ext x; simp [Set.mem_Ici, le_iff_eq_or_lt]
  have heq : (expMeasure 1).real (Set.Ici c) = (expMeasure 1).real (Set.Ioi c) := by
    rw [hci, measureReal_def, measureReal_insert_null _ c _ (measure_singleton c),
      measureReal_def]
  rw [← compl_compl (Set.Iio c), Set.compl_Iio, measureReal_compl measurableSet_Ici,
    probReal_univ, heq, measureReal_Ioi_expMeasure one_pos c,
    ite_eq_left_iff.mpr (fun h ↦ absurd hc h), one_mul]

private lemma measureReal_Ioo_expMeasure_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (expMeasure 1).real (Set.Ioo a b) = Real.exp (-a) - Real.exp (-b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hoc : Set.Ioc a b = insert b (Set.Ioo a b) := by
      ext x; simp only [Set.mem_Ioc, Set.mem_insert_iff, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h2).elim Or.inl fun h ↦ Or.inr ⟨h1, h⟩,
        fun h ↦ h.elim (fun h ↦ by subst h; exact ⟨hlt, le_rfl⟩) fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩⟩
    have heq : (expMeasure 1).real (Set.Ioo a b) = (expMeasure 1).real (Set.Ioc a b) := by
      rw [hoc, measureReal_def, measureReal_def,
        measureReal_insert_null _ b _ (measure_singleton b)]
    have hdiff : Set.Ioc a b = Set.Ioi a \ Set.Ioi b := by ext x; simp [Set.mem_Ioc]
    rw [heq, hdiff, measureReal_sdiff (Set.Ioi_subset_Ioi hab) measurableSet_Ioi
      (measure_ne_top _ _), measureReal_Ioi_expMeasure one_pos a,
      measureReal_Ioi_expMeasure one_pos b, ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (ha.trans hab) h), one_mul, one_mul]

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x))) (Set.Ioi 0) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 := (integrable_expMeasure_iff_integrableOn_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))).mp
    (integrable_const 1)
  simp only [smul_eq_mul, mul_one] at h1
  exact (h1.const_mul r⁻¹).congr (ae_of_all _ fun x ↦ by dsimp; field_simp [hr.ne'])

private lemma integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-(r * x)) = 1 / r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 := integral_expMeasure_eq_integral_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul] at h1
  have h2 := congrArg (· / r) h1
  simp only [mul_div_cancel_left₀ _ hr.ne'] at h2
  rw [← h2, one_div]

private lemma sum_fin_succAbove_eq_sub {n : ℕ} (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ k : Fin n, f (i.succAbove k) = (∑ j : Fin (n + 1), f j) - f i := by
  have h := congrArg (fun s : Finset (Fin (n + 1)) ↦ ∑ j ∈ s, f j) (Fin.univ_succAbove n i)
  rw [Finset.sum_cons, Finset.sum_map] at h
  simp only [Fin.succAboveEmb_apply] at h; linarith

private def expProd (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure 1)

private instance instIsProbabilityMeasure_expProd (n : ℕ) :
    IsProbabilityMeasure (expProd n) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  dsimp [expProd]; infer_instance

private lemma ae_pos_expProd (n : ℕ) : ∀ᵐ ω ∂expProd n, ∀ i : Fin (n + 1), 0 < ω i := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rw [ae_all_iff]; intro i
  exact ((measurePreserving_eval (fun _ : Fin (n + 1) ↦ expMeasure 1) i).quasiMeasurePreserving.ae
    (ae_pos_expMeasure 1)).mono fun _ h ↦ h

private lemma expProd_real_eq_prod {n : ℕ} (i : Fin (n + 1)) {B : Set (Fin (n + 1) → ℝ)}
    (hB : MeasurableSet B) :
    (expProd n).real B =
      ((expMeasure (1 : ℝ)).prod (Measure.pi fun _ : Fin n ↦ expMeasure 1)).real
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm ⁻¹' B) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P' : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ expMeasure 1)
  have _ : IsProbabilityMeasure P' := by dsimp [P']; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e (expProd n) ((expMeasure 1).prod P') :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ expMeasure 1) i
  rw [measureReal_def, measureReal_def,
    ← hmp.measure_preimage (e.symm.measurable hB).nullMeasurableSet]
  congr 2; ext ω; simp

private lemma ae_ratio_ne_expProd (n : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∀ᵐ ω ∂expProd n, ω i / c₁ ≠ ω j / c₂ := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  let P' : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ expMeasure 1)
  have _ : IsProbabilityMeasure P' := by dsimp [P']; infer_instance
  have hmp : MeasurePreserving e (expProd n) ((expMeasure 1).prod P') :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ expMeasure 1) i
  let s : Set (Fin (n + 1) → ℝ) := {ω | ω i / c₁ = ω j / c₂}
  have hs_meas : MeasurableSet s := by
    dsimp [s]; exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  let s' : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' s
  have hs'_meas : MeasurableSet s' := e.symm.measurable hs_meas
  have hmap : expProd n s = ((expMeasure 1).prod P') s' := by
    rw [← hmp.measure_preimage hs'_meas.nullMeasurableSet]; congr 2; ext ω; simp [s']
  have hprod0 : ((expMeasure 1).prod P') s' = 0 := by
    rw [Measure.prod_apply_symm hs'_meas]
    trans ∫⁻ _ : Fin n → ℝ, (0 : ℝ≥0∞) ∂P'
    · refine lintegral_congr fun y ↦ ?_
      have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' s' = {(c₁ / c₂) * y k} := by
        ext x
        simp only [Set.mem_preimage, s', s, Set.mem_ofPred_eq, Set.mem_singleton_iff, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same, ← hk, Fin.insertNth_apply_succAbove]
        constructor <;> intro h
        · field_simp [hc₁, hc₂] at h ⊢; linarith
        · subst h; field_simp [hc₁, hc₂]
      rw [hpre, measure_singleton]
    · simp
  exact ae_iff.mpr (by simpa [s] using hmap.trans hprod0)

private def minFinOn {n : ℕ} (s : Finset (Fin (n + 1))) (hs : s.Nonempty)
    (score : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  match (List.finRange (n + 1)).filter (· ∈ s) with
  | [] => hs.choose
  | hd :: tl => tl.foldl (fun best j ↦ if score j < score best then j else best) hd

private lemma foldl_min_spec {n : ℕ} (s : Finset (Fin (n + 1))) (score : Fin (n + 1) → ℝ)
    (l : List (Fin (n + 1))) (hl : ∀ j ∈ l, j ∈ s) (acc : Fin (n + 1)) (hacc : acc ∈ s) :
    let res := l.foldl (fun best j ↦ if score j < score best then j else best) acc
    res ∈ s ∧ score res ≤ score acc ∧ ∀ j ∈ l, score res ≤ score j := by
  induction l generalizing acc with
  | nil => exact ⟨hacc, le_rfl, fun _ h ↦ by simp at h⟩
  | cons a l ih =>
    let acc' := if score a < score acc then a else acc
    have hacc' : acc' ∈ s := by
      dsimp [acc']; split_ifs <;> [exact hl a List.mem_cons_self; exact hacc]
    have hle_acc : score acc' ≤ score acc := by
      dsimp [acc']; split_ifs with h <;> [exact h.le; exact le_rfl]
    have hle_a : score acc' ≤ score a := by
      dsimp [acc']; split_ifs with h <;> [exact le_rfl; exact not_lt.mp h]
    have hih := ih (fun j hj ↦ hl j (List.mem_cons_of_mem a hj)) acc' hacc'
    exact ⟨hih.1, hih.2.1.trans hle_acc, fun j hj ↦
      (List.mem_cons.mp hj).elim (fun h ↦ by rw [h]; exact hih.2.1.trans hle_a) (hih.2.2 j)⟩

private lemma minFinOn_mem_and_le {n : ℕ} (s : Finset (Fin (n + 1))) (hs : s.Nonempty)
    (score : Fin (n + 1) → ℝ) :
    minFinOn s hs score ∈ s ∧ ∀ j ∈ s, score (minFinOn s hs score) ≤ score j := by
  dsimp [minFinOn]
  cases h : (List.finRange (n + 1)).filter (· ∈ s) with
  | nil =>
    obtain ⟨i, hi⟩ := hs
    have hmem : i ∈ (List.finRange (n + 1)).filter (· ∈ s) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩
    rw [h] at hmem; simp at hmem
  | cons hd tl =>
    have hmem : ∀ x ∈ hd :: tl, x ∈ s := fun x hx ↦ by
      rw [← h] at hx; simpa using (List.mem_filter.mp hx).2
    have hspec := foldl_min_spec s score tl (fun x hx ↦ hmem x (List.mem_cons_of_mem hd hx))
      hd (hmem hd List.mem_cons_self)
    refine ⟨hspec.1, fun j hj ↦ ?_⟩
    have hj_mem : j ∈ hd :: tl := by
      rw [← h]; exact List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
    exact (List.mem_cons.mp hj_mem).elim (fun heq ↦ heq ▸ hspec.2.1) (hspec.2.2 j)

private lemma minFinOn_eq_iff {n : ℕ} (s : Finset (Fin (n + 1))) (hs : s.Nonempty)
    (score : Fin (n + 1) → ℝ) (hinj : Set.InjOn score s) {i : Fin (n + 1)} (hi : i ∈ s) :
    minFinOn s hs score = i ↔ ∀ j ∈ s, j ≠ i → score i < score j := by
  constructor
  · intro heq j hj hji
    have hle : score i ≤ score j := heq ▸ (minFinOn_mem_and_le s hs score).2 j hj
    exact lt_of_le_of_ne hle fun h ↦ hji.symm (hinj hi hj h)
  · intro hlt; by_contra hne
    have hspec := minFinOn_mem_and_le s hs score
    linarith [hlt _ hspec.1 hne, hspec.2 i hi]

private lemma measurable_apply_fin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (score : Fin (n + 1) → Ω → ℝ) (hscore : ∀ j, Measurable (score j))
    {acc : Ω → Fin (n + 1)} (hacc : Measurable acc) :
    Measurable (fun ω ↦ score (acc ω) ω) := by
  have heq : (fun ω ↦ score (acc ω) ω) =
      fun ω ↦ ∑ b : Fin (n + 1), if acc ω = b then score b ω else 0 := by
    funext ω
    rw [sum_eq_single (acc ω) (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [heq]
  exact Finset.measurable_sum _ fun b _ ↦
    Measurable.ite (hacc (measurableSet_singleton b)) (hscore b) measurable_const

private lemma measurable_minFinOn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) (score : Fin (n + 1) → Ω → ℝ)
    (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun ω ↦ minFinOn s hs (fun j ↦ score j ω)) := by
  dsimp [minFinOn]
  cases h : (List.finRange (n + 1)).filter (· ∈ s) with
  | nil => exact measurable_const
  | cons hd tl =>
    suffices hl : ∀ (l : List (Fin (n + 1))) (acc : Ω → Fin (n + 1)), Measurable acc →
        Measurable (fun ω ↦ l.foldl
          (fun best j ↦ if score j ω < score best ω then j else best) (acc ω)) from
      hl tl (fun _ ↦ hd) measurable_const
    intro l; induction l with
    | nil => intro acc hacc; exact hacc
    | cons a l ih =>
      intro acc hacc
      refine ih (fun ω ↦ if score a ω < score (acc ω) ω then a else acc ω) ?_
      exact Measurable.ite (measurableSet_lt (hscore a) (measurable_apply_fin score hscore hacc))
        measurable_const hacc

private lemma ae_good_w {n : ℕ} (w : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1)))
    (hS : ∀ i, i ∈ S ↔ 0 < w i) :
    ∀ᵐ ω ∂expProd n, (∀ j, 0 < ω j) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → j₁ ∈ S → j₂ ∈ S → ω j₁ / w j₁ ≠ ω j₂ / w j₂) := by
  refine (ae_pos_expProd n).and ?_
  rw [ae_all_iff]; intro j₁; rw [ae_all_iff]; intro j₂
  by_cases hj : j₁ = j₂
  · exact ae_of_all _ fun _ h ↦ absurd hj h
  · by_cases h1 : j₁ ∈ S <;> by_cases h2 : j₂ ∈ S
    · exact (ae_ratio_ne_expProd n hj ((hS j₁).mp h1).ne' ((hS j₂).mp h2).ne').mono
        fun _ h _ _ _ ↦ h
    all_goals exact ae_of_all _ fun _ _ _ _ ↦ by contradiction

private lemma prod_real_rect_exp {n : ℕ} (B : Set (ℝ × (Fin n → ℝ))) (hB : MeasurableSet B)
    (rect : ℝ → Fin n → Set ℝ) (hrect : ∀ x, 0 < x → Prod.mk x ⁻¹' B = Set.pi Set.univ (rect x))
    (val : ℝ → ℝ) (hval : ∀ x, 0 < x → (∏ k : Fin n, (expMeasure 1).real (rect x k)) = val x) :
    ((expMeasure (1 : ℝ)).prod (Measure.pi fun _ : Fin n ↦ expMeasure 1)).real B =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * val x := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P' : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ expMeasure 1)
  have _ : IsProbabilityMeasure P' := by dsimp [P']; infer_instance
  rw [← integral_indicator_one hB,
    integral_prod (B.indicator (1 : ℝ × (Fin n → ℝ) → ℝ))
      ((integrable_const (1 : ℝ)).indicator hB),
    integral_expMeasure_eq_integral_Ioi one_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hinner : ∫ y : Fin n → ℝ, B.indicator (1 : ℝ × (Fin n → ℝ) → ℝ) (x, y) ∂P' =
      P'.real (Prod.mk x ⁻¹' B) := by
    rw [show (fun y : Fin n → ℝ ↦ B.indicator (1 : ℝ × (Fin n → ℝ) → ℝ) (x, y)) =
        (Prod.mk x ⁻¹' B).indicator (1 : (Fin n → ℝ) → ℝ) from
      funext fun y ↦ by by_cases hy : (x, y) ∈ B <;> simp [hy]]
    exact integral_indicator_one (measurable_prodMk_left hB)
  rw [smul_eq_mul, hinner, hrect x hx, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def]; rw [hval x hx, one_mul, one_mul]

private lemma expMeasure_real_tail_factor {w wi x : ℝ} (hw_nn : 0 ≤ w) (hwi : 0 < wi)
    (hx : 0 ≤ x) (b : Prop) [Decidable b] (hb : b ↔ 0 < w) :
    (expMeasure 1).real (if b then Set.Ioi ((w / wi) * x) else Set.univ) =
      Real.exp (-((w / wi) * x)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  split_ifs with h
  · have hnn : 0 ≤ (w / wi) * x := mul_nonneg (div_nonneg hw_nn hwi.le) hx
    rw [measureReal_Ioi_expMeasure one_pos, ite_eq_left_iff.mpr (fun hn ↦ absurd hnn hn), one_mul]
  · have hw0 : w = 0 := le_antisymm (not_lt.mp (hb.not.mp h)) hw_nn
    rw [probReal_univ, hw0, zero_div, zero_mul, neg_zero, Real.exp_zero]

private lemma prob_gIdx_eq_on {n : ℕ} (w : Fin (n + 1) → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (S : Finset (Fin (n + 1))) (hS_def : ∀ i, i ∈ S ↔ 0 < w i)
    (hs : S.Nonempty) (i : Fin (n + 1)) :
    (expProd n).real {ω | minFinOn S hs (fun j ↦ ω j / w j) = i} = w i := by
  by_cases hi : i ∈ S
  · have hwi : 0 < w i := (hS_def i).mp hi
    let A : Set (Fin (n + 1) → ℝ) := {ω | minFinOn S hs (fun j ↦ ω j / w j) = i}
    let B : Set (Fin (n + 1) → ℝ) :=
      {ω | 0 < ω i} ∩ ⋂ j ∈ S, ⋂ (_ : j ≠ i), {ω | (w j / w i) * ω i < ω j}
    have hB_meas : MeasurableSet B :=
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter <|
        Finset.measurableSet_biInter S fun j _ ↦
          MeasurableSet.iInter fun _ ↦ measurableSet_lt ((measurable_pi_apply i).const_mul _)
            (measurable_pi_apply j)
    have hAE : A =ᵐ[expProd n] B := by
      filter_upwards [ae_good_w w S hS_def] with ω ⟨hpos, hne⟩
      have hinj : Set.InjOn (fun j ↦ ω j / w j) S := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        by_contra hne12; exact hne j₁ j₂ hne12 hj₁ hj₂ heq
      simp only [A, B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        minFinOn_eq_iff S hs _ hinj hi]
      have hiff : ∀ j ∈ S, ω i / w i < ω j / w j ↔ (w j / w i) * ω i < ω j := fun j hj ↦ by
        rw [lt_div_iff₀ ((hS_def j).mp hj), div_mul_eq_mul_div, mul_comm (ω i),
          ← div_mul_eq_mul_div]
      exact ⟨fun h ↦ ⟨hpos i, fun j hj hji ↦ (hiff j hj).mp (h j hj hji)⟩,
        fun ⟨_, h⟩ j hj hji ↦ (hiff j hj).mpr (h j hj hji)⟩
    have hAB : (expProd n).real A = (expProd n).real B := by
      rw [measureReal_def, measureReal_def, measure_congr hAE]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    let Be : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' B
    have hBe_meas : MeasurableSet Be := e.symm.measurable hB_meas
    let rect : ℝ → Fin n → Set ℝ := fun x k ↦
      if i.succAbove k ∈ S then Set.Ioi ((w (i.succAbove k) / w i) * x) else Set.univ
    have hrect : ∀ x, 0 < x → Prod.mk x ⁻¹' Be = Set.pi Set.univ (rect x) := by
      intro x hx; ext y
      simp only [Set.mem_preimage, Be, B, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
        Fin.insertNth_apply_same, Set.mem_pi, Set.mem_univ, forall_true_left, rect]
      refine ⟨fun ⟨_, hy⟩ k ↦ ?_, fun hy ↦ ⟨hx, fun j hj hji ↦ ?_⟩⟩
      · split_ifs with hk
        · have h := hy (i.succAbove k) hk (Fin.succAbove_ne i k)
          rwa [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)] at h
        · trivial
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]; simpa [hj] using hy k
    let val : ℝ → ℝ := fun x ↦ Real.exp (-(((1 - w i) / w i) * x))
    have hval : ∀ x, 0 < x → (∏ k : Fin n, (expMeasure 1).real (rect x k)) = val x :=
      fun x hx ↦ by
      have hterm : ∀ k : Fin n,
          (expMeasure 1).real (rect x k) = Real.exp (-((w (i.succAbove k) / w i) * x)) :=
        fun k ↦ expMeasure_real_tail_factor (hw_nn _) hwi hx.le _ (hS_def _)
      simp_rw [hterm, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_fin_succAbove_eq_sub w i, hw_sum]; rfl
    have hsimp_int : (fun x : ℝ ↦ Real.exp (-x) * val x) =
        fun x : ℝ ↦ Real.exp (-((1 / w i) * x)) := by
      funext x; dsimp [val]; rw [← Real.exp_add]; congr 1; field_simp [hwi.ne']; ring
    rw [hAB, expProd_real_eq_prod i hB_meas, prod_real_rect_exp Be hBe_meas rect hrect val hval,
      hsimp_int, integral_exp_neg_mul_Ioi (one_div_pos.mpr hwi), one_div_one_div]
  · have hw0 : w i = 0 :=
      le_antisymm (not_lt.mp ((hS_def i).not.mp hi)) (hw_nn i)
    have hempty : {ω : Fin (n + 1) → ℝ | minFinOn S hs (fun j ↦ ω j / w j) = i} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq; exact hi (heq ▸ (minFinOn_mem_and_le S hs _).1)
    rw [hempty, measureReal_empty, hw0]

private lemma prob_gIdx_and_race_le {n : ℕ} (μ w : Fin (n + 1) → ℝ)
    (hμ_pos : ∀ i, 0 < μ i) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (S : Finset (Fin (n + 1))) (hS_def : ∀ i, i ∈ S ↔ 0 < w i) (hs : S.Nonempty)
    {i j : Fin (n + 1)} (hi : i ∈ S) (hji : j ≠ i) :
    (expProd n).real {ω | minFinOn S hs (fun k ↦ ω k / w k) = i ∧ ω j / μ j < ω i / μ i} ≤
      (w i) ^ 2 * (μ j / μ i) := by
  have hwi : 0 < w i := (hS_def i).mp hi
  let A : Set (Fin (n + 1) → ℝ) :=
    {ω | minFinOn S hs (fun k ↦ ω k / w k) = i ∧ ω j / μ j < ω i / μ i}
  let B : Set (Fin (n + 1) → ℝ) :=
    {ω | 0 < ω i} ∩ ({ω | ω j < (μ j / μ i) * ω i} ∩
      ⋂ k ∈ S, ⋂ (_ : k ≠ i), {ω | (w k / w i) * ω i < ω k})
  have hB_meas : MeasurableSet B :=
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter <|
      (measurableSet_lt (measurable_pi_apply j) ((measurable_pi_apply i).const_mul _)).inter <|
        Finset.measurableSet_biInter S fun k _ ↦
          MeasurableSet.iInter fun _ ↦ measurableSet_lt ((measurable_pi_apply i).const_mul _)
            (measurable_pi_apply k)
  have hAE : A =ᵐ[expProd n] B := by
    filter_upwards [ae_good_w w S hS_def] with ω ⟨hpos, hne⟩
    have hinj : Set.InjOn (fun k ↦ ω k / w k) S := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      by_contra hne12; exact hne k₁ k₂ hne12 hk₁ hk₂ heq
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      minFinOn_eq_iff S hs _ hinj hi]
    have hdiv_iff : ω j / μ j < ω i / μ i ↔ ω j < (μ j / μ i) * ω i := by
      rw [div_lt_iff₀ (hμ_pos j), div_mul_eq_mul_div, mul_comm (ω i), ← div_mul_eq_mul_div]
    have hiff : ∀ k ∈ S, ω i / w i < ω k / w k ↔ (w k / w i) * ω i < ω k := fun k hk ↦ by
      rw [lt_div_iff₀ ((hS_def k).mp hk), div_mul_eq_mul_div, mul_comm (ω i),
        ← div_mul_eq_mul_div]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hpos i, hdiv_iff.mp h2, fun k hk hki ↦ (hiff k hk).mp (h1 k hk hki)⟩,
      fun ⟨_, h2, h1⟩ ↦ ⟨fun k hk hki ↦ (hiff k hk).mpr (h1 k hk hki), hdiv_iff.mpr h2⟩⟩
  have hAB : (expProd n).real A = (expProd n).real B := by
    rw [measureReal_def, measureReal_def, measure_congr hAE]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  let Be : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' B
  have hBe_meas : MeasurableSet Be := e.symm.measurable hB_meas
  obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hji
  let rect : ℝ → Fin n → Set ℝ := fun x k ↦
    if k = k₀ then
      if j ∈ S then Set.Ioo ((w j / w i) * x) ((μ j / μ i) * x) else Set.Iio ((μ j / μ i) * x)
    else
      if i.succAbove k ∈ S then Set.Ioi ((w (i.succAbove k) / w i) * x) else Set.univ
  have hrect : ∀ x, 0 < x → Prod.mk x ⁻¹' Be = Set.pi Set.univ (rect x) := by
    intro x hx; ext y
    simp only [Set.mem_preimage, Be, B, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Fin.insertNth_apply_same, Set.mem_pi, Set.mem_univ, forall_true_left, rect]
    refine ⟨fun ⟨_, hlt_j, hgt⟩ k ↦ ?_, fun hy ↦ ⟨hx, ?_, fun k' hk' hk'i ↦ ?_⟩⟩
    · by_cases hkk₀ : k = k₀
      · subst hkk₀; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hj_eq : Fin.insertNth (α := fun _ ↦ ℝ) i x y j = y k := by
          rw [← hk₀, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
        rw [hj_eq] at hlt_j
        split_ifs with hjS
        · have h1 : (w j / w i) * x < Fin.insertNth (α := fun _ ↦ ℝ) i x y j := hgt j hjS hji
          exact ⟨hj_eq ▸ h1, hlt_j⟩
        · exact hlt_j
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkk₀]; split_ifs with hkS
        · have h := hgt (i.succAbove k) hkS (Fin.succAbove_ne i k)
          rwa [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)] at h
        · trivial
    · have hy0 := hy k₀; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hy0
      have hj_eq : Fin.insertNth (α := fun _ ↦ ℝ) i x y j = y k₀ := by
        rw [← hk₀, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
      rw [hj_eq]; split_ifs at hy0 with hjS <;> [exact hy0.2; exact hy0]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hk'i
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
      have hyk := hy k
      by_cases hkk₀ : k = k₀
      · subst hkk₀; rw [hk₀] at hk'
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk' h)] at hyk
        rw [hk₀]; exact hyk.1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkk₀),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk' h)] at hyk
        exact hyk
  by_cases hcmp : μ j / μ i ≤ w j / w i
  · have hrect0 : ∀ x, 0 < x → (∏ k : Fin n, (expMeasure 1).real (rect x k)) = 0 := fun x hx ↦ by
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      dsimp [rect]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      split_ifs with hjS
      · rw [Set.Ioo_eq_empty (not_lt.mpr (mul_le_mul_of_nonneg_right hcmp hx.le)),
          measureReal_empty]
      · have hwj0 : w j = 0 := le_antisymm (not_lt.mp ((hS_def j).not.mp hjS)) (hw_nn j)
        exact absurd (div_pos (hμ_pos j) (hμ_pos i)) (not_lt.mpr (by simpa [hwj0] using hcmp))
    rw [hAB, expProd_real_eq_prod i hB_meas,
      prod_real_rect_exp Be hBe_meas rect hrect (fun _ ↦ 0) hrect0]
    simp only [mul_zero, integral_zero]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (hμ_pos j).le (hμ_pos i).le)
  · have hlt_ratio : w j / w i < μ j / μ i := not_le.mp hcmp
    let a : ℝ := (1 - w j) / w i + μ j / μ i
    have hapos : 0 < a := by
      have hwj_le : w j ≤ 1 :=
        (single_le_sum (fun k _ ↦ hw_nn k) (Finset.mem_univ j)).trans_eq hw_sum
      linarith [div_nonneg (sub_nonneg.mpr hwj_le) hwi.le, div_pos (hμ_pos j) (hμ_pos i)]
    let val : ℝ → ℝ := fun x ↦
      Real.exp (-(((1 - w i) / w i) * x)) -
        Real.exp (-(((1 - w i - w j) / w i + μ j / μ i) * x))
    have hval : ∀ x, 0 < x → (∏ k : Fin n, (expMeasure 1).real (rect x k)) = val x :=
      fun x hx ↦ by
      have hk₀_val : (expMeasure 1).real (rect x k₀) =
          Real.exp (-((w j / w i) * x)) - Real.exp (-((μ j / μ i) * x)) := by
        dsimp [rect]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; split_ifs with hjS
        · exact measureReal_Ioo_expMeasure_one (mul_nonneg (div_nonneg (hw_nn j) hwi.le) hx.le)
            (mul_le_mul_of_nonneg_right hlt_ratio.le hx.le)
        · have hwj0 : w j = 0 := le_antisymm (not_lt.mp ((hS_def j).not.mp hjS)) (hw_nn j)
          rw [measureReal_Iio_expMeasure_one
            (mul_nonneg (div_nonneg (hμ_pos j).le (hμ_pos i).le) hx.le),
            hwj0, zero_div, zero_mul, neg_zero, Real.exp_zero]
      have hother : ∀ k ∈ Finset.univ.erase k₀,
          (expMeasure 1).real (rect x k) = Real.exp (-((w (i.succAbove k) / w i) * x)) :=
        fun k hk ↦ by
        dsimp [rect]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1]
        exact expMeasure_real_tail_factor (hw_nn _) hwi hx.le _ (hS_def _)
      have hother_sum : (∑ k ∈ Finset.univ.erase k₀, w (i.succAbove k)) = 1 - w i - w j := by
        have h1 := sum_fin_succAbove_eq_sub w i
        have h2 := Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ w (i.succAbove k))
          (Finset.mem_univ k₀)
        rw [hw_sum] at h1; rw [hk₀] at h2; linarith
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hk₀_val,
        Finset.prod_congr rfl hother, ← Real.exp_sum, Finset.sum_neg_distrib,
        ← Finset.sum_mul, ← Finset.sum_div, hother_sum, sub_mul, ← Real.exp_add, ← Real.exp_add]
      dsimp [val]; congr 1 <;> [congr 1; congr 1] <;> [skip; skip] <;>
        field_simp [hwi.ne'] <;> ring
    have hsimp_int : (fun x : ℝ ↦ Real.exp (-x) * val x) =
        fun x : ℝ ↦ Real.exp (-((1 / w i) * x)) - Real.exp (-(a * x)) := by
      funext x; dsimp [val, a]; rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> congr 1 <;> field_simp [hwi.ne'] <;> ring
    rw [hAB, expProd_real_eq_prod i hB_meas, prod_real_rect_exp Be hBe_meas rect hrect val hval,
      hsimp_int, integral_sub (integrableOn_exp_neg_mul_Ioi (one_div_pos.mpr hwi))
        (integrableOn_exp_neg_mul_Ioi hapos),
      integral_exp_neg_mul_Ioi (one_div_pos.mpr hwi), integral_exp_neg_mul_Ioi hapos,
      one_div_one_div]
    have ha_diff : a - 1 / w i = μ j / μ i - w j / w i := by dsimp [a]; field_simp [hwi.ne']; ring
    have hlt_a : 1 / w i < a := by linarith
    calc w i - 1 / a = (a - 1 / w i) / ((1 / w i) * a) := by field_simp [hwi.ne', hapos.ne']
      _ ≤ (a - 1 / w i) / ((1 / w i) * (1 / w i)) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hlt_a.le)
            (mul_pos (one_div_pos.mpr hwi) (one_div_pos.mpr hwi))
            (mul_le_mul_of_nonneg_left hlt_a.le (one_div_pos.mpr hwi).le)
      _ = (w i) ^ 2 * (μ j / μ i - w j / w i) := by rw [ha_diff]; field_simp [hwi.ne']
      _ ≤ (w i) ^ 2 * (μ j / μ i) := by
          nlinarith [sq_nonneg (w i), div_nonneg (hw_nn j) hwi.le]

private lemma measureReal_biUnion_eq {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → α) (hf : ∀ a : α, MeasurableSet {ω | f ω = a})
    (s : Finset α) :
    ∑ a ∈ s, P.real {ω | f ω = a} = P.real {ω | f ω ∈ s} := by
  classical
  have hdisj : (s : Set α).PairwiseDisjoint fun a ↦ {ω | f ω = a} := fun a₁ _ a₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  rw [← measureReal_biUnion_finset hdisj (fun a _ ↦ hf a)]
  congr 1; ext ω; simp

private lemma sum_measure_eq_one {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → α)
    (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) :
    ∑ a : α, P {ω | f ω = a} = 1 := by
  have h1 := congrArg ENNReal.ofReal (measureReal_biUnion_eq P f hf Finset.univ)
  have h2 : P.real {ω | f ω ∈ (Finset.univ : Finset α)} = 1 := by simp [measureReal_def]
  rw [h2, ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg] at h1
  simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using h1

private lemma exists_dist_on_fun_of_fullSupport {Θ L : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nonempty Θ] [Fintype L] (q : PMF Θ) (hq : ∀ θ, q θ ≠ 0)
    (W : DiscreteChannel Θ L) :
    ∃ pF : PMF (Θ → L),
      (∀ θ : Θ, pF.map (fun f ↦ f θ) = W θ) ∧
      ∑ f : Θ → L, (pF f).toReal * pmfEntropyBase 2 (q.map fun θ ↦ f θ) ≤
        channelMutualInfo q W + Real.logb 2 (channelMutualInfo q W + 1) +
          (2 / Real.log 2 + 1) := by
  classical
  let L₁ := {ℓ : L // channelOutputPMF q W ℓ ≠ 0}
  have hmem_L₁ : ∀ (θ : Θ) (ℓ : L), W θ ℓ ≠ 0 → channelOutputPMF q W ℓ ≠ 0 := fun θ ℓ hW h0 ↦ by
    have hle : (q θ).toReal * (W θ ℓ).toReal ≤ (channelOutputPMF q W ℓ).toReal := by
      rw [toReal_channelOutputPMF_apply]
      exact single_le_sum (f := fun θ' ↦ (q θ').toReal * (W θ' ℓ).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (mem_univ θ)
    linarith [mul_pos (toReal_pos_of_ne_zero (hq θ)) (toReal_pos_of_ne_zero hW),
      show (channelOutputPMF q W ℓ).toReal = 0 by simp [h0]]
  have hL₁_ne : Nonempty L₁ := by
    obtain ⟨θ₀⟩ := ‹Nonempty Θ›; obtain ⟨ℓ₀, hℓ₀⟩ := (W θ₀).support_nonempty
    exact ⟨⟨ℓ₀, hmem_L₁ θ₀ ℓ₀ ((W θ₀).mem_support_iff ℓ₀ |>.mp hℓ₀)⟩⟩
  have hcard_pos : 0 < Fintype.card L₁ := Fintype.card_pos
  let n : ℕ := Fintype.card L₁ - 1
  let e : L₁ ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by omega)
  let toL : Fin (n + 1) → L := fun i ↦ (e.symm i).1
  have htoL_inj : Function.Injective toL := fun i j h ↦ e.symm.injective (Subtype.ext h)
  let μ : Fin (n + 1) → ℝ := fun i ↦ (channelOutputPMF q W (toL i)).toReal
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ toReal_pos_of_ne_zero (e.symm i).2
  have hsum_L₁ : ∀ (F : L → ℝ), (∀ ℓ : L, channelOutputPMF q W ℓ = 0 → F ℓ = 0) →
      ∑ i : Fin (n + 1), F (toL i) = ∑ ℓ : L, F ℓ := fun F hF0 ↦ by
    have h0 : ∑ x : {ℓ : L // ¬ channelOutputPMF q W ℓ ≠ 0}, F x.1 = 0 :=
      sum_eq_zero fun x _ ↦ hF0 x.1 (not_not.mp x.2)
    rw [e.symm.sum_comp (fun x : L₁ ↦ F x.1)]
    linarith [Fintype.sum_subtype_add_sum_subtype (fun ℓ : L ↦ channelOutputPMF q W ℓ ≠ 0) F]
  have hμ_sum : ∑ i : Fin (n + 1), μ i = 1 :=
    (hsum_L₁ (fun ℓ ↦ (channelOutputPMF q W ℓ).toReal) fun ℓ h ↦ by simp [h]).trans
      (channelOutputPMF q W).sum_toReal_eq_one
  let w : Θ → Fin (n + 1) → ℝ := fun θ i ↦ (W θ (toL i)).toReal
  have hw_nn : ∀ θ i, 0 ≤ w θ i := fun _ _ ↦ ENNReal.toReal_nonneg
  have hw_sum : ∀ θ, ∑ i : Fin (n + 1), w θ i = 1 := fun θ ↦
    (hsum_L₁ (fun ℓ ↦ (W θ ℓ).toReal) fun ℓ h ↦ by
      have : W θ ℓ = 0 := by by_contra hne0; exact absurd h (hmem_L₁ θ ℓ hne0)
      simp [this]).trans (W θ).sum_toReal_eq_one
  let S : Θ → Finset (Fin (n + 1)) := fun θ ↦ univ.filter (fun i ↦ 0 < w θ i)
  have hS_def : ∀ θ i, i ∈ S θ ↔ 0 < w θ i := fun θ i ↦ by simp [S]
  have hS_ne : ∀ θ, (S θ).Nonempty := fun θ ↦ by
    by_contra hempty
    have h0 : ∀ i, w θ i = 0 := fun i ↦
      le_antisymm (not_lt.mp ((hS_def θ i).not.mp fun hi ↦ hempty ⟨i, hi⟩)) (hw_nn θ i)
    have hs := hw_sum θ; simp [h0] at hs
  let gIdx : Θ → (Fin (n + 1) → ℝ) → Fin (n + 1) := fun θ ω ↦
    minFinOn (S θ) (hS_ne θ) (fun i ↦ ω i / w θ i)
  let g : (Fin (n + 1) → ℝ) → Θ → L := fun ω θ ↦ toL (gIdx θ ω)
  have hgIdx_meas : ∀ θ, Measurable (gIdx θ) := fun θ ↦
    measurable_minFinOn (S θ) (hS_ne θ) (fun i (ω : Fin (n + 1) → ℝ) ↦ ω i / w θ i) fun i ↦
      (measurable_pi_apply i).div_const _
  let rank : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℕ := fun ω i ↦
    (univ.filter fun j : Fin (n + 1) ↦ ω j / μ j < ω i / μ i).card
  have hrank_lt : ∀ ω i, rank ω i < n + 1 := fun ω i ↦ by
    have hsub : univ.filter (fun j : Fin (n + 1) ↦ ω j / μ j < ω i / μ i) ⊂ univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦ by
        have hi : i ∈ univ.filter (fun j : Fin (n + 1) ↦ ω j / μ j < ω i / μ i) := by
          rw [heq]; exact Finset.mem_univ i
        simp at hi⟩
    simpa using Finset.card_lt_card hsub
  let KIdx : Θ → (Fin (n + 1) → ℝ) → Fin (n + 1) := fun θ ω ↦
    ⟨rank ω (gIdx θ ω), hrank_lt ω (gIdx θ ω)⟩
  have hKIdx_meas : ∀ θ, Measurable (KIdx θ) := fun θ ↦ by
    have hscore_meas : Measurable (fun ω ↦ ω (gIdx θ ω) / μ (gIdx θ ω)) :=
      measurable_apply_fin (fun i (ω : Fin (n + 1) → ℝ) ↦ ω i / μ i)
        (fun i ↦ (measurable_pi_apply i).div_const _) (hgIdx_meas θ)
    have hrank_meas : Measurable (fun ω ↦ rank ω (gIdx θ ω)) := by
      rw [show (fun ω ↦ rank ω (gIdx θ ω)) = fun ω ↦
          ∑ j : Fin (n + 1), if ω j / μ j < ω (gIdx θ ω) / μ (gIdx θ ω) then 1 else 0 from
        funext fun ω ↦ Finset.card_filter _ _]
      exact Finset.measurable_sum _ fun j _ ↦
        Measurable.ite (measurableSet_lt ((measurable_pi_apply j).div_const _) hscore_meas)
          measurable_const measurable_const
    refine measurable_to_countable fun ω₀ ↦ ?_
    rw [show KIdx θ ⁻¹' {KIdx θ ω₀} = (fun ω ↦ rank ω (gIdx θ ω)) ⁻¹' {rank ω₀ (gIdx θ ω₀)}
      from by ext ω; simp [KIdx, Fin.ext_iff]]
    exact hrank_meas (measurableSet_singleton _)
  let P := expProd n
  have hmeas_g : ∀ f : Θ → L, MeasurableSet {ω : Fin (n + 1) → ℝ | g ω = f} := fun f ↦ by
    rw [show {ω : Fin (n + 1) → ℝ | g ω = f} = ⋂ θ : Θ, {ω | toL (gIdx θ ω) = f θ} from
      by ext ω; simp [funext_iff, g]]
    refine MeasurableSet.iInter fun θ ↦ ?_
    by_cases h : ∃ i : Fin (n + 1), toL i = f θ
    · obtain ⟨i, hi⟩ := h
      rw [show {ω : Fin (n + 1) → ℝ | toL (gIdx θ ω) = f θ} = {ω | gIdx θ ω = i} from
        by ext ω; simp [← hi, htoL_inj.eq_iff]]
      exact (hgIdx_meas θ) (measurableSet_singleton i)
    · rw [show {ω : Fin (n + 1) → ℝ | toL (gIdx θ ω) = f θ} = ∅ from by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun he ↦ h ⟨gIdx θ ω, he⟩]
      exact MeasurableSet.empty
  have hmeas_κ : ∀ κ : Θ → Fin (n + 1), MeasurableSet {ω | (fun θ ↦ KIdx θ ω) = κ} := fun κ ↦ by
    rw [show {ω | (fun θ ↦ KIdx θ ω) = κ} = ⋂ θ : Θ, {ω | KIdx θ ω = κ θ} from
      by ext ω; simp [funext_iff]]
    exact MeasurableSet.iInter fun θ ↦ (hKIdx_meas θ) (measurableSet_singleton _)
  let pF : PMF (Θ → L) := PMF.ofFintype (fun f ↦ P {ω | g ω = f}) (sum_measure_eq_one P g hmeas_g)
  have hpF_toReal : ∀ f : Θ → L, (pF f).toReal = P.real {ω | g ω = f} := fun f ↦ by
    simp only [pF, PMF.ofFintype_apply, measureReal_def]
  have hpF_map : ∀ θ : Θ, pF.map (fun f ↦ f θ) = W θ := fun θ ↦ by
    ext ℓ
    rw [← ENNReal.toReal_eq_toReal_iff' ((pF.map _).apply_ne_top ℓ) ((W θ).apply_ne_top ℓ),
      pmf_map_toReal_eq]
    simp_rw [hpF_toReal]
    rw [measureReal_biUnion_eq P g hmeas_g (Finset.univ.filter (fun f : Θ → L ↦ f θ = ℓ))]
    have hev_eq : {ω | g ω ∈ Finset.univ.filter (fun f : Θ → L ↦ f θ = ℓ)} =
        {ω | g ω θ = ℓ} := by ext ω; simp
    rw [hev_eq]
    by_cases hℓ : ∃ i : Fin (n + 1), toL i = ℓ
    · obtain ⟨i, rfl⟩ := hℓ
      have hev' : {ω : Fin (n + 1) → ℝ | g ω θ = toL i} = {ω | gIdx θ ω = i} := by
        ext ω; simp [g, htoL_inj.eq_iff]
      rw [hev', prob_gIdx_eq_on (w θ) (hw_nn θ) (hw_sum θ) (S θ) (hS_def θ) (hS_ne θ) i]
    · have hempty : {ω : Fin (n + 1) → ℝ | g ω θ = ℓ} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hℓ ⟨gIdx θ ω, h⟩
      have hW0 : W θ ℓ = 0 := by
        by_contra hWne; exact hℓ ⟨e ⟨ℓ, hmem_L₁ θ ℓ hWne⟩, by simp [toL]⟩
      rw [hempty, measureReal_empty, hW0, ENNReal.toReal_zero]
  have hae_inj : ∀ᵐ ω ∂P, Function.Injective (rank ω) := by
    have hμ_ne : ∀ᵐ ω ∂P, ∀ i j : Fin (n + 1), i ≠ j → ω i / μ i ≠ ω j / μ j := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact ae_of_all _ fun _ h ↦ absurd hij h
      · exact (ae_ratio_ne_expProd n hij (hμ_pos i).ne' (hμ_pos j).ne').mono fun _ h _ ↦ h
    filter_upwards [hμ_ne] with ω hne i j heq_rank
    by_contra hij
    have hcard_lt : ∀ {a b : Fin (n + 1)}, ω a / μ a < ω b / μ b → rank ω a < rank ω b := by
      intro a b hlt
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
      · simp only [mem_filter] at hk ⊢; exact ⟨Finset.mem_univ k, hk.2.trans hlt⟩
      · have ha : a ∈ univ.filter fun k : Fin (n + 1) ↦ ω k / μ k < ω a / μ a := by
          rw [heq]; simp [hlt]
        simp at ha
    exact (lt_or_gt_of_ne (hne i j hij)).elim
      (fun h ↦ (hcard_lt h).ne heq_rank) (fun h ↦ (hcard_lt h).ne heq_rank.symm)
  let pK_map : PMF (Θ → Fin (n + 1)) :=
    PMF.ofFintype (fun κ ↦ P {ω | (fun θ ↦ KIdx θ ω) = κ}) (sum_measure_eq_one P _ hmeas_κ)
  have hpK_map_toReal : ∀ κ, (pK_map κ).toReal = P.real {ω | (fun θ ↦ KIdx θ ω) = κ} :=
    fun κ ↦ by simp only [pK_map, PMF.ofFintype_apply, measureReal_def]
  have hmeas_pair : ∀ p : (Θ → L) × (Θ → Fin (n + 1)),
      MeasurableSet {ω | (g ω, fun θ ↦ KIdx θ ω) = p} := fun ⟨f, κ⟩ ↦ by
    rw [show {ω | (g ω, fun θ ↦ KIdx θ ω) = (f, κ)} =
      {ω | g ω = f} ∩ {ω | (fun θ ↦ KIdx θ ω) = κ} from by ext ω; simp [Prod.ext_iff]]
    exact (hmeas_g f).inter (hmeas_κ κ)
  have hent_f_le_K :
      ∑ f : Θ → L, (pF f).toReal * pmfEntropyBase 2 (q.map fun θ ↦ f θ) ≤
        ∑ κ : Θ → Fin (n + 1), (pK_map κ).toReal * pmfEntropyBase 2 (q.map fun θ ↦ κ θ) := by
    have hpF_split : ∀ f : Θ → L,
        (pF f).toReal = ∑ κ : Θ → Fin (n + 1), P.real {ω | (g ω, fun θ ↦ KIdx θ ω) = (f, κ)} :=
      fun f ↦ by
        rw [hpF_toReal, ← Finset.sum_image (f := fun p ↦ P.real {ω | (g ω, fun θ ↦ KIdx θ ω) = p})
            (g := fun κ ↦ (f, κ)) (by simp [Function.Injective]),
          measureReal_biUnion_eq P (fun ω ↦ (g ω, fun θ ↦ KIdx θ ω)) hmeas_pair]
        congr 1; ext ω; simp [eq_comm]
    have hpK_split : ∀ κ : Θ → Fin (n + 1),
        (pK_map κ).toReal = ∑ f : Θ → L, P.real {ω | (g ω, fun θ ↦ KIdx θ ω) = (f, κ)} :=
      fun κ ↦ by
        rw [hpK_map_toReal,
          ← Finset.sum_image (f := fun p ↦ P.real {ω | (g ω, fun θ ↦ KIdx θ ω) = p})
            (g := fun f ↦ (f, κ)) (by simp [Function.Injective]),
          measureReal_biUnion_eq P (fun ω ↦ (g ω, fun θ ↦ KIdx θ ω)) hmeas_pair]
        congr 1; ext ω; simp [eq_comm]
    simp_rw [hpF_split, sum_mul]
    have hsum_le : ∑ f : Θ → L, ∑ κ : Θ → Fin (n + 1),
        P.real {ω | (g ω, fun θ ↦ KIdx θ ω) = (f, κ)} * pmfEntropyBase 2 (q.map fun θ ↦ f θ) ≤
        ∑ f : Θ → L, ∑ κ : Θ → Fin (n + 1), P.real {ω | (g ω, fun θ ↦ KIdx θ ω) = (f, κ)} *
          pmfEntropyBase 2 (q.map fun θ ↦ κ θ) := by
      refine sum_le_sum fun f _ ↦ sum_le_sum fun κ _ ↦ ?_
      by_cases h0 : P.real {ω | (g ω, fun θ ↦ KIdx θ ω) = (f, κ)} = 0
      · rw [h0, zero_mul, zero_mul]
      · have hpos_meas : P {ω | (g ω, fun θ ↦ KIdx θ ω) = (f, κ)} ≠ 0 := fun hz ↦
          h0 (by rw [measureReal_def, hz, ENNReal.toReal_zero])
        have hnonnull : ∃ ω₀, Function.Injective (rank ω₀) ∧
            g ω₀ = f ∧ (fun θ ↦ KIdx θ ω₀) = κ := by
          by_contra hno; push Not at hno
          exact hpos_meas (measure_mono_null (t := {ω | ¬ Function.Injective (rank ω)})
            (fun ω heq hinj ↦ by
              have heq' := Prod.ext_iff.mp heq; exact hno ω hinj heq'.1 heq'.2)
            (ae_iff.mp hae_inj))
        obtain ⟨ω₀, hinj, rfl, rfl⟩ := hnonnull
        have hK_inj : Function.Injective (fun i : Fin (n + 1) ↦
            (⟨rank ω₀ i, hrank_lt ω₀ i⟩ : Fin (n + 1))) := fun i j h ↦ hinj (congrArg Fin.val h)
        obtain ⟨invR, hinvR⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hK_inj, rfl⟩
          |> Function.bijective_iff_has_inverse.mp)
        have hmap_eq : (q.map fun θ ↦ g ω₀ θ) =
            (q.map fun θ ↦ KIdx θ ω₀).map (fun k ↦ toL (invR k)) := by
          rw [PMF.map_comp]; congr 1; funext θ; exact congrArg toL (hinvR.1 (gIdx θ ω₀)).symm
        rw [hmap_eq]
        exact mul_le_mul_of_nonneg_left (pmfEntropyBase_map_le 2 _ _) measureReal_nonneg
    refine hsum_le.trans_eq ?_
    rw [Finset.sum_comm]; exact sum_congr rfl fun κ _ ↦ by rw [← sum_mul, hpK_split]
  have hmeas_K_single : ∀ (θ : Θ) (k : Fin (n + 1)), MeasurableSet {ω | KIdx θ ω = k} :=
    fun θ k ↦ (hKIdx_meas θ) (measurableSet_singleton k)
  let PK : PMF (Fin (n + 1)) := PMF.ofFintype (fun k ↦ ∑ θ : Θ, q θ * P {ω | KIdx θ ω = k}) (by
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, sum_measure_eq_one P (KIdx _) (hmeas_K_single _), mul_one]
    exact (tsum_fintype (L := .unconditional _) q).symm.trans q.tsum_coe)
  have hPK_toReal : ∀ k : Fin (n + 1),
      (PK k).toReal = ∑ θ : Θ, (q θ).toReal * P.real {ω | KIdx θ ω = k} := fun k ↦ by
    simp only [PK, PMF.ofFintype_apply]
    rw [ENNReal.toReal_sum fun θ _ ↦ ENNReal.mul_ne_top (q.apply_ne_top θ) (measure_ne_top P _)]
    exact sum_congr rfl fun θ _ ↦ by rw [ENNReal.toReal_mul, measureReal_def]
  have hPK_mix : ∀ k : Fin (n + 1), (PK k).toReal =
      ∑ κ : Θ → Fin (n + 1), (pK_map κ).toReal * ((q.map κ) k).toReal := fun k ↦ by
    rw [hPK_toReal]
    have hθ : ∀ θ : Θ, P.real {ω | KIdx θ ω = k} =
        ∑ κ : Θ → Fin (n + 1) with κ θ = k, (pK_map κ).toReal := fun θ ↦ by
      simp_rw [hpK_map_toReal]
      rw [measureReal_biUnion_eq P (fun ω θ' ↦ KIdx θ' ω) hmeas_κ
        (Finset.univ.filter (fun κ : Θ → Fin (n + 1) ↦ κ θ = k))]
      congr 1; ext ω; simp
    simp_rw [hθ, mul_sum, sum_filter]; rw [Finset.sum_comm]
    refine sum_congr rfl fun κ _ ↦ ?_
    rw [pmf_map_toReal_eq, mul_sum, sum_filter]
    exact sum_congr rfl fun θ _ ↦ by split_ifs <;> simp [mul_comm]
  have hent_K_le_PK :
      ∑ κ : Θ → Fin (n + 1), (pK_map κ).toReal * pmfEntropyBase 2 (q.map fun θ ↦ κ θ) ≤
        pmfEntropyBase 2 PK := by
    have hsupp : ∀ κ : Θ → Fin (n + 1), (pK_map κ).toReal ≠ 0 →
        ∀ k : Fin (n + 1), (PK k).toReal = 0 → ((q.map κ) k).toReal = 0 := fun κ hκ k hPK0 ↦ by
      have hle : (pK_map κ).toReal * ((q.map κ) k).toReal ≤ (PK k).toReal := by
        rw [hPK_mix k]; exact single_le_sum
          (f := fun κ' ↦ (pK_map κ').toReal * ((q.map κ') k).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ κ)
      exact (mul_eq_zero.mp (le_antisymm (hle.trans_eq hPK0)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).resolve_left hκ
    have hterm_le : ∀ κ : Θ → Fin (n + 1),
        (pK_map κ).toReal * pmfEntropyBase 2 (q.map fun θ ↦ κ θ) ≤
          (pK_map κ).toReal *
            ∑ k : Fin (n + 1), ((q.map κ) k).toReal * (-Real.logb 2 (PK k).toReal) :=
      fun κ ↦ by
        by_cases hκ : (pK_map κ).toReal = 0
        · simp [hκ]
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hkl := discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
            (fun _ ↦ ENNReal.toReal_nonneg) (q.map κ).sum_toReal_eq_one PK.sum_toReal_eq_one
            (hsupp κ hκ)
          rw [discreteKLDiv_eq_sum] at hkl
          have heq : (∑ k : Fin (n + 1), ((q.map κ) k).toReal *
              Real.log ((q.map κ k).toReal / (PK k).toReal)) / Real.log 2 =
              -pmfEntropyBase 2 (q.map κ) +
                ∑ k : Fin (n + 1), ((q.map κ) k).toReal * (-Real.logb 2 (PK k).toReal) := by
            rw [pmfEntropyBase_def, Nat.cast_ofNat, ← neg_div, ← sum_neg_distrib]
            simp_rw [Real.logb, mul_neg, mul_div_assoc', ← neg_div, ← sum_div, ← add_div]
            congr 1; rw [← sum_add_distrib]
            refine sum_congr rfl fun k _ ↦ ?_
            rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q.map κ k)) with hq0 | hqpos
            · rw [← hq0]; simp
            · have hPKpos : 0 < (PK k).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg
                (fun h0 ↦ hqpos.ne' (hsupp κ hκ k h0.symm))
              rw [Real.negMulLog_def, Real.log_div hqpos.ne' hPKpos.ne']; ring
          linarith [div_nonneg hkl log_two_pos.le]
    calc ∑ κ : Θ → Fin (n + 1), (pK_map κ).toReal * pmfEntropyBase 2 (q.map fun θ ↦ κ θ)
        ≤ ∑ κ : Θ → Fin (n + 1), (pK_map κ).toReal *
            ∑ k : Fin (n + 1), ((q.map κ) k).toReal * (-Real.logb 2 (PK k).toReal) :=
          sum_le_sum fun κ _ ↦ hterm_le κ
      _ = ∑ k : Fin (n + 1), (PK k).toReal * (-Real.logb 2 (PK k).toReal) := by
          simp_rw [mul_sum]; rw [Finset.sum_comm]
          exact sum_congr rfl fun k _ ↦ by simp_rw [← mul_assoc, ← sum_mul, ← hPK_mix k]
      _ = pmfEntropyBase 2 PK := by
          rw [pmfEntropyBase_def, Nat.cast_ofNat, sum_div]
          exact sum_congr rfl fun k _ ↦ by rw [Real.logb, Real.negMulLog_def]; ring
  have hmeas_ik : ∀ (θ : Θ) (p : Fin (n + 1) × Fin (n + 1)),
      MeasurableSet {ω | (gIdx θ ω, KIdx θ ω) = p} := fun θ ⟨i, k⟩ ↦ by
    rw [show {ω | (gIdx θ ω, KIdx θ ω) = (i, k)} = {ω | gIdx θ ω = i} ∩ {ω | KIdx θ ω = k} from
      by ext ω; simp [Prod.ext_iff]]
    exact ((hgIdx_meas θ) (measurableSet_singleton i)).inter (hmeas_K_single θ k)
  have hsum_ik : ∀ (θ : Θ) (i : Fin (n + 1)),
      ∑ k : Fin (n + 1), P.real {ω | gIdx θ ω = i ∧ KIdx θ ω = k} = w θ i := fun θ i ↦ by
    simp_rw [show ∀ k : Fin (n + 1),
      {ω | gIdx θ ω = i ∧ KIdx θ ω = k} = {ω | (gIdx θ ω, KIdx θ ω) = (i, k)} from
      fun k ↦ by ext ω; simp [Prod.ext_iff]]
    rw [← Finset.sum_image (f := fun p ↦ P.real {ω | (gIdx θ ω, KIdx θ ω) = p})
        (g := fun k ↦ (i, k)) (by simp [Function.Injective]),
      measureReal_biUnion_eq P (fun ω ↦ (gIdx θ ω, KIdx θ ω)) (hmeas_ik θ),
      show {ω | (gIdx θ ω, KIdx θ ω) ∈ Finset.univ.image (fun k ↦ (i, k))} =
        {ω | gIdx θ ω = i} from by ext ω; simp [eq_comm],
      prob_gIdx_eq_on (w θ) (hw_nn θ) (hw_sum θ) (S θ) (hS_def θ) (hS_ne θ) i]
  have hE_log : ∑ k : Fin (n + 1), (PK k).toReal * Real.logb 2 ((k : ℝ) + 1) ≤
      channelMutualInfo q W + 1 / Real.log 2 := by
    have hsplit : ∀ θ : Θ, ∀ i ∈ S θ,
        (∑ k : Fin (n + 1), P.real {ω | gIdx θ ω = i ∧ KIdx θ ω = k} * ((k : ℝ) + 1)) ≤
          w θ i * (1 + w θ i / μ i) := fun θ i hi ↦ by
      let p_ik : Fin (n + 1) → ℝ := fun k ↦ P.real {ω | gIdx θ ω = i ∧ KIdx θ ω = k}
      have hp_k_sum : ∑ k : Fin (n + 1), p_ik k * (k : ℝ) =
          ∑ j ∈ Finset.univ.erase i, P.real {ω | gIdx θ ω = i ∧ ω j / μ j < ω i / μ i} := by
        have hpt : ∀ ω : Fin (n + 1) → ℝ,
            (∑ k : Fin (n + 1), ((k : ℕ) : ℝ) *
              ({ω' | gIdx θ ω' = i ∧ KIdx θ ω' = k}.indicator (1 : (Fin (n + 1) → ℝ) → ℝ) ω)) =
            ∑ j ∈ Finset.univ.erase i,
              ({ω' | gIdx θ ω' = i ∧ ω' j / μ j < ω' i / μ i}.indicator
                (1 : (Fin (n + 1) → ℝ) → ℝ) ω) := fun ω ↦ by
          by_cases hω : gIdx θ ω = i
          · rw [Finset.sum_eq_single (KIdx θ ω) (fun k _ hk ↦ by simp [hk.symm])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, hω, and_self,
              Pi.one_apply, mul_one]
            have hr : (KIdx θ ω : ℕ) = ∑ j ∈ Finset.univ.erase i,
                if ω j / μ j < ω i / μ i then 1 else 0 := by
              dsimp [KIdx, rank]; rw [hω, Finset.card_filter]
              exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm.trans (by simp)
            rw [hr, Nat.cast_sum]
            exact sum_congr rfl fun j _ ↦ by by_cases hj : ω j / μ j < ω i / μ i <;> simp [hj, hω]
          · simp [hω]
        have hm1 : ∀ k : Fin (n + 1), MeasurableSet {ω' | gIdx θ ω' = i ∧ KIdx θ ω' = k} :=
          fun k ↦ ((hgIdx_meas θ) (measurableSet_singleton i)).inter (hmeas_K_single θ k)
        have hm2 : ∀ j : Fin (n + 1),
            MeasurableSet {ω' | gIdx θ ω' = i ∧ ω' j / μ j < ω' i / μ i} :=
          fun j ↦ ((hgIdx_meas θ) (measurableSet_singleton i)).inter (measurableSet_lt
            ((measurable_pi_apply j).div_const _) ((measurable_pi_apply i).div_const _))
        have hintL : ∀ k : Fin (n + 1), Integrable (fun ω ↦ ((k : ℕ) : ℝ) *
            {ω' | gIdx θ ω' = i ∧ KIdx θ ω' = k}.indicator
              (1 : (Fin (n + 1) → ℝ) → ℝ) ω) P :=
          fun k ↦ ((integrable_const (1 : ℝ)).indicator (hm1 k)).const_mul _
        have hintR : ∀ j : Fin (n + 1), Integrable (fun ω ↦
            {ω' | gIdx θ ω' = i ∧ ω' j / μ j < ω' i / μ i}.indicator
              (1 : (Fin (n + 1) → ℝ) → ℝ) ω) P :=
          fun j ↦ (integrable_const (1 : ℝ)).indicator (hm2 j)
        have hint_eq := congrArg (fun F : (Fin (n + 1) → ℝ) → ℝ ↦ ∫ ω, F ω ∂P) (funext hpt)
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun k _ ↦ hintL k),
          MeasureTheory.integral_finsetSum (Finset.univ.erase i)
            (fun j _ ↦ hintR j)] at hint_eq
        have hi1 : ∀ k, ∫ ω, {ω' | gIdx θ ω' = i ∧ KIdx θ ω' = k}.indicator
            (1 : (Fin (n + 1) → ℝ) → ℝ) ω ∂P = p_ik k :=
          fun k ↦ integral_indicator_one (hm1 k)
        have hi2 : ∀ j, ∫ ω, {ω' | gIdx θ ω' = i ∧ ω' j / μ j < ω' i / μ i}.indicator
            (1 : (Fin (n + 1) → ℝ) → ℝ) ω ∂P =
            P.real {ω' | gIdx θ ω' = i ∧ ω' j / μ j < ω' i / μ i} :=
          fun j ↦ integral_indicator_one (hm2 j)
        simp_rw [integral_const_mul, hi1, hi2] at hint_eq
        simpa [mul_comm] using hint_eq
      have hbound_j : ∑ j ∈ Finset.univ.erase i,
          P.real {ω | gIdx θ ω = i ∧ ω j / μ j < ω i / μ i} ≤ (w θ i) ^ 2 / μ i := by
        calc ∑ j ∈ Finset.univ.erase i, P.real {ω | gIdx θ ω = i ∧ ω j / μ j < ω i / μ i}
            ≤ ∑ j ∈ Finset.univ.erase i, (w θ i) ^ 2 * (μ j / μ i) :=
              sum_le_sum fun j hj ↦ prob_gIdx_and_race_le μ (w θ) hμ_pos (hw_nn θ) (hw_sum θ)
                (S θ) (hS_def θ) (hS_ne θ) hi (Finset.mem_erase.mp hj).1
          _ = ((w θ i) ^ 2 / μ i) * ∑ j ∈ Finset.univ.erase i, μ j := by
              rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
          _ ≤ ((w θ i) ^ 2 / μ i) * 1 := mul_le_mul_of_nonneg_left
              ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦
                (hμ_pos _).le).trans_eq hμ_sum) (div_nonneg (sq_nonneg _) (hμ_pos i).le)
          _ = (w θ i) ^ 2 / μ i := mul_one _
      simp_rw [mul_add, mul_one, sum_add_distrib]
      rw [hsum_ik θ i, hp_k_sum]
      linarith [show w θ i * (1 + w θ i / μ i) = (w θ i) ^ 2 / μ i + w θ i by ring]
    have hlog_sum : ∀ θ : Θ, ∀ i ∈ S θ,
        ∑ k : Fin (n + 1), P.real {ω | gIdx θ ω = i ∧ KIdx θ ω = k} * Real.logb 2 ((k : ℝ) + 1) ≤
          w θ i * Real.logb 2 (1 + w θ i / μ i) := fun θ i hi ↦ by
      have hwi := (hS_def θ i).mp hi
      let p_ik : Fin (n + 1) → ℝ := fun k ↦ P.real {ω | gIdx θ ω = i ∧ KIdx θ ω = k}
      have hp_sum : ∑ k : Fin (n + 1), p_ik k = w θ i := hsum_ik θ i
      have hjens := sum_logb_le_logb_sum (Finset.univ : Finset (Fin (n + 1)))
        (p := fun k ↦ p_ik k / w θ i) (a := fun k ↦ (k : ℝ) + 1)
        (fun k _ ↦ div_nonneg measureReal_nonneg hwi.le)
        (by rw [← sum_div, hp_sum, div_self hwi.ne']) (fun k _ ↦ by positivity)
      have hMle : ∑ k : Fin (n + 1), (p_ik k / w θ i) * ((k : ℝ) + 1) ≤ 1 + w θ i / μ i := by
        simp_rw [div_mul_eq_mul_div, ← sum_div]
        exact (div_le_iff₀ hwi).mpr ((hsplit θ i hi).trans_eq (mul_comm _ _))
      have hMpos : 0 < ∑ k : Fin (n + 1), (p_ik k / w θ i) * ((k : ℝ) + 1) := by
        have hge : (1 : ℝ) ≤ ∑ k : Fin (n + 1), (p_ik k / w θ i) * ((k : ℝ) + 1) :=
          (show (1 : ℝ) = ∑ k : Fin (n + 1), (p_ik k / w θ i) * 1 by
            simp_rw [mul_one, ← sum_div, hp_sum, div_self hwi.ne']).trans_le (sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k.1])
                (div_nonneg measureReal_nonneg hwi.le))
        linarith
      have hlog_mono : Real.logb 2 (∑ k : Fin (n + 1), (p_ik k / w θ i) * ((k : ℝ) + 1)) ≤
          Real.logb 2 (1 + w θ i / μ i) :=
        div_le_div_of_nonneg_right (Real.log_le_log hMpos hMle) log_two_pos.le
      have hcomb := mul_le_mul_of_nonneg_left (hjens.trans hlog_mono) hwi.le
      rw [mul_sum] at hcomb
      exact hcomb.trans_eq' (sum_congr rfl fun k _ ↦ by dsimp [p_ik]; field_simp [hwi.ne'])
    have hPK_eq : ∀ k : Fin (n + 1),
        (PK k).toReal = ∑ θ : Θ, (q θ).toReal *
          ∑ i ∈ S θ, P.real {ω | gIdx θ ω = i ∧ KIdx θ ω = k} := fun k ↦ by
      rw [hPK_toReal]; refine sum_congr rfl fun θ _ ↦ congrArg ((q θ).toReal * ·) ?_
      simp_rw [show ∀ i : Fin (n + 1),
        {ω | gIdx θ ω = i ∧ KIdx θ ω = k} = {ω | (gIdx θ ω, KIdx θ ω) = (i, k)} from
        fun i ↦ by ext ω; simp [Prod.ext_iff]]
      symm
      rw [← Finset.sum_image (f := fun p : Fin (n + 1) × Fin (n + 1) ↦
          P.real {ω | (gIdx θ ω, KIdx θ ω) = p}) (g := fun i ↦ (i, k))
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
        measureReal_biUnion_eq P (fun ω ↦ (gIdx θ ω, KIdx θ ω)) (hmeas_ik θ)]
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨_, _, hi, hk⟩ ↦ hk.symm,
        fun h ↦ ⟨gIdx θ ω, (minFinOn_mem_and_le (S θ) (hS_ne θ) _).1, rfl, h.symm⟩⟩
    calc ∑ k : Fin (n + 1), (PK k).toReal * Real.logb 2 ((k : ℝ) + 1)
        = ∑ θ : Θ, (q θ).toReal * ∑ i ∈ S θ, ∑ k : Fin (n + 1),
            P.real {ω | gIdx θ ω = i ∧ KIdx θ ω = k} * Real.logb 2 ((k : ℝ) + 1) := by
          simp_rw [hPK_eq, sum_mul]; rw [Finset.sum_comm]
          refine sum_congr rfl fun θ _ ↦ ?_
          simp_rw [mul_assoc, ← mul_sum, sum_mul]
          exact congrArg ((q θ).toReal * ·) Finset.sum_comm
      _ ≤ ∑ θ : Θ, (q θ).toReal * ∑ i ∈ S θ, w θ i * Real.logb 2 (1 + w θ i / μ i) :=
          sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
            (sum_le_sum fun i hi ↦ hlog_sum θ i hi) ENNReal.toReal_nonneg
      _ ≤ ∑ θ : Θ, (q θ).toReal *
            ∑ i ∈ S θ, (w θ i * Real.logb 2 (w θ i / μ i) + μ i / Real.log 2) := by
          refine sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦ ?_)
            ENNReal.toReal_nonneg
          have hwi := (hS_def θ i).mp hi; have hμi := hμ_pos i
          have h2 := mul_le_mul_of_nonneg_left (r_mul_logb_one_add_le (div_pos hwi hμi)) hμi.le
          have h3 : μ i * ((w θ i / μ i) * Real.logb 2 (1 + w θ i / μ i)) =
              w θ i * Real.logb 2 (1 + w θ i / μ i) := by field_simp [hμi.ne']
          have h4 : μ i * ((w θ i / μ i) * Real.logb 2 (w θ i / μ i) + 1 / Real.log 2) =
              w θ i * Real.logb 2 (w θ i / μ i) + μ i / Real.log 2 := by field_simp [hμi.ne']
          linarith
      _ = (∑ θ : Θ, ∑ i ∈ S θ, (q θ).toReal * w θ i * Real.logb 2 (w θ i / μ i)) +
            ∑ θ : Θ, (q θ).toReal * (∑ i ∈ S θ, μ i) / Real.log 2 := by
          simp_rw [sum_add_distrib, mul_add, sum_add_distrib]
          congr 1
          · refine sum_congr rfl fun θ _ ↦ ?_; rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
          · refine sum_congr rfl fun θ _ ↦ ?_; rw [← sum_div, ← mul_div_assoc]
      _ ≤ channelMutualInfo q W + 1 / Real.log 2 := by
          have hmi : (∑ θ : Θ, ∑ i ∈ S θ, (q θ).toReal * w θ i * Real.logb 2 (w θ i / μ i)) =
              channelMutualInfo q W := by
            rw [channelMutualInfo_eq_sum]; symm
            refine sum_congr rfl fun θ _ ↦ ?_
            rw [← hsum_L₁ (fun ℓ ↦ (q θ).toReal * (W θ ℓ).toReal *
                Real.logb 2 ((W θ ℓ).toReal / (channelOutputPMF q W ℓ).toReal)) fun ℓ h0 ↦ by
              have hW0 : W θ ℓ = 0 := by by_contra hne0; exact absurd h0 (hmem_L₁ θ ℓ hne0)
              simp [hW0]]
            refine (Finset.sum_subset (subset_univ (S θ)) fun i _ hi ↦ ?_).symm
            have hw0 : w θ i = 0 :=
              le_antisymm (not_lt.mp ((hS_def θ i).not.mp hi)) (hw_nn θ i)
            change (q θ).toReal * w θ i * Real.logb 2 (w θ i / μ i) = 0; simp [hw0]
          have hμ_bound : ∑ θ : Θ, (q θ).toReal * (∑ i ∈ S θ, μ i) / Real.log 2 ≤
              1 / Real.log 2 := by
            refine (sum_le_sum fun θ _ ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
                fun _ _ _ ↦ (hμ_pos _).le).trans_eq hμ_sum) ENNReal.toReal_nonneg)
              log_two_pos.le).trans_eq ?_
            simp_rw [mul_one, ← sum_div, q.sum_toReal_eq_one]
          linarith
  exact ⟨pF, hpF_map, hent_f_le_K.trans (hent_K_le_PK.trans
    (pmfEntropyBase_le_logb_plus_of_sum_logb_le PK (channelMutualInfo_nonneg q W) hE_log))⟩

end OrderStatsRace

section CaratheodoryDiscretization

private lemma sfrl_finite_fullSupport {Θ L : Type*} [Fintype Θ] [Nonempty Θ]
    [Fintype L] [Nonempty L] (q : PMF Θ) (hq : ∀ θ, q θ ≠ 0) (W : DiscreteChannel Θ L) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (pV : PMF V) (g : Θ → V → L),
      Fintype.card V ≤ Fintype.card Θ * (Fintype.card L - 1) + 2 ∧
      (∀ θ : Θ, pV.map (g θ) = W θ) ∧
      ∑ v : V, (pV v).toReal * pmfEntropyBase 2 (q.map fun θ ↦ g θ v) ≤
        channelMutualInfo q W + Real.logb 2 (channelMutualInfo q W + 1) +
          (2 / Real.log 2 + 1) := by
  classical
  obtain ⟨pF, hpF_map, hpF_ent⟩ := exists_dist_on_fun_of_fullSupport q hq W
  obtain ⟨ℓ₀⟩ := ‹Nonempty L›
  let L' := {ℓ : L // ℓ ≠ ℓ₀}
  have hL'_card : Fintype.card L' = Fintype.card L - 1 := Fintype.card_subtype_compl (· = ℓ₀)
  let d : ℕ := Fintype.card Θ * (Fintype.card L - 1)
  let e : Θ × L' ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, hL'_card])
  let Φ : (Θ → L) → (Fin d → ℝ) × ℝ := fun f ↦
    (fun k ↦ if f (e.symm k).1 = (e.symm k).2.1 then 1 else 0,
     pmfEntropyBase 2 (q.map fun θ ↦ f θ))
  let x₀ : (Fin d → ℝ) × ℝ := ∑ f : Θ → L, (pF f).toReal • Φ f
  have hx₀_mem : x₀ ∈ convexHull ℝ (Set.range Φ) := by
    have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (t := Finset.univ)
      (w := fun f ↦ (pF f).toReal) (z := Φ) (s := Set.range Φ)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (by rw [pF.sum_toReal_eq_one]; exact zero_lt_one)
      (fun f _ ↦ Set.mem_range_self f)
    rwa [Finset.centerMass_eq_of_sum_1 (Finset.univ : Finset (Θ → L)) Φ
      pF.sum_toReal_eq_one] at hcm
  obtain ⟨V, hFV, z, w, hz_range, haff, hw_pos, hw_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx₀_mem
  have hV_ne : Nonempty V := by
    by_contra hne; have _ : IsEmpty V := not_nonempty_iff.mp hne; simp at hw_sum
  have hcard_le : Fintype.card V ≤ d + 2 := haff.card_le_finrank_succ.trans <| Nat.succ_le_succ <|
    (Submodule.finrank_le _).trans_eq <| by
      rw [Module.finrank_prod, Module.finrank_fin_fun ℝ, Module.finrank_self]
  let pV : PMF V := PMF.ofFintype (fun v ↦ ENNReal.ofReal (w v)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ (hw_pos v).le, hw_sum, ENNReal.ofReal_one])
  have hpV_toReal : ∀ v : V, (pV v).toReal = w v := fun v ↦ by
    simp only [pV, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_pos v).le]
  choose zfun hzfun using fun v : V ↦ hz_range (Set.mem_range_self v)
  let g : Θ → V → L := fun θ v ↦ zfun v θ
  refine ⟨V, hFV, hV_ne, pV, g, hcard_le, ?_, ?_⟩
  · intro θ; ext ℓ
    rw [← ENNReal.toReal_eq_toReal_iff' ((pV.map _).apply_ne_top ℓ) ((W θ).apply_ne_top ℓ)]
    have hne_ℓ₀ : ∀ ℓ' : L, ℓ' ≠ ℓ₀ → (pV.map (g θ) ℓ').toReal = (W θ ℓ').toReal :=
      fun ℓ' hℓ' ↦ by
      have hcoord := congrArg (fun p : (Fin d → ℝ) × ℝ ↦ p.1 (e (θ, ⟨ℓ', hℓ'⟩))) hcomb
      simp only [x₀, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        ← hzfun, Φ, Equiv.symm_apply_apply] at hcoord
      have hlhs : (∑ v : V, w v * if g θ v = ℓ' then (1 : ℝ) else 0) =
          (pV.map (g θ) ℓ').toReal := by
        rw [pmf_map_toReal_eq, sum_filter]
        exact sum_congr rfl fun v _ ↦ by rw [hpV_toReal]; split_ifs <;> simp
      have hrhs : (∑ f : Θ → L, (pF f).toReal * if f θ = ℓ' then (1 : ℝ) else 0) =
          (W θ ℓ').toReal := by
        rw [← hpF_map θ, pmf_map_toReal_eq, sum_filter]
        exact sum_congr rfl fun f _ ↦ by split_ifs <;> simp
      dsimp only [g] at hlhs; linarith
    by_cases hℓ : ℓ = ℓ₀
    · rw [hℓ]
      have hsum1 := (pV.map (g θ)).sum_toReal_eq_one; have hsum2 := (W θ).sum_toReal_eq_one
      have hs1 := Finset.add_sum_erase Finset.univ (fun ℓ' ↦ (pV.map (g θ) ℓ').toReal)
        (Finset.mem_univ ℓ₀)
      have hs2 := Finset.add_sum_erase Finset.univ (fun ℓ' ↦ (W θ ℓ').toReal) (Finset.mem_univ ℓ₀)
      have hrest : ∑ ℓ' ∈ Finset.univ.erase ℓ₀, (pV.map (g θ) ℓ').toReal =
          ∑ ℓ' ∈ Finset.univ.erase ℓ₀, (W θ ℓ').toReal :=
        sum_congr rfl fun ℓ' hmem ↦ hne_ℓ₀ ℓ' (Finset.mem_erase.mp hmem).1
      linarith
    · exact hne_ℓ₀ ℓ hℓ
  · have hcoord2 := congrArg (fun p : (Fin d → ℝ) × ℝ ↦ p.2) hcomb
    simp only [x₀, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Φ] at hcoord2
    have hlhs : (∑ v : V, (pV v).toReal * pmfEntropyBase 2 (q.map fun θ ↦ g θ v)) =
        ∑ v : V, w v * (z v).2 := sum_congr rfl fun v _ ↦ by rw [hpV_toReal, ← hzfun v]
    linarith [hpF_ent]

end CaratheodoryDiscretization

section MainTheorems

private lemma pmf_map_mix {α β : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α)
    (f : α → β) : (p.mix hab q).map f = (p.map f).mix hab (q.map f) := by
  classical
  ext y; simp only [PMF.map_apply, PMF.mix_apply]
  simp_rw [show ∀ x : α, (if y = f x then (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * q x else 0) =
      (a : ℝ≥0∞) * (if y = f x then p x else 0) + (b : ℝ≥0∞) * (if y = f x then q x else 0)
    from fun x ↦ by split_ifs <;> simp, tsum_add, ENNReal.tsum_mul_left]

private lemma pmfEntropyBase_mix_ge_left {Θ L : Type*} [Fintype L]
    {a b : ℝ≥0} (hab : a + b = 1) (q u : PMF Θ) (f : Θ → L) :
    (a : ℝ) * pmfEntropyBase 2 (q.map f) ≤ pmfEntropyBase 2 ((q.mix hab u).map f) := by
  rw [pmf_map_mix, pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    linarith [add_mul_pmfShannonEntropyReal_le_mix hab (q.map f) (u.map f),
      mul_nonneg b.coe_nonneg (pmfShannonEntropyReal_nonneg (u.map f))]) log_two_pos.le

/-- **Finite-alphabet Strong Functional Representation Lemma** (Li & El Gamal 2018, Theorem 1):
for any finite nonempty `Θ`, `L`, prior `q : PMF Θ`, and channel `W : DiscreteChannel Θ L`,
there exist a finite nonempty auxiliary type `V` with `|V| ≤ |Θ|(|L| - 1) + 2`, a distribution
`pV : PMF V` independent of `Θ`, and a deterministic map `g : Θ → V → L` such that
`pV.map (g θ) = W θ` for all `θ` and `H_2(g(Θ, V) | V) ≤ I(Θ; L) + log_2(I(Θ; L) + 1) + 4`. -/
theorem sfrl_finite {Θ L : Type*} [Fintype Θ] [Nonempty Θ] [Fintype L] [Nonempty L]
    (q : PMF Θ) (W : DiscreteChannel Θ L) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (pV : PMF V) (g : Θ → V → L),
      Fintype.card V ≤ Fintype.card Θ * (Fintype.card L - 1) + 2 ∧
      (∀ θ : Θ, pV.map (g θ) = W θ) ∧
      ∑ v : V, (pV v).toReal * pmfEntropyBase 2 (q.map fun θ ↦ g θ v) ≤
        channelMutualInfo q W + Real.logb 2 (channelMutualInfo q W + 1) + 4 := by
  let u : PMF Θ := PMF.uniformFintype Θ
  let Φ : (Θ → ℝ) → ℝ := fun w ↦
    ((∑ ℓ : L, Real.negMulLog (∑ θ : Θ, w θ * (W θ ℓ).toReal)) -
      ∑ θ : Θ, w θ * pmfShannonEntropyReal (W θ)) / Real.log 2
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  have hΦ_pmf : ∀ p : PMF Θ, Φ (fun θ ↦ (p θ).toReal) = channelMutualInfo p W := fun p ↦ by
    dsimp [Φ]; rw [channelMutualInfo_def, pmfShannonEntropyReal_def]
    simp_rw [← toReal_channelOutputPMF_apply]
  let mixVec : ℝ → (Θ → ℝ) := fun t θ ↦ (1 - t) * (q θ).toReal + t * (u θ).toReal
  have hmix_cont : Continuous mixVec := continuous_pi fun _ ↦ by dsimp [mixVec]; fun_prop
  let B : ℝ → ℝ := fun t ↦
    (1 - t)⁻¹ * (Φ (mixVec t) + Real.logb 2 (max 0 (Φ (mixVec t)) + 1) + (2 / Real.log 2 + 1))
  have hB_cont : ContinuousAt B 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ (1 - t)⁻¹) 0 :=
      (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
    have h2 : ContinuousAt (fun t : ℝ ↦ Φ (mixVec t)) 0 :=
      hΦ_cont.continuousAt.comp hmix_cont.continuousAt
    have hpos : max 0 (Φ (mixVec 0)) + 1 ≠ 0 := by have := le_max_left 0 (Φ (mixVec 0)); linarith
    have hlog : ContinuousAt (fun x : ℝ ↦ Real.logb 2 (max 0 x + 1)) (Φ (mixVec 0)) :=
      ((Real.continuousAt_log hpos).comp (f := fun x : ℝ ↦ max 0 x + 1)
        ((continuous_const.max continuous_id).add continuous_const).continuousAt).div_const _
    exact h1.mul ((h2.add (hlog.comp (f := fun t : ℝ ↦ Φ (mixVec t)) h2)).add continuousAt_const)
  have hΦ0 : Φ (mixVec 0) = channelMutualInfo q W := by
    rw [show mixVec 0 = fun θ ↦ (q θ).toReal from funext fun θ ↦ by simp [mixVec], hΦ_pmf]
  have hstrict : B 0 < channelMutualInfo q W + Real.logb 2 (channelMutualInfo q W + 1) + 4 := by
    dsimp [B]; rw [hΦ0, max_eq_right (channelMutualInfo_nonneg q W), sub_zero, inv_one, one_mul]
    linarith [two_div_log_two_add_one_lt_four]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      B t < channelMutualInfo q W + Real.logb 2 (channelMutualInfo q W + 1) + 4 :=
    (hB_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hstrict)
  have hioo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one))
  obtain ⟨t, ht_B, ht0, ht1⟩ := (hev.and hioo).exists
  let b : ℝ≥0 := ⟨t, ht0.le⟩
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1.le⟩
  have hab : a + b = 1 := NNReal.eq (by change (1 - t) + t = 1; ring)
  let qt : PMF Θ := q.mix hab u
  have hqt_full : ∀ θ : Θ, qt θ ≠ 0 := fun θ ↦ by
    have hu : u θ ≠ 0 := by simp [u, ENNReal.natCast_ne_top]
    have hb0 : (b : ℝ≥0∞) ≠ 0 := fun h ↦
      ht0.ne' (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (ENNReal.coe_eq_zero.mp h))
    intro h0; simp only [qt, PMF.mix_apply, add_eq_zero, mul_eq_zero] at h0
    exact hu (h0.2.resolve_left hb0)
  have hqt_vec : (fun θ ↦ (qt θ).toReal) = mixVec t := by
    funext θ; simp only [qt, PMF.mix_apply]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top θ))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (u.apply_ne_top θ)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]; rfl
  have hI_eq : channelMutualInfo qt W = Φ (mixVec t) := by rw [← hΦ_pmf qt, hqt_vec]
  obtain ⟨V, hFV, hV_ne, pV, g, hcard, hmap, hent⟩ := sfrl_finite_fullSupport qt hqt_full W
  refine ⟨V, hFV, hV_ne, pV, g, hcard, hmap, ?_⟩
  have ha_pos : 0 < (1 - t) := sub_pos.mpr ht1
  have hconc : (1 - t) * ∑ v : V, (pV v).toReal * pmfEntropyBase 2 (q.map fun θ ↦ g θ v) ≤
      ∑ v : V, (pV v).toReal * pmfEntropyBase 2 (qt.map fun θ ↦ g θ v) := by
    rw [mul_sum]; refine sum_le_sum fun v _ ↦ ?_
    have ha_coe : (a : ℝ) = 1 - t := rfl
    rw [show (1 - t) * ((pV v).toReal * pmfEntropyBase 2 (q.map fun θ ↦ g θ v)) =
        (pV v).toReal * ((a : ℝ) * pmfEntropyBase 2 (q.map fun θ ↦ g θ v)) by
      rw [ha_coe]; ring]
    exact mul_le_mul_of_nonneg_left (pmfEntropyBase_mix_ge_left hab q u _) ENNReal.toReal_nonneg
  have hinv := mul_le_mul_of_nonneg_left (hconc.trans hent) (inv_nonneg.mpr ha_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul] at hinv
  have hBt : (1 - t)⁻¹ * (channelMutualInfo qt W +
      Real.logb 2 (channelMutualInfo qt W + 1) + (2 / Real.log 2 + 1)) = B t := by
    dsimp [B]; rw [hI_eq, max_eq_right (hI_eq ▸ channelMutualInfo_nonneg qt W)]
  linarith [hinv, hBt, ht_B]

/-- Conditional mutual information identity for any independent auxiliary variable `V`:
`H_2(g(Θ, V) | V) = I(Θ; L) + I(Θ; V | L)` (with `L = g(Θ, V)` and `V ⊥ Θ`). -/
theorem sfrlCondEntropy_eq_channelMutualInfo_add_condMutualInfo {Θ V L : Type*}
    [Fintype Θ] [Fintype V] [Fintype L]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (q : PMF Θ) (pV : PMF V) (W : DiscreteChannel Θ L)
    (g : Θ → V → L) (hg : ∀ θ : Θ, pV.map (g θ) = W θ) :
    sfrlCondEntropy q pV g =
      channelMutualInfo q W +
        condMutualInfoRVReal Prod.fst Prod.snd (fun x : Θ × V ↦ g x.1 x.2)
          (q.toMeasure.prod pV.toMeasure) / Real.log 2 := by
  classical
  let P : Measure (Θ × V) := q.toMeasure.prod pV.toMeasure
  let U : Θ × V → Θ := Prod.fst
  let Vrv : Θ × V → V := Prod.snd
  let Lrv : Θ × V → L := fun x ↦ g x.1 x.2
  have hU : AEMeasurable U P := measurable_fst.aemeasurable
  have hV : AEMeasurable Vrv P := measurable_snd.aemeasurable
  have hL : AEMeasurable Lrv P := (measurable_of_finite _).aemeasurable
  have hcond_LV : condEntropyRVReal Lrv Vrv P / Real.log 2 = sfrlCondEntropy q pV g := by
    rw [condEntropyRVReal_def, condEntropyReal_def, sfrlCondEntropy_def, sum_div]
    refine sum_congr rfl fun v _ ↦ ?_
    have hρ_snd : (P.map fun x : Θ × V ↦ (Lrv x, Vrv x)).snd.real {v} = (pV v).toReal := by
      rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_finite _),
        show Prod.snd ∘ (fun x : Θ × V ↦ (Lrv x, Vrv x)) = Prod.snd from rfl,
        Measure.map_snd_prod, measure_univ, one_smul, Measure.real,
        pV.toMeasure_apply_singleton v (measurableSet_singleton v)]
    have hρ_sing : ∀ ℓ : L, (P.map fun x : Θ × V ↦ (Lrv x, Vrv x)).real {(ℓ, v)} =
        ((q.map fun θ ↦ g θ v) ℓ).toReal * (pV v).toReal := fun ℓ ↦ by
      have hpre : (fun x : Θ × V ↦ (Lrv x, Vrv x)) ⁻¹' {(ℓ, v)} = {θ : Θ | g θ v = ℓ} ×ˢ {v} := by
        ext ⟨θ, v'⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_prod, Set.mem_ofPred_eq, Lrv, Vrv]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
      rw [Measure.real, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
        hpre, Measure.prod_prod, ENNReal.toReal_mul,
        pV.toMeasure_apply_singleton v (measurableSet_singleton v)]
      congr 1; rw [← PMF.toMeasure_apply_singleton _ ℓ (measurableSet_singleton ℓ),
        ← PMF.toMeasure_map _ _ (measurable_of_finite _),
        Measure.map_apply (measurable_of_finite _) (measurableSet_singleton ℓ)]; rfl
    rw [pmfEntropyBase_def, ← mul_div_assoc, mul_sum]
    refine congrArg (· / Real.log 2) ?_
    simp only [hρ_snd, hρ_sing]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := pV v)) with hv0 | hvpos
    · simp [← hv0]
    · refine sum_congr rfl fun ℓ _ ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q.map (fun θ ↦ g θ v) ℓ)) with
        hq0 | hqpos
      · rw [← hq0]; simp
      · rw [Real.negMulLog_def, Real.log_div hvpos.ne' (mul_pos hqpos hvpos).ne',
          Real.log_mul hqpos.ne' hvpos.ne']; ring
  have hmap_UL : P.map (fun x : Θ × V ↦ (U x, Lrv x)) = (channelJointPMF q W).toMeasure := by
    rw [← (P.map (fun x : Θ × V ↦ (U x, Lrv x))).toPMF_toMeasure]; congr 1; ext ⟨θ, ℓ⟩
    have hpre : (fun x : Θ × V ↦ (U x, Lrv x)) ⁻¹' {(θ, ℓ)} = {θ} ×ˢ {v : V | g θ v = ℓ} := by
      ext ⟨θ', v⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_prod, Set.mem_ofPred_eq, U, Lrv]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩
    have hmap_val : pV.toMeasure {v : V | g θ v = ℓ} = W θ ℓ := by
      rw [← hg θ, ← PMF.toMeasure_apply_singleton (pV.map (g θ)) ℓ (measurableSet_singleton ℓ),
        ← PMF.toMeasure_map _ _ (measurable_of_finite _),
        Measure.map_apply (measurable_of_finite _) (measurableSet_singleton ℓ)]; rfl
    rw [Measure.toPMF_apply,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton (θ, ℓ)), hpre,
      Measure.prod_prod, q.toMeasure_apply_singleton θ (measurableSet_singleton θ),
      hmap_val, channelJointPMF_apply]
  have hUV : shannonEntropyRVReal (fun x : Θ × V ↦ (U x, Vrv x)) P =
      shannonEntropyRVReal U P + shannonEntropyRVReal Vrv P := by
    rw [shannonEntropyRVReal_def, show (fun x : Θ × V ↦ (U x, Vrv x)) = id from rfl,
      Measure.map_id, shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_prod,
      shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      show P.map U = q.toMeasure by
        dsimp [P, U]; rw [Measure.map_fst_prod, measure_univ, one_smul],
      show P.map Vrv = pV.toMeasure by
        dsimp [P, Vrv]; rw [Measure.map_snd_prod, measure_univ, one_smul],
      ← condEntropyReal_prod q.toMeasure pV.toMeasure]; ring
  have hUVL : shannonEntropyRVReal (fun x : Θ × V ↦ ((U x, Vrv x), Lrv x)) P =
      shannonEntropyRVReal (fun x : Θ × V ↦ (U x, Vrv x)) P := by
    rw [shannonEntropyRVReal_prod_eq_left (hU.prodMk hV) hL,
      show Lrv = (fun p : Θ × V ↦ g p.1 p.2) ∘ (fun x ↦ (U x, Vrv x)) from rfl,
      condEntropyRVReal_comp_self (measurable_of_finite _) (hU.prodMk hV), add_zero]
  have hcmi : condMutualInfoRVReal U Vrv Lrv P =
      condEntropyRVReal Lrv Vrv P - (mutualInfo (channelJointPMF q W).toMeasure).toReal := by
    have hmi : (mutualInfo (channelJointPMF q W).toMeasure).toReal =
        shannonEntropyRVReal U P + shannonEntropyRVReal Lrv P -
          shannonEntropyRVReal (fun x : Θ × V ↦ (U x, Lrv x)) P := by
      rw [toReal_mutualInfo_eq, ← hmap_UL, Measure.fst_map_prodMk₀ hU hL,
        Measure.snd_map_prodMk₀ hU hL, ← shannonEntropyRVReal_def, ← shannonEntropyRVReal_def,
        ← shannonEntropyRVReal_def]
    rw [condMutualInfoRVReal_def]
    linarith [shannonEntropyRVReal_prod_eq_right hU hL, shannonEntropyRVReal_prod_eq_right hV hL,
      shannonEntropyRVReal_prod_eq_right (hU.prodMk hV) hL,
      shannonEntropyRVReal_prod_eq_left hV hL,
      shannonEntropyRVReal_comp_equiv (e := MeasurableEquiv.prodComm) (hL.prodMk hV),
      hUV, hUVL, hmi]
  have hmi_eq := toReal_mutualInfo_channelJointPMF q W
  rw [← hcond_LV, ← hmi_eq, hcmi, sub_div, add_sub_cancel]

/-- Conditional mutual-information form of `sfrl_finite` (Li & El Gamal 2018, Theorem 1):
simultaneously provides `H_2(g(Θ, V) | V) = I(Θ; L) + I(Θ; V | L)` and
`I(Θ; V | L) ≤ log_2(I(Θ; L) + 1) + 4`. -/
theorem sfrl_finite_condMI {Θ L : Type*} [Fintype Θ] [Nonempty Θ] [Fintype L] [Nonempty L]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (q : PMF Θ) (W : DiscreteChannel Θ L) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (_ : MeasurableSpace V) (_ : MeasurableSingletonClass V)
      (pV : PMF V) (g : Θ → V → L),
      Fintype.card V ≤ Fintype.card Θ * (Fintype.card L - 1) + 2 ∧
      (∀ θ : Θ, pV.map (g θ) = W θ) ∧
      sfrlCondEntropy q pV g = channelMutualInfo q W +
        condMutualInfoRVReal Prod.fst Prod.snd (fun x : Θ × V ↦ g x.1 x.2)
          (q.toMeasure.prod pV.toMeasure) / Real.log 2 ∧
      condMutualInfoRVReal Prod.fst Prod.snd (fun x : Θ × V ↦ g x.1 x.2)
        (q.toMeasure.prod pV.toMeasure) / Real.log 2 ≤
        Real.logb 2 (channelMutualInfo q W + 1) + 4 := by
  obtain ⟨V, hFV, hV_ne, pV, g, hcard, hmap, hent⟩ := sfrl_finite q W
  let mV : MeasurableSpace V := ⊤
  have hmV : @MeasurableSingletonClass V mV := ⟨fun _ ↦ trivial⟩
  have hid := @sfrlCondEntropy_eq_channelMutualInfo_add_condMutualInfo _ _ _ _ _ _
    _ _ mV hmV _ _ q pV W g hmap
  refine ⟨V, hFV, hV_ne, mV, hmV, pV, g, hcard, hmap, hid, ?_⟩
  rw [← sfrlCondEntropy_def] at hent; linarith

end MainTheorems

end Papers.arxiv_2610_12211

end
