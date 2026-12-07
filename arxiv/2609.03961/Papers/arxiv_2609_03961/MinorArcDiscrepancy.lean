module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03961.BruedernPerelliDefs

import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2609_03961.AuxiliaryLemmas
import Papers.arxiv_2609_03961.MainTheorems
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Minor-Arc Bounds for the Smoothed Squarefree Sum and Major-Arc Discrepancy

This module formalizes the pointwise and supremum minor-arc estimates for the Abel-smoothed
squarefree exponential sum $\tilde S(\alpha; N)$ and the Brüdern–Perelli major-arc discrepancy
$\Xi(\alpha; N) = \tilde S(\alpha; N) - \tilde S^*(\alpha; N)$ over $\mathfrak{m}(Q)$ for
$N \ge 2$ and $1 \le Q \le \frac{1}{2} N^{1/2}$ in Section 6 (`sec:three`) of Nicolas Robles,
Alexandru Zaharescu, and Dirk Zeindler, *On the exponential sum over squarefree integers*
(`arXiv:2609.03961v1`), in Lean with standard axioms:

- **Non-vacuity and boundedness on minor arcs**: explicit minor-arc point
  $(\lfloor Q \rfloor + 1)^{-1} \in \mathfrak{m}(Q)$, nonemptiness `(minorArcs Q N).Nonempty`, and
  `BddAbove` for the norm images of `abelSqfreeExpSum` and `majorArcDiscrepancy`.
- **Smoothed exponential sum minor-arc bounds**: pointwise and supremum bounds
  $\sup_{\alpha \in \mathfrak{m}(Q)} \|\tilde S(\alpha; N)\| \le C (N / Q) \log(2N)^5$ via
  Dirichlet approximation, the Laplace representation of $\tilde S(\alpha; N)$, and the main
  rational-approximation theorem for $S(\alpha; x)$.
- **Major-arc discrepancy minor-arc bounds**: pointwise and supremum bounds
  $\sup_{\alpha \in \mathfrak{m}(Q)} \|\Xi(\alpha; N)\| \le C (N / Q) \log(2N)^5$ combining the
  smoothed minor-arc estimate with $\|\tilde S^*(\alpha; N)\| \le 2 N / Q$ on $\mathfrak{m}(Q)$.

## Main declarations

- `Papers.arxiv_2609_03961.inv_floor_add_one_mem_minorArcs`
- `Papers.arxiv_2609_03961.minorArcs_nonempty`
- `Papers.arxiv_2609_03961.bddAbove_norm_abelSqfreeExpSum_minorArcs`
- `Papers.arxiv_2609_03961.bddAbove_norm_majorArcDiscrepancy_minorArcs`
- `Papers.arxiv_2609_03961.exists_abelSqfreeExpSum_minorArcs_pointwise_bound`
- `Papers.arxiv_2609_03961.exists_abelSqfreeExpSum_minorArcs_bound`
- `Papers.arxiv_2609_03961.exists_majorArcDiscrepancy_minorArcs_pointwise_bound`
- `Papers.arxiv_2609_03961.exists_majorArcDiscrepancy_minorArcs_bound`
- `Papers.arxiv_2609_03961.minorArcDiscrepancy_hyp_witness`

## Source correspondence

- `squarefree_rzz_arxiv.tex` (Section 6, `sec:three`):
  - `cor:Xi` (`eq:Xi-sup`): `minorArcs_nonempty`,
    `exists_abelSqfreeExpSum_minorArcs_pointwise_bound`,
    `exists_abelSqfreeExpSum_minorArcs_bound`,
    `exists_majorArcDiscrepancy_minorArcs_pointwise_bound`,
    `exists_majorArcDiscrepancy_minorArcs_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

open Complex Filter MeasureTheory Real Set
open scoped BigOperators Topology

/-! ### Non-vacuity and boundedness on `minorArcs` -/

section MinorArcsNonempty

/-- Explicit minor-arc witness: whenever $N \ge 2$, $1 \le Q$, and $Q \le \frac{1}{2} N^{1/2}$,
the rational point $1 / (\lfloor Q \rfloor + 1)$ lies in $\mathfrak{m}(Q)$. -/
theorem inv_floor_add_one_mem_minorArcs {N Q : ℝ} (hN : 2 ≤ N) (hQ : 1 ≤ Q)
    (hQN : Q ≤ (1 / 2) * Real.sqrt N) :
    1 / ((⌊Q⌋₊ : ℝ) + 1) ∈ minorArcs Q N := by
  have hN_pos : 0 < N := by linarith only [hN]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  set q₀ : ℕ := ⌊Q⌋₊ + 1
  have hq₀_ge : 2 ≤ q₀ := by
    have : 1 ≤ ⌊Q⌋₊ := Nat.floor_pos.mpr hQ
    omega
  have hq₀_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr (by omega)
  have hq₀_cast : (q₀ : ℝ) = (⌊Q⌋₊ : ℝ) + 1 := by push_cast [q₀]; ring
  rw [ ← hq₀_cast]
  refine mem_minorArcs_iff.mpr ⟨⟨by positivity, ?_⟩, ?_⟩
  · exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ q₀)) hq₀_pos.le
  · intro hmem
    rcases mem_majorArcs_iff.mp hmem with ⟨-, r, hr1R, hrQR, b, -, hdist⟩
    have hr1 : 1 ≤ r := by exact_mod_cast hr1R
    have hr_lt : r < q₀ := by
      have hr_fl : r ≤ ⌊Q⌋₊ := Nat.le_floor hrQR
      omega
    have hm_ne : (r : ℤ) - b * (q₀ : ℤ) ≠ 0 := by
      rcases le_or_gt b 0 with hb | hb
      · have hbq : b * (q₀ : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (by omega)
        omega
      · have hbq : (q₀ : ℤ) ≤ b * (q₀ : ℤ) := le_mul_of_one_le_left (by omega) hb
        omega
    have hm_ge1 : (1 : ℝ) ≤ |(r : ℝ) - (b : ℝ) * (q₀ : ℝ)| := by
      exact_mod_cast Int.one_le_abs hm_ne
    have hmul_eq : (r : ℝ) - (b : ℝ) * (q₀ : ℝ) =
        (q₀ : ℝ) * ((r : ℝ) * (1 / (q₀ : ℝ)) - (b : ℝ)) := by
      field_simp [hq₀_pos.ne']
    have hq₀_le_2Q : (q₀ : ℝ) ≤ 2 * Q := by
      have hfl : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
      linarith only [hq₀_cast, hfl, hQ]
    have hQ_sq : Q ^ 2 ≤ N / 4 := by
      have hsq : Q ^ 2 ≤ ((1 / 2) * Real.sqrt N) ^ 2 :=
        pow_le_pow_left₀ hQ_pos.le hQN 2
      have hsqrt_sq : ((1 / 2) * Real.sqrt N) ^ 2 = N / 4 := by
        calc ((1 / 2) * Real.sqrt N) ^ 2 = (1 / 4) * Real.sqrt N ^ 2 := by ring
          _ = N / 4 := by rw [Real.sq_sqrt hN_pos.le]; ring
      linarith only [hsq, hsqrt_sq]
    have hm_le : |(r : ℝ) - (b : ℝ) * (q₀ : ℝ)| ≤ 1 / 2 := by
      rw [hmul_eq, abs_mul, abs_of_pos hq₀_pos]
      calc (q₀ : ℝ) * |(r : ℝ) * (1 / (q₀ : ℝ)) - (b : ℝ)|
          ≤ (2 * Q) * (Q / N) := mul_le_mul hq₀_le_2Q hdist (abs_nonneg _) (by positivity)
        _ = 2 * Q ^ 2 / N := by ring
        _ ≤ 2 * (N / 4) / N := by gcongr
        _ = 1 / 2 := by field_simp [hN_pos.ne']; ring
    linarith only [hm_ge1, hm_le]

/-- Nonemptiness of the minor arcs $\mathfrak{m}(Q)$ whenever $N \ge 2$, $1 \le Q$, and
$Q \le \frac{1}{2} N^{1/2}$. -/
theorem minorArcs_nonempty {N Q : ℝ} (hN : 2 ≤ N) (hQ : 1 ≤ Q)
    (hQN : Q ≤ (1 / 2) * Real.sqrt N) :
    (minorArcs Q N).Nonempty :=
  ⟨1 / ((⌊Q⌋₊ : ℝ) + 1), inv_floor_add_one_mem_minorArcs hN hQ hQN⟩

/-- The norm image of `abelSqfreeExpSum · N` over `minorArcs Q N` is bounded above for $N \ge 0$. -/
theorem bddAbove_norm_abelSqfreeExpSum_minorArcs {N : ℝ} (hN : 0 ≤ N) (Q : ℝ) :
    BddAbove ((fun α ↦ ‖abelSqfreeExpSum α N‖) '' minorArcs Q N) :=
  ⟨N, by rintro _ ⟨α, -, rfl⟩; exact norm_abelSqfreeExpSum_le α hN⟩

private lemma norm_majorArcApprox_le_two_mul_local {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcApprox N α‖ ≤ 2 * N := by
  have hNpos : 0 < N := by linarith only [hN]
  have hq : (1 : ℝ) ≤ (fareyCenter N α).den := by exact_mod_cast (fareyCenter N α).den_pos
  have hden : (1 : ℝ) ≤ 1 + N * |Int.fract α - (fareyCenter N α : ℝ)| := by
    linarith [mul_nonneg hNpos.le (abs_nonneg (Int.fract α - (fareyCenter N α : ℝ)))]
  exact (norm_majorArcApprox_le_on_arc hN α).trans <| by
    calc 2 * (N / (fareyCenter N α).den) / (1 + N * |Int.fract α - (fareyCenter N α : ℝ)|)
        ≤ 2 * (N / 1) / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hNpos.le zero_lt_one hq)
            zero_le_two)
          zero_lt_one hden
      _ = 2 * N := by ring

/-- The norm image of `majorArcDiscrepancy N` over `minorArcs Q N` is bounded above for
$N \ge 1$. -/
theorem bddAbove_norm_majorArcDiscrepancy_minorArcs {N : ℝ} (hN : 1 ≤ N) (Q : ℝ) :
    BddAbove ((fun α ↦ ‖majorArcDiscrepancy N α‖) '' minorArcs Q N) := by
  refine ⟨3 * N, ?_⟩
  rintro _ ⟨α, -, rfl⟩
  dsimp only
  rw [majorArcDiscrepancy_def]
  calc ‖abelSqfreeExpSum α N - majorArcApprox N α‖
      ≤ ‖abelSqfreeExpSum α N‖ + ‖majorArcApprox N α‖ := norm_sub_le _ _
    _ ≤ N + 2 * N := add_le_add (norm_abelSqfreeExpSum_le α (by linarith only [hN]))
        (norm_majorArcApprox_le_two_mul_local hN α)
    _ = 3 * N := by ring

end MinorArcsNonempty

/-! ### Laplace moment helpers and smoothed exponential sum minor-arc bounds -/

section LaplaceMinorArcs

private lemma norm_sqfreeExpSum_le_one_of_lt_two (α : ℝ) {x : ℝ} (hx2 : x < 2) :
    ‖sqfreeExpSum α x‖ ≤ 1 := by
  by_cases hx1 : x < 1
  · rw [sqfreeExpSum_of_lt_one α hx1, norm_zero]
    exact zero_le_one
  · push Not at hx1
    have hfl : ⌊x⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith only [hx1])).mpr ⟨by simpa using hx1, by norm_num; exact hx2⟩
    rw [sqfreeExpSum_def, hfl, Finset.Icc_self, Finset.sum_singleton, norm_mul,
      CircleMethod.norm_stdExp, mul_one, norm_pow]
    have hmu : ‖(ArithmeticFunction.moebius 1 : ℂ)‖ ≤ 1 := by simp
    nlinarith [norm_nonneg (ArithmeticFunction.moebius 1 : ℂ)]

private lemma measurable_norm_sqfreeExpSum (α : ℝ) :
    Measurable fun x : ℝ ↦ ‖sqfreeExpSum α x‖ := by
  have hsq : (fun x : ℝ ↦ sqfreeExpSum α x) = (fun k : ℕ ↦ sqfreeExpSum α k) ∘ Nat.floor :=
    funext fun x ↦ by simp [sqfreeExpSum_def]
  rw [show (fun x : ℝ ↦ ‖sqfreeExpSum α x‖) = norm ∘ (fun x : ℝ ↦ sqfreeExpSum α x) from rfl, hsq]
  exact continuous_norm.measurable.comp ((measurable_of_countable _).comp Nat.floor_mono.measurable)

private lemma integrableOn_norm_sqfreeExpSum_mul_exp (α : ℝ) {N : ℝ} (hN : 0 < N) :
    IntegrableOn (fun x : ℝ ↦ ‖sqfreeExpSum α x‖ * Real.exp (-x / N)) (Set.Ioi (0 : ℝ)) := by
  have hmaj : IntegrableOn (fun x : ℝ ↦ (2 * N) * Real.exp (-(1 / (2 * N)) * x))
      (Set.Ioi (0 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 1 / (2 * N))).const_mul (2 * N)
  refine hmaj.mono' (AEStronglyMeasurable.mul
    (measurable_norm_sqfreeExpSum α).aestronglyMeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  have hexp_le : x / (2 * N) ≤ Real.exp (x / (2 * N)) := by
    linarith [Real.add_one_le_exp (x / (2 * N))]
  have h1 : x ≤ (2 * N) * Real.exp (x / (2 * N)) := by
    have := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * N)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  calc ‖sqfreeExpSum α x‖ * Real.exp (-x / N)
      ≤ x * Real.exp (-x / N) :=
        mul_le_mul_of_nonneg_right (norm_sqfreeExpSum_le α hx.le) (Real.exp_pos _).le
    _ ≤ (2 * N * Real.exp (x / (2 * N))) * Real.exp (-x / N) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2 * N) * Real.exp (-(1 / (2 * N)) * x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma logScale_le_add_div {N x : ℝ} (hN : 0 < N) (hx : 0 < x) :
    logScale x ≤ logScale N + x / N := by
  have hmul : 2 * x = (2 * N) * (x / N) := by field_simp [hN.ne']
  rw [logScale_def, logScale_def, hmul, Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (div_pos hx hN)]

private lemma add_pow_five_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 5 ≤ 32 * (a ^ 5 + b ^ 5) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ 5 ≤ (2 * b) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
      _ = 32 * b ^ 5 := by ring
      _ ≤ 32 * (a ^ 5 + b ^ 5) := by
          have : 0 ≤ a ^ 5 := pow_nonneg ha 5
          linarith
  · calc (a + b) ^ 5 ≤ (2 * a) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
      _ = 32 * a ^ 5 := by ring
      _ ≤ 32 * (a ^ 5 + b ^ 5) := by
          have : 0 ≤ b ^ 5 := pow_nonneg hb 5
          linarith

private lemma integral_Ioc_zero_two_norm_sqfreeExpSum_le (α : ℝ) {N : ℝ} (hN : 0 < N) :
    ∫ x in Set.Ioc (0 : ℝ) 2, ‖sqfreeExpSum α x‖ * Real.exp (-x / N) ≤ 2 := by
  have hsub : Set.Ioc (0 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := Set.Ioc_subset_Ioi_self
  have hint := (integrableOn_norm_sqfreeExpSum_mul_exp α hN).mono_set hsub
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (0 : ℝ) 2) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hne2 : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (2 : ℝ) := by
    rw [ae_iff, show {x : ℝ | ¬ x ≠ (2 : ℝ)} = {(2 : ℝ)} by ext x; simp]
    exact measure_singleton _
  have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 2),
      ‖sqfreeExpSum α x‖ * Real.exp (-x / N) ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne2] with x hx hx2
    have hlt2 : x < 2 := lt_of_le_of_ne hx.2 hx2
    have hexp : Real.exp (-x / N) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hN.le)
    exact (mul_le_mul (norm_sqfreeExpSum_le_one_of_lt_two α hlt2) hexp
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  calc ∫ x in Set.Ioc (0 : ℝ) 2, ‖sqfreeExpSum α x‖ * Real.exp (-x / N)
      ≤ ∫ _x in Set.Ioc (0 : ℝ) 2, (1 : ℝ) := setIntegral_mono_ae_restrict hint h1 hae
    _ = 2 := by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]; norm_num

private lemma integrableOn_Ioi_two_pow_mul_logScale_pow_five_mul_exp (k : ℕ) {N : ℝ}
    (hN : 2 ≤ N) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * logScale x ^ 5 * Real.exp (-x / N)) (Set.Ioi (2 : ℝ)) ∧
      ∫ x in Set.Ioi (2 : ℝ), x ^ k * logScale x ^ 5 * Real.exp (-x / N) ≤
        32 * ((k.factorial : ℝ) + ((k + 5).factorial : ℝ)) * N ^ (k + 1) * logScale N ^ 5 := by
  have hN_pos : 0 < N := by linarith only [hN]
  have ha_pos : 0 < 1 / N := one_div_pos.mpr hN_pos
  have hL1 : 1 ≤ logScale N := one_le_logScale hN
  have hL5 : 1 ≤ logScale N ^ 5 := one_le_pow₀ hL1
  let g : ℝ → ℝ := fun x ↦
    (32 * logScale N ^ 5) * (x ^ k * Real.exp (-((1 / N) * x))) +
      (32 / N ^ 5) * (x ^ (k + 5) * Real.exp (-((1 / N) * x)))
  have hg_int0 : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha_pos).const_mul _).add
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k + 5) ha_pos).const_mul _)
  have hg_int2 : IntegrableOn g (Set.Ioi (2 : ℝ)) :=
    hg_int0.mono_set (Set.Ioi_subset_Ioi zero_le_two)
  have hcont_L : ContinuousOn logScale (Set.Ioi (2 : ℝ)) := by
    rw [funext logScale_def]
    exact Real.continuousOn_log.comp (continuous_const.mul continuous_id).continuousOn
      fun x hx ↦ ne_of_gt (mul_pos two_pos (lt_trans zero_lt_two hx))
  have hf_meas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k * logScale x ^ 5 * Real.exp (-x / N))
      (MeasureTheory.volume.restrict (Set.Ioi (2 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable (ContinuousOn.mul
      ((continuous_id.pow k).continuousOn.mul (hcont_L.pow 5))
      (Real.continuous_exp.comp (continuous_id.neg.div_const N)).continuousOn) measurableSet_Ioi
  have hle : ∀ x ∈ Set.Ioi (2 : ℝ), x ^ k * logScale x ^ 5 * Real.exp (-x / N) ≤ g x :=
    fun x hx ↦ by
      have hx2 : 2 < x := Set.mem_Ioi.mp hx
      have hx_pos : 0 < x := lt_trans zero_lt_two hx2
      have hL_pos : 0 ≤ logScale x := (logScale_pos (by linarith only [hx2])).le
      have hpow : logScale x ^ 5 ≤ 32 * (logScale N ^ 5 + (x / N) ^ 5) :=
        (pow_le_pow_left₀ hL_pos (logScale_le_add_div hN_pos hx_pos) 5).trans
          (add_pow_five_le (by positivity) (by positivity))
      calc x ^ k * logScale x ^ 5 * Real.exp (-x / N)
          ≤ x ^ k * (32 * (logScale N ^ 5 + (x / N) ^ 5)) * Real.exp (-x / N) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
              (Real.exp_pos _).le
        _ = g x := by
            dsimp [g]
            rw [div_pow, pow_add, show -((1 / N) * x) = -x / N by ring]
            ring
  have hf_int2 : IntegrableOn (fun x : ℝ ↦ x ^ k * logScale x ^ 5 * Real.exp (-x / N))
      (Set.Ioi (2 : ℝ)) := by
    refine hg_int2.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx2 : 2 < x := Set.mem_Ioi.mp hx
    have hx_pos : 0 < x := lt_trans zero_lt_two hx2
    have h_nn : 0 ≤ x ^ k * logScale x ^ 5 * Real.exp (-x / N) :=
      mul_nonneg (mul_nonneg (pow_nonneg hx_pos.le k)
        (pow_nonneg (logScale_pos (by linarith only [hx2])).le 5)) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg h_nn]
    exact hle x hx
  refine ⟨hf_int2, ?_⟩
  have hg_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦ by
    have hx_nn : 0 ≤ x := hx.le
    dsimp [g]; positivity
  have hg_eval : ∫ x in Set.Ioi (0 : ℝ), g x =
      32 * (k.factorial : ℝ) * N ^ (k + 1) * logScale N ^ 5 +
        32 * ((k + 5).factorial : ℝ) * N ^ (k + 1) := by
    dsimp [g]
    rw [integral_add ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha_pos).const_mul _)
        ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k + 5) ha_pos).const_mul _),
      integral_const_mul, integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi k ha_pos,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi (k + 5) ha_pos]
    have h1 : (k.factorial : ℝ) / (1 / N) ^ (k + 1) = (k.factorial : ℝ) * N ^ (k + 1) := by
      rw [one_div, inv_pow, div_inv_eq_mul]
    have h2 : (32 / N ^ 5) * (((k + 5).factorial : ℝ) / (1 / N) ^ (k + 5 + 1)) =
        32 * ((k + 5).factorial : ℝ) * N ^ (k + 1) := by
      rw [one_div, inv_pow, div_inv_eq_mul, show k + 5 + 1 = 5 + (k + 1) by omega, pow_add]
      have hN5 : N ^ 5 ≠ 0 := pow_ne_zero 5 hN_pos.ne'
      calc (32 / N ^ 5) * (((k + 5).factorial : ℝ) * (N ^ 5 * N ^ (k + 1)))
          = 32 * ((k + 5).factorial : ℝ) * N ^ (k + 1) * (N ^ 5 / N ^ 5) := by ring
        _ = 32 * ((k + 5).factorial : ℝ) * N ^ (k + 1) := by rw [div_self hN5, mul_one]
    rw [h1, h2]
    ring
  calc ∫ x in Set.Ioi (2 : ℝ), x ^ k * logScale x ^ 5 * Real.exp (-x / N)
      ≤ ∫ x in Set.Ioi (2 : ℝ), g x :=
        setIntegral_mono_on hf_int2 hg_int2 measurableSet_Ioi hle
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), g x :=
        setIntegral_mono_set hg_int0
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hg_nn))
          (Eventually.of_forall (Set.Ioi_subset_Ioi zero_le_two))
    _ = 32 * (k.factorial : ℝ) * N ^ (k + 1) * logScale N ^ 5 +
          32 * ((k + 5).factorial : ℝ) * N ^ (k + 1) := hg_eval
    _ ≤ 32 * ((k.factorial : ℝ) + ((k + 5).factorial : ℝ)) * N ^ (k + 1) * logScale N ^ 5 := by
        have hfac_nn : 0 ≤ ((k + 5).factorial : ℝ) * N ^ (k + 1) := by positivity
        nlinarith only [hfac_nn, hL5]

private lemma integrableOn_Ioi_two_logScale_pow_five_mul_exp {N : ℝ} (hN : 2 ≤ N) :
    IntegrableOn (fun x : ℝ ↦ logScale x ^ 5 * Real.exp (-x / N)) (Set.Ioi (2 : ℝ)) ∧
      ∫ x in Set.Ioi (2 : ℝ), logScale x ^ 5 * Real.exp (-x / N) ≤
        3872 * N * logScale N ^ 5 := by
  obtain ⟨hint, hbd⟩ := integrableOn_Ioi_two_pow_mul_logScale_pow_five_mul_exp 0 hN
  simp only [pow_zero, one_mul, zero_add, pow_one] at hint hbd
  have hf0 : (Nat.factorial 0 : ℝ) = 1 := by norm_num
  have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
  rw [hf0, hf5] at hbd
  exact ⟨hint, by linarith only [hbd]⟩

private lemma integrableOn_Ioi_two_mul_logScale_pow_five_mul_exp {N : ℝ} (hN : 2 ≤ N) :
    IntegrableOn (fun x : ℝ ↦ x * logScale x ^ 5 * Real.exp (-x / N)) (Set.Ioi (2 : ℝ)) ∧
      ∫ x in Set.Ioi (2 : ℝ), x * logScale x ^ 5 * Real.exp (-x / N) ≤
        23072 * N ^ 2 * logScale N ^ 5 := by
  obtain ⟨hint, hbd⟩ := integrableOn_Ioi_two_pow_mul_logScale_pow_five_mul_exp 1 hN
  simp only [pow_one] at hint hbd
  have hf1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num
  have hf6 : (Nat.factorial (1 + 5) : ℝ) = 720 := by norm_num
  rw [hf1, hf6] at hbd
  exact ⟨hint, by linarith only [hbd]⟩

/-- Pointwise minor-arc bound for the Abel-smoothed exponential sum: there is an absolute
constant $C > 0$ such that whenever $N \ge 2$, $1 \le Q \le \frac{1}{2} N^{1/2}$, and
$\alpha \in \mathfrak{m}(Q)$, one has
$\|\tilde S(\alpha; N)\| \le C (N / Q) \log(2N)^5$. -/
theorem exists_abelSqfreeExpSum_minorArcs_pointwise_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℝ}, 2 ≤ N → 1 ≤ Q → Q ≤ (1 / 2) * Real.sqrt N →
      ∀ α ∈ minorArcs Q N, ‖abelSqfreeExpSum α N‖ ≤ C * (N / Q) * logScale N ^ 5 := by
  obtain ⟨C_main, hC_main, hmain⟩ := exists_sqfreeExpSum_rat_approx_bound
  let C : ℝ := max 256 (1 + 2953216 * C_main)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro N Q hN hQ hQN α hα
  have hN_pos : 0 < N := by linarith only [hN]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hL1 : 1 ≤ logScale N := one_le_logScale hN
  have hL5 : 1 ≤ logScale N ^ 5 := one_le_pow₀ hL1
  have hsqrt_le_N : Real.sqrt N ≤ N :=
    Real.sqrt_le_iff.mpr ⟨hN_pos.le, by nlinarith only [hN]⟩
  have hQ_le_N : Q ≤ N := by linarith only [hQN, hsqrt_le_N, Real.sqrt_nonneg N]
  have hNQ_ge1 : 1 ≤ N / Q := (one_le_div hQ_pos).mpr hQ_le_N
  by_cases hQ128 : Q < 128
  · calc ‖abelSqfreeExpSum α N‖ ≤ N + 1 := norm_abelSqfreeExpSum_le_add_one α hN_pos.le
      _ ≤ 2 * N := by linarith only [hN]
      _ = (2 * Q) * (N / Q) := by field_simp [hQ_pos.ne']
      _ ≤ 256 * (N / Q) := mul_le_mul_of_nonneg_right (by linarith only [hQ128]) (by positivity)
      _ ≤ 256 * (N / Q) * logScale N ^ 5 := le_mul_of_one_le_right (by positivity) hL5
      _ ≤ C * (N / Q) * logScale N ^ 5 := by gcongr; exact le_max_left _ _
  · have hQ_ge : 128 ≤ Q := not_lt.mp hQ128
    let Q₀ : ℝ := Q / 64
    have hQ₀2 : 2 ≤ Q₀ := by dsimp [Q₀]; linarith only [hQ_ge]
    have hQ₀_pos : 0 < Q₀ := by linarith only [hQ₀2]
    have hH1 : 1 ≤ N / Q₀ :=
      (one_le_div hQ₀_pos).mpr (by dsimp [Q₀]; linarith only [hQ_le_N, hQ_ge])
    obtain ⟨b, r, hcop, hr1, hrNQ₀, happrox⟩ := exists_coprime_rat_approx α hH1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    rw [show 1 / (N / Q₀) = Q₀ / N by field_simp [hQ₀_pos.ne']] at happrox
    have hrQ₀ : Q₀ < (r : ℝ) := by
      by_contra! hr_le
      rw [mem_minorArcs_iff] at hα
      apply hα.2
      refine mem_majorArcs_iff.mpr ⟨hα.1, r, by exact_mod_cast hr1, ?_, b, hcop, ?_⟩
      · dsimp [Q₀] at hr_le; linarith only [hr_le, hQ_ge]
      · exact happrox.trans (div_le_div_of_nonneg_right (by dsimp [Q₀]; linarith only [hQ_ge])
          hN_pos.le)
    have hrat_cond : |α - (b : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 := by
      have hrQ₀_N : (r : ℝ) * Q₀ ≤ N := (le_div_iff₀ hQ₀_pos).mp hrNQ₀
      have hQ₀N_le : Q₀ / N ≤ 1 / (r : ℝ) :=
        (div_le_div_iff₀ hN_pos hr_pos).mpr (by linarith only [hrQ₀_N])
      have hrb : |(r : ℝ) * α - b| ≤ 1 / (r : ℝ) := happrox.trans hQ₀N_le
      have hrew : α - (b : ℝ) / r = ((r : ℝ) * α - b) / r := by field_simp [hr_pos.ne']
      rw [hrew, abs_div, abs_of_pos hr_pos]
      exact (div_le_div_of_nonneg_right hrb hr_pos.le).trans_eq (by ring)
    have hlap := abelSqfreeExpSum_eq_laplace_integral α hN_pos
    have hnorm_lap : ‖abelSqfreeExpSum α N‖ ≤
        (1 / N) * ∫ x in Set.Ioi (0 : ℝ), ‖sqfreeExpSum α x‖ * Real.exp (-x / N) := by
      rw [hlap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi
        fun x _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hint_all := integrableOn_norm_sqfreeExpSum_mul_exp α hN_pos
    have hsub_02 : Set.Ioc (0 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := Set.Ioc_subset_Ioi_self
    have hsplit : ∫ x in Set.Ioi (0 : ℝ), ‖sqfreeExpSum α x‖ * Real.exp (-x / N) =
        (∫ x in Set.Ioc (0 : ℝ) 2, ‖sqfreeExpSum α x‖ * Real.exp (-x / N)) +
          ∫ x in Set.Ioi (2 : ℝ), ‖sqfreeExpSum α x‖ * Real.exp (-x / N) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_two,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint_all.mono_set hsub_02)
          (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_two))]
    obtain ⟨hint_L0, hbd_L0⟩ := integrableOn_Ioi_two_logScale_pow_five_mul_exp hN
    obtain ⟨hint_L1, hbd_L1⟩ := integrableOn_Ioi_two_mul_logScale_pow_five_mul_exp hN
    have hbd_tail : ∫ x in Set.Ioi (2 : ℝ), ‖sqfreeExpSum α x‖ * Real.exp (-x / N) ≤
        (C_main / r) * (23072 * N ^ 2 * logScale N ^ 5) +
          (C_main * r) * (3872 * N * logScale N ^ 5) := by
      have hmaj_int : IntegrableOn (fun x : ℝ ↦
          (C_main / r) * (x * logScale x ^ 5 * Real.exp (-x / N)) +
            (C_main * r) * (logScale x ^ 5 * Real.exp (-x / N))) (Set.Ioi (2 : ℝ)) :=
        (hint_L1.const_mul _).add (hint_L0.const_mul _)
      have hpt : ∀ x ∈ Set.Ioi (2 : ℝ), ‖sqfreeExpSum α x‖ * Real.exp (-x / N) ≤
          (C_main / r) * (x * logScale x ^ 5 * Real.exp (-x / N)) +
            (C_main * r) * (logScale x ^ 5 * Real.exp (-x / N)) := fun x hx ↦ by
        have hx2 : 2 ≤ x := (Set.mem_Ioi.mp hx).le
        have hmain_x := hmain hx2 hr1 hcop hrat_cond
        calc ‖sqfreeExpSum α x‖ * Real.exp (-x / N)
            ≤ (C_main * (x / r + r) * logScale x ^ 5) * Real.exp (-x / N) :=
              mul_le_mul_of_nonneg_right hmain_x (Real.exp_pos _).le
          _ = _ := by ring
      calc ∫ x in Set.Ioi (2 : ℝ), ‖sqfreeExpSum α x‖ * Real.exp (-x / N)
          ≤ ∫ x in Set.Ioi (2 : ℝ),
              ((C_main / r) * (x * logScale x ^ 5 * Real.exp (-x / N)) +
                (C_main * r) * (logScale x ^ 5 * Real.exp (-x / N))) :=
            setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_two))
              hmaj_int measurableSet_Ioi hpt
        _ = (C_main / r) * (∫ x in Set.Ioi (2 : ℝ), x * logScale x ^ 5 * Real.exp (-x / N)) +
              (C_main * r) * (∫ x in Set.Ioi (2 : ℝ), logScale x ^ 5 * Real.exp (-x / N)) := by
            rw [integral_add (hint_L1.const_mul _) (hint_L0.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (C_main / r) * (23072 * N ^ 2 * logScale N ^ 5) +
              (C_main * r) * (3872 * N * logScale N ^ 5) := by gcongr
    have hNr_add_r : N / (r : ℝ) + (r : ℝ) ≤ 128 * (N / Q) := by
      have hNr : N / (r : ℝ) ≤ N / Q₀ := div_le_div_of_nonneg_left hN_pos.le hQ₀_pos hrQ₀.le
      have hNQ₀_eq : N / Q₀ = 64 * (N / Q) := by dsimp [Q₀]; ring
      linarith only [hNr, hrNQ₀, hNQ₀_eq]
    have hhead : (1 / N) * ∫ x in Set.Ioc (0 : ℝ) 2, ‖sqfreeExpSum α x‖ * Real.exp (-x / N) ≤
        (N / Q) * logScale N ^ 5 := by
      have h2 : (1 / N) * ∫ x in Set.Ioc (0 : ℝ) 2, ‖sqfreeExpSum α x‖ * Real.exp (-x / N) ≤
          2 / N :=
        (mul_le_mul_of_nonneg_left (integral_Ioc_zero_two_norm_sqfreeExpSum_le α hN_pos)
          (by positivity : 0 ≤ 1 / N)).trans_eq (by ring)
      have h2N : 2 / N ≤ 1 := (div_le_one hN_pos).mpr hN
      have h1_le : 1 ≤ (N / Q) * logScale N ^ 5 := one_le_mul_of_one_le_of_one_le hNQ_ge1 hL5
      exact h2.trans (h2N.trans h1_le)
    have htail_div : (1 / N) * ((C_main / r) * (23072 * N ^ 2 * logScale N ^ 5) +
          (C_main * r) * (3872 * N * logScale N ^ 5)) ≤
        2953216 * C_main * (N / Q) * logScale N ^ 5 := by
      have hrew : (1 / N) * ((C_main / r) * (23072 * N ^ 2 * logScale N ^ 5) +
            (C_main * r) * (3872 * N * logScale N ^ 5)) =
          C_main * (23072 * (N / r) + 3872 * (r : ℝ)) * logScale N ^ 5 := by
        field_simp [hN_pos.ne', hr_pos.ne']
      rw [hrew]
      have hlin : 23072 * (N / (r : ℝ)) + 3872 * (r : ℝ) ≤ 23072 * (N / (r : ℝ) + (r : ℝ)) := by
        linarith only [hr_pos]
      calc C_main * (23072 * (N / r) + 3872 * (r : ℝ)) * logScale N ^ 5
          ≤ C_main * (23072 * (N / r + (r : ℝ))) * logScale N ^ 5 := by gcongr
        _ ≤ C_main * (23072 * (128 * (N / Q))) * logScale N ^ 5 := by gcongr
        _ = 2953216 * C_main * (N / Q) * logScale N ^ 5 := by ring
    rw [hsplit, mul_add] at hnorm_lap
    have htail_step : (1 / N) * ∫ x in Set.Ioi (2 : ℝ), ‖sqfreeExpSum α x‖ * Real.exp (-x / N) ≤
        2953216 * C_main * (N / Q) * logScale N ^ 5 :=
      (mul_le_mul_of_nonneg_left hbd_tail (by positivity)).trans htail_div
    calc ‖abelSqfreeExpSum α N‖
        ≤ (1 + 2953216 * C_main) * (N / Q) * logScale N ^ 5 := by
          linarith only [hnorm_lap, hhead, htail_step]
      _ ≤ C * (N / Q) * logScale N ^ 5 := by gcongr; exact le_max_right _ _

/-- Supremum minor-arc bound for the Abel-smoothed exponential sum: there is an absolute
constant $C > 0$ such that for all $N \ge 2$ and $1 \le Q \le \frac{1}{2} N^{1/2}$,
$\sup_{\alpha \in \mathfrak{m}(Q)} \|\tilde S(\alpha; N)\| \le C (N / Q) \log(2N)^5$. -/
theorem exists_abelSqfreeExpSum_minorArcs_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℝ}, 2 ≤ N → 1 ≤ Q → Q ≤ (1 / 2) * Real.sqrt N →
      sSup ((fun α ↦ ‖abelSqfreeExpSum α N‖) '' minorArcs Q N) ≤
        C * (N / Q) * logScale N ^ 5 := by
  obtain ⟨C, hC, hpt⟩ := exists_abelSqfreeExpSum_minorArcs_pointwise_bound
  refine ⟨C, hC, fun {N Q} hN hQ hQN ↦ ?_⟩
  refine csSup_le ((minorArcs_nonempty hN hQ hQN).image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  exact hpt hN hQ hQN α hα

/-- Pointwise minor-arc bound for the major-arc discrepancy $\Xi(\alpha; N)$: there is an
absolute constant $C > 0$ such that whenever $N \ge 2$, $1 \le Q \le \frac{1}{2} N^{1/2}$, and
$\alpha \in \mathfrak{m}(Q)$, one has
$\|\Xi(\alpha; N)\| \le C (N / Q) \log(2N)^5$. -/
theorem exists_majorArcDiscrepancy_minorArcs_pointwise_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℝ}, 2 ≤ N → 1 ≤ Q → Q ≤ (1 / 2) * Real.sqrt N →
      ∀ α ∈ minorArcs Q N, ‖majorArcDiscrepancy N α‖ ≤ C * (N / Q) * logScale N ^ 5 := by
  obtain ⟨C₁, hC₁, hpt⟩ := exists_abelSqfreeExpSum_minorArcs_pointwise_bound
  refine ⟨C₁ + 2, by linarith only [hC₁], fun {N Q} hN hQ hQN α hα ↦ ?_⟩
  have hL1 : 1 ≤ logScale N := one_le_logScale hN
  have hL5 : 1 ≤ logScale N ^ 5 := one_le_pow₀ hL1
  have hS_star : ‖majorArcApprox N α‖ ≤ 2 * (N / Q) * logScale N ^ 5 := by
    calc ‖majorArcApprox N α‖
        ≤ 2 * N / Q := norm_majorArcApprox_le_of_mem_minorArcs (by linarith only [hN]) hQ hα
      _ = 2 * (N / Q) := by ring
      _ ≤ 2 * (N / Q) * logScale N ^ 5 :=
          le_mul_of_one_le_right (by positivity) hL5
  rw [majorArcDiscrepancy_def]
  calc ‖abelSqfreeExpSum α N - majorArcApprox N α‖
      ≤ ‖abelSqfreeExpSum α N‖ + ‖majorArcApprox N α‖ := norm_sub_le _ _
    _ ≤ C₁ * (N / Q) * logScale N ^ 5 + 2 * (N / Q) * logScale N ^ 5 :=
        add_le_add (hpt hN hQ hQN α hα) hS_star
    _ = (C₁ + 2) * (N / Q) * logScale N ^ 5 := by ring

/-- Supremum minor-arc bound for the major-arc discrepancy $\Xi(\alpha; N)$: there is an
absolute constant $C > 0$ such that for all $N \ge 2$ and $1 \le Q \le \frac{1}{2} N^{1/2}$,
$\sup_{\alpha \in \mathfrak{m}(Q)} \|\Xi(\alpha; N)\| \le C (N / Q) \log(2N)^5$. -/
theorem exists_majorArcDiscrepancy_minorArcs_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℝ}, 2 ≤ N → 1 ≤ Q → Q ≤ (1 / 2) * Real.sqrt N →
      sSup ((fun α ↦ ‖majorArcDiscrepancy N α‖) '' minorArcs Q N) ≤
        C * (N / Q) * logScale N ^ 5 := by
  obtain ⟨C, hC, hpt⟩ := exists_majorArcDiscrepancy_minorArcs_pointwise_bound
  refine ⟨C, hC, fun {N Q} hN hQ hQN ↦ ?_⟩
  refine csSup_le ((minorArcs_nonempty hN hQ hQN).image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  exact hpt hN hQ hQN α hα

/-- Concrete joint non-vacuity witness for the minor-arc discrepancy hypotheses at
$N = 16$, $Q = 2$, and $\alpha = 1 / 3 \in \mathfrak{m}(2)$. -/
theorem minorArcDiscrepancy_hyp_witness :
    2 ≤ (16 : ℝ) ∧ 1 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ (1 / 2) * Real.sqrt 16 ∧
      (1 / 3 : ℝ) ∈ minorArcs 2 16 := by
  have hN : (2 : ℝ) ≤ 16 := by norm_num
  have hQ : (1 : ℝ) ≤ 2 := by norm_num
  have hQN : (2 : ℝ) ≤ (1 / 2) * Real.sqrt 16 := by
    have h4 : (4 : ℝ) ≤ Real.sqrt 16 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [h4]
  refine ⟨hN, hQ, hQN, ?_⟩
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hmem := inv_floor_add_one_mem_minorArcs hN hQ hQN
  convert hmem using 1
  rw [hfl]
  norm_num

end LaplaceMinorArcs

end Papers.arxiv_2609_03961
