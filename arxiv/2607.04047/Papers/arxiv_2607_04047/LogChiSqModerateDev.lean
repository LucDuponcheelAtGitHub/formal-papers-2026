module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04047.CramerModerate
public import Papers.arxiv_2607_04047.LogChiSqMoments

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cramér-Type Moderate Deviations for Log-Chi-Squared REM Energies

Formalizes Section 5.1 (Proposition 10) of arXiv:2607.04047
(`5_REM_moderate_proof.tex:15-71`, `51_REM_CLT_proof.tex:1-250`) under standard Lean axioms:
1. Continuity / no-atoms of `logScaledChiSqLaw` and `remEnergy`;
2. Exact affine shift `remAffineShift` and quantitative upper/lower shift bounds;
3. Affine-shifted Cramér moderate deviations (`remEnergy_cramer_shifted_{abs,pos,neg}`);
4. Repaired Proposition 10 first display (`prop_nonuniform_CLT_crude_exp`, `_repaired_pos`,
   `_repaired_neg`) and a compiling counterexample
   (`prop_nonuniform_CLT_crude_literal_counterexample`) showing that the literal first display
   (`5_REM_moderate_proof.tex:21,32`) omits a $(1 + |x|)$ factor and diverges along
   $n_k = k^6$, $N_k = k^{16} + 1$, $x_k = k^2$;
5. Exact Proposition 10 second display (`prop_nonuniform_CLT_crude_{pos_omega,neg_omega,bounded}`);
6. Uniform tail and bin-interval bounds (`remEnergy_tail_log_error_uniform`,
   `remEnergy_interval_bounds{,_neg}`) for Section 5.2.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2607_04047

/-! ### 1. Continuity and No-Atoms of `logScaledChiSqLaw` and `remEnergy` -/

section RemEnergyContinuity

private lemma measureReal_union_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s t : Set Ω} (ht : μ t = 0) : μ.real (s ∪ t) = μ.real s := by
  simp [Measure.real, le_antisymm ((measure_union_le s t).trans (by rw [ht, add_zero]))
    (measure_mono Set.subset_union_left)]

/-- For $1 \le n$, `logScaledChiSqLaw n` has no atoms: every singleton has measure zero. -/
theorem measure_logScaledChiSqLaw_singleton {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    logScaledChiSqLaw n {c} = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [logScaledChiSqLaw_def, Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  refine measure_mono_null (t := {(n : ℝ) * exp (2 * c)} ∪ {x : ℝ | ¬ 0 < x}) (fun x hx ↦ ?_)
    (measure_union_null (TauCeti.Probability.chiSquaredMeasure_singleton hn_pos _)
      (ae_iff.mp (TauCeti.Probability.ae_pos_chiSquaredMeasure hn_pos)))
  simp only [mem_preimage, mem_singleton_iff] at hx
  by_cases hpos : 0 < x
  · left; simp only [mem_singleton_iff]
    have hexp : (1 / (n : ℝ)) * x = exp (2 * c) := by
      rw [← show log ((1 / (n : ℝ)) * x) = 2 * c by linarith, exp_log (by positivity)]
    field_simp [hn_pos.ne'] at hexp ⊢; linarith
  · exact Or.inr hpos

variable {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : Fin m → Fin (N - 1) → Ω → ℝ}

/-- Under `IsIIDLogChiSq n P Y` with $2 \le N$, `remEnergy n N Y i` has a continuous law. -/
theorem IsIIDLogChiSq.measure_remEnergy_eq_zero (hN : 2 ≤ N)
    (h : IsIIDLogChiSq n P Y) (i : Fin m) (c : ℝ) :
    P {ω | remEnergy n N Y i ω = c} = 0 := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let j₀ : Fin (N - 1) := ⟨0, by omega⟩
  let U : Ω → ℝ := Y i j₀
  let W : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase j₀, Y i j ω
  have hW_eq : (∑ j ∈ Finset.univ.erase j₀, Y i j) = W := by funext ω; simp [W, Finset.sum_apply]
  have hden_ne : remSigma n * sqrt ((N - 1 : ℕ) : ℝ) ≠ 0 :=
    (mul_pos (remSigma_pos h.one_le_n) (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))).ne'
  let c' : ℝ := ((N - 1 : ℕ) : ℝ) * remMu n - c * (remSigma n * sqrt ((N - 1 : ℕ) : ℝ))
  have hset : {ω | remEnergy n N Y i ω = c} = {ω | U ω + W ω = c'} := by
    ext ω; simp only [mem_ofPred_eq, remEnergy_def, U, W, c']
    rw [div_eq_iff hden_ne, Finset.add_sum_erase _ (fun j ↦ Y i j ω) (Finset.mem_univ j₀)]
    constructor <;> intro _ <;> linarith
  have hind : IndepFun U W P := by
    have h1 := (h.iIndepFun.precomp (g := fun j : Fin (N - 1) ↦ (i, j))
      fun _ _ heq ↦ (Prod.ext_iff.mp heq).2).indepFun_finsetSum_of_notMem₀
      (fun j ↦ h.aemeasurable i j) (Finset.notMem_erase j₀ Finset.univ)
    rw [hW_eq] at h1; exact h1.symm
  have hU_meas : AEMeasurable U P := h.aemeasurable i j₀
  have hW_meas : AEMeasurable W P :=
    hW_eq ▸ Finset.aemeasurable_sum _ fun j _ ↦ h.aemeasurable i j
  have _ : IsProbabilityMeasure (P.map W) := (Measure.isProbabilityMeasure_map_iff hW_meas).mpr ‹_›
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 = c'}
  have hS_meas : MeasurableSet S := measurable_add (measurableSet_singleton c')
  rw [hset, show {ω | U ω + W ω = c'} = (fun ω ↦ (U ω, W ω)) ⁻¹' S from rfl,
    ← Measure.map_apply_of_aemeasurable (hU_meas.prodMk hW_meas) hS_meas,
    (indepFun_iff_map_prod_eq_prod_map_map hU_meas hW_meas).mp hind,
    (h.hasLaw i j₀).map_eq, Measure.prod_apply_symm hS_meas]
  have hsec (w : ℝ) : (logScaledChiSqLaw n) ((fun u : ℝ ↦ (u, w)) ⁻¹' S) = 0 := by
    rw [show (fun u : ℝ ↦ (u, w)) ⁻¹' S = {c' - w} by ext u; simp [S, eq_sub_iff_add_eq]]
    exact measure_logScaledChiSqLaw_singleton h.one_le_n (c' - w)
  simp [hsec]

private lemma measureReal_remEnergy_preimage (h : IsIIDLogChiSq n P Y) (i : Fin m)
    {s : Set ℝ} (hs : MeasurableSet s) :
    P.real (remEnergy n N Y i ⁻¹' s) = (P.map (remEnergy n N Y i)).real s := by
  rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable (h.aemeasurable_remEnergy i) hs]

/-- For $2 \le N$, $\mathbb{P}(E_i \ge x) = \mathbb{P}(E_i > x)$. -/
theorem IsIIDLogChiSq.measureReal_remEnergy_ge_eq_gt (hN : 2 ≤ N) (h : IsIIDLogChiSq n P Y)
    (i : Fin m) (x : ℝ) :
    P.real {ω | remEnergy n N Y i ω ≥ x} = P.real {ω | remEnergy n N Y i ω > x} := by
  rw [show {ω | remEnergy n N Y i ω ≥ x} = {ω | remEnergy n N Y i ω > x} ∪
      {ω | remEnergy n N Y i ω = x} by ext ω; simp [le_iff_lt_or_eq, eq_comm],
    measureReal_union_null (h.measure_remEnergy_eq_zero hN i x)]

/-- For $2 \le N$, $\mathbb{P}(E_i \le x) = \mathbb{P}(E_i < x)$. -/
theorem IsIIDLogChiSq.measureReal_remEnergy_le_eq_lt (hN : 2 ≤ N) (h : IsIIDLogChiSq n P Y)
    (i : Fin m) (x : ℝ) :
    P.real {ω | remEnergy n N Y i ω ≤ x} = P.real {ω | remEnergy n N Y i ω < x} := by
  rw [show {ω | remEnergy n N Y i ω ≤ x} = {ω | remEnergy n N Y i ω < x} ∪
      {ω | remEnergy n N Y i ω = x} by ext ω; simp [le_iff_lt_or_eq],
    measureReal_union_null (h.measure_remEnergy_eq_zero hN i x)]

/-- For $2 \le N$, $\mathbb{P}(E_i > x) = 1 - \mathbb{P}(E_i < x)$. -/
theorem IsIIDLogChiSq.measureReal_remEnergy_gt_eq_one_sub_lt (hN : 2 ≤ N)
    (h : IsIIDLogChiSq n P Y) (i : Fin m) (x : ℝ) :
    P.real {ω | remEnergy n N Y i ω > x} = 1 - P.real {ω | remEnergy n N Y i ω < x} := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map (remEnergy n N Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (h.aemeasurable_remEnergy i)).mpr ‹_›
  rw [← h.measureReal_remEnergy_le_eq_lt hN i x,
    show {ω | remEnergy n N Y i ω > x} = remEnergy n N Y i ⁻¹' Ioi x from rfl,
    show {ω | remEnergy n N Y i ω ≤ x} = remEnergy n N Y i ⁻¹' Iic x from rfl,
    measureReal_remEnergy_preimage h i measurableSet_Ioi,
    measureReal_remEnergy_preimage h i measurableSet_Iic,
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-- For $2 \le N$, $\mathbb{P}(E_i < x) = 1 - \mathbb{P}(E_i > x)$. -/
theorem IsIIDLogChiSq.measureReal_remEnergy_lt_eq_one_sub_gt (hN : 2 ≤ N)
    (h : IsIIDLogChiSq n P Y) (i : Fin m) (x : ℝ) :
    P.real {ω | remEnergy n N Y i ω < x} = 1 - P.real {ω | remEnergy n N Y i ω > x} := by
  linarith [h.measureReal_remEnergy_gt_eq_one_sub_lt hN i x]

/-- For $2 \le N$ and $u \le v$, half-open and closed bins for $-E_i$ have equal probability. -/
theorem IsIIDLogChiSq.measureReal_neg_remEnergy_Ico_eq_Icc (hN : 2 ≤ N)
    (h : IsIIDLogChiSq n P Y) (i : Fin m) {u v : ℝ} (huv : u ≤ v) :
    P.real {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω < v} =
      P.real {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω ≤ v} := by
  rw [show {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω ≤ v} =
      {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω < v} ∪ {ω | remEnergy n N Y i ω = -v}
      by ext ω; simp only [mem_ofPred_eq, mem_union]; constructor <;> intro hω <;> grind,
    measureReal_union_null (h.measure_remEnergy_eq_zero hN i (-v))]

/-- For $2 \le N$ and $u \le v$,
$\mathbb{P}(u \le -E_i \le v) = \mathbb{P}(E_i < -u) - \mathbb{P}(E_i < -v)$. -/
theorem IsIIDLogChiSq.measureReal_neg_remEnergy_Icc_eq_sub_lt (hN : 2 ≤ N)
    (h : IsIIDLogChiSq n P Y) (i : Fin m) {u v : ℝ} (huv : u ≤ v) :
    P.real {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω ≤ v} =
      P.real {ω | remEnergy n N Y i ω < -u} - P.real {ω | remEnergy n N Y i ω < -v} := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map (remEnergy n N Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (h.aemeasurable_remEnergy i)).mpr ‹_›
  rw [show {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω ≤ v} =
      remEnergy n N Y i ⁻¹' Ico (-v) (-u) ∪ {ω | remEnergy n N Y i ω = -u} by
      ext ω; simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_Ico]
      constructor <;> intro hω <;> grind,
    measureReal_union_null (h.measure_remEnergy_eq_zero hN i (-u)),
    measureReal_remEnergy_preimage h i measurableSet_Ico,
    show {ω | remEnergy n N Y i ω < -u} = remEnergy n N Y i ⁻¹' Iio (-u) from rfl,
    show {ω | remEnergy n N Y i ω < -v} = remEnergy n N Y i ⁻¹' Iio (-v) from rfl,
    measureReal_remEnergy_preimage h i measurableSet_Iio,
    measureReal_remEnergy_preimage h i measurableSet_Iio,
    show Ico (-v) (-u) = Iio (-u) \ Iio (-v) by ext t; simp [mem_Ico]]
  exact measureReal_sdiff (Iio_subset_Iio (neg_le_neg huv)) measurableSet_Iio

/-- For $2 \le N$ and $u \le v$,
$\mathbb{P}(u \le -E_i \le v) = \mathbb{P}(E_i > -v) - \mathbb{P}(E_i > -u)$. -/
theorem IsIIDLogChiSq.measureReal_neg_remEnergy_Icc_eq_sub_gt (hN : 2 ≤ N)
    (h : IsIIDLogChiSq n P Y) (i : Fin m) {u v : ℝ} (huv : u ≤ v) :
    P.real {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω ≤ v} =
      P.real {ω | remEnergy n N Y i ω > -v} - P.real {ω | remEnergy n N Y i ω > -u} := by
  rw [h.measureReal_neg_remEnergy_Icc_eq_sub_lt hN i huv,
    h.measureReal_remEnergy_lt_eq_one_sub_gt hN i (-u),
    h.measureReal_remEnergy_lt_eq_one_sub_gt hN i (-v)]; ring

end RemEnergyContinuity

/-! ### 2. Exact Affine Shift `remAffineShift` and Quantitative Bounds -/

section RemAffineShift

/-- Exact affine-shifted threshold
$\tilde{x} = (x + \sqrt{2n(N-1)}(\mathbb{E}[Y_{11}] + \frac{1}{2n})) /
\sqrt{2n\,\mathrm{Var}[Y_{11}]}$. -/
def remAffineShift (n N : ℕ) (x : ℝ) : ℝ :=
  (x + sqrt (2 * (n : ℝ) * ((N - 1 : ℕ) : ℝ)) *
      ((∫ y, y ∂(logScaledChiSqLaw n)) + 1 / (2 * (n : ℝ)))) /
    sqrt (2 * (n : ℝ) * variance id (logScaledChiSqLaw n))

/-- Definitional unfolding of `remAffineShift`. -/
theorem remAffineShift_def (n N : ℕ) (x : ℝ) :
    remAffineShift n N x = (x + sqrt (2 * (n : ℝ) * ((N - 1 : ℕ) : ℝ)) *
      ((∫ y, y ∂(logScaledChiSqLaw n)) + 1 / (2 * (n : ℝ)))) /
      sqrt (2 * (n : ℝ) * variance id (logScaledChiSqLaw n)) := by
  unfold remAffineShift; rfl

/-- Exact difference identity for `remAffineShift`: the mean shift cancels in differences. -/
theorem remAffineShift_sub (n N : ℕ) (x y : ℝ) :
    remAffineShift n N x - remAffineShift n N y =
      (x - y) / sqrt (2 * (n : ℝ) * variance id (logScaledChiSqLaw n)) := by
  rw [remAffineShift_def, remAffineShift_def]; ring

private lemma sqrt_two_mul_variance_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ sqrt (2 * (n : ℝ) * variance id (logScaledChiSqLaw n)) ∧
      sqrt (2 * (n : ℝ) * variance id (logScaledChiSqLaw n)) ≤ 1 + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hv_lo, hv_hi⟩ := variance_id_logScaledChiSqLaw_bounds hn
  refine ⟨one_le_sqrt.mpr <|
      (show (1 : ℝ) = 2 * (n : ℝ) * (1 / (2 * (n : ℝ))) by field_simp [hn_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_left hv_lo (by positivity)), sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  have h2 : 2 * (n : ℝ) * variance id (logScaledChiSqLaw n) ≤ 1 + 2 / (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hv_hi (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  nlinarith [show (1 + 1 / (n : ℝ)) ^ 2 = 1 + 2 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 by ring]

private lemma remEnergy_eq_linear_standardized {m n N : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N)
    {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (i : Fin m) (ω : Ω) :
    remEnergy n N Y i ω = sqrt (2 * (n : ℝ) * variance id (logScaledChiSqLaw n)) *
        (-(1 / sqrt ((N - 1 : ℕ) : ℝ)) * ∑ j : Fin (N - 1), (Y i j ω -
            ∫ y, y ∂(logScaledChiSqLaw n)) / sqrt (variance id (logScaledChiSqLaw n))) -
        sqrt (2 * (n : ℝ) * ((N - 1 : ℕ) : ℝ)) *
          ((∫ y, y ∂(logScaledChiSqLaw n)) + 1 / (2 * (n : ℝ))) := by
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos := sqrt_pos.mpr (variance_id_logScaledChiSqLaw_pos hn)
  set μ_n : ℝ := ∫ y, y ∂(logScaledChiSqLaw n)
  have hsplit : ∑ j : Fin (N - 1), (Y i j ω + 1 / (2 * (n : ℝ))) =
      (∑ j : Fin (N - 1), (Y i j ω - μ_n)) + ((N - 1 : ℕ) : ℝ) * (μ_n + 1 / (2 * (n : ℝ))) := by
    simp_rw [show ∀ j : Fin (N - 1), Y i j ω + 1 / (2 * (n : ℝ)) =
      (Y i j ω - μ_n) + (μ_n + 1 / (2 * (n : ℝ))) from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [remEnergy_eq_sqrt_two_mul hn hN Y i ω, hsplit, ← Finset.sum_div,
    sqrt_mul (by positivity : 0 ≤ 2 * (n : ℝ)), sqrt_mul (by positivity : 0 ≤ 2 * (n : ℝ))]
  field_simp [hσ_pos.ne', (sqrt_pos.mpr hN1_pos).ne']; rw [sq_sqrt hN1_pos.le]; ring

/-- Exact upper-tail event equivalence between `remEnergy` and the standardized sum shifted by
`remAffineShift`. -/
theorem remEnergy_gt_iff_standardized_gt {m n N : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N)
    {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (i : Fin m) (x : ℝ) (ω : Ω) :
    remEnergy n N Y i ω > x ↔ -(1 / sqrt ((N - 1 : ℕ) : ℝ)) *
      ∑ j : Fin (N - 1), (Y i j ω - ∫ y, y ∂(logScaledChiSqLaw n)) /
        sqrt (variance id (logScaledChiSqLaw n)) > remAffineShift n N x := by
  rw [remEnergy_eq_linear_standardized hn hN Y i ω, remAffineShift_def, gt_iff_lt, gt_iff_lt,
    div_lt_iff₀ (lt_of_lt_of_le zero_lt_one (sqrt_two_mul_variance_bounds hn).1)]
  constructor <;> intro _ <;> linarith

/-- Exact lower-tail event equivalence between `remEnergy` and the standardized sum shifted by
`remAffineShift`. -/
theorem remEnergy_lt_iff_standardized_lt {m n N : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N)
    {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (i : Fin m) (x : ℝ) (ω : Ω) :
    remEnergy n N Y i ω < x ↔ -(1 / sqrt ((N - 1 : ℕ) : ℝ)) *
      ∑ j : Fin (N - 1), (Y i j ω - ∫ y, y ∂(logScaledChiSqLaw n)) /
        sqrt (variance id (logScaledChiSqLaw n)) < remAffineShift n N x := by
  rw [remEnergy_eq_linear_standardized hn hN Y i ω, remAffineShift_def,
    lt_div_iff₀ (lt_of_lt_of_le zero_lt_one (sqrt_two_mul_variance_bounds hn).1)]
  constructor <;> intro _ <;> linarith

private lemma natCast_mul_sqrt_eq_rpow_three_halves (n : ℕ) :
    (n : ℝ) * sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [sqrt_eq_rpow, ← rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]; norm_num

private lemma rpow_one_sixth_le_two_mul_pred {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) :=
  (rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast (show N ≤ 2 * (N - 1) by omega) : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ))
      (by norm_num)).trans <|
    (mul_rpow (by norm_num) (Nat.cast_nonneg _)).trans_le <| mul_le_mul_of_nonneg_right
      ((rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (rpow_one 2))
      (rpow_nonneg (Nat.cast_nonneg _) _)

/-- Quantitative two-sided error bound on `remAffineShift n N x - x` for $1 \le n$:
$|\tilde{x} - x| \le \frac{|x|}{n} + \frac{6 \sqrt{N - 1}}{n \sqrt{n}}$. -/
theorem abs_remAffineShift_sub_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (x : ℝ) :
    |remAffineShift n N x - x| ≤
      |x| / (n : ℝ) + 6 * sqrt ((N - 1 : ℕ) : ℝ) / ((n : ℝ) * sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hsn_pos := sqrt_pos.mpr hn_pos
  set s := sqrt (2 * (n : ℝ) * variance id (logScaledChiSqLaw n))
  set δ := (∫ y, y ∂(logScaledChiSqLaw n)) + 1 / (2 * (n : ℝ))
  obtain ⟨hs_ge1, hs_le⟩ := sqrt_two_mul_variance_bounds hn
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hdecomp : remAffineShift n N x - x =
      x * ((1 - s) / s) + sqrt (2 * (n : ℝ) * ((N - 1 : ℕ) : ℝ)) * δ / s := by
    change (x + sqrt (2 * (n : ℝ) * ((N - 1 : ℕ) : ℝ)) * δ) / s - x = _
    field_simp [hs_pos.ne']; ring
  have h1 : |x * ((1 - s) / s)| ≤ |x| / (n : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos hs_pos,
      show |1 - s| = s - 1 by rw [abs_of_nonpos (by linarith)]; ring]
    exact (mul_le_mul_of_nonneg_left
      ((div_le_self (by linarith) hs_ge1).trans (show s - 1 ≤ 1 / (n : ℝ) by linarith))
      (abs_nonneg x)).trans_eq (by ring)
  have hδ : |δ| ≤ 4 / (n : ℝ) ^ 2 := by
    simpa only [show (∫ y, y ∂(logScaledChiSqLaw n)) - -1 / (2 * (n : ℝ)) = δ by dsimp [δ]; ring]
      using abs_integral_id_logScaledChiSqLaw_sub_le hn
  have h2 : |sqrt (2 * (n : ℝ) * ((N - 1 : ℕ) : ℝ)) * δ / s| ≤
      6 * sqrt ((N - 1 : ℕ) : ℝ) / ((n : ℝ) * sqrt (n : ℝ)) := by
    rw [abs_div, abs_of_pos hs_pos, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    refine (div_le_self (by positivity) hs_ge1).trans ?_
    rw [sqrt_mul (by positivity : 0 ≤ 2 * (n : ℝ)), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt2 : 4 * sqrt 2 ≤ 6 :=
      le_of_sq_le_sq (by rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num) (by norm_num)
    exact ((mul_le_mul_of_nonneg_left hδ (by positivity)).trans_eq <| by
      field_simp [hn_pos.ne', hsn_pos.ne']; rw [sq_sqrt hn_pos.le]; ring).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt2 (sqrt_nonneg _))
        (by positivity))
  rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Quantitative negative-shift upper bound on `remAffineShift n N x` for $8 \le n$ and $0 \le x$:
$\tilde{x} \le x - \frac{\sqrt{N - 1}}{36\, n \sqrt{n}}$. -/
theorem remAffineShift_le_sub_of_eight_le {n : ℕ} (hn : 8 ≤ n) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    remAffineShift n N x ≤ x - sqrt ((N - 1 : ℕ) : ℝ) / (36 * (n : ℝ) * sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hsn_pos := sqrt_pos.mpr hn_pos
  set s := sqrt (2 * (n : ℝ) * variance id (logScaledChiSqLaw n))
  obtain ⟨hs_ge1, hs_le⟩ := sqrt_two_mul_variance_bounds (by omega : 1 ≤ n)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have h1n : 1 / (n : ℝ) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) (by exact_mod_cast hn)
  have hs_le_sqrt2 : s ≤ sqrt 2 :=
    (hs_le.trans (show 1 + 1 / (n : ℝ) ≤ 9 / 8 by linarith)).trans (le_sqrt_of_sq_le (by norm_num))
  have hnum : sqrt (2 * (n : ℝ) * ((N - 1 : ℕ) : ℝ)) *
        ((∫ y, y ∂(logScaledChiSqLaw n)) + 1 / (2 * (n : ℝ))) ≤
      -(sqrt 2 * sqrt ((N - 1 : ℕ) : ℝ) / (36 * (n : ℝ) * sqrt (n : ℝ))) :=
    (mul_le_mul_of_nonneg_left (integral_id_logScaledChiSqLaw_add_le hn) (sqrt_nonneg _)).trans_eq
      <| by rw [sqrt_mul (by positivity : 0 ≤ 2 * (n : ℝ)), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp [hn_pos.ne', hsn_pos.ne']; rw [sq_sqrt hn_pos.le]; ring
  have hstep1 := div_le_div_of_nonneg_right hnum hs_pos.le
  have hstep2 : sqrt ((N - 1 : ℕ) : ℝ) / (36 * (n : ℝ) * sqrt (n : ℝ)) ≤
      sqrt 2 * sqrt ((N - 1 : ℕ) : ℝ) / (36 * (n : ℝ) * sqrt (n : ℝ)) / s :=
    (show sqrt ((N - 1 : ℕ) : ℝ) / (36 * (n : ℝ) * sqrt (n : ℝ)) =
        sqrt 2 * sqrt ((N - 1 : ℕ) : ℝ) / (36 * (n : ℝ) * sqrt (n : ℝ)) / sqrt 2 by
        field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']).trans_le <|
      div_le_div_of_nonneg_left (by positivity) hs_pos hs_le_sqrt2
  rw [neg_div] at hstep1; rw [remAffineShift_def, add_div]; linarith [div_le_self hx hs_ge1]

end RemAffineShift

/-! ### 3. Affine-Shifted Cramér Moderate Deviation Theorem for `remEnergy` -/

section RemEnergyCramer

private lemma abs_compl_ratio_sub_one_le {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hq_half : q ≤ 1 - q) : |(1 - p) / (1 - q) - 1| ≤ |p / q - 1| := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [show (1 - p) / (1 - q) - 1 = -((p / q - 1) * (q / (1 - q))) by
    field_simp [hq0.ne', h1q.ne']; ring, abs_neg, abs_mul, abs_of_pos (div_pos hq0 h1q)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one h1q).mpr hq_half)

/-- **Sign-agnostic affine-shifted Cramér moderate deviation theorem for `remEnergy`**:
on $|\tilde{x}| \le a (N - 1)^{1/6}$ (including the strip $x \ge 0$, $\tilde{x} < 0$), both upper
and lower tails satisfy the Cramér relative-error bound. -/
theorem remEnergy_cramer_shifted_abs :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {m n N : ℕ}, 2 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {x : ℝ},
            |remAffineShift n N x| ≤ a * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
            |P.real {ω | remEnergy n N Y i ω > x} / stdNormalTail (remAffineShift n N x) - 1| ≤
              A * (1 + |remAffineShift n N x| ^ 3) / Real.sqrt ((N - 1 : ℕ) : ℝ) ∧
            |P.real {ω | remEnergy n N Y i ω < x} / stdNormalCdf (remAffineShift n N x) - 1| ≤
              A * (1 + |remAffineShift n N x| ^ 3) / Real.sqrt ((N - 1 : ℕ) : ℝ) := by
  obtain ⟨C_mgf, hC_ge1, hC_bd⟩ :=
    exists_integral_exp_abs_sub_div_sqrt_variance_logScaledChiSqLaw_le
  obtain ⟨A, a, hA, ha, hcmd⟩ :=
    cramer_moderate_deviation zero_lt_one (lt_of_lt_of_le zero_lt_one hC_ge1)
  refine ⟨A, a, hA, ha, fun {m n N} hN {Ω} _ {P} {Y} hY i {x} hxa ↦ ?_⟩
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hn : 1 ≤ n := hY.one_le_n
  set μ_n : ℝ := ∫ y, y ∂(logScaledChiSqLaw n)
  set σ_n : ℝ := Real.sqrt (ProbabilityTheory.variance id (logScaledChiSqLaw n))
  have hσ_pos : 0 < σ_n := Real.sqrt_pos.mpr (variance_id_logScaledChiSqLaw_pos hn)
  let g : ℝ → ℝ := fun y ↦ -(y - μ_n) / σ_n
  have hg_meas : Measurable g := by dsimp [g]; fun_prop
  let V : Fin (N - 1) → Ω → ℝ := fun j ω ↦ g (Y i j ω)
  have hmean_ν : ∫ v, v ∂((logScaledChiSqLaw n).map g) = 0 := by
    have hsub := integral_sub (integrable_id_logScaledChiSqLaw hn) (integrable_const μ_n)
    simp only [id_eq] at hsub
    rw [integral_map hg_meas.aemeasurable (by fun_prop),
      show g = fun y ↦ -(1 / σ_n) * (y - μ_n) by funext y; dsimp [g]; ring, integral_const_mul,
      hsub, integral_const, probReal_univ, one_smul]; simp [μ_n]
  have hvar_ν : ∫ v, v ^ 2 ∂((logScaledChiSqLaw n).map g) = 1 := by
    rw [integral_map hg_meas.aemeasurable (by fun_prop),
      show (fun y : ℝ ↦ g y ^ 2) = fun y ↦ (1 / σ_n ^ 2) * (y - μ_n) ^ 2 by
        funext y; dsimp [g]; ring, integral_const_mul]
    have hv := variance_eq_integral (μ := logScaledChiSqLaw n) (X := id) aemeasurable_id
    simp only [id_eq] at hv
    rw [← hv, show σ_n ^ 2 = variance id (logScaledChiSqLaw n) from sq_sqrt (variance_nonneg _ _)]
    field_simp [(variance_id_logScaledChiSqLaw_pos hn).ne']
  have habs_g (y : ℝ) : 1 * |g y| = |y - μ_n| / σ_n := by
    dsimp [g]; rw [one_mul, abs_div, abs_neg, abs_of_pos hσ_pos]
  obtain ⟨hpos, hneg⟩ := hcmd (by omega : 1 ≤ N - 1)
    ((hY.iIndepFun.precomp (g := fun j : Fin (N - 1) ↦ (i, j))
      fun _ _ heq ↦ (Prod.ext_iff.mp heq).2).comp (fun _ ↦ g) (fun _ ↦ hg_meas))
    (fun j ↦ (hasLaw_map hg_meas.aemeasurable).comp (hY.hasLaw i j)) hmean_ν hvar_ν
    (by rw [integrable_map_measure (by fun_prop) hg_meas.aemeasurable]
        simpa only [Function.comp_def, habs_g] using
          integrable_exp_abs_sub_div_sqrt_variance_logScaledChiSqLaw hn)
    (by rw [integral_map hg_meas.aemeasurable (by fun_prop)]; simpa only [habs_g] using hC_bd hn)
  have hsum_V (ω : Ω) : (1 / sqrt ((N - 1 : ℕ) : ℝ)) * ∑ j : Fin (N - 1), V j ω =
      -(1 / sqrt ((N - 1 : ℕ) : ℝ)) * ∑ j : Fin (N - 1), (Y i j ω - μ_n) / σ_n := by
    rw [show ∑ j : Fin (N - 1), V j ω = -∑ j : Fin (N - 1), (Y i j ω - μ_n) / σ_n by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [V, g]; ring]
    ring
  set y := remAffineShift n N x
  obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp hxa
  rcases le_total 0 y with hy0 | hy0
  · have hup : |P.real {ω | remEnergy n N Y i ω > x} / stdNormalTail y - 1| ≤
        A * (1 + |y| ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg hy0, show {ω | remEnergy n N Y i ω > x} =
        {ω | (1 / sqrt ((N - 1 : ℕ) : ℝ)) * ∑ j : Fin (N - 1), V j ω > y} by
        ext ω; simp only [mem_ofPred_eq, hsum_V ω]
        exact remEnergy_gt_iff_standardized_gt hn hN Y i x ω]
      exact hpos hy0 hy_hi
    have hhalf : stdNormalTail y ≤ 1 / 2 := by
      simpa [stdNormalTail_zero] using antitone_stdNormalTail hy0
    refine ⟨hup, ?_⟩
    rw [hY.measureReal_remEnergy_lt_eq_one_sub_gt hN i x, stdNormalCdf_eq_one_sub_stdNormalTail]
    exact (abs_compl_ratio_sub_one_le (stdNormalTail_pos y) (stdNormalTail_lt_one y)
      (by linarith)).trans hup
  · have hlo : |P.real {ω | remEnergy n N Y i ω < x} / stdNormalCdf y - 1| ≤
        A * (1 + |y| ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) := by
      rw [show {ω | remEnergy n N Y i ω < x} =
        {ω | (1 / sqrt ((N - 1 : ℕ) : ℝ)) * ∑ j : Fin (N - 1), V j ω < y} by
        ext ω; simp only [mem_ofPred_eq, hsum_V ω]
        exact remEnergy_lt_iff_standardized_lt hn hN Y i x ω]
      exact hneg (by linarith) hy0
    have hhalf : stdNormalCdf y ≤ 1 / 2 := by
      simpa [stdNormalCdf_zero] using monotone_stdNormalCdf hy0
    refine ⟨?_, hlo⟩
    rw [hY.measureReal_remEnergy_gt_eq_one_sub_lt hN i x, stdNormalTail_eq_one_sub_stdNormalCdf]
    exact (abs_compl_ratio_sub_one_le (stdNormalCdf_pos y) (stdNormalCdf_lt_one y)
      (by linarith)).trans hlo

/-- Upper-tail affine-shifted Cramér moderate deviation theorem for `remEnergy`. -/
theorem remEnergy_cramer_shifted_pos :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {m n N : ℕ}, 2 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {x : ℝ},
            0 ≤ remAffineShift n N x →
            remAffineShift n N x ≤ a * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
            |P.real {ω | remEnergy n N Y i ω > x} / stdNormalTail (remAffineShift n N x) - 1| ≤
              A * (1 + (remAffineShift n N x) ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) := by
  obtain ⟨A, a, hA, ha, h⟩ := remEnergy_cramer_shifted_abs
  refine ⟨A, a, hA, ha, fun {m n N} hN {Ω} _ {P} {Y} hY i {x} hx0 hxa ↦ ?_⟩
  have h1 := (h hN hY i (by rwa [abs_of_nonneg hx0])).1; rwa [abs_of_nonneg hx0] at h1

/-- Lower-tail affine-shifted Cramér moderate deviation theorem for `remEnergy`. -/
theorem remEnergy_cramer_shifted_neg :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {m n N : ℕ}, 2 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {x : ℝ},
            -a * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) ≤ remAffineShift n N x →
            remAffineShift n N x ≤ 0 →
            |P.real {ω | remEnergy n N Y i ω < x} / stdNormalCdf (remAffineShift n N x) - 1| ≤
              A * (1 + |remAffineShift n N x| ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) := by
  obtain ⟨A, a, hA, ha, h⟩ := remEnergy_cramer_shifted_abs
  exact ⟨A, a, hA, ha, fun {m n N} hN {Ω} _ {P} {Y} hY i {x} hxlo hx0 ↦
    (h hN hY i (by rw [abs_of_nonpos hx0]; linarith)).2⟩

end RemEnergyCramer

/-! ### 4. Proposition 10 First Display (Repaired) and Compiling Erratum Counterexample -/

section Prop10FirstDisplay

private lemma abs_remAffineShift_le_two_mul_add_six {n N : ℕ} (hn : 1 ≤ n)
    (hsmall : sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1) (x : ℝ) :
    |remAffineShift n N x| ≤ 2 * |x| + 6 := by
  have h0 := abs_remAffineShift_sub_le hn N x
  rw [natCast_mul_sqrt_eq_rpow_three_halves] at h0
  have h1 : |x| / (n : ℝ) ≤ |x| := div_le_self (abs_nonneg x) (by exact_mod_cast hn)
  have hdiv : sqrt ((N - 1 : ℕ) : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 :=
    (div_le_div_of_nonneg_right (sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N 1))
      (rpow_nonneg (Nat.cast_nonneg n) _)).trans hsmall
  have htri : |remAffineShift n N x| ≤ |remAffineShift n N x - x| + |x| := by
    simpa [sub_add_cancel] using abs_add_le (remAffineShift n N x - x) x
  linarith [show 6 * sqrt ((N - 1 : ℕ) : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) =
    6 * (sqrt ((N - 1 : ℕ) : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) by ring]

private lemma log_perturbation_remAffineShift_le {n N : ℕ} (hn : 1 ≤ n)
    (hsmall : sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1) (x : ℝ) :
    (1 + |x|) * |remAffineShift n N x - x| + (remAffineShift n N x - x) ^ 2 ≤
      78 * (|x| * (1 + |x|) / (n : ℝ) + (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; have hn_pos : (0 : ℝ) < n := by linarith
  set a := |x| / (n : ℝ); set b := sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hb_nn : 0 ≤ b := div_nonneg (sqrt_nonneg _) (rpow_nonneg hn_pos.le _)
  have hΔ : |remAffineShift n N x - x| ≤ a + 6 * b := by
    have h0 := abs_remAffineShift_sub_le hn N x; rw [natCast_mul_sqrt_eq_rpow_three_halves] at h0
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 6)) (rpow_nonneg hn_pos.le (3 / 2 : ℝ))
    linarith [show 6 * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) = 6 * b by dsimp [b]; ring]
  have h1 : (1 + |x|) * |remAffineShift n N x - x| ≤
      |x| * (1 + |x|) / (n : ℝ) + 6 * ((1 + |x|) * b) :=
    (mul_le_mul_of_nonneg_left hΔ (by linarith [abs_nonneg x])).trans_eq (by dsimp [a]; ring)
  have hsq1 : (remAffineShift n N x - x) ^ 2 ≤ 2 * a ^ 2 + 72 * b ^ 2 := by
    have hle : (remAffineShift n N x - x) ^ 2 ≤ (a + 6 * b) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    nlinarith [sq_nonneg (a - 6 * b)]
  have ha2 : a ^ 2 ≤ |x| * (1 + |x|) / (n : ℝ) :=
    ((show a ^ 2 = |x| ^ 2 / (n : ℝ) ^ 2 by dsimp [a]; ring).trans_le
      (div_le_div_of_nonneg_left (sq_nonneg _) hn_pos (by nlinarith))).trans
      (div_le_div_of_nonneg_right (by nlinarith [abs_nonneg x]) hn_pos.le)
  have hb2 : b ^ 2 ≤ (1 + |x|) * b := by nlinarith [abs_nonneg x, hsmall]
  rw [show (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) = (1 + |x|) * b by dsimp [b]; ring]
  linarith [show 0 ≤ |x| * (1 + |x|) / (n : ℝ) by positivity]

private lemma exp_sub_one_le_exp_mul {B u : ℝ} (hu0 : 0 ≤ u) (huB : u ≤ B) :
    exp u - 1 ≤ exp B * u := by
  let f : ℝ → ℝ := (fun t ↦ exp B * t) - exp
  have hmono : MonotoneOn f (Icc 0 B) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 B) (by fun_prop)
      (fun t _ ↦ (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt) fun t ht ↦ by
        have hd : HasDerivAt f (exp B - exp t) t := by
          simpa using ((hasDerivAt_id t).const_mul (exp B)).sub (hasDerivAt_exp t)
        rw [hd.deriv]; exact sub_nonneg.mpr (exp_le_exp.mpr (interior_subset ht).2)
  have hle := hmono ⟨le_rfl, hu0.trans huB⟩ ⟨hu0, huB⟩ hu0
  dsimp [f] at hle; rw [mul_zero, exp_zero, zero_sub] at hle; linarith

private lemma sandwich_of_log_and_rel {p qx qy B ε : ℝ} (hp : 0 ≤ p) (hqx : 0 < qx) (hqy : 0 < qy)
    (hε : 0 ≤ ε) (hlog : |log qy - log qx| ≤ B) (hrel : |p / qy - 1| ≤ ε) :
    qx * exp (-B) * (1 - ε) ≤ p ∧ p ≤ qx * exp B * (1 + ε) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hlog; obtain ⟨hrl, hru⟩ := abs_le.mp hrel
  have hq_lo : qx * exp (-B) ≤ qy := by
    simpa [exp_add, exp_log hqx, exp_log hqy] using
      exp_le_exp.mpr (by linarith : log qx + -B ≤ log qy)
  have hq_hi : qy ≤ qx * exp B := by
    simpa [exp_add, exp_log hqx, exp_log hqy] using
      exp_le_exp.mpr (by linarith : log qy ≤ log qx + B)
  have hp_lo : qy * (1 - ε) ≤ p := by linarith [(le_div_iff₀ hqy).mp (by linarith : 1 - ε ≤ p / qy)]
  have hp_hi : p ≤ qy * (1 + ε) := by linarith [(div_le_iff₀ hqy).mp (by linarith : p / qy ≤ 1 + ε)]
  refine ⟨?_, hp_hi.trans (mul_le_mul_of_nonneg_right hq_hi (by linarith))⟩
  rcases le_or_gt 0 (1 - ε) with h1ε | h1ε
  · exact (mul_le_mul_of_nonneg_right hq_lo h1ε).trans hp_lo
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hqx.le (exp_pos _).le) h1ε.le).trans hp

/-- **Proposition 10 (`prop:nonuniform:CLT:crude`), repaired first display (exponential form)**:
whenever $2 \le N$, $\sqrt{N} / n^{3/2} \le 1$, and $|x| \le a' N^{1/6}$, both $\mathbb{P}(E_i > x)$
and $\mathbb{P}(E_i < x)$ are sandwiched by $\Phi^c(x)$ (resp. $\Phi(x)$) times
$\exp(\pm C_1 \eta) (1 \pm C_2 (1 + |x|^3) / \sqrt{N})$. -/
theorem prop_nonuniform_CLT_crude_exp :
    ∃ a' C₁ C₂ : ℝ, 0 < a' ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m n N : ℕ}, 2 ≤ N → sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {x : ℝ},
            |x| ≤ a' * (N : ℝ) ^ ((1 : ℝ) / 6) →
            let η : ℝ := |x| * (1 + |x|) / (n : ℝ) +
              (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
            let ε : ℝ := C₂ * (1 + |x| ^ 3) / sqrt (N : ℝ)
            (stdNormalTail x * exp (-C₁ * η) * (1 - ε) ≤ P.real {ω | remEnergy n N Y i ω > x} ∧
              P.real {ω | remEnergy n N Y i ω > x} ≤ stdNormalTail x * exp (C₁ * η) * (1 + ε)) ∧
            (stdNormalCdf x * exp (-C₁ * η) * (1 - ε) ≤ P.real {ω | remEnergy n N Y i ω < x} ∧
              P.real {ω | remEnergy n N Y i ω < x} ≤ stdNormalCdf x * exp (C₁ * η) * (1 + ε)) := by
  obtain ⟨A, a, hA, ha, hcmd⟩ := remEnergy_cramer_shifted_abs
  let a' : ℝ := a / 8; have ha' : 0 < a' := by positivity
  let N₀ : ℕ := max 2 (Nat.ceil ((12 / a) ^ (6 : ℕ)) + 1)
  let M₀ : ℝ := a' * (N₀ : ℝ) ^ ((1 : ℝ) / 6)
  let C₂ : ℝ := max (1730 * A) ((1 / stdNormalTail M₀ + 1) * sqrt (N₀ : ℝ))
  have hC₂ : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨a', 78, C₂, ha', by norm_num, hC₂, fun {m n N} hN hsmall {Ω} _ {P} {Y} hY i {x} hxa ↦ ?_⟩
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hn : 1 ≤ n := hY.one_le_n
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hsN_pos := sqrt_pos.mpr hN_pos
  set η : ℝ := |x| * (1 + |x|) / (n : ℝ) + (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  set ε : ℝ := C₂ * (1 + |x| ^ 3) / sqrt (N : ℝ)
  have hη_nn : 0 ≤ η := add_nonneg (by positivity)
    (div_nonneg (by positivity) (rpow_nonneg (Nat.cast_nonneg n) _))
  by_cases hN_big : N₀ ≤ N
  · have hsix_le : 6 ≤ (a / 2) * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) := by
      have hceil : Nat.ceil ((12 / a) ^ (6 : ℕ)) ≤ N - 1 := by
        have := le_max_right 2 (Nat.ceil ((12 / a) ^ (6 : ℕ)) + 1); omega
      have h1 := rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans
        (by exact_mod_cast hceil : (Nat.ceil ((12 / a) ^ (6 : ℕ)) : ℝ) ≤ ((N - 1 : ℕ) : ℝ)))
        (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 6)
      rw [← rpow_natCast (12 / a) 6, ← rpow_mul (by positivity),
        show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num, rpow_one] at h1
      exact (show (6 : ℝ) = (a / 2) * (12 / a) by field_simp [ha.ne']; ring).trans_le
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    set y := remAffineShift n N x
    have hy_le : |y| ≤ 2 * |x| + 6 := abs_remAffineShift_le_two_mul_add_six hn hsmall x
    have hy_cramer : |y| ≤ a * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) := by
      have h2x : 2 * |x| ≤ (a / 2) * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) :=
        ((show 2 * |x| ≤ (a / 4) * (N : ℝ) ^ ((1 : ℝ) / 6) by dsimp [a'] at hxa; linarith).trans
          (mul_le_mul_of_nonneg_left (rpow_one_sixth_le_two_mul_pred hN) (by positivity))).trans_eq
          (by ring)
      linarith
    obtain ⟨hup, hlo⟩ := hcmd hN hY i hy_cramer
    have hε_dom : A * (1 + |y| ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) ≤ ε := by
      have hy3 : 1 + |y| ^ 3 ≤ 865 * (1 + |x| ^ 3) := by
        have := pow_le_pow_left₀ (abs_nonneg y) hy_le 3
        have : 32 * |x| ^ 3 + 864 - (2 * |x| + 6) ^ 3 = 24 * (|x| - 3) ^ 2 * (|x| + 3) := by ring
        nlinarith [sq_nonneg (|x| - 3), abs_nonneg x, pow_nonneg (abs_nonneg x) 3]
      have hsqrt_N1 : sqrt (N : ℝ) / 2 ≤ sqrt ((N - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
          ← sqrt_mul (Nat.cast_nonneg _)]
        have hle : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (N - 1))
        exact sqrt_le_sqrt (by linarith)
      exact ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy3 hA.le) (by positivity)
        hsqrt_N1).trans_eq (by ring)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hsN_pos.le)
    have hlog_bd := log_perturbation_remAffineShift_le hn hsmall x
    dsimp only; rw [show -(78 : ℝ) * η = -(78 * η) by ring]
    exact ⟨sandwich_of_log_and_rel measureReal_nonneg (stdNormalTail_pos x) (stdNormalTail_pos y)
        (by positivity) ((abs_log_stdNormalTail_sub_le_abs x y).trans hlog_bd) (hup.trans hε_dom),
      sandwich_of_log_and_rel measureReal_nonneg (stdNormalCdf_pos x) (stdNormalCdf_pos y)
        (by positivity) ((abs_log_stdNormalCdf_sub_le_abs x y).trans hlog_bd) (hlo.trans hε_dom)⟩
  · have hN_le : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_not_ge hN_big
    have hx_M₀ : |x| ≤ M₀ := hxa.trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hN_pos.le hN_le (by norm_num)) ha'.le)
    have hε_ge : 1 / stdNormalTail M₀ + 1 ≤ ε := by
      have : 2 ≤ N₀ := le_max_left _ _
      have hsN₀ : 0 < sqrt (N₀ : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      exact (show 1 / stdNormalTail M₀ + 1 =
          (1 / stdNormalTail M₀ + 1) * sqrt (N₀ : ℝ) * 1 / sqrt (N₀ : ℝ) by
          field_simp [hsN₀.ne']).trans_le <| div_le_div₀ (by positivity) (mul_le_mul
          (le_max_right _ _) (by linarith [pow_nonneg (abs_nonneg x) 3]) zero_le_one hC₂.le)
          hsN_pos (sqrt_le_sqrt hN_le)
    have hfin {q : ℝ} {s : Set Ω} (hq : stdNormalTail M₀ ≤ q) :
        q * exp (-(78 : ℝ) * η) * (1 - ε) ≤ P.real s ∧ P.real s ≤ q * exp (78 * η) * (1 + ε) := by
      have hq_pos : 0 < q := (stdNormalTail_pos M₀).trans_le hq
      exact ⟨(mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith [one_div_pos.mpr (stdNormalTail_pos M₀)])).trans measureReal_nonneg,
        ((measureReal_mono (subset_univ s)).trans_eq probReal_univ).trans <|
          (show (1 : ℝ) = stdNormalTail M₀ * 1 * (1 / stdNormalTail M₀) by
            field_simp [(stdNormalTail_pos M₀).ne']).trans_le <| mul_le_mul
            (mul_le_mul hq (one_le_exp (by positivity)) zero_le_one hq_pos.le)
            (by linarith) (one_div_nonneg.mpr (stdNormalTail_nonneg M₀)) (by positivity)⟩
    exact ⟨hfin (antitone_stdNormalTail ((le_abs_self x).trans hx_M₀)),
      hfin (by rw [← stdNormalCdf_neg]
               exact monotone_stdNormalCdf (by linarith [(abs_le.mp hx_M₀).1]))⟩

private lemma poly_bound_of_exp_sandwich {C₁ C₂ η ε p q E : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hq : 0 < q) (hp : 0 ≤ p)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 2 * E) (hE_le : E ≤ 2) (hε_nn : 0 ≤ ε)
    (hlo : q * exp (-C₁ * η) * (1 - ε) ≤ p) (hhi : p ≤ q * exp (C₁ * η) * (1 + ε)) :
    |p / q - 1| ≤
      max (2 * C₁ * exp (4 * C₁)) ((1 + 4 * C₁ * exp (4 * C₁)) * C₂) * (E + ε / C₂) := by
  have hM_pos : 0 < exp (4 * C₁) := exp_pos _
  have hC₁M : 0 < C₁ * exp (4 * C₁) := mul_pos hC₁ hM_pos
  have hexp_hi : exp (C₁ * η) ≤ 1 + exp (4 * C₁) * (C₁ * η) := by
    linarith [exp_sub_one_le_exp_mul (mul_nonneg hC₁.le hη_nn) (show C₁ * η ≤ 4 * C₁ by nlinarith)]
  set K : ℝ := max (2 * C₁ * exp (4 * C₁)) ((1 + 4 * C₁ * exp (4 * C₁)) * C₂)
  have hE_nn : 0 ≤ E := by linarith
  have hεd_nn : 0 ≤ ε / C₂ := div_nonneg hε_nn hC₂.le
  have hKL : 2 * C₁ * exp (4 * C₁) ≤ K := le_max_left _ _
  have hKR : (1 + 4 * C₁ * exp (4 * C₁)) * C₂ ≤ K := le_max_right _ _
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hge_sub : 1 - C₁ * η - ε ≤ p / q := by
      rcases le_or_gt ε 1 with hε1 | hε1
      · have := (mul_le_mul_of_nonneg_right
          (show 1 - C₁ * η ≤ exp (-C₁ * η) by linarith [add_one_le_exp (-C₁ * η)])
          (show 0 ≤ 1 - ε by linarith)).trans
          ((le_div_iff₀ hq).mpr (show exp (-C₁ * η) * (1 - ε) * q ≤ p by linarith))
        nlinarith [mul_nonneg (mul_nonneg hC₁.le hη_nn) hε_nn]
      · linarith [div_nonneg hp hq.le, mul_nonneg hC₁.le hη_nn]
    have hK1 : C₁ * η ≤ K * E := (by nlinarith : C₁ * η ≤ 2 * C₁ * E).trans
      (mul_le_mul_of_nonneg_right ((by nlinarith [one_le_exp (show 0 ≤ 4 * C₁ by positivity)] :
        2 * C₁ ≤ 2 * C₁ * exp (4 * C₁)).trans hKL) hE_nn)
    have hK2 : ε ≤ K * (ε / C₂) := (mul_div_cancel₀ ε hC₂.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right
        ((by nlinarith [hC₁M] : C₂ ≤ (1 + 4 * C₁ * exp (4 * C₁)) * C₂).trans hKR) hεd_nn)
    linarith
  · have h1 := ((div_le_iff₀ hq).mpr (by linarith : p ≤ exp (C₁ * η) * (1 + ε) * q)).trans
      (mul_le_mul_of_nonneg_right hexp_hi (by linarith))
    have h3 : (1 + exp (4 * C₁) * (C₁ * η)) * ε ≤
        ((1 + 4 * C₁ * exp (4 * C₁)) * C₂) * (ε / C₂) := by
      rw [show ((1 + 4 * C₁ * exp (4 * C₁)) * C₂) * (ε / C₂) =
        (1 + 4 * C₁ * exp (4 * C₁)) * ε by field_simp [hC₂.ne']]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hC₁M]) hε_nn
    linarith [add_le_add (mul_le_mul_of_nonneg_right hKL hE_nn)
      (mul_le_mul_of_nonneg_right hKR hεd_nn),
      (by nlinarith [hC₁M] : exp (4 * C₁) * (C₁ * η) ≤ (2 * C₁ * exp (4 * C₁)) * E)]

private lemma prop_nonuniform_CLT_crude_repaired_abs :
    ∃ a' C : ℝ, 0 < a' ∧ 0 < C ∧
      ∀ {m n N : ℕ}, 2 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {x : ℝ},
            |x| ≤ a' * (N : ℝ) ^ ((1 : ℝ) / 6) →
            x ^ 2 / (n : ℝ) + (1 + |x|) * Real.sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 →
            |P.real {ω | remEnergy n N Y i ω > x} / stdNormalTail x - 1| ≤
              C * ((1 + x ^ 2) / (n : ℝ) + (1 + |x|) * Real.sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) +
                (1 + |x| ^ 3) / Real.sqrt (N : ℝ)) ∧
            |P.real {ω | remEnergy n N Y i ω < x} / stdNormalCdf x - 1| ≤
              C * ((1 + x ^ 2) / (n : ℝ) + (1 + |x|) * Real.sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) +
                (1 + |x| ^ 3) / Real.sqrt (N : ℝ)) := by
  obtain ⟨a', C₁, C₂, ha', hC₁, hC₂, hexp⟩ := prop_nonuniform_CLT_crude_exp
  let C : ℝ := max (2 * C₁ * Real.exp (4 * C₁)) ((1 + 4 * C₁ * Real.exp (4 * C₁)) * C₂)
  refine ⟨a', C, ha', lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {m n N} hN {Ω} _ {P} {Y} hY i {x} hxa hsmall ↦ ?_⟩
  have hn : 1 ≤ n := hY.one_le_n; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_le1 : sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 := by
    have h1 : sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [mul_div_assoc]; exact le_mul_of_one_le_left
        (div_nonneg (sqrt_nonneg _) (rpow_nonneg hn_pos.le _)) (by linarith [abs_nonneg x])
    linarith [show 0 ≤ x ^ 2 / (n : ℝ) by positivity]
  obtain ⟨⟨hup_lo, hup_hi⟩, ⟨hlo_lo, hlo_hi⟩⟩ := hexp hN hsqrt_le1 hY i hxa
  set E : ℝ := (1 + x ^ 2) / (n : ℝ) + (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  set η : ℝ := |x| * (1 + |x|) / (n : ℝ) + (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  set ε : ℝ := C₂ * (1 + |x| ^ 3) / sqrt (N : ℝ)
  have hη_nn : 0 ≤ η := add_nonneg (by positivity)
    (div_nonneg (by positivity) (rpow_nonneg hn_pos.le _))
  have hη_le : η ≤ 2 * E := by
    have h2 : |x| * (1 + |x|) / (n : ℝ) ≤ 2 * ((1 + x ^ 2) / (n : ℝ)) :=
      (div_le_div_of_nonneg_right
        (show |x| * (1 + |x|) ≤ 2 * (1 + x ^ 2) by rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - 1)])
        hn_pos.le).trans_eq (by ring)
    dsimp [η, E]; linarith [div_nonneg (by positivity : 0 ≤ (1 + |x|) * sqrt (N : ℝ))
      (rpow_nonneg hn_pos.le (3 / 2 : ℝ))]
  have hE_le : E ≤ 2 := by
    dsimp [E]; linarith [div_le_one_of_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) hn_pos.le,
      show (1 + x ^ 2) / (n : ℝ) = 1 / (n : ℝ) + x ^ 2 / (n : ℝ) by ring]
  have hrhs : C * (E + ε / C₂) = C * ((1 + x ^ 2) / (n : ℝ) +
      (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) + (1 + |x| ^ 3) / sqrt (N : ℝ)) := by
    rw [show ε / C₂ = (1 + |x| ^ 3) / sqrt (N : ℝ) by
      dsimp [ε]; rw [mul_div_assoc, mul_div_cancel_left₀ _ hC₂.ne']]
  exact ⟨(poly_bound_of_exp_sandwich hC₁ hC₂ (stdNormalTail_pos x) measureReal_nonneg
      hη_nn hη_le hE_le (by positivity) hup_lo hup_hi).trans_eq hrhs,
    (poly_bound_of_exp_sandwich hC₁ hC₂ (stdNormalCdf_pos x) measureReal_nonneg
      hη_nn hη_le hE_le (by positivity) hlo_lo hlo_hi).trans_eq hrhs⟩

/-- **Proposition 10 (`prop:nonuniform:CLT:crude`), repaired first display (upper tail)**:
restores the missing $(1 + x)$ factors in `5_REM_moderate_proof.tex:21`. -/
theorem prop_nonuniform_CLT_crude_repaired_pos :
    ∃ a' C : ℝ, 0 < a' ∧ 0 < C ∧
      ∀ {m n N : ℕ}, 2 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {x : ℝ},
            0 ≤ x → x ≤ a' * (N : ℝ) ^ ((1 : ℝ) / 6) →
            x ^ 2 / (n : ℝ) + (1 + x) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 →
            |P.real {ω | remEnergy n N Y i ω > x} / stdNormalTail x - 1| ≤
              C * ((1 + x ^ 2) / (n : ℝ) + (1 + x) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) +
                (1 + x ^ 3) / sqrt (N : ℝ)) := by
  obtain ⟨a', C, ha', hC, habs⟩ := prop_nonuniform_CLT_crude_repaired_abs
  refine ⟨a', C, ha', hC, fun {m n N} hN {Ω} _ {P} {Y} hY i {x} hx0 hxa hsmall ↦ ?_⟩
  have h := (habs hN hY i (by rwa [abs_of_nonneg hx0]) (by rwa [abs_of_nonneg hx0])).1
  rwa [abs_of_nonneg hx0] at h

/-- **Proposition 10 (`prop:nonuniform:CLT:crude`), repaired first display (lower tail)**:
restores the missing $(1 + |x|)$ factors in `5_REM_moderate_proof.tex:32`. -/
theorem prop_nonuniform_CLT_crude_repaired_neg :
    ∃ a' C : ℝ, 0 < a' ∧ 0 < C ∧
      ∀ {m n N : ℕ}, 2 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {x : ℝ},
            -a' * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ x → x ≤ 0 →
            x ^ 2 / (n : ℝ) + (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 →
            |P.real {ω | remEnergy n N Y i ω < x} / stdNormalCdf x - 1| ≤
              C * ((1 + x ^ 2) / (n : ℝ) + (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) +
                (1 + |x| ^ 3) / sqrt (N : ℝ)) := by
  obtain ⟨a', C, ha', hC, habs⟩ := prop_nonuniform_CLT_crude_repaired_abs
  exact ⟨a', C, ha', hC, fun {m n N} hN {Ω} _ {P} {Y} hY i {x} hxlo hx0 hsmall ↦
    (habs hN hY i (by rw [abs_of_nonpos hx0]; linarith) hsmall).2⟩

private lemma counterexample_powers (k : ℕ) :
    sqrt (((k ^ 16 + 1 - 1 : ℕ) : ℝ)) = (k : ℝ) ^ 8 ∧
      ((k ^ 6 : ℕ) : ℝ) * sqrt ((k ^ 6 : ℕ) : ℝ) = (k : ℝ) ^ 9 ∧
      ((k ^ 6 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) ^ 9 := by
  have h1 : sqrt (((k ^ 16 + 1 - 1 : ℕ) : ℝ)) = (k : ℝ) ^ 8 := by
    rw [Nat.add_sub_cancel, Nat.cast_pow, show (k : ℝ) ^ 16 = ((k : ℝ) ^ 8) ^ 2 by ring,
      sqrt_sq (by positivity)]
  have h2 : ((k ^ 6 : ℕ) : ℝ) * sqrt ((k ^ 6 : ℕ) : ℝ) = (k : ℝ) ^ 9 := by
    rw [Nat.cast_pow, show (k : ℝ) ^ 6 = ((k : ℝ) ^ 3) ^ 2 by ring, sqrt_sq (by positivity)]; ring
  exact ⟨h1, h2, (natCast_mul_sqrt_eq_rpow_three_halves (k ^ 6)).symm.trans h2⟩

/-- **Compiling erratum counterexample for the literal first display of Proposition 10**
(`5_REM_moderate_proof.tex:21`): on `iidLogChiSqMeasure 1 (N k - 1) (n k)` with $n_k = k^6$,
$N_k = k^{16} + 1$, and $x_k = k^2$, all scaling hypotheses and vanishing literal error hold, yet
$\mathbb{P}(E_1 > x_k) / \Phi^c(x_k) \to +\infty$, refuting the literal bound. -/
theorem prop_nonuniform_CLT_crude_literal_counterexample :
    let n : ℕ → ℕ := fun k ↦ k ^ 6
    let N : ℕ → ℕ := fun k ↦ k ^ 16 + 1
    let x : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2
    Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
      ((fun k ↦ (N k : ℝ)) =o[atTop] (fun k ↦ (n k : ℝ) ^ 3)) ∧
      (x =o[atTop] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6))) ∧ (∀ k, 0 ≤ x k) ∧
      Tendsto (fun k ↦ 1 / (n k : ℝ) + sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) +
          (1 + |x k| ^ 3) / sqrt (N k : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (iidLogChiSqMeasure 1 (N k - 1) (n k)).real
          {ω | remEnergy (n k) (N k) (canonicalLogChiSq 1 (N k - 1)) ⟨0, Nat.zero_lt_one⟩ ω >
            x k} / stdNormalTail (x k)) atTop atTop ∧
      ¬ ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ k in atTop, x k ≤ a * (N k : ℝ) ^ ((1 : ℝ) / 6) ∧
          |(iidLogChiSqMeasure 1 (N k - 1) (n k)).real
              {ω | remEnergy (n k) (N k) (canonicalLogChiSq 1 (N k - 1)) ⟨0, Nat.zero_lt_one⟩ ω >
                x k} / stdNormalTail (x k) - 1| ≤
            C * (1 / (n k : ℝ) + sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) +
              (1 + |x k| ^ 3) / sqrt (N k : ℝ)) := by
  intro n N x
  have hn_top := tendsto_atTop_mono (fun k ↦ Nat.le_self_pow (by decide : 6 ≠ 0) k) tendsto_id
  have hN_top := tendsto_atTop_mono
    (fun k ↦ (Nat.le_self_pow (by decide : 16 ≠ 0) k).trans (Nat.le_succ _)) tendsto_id
  have hinv_k : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hNn_o : (fun k ↦ (N k : ℝ)) =o[atTop] (fun k ↦ (n k : ℝ) ^ 3) := by
    rw [isLittleO_iff_tendsto']
    · refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using hinv_k.const_mul (2 : ℝ))
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; have hk0 : (0 : ℝ) < k := by linarith
      rw [norm_eq_abs, abs_of_nonneg (by positivity),
        show (N k : ℝ) / (n k : ℝ) ^ 3 = ((k : ℝ) ^ 16 + 1) / (k : ℝ) ^ 18 by
          dsimp [N, n]; push_cast; ring]
      exact (div_le_div₀ (by positivity)
        (show (k : ℝ) ^ 16 + 1 ≤ 2 * (k : ℝ) ^ 16 by linarith [one_le_pow₀ hk1 (n := 16)])
        (by positivity)
        (by nlinarith [show (k : ℝ) ^ 17 * (k : ℝ) = (k : ℝ) ^ 18 by ring,
          show (0 : ℝ) ≤ (k : ℝ) ^ 17 by positivity] : (k : ℝ) ^ 17 ≤ (k : ℝ) ^ 18)).trans_eq
        (by field_simp [hk0.ne'])
    · exact (eventually_ge_atTop 1).mono fun _ hk h0 ↦
        absurd h0 (ne_of_gt (by dsimp [n]; positivity))
  have hxN_o : x =o[atTop] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6)) := by
    rw [isLittleO_iff_tendsto']
    · refine squeeze_zero_norm' ?_ (by
        simpa only [Function.comp_def, sqrt_zero, sqrt_inv, one_div] using
          continuous_sqrt.continuousAt.tendsto.comp hinv_k)
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; have hk0 : (0 : ℝ) < k := by linarith
      have hrpow_ge : (k : ℝ) ^ 2 * sqrt (k : ℝ) ≤ (N k : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) ^ 2 * sqrt (k : ℝ)
            = (k : ℝ) ^ ((5 : ℝ) / 2) := by
              rw [sqrt_eq_rpow, ← rpow_natCast (k : ℝ) 2, ← rpow_add hk0]; norm_num
          _ ≤ (k : ℝ) ^ ((8 : ℝ) / 3) := rpow_le_rpow_of_exponent_le hk1 (by norm_num)
          _ = ((k : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 6) := by
              rw [← rpow_natCast (k : ℝ) 16, ← rpow_mul hk0.le]; norm_num
          _ ≤ (N k : ℝ) ^ ((1 : ℝ) / 6) := rpow_le_rpow (by positivity)
              (by dsimp [N]; push_cast; linarith) (by norm_num)
      rw [norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hrpow_ge).trans_eq
        (by field_simp [hk0.ne', (sqrt_pos.mpr hk0).ne'])
    · exact (eventually_ge_atTop 1).mono fun _ _ h0 ↦
        absurd h0 (rpow_pos_of_pos (Nat.cast_pos.mpr (by dsimp [N]; positivity)) _).ne'
  have hx_nn : ∀ k, 0 ≤ x k := fun _ ↦ sq_nonneg _
  have h1x3_le : ∀ {k : ℕ}, 1 ≤ k → 1 + (x k) ^ 3 ≤ 2 * (k : ℝ) ^ 7 := fun {k} hk ↦ by
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    dsimp [x]; nlinarith [one_le_pow₀ hk1 (n := 7), show (0 : ℝ) ≤ (k : ℝ) ^ 6 by positivity,
      show (k : ℝ) ^ 6 * (k : ℝ) = (k : ℝ) ^ 7 by ring,
      show ((k : ℝ) ^ 2) ^ 3 = (k : ℝ) ^ 6 by ring]
  have herr_lim : Tendsto (fun k ↦ 1 / (n k : ℝ) + sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) +
      (1 + |x k| ^ 3) / sqrt (N k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using hinv_k.const_mul (5 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; have hk0 : (0 : ℝ) < k := by linarith
    have hsN_lo : (k : ℝ) ^ 8 ≤ sqrt (N k : ℝ) := by
      rw [← sqrt_sq (show (0 : ℝ) ≤ (k : ℝ) ^ 8 by positivity)]
      exact sqrt_le_sqrt (by
        dsimp [N]; push_cast; linarith [show ((k : ℝ) ^ 8) ^ 2 = (k : ℝ) ^ 16 by ring])
    have hsN_hi : sqrt (N k : ℝ) ≤ 2 * (k : ℝ) ^ 8 := sqrt_le_iff.mpr ⟨by positivity, by
      dsimp [N]; push_cast; nlinarith [one_le_pow₀ hk1 (n := 16),
        show (2 * (k : ℝ) ^ 8) ^ 2 = 4 * (k : ℝ) ^ 16 by ring]⟩
    have ht1 : 1 / (n k : ℝ) ≤ (k : ℝ)⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le hk0 (by exact_mod_cast Nat.le_self_pow (by decide : 6 ≠ 0) k)
    have ht2 : sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * (k : ℝ)⁻¹ := by
      rw [(counterexample_powers k).2.2]
      exact (div_le_div_of_nonneg_right hsN_hi (by positivity)).trans_eq (by field_simp [hk0.ne'])
    have ht3 : (1 + |x k| ^ 3) / sqrt (N k : ℝ) ≤ 2 * (k : ℝ)⁻¹ := by
      rw [abs_of_nonneg (hx_nn k)]
      exact (div_le_div₀ (by positivity) (h1x3_le hk) (by positivity) hsN_lo).trans_eq
        (by field_simp [hk0.ne'])
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have hdiv_top : Tendsto (fun k ↦ (iidLogChiSqMeasure 1 (N k - 1) (n k)).real
      {ω | remEnergy (n k) (N k) (canonicalLogChiSq 1 (N k - 1)) ⟨0, Nat.zero_lt_one⟩ ω >
        x k} / stdNormalTail (x k)) atTop atTop := by
    obtain ⟨A, a, hA, ha, hcmd⟩ := remEnergy_cramer_shifted_pos
    have hya_ev : ∀ᶠ k : ℕ in atTop, x k ≤ a * ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) := by
      filter_upwards [hxN_o.bound (half_pos ha), eventually_ge_atTop 2] with k hk hk2
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (hx_nn k),
        abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hk
      exact (hk.trans (mul_le_mul_of_nonneg_left
        (rpow_one_sixth_le_two_mul_pred (Nat.succ_le_succ (Nat.one_le_pow _ _ (by omega))))
        (by positivity))).trans_eq (by ring)
    have hcr_ev : ∀ᶠ k : ℕ in atTop, A * (1 + (x k) ^ 3) / sqrt ((N k - 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hlim : Tendsto (fun k : ℕ ↦ A * (1 + (x k) ^ 3) / sqrt ((N k - 1 : ℕ) : ℝ))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using hinv_k.const_mul (2 * A))
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        rw [norm_eq_abs, abs_of_nonneg (by positivity), (counterexample_powers k).1]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h1x3_le hk) hA.le)
          (by positivity)).trans_eq (by field_simp [hk0.ne'])
      exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) (tendsto_exp_atTop.comp
        (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 72) tendsto_natCast_atTop_atTop)))
    filter_upwards [hya_ev, hcr_ev, eventually_ge_atTop 4] with k hya hcr hk4
    have hk_real : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have hk0 : (0 : ℝ) < k := by linarith
    have hn8 : 8 ≤ n k := (by decide : 8 ≤ 4 ^ 6).trans (Nat.pow_le_pow_left hk4 6)
    have hn1 : 1 ≤ n k := by omega
    have hN2 : 2 ≤ N k := Nat.succ_le_succ (Nat.one_le_pow _ _ (by omega))
    obtain ⟨hsN1, hsn, _⟩ := counterexample_powers k
    set y := remAffineShift (n k) (N k) (x k)
    have hy_upper : y ≤ x k - 1 / (36 * (k : ℝ)) := by
      have h := remAffineShift_le_sub_of_eight_le hn8 (N k) (hx_nn k)
      rwa [show sqrt ((N k - 1 : ℕ) : ℝ) / (36 * (n k : ℝ) * sqrt (n k : ℝ)) =
        1 / (36 * (k : ℝ)) by rw [hsN1, mul_assoc, hsn]; field_simp [hk0.ne']] at h
    have hy_lower : (k : ℝ) ^ 2 / 2 ≤ y := by
      have h := abs_remAffineShift_sub_le hn1 (N k) (x k)
      rw [abs_of_nonneg (hx_nn k), hsN1, hsn] at h
      have h1 : x k / (n k : ℝ) ≤ 1 := (div_le_one (by dsimp [n]; positivity)).mpr <| by
        dsimp [x, n]; push_cast
        nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ k) (n := 4),
          show (0 : ℝ) ≤ (k : ℝ) ^ 2 by positivity,
          show (k : ℝ) ^ 2 * (k : ℝ) ^ 4 = (k : ℝ) ^ 6 by ring]
      have h2 : 6 * (k : ℝ) ^ 8 / (k : ℝ) ^ 9 ≤ 6 :=
        (show 6 * (k : ℝ) ^ 8 / (k : ℝ) ^ 9 = 6 / (k : ℝ) by field_simp [hk0.ne']).trans_le
          ((div_le_iff₀ hk0).mpr (by linarith))
      have hlo := (abs_le.mp (show |y - x k| ≤ 7 by linarith)).1; dsimp [x] at hlo ⊢; nlinarith
    have hy_pos : 0 < y := by linarith [show (0 : ℝ) < (k : ℝ) ^ 2 / 2 by positivity]
    have hy_le_x : y ≤ x k := by linarith [show (0 : ℝ) < 1 / (36 * (k : ℝ)) by positivity]
    have hQ_ratio : exp ((k : ℝ) / 72) ≤ stdNormalTail y / stdNormalTail (x k) :=
      (exp_le_exp.mpr <| (show (k : ℝ) / 72 = ((k : ℝ) ^ 2 / 2) * (1 / (36 * (k : ℝ))) by
        field_simp [hk0.ne']; norm_num).trans_le
        (mul_le_mul hy_lower (by linarith) (by positivity) hy_pos.le)).trans
        (exp_mul_sub_le_stdNormalTail_div hy_pos hy_le_x)
    have hcr_y : A * (1 + y ^ 3) / sqrt ((N k - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith [pow_le_pow_left₀ hy_pos.le hy_le_x 3]) hA.le) (sqrt_nonneg _)).trans hcr
    have hP_ratio : 1 / 2 ≤ (iidLogChiSqMeasure 1 (N k - 1) (n k)).real
          {ω | remEnergy (n k) (N k) (canonicalLogChiSq 1 (N k - 1)) ⟨0, Nat.zero_lt_one⟩ ω >
            x k} / stdNormalTail y := by
      linarith [(abs_le.mp ((hcmd hN2 (isIIDLogChiSq_canonicalLogChiSq 1 (N k - 1) hn1)
        ⟨0, Nat.zero_lt_one⟩ hy_pos.le (hy_le_x.trans hya)).trans hcr_y)).1]
    exact (mul_le_mul hP_ratio hQ_ratio (exp_pos _).le (by linarith)).trans_eq
      (by field_simp [stdNormalTail_ne_zero y, stdNormalTail_ne_zero (x k)])
  refine ⟨hn_top, hN_top, hNn_o, hxN_o, hx_nn, herr_lim, hdiv_top, ?_⟩
  rintro ⟨a, C, _, _, hev⟩
  have hCerr : Tendsto (fun k ↦ C * (1 / (n k : ℝ) + sqrt (N k : ℝ) /
      (n k : ℝ) ^ (3 / 2 : ℝ) + (1 + |x k| ^ 3) / sqrt (N k : ℝ))) atTop (𝓝 0) := by
    convert herr_lim.const_mul C using 1; ring
  obtain ⟨k, ⟨_, hle⟩, hC1, hge3⟩ := (hev.and (((hCerr.eventually (Iio_mem_nhds zero_lt_one)).mono
    fun _ h ↦ h.le).and (hdiv_top.eventually (eventually_ge_atTop (3 : ℝ))))).exists
  linarith [(abs_le.mp hle).2]

end Prop10FirstDisplay

/-! ### 5. Proposition 10 Second Display (Asymptotic Tail Regimes) -/

section Prop10SecondDisplay

variable {ι : Type*} {l : Filter ι} {m n N : ι → ℕ} {x : ι → ℝ} {Ω : ι → Type*}
  [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  {Y : ∀ k, Fin (m k) → Fin (N k - 1) → Ω k → ℝ}

private lemma isLittleO_one_iff_tendsto_zero {f : ι → ℝ} :
    f =o[l] (fun _ ↦ (1 : ℝ)) ↔ Tendsto f l (𝓝 0) := by
  simpa only [div_one] using isLittleO_iff_tendsto (𝕜 := ℝ) fun _ h ↦ absurd h one_ne_zero

private lemma isLittleO_const_of_tendsto_abs_atTop {g : ι → ℝ} (c : ℝ)
    (hg : Tendsto (fun k ↦ |g k|) l atTop) : (fun _ : ι ↦ c) =o[l] g :=
  isLittleO_const_left.mpr (Or.inr <| by simpa only [Function.comp_def, Real.norm_eq_abs] using hg)

private lemma tendsto_sqrt_div_rpow_three_halves_zero (hn : Tendsto n l atTop)
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3)) :
    Tendsto (fun k ↦ sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) l (𝓝 0) := by
  refine (by simpa only [Function.comp_def, sqrt_zero] using
    continuous_sqrt.continuousAt.tendsto.comp hNn.tendsto_div_nhds_zero :
    Tendsto (fun k ↦ sqrt ((N k : ℝ) / (n k : ℝ) ^ 3)) l (𝓝 0)).congr'
    ((hn.eventually (eventually_ge_atTop 1)).mono fun k _ ↦ ?_)
  dsimp only; rw [sqrt_div (Nat.cast_nonneg _), ← natCast_mul_sqrt_eq_rpow_three_halves]
  congr 1; rw [show (n k : ℝ) ^ 3 = (n k : ℝ) ^ 2 * (n k : ℝ) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _)]

private lemma remEnergy_ratio_shifted_tendsto_one (i : ∀ k, Fin (m k))
    (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hxN : x =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6)))
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) :
    Tendsto (fun k ↦ (P k).real {ω | remEnergy (n k) (N k) (Y k) (i k) ω > x k} /
        stdNormalTail (remAffineShift (n k) (N k) (x k))) l (𝓝 1) ∧
      Tendsto (fun k ↦ (P k).real {ω | remEnergy (n k) (N k) (Y k) (i k) ω < x k} /
        stdNormalCdf (remAffineShift (n k) (N k) (x k))) l (𝓝 1) := by
  obtain ⟨A, a, _, ha, hcmd⟩ := remEnergy_cramer_shifted_abs
  have hratio_zero := tendsto_sqrt_div_rpow_three_halves_zero hn hNn
  have hN1_top : Tendsto (fun k ↦ ((N k - 1 : ℕ) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp <| by
      rw [tendsto_atTop] at hN ⊢; exact fun b ↦ (hN (b + 1)).mono fun _ hk ↦ by omega
  have hx_o_N1 : x =o[l] (fun k ↦ ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
    hxN.trans_isBigO <| IsBigO.of_bound 2 <| (hN.eventually (eventually_ge_atTop 2)).mono
      fun _ hNk ↦ by
        simp only [norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
        exact rpow_one_sixth_le_two_mul_pred hNk
  have hy_o : (fun k ↦ remAffineShift (n k) (N k) (x k)) =o[l]
      (fun k ↦ ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) ((hx_o_N1.norm_left.const_mul_left 2).add
      (isLittleO_const_of_tendsto_abs_atTop (6 : ℝ) (tendsto_atTop_mono (fun _ ↦ le_abs_self _)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hN1_top))))
    filter_upwards [hn.eventually (eventually_ge_atTop 1),
      hratio_zero.eventually (Iio_mem_nhds zero_lt_one)] with k hnk hsm
    rw [one_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖x k‖ + 6),
      norm_eq_abs]
    exact abs_remAffineShift_le_two_mul_add_six hnk hsm.le (x k)
  have hcr_zero : Tendsto (fun k ↦ A * (1 + |remAffineShift (n k) (N k) (x k)| ^ 3) /
      sqrt ((N k - 1 : ℕ) : ℝ)) l (𝓝 0) := by
    have h1_zero : Tendsto (fun k ↦ 1 / sqrt ((N k - 1 : ℕ) : ℝ)) l (𝓝 0) := by
      simpa only [Function.comp_def, one_div, sqrt_eq_rpow] using tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hN1_top)
    have hy3_zero : Tendsto (fun k ↦ |remAffineShift (n k) (N k) (x k)| ^ 3 /
        sqrt ((N k - 1 : ℕ) : ℝ)) l (𝓝 0) :=
      (by simpa only [zero_pow (by decide : 3 ≠ 0), norm_eq_abs] using
        (hy_o.norm_left.tendsto_div_nhds_zero).pow 3 : Tendsto (fun k ↦
          (|remAffineShift (n k) (N k) (x k)| / ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) ^ 3)
          l (𝓝 0)).congr' ((hN.eventually (eventually_ge_atTop 2)).mono fun k _ ↦ by
            dsimp only; rw [div_pow, ← rpow_mul_natCast (Nat.cast_nonneg _), sqrt_eq_rpow]
            norm_num)
    have hsum : Tendsto (fun k ↦ A * (1 / sqrt ((N k - 1 : ℕ) : ℝ) +
        |remAffineShift (n k) (N k) (x k)| ^ 3 / sqrt ((N k - 1 : ℕ) : ℝ))) l (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (h1_zero.add hy3_zero).const_mul A
    exact hsum.congr fun _ ↦ by ring
  have hya_ev : ∀ᶠ k in l,
      |remAffineShift (n k) (N k) (x k)| ≤ a * ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) :=
    (hy_o.bound ha).mono fun _ hk ↦ by
      simpa only [norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] using hk
  refine ⟨?_, ?_⟩ <;> rw [← tendsto_sub_nhds_zero_iff] <;> refine squeeze_zero_norm' ?_ hcr_zero <;>
    filter_upwards [hN.eventually (eventually_ge_atTop 2), hY, hya_ev] with k hNk hYk hyak <;>
    rw [norm_eq_abs]
  · exact (hcmd hNk hYk (i k) hyak).1
  · exact (hcmd hNk hYk (i k) hyak).2

private lemma log_remAffineShift_diff_isLittleO_abs (hn : Tendsto n l atTop)
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hxN : x =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6)))
    (hx_abs : Tendsto (fun k ↦ |x k|) l atTop) :
    ((fun k ↦ log (stdNormalTail (remAffineShift (n k) (N k) (x k))) -
        log (stdNormalTail (x k))) =o[l] (fun k ↦ |x k|)) ∧
      ((fun k ↦ log (stdNormalCdf (remAffineShift (n k) (N k) (x k))) -
        log (stdNormalCdf (x k))) =o[l] (fun k ↦ |x k|)) := by
  have hratio_zero := tendsto_sqrt_div_rpow_three_halves_zero hn hNn
  have hx_div_n : Tendsto (fun k ↦ |x k| / (n k : ℝ)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [Function.comp_def, one_div, sqrt_eq_rpow] using tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp hn)))
    filter_upwards [hn.eventually (eventually_ge_atTop 1), hxN.bound zero_lt_one,
      hNn.bound zero_lt_one] with k hnk hxNk hNnk
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    rw [norm_eq_abs, norm_eq_abs, one_mul,
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hxNk
    rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)] at hNnk
    have hx_le_sn : |x k| ≤ sqrt (n k : ℝ) :=
      (hxNk.trans (rpow_le_rpow (Nat.cast_nonneg _) hNnk (by norm_num))).trans_eq <| by
        rw [← rpow_natCast (n k : ℝ) 3, ← rpow_mul hnk_pos.le, sqrt_eq_rpow]; norm_num
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right hx_le_sn hnk_pos.le).trans_eq <| by
      rw [← one_div (2 : ℝ), ← sqrt_eq_rpow]
      field_simp [(sqrt_pos.mpr hnk_pos).ne', hnk_pos.ne']
      linarith [mul_self_sqrt hnk_pos.le]
  have hpert : ∀ᶠ k in l, ((1 + |x k|) * |remAffineShift (n k) (N k) (x k) - x k| +
        (remAffineShift (n k) (N k) (x k) - x k) ^ 2) / |x k| ≤
      156 * (|x k| / (n k : ℝ) + sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1),
      hratio_zero.eventually (Iio_mem_nhds zero_lt_one),
      hx_abs.eventually (eventually_ge_atTop (1 : ℝ))] with k hnk hsm hx1
    have hx_pos : 0 < |x k| := zero_lt_one.trans_le hx1
    have hdiv1 : |x k| * (1 + |x k|) / (n k : ℝ) / |x k| ≤ 2 * (|x k| / (n k : ℝ)) :=
      (show |x k| * (1 + |x k|) / (n k : ℝ) / |x k| = (1 + |x k|) / (n k : ℝ) by
        field_simp [hx_pos.ne']).trans_le <|
        (div_le_div_of_nonneg_right (show 1 + |x k| ≤ 2 * |x k| by linarith)
          (Nat.cast_nonneg _)).trans_eq (by ring)
    have hdiv2 : (1 + |x k|) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) / |x k| ≤
        2 * (sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [show (1 + |x k|) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) / |x k| =
        ((1 + |x k|) / |x k|) * (sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hx_pos).mpr (by linarith))
        (div_nonneg (sqrt_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))
    linarith [div_le_div_of_nonneg_right (log_perturbation_remAffineShift_le hnk hsm.le (x k))
        hx_pos.le,
      show 78 * (|x k| * (1 + |x k|) / (n k : ℝ) +
          (1 + |x k|) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) / |x k| =
        78 * (|x k| * (1 + |x k|) / (n k : ℝ) / |x k| +
          (1 + |x k|) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) / |x k|) by ring]
  have hgo (f : ℝ → ℝ)
      (hf : ∀ a b, |log (f b) - log (f a)| ≤ (1 + |a|) * |b - a| + (b - a) ^ 2) :
      (fun k ↦ log (f (remAffineShift (n k) (N k) (x k))) - log (f (x k))) =o[l]
        (fun k ↦ |x k|) := by
    rw [isLittleO_iff_tendsto']
    · refine squeeze_zero_norm' ?_ (by simpa [add_zero, mul_zero] using
        (hx_div_n.add hratio_zero).const_mul (156 : ℝ))
      filter_upwards [hpert, hx_abs.eventually (eventually_ge_atTop (1 : ℝ))] with k hpk hx1
      have hx_pos : 0 < |x k| := zero_lt_one.trans_le hx1
      rw [norm_eq_abs, abs_div, abs_of_pos hx_pos]
      exact (div_le_div_of_nonneg_right (hf (x k) _) hx_pos.le).trans hpk
    · exact (hx_abs.eventually (eventually_ge_atTop (1 : ℝ))).mono fun _ hx1 h0 ↦ by linarith
  exact ⟨hgo stdNormalTail abs_log_stdNormalTail_sub_le_abs,
    hgo stdNormalCdf abs_log_stdNormalCdf_sub_le_abs⟩

private lemma log_stdNormalTail_add_sq_div_two_isLittleO (hx_top : Tendsto x l atTop) :
    (fun k ↦ log (stdNormalTail (x k)) + (x k) ^ 2 / 2) =o[l] x := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_)
    ((isLittleO_const_of_tendsto_abs_atTop (log (2 * sqrt (2 * Real.pi)))
      (tendsto_atTop_mono (fun _ ↦ le_abs_self _) hx_top)).add
      (isLittleO_log_id_atTop.comp_tendsto hx_top))
  filter_upwards [hx_top.eventually (eventually_ge_atTop (1 : ℝ))] with k hx1
  have hx_pos : 0 < x k := zero_lt_one.trans_le hx1
  obtain ⟨hlo, hhi⟩ := stdNormalTail_asymptotic_bounds hx1
  have hsp_gt1 : 1 < sqrt (2 * Real.pi) := by
    rw [lt_sqrt zero_le_one]; linarith [Real.pi_gt_three]
  have hlog_lo := log_le_log (by positivity) hlo
  have hlog_hi := log_le_log (stdNormalTail_pos (x k)) hhi
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, one_div, log_inv,
    log_mul (by positivity) hx_pos.ne'] at hlog_lo hlog_hi
  dsimp only [Function.comp_def]
  rw [one_mul, norm_eq_abs, norm_eq_abs,
    abs_of_nonneg (add_nonneg (log_pos (by linarith)).le (log_nonneg hx1)), abs_le]
  exact ⟨by linarith, by linarith [log_pos hsp_gt1, log_nonneg hx1]⟩

private lemma omega_tail_of_shifted_ratio {p q g : ι → ℝ} (hq_pos : ∀ k, 0 < q k)
    (hg_abs : Tendsto (fun k ↦ |g k|) l atTop) (hrat : Tendsto (fun k ↦ p k / q k) l (𝓝 1))
    (hr_o : (fun k ↦ log (q k) + (x k) ^ 2 / 2) =o[l] g) :
    ((fun k ↦ log (p k) + (x k) ^ 2 / 2) =o[l] g) ∧
      ∃ r : ι → ℝ, r =o[l] g ∧ Tendsto (fun k ↦ p k / exp (-(x k) ^ 2 / 2 + r k)) l (𝓝 1) := by
  let r : ι → ℝ := fun k ↦ log (q k) + (x k) ^ 2 / 2
  have hexp_r (k : ι) : exp (-(x k) ^ 2 / 2 + r k) = q k := by
    rw [show -(x k) ^ 2 / 2 + r k = log (q k) by dsimp [r]; ring, exp_log (hq_pos k)]
  have hlog_rat : Tendsto (fun k ↦ log (p k) - log (q k)) l (𝓝 0) := by
    refine (by simpa only [Function.comp_def, log_one] using
      (continuousAt_log one_ne_zero).tendsto.comp hrat :
      Tendsto (fun k ↦ log (p k / q k)) l (𝓝 0)).congr' ?_
    filter_upwards [hrat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
    have hp_pos : 0 < p k := by
      have := mul_pos (by linarith : 0 < p k / q k) (hq_pos k)
      rwa [div_mul_cancel₀ _ (hq_pos k).ne'] at this
    exact log_div hp_pos.ne' (hq_pos k).ne'
  refine ⟨?_, r, hr_o, by simpa only [hexp_r] using hrat⟩
  rw [show (fun k ↦ log (p k) + (x k) ^ 2 / 2) =
    fun k ↦ (log (p k) - log (q k)) + r k by funext k; dsimp [r]; ring]
  exact ((isLittleO_one_iff_tendsto_zero.mpr hlog_rat).trans_isBigO
    (isLittleO_const_of_tendsto_abs_atTop (1 : ℝ) hg_abs).isBigO).add hr_o

/-- **Proposition 10 (`prop:nonuniform:CLT:crude`), second display (growing positive threshold)**:
$\log \mathbb{P}(E_i > x) + x^2 / 2 = o(x)$ and
$\mathbb{P}(E_i > x) = (1 + o(1)) \exp(-x^2 / 2 + o(x))$. -/
theorem prop_nonuniform_CLT_crude_pos_omega (i : ∀ k, Fin (m k))
    (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hxN : x =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6)))
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) (hx_top : Tendsto x l atTop) :
    ((fun k ↦ log ((P k).real {ω | remEnergy (n k) (N k) (Y k) (i k) ω > x k}) +
        (x k) ^ 2 / 2) =o[l] x) ∧
      ∃ r : ι → ℝ, r =o[l] x ∧ Tendsto (fun k ↦ (P k).real
        {ω | remEnergy (n k) (N k) (Y k) (i k) ω > x k} / exp (-(x k) ^ 2 / 2 + r k)) l (𝓝 1) := by
  have hx_abs := tendsto_atTop_mono (fun _ ↦ le_abs_self _) hx_top
  have hdiff : (fun k ↦ log (stdNormalTail (remAffineShift (n k) (N k) (x k))) -
      log (stdNormalTail (x k))) =o[l] x := isLittleO_norm_right.mp <| by
    simpa only [norm_eq_abs] using (log_remAffineShift_diff_isLittleO_abs hn hNn hxN hx_abs).1
  have hr_o : (fun k ↦ log (stdNormalTail (remAffineShift (n k) (N k) (x k))) +
      (x k) ^ 2 / 2) =o[l] x :=
    (hdiff.add (log_stdNormalTail_add_sq_div_two_isLittleO hx_top)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  exact omega_tail_of_shifted_ratio (fun _ ↦ stdNormalTail_pos _) hx_abs
    (remEnergy_ratio_shifted_tendsto_one i hn hN hNn hxN hY).1 hr_o

/-- **Proposition 10 (`prop:nonuniform:CLT:crude`), second display (growing negative threshold)**:
$\log \mathbb{P}(E_i < x) + x^2 / 2 = o(|x|)$ and
$\mathbb{P}(E_i < x) = (1 + o(1)) \exp(-x^2 / 2 + o(|x|))$. -/
theorem prop_nonuniform_CLT_crude_neg_omega (i : ∀ k, Fin (m k))
    (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hxN : x =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6)))
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) (hx_neg : ∀ᶠ k in l, x k < 0)
    (hx_abs : Tendsto (fun k ↦ |x k|) l atTop) :
    ((fun k ↦ log ((P k).real {ω | remEnergy (n k) (N k) (Y k) (i k) ω < x k}) +
        (x k) ^ 2 / 2) =o[l] (fun k ↦ |x k|)) ∧
      ∃ r : ι → ℝ, r =o[l] (fun k ↦ |x k|) ∧ Tendsto (fun k ↦ (P k).real
        {ω | remEnergy (n k) (N k) (Y k) (i k) ω < x k} / exp (-(x k) ^ 2 / 2 + r k)) l (𝓝 1) := by
  have hbase : (fun k ↦ log (stdNormalCdf (x k)) + (x k) ^ 2 / 2) =o[l] (fun k ↦ |x k|) :=
    (log_stdNormalTail_add_sq_div_two_isLittleO hx_abs).congr'
      (hx_neg.mono fun _ hk ↦ by dsimp only; rw [abs_of_neg hk, stdNormalTail_neg, neg_sq])
      EventuallyEq.rfl
  have hr_o : (fun k ↦ log (stdNormalCdf (remAffineShift (n k) (N k) (x k))) +
      (x k) ^ 2 / 2) =o[l] (fun k ↦ |x k|) :=
    ((log_remAffineShift_diff_isLittleO_abs hn hNn hxN hx_abs).2.add hbase).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  exact omega_tail_of_shifted_ratio (fun _ ↦ stdNormalCdf_pos _)
    (tendsto_atTop_mono (fun _ ↦ le_abs_self _) hx_abs)
    (remEnergy_ratio_shifted_tendsto_one i hn hN hNn hxN hY).2 hr_o

private lemma bounded_ratio_of_log_pert {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hf_pos : ∀ t, 0 < f t)
    (hf_pert : ∀ a b, |log (f b) - log (f a)| ≤ (1 + |a|) * |b - a| + (b - a) ^ 2)
    (hn : Tendsto n l atTop)
    (hratio_zero : Tendsto (fun k ↦ sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) l (𝓝 0))
    (hx_bd : ∀ᶠ k in l, |x k| ≤ M) :
    Tendsto (fun k ↦ f (remAffineShift (n k) (N k) (x k)) / f (x k)) l (𝓝 1) := by
  have hinv_n : Tendsto (fun k ↦ 1 / (n k : ℝ)) l (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hlog0 : Tendsto (fun k ↦ log (f (remAffineShift (n k) (N k) (x k))) - log (f (x k)))
      l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, add_zero] using
      ((hinv_n.const_mul (M * (1 + M))).add (hratio_zero.const_mul (1 + M))).const_mul (78 : ℝ))
    filter_upwards [hn.eventually (eventually_ge_atTop 1),
      hratio_zero.eventually (Iio_mem_nhds zero_lt_one), hx_bd] with k hnk hsm hxk
    rw [norm_eq_abs]
    refine ((hf_pert (x k) _).trans (log_perturbation_remAffineShift_le hnk hsm.le (x k))).trans ?_
    have h1 : |x k| * (1 + |x k|) / (n k : ℝ) ≤ M * (1 + M) * (1 / (n k : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hxk (by linarith) (by positivity) hM.le)
        (by positivity)
    have h2 : (1 + |x k|) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) ≤
        (1 + M) * (sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith)
        (div_nonneg (sqrt_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))
    linarith
  have hexp1 : Tendsto (fun k ↦ exp (log (f (remAffineShift (n k) (N k) (x k))) - log (f (x k))))
      l (𝓝 1) := by
    simpa only [Function.comp_def, exp_zero] using continuous_exp.continuousAt.tendsto.comp hlog0
  exact hexp1.congr fun k ↦ by rw [exp_sub, exp_log (hf_pos _), exp_log (hf_pos _)]

private lemma isTheta_exp_of_bounded_ratio {p q : ι → ℝ} {M : ℝ} (hM : 0 < M)
    (hp_nn : ∀ k, 0 ≤ p k) (hq_pos : ∀ k, 0 < q k) (hmain : Tendsto (fun k ↦ p k / q k) l (𝓝 1))
    (hbd : ∀ᶠ k in l, 1 / (sqrt (2 * Real.pi) * (M + 1)) * exp (-(x k) ^ 2 / 2) ≤ q k ∧
      q k ≤ (1 / 2) * exp (-(x k) ^ 2 / 2)) : p =Θ[l] (fun k ↦ exp (-(x k) ^ 2 / 2)) := by
  have hsand : ∀ᶠ k in l, (1 / 2 : ℝ) ≤ p k / q k ∧ p k / q k ≤ 2 :=
    ((hmain.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hmain.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
  refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound (2 * sqrt (2 * Real.pi) * (M + 1)) ?_⟩
  · filter_upwards [hbd, hsand] with k ⟨_, hq_hi⟩ ⟨_, hhi⟩
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (hp_nn k), abs_of_pos (exp_pos _), one_mul]
    linarith [(div_le_iff₀ (hq_pos k)).mp hhi]
  · filter_upwards [hbd, hsand] with k ⟨hq_lo, _⟩ ⟨hlo, _⟩
    rw [norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), abs_of_nonneg (hp_nn k)]
    have hc : 0 < 2 * sqrt (2 * Real.pi) * (M + 1) := by positivity
    exact (show exp (-(x k) ^ 2 / 2) = (2 * sqrt (2 * Real.pi) * (M + 1)) *
        ((1 / 2 : ℝ) * (1 / (sqrt (2 * Real.pi) * (M + 1)) * exp (-(x k) ^ 2 / 2))) by
        field_simp [hc.ne']).trans_le <|
      mul_le_mul_of_nonneg_left (by linarith [(le_div_iff₀ (hq_pos k)).mp hlo]) hc.le

/-- **Proposition 10 (`prop:nonuniform:CLT:crude`), second display (bounded threshold $x = O(1)$)**:
gives $\mathbb{P}(E_i > x) / \Phi^c(x) \to 1$ and all three regimes of
`5_REM_moderate_proof.tex:54-69` ($x > 0$, $x = o(1)$, $x < 0$). -/
theorem prop_nonuniform_CLT_crude_bounded (i : ∀ k, Fin (m k))
    (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) (hxO : x =O[l] (fun _ ↦ (1 : ℝ))) :
    Tendsto (fun k ↦ (P k).real {ω | remEnergy (n k) (N k) (Y k) (i k) ω > x k} /
        stdNormalTail (x k)) l (𝓝 1) ∧
      ((∀ᶠ k in l, 0 < x k) → (fun k ↦ (P k).real
          {ω | remEnergy (n k) (N k) (Y k) (i k) ω > x k}) =Θ[l] (fun k ↦ exp (-(x k) ^ 2 / 2))) ∧
      ((x =o[l] (fun _ ↦ (1 : ℝ))) → Tendsto (fun k ↦ (P k).real
          {ω | remEnergy (n k) (N k) (Y k) (i k) ω > x k}) l (𝓝 (1 / 2))) ∧
      ((∀ᶠ k in l, x k < 0) → (fun k ↦ 1 - (P k).real
          {ω | remEnergy (n k) (N k) (Y k) (i k) ω > x k}) =Θ[l]
        (fun k ↦ exp (-(x k) ^ 2 / 2))) := by
  obtain ⟨M₀, hM₀⟩ := hxO.bound
  let M : ℝ := max 1 M₀; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx_bd : ∀ᶠ k in l, |x k| ≤ M := hM₀.mono fun _ hk ↦ by
    rw [norm_eq_abs, norm_one, mul_one] at hk; exact hk.trans (le_max_right _ _)
  have hxN : x =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6)) :=
    hxO.trans_isLittleO (isLittleO_const_of_tendsto_abs_atTop (1 : ℝ)
      (tendsto_atTop_mono (fun _ ↦ le_abs_self _) ((tendsto_rpow_atTop
        (by norm_num : (0 : ℝ) < 1 / 6)).comp (tendsto_natCast_atTop_atTop.comp hN))))
  obtain ⟨hrat_pos, hrat_neg⟩ := remEnergy_ratio_shifted_tendsto_one i hn hN hNn hxN hY
  have hratio_zero := tendsto_sqrt_div_rpow_three_halves_zero hn hNn
  have hmain_pos : Tendsto (fun k ↦ (P k).real
      {ω | remEnergy (n k) (N k) (Y k) (i k) ω > x k} / stdNormalTail (x k)) l (𝓝 1) := by
    simpa [mul_one] using (hrat_pos.mul (bounded_ratio_of_log_pert hM_pos stdNormalTail_pos
      abs_log_stdNormalTail_sub_le_abs hn hratio_zero hx_bd)).congr fun k ↦ by
      field_simp [stdNormalTail_ne_zero (remAffineShift (n k) (N k) (x k)),
        stdNormalTail_ne_zero (x k)]
  have hmain_neg : Tendsto (fun k ↦ (P k).real
      {ω | remEnergy (n k) (N k) (Y k) (i k) ω < x k} / stdNormalCdf (x k)) l (𝓝 1) := by
    simpa [mul_one] using (hrat_neg.mul (bounded_ratio_of_log_pert hM_pos stdNormalCdf_pos
      abs_log_stdNormalCdf_sub_le_abs hn hratio_zero hx_bd)).congr fun k ↦ by
      field_simp [stdNormalCdf_ne_zero (remAffineShift (n k) (N k) (x k)),
        stdNormalCdf_ne_zero (x k)]
  refine ⟨hmain_pos, fun hx_pos ↦ ?_, fun hx_o ↦ ?_, fun hx_neg ↦ ?_⟩
  · refine isTheta_exp_of_bounded_ratio hM_pos (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ stdNormalTail_pos _) hmain_pos ?_
    filter_upwards [hx_pos, hx_bd] with k hxk hMk
    obtain ⟨hlo, hhi⟩ := stdNormalTail_bounds_of_nonneg hxk.le
    exact ⟨(mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (show x k + 1 ≤ M + 1 by linarith [abs_of_pos hxk])
        (sqrt_nonneg _))) (by positivity)).trans hlo, hhi⟩
  · have hQ_half : Tendsto (fun k ↦ stdNormalTail (x k)) l (𝓝 (1 / 2)) := by
      simpa only [Function.comp_def, stdNormalTail_zero] using
        continuous_stdNormalTail.continuousAt.tendsto.comp (isLittleO_one_iff_tendsto_zero.mp hx_o)
    simpa [one_mul] using (hmain_pos.mul hQ_half).congr fun k ↦
      div_mul_cancel₀ _ (stdNormalTail_ne_zero (x k))
  · have hcompl : (fun k ↦ 1 - (P k).real {ω | remEnergy (n k) (N k) (Y k) (i k) ω > x k}) =ᶠ[l]
        fun k ↦ (P k).real {ω | remEnergy (n k) (N k) (Y k) (i k) ω < x k} := by
      filter_upwards [hN.eventually (eventually_ge_atTop 2), hY] with k hNk hYk
      exact (hYk.measureReal_remEnergy_lt_eq_one_sub_gt hNk (i k) (x k)).symm
    refine hcompl.isTheta.trans (isTheta_exp_of_bounded_ratio hM_pos (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ stdNormalCdf_pos _) hmain_neg ?_)
    filter_upwards [hx_neg, hx_bd] with k hxk hMk
    obtain ⟨hlo, hhi⟩ := stdNormalCdf_bounds_of_nonpos hxk.le
    exact ⟨(mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (show |x k| + 1 ≤ M + 1 by linarith) (sqrt_nonneg _)))
      (by positivity)).trans hlo, hhi⟩

end Prop10SecondDisplay

/-! ### 6. Uniform Non-Asymptotic Tail and Bin-Interval Corollaries (Section 5.2) -/

section ModerateColdHelpers

private lemma uniform_band_of_exp {p q η_x η ε_x : ℝ} (hq : 0 ≤ q) (hε_nn : 0 ≤ ε_x)
    (hη_le : η_x ≤ η) (hε_le : ε_x ≤ 1 / 2)
    (hlo : q * exp (-η_x) * (1 - ε_x) ≤ p) (hhi : p ≤ q * exp η_x * (1 + ε_x)) :
    (1 / 2 : ℝ) * q * exp (-η) ≤ p ∧ p ≤ (3 / 2 : ℝ) * q * exp η :=
  ⟨(by ring : (1 / 2 : ℝ) * q * exp (-η) = q * exp (-η) * (1 / 2 : ℝ)).trans_le <|
      (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hq)
        (show (1 / 2 : ℝ) ≤ 1 - ε_x by linarith) (by norm_num) (by positivity)).trans hlo,
    hhi.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hη_le) hq)
      (show 1 + ε_x ≤ 3 / 2 by linarith) (by linarith) (by positivity)).trans_eq (by ring)⟩

/-- **Uniform non-asymptotic tail bounds for `remEnergy`** across all $0 \le x \le M$ in terms of
$\Phi^c(x) e^{\pm \eta}$ and $e^{-x^2/2 \pm \eta}$. -/
theorem remEnergy_tail_log_error_uniform :
    ∃ a' C₁ C₂ : ℝ, 0 < a' ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m n N : ℕ}, 2 ≤ N → sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 →
        ∀ {M : ℝ}, 0 ≤ M → M ≤ a' * (N : ℝ) ^ ((1 : ℝ) / 6) →
        C₂ * (1 + M ^ 3) / sqrt (N : ℝ) ≤ 1 / 2 →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {x : ℝ}, 0 ≤ x → x ≤ M →
            let η : ℝ := C₁ * (M * (1 + M) / (n : ℝ) +
              (1 + M) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
            ((1 / 2 : ℝ) * stdNormalTail x * exp (-η) ≤ P.real {ω | remEnergy n N Y i ω > x} ∧
              P.real {ω | remEnergy n N Y i ω > x} ≤ (3 / 2 : ℝ) * stdNormalTail x * exp η) ∧
            ((1 / 2 : ℝ) * stdNormalTail x * exp (-η) ≤ P.real {ω | remEnergy n N Y i ω < -x} ∧
              P.real {ω | remEnergy n N Y i ω < -x} ≤ (3 / 2 : ℝ) * stdNormalTail x * exp η) ∧
            (1 / (2 * sqrt (2 * Real.pi) * (M + 1)) * exp (-x ^ 2 / 2 - η) ≤
                P.real {ω | remEnergy n N Y i ω > x} ∧
              P.real {ω | remEnergy n N Y i ω > x} ≤ exp (-x ^ 2 / 2 + η)) ∧
            (1 / (2 * sqrt (2 * Real.pi) * (M + 1)) * exp (-x ^ 2 / 2 - η) ≤
                P.real {ω | remEnergy n N Y i ω < -x} ∧
              P.real {ω | remEnergy n N Y i ω < -x} ≤ exp (-x ^ 2 / 2 + η)) := by
  obtain ⟨a', C₁, C₂, ha', hC₁, hC₂, hexp⟩ := prop_nonuniform_CLT_crude_exp
  refine ⟨a', C₁, C₂, ha', hC₁, hC₂,
    fun {m n N} hN hsmall {M} hM0 hMa hMcr {Ω} _ {P} {Y} hY i {x} hx0 hxM ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hY.one_le_n
  have hx_a' : |x| ≤ a' * (N : ℝ) ^ ((1 : ℝ) / 6) := by rw [abs_of_nonneg hx0]; exact hxM.trans hMa
  obtain ⟨⟨hup_lo, hup_hi⟩, _⟩ := hexp hN hsmall hY i hx_a'
  obtain ⟨_, ⟨hlo_lo, hlo_hi⟩⟩ := hexp hN hsmall hY i (by rw [abs_neg]; exact hx_a')
  rw [abs_neg, stdNormalCdf_neg] at hlo_lo hlo_hi
  set η_x : ℝ := |x| * (1 + |x|) / (n : ℝ) + (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  set η : ℝ := C₁ * (M * (1 + M) / (n : ℝ) + (1 + M) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
  have hη_le : C₁ * η_x ≤ η := by
    dsimp [η_x, η]; rw [abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul hxM (by linarith) (by linarith) hM0) hn_pos.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
        (rpow_nonneg hn_pos.le _))) hC₁.le
  have hε_le : C₂ * (1 + |x| ^ 3) / sqrt (N : ℝ) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg hx0]; linarith [pow_le_pow_left₀ hx0 hxM 3]) hC₂.le)
      (sqrt_nonneg _)).trans hMcr
  rw [show -C₁ * η_x = -(C₁ * η_x) by ring] at hup_lo hlo_lo
  have hbp := uniform_band_of_exp (stdNormalTail_nonneg x) (by positivity) hη_le hε_le hup_lo hup_hi
  have hbn := uniform_band_of_exp (stdNormalTail_nonneg x) (by positivity) hη_le hε_le hlo_lo hlo_hi
  obtain ⟨hQ_lo, hQ_hi⟩ := stdNormalTail_bounds_of_nonneg hx0
  have hstep_lo : 1 / (2 * sqrt (2 * Real.pi) * (M + 1)) * exp (-x ^ 2 / 2 - η) ≤
      (1 / 2 : ℝ) * stdNormalTail x * exp (-η) := by
    have hQM : 1 / (sqrt (2 * Real.pi) * (M + 1)) * exp (-x ^ 2 / 2) ≤ stdNormalTail x :=
      (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (show x + 1 ≤ M + 1 by linarith) (sqrt_nonneg _)))
        (by positivity)).trans hQ_lo
    rw [sub_eq_add_neg, exp_add, show 1 / (2 * sqrt (2 * Real.pi) * (M + 1)) *
        (exp (-x ^ 2 / 2) * exp (-η)) =
        (1 / 2 : ℝ) * (1 / (sqrt (2 * Real.pi) * (M + 1)) * exp (-x ^ 2 / 2)) * exp (-η) by
      field_simp [(sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
        (by linarith : 0 < M + 1).ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQM (by norm_num)) (by positivity)
  have hstep_hi : (3 / 2 : ℝ) * stdNormalTail x * exp η ≤ exp (-x ^ 2 / 2 + η) := by
    rw [exp_add]; nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_hi
      (by norm_num : (0 : ℝ) ≤ 3 / 2)) (exp_pos η).le, mul_pos (exp_pos (-x ^ 2 / 2)) (exp_pos η)]
  exact ⟨hbp, hbn, ⟨hstep_lo.trans hbp.1, hbp.2.trans hstep_hi⟩,
    ⟨hstep_lo.trans hbn.1, hbn.2.trans hstep_hi⟩⟩

private lemma remAffineShift_gap_ge {n N : ℕ} (hn : 1 ≤ n) {u v : ℝ} (huv : u ≤ v) :
    (v - u) / 2 ≤ remAffineShift n N (-u) - remAffineShift n N (-v) := by
  obtain ⟨hs_ge1, hs_le⟩ := sqrt_two_mul_variance_bounds hn
  rw [remAffineShift_sub, show -u - -v = v - u by ring]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (lt_of_lt_of_le zero_lt_one hs_ge1)
    (by linarith [div_le_one_of_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) (Nat.cast_nonneg n)])

private lemma interval_diff_bounds {p₁ p₂ q₁ q₂ ε r : ℝ} (hp₂ : 0 ≤ p₂) (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hε : 0 ≤ ε) (hrel₁ : |p₁ / q₁ - 1| ≤ ε) (hrel₂ : |p₂ / q₂ - 1| ≤ ε)
    (hratio : exp r ≤ q₁ / q₂) :
    q₁ * ((1 - ε) - (1 + ε) * exp (-r)) ≤ p₁ - p₂ ∧ p₁ - p₂ ≤ (1 + ε) * q₁ := by
  have hp₁_lo : (1 - ε) * q₁ ≤ p₁ := (le_div_iff₀ hq₁).mp (by linarith [(abs_le.mp hrel₁).1])
  have hp₁_hi : p₁ ≤ (1 + ε) * q₁ := (div_le_iff₀ hq₁).mp (by linarith [(abs_le.mp hrel₁).2])
  have hp₂_hi : p₂ ≤ (1 + ε) * q₂ := (div_le_iff₀ hq₂).mp (by linarith [(abs_le.mp hrel₂).2])
  have hq₂_le : q₂ ≤ q₁ * exp (-r) := by
    have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hq₂).mp hratio) (exp_pos (-r)).le
    rw [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h1; exact h1
  have := hp₂_hi.trans (mul_le_mul_of_nonneg_left hq₂_le (by linarith))
  exact ⟨by linarith, by linarith⟩

/-- **Quantitative positive-bin interval bounds for `-remEnergy`** (Section 5.2 bins $j \ge 1$):
using the common affine shift so the mean shift cancels in $\tilde{u} - \tilde{v} \ge (v - u)/2$. -/
theorem remEnergy_interval_bounds :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {m n N : ℕ}, 2 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {u v : ℝ},
            u < v → remAffineShift n N (-u) < 0 →
            |remAffineShift n N (-v)| ≤ a * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
            let u_s := remAffineShift n N (-u); let v_s := remAffineShift n N (-v)
            let ε := A * (1 + |v_s| ^ 3) / sqrt ((N - 1 : ℕ) : ℝ)
            (v - u) / 2 ≤ u_s - v_s ∧
              stdNormalCdf u_s * ((1 - ε) - (1 + ε) * exp (u_s * (u_s - v_s))) ≤
                P.real {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω ≤ v} ∧
              P.real {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω ≤ v} ≤
                (1 + ε) * stdNormalCdf u_s := by
  obtain ⟨A, a, hA, ha, hcmd⟩ := remEnergy_cramer_shifted_abs
  refine ⟨A, a, hA, ha, fun {m n N} hN {Ω} _ {P} {Y} hY i {u v} huv hu_neg hv_cram ↦ ?_⟩
  set u_s := remAffineShift n N (-u); set v_s := remAffineShift n N (-v)
  have hgap : (v - u) / 2 ≤ u_s - v_s := remAffineShift_gap_ge hY.one_le_n huv.le
  have hv_lt_u : v_s < u_s := by linarith [sub_pos.mpr huv]
  have hu_abs_le : |u_s| ≤ |v_s| := by
    rw [abs_of_neg hu_neg, abs_of_neg (hv_lt_u.trans hu_neg)]; linarith
  have hcr_u' : |P.real {ω | remEnergy n N Y i ω < -u} / stdNormalCdf u_s - 1| ≤
      A * (1 + |v_s| ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) :=
    ((hcmd hN hY i (hu_abs_le.trans hv_cram)).2).trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [pow_le_pow_left₀ (abs_nonneg u_s) hu_abs_le 3])
        hA.le) (sqrt_nonneg _)
  dsimp only; rw [hY.measureReal_neg_remEnergy_Icc_eq_sub_lt hN i huv.le,
    show u_s * (u_s - v_s) = -((-u_s) * (u_s - v_s)) by ring]
  exact ⟨hgap, interval_diff_bounds measureReal_nonneg (stdNormalCdf_pos u_s)
    (stdNormalCdf_pos v_s) (by positivity) hcr_u' (hcmd hN hY i hv_cram).2
    (exp_mul_sub_le_stdNormalCdf_div hu_neg hv_lt_u.le)⟩

/-- **Quantitative negative-bin interval bounds for `-remEnergy`** (Section 5.2 bins $j \le -1$):
symmetric counterpart of `remEnergy_interval_bounds`. -/
theorem remEnergy_interval_bounds_neg :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {m n N : ℕ}, 2 ≤ N →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
          IsIIDLogChiSq n P Y → ∀ (i : Fin m) {u v : ℝ},
            u < v → 0 < remAffineShift n N (-v) →
            remAffineShift n N (-u) ≤ a * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
            let a_s := remAffineShift n N (-v); let b_s := remAffineShift n N (-u)
            let ε := A * (1 + b_s ^ 3) / sqrt ((N - 1 : ℕ) : ℝ)
            (v - u) / 2 ≤ b_s - a_s ∧
              stdNormalTail a_s * ((1 - ε) - (1 + ε) * exp (-a_s * (b_s - a_s))) ≤
                P.real {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω ≤ v} ∧
              P.real {ω | u ≤ -remEnergy n N Y i ω ∧ -remEnergy n N Y i ω ≤ v} ≤
                (1 + ε) * stdNormalTail a_s := by
  obtain ⟨A, a, hA, ha, hcmd⟩ := remEnergy_cramer_shifted_abs
  refine ⟨A, a, hA, ha, fun {m n N} hN {Ω} _ {P} {Y} hY i {u v} huv ha_pos hb_cram ↦ ?_⟩
  set a_s := remAffineShift n N (-v); set b_s := remAffineShift n N (-u)
  have hgap : (v - u) / 2 ≤ b_s - a_s := remAffineShift_gap_ge hY.one_le_n huv.le
  have ha_lt_b : a_s < b_s := by linarith [sub_pos.mpr huv]
  have hb_pos : 0 < b_s := ha_pos.trans ha_lt_b
  have hcr_a' : |P.real {ω | remEnergy n N Y i ω > -v} / stdNormalTail a_s - 1| ≤
      A * (1 + b_s ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) := by
    have h0 := (hcmd hN hY i (by rw [abs_of_pos ha_pos]; exact ha_lt_b.le.trans hb_cram)).1
    rw [abs_of_pos ha_pos] at h0
    exact h0.trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [pow_le_pow_left₀ ha_pos.le ha_lt_b.le 3]) hA.le)
      (sqrt_nonneg _)
  have hcr_b' : |P.real {ω | remEnergy n N Y i ω > -u} / stdNormalTail b_s - 1| ≤
      A * (1 + b_s ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) := by
    have h0 := (hcmd hN hY i (by rwa [abs_of_pos hb_pos])).1; rwa [abs_of_pos hb_pos] at h0
  dsimp only; rw [hY.measureReal_neg_remEnergy_Icc_eq_sub_gt hN i huv.le,
    show -a_s * (b_s - a_s) = -(a_s * (b_s - a_s)) by ring]
  exact ⟨hgap, interval_diff_bounds measureReal_nonneg (stdNormalTail_pos a_s)
    (stdNormalTail_pos b_s) (by positivity) hcr_a' hcr_b'
    (exp_mul_sub_le_stdNormalTail_div ha_pos ha_lt_b.le)⟩

end ModerateColdHelpers

end Papers.arxiv_2607_04047

end
