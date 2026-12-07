module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27326.CrystalFloquet

import PaperLib.Analysis.Fourier.MeasureFourierDecay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Obstructions to Fast Quantum Dispersion in Long-Range Crystals

Formalization of Section 1.4 (Propositions 1.4 and 1.5) and Section 3 (Propositions 3.1–3.2,
Lemma 3.3, Theorem 3.4, Corollary 3.5, and Lemma 3.6) of Leclerc–Sabri–Sahlsten,
*Arbitrarily Fast Quantum Dispersion in Long-Range Crystals*, under standard Lean axioms.

## Main results

* `not_exp_decay_diagonal_entry`, `not_exp_decay_dispersive`: Paley–Wiener obstruction ruling out
  exponential decay of the diagonal return amplitude and the `ℓ¹ → ℓ∞` dispersive norm.
* `lower_bound_of_local_holder`, `dispersive_lower_bound_of_local_holder`: local `C^α` regularity
  at a single point forces a dispersive lower bound `≳ |t| ^ (-1 / α)`.
* `eventually_antitone_summable_props`, `floquetFun_contDiffOn_Ioo_of_eventually_decreasing`:
  Abel summation proves `h_w ∈ C⁰(ℝ) ∩ C¹((0, 1))` with `h_w'(1/2) = 0` for eventually
  decreasing crystal weights.
* `dispersive_lower_bound_of_eventually_decreasing`,
  `exists_purelyAC_interval_of_eventually_decreasing`,
  `counterexample_monotone_purelyAC_without_nonconst`: `1/t` dispersive obstruction, existence of
  a purely absolutely continuous spectral interval under `W.IsNonConstant`, and counterexample
  showing non-constancy cannot be omitted.
* `CrystalWeights.InW12`, `CrystalWeights.inW12_iff`, `dispersive_lower_bound_of_inW12`,
  `isLocallyFinite_inW12`, `dispersive_lower_bound_of_locallyFinite`: Kahane's `t^{-1/2}`
  obstruction for `W^{1,2}(𝕋)` Floquet symbols and locally finite crystals.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace Papers.arxiv_2608_27326

/-! ### 1. Impossibility of exponential dispersion (Propositions 1.4 and 3.1) -/

/-- No crystal can have exponentially decaying diagonal return amplitude
`⟪δ₀, e^{-i t H_w} δ₀⟫`. -/
theorem not_exp_decay_diagonal_entry (W : CrystalWeights) :
    ¬ ∃ (C c T : ℝ), 0 < C ∧ 0 < c ∧ 0 ≤ T ∧ ∀ t : ℝ, T ≤ |t| →
      ‖inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ))
        (schrodingerEvolution W t (lp.single 2 (0 : ℤ) (1 : ℂ)))‖ ≤ C * Real.exp (-c * |t|) := by
  have : IsProbabilityMeasure (spectralMeasure W) := isProbabilityMeasure_spectralMeasure W
  have hne : spectralMeasure W ≠ 0 := fun h0 ↦ by
    have h1 := IsProbabilityMeasure.measure_univ (μ := spectralMeasure W); rw [h0] at h1; simp at h1
  rintro ⟨C, c, T, hC, hc, hT, hdecay⟩
  refine MeasureTheory.Measure.not_charFun_exp_decay_of_compactSupport hne
    (isCompact_support_spectralMeasure W) ⟨C, c, T, hC, hc, hT, fun t ht ↦ ?_⟩
  have hcf := charFun_spectralMeasure_neg W (-t); rw [neg_neg] at hcf; rw [hcf]
  simpa only [abs_neg] using hdecay (-t) (by simpa only [abs_neg] using ht)

/-- No crystal can exhibit exponential decay of the `ℓ¹ → ℓ∞` dispersive norm `‖e^{-i t H_w}‖`.
-/
theorem not_exp_decay_dispersive (W : CrystalWeights) :
    ¬ ∃ (C c T : ℝ), 0 < C ∧ 0 < c ∧ 0 ≤ T ∧ ∀ t : ℝ, T ≤ |t| →
      ‖expOpL1ToLinfty W t‖ ≤ C * Real.exp (-c * |t|) := by
  rintro ⟨C, c, T, hC, hc, hT, hdecay⟩
  exact not_exp_decay_diagonal_entry W ⟨C, c, T, hC, hc, hT, fun t ht ↦
    (norm_inner_delta0_le_opNorm_expOpL1ToLinfty W t).trans (hdecay t ht)⟩

/-! ### 2. Lemma 3.3: Eventually antitone summable sequences -/

/-- For a nonnegative, eventually decreasing, summable sequence `u : ℕ → ℝ`, we have `n u_n → 0`
and `∑ |n u_n - (n + 1) u_{n+1}| < ∞`. -/
theorem eventually_antitone_summable_props {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (hu_dec : ∃ N₀ : ℕ, ∀ n ≥ N₀, u (n + 1) ≤ u n) (hu_sum : Summable u) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * u n) Filter.atTop (nhds 0) ∧
      Summable (fun n : ℕ ↦ |(n : ℝ) * u n - ((n + 1 : ℕ) : ℝ) * u (n + 1)|) := by
  obtain ⟨N₀, hdec⟩ := hu_dec
  have hant : ∀ m n : ℕ, N₀ ≤ m → m ≤ n → u n ≤ u m := fun m n hm hmn ↦ by
    induction hmn with
    | refl => exact le_rfl
    | step hmn ih => exact (hdec _ (hm.trans hmn)).trans ih
  refine ⟨?_, ?_⟩
  · have htail : Tendsto (fun m : ℕ ↦ 2 * ∑' k : ℕ, u (m + k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, u (m + k)) atTop (𝓝 0) := by
        have hsub : Tendsto (fun m ↦ (∑' i, u i) - ∑ i ∈ Finset.range m, u i) atTop (𝓝 0) := by
          simpa only [sub_self] using
            (tendsto_const_nhds (x := ∑' i, u i)).sub hu_sum.hasSum.tendsto_sum_nat
        exact hsub.congr fun m ↦ by
          simpa only [add_comm m] using (eq_sub_of_add_eq' (hu_sum.sum_add_tsum_nat_add m)).symm
      simpa only [mul_zero] using h1.const_mul 2
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    refine squeeze_zero_norm' ?_ (htail.comp hdiv)
    filter_upwards [eventually_ge_atTop (2 * N₀)] with n hn
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hu_nn n))]
    have hmN : N₀ ≤ n / 2 := by omega
    have hcard : (n : ℝ) ≤ 2 * ((Finset.Icc (n / 2) n).card : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : n ≤ 2 * (n + 1 - n / 2))
    have hsum_le : ((Finset.Icc (n / 2) n).card : ℝ) * u n ≤
        ∑ k ∈ Finset.Icc (n / 2) n, u k := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦
        hant k n (hmN.trans (Finset.mem_Icc.mp hk).1) (Finset.mem_Icc.mp hk).2
    have hsum_tail : ∑ k ∈ Finset.Icc (n / 2) n, u k ≤ ∑' j : ℕ, u (n / 2 + j) := by
      let f : ℕ → ℕ := fun j ↦ n / 2 + j
      have hf_inj : Function.Injective f := fun a b hab ↦ by dsimp [f] at hab; omega
      have hsub : Finset.Icc (n / 2) n ⊆ (Finset.range (n - n / 2 + 1)).map ⟨f, hf_inj⟩ := by
        intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_map]
        exact ⟨k - n / 2, Finset.mem_range.mpr (by omega), by dsimp [f]; omega⟩
      calc
        _ ≤ ∑ k ∈ (Finset.range (n - n / 2 + 1)).map ⟨f, hf_inj⟩, u k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hu_nn _
        _ = ∑ j ∈ Finset.range (n - n / 2 + 1), u (n / 2 + j) := by rw [Finset.sum_map]; rfl
        _ ≤ ∑' j : ℕ, u (n / 2 + j) :=
          (hu_sum.comp_injective hf_inj).sum_le_tsum _ fun _ _ ↦ hu_nn _
    calc
      (n : ℝ) * u n ≤ 2 * ((Finset.Icc (n / 2) n).card : ℝ) * u n :=
        mul_le_mul_of_nonneg_right hcard (hu_nn n)
      _ = 2 * (((Finset.Icc (n / 2) n).card : ℝ) * u n) := by ring
      _ ≤ 2 * ∑ k ∈ Finset.Icc (n / 2) n, u k := by gcongr
      _ ≤ 2 * ∑' j : ℕ, u (n / 2 + j) := by gcongr
  · rw [← summable_nat_add_iff N₀]
    let d : ℕ → ℝ := fun n ↦ ((n + N₀ : ℕ) : ℝ) * (u (n + N₀) - u (n + N₀ + 1))
    have hd_nn (n : ℕ) : 0 ≤ d n :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hdec _ (by omega)))
    have hd_sum : Summable d := by
      refine summable_of_sum_range_le hd_nn (c := (N₀ : ℝ) * u N₀ + ∑' k : ℕ, u k) fun M ↦ ?_
      have hid (n : ℕ) : d n = (((n + N₀ : ℕ) : ℝ) * u (n + N₀) -
          ((n + N₀ + 1 : ℕ) : ℝ) * u (n + N₀ + 1)) + u (n + N₀ + 1) := by
        dsimp [d]; push_cast; ring
      simp_rw [hid, Finset.sum_add_distrib]
      have htel : ∑ n ∈ Finset.range M, (((n + N₀ : ℕ) : ℝ) * u (n + N₀) -
          ((n + N₀ + 1 : ℕ) : ℝ) * u (n + N₀ + 1)) =
          (N₀ : ℝ) * u N₀ - ((M + N₀ : ℕ) : ℝ) * u (M + N₀) := by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hu_tail : ∑ n ∈ Finset.range M, u (n + N₀ + 1) ≤ ∑' k : ℕ, u k := by
        let g : ℕ → ℕ := fun n ↦ n + N₀ + 1
        have hg_inj : Function.Injective g := fun a b hab ↦ by dsimp [g] at hab; omega
        calc
          _ = ∑ k ∈ (Finset.range M).map ⟨g, hg_inj⟩, u k := by rw [Finset.sum_map]; rfl
          _ ≤ ∑' k : ℕ, u k := hu_sum.sum_le_tsum _ fun _ _ ↦ hu_nn _
      have hM_nn : 0 ≤ ((M + N₀ : ℕ) : ℝ) * u (M + N₀) := mul_nonneg (Nat.cast_nonneg _) (hu_nn _)
      linarith [htel, hu_tail, hM_nn]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (hd_sum.add ((summable_nat_add_iff (N₀ + 1)).mpr hu_sum))
    have hsplit : ((n + N₀ : ℕ) : ℝ) * u (n + N₀) - ((n + N₀ + 1 : ℕ) : ℝ) * u (n + N₀ + 1) =
        d n - u (n + N₀ + 1) := by dsimp [d]; push_cast; ring
    rw [hsplit]
    calc
      |d n - u (n + N₀ + 1)| ≤ |d n| + |u (n + N₀ + 1)| := abs_sub _ _
      _ = d n + u (n + N₀ + 1) := by rw [abs_of_nonneg (hd_nn n), abs_of_nonneg (hu_nn _)]

/-! ### 3. Regularity obstruction for local Hölder Floquet symbols (Proposition 3.2) -/

private def dirichletSum (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

private def fejerKer (N : ℕ) (x : ℝ) : ℝ := ((N + 1 : ℝ))⁻¹ * ‖dirichletSum N x‖ ^ 2

private lemma fejerKer_continuous (N : ℕ) : Continuous (fejerKer N) := by
  unfold fejerKer dirichletSum; fun_prop

private lemma fejerKer_neg (N : ℕ) (x : ℝ) : fejerKer N (-x) = fejerKer N x := by
  have hconj : dirichletSum N (-x) = star (dirichletSum N x) := by
    simp only [dirichletSum, map_sum, Complex.star_def, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      Complex.ofReal_neg]; ring
  rw [fejerKer, fejerKer, hconj, norm_star]

private def fejerCoeff (N : ℕ) (m : ℤ) : ℕ :=
  let S := Finset.range (N + 1)
  ((S ×ˢ S).filter fun q : ℕ × ℕ ↦ (q.1 : ℤ) - q.2 = m).card

private lemma fejerKer_eq_sum (N : ℕ) (x : ℝ) :
    (fejerKer N x : ℂ) = ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      (((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := by
  let S := Finset.range (N + 1); let I := Finset.Icc (-(N : ℤ)) N
  have hmaps : ∀ q ∈ S ×ˢ S, (q.1 : ℤ) - q.2 ∈ I := fun ⟨j, k⟩ hq ↦ by
    simp only [Finset.mem_product, S, Finset.mem_range] at hq
    rw [Finset.mem_Icc]; omega
  have hstar : star (dirichletSum N x) = ∑ k ∈ S,
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) := by
    simp only [dirichletSum, S, map_sum, Complex.star_def, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
  have hsq : (‖dirichletSum N x‖ : ℂ) ^ 2 = dirichletSum N x * star (dirichletSum N x) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      Complex.star_def, mul_comm]
  rw [fejerKer, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, hsq, hstar,
    dirichletSum]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ q ∈ S ×ˢ S, Complex.exp (2 * Real.pi * Complex.I * (((q.1 : ℤ) - q.2 : ℤ) : ℂ) *
          (x : ℂ)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    _ = ∑ m ∈ I, ∑ q ∈ S ×ˢ S with (q.1 : ℤ) - q.2 = m,
          Complex.exp (2 * Real.pi * Complex.I * (((q.1 : ℤ) - q.2 : ℤ) : ℂ) * (x : ℂ)) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ m ∈ I, (fejerCoeff N m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fejerCoeff, Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2],
        Finset.sum_const, nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun m _ ↦ by push_cast; ring_nf

private lemma fejerCoeff_zero (N : ℕ) : fejerCoeff N 0 = N + 1 := by
  let S := Finset.range (N + 1)
  have heq : (S ×ˢ S).filter (fun q : ℕ × ℕ ↦ (q.1 : ℤ) - q.2 = 0) = S.image fun j ↦ (j, j) := by
    ext ⟨j, k⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, S,
      Finset.mem_range]
    exact ⟨fun ⟨⟨hj, _⟩, hjk⟩ ↦ ⟨j, hj, Prod.ext rfl (by omega)⟩,
      fun ⟨i, hi, he⟩ ↦ by cases he; exact ⟨⟨hi, hi⟩, sub_self _⟩⟩
  rw [fejerCoeff, heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_range]

private lemma sum_fejerCoeff_eq (N : ℕ) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N, ((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ) = (N : ℝ) + 1 := by
  have h := congrArg Complex.re (fejerKer_eq_sum N 0)
  simp only [Complex.ofReal_re, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.re_sum] at h
  have hre : ∑ m ∈ Finset.Icc (-(N : ℤ)) N, ((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ) =
      fejerKer N 0 := by
    rw [h]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, fejerKer, dirichletSum]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  rw [show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hpos]

private lemma integral_fejerKer (N : ℕ) : ∫ x in (-1 / 2 : ℝ)..(1 / 2), fejerKer N x = 1 := by
  have hper : Function.Periodic (fejerKer N) 1 := fun x ↦ by
    rw [fejerKer, fejerKer, dirichletSum, dirichletSum]; congr 3
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsh := hper.intervalIntegral_add_eq (-1 / 2) 0
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at hsh
  have hint : (∫ x in (0 : ℝ)..1, (fejerKer N x : ℂ)) = 1 := by
    simp_rw [fejerKer_eq_sum]
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by rw [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (0 : ℤ) (fun m _ hm ↦ ?_) (fun h ↦ absurd h0 h)]
    · simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, one_smul, fejerCoeff_zero, Nat.cast_add,
        Nat.cast_one]
      have hpos : ((N : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (N : ℝ) + 1 ≠ 0)
      push_cast; field_simp [hpos]
    · rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (by
        simp [hm, Real.pi_ne_zero, Complex.I_ne_zero]), Complex.ofReal_one, Complex.ofReal_zero,
        mul_one, mul_zero, Complex.exp_zero,
        show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
          ring, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div, mul_zero]
  have hre := congrArg Complex.re hint
  have hcast : Complex.re (∫ x in (0 : ℝ)..1, (fejerKer N x : ℂ)) =
      ∫ x in (0 : ℝ)..1, fejerKer N x := by
    exact (Complex.reCLM.intervalIntegral_comp_comm ((Complex.ofRealCLM.continuous.comp
      (fejerKer_continuous N)).intervalIntegrable 0 1)).symm
  rw [hsh, ← hcast, hre, Complex.one_re]

private lemma fejerKer_le_of_ne {N : ℕ} {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1 / 2) :
    fejerKer N x ≤ (4 * ((N : ℝ) + 1) * x ^ 2)⁻¹ := by
  have hgeom : dirichletSum N x * (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1) =
      Complex.exp (2 * Real.pi * Complex.I * ((N + 1 : ℕ) : ℂ) * (x : ℂ)) - 1 := by
    simp only [dirichletSum]
    have hpow (k : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
        (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) ^ k := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]; rw [geom_sum_mul, ← Complex.exp_nat_mul]
  have hnum : ‖Complex.exp (2 * Real.pi * Complex.I * ((N + 1 : ℕ) : ℂ) * (x : ℂ)) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((N + 1 : ℕ) : ℂ) * (x : ℂ) =
      ((2 * Real.pi * ((N + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  have hden_id : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1 =
      2 * Complex.I * Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
        (Real.sin (Real.pi * x) : ℂ) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
        ((2 * (Real.pi * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.sin_two_mul,
      show Real.cos (2 * (Real.pi * x)) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 by
        rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hden_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
    rw [hden_id, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      show (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hjord : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
    have hsin := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |x|) (by nlinarith [Real.pi_pos])
    rw [show 2 / Real.pi * (Real.pi * |x|) = 2 * |x| by field_simp [Real.pi_ne_zero]] at hsin
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at hsin ⊢
      rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, (abs_le.mp hx1).2]))]
    · have hmx : -x ≤ 1 / 2 := by linarith [(abs_le.mp hx1).1]
      rw [abs_of_neg hx] at hsin ⊢
      rw [show Real.pi * x = -(Real.pi * (-x)) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hx.le)) (by nlinarith [Real.pi_pos]))]
      exact hsin
  have hden_ge : 4 * |x| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ := by
    rw [hden_norm]; linarith
  have hD_le : ‖dirichletSum N x‖ ≤ (2 * |x|)⁻¹ := by
    have hpos : 0 < ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ :=
      lt_of_lt_of_le (mul_pos (by norm_num) (abs_pos.mpr hx0)) hden_ge
    calc
      ‖dirichletSum N x‖ =
          ‖dirichletSum N x * (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1)‖ /
            ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ := by
          rw [norm_mul, mul_div_cancel_right₀ _ hpos.ne']
      _ ≤ 2 / (4 * |x|) := div_le_div₀ (by norm_num) (hgeom ▸ hnum)
        (mul_pos (by norm_num) (abs_pos.mpr hx0)) hden_ge
      _ = (2 * |x|)⁻¹ := by field_simp; ring
  rw [fejerKer]
  calc
    ((N : ℝ) + 1)⁻¹ * ‖dirichletSum N x‖ ^ 2 ≤ ((N : ℝ) + 1)⁻¹ * ((2 * |x|)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD_le 2) (by positivity)
    _ = (4 * ((N : ℝ) + 1) * x ^ 2)⁻¹ := by
      rw [inv_pow, mul_pow, sq_abs]; field_simp; ring

private lemma norm_cexp_I_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have h1 : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  have h2 : Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1 =
      2 * Complex.I * Complex.exp (((x - y) / 2 : ℝ) * Complex.I) *
        (Real.sin ((x - y) / 2) : ℂ) := by
    rw [show Complex.I * ((x - y : ℝ) : ℂ) = ((2 * ((x - y) / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.sin_two_mul,
      show Real.cos (2 * ((x - y) / 2)) = 1 - 2 * Real.sin ((x - y) / 2) ^ 2 by
        rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq ((x - y) / 2)]]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, norm_mul, mul_comm Complex.I (y : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul, h2,
    norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc 2 * |Real.sin ((x - y) / 2)| ≤ 2 * |(x - y) / 2| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num)
    _ = |x - y| := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring

/-- **Proposition 3.2 (`CCrystals.tex:798-823`)**: if a continuous `1`-periodic function `h` is
locally `C^α` (`α ∈ (0, 1]`) at a single point `a`, then `sup_m |∫_0^1 e^{it h(θ) - 2πimθ} dθ|`
cannot decay faster than `|t| ^ (-1 / α)`. -/
theorem lower_bound_of_local_holder {h : ℝ → ℝ} (hper : Function.Periodic h 1)
    (hcont : Continuous h) {a C α : ℝ} (hC : 0 ≤ C) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hloc : ∀ θ : ℝ, |h (a + θ) - h a| ≤ C * |θ| ^ α) :
    ∃ c₀ > 0, ∃ t₀ ≥ (1 : ℝ), ∀ t : ℝ, t₀ ≤ t →
      c₀ * |t| ^ (-(1 / α)) ≤ ⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1,
        Complex.exp (Complex.I * (t * h θ : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)))‖ := by
  have hα0 : 0 < α := hα.1; have hα1 : α ≤ 1 := hα.2
  have hcore : ∀ (ε t : ℝ), 0 < ε → ε ≤ 1 / 4 → 0 ≤ t → 1 - t * C * ε ^ α - 1 / 2 ≤
      (5 / (2 * ε)) * (⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * h θ : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)))‖) := by
    intro ε t hε0 hε1 ht0
    let N : ℕ := Nat.ceil (2 * ε⁻¹)
    have hN_lt : (N : ℝ) < 2 * ε⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hNε : 2 ≤ ((N + 1 : ℝ)) * ε := by
      calc
        (2 : ℝ) = (2 * ε⁻¹) * ε := by field_simp [hε0.ne']
        _ ≤ (N + 1) * ε := mul_le_mul_of_nonneg_right (by linarith [Nat.le_ceil (2 * ε⁻¹)]) hε0.le
    have hN_upper : (N : ℝ) + 1 ≤ 5 / (2 * ε) := by
      have h4 : 4 ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hε0).mpr (by linarith)
      have : (2 : ℝ) ≤ 1 / (2 * ε) := by rw [show 1 / (2 * ε) = ε⁻¹ / 2 by ring]; linarith
      linarith [show 5 / (2 * ε) = 2 * ε⁻¹ + 1 / (2 * ε) by ring]
    let J := fejerKer N
    have hJ_nn (x : ℝ) : 0 ≤ J x := mul_nonneg (by positivity) (sq_nonneg _)
    have hJ_cont : Continuous J := fejerKer_continuous N
    have hJ_int : ∫ x in (-1 / 2 : ℝ)..(1 / 2), J x = 1 := integral_fejerKer N
    have hJ_tail : ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Ioo (-ε) ε, J x ≤ 1 / 4 := by
      have hc_inv : ContinuousOn (fun x : ℝ ↦ (4 * ((N : ℝ) + 1) * x ^ 2)⁻¹)
          (Set.Icc ε (1 / 2)) := fun x hx ↦
        have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
        have hne : 4 * ((N : ℝ) + 1) * x ^ 2 ≠ 0 := ne_of_gt (by positivity)
        ((continuousAt_const.mul (continuousAt_id.pow 2)).inv₀ hne).continuousWithinAt
      have hpos_tail : ∫ x in ε..(1 / 2 : ℝ), J x ≤ (4 * ((N : ℝ) + 1) * ε)⁻¹ := by
        have hF : ∀ x ∈ Set.uIcc ε (1 / 2 : ℝ), HasDerivAt (fun y : ℝ ↦ -(4 * ((N : ℝ) + 1) * y)⁻¹)
            ((4 * ((N : ℝ) + 1) * x ^ 2)⁻¹) x := fun x hx ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hx
          have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
          have hd : HasDerivAt (fun y : ℝ ↦ 4 * ((N : ℝ) + 1) * y) (4 * ((N : ℝ) + 1)) x := by
            simpa using (hasDerivAt_id x).const_mul (4 * ((N : ℝ) + 1))
          convert (hd.inv (by positivity)).neg using 1; field_simp [hx0.ne']
        have h1 : ∫ x in ε..(1 / 2 : ℝ), J x ≤
            ∫ x in ε..(1 / 2 : ℝ), (4 * ((N : ℝ) + 1) * x ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith) (hJ_cont.intervalIntegrable _ _)
            (hc_inv.intervalIntegrable_of_Icc (by linarith)) fun x hx ↦
              fejerKer_le_of_ne (by linarith [hx.1]) (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
        have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (hc_inv.intervalIntegrable_of_Icc (by linarith))
        have h3 : (0 : ℝ) < (4 * ((N : ℝ) + 1) * (1 / 2 : ℝ))⁻¹ := by positivity
        linarith
      have hneg_tail : ∫ x in (-1 / 2 : ℝ)..(-ε), J x ≤ (4 * ((N : ℝ) + 1) * ε)⁻¹ := by
        have hcomp := intervalIntegral.integral_comp_neg (f := J) (a := ε) (b := 1 / 2)
        simp only [J, fejerKer_neg] at hcomp
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, ← hcomp]; exact hpos_tail
      have hsplit_set : Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Ioo (-ε) ε =
          Set.Icc (-1 / 2 : ℝ) (-ε) ∪ Set.Icc ε (1 / 2 : ℝ) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_union, not_and, not_lt]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_cases hx : x ≤ -ε
          · exact Or.inl ⟨h1, hx⟩
          · exact Or.inr ⟨h3 (by linarith), h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩
      have hdisj : Disjoint (Set.Icc (-1 / 2 : ℝ) (-ε)) (Set.Icc ε (1 / 2)) := by
        rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩; linarith [h1.2, h2.1]
      rw [hsplit_set, setIntegral_union hdisj
        measurableSet_Icc hJ_cont.integrableOn_Icc hJ_cont.integrableOn_Icc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      calc
        _ ≤ (4 * ((N : ℝ) + 1) * ε)⁻¹ + (4 * ((N : ℝ) + 1) * ε)⁻¹ := add_le_add hneg_tail hpos_tail
        _ = (2 * (((N : ℝ) + 1) * ε))⁻¹ := by field_simp; ring
        _ ≤ (2 * 2)⁻¹ := by gcongr
        _ = 1 / 4 := by norm_num
    let S : ℝ := ⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * h θ : ℂ)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)))‖
    have hS_bdd : BddAbove (Set.range fun m : ℤ ↦ ‖∫ θ in (0 : ℝ)..1,
        Complex.exp (Complex.I * (t * h θ : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)))‖) := by
      refine ⟨1, ?_⟩; rintro _ ⟨m, rfl⟩
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (1 : ℝ)) fun θ _ ↦ ?_).trans_eq (by simp)
      rw [norm_mul, show Complex.I * ((t : ℂ) * (h θ : ℂ)) = ((t * h θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul,
        show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ)) =
          ((-(2 * Real.pi * (m : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hS_nn : 0 ≤ S := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have hupper : ‖∫ x in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I * (t * h (a + x) : ℂ)) * (J x : ℂ)‖ ≤ (5 / (2 * ε)) * S := by
      let I := Finset.Icc (-(N : ℤ)) N
      have hcongr : ∫ x in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (Complex.I * (t * h (a + x) : ℂ)) * (J x : ℂ) =
          ∫ θ in (a - 1 / 2)..(a + 1 / 2),
            Complex.exp (Complex.I * (t * h θ : ℂ)) * (J (θ - a) : ℂ) := by
        have hc := intervalIntegral.integral_comp_add_left
          (f := fun θ ↦ Complex.exp (Complex.I * (t * h θ : ℂ)) * (J (θ - a) : ℂ)) a
          (a := -1 / 2) (b := 1 / 2)
        rw [show a + (-1 / 2 : ℝ) = a - 1 / 2 by ring,
          show a + (1 / 2 : ℝ) = a + 1 / 2 by ring] at hc
        refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans hc
        simp only [add_sub_cancel_left]
      have hJ_sum (θ : ℝ) : (J (θ - a) : ℂ) = ∑ m ∈ I,
          ((((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (a : ℂ)))) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) := by
        rw [show (J (θ - a) : ℂ) = (fejerKer N (θ - a) : ℂ) from rfl, fejerKer_eq_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have he : -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ)) +
            2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ) =
            2 * Real.pi * Complex.I * (m : ℂ) * ((θ - a : ℝ) : ℂ) := by push_cast; ring
        rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add, he]
      rw [hcongr]; simp_rw [hJ_sum, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum fun m _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      have hterm (m : ℤ) : ‖∫ θ in (a - 1 / 2)..(a + 1 / 2),
          Complex.exp (Complex.I * (t * h θ : ℂ)) *
          ((((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (a : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)))‖ ≤
          (((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ)) * S := by
        have hfac : (∫ θ in (a - 1 / 2)..(a + 1 / 2),
            Complex.exp (Complex.I * (t * h θ : ℂ)) *
            ((((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (a : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)))) =
            ((((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (a : ℂ)))) *
              ∫ θ in (a - 1 / 2)..(a + 1 / 2), Complex.exp (Complex.I * (t * h θ : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ))) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          simp only [Int.cast_neg]; ring
        have hper_int : Function.Periodic (fun θ : ℝ ↦
            Complex.exp (Complex.I * (t * h θ : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)))) 1 := fun θ ↦ by
          dsimp only
          rw [hper θ, show -(2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * ((θ + 1 : ℝ) : ℂ)) =
            -(2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) +
            (-(-m : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hsh := hper_int.intervalIntegral_add_eq (a - 1 / 2) 0
        rw [show a - 1 / 2 + 1 = a + 1 / 2 by ring, zero_add] at hsh
        rw [hfac, hsh, norm_mul, norm_mul,
          show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (a : ℂ)) =
            ((-(2 * Real.pi * (m : ℝ) * a) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (le_ciSup hS_bdd (-m)) (by positivity)
      calc
        _ ≤ ∑ m ∈ I, ‖∫ θ in (a - 1 / 2)..(a + 1 / 2), _‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ I, (((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ)) * S :=
          Finset.sum_le_sum fun m _ ↦ hterm m
        _ = (∑ m ∈ I, ((N + 1 : ℝ))⁻¹ * (fejerCoeff N m : ℝ)) * S := by rw [← Finset.sum_mul]
        _ = ((N : ℝ) + 1) * S := by rw [sum_fejerCoeff_eq N]
        _ ≤ (5 / (2 * ε)) * S := by gcongr
    have hlower : 1 - t * C * ε ^ α - 1 / 2 ≤
        ‖∫ x in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (Complex.I * (t * h (a + x) : ℂ)) * (J x : ℂ)‖ := by
      have hdiff : ‖(∫ x in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (Complex.I * (t * h (a + x) : ℂ)) * (J x : ℂ)) -
          Complex.exp (Complex.I * (t * h a : ℂ))‖ ≤ t * C * ε ^ α + 1 / 2 := by
        have heq1 : Complex.exp (Complex.I * (t * h a : ℂ)) =
            ∫ x in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (Complex.I * (t * h a : ℂ)) * (J x : ℂ) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hJ_int,
            Complex.ofReal_one, mul_one]
        rw [heq1, ← intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by have := hJ_cont; fun_prop) _ _)
          (Continuous.intervalIntegrable (by have := hJ_cont; fun_prop) _ _)]
        let g : ℝ → ℝ := fun x ↦ ‖Complex.exp (Complex.I * (t * h (a + x) : ℂ)) -
            Complex.exp (Complex.I * (t * h a : ℂ))‖ * J x
        have hg_cont : Continuous g := by have := hJ_cont; fun_prop
        have hbd (x : ℝ) : ‖Complex.exp (Complex.I * (t * h (a + x) : ℂ)) * (J x : ℂ) -
            Complex.exp (Complex.I * (t * h a : ℂ)) * (J x : ℂ)‖ = g x := by
          rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hJ_nn x)]
        have hint_norm := intervalIntegral.norm_integral_le_integral_norm
          (f := fun x ↦ Complex.exp (Complex.I * (t * h (a + x) : ℂ)) * (J x : ℂ) -
            Complex.exp (Complex.I * (t * h a : ℂ)) * (J x : ℂ))
          (μ := volume) (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
        simp_rw [hbd] at hint_norm
        have hrh : (∫ x in (-1 / 2 : ℝ)..(1 / 2), g x) =
            ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), g x := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
            integral_Icc_eq_integral_Ioc]
        rw [hrh] at hint_norm
        let A₁ := Set.Ioo (-ε) ε; let A₂ := Set.Icc (-1 / 2 : ℝ) (1 / 2) \ A₁
        have hsub_cc : A₁ ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun x hx ↦
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hg_A1 : IntegrableOn g A₁ := hg_cont.integrableOn_Icc.mono_set hsub_cc
        have hsplit : ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), g x =
            (∫ x in A₁, g x) + ∫ x in A₂, g x := by
          rw [← setIntegral_union disjoint_sdiff_self_right
            (measurableSet_Icc.diff measurableSet_Ioo)
            hg_A1 (hg_cont.integrableOn_Icc.mono_set Set.sdiff_subset)]
          rw [Set.union_sdiff_cancel hsub_cc]
        have h1 : ∫ x in A₁, g x ≤ t * C * ε ^ α := by
          calc
            ∫ x in A₁, g x ≤ ∫ x in A₁, (t * C * ε ^ α) * J x := by
              refine setIntegral_mono_on hg_A1
                ((continuous_const.mul hJ_cont).integrableOn_Icc.mono_set hsub_cc)
                measurableSet_Ioo fun x hx ↦ ?_
              refine mul_le_mul_of_nonneg_right ?_ (hJ_nn x)
              rw [show Complex.I * ((t : ℂ) * (h (a + x) : ℂ)) =
                  Complex.I * ((t * h (a + x) : ℝ) : ℂ) by push_cast; ring,
                show Complex.I * ((t : ℂ) * (h a : ℂ)) =
                  Complex.I * ((t * h a : ℝ) : ℂ) by push_cast; ring]
              calc
                ‖Complex.exp (Complex.I * ((t * h (a + x) : ℝ) : ℂ)) -
                    Complex.exp (Complex.I * ((t * h a : ℝ) : ℂ))‖
                    ≤ |t * h (a + x) - t * h a| := norm_cexp_I_sub_le (t * h (a + x)) (t * h a)
                _ = t * |h (a + x) - h a| := by rw [← mul_sub, abs_mul, abs_of_nonneg ht0]
                _ ≤ t * (C * |x| ^ α) := mul_le_mul_of_nonneg_left (hloc x) ht0
                _ ≤ t * (C * ε ^ α) := by gcongr; exact (abs_lt.mpr hx).le
                _ = t * C * ε ^ α := by ring
            _ ≤ ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (t * C * ε ^ α) * J x :=
              setIntegral_mono_set ((continuous_const.mul hJ_cont).integrableOn_Icc)
                (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (hJ_nn x))
                (Filter.Eventually.of_forall hsub_cc)
            _ = t * C * ε ^ α := by
              rw [MeasureTheory.integral_const_mul, integral_Icc_eq_integral_Ioc,
                ← intervalIntegral.integral_of_le (by norm_num), hJ_int, mul_one]
        have h2 : ∫ x in A₂, g x ≤ 1 / 2 := by
          calc
            ∫ x in A₂, g x ≤ ∫ x in A₂, 2 * J x := by
              refine setIntegral_mono_on (hg_cont.integrableOn_Icc.mono_set Set.sdiff_subset)
                ((continuous_const.mul hJ_cont).integrableOn_Icc.mono_set Set.sdiff_subset)
                (measurableSet_Icc.diff measurableSet_Ioo) fun x _ ↦ ?_
              refine mul_le_mul_of_nonneg_right ?_ (hJ_nn x)
              calc
                ‖Complex.exp (Complex.I * (t * h (a + x) : ℂ)) -
                    Complex.exp (Complex.I * (t * h a : ℂ))‖
                    ≤ ‖Complex.exp (Complex.I * (t * h (a + x) : ℂ))‖ +
                        ‖Complex.exp (Complex.I * (t * h a : ℂ))‖ := norm_sub_le _ _
                _ = 2 := by
                  rw [show Complex.I * ((t : ℂ) * (h (a + x) : ℂ)) =
                      ((t * h (a + x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                    show Complex.I * ((t : ℂ) * (h a : ℂ)) =
                      ((t * h a : ℝ) : ℂ) * Complex.I by push_cast; ring,
                    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
            _ = 2 * ∫ x in A₂, J x := MeasureTheory.integral_const_mul _ _
            _ ≤ 2 * (1 / 4) := by gcongr
            _ = 1 / 2 := by norm_num
        linarith [hint_norm, hsplit, h1, h2]
      have hnorm1 : ‖Complex.exp (Complex.I * (t * h a : ℂ))‖ = 1 := by
        rw [show Complex.I * ((t : ℂ) * (h a : ℂ)) = ((t * h a : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hrev := norm_sub_norm_le (Complex.exp (Complex.I * (t * h a : ℂ)))
        (∫ x in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (Complex.I * (t * h (a + x) : ℂ)) * (J x : ℂ))
      rw [hnorm1, norm_sub_rev] at hrev; linarith
    linarith [hlower, hupper]
  by_cases hC0 : C = 0
  · refine ⟨1 / 20, by norm_num, 1, le_rfl, fun t ht ↦ ?_⟩
    have hc := hcore (1 / 4) t (by norm_num) le_rfl (by linarith)
    rw [hC0, mul_zero, zero_mul, sub_zero] at hc
    have hpow : |t| ^ (-(1 / α)) ≤ 1 := by
      rw [abs_of_pos (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr (by positivity))
    linarith
  · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    refine ⟨1 / (10 * (4 * C) ^ (1 / α)), by positivity, max 1 (1 / C), le_max_left _ _,
        fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_left 1 (1 / C)).trans ht
    have htC : 1 / C ≤ t := (le_max_right 1 (1 / C)).trans ht
    have h4Ct : 4 ≤ 4 * C * t := by
      have : 1 ≤ C * t := (div_le_iff₀ hCp).mp htC |>.trans_eq (by rw [mul_comm])
      linarith
    have h4α_le : (4 : ℝ) ^ α ≤ 4 * C * t :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα1).trans_eq
        (Real.rpow_one 4) |>.trans h4Ct
    let ε : ℝ := (4 * C * t) ^ (-(1 / α))
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 / 4 := by
      have h1 : (4 : ℝ) ≤ (4 * C * t) ^ (1 / α) := by
        calc
          (4 : ℝ) = ((4 : ℝ) ^ α) ^ (1 / α) := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hα0.ne', Real.rpow_one]
          _ ≤ (4 * C * t) ^ (1 / α) := Real.rpow_le_rpow (by positivity) h4α_le (by positivity)
      rw [show ε = ((4 * C * t) ^ (1 / α))⁻¹ from Real.rpow_neg (by positivity) (1 / α),
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h1
    have hc := hcore ε t hε0 hε1 (by linarith)
    have htc : t * C * ε ^ α = 1 / 4 := by
      have heps : ε ^ α = (4 * C * t)⁻¹ := by
        dsimp [ε]; rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hα0.ne',
          Real.rpow_neg_one]
      rw [heps]; field_simp [hCp.ne', (by linarith : t ≠ 0)]
    have heps_inv : ε⁻¹ = (4 * C) ^ (1 / α) * |t| ^ (1 / α) := by
      rw [abs_of_pos (by linarith), show ε⁻¹ = (4 * C * t) ^ (1 / α) by
        rw [show ε = ((4 * C * t) ^ (1 / α))⁻¹ from Real.rpow_neg (by positivity) (1 / α), inv_inv]]
      exact Real.mul_rpow (by positivity) (by linarith)
    rw [htc] at hc
    rw [show 5 / (2 * ε) = (5 / 2) * ε⁻¹ by ring, heps_inv] at hc
    rw [Real.rpow_neg (abs_nonneg t)]
    have h1 : (0 : ℝ) < (4 * C) ^ (1 / α) := by positivity
    have h2 : (0 : ℝ) < |t| ^ (1 / α) := by positivity
    calc
      1 / (10 * (4 * C) ^ (1 / α)) * (|t| ^ (1 / α))⁻¹
          = (1 / 4 : ℝ) / ((5 / 2) * ((4 * C) ^ (1 / α) * |t| ^ (1 / α))) := by
            field_simp [h1.ne', h2.ne']; ring
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith [hc]

/-- Crystal specialization of Proposition 3.2: if `floquetFun W` is locally `C^α` at some point
`a`, then `‖expOpL1ToLinfty W t‖ ≥ c₀ |t| ^ (-1 / α)` for `|t| ≥ t₀`. -/
theorem dispersive_lower_bound_of_local_holder (W : CrystalWeights) {a C α : ℝ} (hC : 0 ≤ C)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hloc : ∀ θ : ℝ, |floquetFun W (a + θ) - floquetFun W a| ≤ C * |θ| ^ α) :
    ∃ c₀ > 0, ∃ t₀ ≥ (1 : ℝ), ∀ t : ℝ, t₀ ≤ |t| →
      c₀ * |t| ^ (-(1 / α)) ≤ ‖expOpL1ToLinfty W t‖ := by
  obtain ⟨c₀, hc₀, t₀, ht₀, hbd⟩ := lower_bound_of_local_holder
    (floquetFun_periodic W) (floquetFun_continuous W) hC hα hloc
  refine ⟨c₀, hc₀, t₀, ht₀, fun t ht ↦ ?_⟩
  have hsymm (s : ℝ) :
      (⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (s * floquetFun W θ : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)))‖) =
      ‖expOpL1ToLinfty W s‖ := by
    rw [opNorm_expOpL1ToLinfty_eq_iSup_pos]
    refine Equiv.iSup_congr (Equiv.neg ℤ) fun m ↦ ?_
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg]; ring_nf
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    simpa only [abs_of_nonneg ht0, hsymm t] using hbd t ht
  · rw [abs_of_neg ht0] at ht
    rw [← opNorm_expOpL1ToLinfty_neg W t, ← abs_neg t]
    simpa only [← hsymm (-t)] using hbd (-t) ht

end Papers.arxiv_2608_27326
