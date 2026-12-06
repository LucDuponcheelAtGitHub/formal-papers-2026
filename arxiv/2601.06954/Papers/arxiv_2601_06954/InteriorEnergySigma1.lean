module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Boche, Volker Pohl, H. Vincent Poor,
   "Arithmetic Complexity of Solutions of the Dirichlet Problem", arXiv:2601.06954,
   https://arxiv.org/abs/2601.06954, DOI: https://doi.org/10.1016/j.acha.2026.101939. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06954.DiskComputability

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Left-Computability (`Σ₁`) of the Interior Dirichlet Energy on `C_c(𝔻̄) ∩ C¹(𝔻)`

Proves via uniform dyadic polygonal and Riemann lower approximations of the radial polar-Fourier
modes that every `g ∈ C_c(𝔻̄) ∩ C¹(𝔻)` with finite interior Dirichlet energy `E(g) < ∞` satisfies
`(E(g)).toReal ∈ Σ₁`, supporting Theorem 6 of `arXiv:2601.06954`.
-/

public section

open MeasureTheory Metric _root_.AddCircle
open PaperLib
open PaperLib.AddCircle
open PaperLib.Complex
open PaperLib.ComputableAnalysis
open PaperLib.ComputableAnalysis.ZhengWeihrauch
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2601_06954

local instance instFactTwoPiPosPaperInt : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Left-Computability (`Σ₁`) of the Interior Dirichlet Energy on `C_c(𝔻̄) ∩ C¹(𝔻)` -/

/-- Exact 1D discrete variational lower bound: for any `C¹` function `A : ℝ → ℝ` on `[a, b]`
(`0 < a < b`), any `m : ℕ`, and any partition depth `q : ℕ`, setting `h = (b - a) / 2 ^ q`,
`t j = a + j * h`, and `η = (m + 1) * h / a`, the discrete functional `discreteModeApprox` lies in
`[0, ∫_a^b r (A'(r)² + ((m+1)/r)² A(r)²) dr]` and converges to that integral as `q → ∞`. -/
private def discreteModeApprox (A : ℝ → ℝ) (a b : ℝ) (m q : ℕ) : ℝ :=
  let h := (b - a) / (2 : ℝ) ^ q
  let η := ((m + 1 : ℕ) : ℝ) * h / a
  let t := fun j : ℕ ↦ a + (j : ℝ) * h
  (1 / (1 + η)) * (∑ j ∈ Finset.range (2 ^ q), t j * (A (t (j + 1)) - A (t j)) ^ 2 / h) +
    (h / (1 + η) ^ 2) *
      (∑ j ∈ Finset.range (2 ^ q), (((m + 1 : ℕ) : ℝ) ^ 2 / t (j + 1)) * A (t j) ^ 2)

private def discreteZeroApprox (A : ℝ → ℝ) (a b : ℝ) (q : ℕ) : ℝ :=
  let h := (b - a) / (2 : ℝ) ^ q
  let t := fun j : ℕ ↦ a + (j : ℝ) * h
  ∑ j ∈ Finset.range (2 ^ q), t j * (A (t (j + 1)) - A (t j)) ^ 2 / h

private lemma sq_sub_le_mul_integral_sq {A A' : ℝ → ℝ} {u w : ℝ} (huw : u < w)
    (hA' : ContinuousOn A' (Set.Icc u w))
    (hd : ∀ r ∈ Set.Icc u w, HasDerivAt A (A' r) r) :
    (A w - A u) ^ 2 ≤ (w - u) * ∫ r in u..w, A' r ^ 2 := by
  have hδ : 0 < w - u := sub_pos.mpr huw
  set μ := (A w - A u) / (w - u)
  have hi_A' : IntervalIntegrable A' volume u w :=
    (hA'.mono (by rw [Set.uIcc_of_le huw.le])).intervalIntegrable
  have hi_sq : IntervalIntegrable (fun r ↦ A' r ^ 2) volume u w :=
    ((hA'.pow 2).mono (by rw [Set.uIcc_of_le huw.le])).intervalIntegrable
  have hftc : ∫ r in u..w, A' r = A w - A u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hd r (by rwa [Set.uIcc_of_le huw.le] at hr)) hi_A'
  have hnn : 0 ≤ ∫ r in u..w, (A' r - μ) ^ 2 :=
    intervalIntegral.integral_nonneg huw.le fun r _ ↦ sq_nonneg _
  have hexp : (∫ r in u..w, (A' r - μ) ^ 2) =
      (∫ r in u..w, A' r ^ 2) - (A w - A u) ^ 2 / (w - u) := by
    have hrew : (fun r ↦ (A' r - μ) ^ 2) = fun r ↦ A' r ^ 2 - 2 * μ * A' r + μ ^ 2 := by
      ext r; ring
    rw [hrew,
      intervalIntegral.integral_add (hi_sq.sub (hi_A'.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi_sq (hi_A'.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hftc]
    dsimp [μ]; field_simp; ring
  rw [hexp] at hnn
  have := (div_le_iff₀ hδ).mp
    (show (A w - A u) ^ 2 / (w - u) ≤ ∫ r in u..w, A' r ^ 2 by linarith)
  linarith

private lemma discreteZeroApprox_le_and_tendsto {A A' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hA' : ContinuousOn A' (Set.Icc a b))
    (hd : ∀ r ∈ Set.Icc a b, HasDerivAt A (A' r) r) :
    (∀ q, 0 ≤ discreteZeroApprox A a b q ∧
        discreteZeroApprox A a b q ≤ ∫ r in a..b, r * A' r ^ 2) ∧
      Filter.Tendsto (discreteZeroApprox A a b) Filter.atTop
        (nhds (∫ r in a..b, r * A' r ^ 2)) := by
  have hA : ContinuousOn A (Set.Icc a b) := fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt
  have hsub_node : ∀ q (j : ℕ), j ≤ 2 ^ q →
      a + (j : ℝ) * ((b - a) / (2 : ℝ) ^ q) ∈ Set.Icc a b := by
    intro q j hj
    have hh : 0 < (b - a) / (2 : ℝ) ^ q := div_pos (sub_pos.mpr hab) (by positivity)
    have hnn : 0 ≤ (j : ℝ) * ((b - a) / (2 : ℝ) ^ q) := mul_nonneg (Nat.cast_nonneg j) hh.le
    refine ⟨by linarith, ?_⟩
    have : (j : ℝ) * ((b - a) / (2 : ℝ) ^ q) ≤ b - a := by
      have hjle : (j : ℝ) ≤ (2 : ℝ) ^ q := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hj
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hjle (sub_pos.mpr hab).le).trans_eq (mul_comm _ _)
    linarith
  have hf_cont : ContinuousOn (fun r ↦ r * A' r ^ 2) (Set.Icc a b) :=
    continuousOn_id.mul (hA'.pow 2)
  have hsplit_int : ∀ q, (∫ r in a..b, r * A' r ^ 2) =
      ∑ j ∈ Finset.range (2 ^ q),
        ∫ r in (a + (j : ℝ) * ((b - a) / (2 : ℝ) ^ q))..
          (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / (2 : ℝ) ^ q)), r * A' r ^ 2 := fun q ↦ by
    let t : ℕ → ℝ := fun j ↦ a + (j : ℝ) * ((b - a) / (2 : ℝ) ^ q)
    have ht0 : t 0 = a := by simp [t]
    have htN : t (2 ^ q) = b := by dsimp [t]; push_cast; field_simp; ring
    conv_lhs => rw [← ht0, ← htN]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_).symm
    have htle : t j ≤ t (j + 1) := by
      dsimp [t]; push_cast; linarith [show 0 < (b - a) / (2 : ℝ) ^ q by
        exact div_pos (sub_pos.mpr hab) (by positivity)]
    refine (hf_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le htle]
    exact Set.Icc_subset_Icc (hsub_node q j hj.le).1 (hsub_node q (j + 1) (Nat.succ_le_of_lt hj)).2
  have hle : ∀ q, 0 ≤ discreteZeroApprox A a b q ∧
      discreteZeroApprox A a b q ≤ ∫ r in a..b, r * A' r ^ 2 := fun q ↦ by
    set h := (b - a) / (2 : ℝ) ^ q
    have hh : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
    let t : ℕ → ℝ := fun j ↦ a + (j : ℝ) * h
    refine ⟨Finset.sum_nonneg fun j hj ↦ by
      have ht := (hsub_node q j (Finset.mem_range.mp hj).le).1
      exact div_nonneg (mul_nonneg (ha.le.trans ht) (sq_nonneg _)) hh.le, ?_⟩
    rw [hsplit_int q]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : j < 2 ^ q := Finset.mem_range.mp hj
    have hdiff : t (j + 1) - t j = h := by dsimp [t]; push_cast; ring
    have hlt : t j < t (j + 1) := by linarith
    have hI : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hsub_node q j hj'.le).1 (hsub_node q (j + 1) (Nat.succ_le_of_lt hj')).2
    have htj_pos : 0 < t j := ha.trans_le (hsub_node q j hj'.le).1
    have hcs := sq_sub_le_mul_integral_sq hlt (hA'.mono hI) fun r hr ↦ hd r (hI hr)
    rw [hdiff] at hcs
    have hdiv : (A (t (j + 1)) - A (t j)) ^ 2 / h ≤ ∫ r in t j..t (j + 1), A' r ^ 2 :=
      (div_le_iff₀ hh).mpr (by linarith)
    calc t j * (A (t (j + 1)) - A (t j)) ^ 2 / h
        = t j * ((A (t (j + 1)) - A (t j)) ^ 2 / h) := by ring
      _ ≤ t j * ∫ r in t j..t (j + 1), A' r ^ 2 := mul_le_mul_of_nonneg_left hdiv htj_pos.le
      _ = ∫ r in t j..t (j + 1), t j * A' r ^ 2 := (intervalIntegral.integral_const_mul ..).symm
      _ ≤ ∫ r in t j..t (j + 1), r * A' r ^ 2 :=
          intervalIntegral.integral_mono_on hlt.le
            (((hA'.pow 2).const_mul _).mono (by rwa [Set.uIcc_of_le hlt.le])).intervalIntegrable
            (hf_cont.mono (by rwa [Set.uIcc_of_le hlt.le])).intervalIntegrable
            fun r hr ↦ mul_le_mul_of_nonneg_right hr.1 (sq_nonneg _)
  refine ⟨hle, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨r₀, _, hr₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hA'.norm
  set M := ‖A' r₀‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM_bd : ∀ r ∈ Set.Icc a b, |A' r| ≤ M := fun r hr ↦ by
    have h1 : ‖A' r‖ ≤ ‖A' r₀‖ := hr₀ hr
    have h2 : |A' r| ≤ |A' r₀| := by simpa [Real.norm_eq_abs] using h1
    have h3 : M = |A' r₀| + 1 := by simp [M, Real.norm_eq_abs]
    linarith
  have hb_pos : 0 < b := ha.trans hab
  set η₁ := ε / (4 * (b - a) * b * M)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hA'
  obtain ⟨δ, hδ, hA'_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η₁ (by
    dsimp [η₁]; have := sub_pos.mpr hab; positivity)
  set δ' := min δ (ε / (2 * (b - a) * M ^ 2))
  have hδ' : 0 < δ' := lt_min hδ (by have := sub_pos.mpr hab; positivity)
  obtain ⟨Q, hQ⟩ := exists_nat_gt ((b - a) / δ')
  refine ⟨Q, fun q hq ↦ ?_⟩
  set h := (b - a) / (2 : ℝ) ^ q
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hh_lt : h < δ' := by
    dsimp [h]; rw [div_lt_comm₀ (by positivity) hδ']
    exact hQ.trans (by
      exact_mod_cast lt_of_le_of_lt hq Nat.lt_two_pow_self)
  let t : ℕ → ℝ := fun j ↦ a + (j : ℝ) * h
  rw [Real.dist_eq, abs_sub_comm, hsplit_int q, discreteZeroApprox, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (2 ^ q),
      |(∫ r in t j..t (j + 1), r * A' r ^ 2) - t j * (A (t (j + 1)) - A (t j)) ^ 2 / h| ≤
        h * (h * M ^ 2 + 2 * b * M * η₁) := fun j hj ↦ by
    have hj' : j < 2 ^ q := Finset.mem_range.mp hj
    have hlen : t (j + 1) - t j = h := by dsimp [t]; push_cast; ring
    have hlt : t j < t (j + 1) := by linarith
    have hI : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hsub_node q j hj'.le).1 (hsub_node q (j + 1) (Nat.succ_le_of_lt hj')).2
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope A A' hlt (hA.mono hI)
      fun r hr ↦ hd r (hI (Set.Ioo_subset_Icc_self hr))
    rw [hlen] at hmvt
    have hsq_eq : t j * (A (t (j + 1)) - A (t j)) ^ 2 / h =
        ∫ _r in t j..t (j + 1), t j * A' ξ ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      have hsub_eq : A (t (j + 1)) - A (t j) = h * A' ξ := by
        have := (eq_div_iff hh_pos.ne').mp hmvt; linarith
      rw [hsub_eq]; field_simp
    rw [hsq_eq, ← intervalIntegral.integral_sub
      (hf_cont.mono (by rwa [Set.uIcc_of_le hlt.le])).intervalIntegrable intervalIntegrable_const]
    have hc_int : (∫ _r : ℝ in t j..t (j + 1), h * M ^ 2 + 2 * b * M * η₁) =
        h * (h * M ^ 2 + 2 * b * M * η₁) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    refine (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans
      ((intervalIntegral.integral_mono_on hlt.le
        ((hf_cont.sub continuousOn_const).abs.mono
          (by rwa [Set.uIcc_of_le hlt.le])).intervalIntegrable
        intervalIntegrable_const fun r hr ↦ ?_).trans_eq hc_int)
    have hr_ab := hI hr
    have hξ_ab := hI (Set.Ioo_subset_Icc_self hξ)
    have hdist : dist r ξ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hd1 : δ' ≤ δ := min_le_left _ _
      exact ⟨by linarith [hr.1, hξ.2, hlen, hh_lt, hd1],
        by linarith [hr.2, hξ.1, hlen, hh_lt, hd1]⟩
    have hdiff_A' : |A' r - A' ξ| ≤ η₁ := by
      have hlt' : dist (A' r) (A' ξ) < η₁ := hA'_uc r hr_ab ξ hξ_ab hdist
      rw [Real.dist_eq] at hlt'; exact hlt'.le
    change |r * A' r ^ 2 - t j * A' ξ ^ 2| ≤ h * M ^ 2 + 2 * b * M * η₁
    rw [show r * A' r ^ 2 - t j * A' ξ ^ 2 =
      (r - t j) * A' r ^ 2 + t j * ((A' r + A' ξ) * (A' r - A' ξ)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (by linarith [hr.2, hlen])
        (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM_bd r hr_ab) 2)
        (sq_nonneg _) hh_pos.le
    · rw [abs_mul, abs_mul, abs_of_nonneg (ha.le.trans (hI ⟨le_rfl, hlt.le⟩).1)]
      have hsum_2M : |A' r + A' ξ| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [hM_bd r hr_ab, hM_bd ξ hξ_ab])
      calc t j * (|A' r + A' ξ| * |A' r - A' ξ|)
          ≤ b * ((2 * M) * η₁) :=
            mul_le_mul (hI ⟨le_rfl, hlt.le⟩).2
              (mul_le_mul hsum_2M hdiff_A' (abs_nonneg _) (by positivity))
              (by positivity) hb_pos.le
        _ = 2 * b * M * η₁ := by ring
  have htot := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  have h2qh : ((2 ^ q : ℕ) : ℝ) * h = b - a := by dsimp [h]; push_cast; field_simp
  have h1 : (b - a) * (h * M ^ 2) < ε / 2 := by
    have : h < ε / (2 * (b - a) * M ^ 2) := hh_lt.trans_le (min_le_right _ _)
    have hpos_d : 0 < 2 * (b - a) * M ^ 2 := by have := sub_pos.mpr hab; positivity
    have := (lt_div_iff₀ hpos_d).mp this
    nlinarith
  have h2 : (b - a) * (2 * b * M * η₁) = ε / 2 := by
    dsimp [η₁]
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hb0 : b ≠ 0 := hb_pos.ne'
    have hM0 : M ≠ 0 := hM_pos.ne'
    field_simp; ring
  calc |∑ j ∈ Finset.range (2 ^ q), _|
      ≤ (b - a) * (h * M ^ 2 + 2 * b * M * η₁) := htot.trans_eq (by rw [← mul_assoc, h2qh])
    _ < ε := by linarith

private lemma discreteModeApprox_le_and_tendsto {A A' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hA' : ContinuousOn A' (Set.Icc a b))
    (hd : ∀ r ∈ Set.Icc a b, HasDerivAt A (A' r) r) (m : ℕ) :
    (∀ q, 0 ≤ discreteModeApprox A a b m q ∧
        discreteModeApprox A a b m q ≤
          ∫ r in a..b, r * (A' r ^ 2 + (((m + 1 : ℕ) : ℝ) / r) ^ 2 * A r ^ 2)) ∧
      Filter.Tendsto (discreteModeApprox A a b m) Filter.atTop
        (nhds (∫ r in a..b, r * (A' r ^ 2 + (((m + 1 : ℕ) : ℝ) / r) ^ 2 * A r ^ 2))) := by
  have hA : ContinuousOn A (Set.Icc a b) := fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt
  obtain ⟨hD_bd, hD_lim⟩ := discreteZeroApprox_le_and_tendsto ha hab hA' hd
  set c : ℝ := ((m + 1 : ℕ) : ℝ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let tang : ℝ → ℝ := fun r ↦ (c ^ 2 / r) * A r ^ 2
  have htang_cont : ContinuousOn tang (Set.Icc a b) :=
    (continuousOn_const.div continuousOn_id
      fun r (hr : r ∈ Set.Icc a b) ↦ (ha.trans_le hr.1).ne').mul (hA.pow 2)
  have hf1_cont : ContinuousOn (fun r ↦ r * A' r ^ 2) (Set.Icc a b) :=
    continuousOn_id.mul (hA'.pow 2)
  have hint_split : (∫ r in a..b, r * (A' r ^ 2 + (c / r) ^ 2 * A r ^ 2)) =
      (∫ r in a..b, r * A' r ^ 2) + (∫ r in a..b, tang r) := by
    have hcongr : ∫ r in a..b, r * (A' r ^ 2 + (c / r) ^ 2 * A r ^ 2) =
        ∫ r in a..b, (r * A' r ^ 2 + tang r) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le hab.le] at hr
        have hr0 : r ≠ 0 := (ha.trans_le hr.1).ne'
        dsimp [tang]; field_simp
    rw [hcongr, intervalIntegral.integral_add
      (hf1_cont.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
      (htang_cont.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable]
  let hOf : ℕ → ℝ := fun q ↦ (b - a) / (2 : ℝ) ^ q
  let ηOf : ℕ → ℝ := fun q ↦ c * hOf q / a
  let R : ℕ → ℝ := fun q ↦ hOf q * ∑ j ∈ Finset.range (2 ^ q),
    (c ^ 2 / (a + ((j + 1 : ℕ) : ℝ) * hOf q)) * A (a + (j : ℝ) * hOf q) ^ 2
  have hsub_node : ∀ q (j : ℕ), j ≤ 2 ^ q → a + (j : ℝ) * hOf q ∈ Set.Icc a b := fun q j hj ↦ by
    have hh : 0 < hOf q := div_pos (sub_pos.mpr hab) (by positivity)
    have hnn : 0 ≤ (j : ℝ) * hOf q := mul_nonneg (Nat.cast_nonneg j) hh.le
    refine ⟨by linarith, ?_⟩
    have : (j : ℝ) * hOf q ≤ b - a := by
      have hjle : (j : ℝ) ≤ (2 : ℝ) ^ q := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hj
      dsimp [hOf]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hjle (sub_pos.mpr hab).le).trans_eq (mul_comm _ _)
    linarith
  have hR_bound : ∀ q, 0 ≤ R q ∧
      R q / (1 + ηOf q) ≤
        (∫ r in a..b, tang r) + ηOf q * (∫ r in a..b, r * A' r ^ 2) := fun q ↦ by
    have hh : 0 < hOf q := div_pos (sub_pos.mpr hab) (by positivity)
    have hη : 0 < ηOf q := by dsimp [ηOf]; positivity
    let t : ℕ → ℝ := fun j ↦ a + (j : ℝ) * hOf q
    refine ⟨mul_nonneg hh.le (Finset.sum_nonneg fun j hj ↦ by
      have ht := ha.trans_le (hsub_node q (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).1
      positivity), ?_⟩
    have ht0 : t 0 = a := by simp [t]
    have htN : t (2 ^ q) = b := by dsimp [t, hOf]; push_cast; field_simp; ring
    have hsp1 : (∫ r in a..b, tang r) =
        ∑ j ∈ Finset.range (2 ^ q), ∫ r in t j..t (j + 1), tang r := by
      conv_lhs => rw [← ht0, ← htN]
      refine (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_).symm
      have hle : t j ≤ t (j + 1) := by dsimp [t]; push_cast; linarith
      refine (htang_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hle]
      exact Set.Icc_subset_Icc (hsub_node q j hj.le).1
        (hsub_node q (j + 1) (Nat.succ_le_of_lt hj)).2
    have hsp2 : (∫ r in a..b, r * A' r ^ 2) =
        ∑ j ∈ Finset.range (2 ^ q), ∫ r in t j..t (j + 1), r * A' r ^ 2 := by
      conv_lhs => rw [← ht0, ← htN]
      refine (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_).symm
      have hle : t j ≤ t (j + 1) := by dsimp [t]; push_cast; linarith
      refine (hf1_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hle]
      exact Set.Icc_subset_Icc (hsub_node q j hj.le).1
        (hsub_node q (j + 1) (Nat.succ_le_of_lt hj)).2
    rw [hsp1, hsp2, Finset.mul_sum, ← Finset.sum_add_distrib]
    dsimp [R]
    rw [mul_div_right_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hlen : t (j + 1) - t j = hOf q := by dsimp [t]; push_cast; ring
    have hlt : t j < t (j + 1) := by linarith
    have hI : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hsub_node q j hj'.le).1 (hsub_node q (j + 1) hj').2
    have htw_pos : 0 < t (j + 1) := ha.trans_le (hsub_node q (j + 1) hj').1
    set J := ∫ τ in t j..t (j + 1), τ * A' τ ^ 2
    have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hlt.le fun τ hτ ↦
      mul_nonneg (ha.le.trans (hI hτ).1) (sq_nonneg _)
    have hpt : ∀ r ∈ Set.Icc (t j) (t (j + 1)),
        (1 / (1 + ηOf q)) * ((c ^ 2 / t (j + 1)) * A (t j) ^ 2) ≤
          tang r + (c ^ 2 * hOf q / (ηOf q * a ^ 2)) * J := fun r hr ↦ by
      have hosc : (A r - A (t j)) ^ 2 ≤ (hOf q / a) * J := by
        rcases eq_or_lt_of_le hr.1 with rfl | hgt
        · rw [sub_self, zero_pow two_ne_zero]; positivity
        · have hI' : Set.Icc (t j) r ⊆ Set.Icc a b :=
            (Set.Icc_subset_Icc le_rfl hr.2).trans hI
          have hcs := sq_sub_le_mul_integral_sq hgt (hA'.mono hI') fun s hs ↦ hd s (hI' hs)
          have h1 : (∫ s in t j..r, A' s ^ 2) ≤ (1 / a) * ∫ s in t j..r, s * A' s ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on hgt.le
              ((hA'.pow 2).mono (by rwa [Set.uIcc_of_le hgt.le])).intervalIntegrable
              ((hf1_cont.const_mul _).mono (by rwa [Set.uIcc_of_le hgt.le])).intervalIntegrable
              fun s hs ↦ ?_
            have hsa : a ≤ s := (hI' hs).1
            rw [one_div, ← mul_assoc]
            exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv_mul₀ ha).mpr hsa)
          have h2 : (∫ s in t j..r, s * A' s ^ 2) ≤ J :=
            intervalIntegral.integral_mono_interval le_rfl hgt.le hr.2
              ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦
                mul_nonneg (ha.le.trans (hI ⟨hs.1.le, hs.2⟩).1) (sq_nonneg _)))
              (hf1_cont.mono (by rwa [Set.uIcc_of_le hlt.le])).intervalIntegrable
          calc (A r - A (t j)) ^ 2
              ≤ (r - t j) * ((1 / a) * J) :=
                hcs.trans (mul_le_mul_of_nonneg_left
                  (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (sub_pos.mpr hgt).le)
            _ ≤ hOf q * ((1 / a) * J) :=
                mul_le_mul_of_nonneg_right (by linarith [hr.2, hlen]) (by positivity)
            _ = (hOf q / a) * J := by ring
      have hyoung : (1 / (1 + ηOf q)) * A (t j) ^ 2 ≤
          A r ^ 2 + (1 / ηOf q) * (A r - A (t j)) ^ 2 := by
        have hpos_d : 0 < ηOf q * (1 + ηOf q) := by positivity
        rw [← mul_le_mul_iff_right₀ hpos_d]
        have h1 : ηOf q * (1 + ηOf q) * ((1 / (1 + ηOf q)) * A (t j) ^ 2) =
            ηOf q * A (t j) ^ 2 := by field_simp
        have h2 : ηOf q * (1 + ηOf q) * (A r ^ 2 + (1 / ηOf q) * (A r - A (t j)) ^ 2) =
            ηOf q * A (t j) ^ 2 + (ηOf q * A (t j) + (1 + ηOf q) * (A r - A (t j))) ^ 2 := by
          field_simp; ring
        rw [h1, h2]; linarith [sq_nonneg (ηOf q * A (t j) + (1 + ηOf q) * (A r - A (t j)))]
      have hcw_le_cr : c ^ 2 / t (j + 1) ≤ c ^ 2 / r :=
        div_le_div_of_nonneg_left (sq_nonneg c) (ha.trans_le (hI hr).1) hr.2
      have hcw_le_ca : c ^ 2 / t (j + 1) ≤ c ^ 2 / a :=
        div_le_div_of_nonneg_left (sq_nonneg c) ha (hsub_node q (j + 1) (Nat.succ_le_of_lt hj')).1
      calc (1 / (1 + ηOf q)) * ((c ^ 2 / t (j + 1)) * A (t j) ^ 2)
          = (c ^ 2 / t (j + 1)) * ((1 / (1 + ηOf q)) * A (t j) ^ 2) := by ring
        _ ≤ (c ^ 2 / t (j + 1)) * (A r ^ 2 + (1 / ηOf q) * (A r - A (t j)) ^ 2) :=
            mul_le_mul_of_nonneg_left hyoung (by positivity)
        _ = (c ^ 2 / t (j + 1)) * A r ^ 2 +
            (c ^ 2 / t (j + 1)) * ((1 / ηOf q) * (A r - A (t j)) ^ 2) := by ring
        _ ≤ tang r + (c ^ 2 / a) * ((1 / ηOf q) * ((hOf q / a) * J)) :=
            add_le_add (mul_le_mul_of_nonneg_right hcw_le_cr (sq_nonneg _))
              (mul_le_mul hcw_le_ca (mul_le_mul_of_nonneg_left hosc (by positivity))
                (by positivity) (by positivity))
        _ = tang r + (c ^ 2 * hOf q / (ηOf q * a ^ 2)) * J := by dsimp [tang]; field_simp
    have hint_le := intervalIntegral.integral_mono_on hlt.le
      (intervalIntegrable_const (μ := volume))
      ((htang_cont.mono (by rwa [Set.uIcc_of_le hlt.le])).intervalIntegrable.add
        (intervalIntegrable_const (μ := volume))) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen,
      intervalIntegral.integral_add
        (htang_cont.mono (by rwa [Set.uIcc_of_le hlt.le])).intervalIntegrable
        (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, smul_eq_mul, hlen] at hint_le
    have hcoef : hOf q * ((c ^ 2 * hOf q / (ηOf q * a ^ 2)) * J) = ηOf q * J := by
      dsimp [ηOf]
      have ha0 : a ≠ 0 := ha.ne'
      have hc0 : c ≠ 0 := hc_pos.ne'
      have hh0 : hOf q ≠ 0 := hh.ne'
      field_simp
    rw [hcoef] at hint_le
    exact (show hOf q / (1 + ηOf q) * ((c ^ 2 / (a + ((j + 1 : ℕ) : ℝ) * hOf q)) *
        A (a + (j : ℝ) * hOf q) ^ 2) =
      hOf q * ((1 / (1 + ηOf q)) * ((c ^ 2 / t (j + 1)) * A (t j) ^ 2)) by
      dsimp [t]; ring).trans_le hint_le
  have hle : ∀ q, 0 ≤ discreteModeApprox A a b m q ∧
      discreteModeApprox A a b m q ≤
        ∫ r in a..b, r * (A' r ^ 2 + (c / r) ^ 2 * A r ^ 2) := fun q ↦ by
    have hη : 0 < ηOf q := by
      have : 0 < hOf q := div_pos (sub_pos.mpr hab) (by positivity)
      dsimp [ηOf]; positivity
    have hform : discreteModeApprox A a b m q =
        (1 / (1 + ηOf q)) * discreteZeroApprox A a b q +
          (1 / (1 + ηOf q)) * (R q / (1 + ηOf q)) := by
      dsimp [discreteModeApprox, discreteZeroApprox, R, hOf, ηOf, c]
      rw [sq]; field_simp
    rw [hform, hint_split]
    refine ⟨add_nonneg (mul_nonneg (by positivity) (hD_bd q).1)
      (mul_nonneg (by positivity) (div_nonneg (hR_bound q).1 (by positivity))), ?_⟩
    have hIt_nn : 0 ≤ ∫ r in a..b, tang r :=
      intervalIntegral.integral_nonneg hab.le fun r hr ↦ by
        have := ha.trans_le hr.1; dsimp [tang]; positivity
    calc (1 / (1 + ηOf q)) * discreteZeroApprox A a b q +
            (1 / (1 + ηOf q)) * (R q / (1 + ηOf q))
        ≤ (1 / (1 + ηOf q)) * (∫ r in a..b, r * A' r ^ 2) +
            (1 / (1 + ηOf q)) * ((∫ r in a..b, tang r) + ηOf q * (∫ r in a..b, r * A' r ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hD_bd q).2 (by positivity))
            (mul_le_mul_of_nonneg_left (hR_bound q).2 (by positivity))
      _ = (∫ r in a..b, r * A' r ^ 2) + (1 / (1 + ηOf q)) * (∫ r in a..b, tang r) := by
          field_simp; ring
      _ ≤ (∫ r in a..b, r * A' r ^ 2) + (∫ r in a..b, tang r) := by
          have h1 : (1 / (1 + ηOf q)) * (∫ r in a..b, tang r) ≤ ∫ r in a..b, tang r :=
            mul_le_of_le_one_left hIt_nn (div_le_one_of_le₀ (by linarith) (by positivity))
          linarith
  -- Riemann-sum convergence `R q → ∫_a^b tang r dr`.
  have hh_lim : Filter.Tendsto hOf Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun q : ℕ ↦ ((2 : ℝ) ^ q)⁻¹) Filter.atTop (nhds 0) := by
      simpa [inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    simpa [hOf, div_eq_mul_inv] using hpow.const_mul (b - a)
  have hη_lim : Filter.Tendsto ηOf Filter.atTop (nhds 0) := by
    simpa [ηOf, div_eq_mul_inv] using (hh_lim.const_mul c).mul_const a⁻¹
  have hR_lim : Filter.Tendsto R Filter.atTop (nhds (∫ r in a..b, tang r)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hA.norm
    set MA := ‖A x₀‖ + 1
    have hMA_bd : ∀ r ∈ Set.Icc a b, A r ^ 2 ≤ MA ^ 2 := fun r hr ↦ by
      have : |A r| ≤ MA := by
        have h1 : ‖A r‖ ≤ ‖A x₀‖ := hx₀ hr
        have h2 : |A r| ≤ |A x₀| := by simpa [Real.norm_eq_abs] using h1
        have h3 : MA = |A x₀| + 1 := by simp [MA, Real.norm_eq_abs]
        linarith
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
    set ε₁ := ε / (2 * (b - a))
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous htang_cont
    obtain ⟨δ₁, hδ₁, htuc⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ (by
      dsimp [ε₁]; have := sub_pos.mpr hab; positivity)
    set δ := min δ₁ (ε * a ^ 2 / (2 * (b - a) * c ^ 2 * MA ^ 2))
    have hδ : 0 < δ := lt_min hδ₁ (by
      have := sub_pos.mpr hab; have : 0 < MA := by dsimp [MA]; positivity
      positivity)
    obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp hh_lim δ hδ
    refine ⟨Q, fun q hq ↦ ?_⟩
    have hh : 0 < hOf q := div_pos (sub_pos.mpr hab) (by positivity)
    have hh_lt : hOf q < δ := by simpa [Real.dist_eq, abs_of_pos hh] using hQ q hq
    let t : ℕ → ℝ := fun j ↦ a + (j : ℝ) * hOf q
    have ht0 : t 0 = a := by simp [t]
    have htN : t (2 ^ q) = b := by dsimp [t, hOf]; push_cast; field_simp; ring
    have hsp : (∫ r in a..b, tang r) =
        ∑ j ∈ Finset.range (2 ^ q), ∫ r in t j..t (j + 1), tang r := by
      conv_lhs => rw [← ht0, ← htN]
      refine (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_).symm
      have hle : t j ≤ t (j + 1) := by dsimp [t]; push_cast; linarith
      refine (htang_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hle]
      exact Set.Icc_subset_Icc (hsub_node q j hj.le).1
        (hsub_node q (j + 1) (Nat.succ_le_of_lt hj)).2
    have hR_eq : R q = ∑ j ∈ Finset.range (2 ^ q),
        ∫ _r in t j..t (j + 1), (c ^ 2 / t (j + 1)) * A (t j) ^ 2 := by
      have hlen : ∀ j, t (j + 1) - t j = hOf q := fun j ↦ by dsimp [t]; push_cast; ring
      simp only [intervalIntegral.integral_const, smul_eq_mul, hlen, ← Finset.mul_sum]
      rfl
    rw [Real.dist_eq, hR_eq, hsp, ← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.range (2 ^ q),
        |(∫ _r in t j..t (j + 1), (c ^ 2 / t (j + 1)) * A (t j) ^ 2) -
          ∫ r in t j..t (j + 1), tang r| ≤
          hOf q * (c ^ 2 * MA ^ 2 * hOf q / a ^ 2 + ε₁) := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have hlen : t (j + 1) - t j = hOf q := by dsimp [t]; push_cast; ring
      have hlt : t j < t (j + 1) := by linarith
      have hI : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hsub_node q j hj'.le).1
          (hsub_node q (j + 1) (Nat.succ_le_of_lt hj')).2
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        (htang_cont.mono (by rwa [Set.uIcc_of_le hlt.le])).intervalIntegrable]
      have hc_t : (∫ _r : ℝ in t j..t (j + 1), c ^ 2 * MA ^ 2 * hOf q / a ^ 2 + ε₁) =
          hOf q * (c ^ 2 * MA ^ 2 * hOf q / a ^ 2 + ε₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      refine (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans
        ((intervalIntegral.integral_mono_on hlt.le
          ((continuousOn_const.sub htang_cont).abs.mono
            (by rwa [Set.uIcc_of_le hlt.le])).intervalIntegrable
          (intervalIntegrable_const (μ := volume)) fun r hr ↦ ?_).trans_eq hc_t)
      change |(c ^ 2 / t (j + 1)) * A (t j) ^ 2 - tang r| ≤ c ^ 2 * MA ^ 2 * hOf q / a ^ 2 + ε₁
      have h1 : |(c ^ 2 / t (j + 1)) * A (t j) ^ 2 - tang (t j)| ≤
          c ^ 2 * MA ^ 2 * hOf q / a ^ 2 := by
        dsimp [tang]
        have htj := ha.trans_le (hI ⟨le_rfl, hlt.le⟩).1
        have htw := ha.trans_le (hI ⟨hlt.le, le_rfl⟩).1
        rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (A (t j))),
          div_sub_div _ _ htw.ne' htj.ne',
          show c ^ 2 * t j - t (j + 1) * c ^ 2 = -(c ^ 2 * hOf q) by rw [← hlen]; ring,
          abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (mul_pos htw htj)]
        have hsq_le : a ^ 2 ≤ t (j + 1) * t j := by
          rw [sq]
          exact mul_le_mul (hI ⟨hlt.le, le_rfl⟩).1 (hI ⟨le_rfl, hlt.le⟩).1 ha.le htw.le
        calc (c ^ 2 * hOf q / (t (j + 1) * t j)) * A (t j) ^ 2
            ≤ (c ^ 2 * hOf q / a ^ 2) * MA ^ 2 :=
              mul_le_mul
                (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha) hsq_le)
                (hMA_bd _ (hI ⟨le_rfl, hlt.le⟩)) (sq_nonneg _) (by positivity)
          _ = c ^ 2 * MA ^ 2 * hOf q / a ^ 2 := by ring
      have h2 : |tang (t j) - tang r| ≤ ε₁ := by
        have hdist_r : dist (t j) r < δ₁ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.1)]
          exact (show r - t j ≤ hOf q by linarith [hr.2, hlen]).trans_lt
            (hh_lt.trans_le (min_le_left _ _))
        have hlt2 : dist (tang (t j)) (tang r) < ε₁ :=
          htuc (t j) (hI ⟨le_rfl, hlt.le⟩) r (hI hr) hdist_r
        rw [Real.dist_eq] at hlt2; exact hlt2.le
      exact (abs_sub_le _ (tang (t j)) _).trans (add_le_add h1 h2)
    have htot := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
    have h2qh : ((2 ^ q : ℕ) : ℝ) * hOf q = b - a := by dsimp [hOf]; push_cast; field_simp
    have hp1 : (b - a) * (c ^ 2 * MA ^ 2 * hOf q / a ^ 2) < ε / 2 := by
      have : hOf q < ε * a ^ 2 / (2 * (b - a) * c ^ 2 * MA ^ 2) :=
        hh_lt.trans_le (min_le_right _ _)
      have hpd : 0 < 2 * (b - a) * c ^ 2 * MA ^ 2 := by
        have hba := sub_pos.mpr hab
        have hma : 0 < MA := by dsimp [MA]; positivity
        positivity
      have hmul := (lt_div_iff₀ hpd).mp this
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
      rw [← mul_div_assoc, div_lt_iff₀ ha2]; nlinarith
    have hp2 : (b - a) * ε₁ = ε / 2 := by
      dsimp [ε₁]; have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp
    calc |∑ j ∈ Finset.range (2 ^ q), _|
        ≤ (b - a) * (c ^ 2 * MA ^ 2 * hOf q / a ^ 2 + ε₁) :=
          htot.trans_eq (by rw [← mul_assoc, h2qh])
      _ < ε := by linarith
  refine ⟨hle, ?_⟩
  rw [hint_split]
  have h1η : Filter.Tendsto (fun q ↦ 1 / (1 + ηOf q)) Filter.atTop (nhds 1) := by
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).add hη_lim).inv₀
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have h1η2 : Filter.Tendsto (fun q ↦ 1 / (1 + ηOf q) ^ 2) Filter.atTop (nhds 1) := by
    simpa [div_pow] using h1η.pow 2
  have hlim := (h1η.mul hD_lim).add (h1η2.mul hR_lim)
  simp only [one_mul] at hlim
  refine hlim.congr fun q ↦ ?_
  dsimp [discreteModeApprox, discreteZeroApprox, R, hOf, ηOf, c]; ring

/-- For every `g : ℂ → ℝ` continuous on `𝔻̄`, `C¹` on `𝔻`, computable in `C_c(𝔻̄)`, and having
finite interior Dirichlet energy `E(g) < ∞`, the real energy `(E(g)).toReal` belongs to `Σ₁`. -/
theorem dirichletEnergy_mem_sigma1_of_computableContinuousDisk
    {g : ℂ → ℝ} (hcont : ContinuousOn g closedUnitDisk) (hdiff : ContDiffOn ℝ 1 g unitDisk)
    (hcomp : IsComputableContinuousDisk (restrictClosedDisk g hcont))
    (hE : dirichletEnergy g < ⊤) :
    (dirichletEnergy g).toReal ∈ Sigma1 := by
  let G := restrictClosedDisk g hcont
  have hrad_eq : ∀ m r, r ∈ Set.Icc (0 : ℝ) 1 →
      radialCosCoeff (extendClosedDisk G) m r = radialCosCoeff g m r ∧
      radialSinCoeff (extendClosedDisk G) m r = radialSinCoeff g m r := fun m r hr ↦ by
    have hfn : (fun θ : CircleDomain ↦
        extendClosedDisk G ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) =
        fun θ ↦ g ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) := by
      ext θ
      have hmem : (r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ) ∈
          closedUnitDisk := by
        simp [abs_of_nonneg hr.1, Circle.norm_coe, hr.2]
      simp [extendClosedDisk_of_mem _ hmem, G, restrictClosedDisk_apply]
    simp [radialCosCoeff_eq_realCosCoeff, radialSinCoeff_eq_realSinCoeff, hfn]
  -- Enumerate all dyadic sample points `rSample k = a_p + min j (2^q) * (b_p - a_p) / 2^q`.
  let aOf : ℕ → ℝ := fun p ↦ 1 / (((p + 3 : ℕ) : ℝ))
  let bOf : ℕ → ℝ := fun p ↦ 1 - 1 / (((p + 3 : ℕ) : ℝ))
  let hStep : ℕ → ℕ → ℝ := fun p q ↦ (bOf p - aOf p) / (2 : ℝ) ^ q
  let rNode : ℕ → ℕ → ℕ → ℝ := fun p q j ↦ aOf p + ((min j (2 ^ q) : ℕ) : ℝ) * hStep p q
  let rSample : ℕ → ℝ := fun k ↦ rNode k.unpair.1.unpair.1 k.unpair.1.unpair.2 k.unpair.2
  have ha_pos : ∀ p, 0 < aOf p := fun p ↦ by dsimp [aOf]; positivity
  have hab : ∀ p, aOf p < bOf p := fun p ↦ by
    have hle : aOf p ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 3 ≤ p + 3 by omega))
    change aOf p < 1 - aOf p; linarith
  have hb_lt : ∀ p, bOf p < 1 := fun p ↦ by change 1 - aOf p < 1; linarith [ha_pos p]
  have hrSample_mem : ∀ k, rSample k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    set p := k.unpair.1.unpair.1; set q := k.unpair.1.unpair.2; set j := min k.unpair.2 (2 ^ q)
    have hh : 0 < hStep p q := div_pos (sub_pos.mpr (hab p)) (by positivity)
    have h1 : 0 ≤ aOf p + (j : ℝ) * hStep p q := by positivity
    have h2 : (j : ℝ) * hStep p q ≤ bOf p - aOf p := by
      have hjle : (j : ℝ) ≤ (2 : ℝ) ^ q := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ)).mpr (min_le_right k.unpair.2 (2 ^ q))
      dsimp [hStep]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hjle (sub_pos.mpr (hab p)).le).trans_eq (mul_comm _ _)
    exact ⟨h1, by dsimp [rSample, rNode]; linarith [hb_lt p]⟩
  have hrSample_comp : IsComputableRealSeq rSample := by
    have hp : Computable fun k : ℕ ↦ k.unpair.1.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
    have hq : Computable fun k : ℕ ↦ k.unpair.1.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
    have hj : Computable fun k : ℕ ↦ k.unpair.2 := Computable.snd.comp .unpair
    have ha_q : IsComputableRatSeq fun k : ℕ ↦ (1 : ℚ) / (((k.unpair.1.unpair.1 + 3 : ℕ) : ℚ)) :=
      (IsComputableRatMap.const 1).div
        (IsComputableRatMap.ofNat (Primrec.nat_add.to_comp.comp hp (.const 3)))
    have hb_q := (IsComputableRatMap.const 1).sub ha_q
    have h2q := primrec_nat_pow.to_comp.comp (.const 2) hq
    have hh_q := (hb_q.sub ha_q).div (IsComputableRatMap.ofNat h2q)
    have hjmin := Primrec.nat_min.to_comp.comp hj h2q
    have hr_q := ha_q.add ((IsComputableRatMap.ofNat hjmin).mul hh_q)
    refine (isComputableRealSeq_rat hr_q).of_eq fun k ↦ ?_
    dsimp [rSample, rNode, hStep, aOf, bOf]; push_cast; rfl
  obtain ⟨hAc_comp, hBs_comp⟩ :=
    isComputableRealDoubleSeq_radialCoeff_of_computableContinuousDisk hcomp hrSample_comp
      hrSample_mem
  have hval_eq : ∀ (p q j m : ℕ), j ≤ 2 ^ q →
      let t := aOf p + (j : ℝ) * hStep p q
      let idx := Nat.pair (Nat.pair p q) j
      radialCosCoeff (extendClosedDisk G) m (rSample idx) = radialCosCoeff g m t ∧
      radialSinCoeff (extendClosedDisk G) m (rSample idx) = radialSinCoeff g m t := by
    intro p q j m hj; dsimp only
    have hr_eq : rSample (Nat.pair (Nat.pair p q) j) = aOf p + (j : ℝ) * hStep p q := by
      dsimp [rSample, rNode]; simp only [Nat.unpair_pair, min_eq_left hj]
    have hmem := hrSample_mem (Nat.pair (Nat.pair p q) j)
    rw [hr_eq] at hmem ⊢
    exact hrad_eq m _ hmem
  -- Computability of `(pq, j) ↦` summands for `discreteZeroApprox` and `discreteModeApprox`.
  have hzero_comp : IsComputableRealSeq (fun pq : ℕ ↦
      discreteZeroApprox (radialCosCoeff g 0) (aOf pq.unpair.1) (bOf pq.unpair.1) pq.unpair.2) := by
    have hp : Computable fun i : ℕ ↦ i.unpair.1.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
    have hq : Computable fun i : ℕ ↦ i.unpair.1.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
    have hj : Computable fun i : ℕ ↦ i.unpair.2 := Computable.snd.comp .unpair
    have hidx0 : Computable fun i : ℕ ↦ Nat.pair 0 (Nat.pair i.unpair.1 i.unpair.2) :=
      Primrec₂.natPair.to_comp.comp (.const 0)
        (Primrec₂.natPair.to_comp.comp (Computable.fst.comp .unpair) hj)
    have hidx1 : Computable fun i : ℕ ↦ Nat.pair 0 (Nat.pair i.unpair.1 (i.unpair.2 + 1)) :=
      Primrec₂.natPair.to_comp.comp (.const 0)
        (Primrec₂.natPair.to_comp.comp (Computable.fst.comp .unpair) (Computable.succ.comp hj))
    have hA0 : IsComputableRealSeq fun i : ℕ ↦
        radialCosCoeff (extendClosedDisk G) 0 (rSample (Nat.pair i.unpair.1 i.unpair.2)) :=
      (hAc_comp.comp hidx0).of_eq fun i ↦ by dsimp [Nat.unpaired, G, hidx0]; simp [Nat.unpair_pair]
    have hA1 : IsComputableRealSeq fun i : ℕ ↦
        radialCosCoeff (extendClosedDisk G) 0 (rSample (Nat.pair i.unpair.1 (i.unpair.2 + 1))) :=
      (hAc_comp.comp hidx1).of_eq fun i ↦ by dsimp [Nat.unpaired, G, hidx1]; simp [Nat.unpair_pair]
    have ha_s : IsComputableRealSeq fun i : ℕ ↦ aOf i.unpair.1.unpair.1 :=
      isComputableReal_one.constSeq.div
        (isComputableRealSeq_nat (Primrec.nat_add.to_comp.comp hp (.const 3)))
        fun _ ↦ by positivity
    have hh_s : IsComputableRealSeq fun i : ℕ ↦ hStep i.unpair.1.unpair.1 i.unpair.1.unpair.2 :=
      ((isComputableReal_one.constSeq.sub (ha_s.add ha_s)).div
        (isComputableRealSeq_nat (primrec_nat_pow.to_comp.comp (.const 2) hq))
        fun _ ↦ by positivity).of_eq fun i ↦ by
        dsimp [hStep, bOf, hq]; rw [Nat.cast_pow, Nat.cast_ofNat]; ring
    have ht_s := ha_s.add ((isComputableRealSeq_nat hj).mul hh_s)
    have hdiff := hA1.sub hA0
    have hterm : IsComputableRealDoubleSeq fun pq j ↦
        (aOf pq.unpair.1 + (j : ℝ) * hStep pq.unpair.1 pq.unpair.2) *
          (radialCosCoeff (extendClosedDisk G) 0 (rSample (Nat.pair pq (j + 1))) -
            radialCosCoeff (extendClosedDisk G) 0 (rSample (Nat.pair pq j))) ^ 2 /
          hStep pq.unpair.1 pq.unpair.2 :=
      ((ht_s.mul (hdiff.mul hdiff)).div hh_s fun i ↦
        (div_pos (sub_pos.mpr (hab i.unpair.1.unpair.1)) (by positivity)).ne').of_eq
        fun i ↦ by simp [Nat.unpaired, sq]
    have hsum := hterm.sum_range
      (primrec_nat_pow.to_comp.comp (.const 2) (Computable.snd.comp .unpair))
    refine hsum.of_eq fun pq ↦ ?_
    set p := pq.unpair.1; set q := pq.unpair.2
    have hpq : pq = Nat.pair p q := (Nat.pair_unpair pq).symm
    dsimp [discreteZeroApprox]
    refine Finset.sum_congr rfl fun j hj' ↦ ?_
    have hlt := Finset.mem_range.mp hj'
    rw [hpq, (hval_eq p q j 0 hlt.le).1, (hval_eq p q (j + 1) 0 (Nat.succ_le_of_lt hlt)).1]
  have hmode_comp : ∀ (coeff : ℕ → ℝ → ℝ) (extC : ℕ → ℕ → ℝ),
      IsComputableRealDoubleSeq extC →
      (∀ p q j m, j ≤ 2 ^ q → extC m (Nat.pair (Nat.pair p q) j) =
        coeff m (aOf p + (j : ℝ) * hStep p q)) →
      IsComputableRealDoubleSeq (fun pq m ↦
        discreteModeApprox (coeff (m + 1)) (aOf pq.unpair.1) (bOf pq.unpair.1) m pq.unpair.2) := by
    intro coeff extC hext heq_val
    have hpq_u : Computable fun i : ℕ ↦ i.unpair.1.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
    have hm_u : Computable fun i : ℕ ↦ i.unpair.1.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
    have hp_u : Computable fun i : ℕ ↦ i.unpair.1.unpair.1.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp hpq_u)
    have hq_u : Computable fun i : ℕ ↦ i.unpair.1.unpair.1.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp hpq_u)
    have hj_u : Computable fun i : ℕ ↦ i.unpair.2 := Computable.snd.comp .unpair
    have hidx0 : Computable fun i : ℕ ↦
        Nat.pair (i.unpair.1.unpair.2 + 1) (Nat.pair i.unpair.1.unpair.1 i.unpair.2) :=
      Primrec₂.natPair.to_comp.comp (Computable.succ.comp hm_u)
        (Primrec₂.natPair.to_comp.comp hpq_u hj_u)
    have hidx1 : Computable fun i : ℕ ↦
        Nat.pair (i.unpair.1.unpair.2 + 1) (Nat.pair i.unpair.1.unpair.1 (i.unpair.2 + 1)) :=
      Primrec₂.natPair.to_comp.comp (Computable.succ.comp hm_u)
        (Primrec₂.natPair.to_comp.comp hpq_u (Computable.succ.comp hj_u))
    have hA0 : IsComputableRealSeq fun i : ℕ ↦
        extC (i.unpair.1.unpair.2 + 1) (Nat.pair i.unpair.1.unpair.1 i.unpair.2) :=
      (hext.comp hidx0).of_eq fun i ↦ by simp [Nat.unpaired, Nat.unpair_pair]
    have hA1 : IsComputableRealSeq fun i : ℕ ↦
        extC (i.unpair.1.unpair.2 + 1) (Nat.pair i.unpair.1.unpair.1 (i.unpair.2 + 1)) :=
      (hext.comp hidx1).of_eq fun i ↦ by simp [Nat.unpaired, Nat.unpair_pair]
    have ha_u : IsComputableRealSeq fun i : ℕ ↦ aOf i.unpair.1.unpair.1.unpair.1 :=
      isComputableReal_one.constSeq.div
        (isComputableRealSeq_nat (Primrec.nat_add.to_comp.comp hp_u (.const 3)))
        fun _ ↦ by positivity
    have hh_u : IsComputableRealSeq fun i : ℕ ↦
        hStep i.unpair.1.unpair.1.unpair.1 i.unpair.1.unpair.1.unpair.2 :=
      ((isComputableReal_one.constSeq.sub (ha_u.add ha_u)).div
        (isComputableRealSeq_nat (primrec_nat_pow.to_comp.comp (.const 2) hq_u))
        fun _ ↦ by positivity).of_eq fun i ↦ by
        dsimp [hStep, bOf, hq_u, hpq_u]; rw [Nat.cast_pow, Nat.cast_ofNat]; ring
    have ht0_u := ha_u.add ((isComputableRealSeq_nat hj_u).mul hh_u)
    have ht1_u := ha_u.add ((isComputableRealSeq_nat (Computable.succ.comp hj_u)).mul hh_u)
    have hm1_u : IsComputableRealSeq fun i : ℕ ↦ ((i.unpair.1.unpair.2 + 1 : ℕ) : ℝ) :=
      isComputableRealSeq_nat (Computable.succ.comp hm_u)
    have hdiff := hA1.sub hA0
    have hterm1 : IsComputableRealDoubleSeq fun u j ↦
        (aOf u.unpair.1.unpair.1 + (j : ℝ) * hStep u.unpair.1.unpair.1 u.unpair.1.unpair.2) *
          (extC (u.unpair.2 + 1) (Nat.pair u.unpair.1 (j + 1)) -
            extC (u.unpair.2 + 1) (Nat.pair u.unpair.1 j)) ^ 2 /
          hStep u.unpair.1.unpair.1 u.unpair.1.unpair.2 :=
      ((ht0_u.mul (hdiff.mul hdiff)).div hh_u fun i ↦
        (div_pos (sub_pos.mpr (hab _)) (by positivity)).ne').of_eq fun i ↦ by
        simp [Nat.unpaired, sq]
    have hterm2 : IsComputableRealDoubleSeq fun u j ↦
        (((u.unpair.2 + 1 : ℕ) : ℝ) ^ 2 /
          (aOf u.unpair.1.unpair.1 +
            ((j + 1 : ℕ) : ℝ) * hStep u.unpair.1.unpair.1 u.unpair.1.unpair.2)) *
          extC (u.unpair.2 + 1) (Nat.pair u.unpair.1 j) ^ 2 :=
      (((hm1_u.mul hm1_u).div ht1_u fun i ↦ by
        have hh : 0 < hStep i.unpair.1.unpair.1.unpair.1 i.unpair.1.unpair.1.unpair.2 :=
          div_pos (sub_pos.mpr (hab _)) (by positivity)
        have := ha_pos i.unpair.1.unpair.1.unpair.1; positivity).mul (hA0.mul hA0)).of_eq
        fun i ↦ by simp [Nat.unpaired, sq]
    have hbd_q : Computable fun u : ℕ ↦ 2 ^ u.unpair.1.unpair.2 :=
      primrec_nat_pow.to_comp.comp (.const 2)
        (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp .unpair)))
    have hsum1 := hterm1.sum_range hbd_q
    have hsum2 := hterm2.sum_range hbd_q
    have hp_v : Computable fun u : ℕ ↦ u.unpair.1.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
    have hq_v : Computable fun u : ℕ ↦ u.unpair.1.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
    have hm1_v : IsComputableRealSeq fun u : ℕ ↦ ((u.unpair.2 + 1 : ℕ) : ℝ) :=
      isComputableRealSeq_nat (Computable.succ.comp (Computable.snd.comp .unpair))
    have ha_v : IsComputableRealSeq fun u : ℕ ↦ aOf u.unpair.1.unpair.1 :=
      isComputableReal_one.constSeq.div
        (isComputableRealSeq_nat (Primrec.nat_add.to_comp.comp hp_v (.const 3)))
        fun _ ↦ by positivity
    have hh_v : IsComputableRealSeq fun u : ℕ ↦ hStep u.unpair.1.unpair.1 u.unpair.1.unpair.2 :=
      ((isComputableReal_one.constSeq.sub (ha_v.add ha_v)).div
        (isComputableRealSeq_nat (primrec_nat_pow.to_comp.comp (.const 2) hq_v))
        fun _ ↦ by positivity).of_eq fun u ↦ by
        dsimp [hStep, bOf, hq_v]; rw [Nat.cast_pow, Nat.cast_ofNat]; ring
    have hη_v := (hm1_v.mul hh_v).div ha_v fun u ↦ (ha_pos u.unpair.1.unpair.1).ne'
    have h1pη := isComputableReal_one.constSeq.add hη_v
    have hη_pos : ∀ u : ℕ, 1 + ((u.unpair.2 + 1 : ℕ) : ℝ) *
        hStep u.unpair.1.unpair.1 u.unpair.1.unpair.2 / aOf u.unpair.1.unpair.1 ≠ 0 := fun u ↦ by
      have hh : 0 < hStep u.unpair.1.unpair.1 u.unpair.1.unpair.2 :=
        div_pos (sub_pos.mpr (hab _)) (by positivity)
      have := ha_pos u.unpair.1.unpair.1; positivity
    have hfac1 := isComputableReal_one.constSeq.div h1pη hη_pos
    have hfac2 := hh_v.div (h1pη.mul h1pη) fun u ↦ mul_ne_zero (hη_pos u) (hη_pos u)
    refine ((hfac1.mul hsum1).add (hfac2.mul hsum2)).of_eq fun u ↦ ?_
    set pq := u.unpair.1; set m := u.unpair.2
    set p := pq.unpair.1; set q := pq.unpair.2
    have hpq : pq = Nat.pair p q := (Nat.pair_unpair pq).symm
    dsimp [Nat.unpaired, discreteModeApprox, hStep]
    have hs1 : (∑ j ∈ Finset.range (2 ^ q),
        (aOf p + (j : ℝ) * ((bOf p - aOf p) / (2 : ℝ) ^ q)) *
          (extC (m + 1) (Nat.pair pq (j + 1)) - extC (m + 1) (Nat.pair pq j)) ^ 2 /
          ((bOf p - aOf p) / (2 : ℝ) ^ q)) =
      ∑ j ∈ Finset.range (2 ^ q),
        (aOf p + (j : ℝ) * ((bOf p - aOf p) / (2 : ℝ) ^ q)) *
          (coeff (m + 1) (aOf p + ((j + 1 : ℕ) : ℝ) * ((bOf p - aOf p) / (2 : ℝ) ^ q)) -
            coeff (m + 1) (aOf p + (j : ℝ) * ((bOf p - aOf p) / (2 : ℝ) ^ q))) ^ 2 /
          ((bOf p - aOf p) / (2 : ℝ) ^ q) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlt := Finset.mem_range.mp hj
        rw [hpq, heq_val p q j (m + 1) hlt.le,
          heq_val p q (j + 1) (m + 1) (Nat.succ_le_of_lt hlt)]
    have hs2 : (∑ j ∈ Finset.range (2 ^ q),
        ((m + 1 : ℕ) : ℝ) ^ 2 /
          (aOf p + ((j + 1 : ℕ) : ℝ) * ((bOf p - aOf p) / (2 : ℝ) ^ q)) *
          extC (m + 1) (Nat.pair pq j) ^ 2) =
      ∑ j ∈ Finset.range (2 ^ q),
        ((m + 1 : ℕ) : ℝ) ^ 2 /
          (aOf p + ((j + 1 : ℕ) : ℝ) * ((bOf p - aOf p) / (2 : ℝ) ^ q)) *
          coeff (m + 1) (aOf p + (j : ℝ) * ((bOf p - aOf p) / (2 : ℝ) ^ q)) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlt := Finset.mem_range.mp hj
        rw [hpq, heq_val p q j (m + 1) hlt.le]
    rw [hs1, hs2]; ring
  have hmc := hmode_comp (radialCosCoeff g)
    (fun m idx ↦ radialCosCoeff (extendClosedDisk G) m (rSample idx)) hAc_comp
    fun p q j m hj ↦ (hval_eq p q j m hj).1
  have hms := hmode_comp (radialSinCoeff g)
    (fun m idx ↦ radialSinCoeff (extendClosedDisk G) m (rSample idx)) hBs_comp
    fun p q j m hj ↦ (hval_eq p q j m hj).2
  -- Combine into `u s = (1/4) D_{p,q}(A₀) + (1/2) ∑_{m < N} (S_{p,q}(A_{m+1}) + S_{p,q}(B_{m+1}))`.
  let u : ℕ → ℝ := fun s ↦
    let pq := s.unpair.1
    let N := s.unpair.2
    let p := pq.unpair.1
    let q := pq.unpair.2
    (1 / 4 : ℝ) * discreteZeroApprox (radialCosCoeff g 0) (aOf p) (bOf p) q +
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range N,
        (discreteModeApprox (radialCosCoeff g (m + 1)) (aOf p) (bOf p) m q +
          discreteModeApprox (radialSinCoeff g (m + 1)) (aOf p) (bOf p) m q)
  have hu_comp : IsComputableRealSeq u := by
    have hpair_mode : IsComputableRealDoubleSeq fun s m ↦
        discreteModeApprox (radialCosCoeff g (m + 1))
            (aOf s.unpair.1.unpair.1) (bOf s.unpair.1.unpair.1) m s.unpair.1.unpair.2 +
          discreteModeApprox (radialSinCoeff g (m + 1))
            (aOf s.unpair.1.unpair.1) (bOf s.unpair.1.unpair.1) m s.unpair.1.unpair.2 :=
      ((hmc.add hms).comp (Primrec₂.natPair.to_comp.comp
        (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp .unpair)))
        (Computable.snd.comp .unpair))).of_eq fun i ↦ by
          simp [Nat.unpaired, Nat.unpair_pair]
    have hsum_s := hpair_mode.sum_range (Computable.snd.comp .unpair)
    exact (((isComputableReal_rat (1 / 4)).constSeq.mul
        (hzero_comp.comp (Computable.fst.comp .unpair))).add
      ((isComputableReal_rat (1 / 2)).constSeq.mul hsum_s)).of_eq fun s ↦ by
      dsimp [u]; push_cast; rfl
  -- Radial smoothness of `radialCosCoeff g m` and `radialSinCoeff g m` on `Ioo 0 1`.
  have hrad_c1 : ∀ m,
      ContinuousOn (deriv (radialCosCoeff g m)) (Set.Ioo 0 1) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (radialCosCoeff g m) (deriv (radialCosCoeff g m) r) r) ∧
      ContinuousOn (deriv (radialSinCoeff g m)) (Set.Ioo 0 1) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (radialSinCoeff g m) (deriv (radialSinCoeff g m) r) r) := by
    intro m
    have hcf : ContinuousOn (fun z : ℂ ↦ fderiv ℝ g z) (Metric.ball (0 : ℂ) 1) :=
      hdiff.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have hhelper : ∀ (trig : ℝ → ℝ), Continuous trig → (∀ τ, |trig τ| ≤ 1) →
        let F : ℝ → ℝ := fun r ↦ Real.pi⁻¹ * ∫ τ in -Real.pi..Real.pi,
          g ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ
        let F' : ℝ → ℝ := fun r ↦ Real.pi⁻¹ * ∫ τ in -Real.pi..Real.pi,
          fderiv ℝ g ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
            (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ
        (∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' r) r) ∧ ContinuousOn F' (Set.Ioo 0 1) := by
      intro trig htc htb F F'
      have hdF : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' r) r := fun r hr ↦ by
        set δ := min r (1 - r) / 2
        have hδ : 0 < δ := half_pos (lt_min hr.1 (sub_pos.mpr hr.2))
        have hrδ : r + δ < 1 := by
          have : δ ≤ (1 - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
          linarith
        obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : ℂ) (r + δ)).exists_isMaxOn
          ⟨0, mem_closedBall_self (by linarith [hr.1])⟩
          (hcf.mono (closedBall_subset_ball hrδ)).norm
        have hsub : ∀ s ∈ Metric.closedBall r δ, ∀ τ : ℝ,
            (s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) ∈
              Metric.closedBall (0 : ℂ) (r + δ) := fun s hs τ ↦ by
          have hs' := abs_le.mp (by simpa [Real.dist_eq] using mem_closedBall.mp hs)
          have h1 : δ ≤ r / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
          simp only [mem_closedBall_zero_iff, norm_mul, _root_.Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith : 0 < s), _root_.Complex.norm_exp_ofReal_mul_I, mul_one]
          linarith [hs'.2]
        have hball : ∀ s ∈ Metric.closedBall r δ, ∀ τ : ℝ,
            (s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
          fun s hs τ ↦ closedBall_subset_ball hrδ (hsub s hs τ)
        have hmeas : ∀ᶠ s : ℝ in nhds r, AEStronglyMeasurable
            (fun τ : ℝ ↦ g ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ)
            (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
          filter_upwards [closedBall_mem_nhds r hδ] with s hs
          exact ((hdiff.continuousOn.comp_continuous (by fun_prop) (hball s hs)).mul
            htc).aestronglyMeasurable
        have hint : IntervalIntegrable
            (fun τ : ℝ ↦ g ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ)
            volume (-Real.pi) Real.pi :=
          ((hdiff.continuousOn.comp_continuous (by fun_prop)
            (hball r (mem_closedBall_self hδ.le))).mul htc).intervalIntegrable _ _
        have hdmeas : AEStronglyMeasurable
            (fun τ : ℝ ↦ fderiv ℝ g ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
              (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ)
            (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
          (((hcf.comp_continuous (by fun_prop) (hball r (mem_closedBall_self hδ.le))).clm_apply
            (by fun_prop)).mul htc).aestronglyMeasurable
        have hbound : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (-Real.pi) Real.pi →
            ∀ s ∈ Metric.ball r δ,
              ‖fderiv ℝ g ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
                (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ‖ ≤ ‖fderiv ℝ g z₀‖ :=
          ae_of_all _ fun τ _ s hs ↦ by
            rw [norm_mul, Real.norm_eq_abs (trig τ)]
            refine (mul_le_of_le_one_right (norm_nonneg _) (htb τ)).trans ?_
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [_root_.Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hz₀ (hsub s (ball_subset_closedBall hs) τ)
        have hderiv : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (-Real.pi) Real.pi →
            ∀ s ∈ Metric.ball r δ,
              HasDerivAt (fun t : ℝ ↦
                  g ((t : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ)
                (fderiv ℝ g ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
                  (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ) s :=
          ae_of_all _ fun τ _ s hs ↦ by
            have hz := hball s (ball_subset_closedBall hs) τ
            have hdg : DifferentiableAt ℝ g _ :=
              (hdiff.differentiableOn one_ne_zero _ hz).differentiableAt (isOpen_ball.mem_nhds hz)
            have hl : HasDerivAt
                (fun t : ℝ ↦ (t : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
                (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) s := by
              simpa using (_root_.Complex.ofRealCLM.hasDerivAt (x := s)).mul_const _
            exact (hdg.hasFDerivAt.comp_hasDerivAt s hl).mul_const (trig τ)
        exact ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun (s : ℝ) (τ : ℝ) ↦
            g ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ)
          (F' := fun (s : ℝ) (τ : ℝ) ↦
            fderiv ℝ g ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
              (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ)
          (ball_mem_nhds r hδ) hmeas hint hdmeas hbound intervalIntegrable_const
          hderiv).2).const_mul Real.pi⁻¹
      have hcF' : ContinuousOn F' (Set.Ioo 0 1) := fun r hr ↦ by
        set R := (r + 1) / 2
        have hR1 : R < 1 := by dsimp [R]; linarith [hr.2]
        have hrR : r < R := by dsimp [R]; linarith [hr.2]
        have huc := (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous
          (hcf.mono (closedBall_subset_ball hR1))
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
        set δ' := min δ (min r (R - r))
        have hδ' : 0 < δ' := lt_min hδ (lt_min hr.1 (sub_pos.mpr hrR))
        refine ⟨δ', hδ', fun s hs hrs ↦ ?_⟩
        have hmemK : ∀ t, dist t r < δ' → ∀ τ : ℝ,
            (t : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) ∈
              Metric.closedBall (0 : ℂ) R := fun t ht τ ↦ by
          have ht' := abs_lt.mp (by simpa [Real.dist_eq] using ht)
          have h1 : δ' ≤ r := (min_le_right _ _).trans (min_le_left _ _)
          have h2 : δ' ≤ R - r := (min_le_right _ _).trans (min_le_right _ _)
          simp only [mem_closedBall_zero_iff, norm_mul, _root_.Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith : 0 ≤ t), _root_.Complex.norm_exp_ofReal_mul_I, mul_one]
          linarith
        have hi : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable
            (fun τ : ℝ ↦ fderiv ℝ g ((t : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
              (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ)
            volume (-Real.pi) Real.pi := fun t ht ↦
          (((hcf.comp_continuous (by fun_prop) fun τ ↦ by
            simp [abs_of_pos ht.1, _root_.Complex.norm_exp_ofReal_mul_I,
              ht.2]).clm_apply (by fun_prop)).mul htc).intervalIntegrable _ _
        dsimp [F']
        rw [Real.dist_eq, ← mul_sub, ← intervalIntegral.integral_sub (hi s hs) (hi r hr),
          abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
        have hbd : |∫ τ : ℝ in -Real.pi..Real.pi,
            (fderiv ℝ g ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
                (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ -
              fderiv ℝ g ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
                (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ)| ≤
            (2 * Real.pi) * (ε / 3) := by
          have hc_i : (∫ _τ : ℝ in -Real.pi..Real.pi, ε / 3) = (2 * Real.pi) * (ε / 3) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans
            ((intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              ((hi s hs).sub (hi r hr)).abs intervalIntegrable_const fun τ _ ↦ ?_).trans_eq hc_i)
          change |(fderiv ℝ g ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
                (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ) -
              (fderiv ℝ g ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
                (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * trig τ)| ≤ ε / 3
          rw [← sub_mul, abs_mul]
          refine (mul_le_of_le_one_right (abs_nonneg _) (htb τ)).trans ?_
          rw [← Real.norm_eq_abs, ← sub_apply]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [_root_.Complex.norm_exp_ofReal_mul_I, mul_one, ← dist_eq_norm]
          refine (hd _ (hmemK s hrs τ) _ (hmemK r (by simpa using hδ') τ) ?_).le
          rw [dist_eq_norm, ← sub_mul, norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, mul_one,
            ← _root_.Complex.ofReal_sub, _root_.Complex.norm_real, Real.norm_eq_abs]
          exact (by simpa [Real.dist_eq] using hrs : |s - r| < δ').trans_le (min_le_left _ _)
        have hmul := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr Real.pi_pos).le
        have hsimp : Real.pi⁻¹ * (2 * Real.pi * (ε / 3)) = 2 * ε / 3 := by
          have := Real.pi_ne_zero; field_simp
        linarith
      exact ⟨hdF, hcF'⟩
    obtain ⟨hdc, hcc⟩ := hhelper (fun τ ↦ Real.cos ((m : ℝ) * τ)) (by fun_prop)
      (fun _ ↦ Real.abs_cos_le_one _)
    obtain ⟨hds, hcs⟩ := hhelper (fun τ ↦ Real.sin ((m : ℝ) * τ)) (by fun_prop)
      (fun _ ↦ Real.abs_sin_le_one _)
    have heqc : radialCosCoeff g m = fun r : ℝ ↦ Real.pi⁻¹ * ∫ τ in -Real.pi..Real.pi,
        g ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) *
          Real.cos ((m : ℝ) * τ) := funext fun r ↦ radialCosCoeff_eq_intervalIntegral g m r
    have heqs : radialSinCoeff g m = fun r : ℝ ↦ Real.pi⁻¹ * ∫ τ in -Real.pi..Real.pi,
        g ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) *
          Real.sin ((m : ℝ) * τ) := funext fun r ↦ radialSinCoeff_eq_intervalIntegral g m r
    refine ⟨hcc.congr fun r hr ↦ by rw [heqc, (hdc r hr).deriv],
      fun r hr ↦ by rw [heqc]; exact (hdc r hr).deriv ▸ hdc r hr,
      hcs.congr fun r hr ↦ by rw [heqs, (hds r hr).deriv],
      fun r hr ↦ by rw [heqs]; exact (hds r hr).deriv ▸ hds r hr⟩
  -- Apply polar-Fourier decomposition of `diskDirichletEnergy g` and prove `prefixMax u ↑ E(g)`.
  have hpolar := diskDirichletEnergy_eq_polar_fourier hdiff
  change dirichletEnergy g = _ at hpolar
  have hsub_p : ∀ p, Set.Icc (aOf p) (bOf p) ⊆ Set.Ioo (0 : ℝ) 1 := fun p r hr ↦
    ⟨(ha_pos p).trans_le hr.1, hr.2.trans_lt (hb_lt p)⟩
  have hint_le_lint : ∀ {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioo 0 1))
      (hnn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f r) (p : ℕ),
      ENNReal.ofReal (∫ r in aOf p..bOf p, f r) ≤
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f r) := fun {f} hf hnn p ↦ by
    have hfi : Integrable f (volume.restrict (Set.Ioc (aOf p) (bOf p))) := by
      have hi : IntervalIntegrable f volume (aOf p) (bOf p) :=
        (hf.mono (by rw [Set.uIcc_of_le (hab p).le]; exact hsub_p p)).intervalIntegrable
      exact hi.1
    rw [intervalIntegral.integral_of_le (hab p).le,
      ofReal_integral_eq_lintegral_ofReal hfi ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun r hr ↦ hnn r (hsub_p p (Set.Ioc_subset_Icc_self hr))))]
    exact lintegral_mono' (Measure.restrict_mono
      (Set.Ioc_subset_Icc_self.trans (hsub_p p)) le_rfl) le_rfl
  have hexhaust : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioo 0 1) →
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f r) →
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f r)) < ⊤ →
      Filter.Tendsto (fun p ↦ ∫ r in aOf p..bOf p, f r) Filter.atTop
        (nhds (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f r)).toReal) := by
    intro f hf hnn hlt
    let Gp : ℕ → ℝ → ℝ≥0∞ := fun p ↦
      (Set.Ioc (aOf p) (bOf p)).indicator fun r ↦ ENNReal.ofReal (f r)
    have hmono : Monotone Gp := fun i j hij r ↦
      Set.indicator_le_indicator_of_subset (fun x hx ↦ by
        have hle : aOf j ≤ aOf i :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 3)
        have hble : bOf i ≤ bOf j := by change 1 - aOf i ≤ 1 - aOf j; linarith
        exact ⟨hle.trans_lt hx.1, hx.2.trans hble⟩)
        (fun _ ↦ zero_le) r
    have hmeas : ∀ p, AEMeasurable (Gp p) volume := fun p ↦
      (aemeasurable_indicator_iff measurableSet_Ioc).mpr <|
        (ENNReal.continuous_ofReal.comp_continuousOn
          (hf.mono (Set.Ioc_subset_Icc_self.trans (hsub_p p)))).aemeasurable measurableSet_Ioc
    have hsup : (fun r ↦ ⨆ p, Gp p r) =
        (Set.Ioo (0 : ℝ) 1).indicator fun r ↦ ENNReal.ofReal (f r) := by
      ext r; by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
      · obtain ⟨p, hp⟩ := exists_nat_gt (max r⁻¹ (1 - r)⁻¹)
        have hp3 : (p : ℝ) < ((p + 3 : ℕ) : ℝ) := by push_cast; linarith
        have hmem : r ∈ Set.Ioc (aOf p) (bOf p) := by
          have h1 : aOf p < r := by
            dsimp [aOf]; rw [one_div, inv_lt_comm₀ (by positivity) hr.1]
            exact (le_max_left _ _).trans_lt (hp.trans hp3)
          have h2 : aOf p < 1 - r := by
            dsimp [aOf]; rw [one_div, inv_lt_comm₀ (by positivity) (sub_pos.mpr hr.2)]
            exact (le_max_right _ _).trans_lt (hp.trans hp3)
          exact ⟨h1, by change r ≤ 1 - aOf p; linarith⟩
        rw [Set.indicator_of_mem hr]
        exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ r)
          (le_iSup_of_le p (by dsimp only [Gp]; rw [Set.indicator_of_mem hmem]))
      · rw [Set.indicator_of_notMem hr]
        simp only [Gp, Set.indicator_of_notMem
          (fun h : r ∈ Set.Ioc _ _ ↦ hr (hsub_p _ (Set.Ioc_subset_Icc_self h))), ciSup_const]
    have hlim_e : Filter.Tendsto (fun p ↦ ∫⁻ r in Set.Ioc (aOf p) (bOf p), ENNReal.ofReal (f r))
        Filter.atTop (nhds (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f r))) := by
      have hl : Filter.Tendsto (fun p ↦ ∫⁻ r, Gp p r) Filter.atTop (nhds (⨆ p, ∫⁻ r, Gp p r)) :=
        tendsto_atTop_iSup fun i j hij ↦ lintegral_mono (hmono hij)
      rw [← lintegral_iSup' hmeas (ae_of_all _ fun r i j hij ↦ hmono hij r), hsup,
        lintegral_indicator isOpen_Ioo.measurableSet] at hl
      simpa only [Gp, lintegral_indicator measurableSet_Ioc] using hl
    have htr := (ENNReal.tendsto_toReal hlt.ne).comp hlim_e
    refine htr.congr fun p ↦ ?_
    have hi : IntervalIntegrable f volume (aOf p) (bOf p) :=
      (hf.mono (by rw [Set.uIcc_of_le (hab p).le]; exact hsub_p p)).intervalIntegrable
    have hfi : Integrable f (volume.restrict (Set.Ioc (aOf p) (bOf p))) := hi.1
    dsimp [Function.comp_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hfi ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun r hr ↦ hnn r (hsub_p p (Set.Ioc_subset_Icc_self hr)))),
      ← intervalIntegral.integral_of_le (hab p).le,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (hab p).le
        fun r hr ↦ hnn r (hsub_p p hr))]
  have hf0_c : ContinuousOn (fun r ↦ r * deriv (radialCosCoeff g 0) r ^ 2) (Set.Ioo 0 1) :=
    continuousOn_id.mul ((hrad_c1 0).1.pow 2)
  have hfc_c : ∀ m : ℕ, ContinuousOn (fun r ↦ r * (deriv (radialCosCoeff g (m + 1)) r ^ 2 +
      (((m + 1 : ℕ) : ℝ) / r) ^ 2 * radialCosCoeff g (m + 1) r ^ 2)) (Set.Ioo 0 1) := fun m ↦ by
    have hcA : ContinuousOn (radialCosCoeff g (m + 1)) (Set.Ioo 0 1) :=
      fun r hr ↦ ((hrad_c1 (m + 1)).2.1 r hr).continuousAt.continuousWithinAt
    exact continuousOn_id.mul (((hrad_c1 (m + 1)).1.pow 2).add
      (((continuousOn_const.div continuousOn_id
        fun _ (hr : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hr.1.ne').pow 2).mul (hcA.pow 2)))
  have hfs_c : ∀ m : ℕ, ContinuousOn (fun r ↦ r * (deriv (radialSinCoeff g (m + 1)) r ^ 2 +
      (((m + 1 : ℕ) : ℝ) / r) ^ 2 * radialSinCoeff g (m + 1) r ^ 2)) (Set.Ioo 0 1) := fun m ↦ by
    have hcB : ContinuousOn (radialSinCoeff g (m + 1)) (Set.Ioo 0 1) :=
      fun r hr ↦ ((hrad_c1 (m + 1)).2.2.2 r hr).continuousAt.continuousWithinAt
    exact continuousOn_id.mul (((hrad_c1 (m + 1)).2.2.1.pow 2).add
      (((continuousOn_const.div continuousOn_id
        fun _ (hr : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hr.1.ne').pow 2).mul (hcB.pow 2)))
  have hu_le : ∀ s, 0 ≤ u s ∧ ENNReal.ofReal (u s) ≤ dirichletEnergy g := fun s ↦ by
    set p := s.unpair.1.unpair.1; set q := s.unpair.1.unpair.2; set N := s.unpair.2
    obtain ⟨h0_nn, h0_le⟩ := (discreteZeroApprox_le_and_tendsto (ha_pos p) (hab p)
      ((hrad_c1 0).1.mono (hsub_p p)) (fun r hr ↦ (hrad_c1 0).2.1 r (hsub_p p hr))).1 q
    have hmc_bd : ∀ m, _ := fun m ↦ (discreteModeApprox_le_and_tendsto (ha_pos p) (hab p)
      ((hrad_c1 (m + 1)).1.mono (hsub_p p))
      (fun r hr ↦ (hrad_c1 (m + 1)).2.1 r (hsub_p p hr)) m).1 q
    have hms_bd : ∀ m, _ := fun m ↦ (discreteModeApprox_le_and_tendsto (ha_pos p) (hab p)
      ((hrad_c1 (m + 1)).2.2.1.mono (hsub_p p))
      (fun r hr ↦ (hrad_c1 (m + 1)).2.2.2 r (hsub_p p hr)) m).1 q
    have hunn : 0 ≤ u s := add_nonneg (mul_nonneg (by norm_num) h0_nn)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦
        add_nonneg (hmc_bd m).1 (hms_bd m).1))
    refine ⟨hunn, ?_⟩
    rw [hpolar]
    dsimp [u]
    rw [ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦
          add_nonneg (hmc_bd m).1 (hms_bd m).1)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun m _ ↦ add_nonneg (hmc_bd m).1 (hms_bd m).1]
    refine add_le_add (mul_le_mul_of_nonneg_left
        ((ENNReal.ofReal_le_ofReal h0_le).trans
          (hint_le_lint hf0_c (fun r hr ↦ mul_nonneg hr.1.le (sq_nonneg _)) p)) zero_le)
      (mul_le_mul_of_nonneg_left ?_ zero_le)
    refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
      (CompleteLattice.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ zero_le)
    rw [ENNReal.ofReal_add (hmc_bd m).1 (hms_bd m).1]
    simp_rw [← Nat.cast_succ]
    exact add_le_add
      ((ENNReal.ofReal_le_ofReal (hmc_bd m).2).trans
        (hint_le_lint (hfc_c m) (fun r hr ↦ mul_nonneg hr.1.le (by positivity)) p))
      ((ENNReal.ofReal_le_ofReal (hms_bd m).2).trans
        (hint_le_lint (hfs_c m) (fun r hr ↦ mul_nonneg hr.1.le (by positivity)) p))
  -- Running prefix max `ζ K = sup_{s ≤ K} u s` is computable, monotone, and converges to
  -- `E(g).toReal`.
  let ζ : ℕ → ℝ := fun K ↦
    (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ u
  have hζ_comp : IsComputableRealSeq ζ := hu_comp.prefixMax
  have hζ_mono : Monotone ζ := fun i j hij ↦
    Finset.sup'_mono u (Finset.range_mono (Nat.succ_le_succ hij))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos i)⟩
  have hζ_le : ∀ K, ζ K ≤ (dirichletEnergy g).toReal := fun K ↦
    Finset.sup'_le _ _ fun s _ ↦ by
      have := ENNReal.toReal_mono hE.ne (hu_le s).2
      rwa [ENNReal.toReal_ofReal (hu_le s).1] at this
  refine ⟨ζ, hζ_comp, hζ_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  -- Finiteness of each polar-Fourier summand from `dirichletEnergy g < ⊤`.
  set I0 := ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r * deriv (radialCosCoeff g 0) r ^ 2)
  let Ic : ℕ → ℝ≥0∞ := fun m ↦ ∫⁻ r in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal (r * (deriv (radialCosCoeff g (m + 1)) r ^ 2 +
      ((m + 1 : ℝ) / r) ^ 2 * radialCosCoeff g (m + 1) r ^ 2))
  let Is : ℕ → ℝ≥0∞ := fun m ↦ ∫⁻ r in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal (r * (deriv (radialSinCoeff g (m + 1)) r ^ 2 +
      ((m + 1 : ℝ) / r) ^ 2 * radialSinCoeff g (m + 1) r ^ 2))
  have hE_fin := hpolar ▸ hE
  rw [ENNReal.add_lt_top] at hE_fin
  have hI0_lt : I0 < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    hE_fin.1.ne (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'])
  have htsum_lt : (∑' m, (Ic m + Is m)) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    hE_fin.2.ne (by
      change ENNReal.ofReal (1 / 2) * (∑' m, (Ic m + Is m)) = ⊤
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'])
  have hIm_lt : ∀ m, Ic m < ⊤ ∧ Is m < ⊤ := fun m ↦ by
    have : Ic m + Is m < ⊤ :=
      (CompleteLattice.summable.le_tsum m fun _ _ ↦ zero_le).trans_lt htsum_lt
    exact ENNReal.add_lt_top.mp this
  have hsum_real : Summable (fun m ↦ (Ic m).toReal + (Is m).toReal) := by
    exact summable_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ by
      have hle : ∑ m ∈ Finset.range N, (Ic m + Is m) ≤ ∑' m, (Ic m + Is m) :=
        CompleteLattice.summable.sum_le_tsum _ fun _ _ ↦ zero_le
      have := ENNReal.toReal_mono htsum_lt.ne hle
      rwa [ENNReal.toReal_sum fun m _ ↦ (ENNReal.add_lt_top.mpr (hIm_lt m)).ne,
        show ∑ m ∈ Finset.range N, (Ic m + Is m).toReal =
          ∑ m ∈ Finset.range N, ((Ic m).toReal + (Is m).toReal) from
          Finset.sum_congr rfl fun m _ ↦ ENNReal.toReal_add (hIm_lt m).1.ne (hIm_lt m).2.ne] at this
  have hE_real : (dirichletEnergy g).toReal =
      (1 / 4 : ℝ) * I0.toReal + (1 / 2 : ℝ) * ∑' m, ((Ic m).toReal + (Is m).toReal) := by
    rw [hpolar, ENNReal.toReal_add hE_fin.1.ne hE_fin.2.ne, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.tsum_toReal_eq fun m ↦ (ENNReal.add_lt_top.mpr (hIm_lt m)).ne]
    congr 2; exact tsum_congr fun m ↦ ENNReal.toReal_add (hIm_lt m).1.ne (hIm_lt m).2.ne
  have htend_range : ∀ (K : ℕ) (F : ℕ → ℕ → ℝ) (L : ℕ → ℝ),
      (∀ m ∈ Finset.range K, Filter.Tendsto (F m) Filter.atTop (nhds (L m))) →
      Filter.Tendsto (fun t ↦ ∑ m ∈ Finset.range K, F m t) Filter.atTop
        (nhds (∑ m ∈ Finset.range K, L m)) := fun K F L hFL ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih fun m hm ↦ hFL m (Finset.mem_range.mpr (Nat.lt_succ_of_lt
        (Finset.mem_range.mp hm)))).add (hFL K (Finset.mem_range.mpr (Nat.lt_succ_self K)))
  -- Step 1: Pick `N` with partial sum within `ε / 3`.
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hsum_real.hasSum.tendsto_sum_nat.const_mul (1 / 2 : ℝ)) (ε / 3) (by positivity)
  have hN_err := (abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)).1
  -- Step 2: Pick `p` so integrals on `[aOf p, bOf p]` approximate `I0` and `Ic m, Is m` (`m < N`)
  -- within `ε / 3`.
  have hp_lim : Filter.Tendsto (fun p ↦
      (1 / 4 : ℝ) * (∫ r in aOf p..bOf p, r * deriv (radialCosCoeff g 0) r ^ 2) +
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range N,
        ((∫ r in aOf p..bOf p, r * (deriv (radialCosCoeff g (m + 1)) r ^ 2 +
            (((m + 1 : ℕ) : ℝ) / r) ^ 2 * radialCosCoeff g (m + 1) r ^ 2)) +
          (∫ r in aOf p..bOf p, r * (deriv (radialSinCoeff g (m + 1)) r ^ 2 +
            (((m + 1 : ℕ) : ℝ) / r) ^ 2 * radialSinCoeff g (m + 1) r ^ 2))))
      Filter.atTop
      (nhds ((1 / 4 : ℝ) * I0.toReal +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, ((Ic m).toReal + (Is m).toReal))) := by
    refine ((hexhaust hf0_c (fun r hr ↦ mul_nonneg hr.1.le (sq_nonneg _)) hI0_lt).const_mul _).add
      ((htend_range N _ _ fun m _ ↦ ?_).const_mul _)
    have hc_l := hexhaust (hfc_c m) (fun r hr ↦ mul_nonneg hr.1.le (by positivity))
      (by simpa [Ic, Nat.cast_succ] using (hIm_lt m).1)
    have hs_l := hexhaust (hfs_c m) (fun r hr ↦ mul_nonneg hr.1.le (by positivity))
      (by simpa [Is, Nat.cast_succ] using (hIm_lt m).2)
    simpa [Ic, Is, Nat.cast_succ] using hc_l.add hs_l
  obtain ⟨p, hp⟩ := Metric.tendsto_atTop.mp hp_lim (ε / 3) (by positivity)
  have hp_err := (abs_lt.mp (by simpa [Real.dist_eq] using hp p le_rfl)).1
  -- Step 3: For this `p`, pick `q` so `u (pair (pair p q) N)` is within `ε / 3` of the `[a_p, b_p]`
  -- sum.
  have hq_lim : Filter.Tendsto (fun q ↦ u (Nat.pair (Nat.pair p q) N)) Filter.atTop
      (nhds ((1 / 4 : ℝ) * (∫ r in aOf p..bOf p, r * deriv (radialCosCoeff g 0) r ^ 2) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range N,
          ((∫ r in aOf p..bOf p, r * (deriv (radialCosCoeff g (m + 1)) r ^ 2 +
              (((m + 1 : ℕ) : ℝ) / r) ^ 2 * radialCosCoeff g (m + 1) r ^ 2)) +
            (∫ r in aOf p..bOf p, r * (deriv (radialSinCoeff g (m + 1)) r ^ 2 +
              (((m + 1 : ℕ) : ℝ) / r) ^ 2 * radialSinCoeff g (m + 1) r ^ 2))))) := by
    have h0 := (discreteZeroApprox_le_and_tendsto (ha_pos p) (hab p)
      ((hrad_c1 0).1.mono (hsub_p p)) fun r hr ↦ (hrad_c1 0).2.1 r (hsub_p p hr)).2
    have hsum := htend_range N _ _ fun m _ ↦
      ((discreteModeApprox_le_and_tendsto (ha_pos p) (hab p)
          ((hrad_c1 (m + 1)).1.mono (hsub_p p))
          (fun r hr ↦ (hrad_c1 (m + 1)).2.1 r (hsub_p p hr)) m).2).add
        ((discreteModeApprox_le_and_tendsto (ha_pos p) (hab p)
          ((hrad_c1 (m + 1)).2.2.1.mono (hsub_p p))
          (fun r hr ↦ (hrad_c1 (m + 1)).2.2.2 r (hsub_p p hr)) m).2)
    simpa [u, Nat.unpair_pair] using (h0.const_mul (1 / 4 : ℝ)).add (hsum.const_mul (1 / 2 : ℝ))
  obtain ⟨q, hq⟩ := Metric.tendsto_atTop.mp hq_lim (ε / 3) (by positivity)
  have hq_err := (abs_lt.mp (by simpa [Real.dist_eq] using hq q le_rfl)).1
  set s₀ := Nat.pair (Nat.pair p q) N
  refine ⟨s₀, fun K hK ↦ ?_⟩
  have hus_le : u s₀ ≤ ζ K :=
    Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_of_le hK))
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith [hE_real, hN_err, hp_err, hq_err, hus_le],
    by linarith [hζ_le K, hε]⟩

end

end Papers.arxiv_2601_06954
