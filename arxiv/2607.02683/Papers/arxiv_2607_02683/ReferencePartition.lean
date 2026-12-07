module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2607_02683.Defs
public import Papers.arxiv_2607_02683.Structure

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Reference Partition and Uniform Cell Mass Bound

Mixture KL bound (Eq. `\label{eq:mixture_bound}`), binomial-to-binary KL tensorization identity
$D(P_{Y \mid X}(\cdot \mid p) \Vert P_{Y \mid X}(\cdot \mid q)) = n d(p \Vert q)$, measurable-set
capacity-achieving mass bound (Proposition `\label{prop:bounds_on_Sets}`, Eqs. (98)–(102)),
Rooij–Grünwald sine-squared binary KL local quadratic bound (Eq. `\label{eq:rooij_cell_bound}`),
and the uniform arcsine-partition cell mass bound (Lemma `\label{lem:reference_partition}`,
Eq. `\label{eq:uniform_cell_mass_bound}`) for Favano, Baniasadi, Zieder, Barletta, and Dytso
(`arXiv:2607.02683v2`, Section VI-H), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_02683

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

/-! ### 1. Mixture KL inequality and binomial-to-binary KL identity -/

/-- **Equation (`\label{eq:mixture_bound}`, binary mixture form)**: for probability measures `P`,
`Q₁`, `Q₂` and weights `w + b = 1` with `0 < w`,
$D(P \Vert w Q_1 + b Q_2) \le D(P \Vert Q_1) + \log(1 / w)$. -/
theorem klDiv_le_add_neg_log_of_smul_add {α : Type*} [MeasurableSpace α]
    (P Q₁ Q₂ : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q₂] {w b : ℝ≥0} (hw : 0 < w) (hwb : w + b = 1) :
    klDiv P ((w : ℝ≥0∞) • Q₁ + (b : ℝ≥0∞) • Q₂) ≤
      klDiv P Q₁ + ENNReal.ofReal (-Real.log (w : ℝ)) := by
  by_cases htop : klDiv P Q₁ = ⊤
  · rw [htop, top_add]; exact le_top
  obtain ⟨hPQ₁, hInt⟩ := klDiv_ne_top_iff.mp htop
  have hw_pos : (0 : ℝ) < (w : ℝ) := hw
  have hw_le_one : (w : ℝ) ≤ 1 := by
    have : (w : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hwb
    linarith [b.coe_nonneg]
  have hb_eq : (b : ℝ) = 1 - (w : ℝ) := by
    have : (w : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hwb
    linarith
  have hP_decomp : w • (w⁻¹ • P) + b • (0 : Measure α) = P := by
    rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  have hconv := klDiv_smul_add_smul_le_add (μ₁ := w⁻¹ • P) (μ₂ := 0) (ν₁ := Q₁) (ν₂ := Q₂) hwb
  rw [hP_decomp] at hconv
  have hterm1 : (w : ℝ≥0∞) * klDiv (w⁻¹ • P) Q₁ = klDiv P ((w : ℝ≥0∞) • Q₁) := by
    rw [← klDiv_smul_right_eq_smul_left (μ := P) (ν := Q₁) hw.ne', ENNReal.smul_def]
  have hterm2 : (b : ℝ≥0∞) * klDiv (0 : Measure α) Q₂ = (b : ℝ≥0∞) := by
    rw [klDiv_zero_left, measure_univ, mul_one]
  have hPQw : P ≪ ((w : ℝ≥0∞) • Q₁) := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.coe_eq_zero] at hs
    exact hPQ₁ (hs.resolve_left hw.ne')
  have hIntw : Integrable (llr P ((w : ℝ≥0∞) • Q₁)) P := by
    have hae : llr P ((w : ℝ≥0∞) • Q₁) =ᵐ[P] fun x ↦ llr P Q₁ x - Real.log (w : ℝ) := by
      simpa using llr_smul_nnreal_right hPQ₁ w hw.ne'
    exact (hInt.sub (integrable_const (Real.log (w : ℝ)))).congr hae.symm
  have hfinw : klDiv P ((w : ℝ≥0∞) • Q₁) ≠ ⊤ := klDiv_ne_top hPQw hIntw
  have hrealw : (klDiv P ((w : ℝ≥0∞) • Q₁)).toReal =
      (klDiv P Q₁).toReal + ((w : ℝ) - 1) - Real.log (w : ℝ) := by
    have h := toReal_klDiv_smul_right hPQ₁ hInt hw.ne'
    simpa only [ENNReal.smul_def, probReal_univ, mul_one] using h
  have hsum_eq : klDiv P ((w : ℝ≥0∞) • Q₁) + (b : ℝ≥0∞) =
      klDiv P Q₁ + ENNReal.ofReal (-Real.log (w : ℝ)) := by
    have h1 : klDiv P ((w : ℝ≥0∞) • Q₁) = ENNReal.ofReal ((klDiv P Q₁).toReal +
        ((w : ℝ) - 1) - Real.log (w : ℝ)) := by
      rw [← ENNReal.ofReal_toReal hfinw, hrealw]
    have h2 : (b : ℝ≥0∞) = ENNReal.ofReal (1 - (w : ℝ)) := by
      rw [← hb_eq, ENNReal.ofReal_coe_nnreal]
    have hnn1 : 0 ≤ (klDiv P Q₁).toReal + ((w : ℝ) - 1) - Real.log (w : ℝ) := by
      rw [← hrealw]; exact ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ 1 - (w : ℝ) := sub_nonneg.mpr hw_le_one
    have hneglog : 0 ≤ -Real.log (w : ℝ) := neg_nonneg.mpr (Real.log_nonpos hw_pos.le hw_le_one)
    rw [h1, h2, ← ENNReal.ofReal_add hnn1 hnn2,
      show (klDiv P Q₁).toReal + ((w : ℝ) - 1) - Real.log (w : ℝ) + (1 - (w : ℝ)) =
        (klDiv P Q₁).toReal + (-Real.log (w : ℝ)) by ring,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hneglog, ENNReal.ofReal_toReal htop]
  calc klDiv P ((w : ℝ≥0∞) • Q₁ + (b : ℝ≥0∞) • Q₂)
      = klDiv P (w • Q₁ + b • Q₂) := by simp only [ENNReal.smul_def]
    _ ≤ (w : ℝ≥0∞) * klDiv (w⁻¹ • P) Q₁ + (b : ℝ≥0∞) * klDiv 0 Q₂ := hconv
    _ = klDiv P ((w : ℝ≥0∞) • Q₁) + (b : ℝ≥0∞) := by rw [hterm1, hterm2]
    _ = klDiv P Q₁ + ENNReal.ofReal (-Real.log (w : ℝ)) := hsum_eq

/-- **Equation (`\label{eq:mixture_bound}`, finite-sum form)**: for any convex combination
$Q = \sum_{j \in s} w_j Q_j$ of probability measures and `i ∈ s` with `0 < w i`,
$D(P \Vert Q) \le D(P \Vert Q_i) + \log(1 / w_i)$. -/
theorem klDiv_le_add_neg_log_of_finset_sum {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ j ∈ s, w j = 1) (P : Measure α) (Q : ι → Measure α)
    [IsProbabilityMeasure P] [∀ j, IsProbabilityMeasure (Q j)] {i : ι} (hi : i ∈ s)
    (hwi : 0 < w i) :
    klDiv P (∑ j ∈ s, (w j : ℝ≥0∞) • Q j) ≤
      klDiv P (Q i) + ENNReal.ofReal (-Real.log (w i : ℝ)) := by
  classical
  have hsum_split : ∑ j ∈ s, w j = w i + ∑ j ∈ s.erase i, w j :=
    (Finset.add_sum_erase s w hi).symm
  set b : ℝ≥0 := ∑ j ∈ s.erase i, w j
  have hwb : w i + b = 1 := hsum_split.symm.trans hw
  have hmeas_split : ∑ j ∈ s, (w j : ℝ≥0∞) • Q j =
      (w i : ℝ≥0∞) • Q i + ∑ j ∈ s.erase i, (w j : ℝ≥0∞) • Q j :=
    (Finset.add_sum_erase s (fun j ↦ (w j : ℝ≥0∞) • Q j) hi).symm
  by_cases hb0 : b = 0
  · have hzero : ∀ j ∈ s.erase i, w j = 0 := fun j hj ↦ Finset.sum_eq_zero_iff.mp hb0 j hj
    have hrest : ∑ j ∈ s.erase i, (w j : ℝ≥0∞) • Q j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero j hj, ENNReal.coe_zero, zero_smul]
    have hwi1 : w i = 1 := by rw [hb0, add_zero] at hwb; exact hwb
    rw [hmeas_split, hrest, add_zero, hwi1, ENNReal.coe_one, one_smul, NNReal.coe_one,
      Real.log_one, neg_zero, ENNReal.ofReal_zero, add_zero]
  · have hb_pos : 0 < b := pos_iff_ne_zero.mpr hb0
    let Q₂ : Measure α := ∑ j ∈ s.erase i, ((b⁻¹ * w j : ℝ≥0) : ℝ≥0∞) • Q j
    have hQ₂_prob : IsProbabilityMeasure Q₂ := ⟨by
      simp only [Q₂, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      have hcast : ∑ j ∈ s.erase i, ((b⁻¹ * w j : ℝ≥0) : ℝ≥0∞) =
          ((∑ j ∈ s.erase i, b⁻¹ * w j : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      rw [hcast, ← Finset.mul_sum, show ∑ j ∈ s.erase i, w j = b from rfl,
        inv_mul_cancel₀ hb0, ENNReal.coe_one]⟩
    have hbQ₂ : (b : ℝ≥0∞) • Q₂ = ∑ j ∈ s.erase i, (w j : ℝ≥0∞) • Q j := by
      simp only [Q₂, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← ENNReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    rw [hmeas_split, ← hbQ₂]
    exact klDiv_le_add_neg_log_of_smul_add P (Q i) Q₂ hwi hwb

private lemma sum_binomialKernel_real_id (n : ℕ) (x : unitInterval) :
    ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} * (y : ℝ) = (n : ℝ) * (x : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [show Finset.Iic 0 = {0} by ext; simp]; simp
  have hbij : ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} * (y : ℝ) =
      ∑ k ∈ Finset.Iic (n - 1), (n : ℝ) * (x : ℝ) * (binomialKernel (n - 1) x).real {k} := by
    rw [show Finset.Iic n = insert 0 (Finset.Icc 1 n) by ext; simp; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, mul_zero, zero_add]
    refine Finset.sum_nbij' (fun y ↦ y - 1) (fun k ↦ k + 1)
      (fun y hy ↦ Finset.mem_Iic.mpr (by have := Finset.mem_Icc.mp hy; omega))
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Iic.mp hk; omega⟩)
      (fun y hy ↦ by have := Finset.mem_Icc.mp hy; omega) (fun k _ ↦ by omega) fun y hy ↦ ?_
    have hyb := Finset.mem_Icc.mp hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [show k + 1 - 1 = k by omega, show m + 1 - 1 = m by omega,
      binomialKernel_real_singleton, binomialKernel_real_singleton, Nat.succ_sub_succ_eq_sub,
      pow_succ (x : ℝ) k]
    have hch : (((m + 1).choose (k + 1) : ℝ)) * ((k : ℝ) + 1) =
        ((m : ℝ) + 1) * (m.choose k : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
    push_cast
    linear_combination (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (m - k) * (x : ℝ) * hch
  rw [hbij, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.Iic (n - 1), (binomialKernel (n - 1) x).real {k} = 1 := by
    simpa only [binomialOutput_dirac] using
      sum_Iic_binomialOutput_real_singleton (n - 1) (Measure.dirac x)
  rw [h1, mul_one]

/-- Exact tensorization identity for binomial relative entropy:
$D(P_{Y \mid X}(\cdot \mid p) \Vert P_{Y \mid X}(\cdot \mid q)) = n \, d(p \Vert q)$
for all `n : ℕ` and `p, q ∈ [0, 1]`. -/
theorem klDiv_binomialKernel_eq_mul_binaryKL (n : ℕ) (p q : unitInterval) :
    klDiv (binomialKernel n p) (binomialKernel n q) = (n : ℝ≥0∞) * binaryKL p q := by
  rw [← infoDensityENNReal_def]
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 (r : unitInterval) : binomialKernel 0 r = Measure.dirac 0 :=
      Measure.ext_of_singleton fun y ↦ by
        rw [binomialKernel_singleton, Measure.dirac_apply' _ (measurableSet_singleton y)]
        rcases eq_or_ne y 0 with rfl | hy
        · simp
        · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hy), hy]
    rw [infoDensityENNReal_def, h0 p, h0 q, klDiv_self, Nat.cast_zero, zero_mul]
  rcases eq_or_lt_of_le (unitInterval.nonneg q) with hq0 | hq0
  · have hq_eq : q = 0 := Subtype.ext hq0.symm
    subst hq_eq
    rw [binaryKL_zero_right]
    by_cases hp : p = 0
    · subst hp; simp [infoDensityENNReal_def]
    · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne (unitInterval.nonneg p)
        (fun h ↦ hp (Subtype.ext h.symm))
      have htop : infoDensityENNReal n p (binomialKernel n 0) = ⊤ := by
        rw [← not_ne_iff, infoDensityENNReal_ne_top_iff]
        intro hall
        have hbn : binomialKernel n p {n} ≠ 0 := by
          rw [binomialKernel_singleton]
          exact (ENNReal.ofReal_pos.mpr (by simpa using pow_pos hp_pos n)).ne'
        have h0n : binomialKernel n 0 {n} = 0 := by
          rw [binomialKernel_zero_right, Measure.dirac_apply' _ (measurableSet_singleton n)]
          simp [hn]
        exact absurd h0n (hall n le_rfl hbn)
      rw [ite_eq_right hp, htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr hn)]
  · rcases eq_or_lt_of_le (unitInterval.le_one q) with hq1 | hq1
    · have hq_eq : q = 1 := Subtype.ext hq1
      subst hq_eq
      rw [binaryKL_one_right]
      by_cases hp : p = 1
      · subst hp; simp [infoDensityENNReal_def]
      · have hp1_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne (unitInterval.le_one p)
          fun h ↦ hp (Subtype.ext h))
        have htop : infoDensityENNReal n p (binomialKernel n 1) = ⊤ := by
          rw [← not_ne_iff, infoDensityENNReal_ne_top_iff]
          intro hall
          have hb0 : binomialKernel n p {0} ≠ 0 := by
            rw [binomialKernel_singleton]
            exact (ENNReal.ofReal_pos.mpr (by simpa using pow_pos hp1_pos n)).ne'
          have h10 : binomialKernel n 1 {0} = 0 := by
            rw [binomialKernel_one_right, Measure.dirac_apply' _ (measurableSet_singleton 0)]
            simp [Ne.symm hn]
          exact absurd h10 (hall 0 (Nat.zero_le n) hb0)
        rw [ite_eq_right hp, htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr hn)]
    · have hq_ne {y : ℕ} (hy : y ≤ n) : binomialKernel n q {y} ≠ 0 := by
        rw [binomialKernel_singleton]
        exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hy))
          (pow_pos hq0 y)) (pow_pos (sub_pos.mpr hq1) (n - y)))).ne'
      have hfin : infoDensityENNReal n p (binomialKernel n q) ≠ ⊤ :=
        infoDensityENNReal_ne_top_iff.mpr fun _ hy _ ↦ hq_ne hy
      have hbinKL := binaryKL_of_pos_of_lt_one p hq0 hq1
      rw [← ENNReal.ofReal_toReal hfin, ← infoDensity_def, hbinKL,
        show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by simp,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      rw [infoDensity_eq_sum p fun _ hy ↦ hq_ne hy]
      rcases eq_or_lt_of_le (unitInterval.nonneg p) with hp0 | hp0
      · have hp_eq : p = 0 := Subtype.ext hp0.symm
        subst hp_eq
        have hsum : ∑ y ∈ Finset.Iic n, (binomialKernel n 0).real {y} *
            Real.log ((binomialKernel n 0).real {y} / (binomialKernel n q).real {y}) =
            Real.log (1 / (1 - (q : ℝ)) ^ n) := by
          rw [Finset.sum_eq_single 0 (fun y _ hy0 ↦ by
            rw [binomialKernel_zero_right, Measure.real,
              Measure.dirac_apply' _ (measurableSet_singleton y)]
            simp [hy0]) (by simp)]
          rw [binomialKernel_zero_right, Measure.real,
            Measure.dirac_apply_of_mem (mem_singleton 0), ENNReal.toReal_one, one_mul,
            binomialKernel_real_singleton]
          simp
        rw [hsum]; simp [one_div, Real.log_inv, Real.log_pow]
      · rcases eq_or_lt_of_le (unitInterval.le_one p) with hp1 | hp1
        · have hp_eq : p = 1 := Subtype.ext hp1
          subst hp_eq
          have hsum : ∑ y ∈ Finset.Iic n, (binomialKernel n 1).real {y} *
              Real.log ((binomialKernel n 1).real {y} / (binomialKernel n q).real {y}) =
              Real.log (1 / (q : ℝ) ^ n) := by
            rw [Finset.sum_eq_single n (fun y _ hyn ↦ by
              rw [binomialKernel_one_right, Measure.real,
                Measure.dirac_apply' _ (measurableSet_singleton y)]
              simp [hyn]) (by simp)]
            rw [binomialKernel_one_right, Measure.real,
              Measure.dirac_apply_of_mem (mem_singleton n), ENNReal.toReal_one, one_mul,
              binomialKernel_real_singleton]
            simp
          rw [hsum]; simp [one_div, Real.log_inv, Real.log_pow]
        · have hp1' : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
          have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
          have hterm (y : ℕ) (hy : y ∈ Finset.Iic n) :
              (binomialKernel n p).real {y} *
                Real.log ((binomialKernel n p).real {y} / (binomialKernel n q).real {y}) =
                (binomialKernel n p).real {y} * ((y : ℝ) * Real.log ((p : ℝ) / q) +
                  ((n : ℝ) - y) * Real.log ((1 - (p : ℝ)) / (1 - q))) := by
            have hy_le := Finset.mem_Iic.mp hy
            have hc : (n.choose y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hy_le).ne'
            rw [binomialKernel_real_singleton, binomialKernel_real_singleton]
            have hdiv : ((n.choose y : ℝ) * (p : ℝ) ^ y * (1 - (p : ℝ)) ^ (n - y)) /
                ((n.choose y : ℝ) * (q : ℝ) ^ y * (1 - (q : ℝ)) ^ (n - y)) =
                ((p : ℝ) / q) ^ y * ((1 - (p : ℝ)) / (1 - q)) ^ (n - y) := by
              rw [div_pow, div_pow]; field_simp [hc, hq0.ne', hq1'.ne']
            rw [hdiv, Real.log_mul (pow_pos (div_pos hp0 hq0) y).ne'
              (pow_pos (div_pos hp1' hq1') _).ne', Real.log_pow, Real.log_pow, Nat.cast_sub hy_le]
          rw [Finset.sum_congr rfl hterm]
          have hprob : ∑ y ∈ Finset.Iic n, (binomialKernel n p).real {y} = 1 := by
            simpa only [binomialOutput_dirac] using
              sum_Iic_binomialOutput_real_singleton n (Measure.dirac p)
          have hmean := sum_binomialKernel_real_id n p
          have hcomp : ∑ y ∈ Finset.Iic n, (binomialKernel n p).real {y} *
              ((y : ℝ) * Real.log ((p : ℝ) / q) +
                ((n : ℝ) - y) * Real.log ((1 - (p : ℝ)) / (1 - q))) =
              (∑ y ∈ Finset.Iic n, (binomialKernel n p).real {y} * y) * Real.log ((p : ℝ) / q) +
                ((n : ℝ) * (∑ y ∈ Finset.Iic n, (binomialKernel n p).real {y}) -
                  ∑ y ∈ Finset.Iic n, (binomialKernel n p).real {y} * y) *
                  Real.log ((1 - (p : ℝ)) / (1 - q)) := by
            calc ∑ y ∈ Finset.Iic n, (binomialKernel n p).real {y} *
                ((y : ℝ) * Real.log ((p : ℝ) / q) +
                  ((n : ℝ) - y) * Real.log ((1 - (p : ℝ)) / (1 - q)))
                = ∑ y ∈ Finset.Iic n, (((binomialKernel n p).real {y} * (y : ℝ)) *
                    Real.log ((p : ℝ) / q) +
                    ((n : ℝ) * (binomialKernel n p).real {y} -
                      (binomialKernel n p).real {y} * (y : ℝ)) *
                      Real.log ((1 - (p : ℝ)) / (1 - q))) := by
                  refine Finset.sum_congr rfl fun y _ ↦ by ring
              _ = _ := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
                    Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hcomp, hprob, hmean]; ring

/-! ### 2. Capacity-achieving mass bound on measurable sets (`prop:bounds_on_Sets`) -/

/-- **Proposition (`\label{prop:bounds_on_Sets}`, `ℝ≥0∞` kernel-KL form, Eq. (101))**:
for measurable `A ⊆ [0, 1]` with `0 < (optimalInput n).real A` and
`xA ∈ A ∩ (optimalInput n).support`,
`ENNReal.ofReal (binomialCapacity n) ≤ (⨆ x : A, klDiv (binomialKernel n xA) (binomialKernel n x))`
`+ ENNReal.ofReal (-Real.log ((optimalInput n).real A))`. -/
theorem ennreal_binomialCapacity_le_iSup_klDiv_add_neg_log {n : ℕ} {A : Set unitInterval}
    (hA : MeasurableSet A) (hA_pos : 0 < (optimalInput n).real A) {xA : unitInterval}
    (hxA_supp : xA ∈ (optimalInput n).support) :
    ENNReal.ofReal (binomialCapacity n) ≤
      (⨆ x : A, klDiv (binomialKernel n xA) (binomialKernel n x.1)) +
        ENNReal.ofReal (-Real.log ((optimalInput n).real A)) := by
  have hkkt := (isCAID_iff_kkt_ennreal.mp (isCAID_optimalInput n)).2 xA hxA_supp
  rw [infoDensityENNReal_def, binomialOutput_optimalInput] at hkkt
  set pA : ℝ≥0 := ⟨(optimalInput n).real A, measureReal_nonneg⟩
  have hpA_pos : 0 < pA := hA_pos
  have hpA_le : pA ≤ 1 := show (optimalInput n).real A ≤ 1 from measureReal_le_one
  set qA : ℝ≥0 := 1 - pA
  have hpq : pA + qA = 1 := add_tsub_cancel_of_le hpA_le
  let μ₁ : Measure unitInterval := pA⁻¹ • (optimalInput n).restrict A
  let μ₂ : Measure unitInterval :=
    if qA = 0 then Measure.dirac xA else qA⁻¹ • (optimalInput n).restrict Aᶜ
  have hpA_eq : (optimalInput n) A = (pA : ℝ≥0∞) := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_coe_nnreal
  have hμ₁_univ : μ₁ univ = 1 := by
    dsimp only [μ₁]
    rw [ENNReal.smul_def, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, hpA_eq, ENNReal.coe_inv hpA_pos.ne',
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hpA_pos.ne') ENNReal.coe_ne_top]
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨hμ₁_univ⟩
  have hμ₂_prob : IsProbabilityMeasure μ₂ := by
    by_cases hq : qA = 0
    · dsimp [μ₂]; rw [ite_eq_left hq]; infer_instance
    · refine ⟨?_⟩
      dsimp [μ₂]
      rw [ite_eq_right hq, ENNReal.smul_def, smul_apply,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
      have hAc : (optimalInput n) Aᶜ = (qA : ℝ≥0∞) := by
        rw [measure_compl hA (measure_ne_top _ _), measure_univ, hpA_eq,
          show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_sub]
      rw [hAc, ENNReal.coe_inv hq, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hq)
        ENNReal.coe_ne_top]
  have hdecomp : optimalInput n = (pA : ℝ≥0∞) • μ₁ + (qA : ℝ≥0∞) • μ₂ := by
    have hsm1 : (pA : ℝ≥0∞) • μ₁ = (optimalInput n).restrict A := by
      dsimp [μ₁]; rw [smul_smul, mul_inv_cancel₀ hpA_pos.ne', one_smul]
    have hsm2 : (qA : ℝ≥0∞) • μ₂ = (optimalInput n).restrict Aᶜ := by
      by_cases hq : qA = 0
      · have hAc0 : (optimalInput n) Aᶜ = 0 := by
          rw [measure_compl hA (measure_ne_top _ _), measure_univ, hpA_eq]
          have hp1 : pA = 1 := by rw [hq, add_zero] at hpq; exact hpq
          rw [hp1, ENNReal.coe_one, tsub_self]
        dsimp [μ₂]
        rw [ite_eq_left hq, hq, zero_smul, Measure.restrict_eq_zero.mpr hAc0]
      · dsimp [μ₂]; rw [ite_eq_right hq, smul_smul, mul_inv_cancel₀ hq, one_smul]
    rw [hsm1, hsm2, Measure.restrict_add_restrict_compl hA]
  have hout_decomp : optimalOutput n =
      (pA : ℝ≥0∞) • binomialOutput n μ₁ + (qA : ℝ≥0∞) • binomialOutput n μ₂ := by
    conv_lhs => rw [← binomialOutput_optimalInput n, hdecomp]
    rw [binomialOutput_add, binomialOutput_smul, binomialOutput_smul]
  have hmix := klDiv_le_add_neg_log_of_smul_add (binomialKernel n xA)
    (binomialOutput n μ₁) (binomialOutput n μ₂) hpA_pos hpq
  rw [← hout_decomp, hkkt] at hmix
  have hcomp : klDiv (binomialKernel n xA) (binomialOutput n μ₁) ≤
      ∫⁻ x : unitInterval, klDiv (binomialKernel n xA) (binomialKernel n x) ∂μ₁ := by
    have hconst : (Kernel.const unitInterval (binomialKernel n xA)) ∘ₘ μ₁ =
        binomialKernel n xA := by
      change μ₁.bind (fun _ ↦ binomialKernel n xA) = binomialKernel n xA
      rw [Measure.bind_const, measure_univ, one_smul]
    simpa only [hconst, ← binomialOutput_def, Kernel.const_apply] using
      klDiv_comp_same_le_lintegral (μ := μ₁)
        (κ := Kernel.const unitInterval (binomialKernel n xA)) (η := binomialKernel n)
  have hae_A : ∀ᵐ x ∂μ₁, x ∈ A := by
    rw [ae_iff]; dsimp only [μ₁]
    rw [ENNReal.smul_def, smul_apply, show {a | a ∉ A} = Aᶜ from rfl,
      Measure.restrict_apply hA.compl, compl_inter_self, measure_empty, smul_eq_mul, mul_zero]
  have hsup : ∫⁻ x : unitInterval, klDiv (binomialKernel n xA) (binomialKernel n x) ∂μ₁ ≤
      ⨆ x : A, klDiv (binomialKernel n xA) (binomialKernel n x.1) := by
    have hmono : ∫⁻ x : unitInterval, klDiv (binomialKernel n xA) (binomialKernel n x) ∂μ₁ ≤
        ∫⁻ _ : unitInterval, ⨆ x : A, klDiv (binomialKernel n xA) (binomialKernel n x.1) ∂μ₁ := by
      refine lintegral_mono_ae (hae_A.mono fun x hx ↦ ?_)
      exact le_iSup (fun y : A ↦ klDiv (binomialKernel n xA) (binomialKernel n y.1)) ⟨x, hx⟩
    simpa [lintegral_const, measure_univ] using hmono
  exact hmix.trans (add_le_add_left (hcomp.trans hsup) _)

/-- **Proposition (`\label{prop:bounds_on_Sets}`, `ℝ≥0∞` binary-KL form, Eq. (102))**:
for measurable `A ⊆ [0, 1]` with `0 < (optimalInput n).real A` and
`xA ∈ (optimalInput n).support`,
`ENNReal.ofReal (binomialCapacity n) ≤ (n : ℝ≥0∞) * (⨆ x : A, binaryKL xA x)`
`+ ENNReal.ofReal (-Real.log ((optimalInput n).real A))`. -/
theorem ennreal_binomialCapacity_le_mul_iSup_binaryKL_add_neg_log {n : ℕ} {A : Set unitInterval}
    (hA : MeasurableSet A) (hA_pos : 0 < (optimalInput n).real A) {xA : unitInterval}
    (hxA_supp : xA ∈ (optimalInput n).support) :
    ENNReal.ofReal (binomialCapacity n) ≤
      (n : ℝ≥0∞) * (⨆ x : A, binaryKL xA x.1) +
        ENNReal.ofReal (-Real.log ((optimalInput n).real A)) := by
  refine (ennreal_binomialCapacity_le_iSup_klDiv_add_neg_log hA hA_pos hxA_supp).trans
    (add_le_add_left (iSup_le fun x ↦ ?_) _)
  rw [klDiv_binomialKernel_eq_mul_binaryKL]
  exact mul_le_mul_of_nonneg_left (le_iSup (fun y : A ↦ binaryKL xA y.1) x) bot_le

/-- Witness-bound real form of Proposition `\label{prop:bounds_on_Sets}`: if `binaryKL xA x ≤ M`
(`M ≥ 0`) for all `x ∈ A` with `xA ∈ (optimalInput n).support`, then
$(P_{X^\star})(A) \le \exp(n M - C(n))$. -/
theorem optimalInput_real_le_exp_sub_of_binaryKL_le {n : ℕ} {A : Set unitInterval}
    (hA : MeasurableSet A) {xA : unitInterval} (hxA_supp : xA ∈ (optimalInput n).support)
    {M : ℝ} (hM_nn : 0 ≤ M) (hbound : ∀ x ∈ A, binaryKL xA x ≤ ENNReal.ofReal M) :
    (optimalInput n).real A ≤ Real.exp ((n : ℝ) * M - binomialCapacity n) := by
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ (optimalInput n).real A) with hA0 | hA_pos
  · rw [← hA0]; exact (Real.exp_pos _).le
  have h1 := ennreal_binomialCapacity_le_mul_iSup_binaryKL_add_neg_log hA hA_pos hxA_supp
  have hsup : ⨆ x : A, binaryKL xA x.1 ≤ ENNReal.ofReal M := iSup_le fun x ↦ hbound x.1 x.2
  have h2 : ENNReal.ofReal (binomialCapacity n) ≤
      ENNReal.ofReal ((n : ℝ) * M) + ENNReal.ofReal (-Real.log ((optimalInput n).real A)) := by
    refine h1.trans (add_le_add_left ?_ _)
    calc (n : ℝ≥0∞) * ⨆ x : A, binaryKL xA x.1
        ≤ (n : ℝ≥0∞) * ENNReal.ofReal M := mul_le_mul_of_nonneg_left hsup bot_le
      _ = ENNReal.ofReal ((n : ℝ) * M) := by
          rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  have hneglog : 0 ≤ -Real.log ((optimalInput n).real A) :=
    neg_nonneg.mpr (Real.log_nonpos hA_pos.le measureReal_le_one)
  rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hM_nn) hneglog,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hM_nn) hneglog)] at h2
  have hlog : Real.log ((optimalInput n).real A) ≤ (n : ℝ) * M - binomialCapacity n := by linarith
  calc (optimalInput n).real A
      = Real.exp (Real.log ((optimalInput n).real A)) := (Real.exp_log hA_pos).symm
    _ ≤ Real.exp ((n : ℝ) * M - binomialCapacity n) := Real.exp_le_exp.mpr hlog

/-- **Proposition (`\label{prop:bounds_on_Sets}`, Eqs. (98)–(102))**: for measurable `A ⊆ [0, 1]`
and `xA ∈ A ∩ (optimalInput n).support`, assuming finite `binaryKL xA x` on `A` (with bounded
supremum), $(P_{X^\star})(A) \le \exp(n \sup_{x \in A} d(x_A \Vert x) - C(n))$. -/
theorem optimalInput_real_le_exp_iSup_binaryKL_sub {n : ℕ} {A : Set unitInterval}
    (hA : MeasurableSet A) {xA : unitInterval} (hxA_mem : xA ∈ A)
    (hxA_supp : xA ∈ (optimalInput n).support) (hfin : ∀ x ∈ A, binaryKL xA x ≠ ⊤)
    (hbdd : BddAbove (Set.range fun x : A ↦ (binaryKL xA x.1).toReal)) :
    (optimalInput n).real A ≤
      Real.exp ((n : ℝ) * (⨆ x : A, (binaryKL xA x.1).toReal) - binomialCapacity n) := by
  have hsup_nn : 0 ≤ ⨆ x : A, (binaryKL xA x.1).toReal :=
    le_ciSup_of_le hbdd ⟨xA, hxA_mem⟩ ENNReal.toReal_nonneg
  refine optimalInput_real_le_exp_sub_of_binaryKL_le hA hxA_supp hsup_nn fun x hx ↦ ?_
  rw [← ENNReal.ofReal_toReal (hfin x hx)]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨x, hx⟩)

/-! ### 3. Rooij–Grünwald sine-squared binary KL bound (`eq:rooij_cell_bound`) -/

private lemma half_lt_cos_of_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 (π / 4)) :
    (1 / 2 : ℝ) < Real.cos t := by
  have hcos_ge : Real.cos (π / 4) ≤ Real.cos t :=
    Real.strictAntiOn_cos.antitoneOn ⟨ht.1, by linarith [ht.2, pi_pos]⟩
      ⟨by positivity, by linarith [pi_pos]⟩ ht.2
  rw [Real.cos_pi_div_four] at hcos_ge
  have : (1 / 2 : ℝ) < √2 / 2 := by
    have : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  linarith

private lemma sin_sq_lt_one_of_mem_Icc_quarter {t : ℝ} (ht : t ∈ Icc 0 (π / 4)) :
    Real.sin t ^ 2 < 1 := by
  have hcos := half_lt_cos_of_mem_Icc ht
  nlinarith [Real.sin_sq_add_cos_sq t]

private lemma sin_pos_of_mem_Ioc_quarter {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ π / 4) :
    0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])

private lemma hasDerivAt_sin_sq_kl {φ t : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ π / 4)
    (ht0 : 0 < t) (ht : t ≤ π / 4) :
    HasDerivAt (fun s ↦ Real.sin φ ^ 2 * Real.log (Real.sin φ ^ 2 / Real.sin s ^ 2) +
        Real.cos φ ^ 2 * Real.log (Real.cos φ ^ 2 / Real.cos s ^ 2))
      (2 * (Real.sin t - Real.sin φ) * (Real.sin t + Real.sin φ) /
        (Real.sin t * Real.cos t)) t := by
  have hst : 0 < Real.sin t := sin_pos_of_mem_Ioc_quarter ht0 ht
  have hct : 0 < Real.cos t := by linarith [half_lt_cos_of_mem_Icc ⟨ht0.le, ht⟩]
  have hsφ : 0 < Real.sin φ := sin_pos_of_mem_Ioc_quarter hφ0 hφ
  have hcφ : 0 < Real.cos φ := by linarith [half_lt_cos_of_mem_Icc ⟨hφ0.le, hφ⟩]
  have hd1 : HasDerivAt (fun s ↦ Real.sin φ ^ 2 * Real.log (Real.sin φ ^ 2 / Real.sin s ^ 2))
      (-2 * Real.sin φ ^ 2 * (Real.cos t / Real.sin t)) t := by
    have hs2 : HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t :=
      ((Real.hasDerivAt_sin t).fun_pow 2).congr_deriv (by ring)
    have hq : HasDerivAt (fun s ↦ Real.sin φ ^ 2 / Real.sin s ^ 2)
        (-Real.sin φ ^ 2 * (2 * Real.sin t * Real.cos t) / (Real.sin t ^ 2) ^ 2) t :=
      ((hasDerivAt_const t _).div hs2 (pow_ne_zero 2 hst.ne')).congr_deriv (by ring)
    have hl := (hq.log (div_pos (pow_pos hsφ 2) (pow_pos hst 2)).ne').const_mul (Real.sin φ ^ 2)
    refine hl.congr_deriv ?_; field_simp [hst.ne', hsφ.ne']
  have hd2 : HasDerivAt (fun s ↦ Real.cos φ ^ 2 * Real.log (Real.cos φ ^ 2 / Real.cos s ^ 2))
      (2 * Real.cos φ ^ 2 * (Real.sin t / Real.cos t)) t := by
    have hc2 : HasDerivAt (fun s ↦ Real.cos s ^ 2) (-2 * Real.cos t * Real.sin t) t :=
      ((Real.hasDerivAt_cos t).fun_pow 2).congr_deriv (by ring)
    have hq : HasDerivAt (fun s ↦ Real.cos φ ^ 2 / Real.cos s ^ 2)
        (-Real.cos φ ^ 2 * (-2 * Real.cos t * Real.sin t) / (Real.cos t ^ 2) ^ 2) t :=
      ((hasDerivAt_const t _).div hc2 (pow_ne_zero 2 hct.ne')).congr_deriv (by ring)
    have hl := (hq.log (div_pos (pow_pos hcφ 2) (pow_pos hct 2)).ne').const_mul (Real.cos φ ^ 2)
    refine hl.congr_deriv ?_; field_simp [hct.ne', hcφ.ne']
  refine (hd1.add hd2).congr_deriv ?_
  have h1 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have h2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  field_simp [hst.ne', hct.ne']; rw [h1, h2]; ring

/-- **Equation (`\label{eq:rooij_cell_bound}`, Rooij–Grünwald Lemma 3)**: for
$\varphi, \psi \in [0, \pi / 4]$ with $p = \sin^2 \varphi$ and $q = \sin^2 \psi$,
- if $\varphi \le \psi$, $d(p \Vert q) \le 4 (\psi - \varphi)^2$;
- if $0 < \psi < \varphi$, $d(p \Vert q) \le 4 (\varphi - \psi)^2 (\varphi / \psi)$. -/
theorem binaryKL_sin_sq_le {φ ψ : ℝ} (hφ : φ ∈ Icc 0 (π / 4)) (hψ : ψ ∈ Icc 0 (π / 4)) :
    let p : unitInterval := ⟨Real.sin φ ^ 2, sq_nonneg _, by
      nlinarith [Real.sin_le_one φ, Real.neg_one_le_sin φ]⟩
    let q : unitInterval := ⟨Real.sin ψ ^ 2, sq_nonneg _, by
      nlinarith [Real.sin_le_one ψ, Real.neg_one_le_sin ψ]⟩
    (φ ≤ ψ → binaryKL p q ≤ ENNReal.ofReal (4 * (ψ - φ) ^ 2)) ∧
      (0 < ψ → ψ < φ → binaryKL p q ≤ ENNReal.ofReal (4 * (φ - ψ) ^ 2 * (φ / ψ))) := by
  intro p q
  refine ⟨fun hle ↦ ?_, fun hψ0 hlt ↦ ?_⟩
  · rcases eq_or_lt_of_le hφ.1 with rfl | hφ0
    · rcases eq_or_lt_of_le hψ.1 with rfl | hψ0
      · have hp0 : p = 0 := Subtype.ext (by simp [p])
        have hq0 : q = 0 := Subtype.ext (by simp [q])
        rw [hp0, hq0, binaryKL_self]; exact bot_le
      · have hp0 : p = 0 := Subtype.ext (by simp [p])
        have hq_lt : (q : ℝ) < 1 := sin_sq_lt_one_of_mem_Icc_quarter hψ
        rw [hp0, binaryKL_zero_left hq_lt]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1sub : 1 - (q : ℝ) = Real.cos ψ ^ 2 := by
          change 1 - Real.sin ψ ^ 2 = Real.cos ψ ^ 2; linarith [Real.sin_sq_add_cos_sq ψ]
        have hcos_pos : 0 < Real.cos ψ := by linarith [half_lt_cos_of_mem_Icc hψ]
        rw [h1sub, Real.log_pow, Nat.cast_ofNat]
        let g (t : ℝ) : ℝ := 4 * t ^ 2 + 2 * Real.log (Real.cos t)
        have hderiv : ∀ t ∈ Icc 0 ψ,
            HasDerivAt g (8 * t - 2 * (Real.sin t / Real.cos t)) t := fun t ht ↦ by
          have htIcc : t ∈ Icc 0 (π / 4) := ⟨ht.1, ht.2.trans hψ.2⟩
          have hct := (by linarith [half_lt_cos_of_mem_Icc htIcc] : 0 < Real.cos t).ne'
          have h1 : HasDerivAt (fun s ↦ 4 * s ^ 2) (8 * t) t := by
            simpa using ((hasDerivAt_id' t).fun_pow 2).const_mul 4 |>.congr_deriv (by ring)
          have h2 : HasDerivAt (fun s ↦ 2 * Real.log (Real.cos s))
              (-2 * (Real.sin t / Real.cos t)) t :=
            (((Real.hasDerivAt_cos t).log hct).const_mul 2).congr_deriv (by ring)
          exact (h1.add h2).congr_deriv (by ring)
        have hmono : MonotoneOn g (Icc 0 ψ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ψ)
          (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by
            have ht' := interior_subset ht
            have htIcc : t ∈ Icc 0 (π / 4) := ⟨ht'.1, ht'.2.trans hψ.2⟩
            rw [(hderiv t ht').deriv]
            have hcos := half_lt_cos_of_mem_Icc htIcc
            have hsin_le : Real.sin t ≤ t := Real.sin_le ht'.1
            have htan : Real.sin t / Real.cos t ≤ 2 * t :=
              (div_le_iff₀ (by linarith)).mpr (by nlinarith [ht'.1, hcos, hsin_le])
            linarith [ht'.1, htan]
        have hval := hmono ⟨le_rfl, hψ0.le⟩ ⟨hψ0.le, le_rfl⟩ hψ0.le
        dsimp [g] at hval; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, Real.cos_zero, Real.log_one, add_zero, sub_zero] at hval ⊢
        linarith
    · have hψ0 : 0 < ψ := lt_of_lt_of_le hφ0 hle
      have hp0 : 0 < (p : ℝ) := pow_pos (sin_pos_of_mem_Ioc_quarter hφ0 hφ.2) 2
      have hq0 : 0 < (q : ℝ) := pow_pos (sin_pos_of_mem_Ioc_quarter hψ0 hψ.2) 2
      have hq1 : (q : ℝ) < 1 := sin_sq_lt_one_of_mem_Icc_quarter hψ
      rw [binaryKL_of_pos_of_lt_one p hq0 hq1]
      refine ENNReal.ofReal_le_ofReal ?_
      let F (t : ℝ) : ℝ :=
        Real.sin φ ^ 2 * Real.log (Real.sin φ ^ 2 / Real.sin t ^ 2) +
          Real.cos φ ^ 2 * Real.log (Real.cos φ ^ 2 / Real.cos t ^ 2)
      let g (t : ℝ) : ℝ := 4 * (t - φ) ^ 2 - F t
      have hg_deriv : ∀ t ∈ Icc φ ψ, HasDerivAt g (8 * (t - φ) -
          2 * (Real.sin t - Real.sin φ) * (Real.sin t + Real.sin φ) /
            (Real.sin t * Real.cos t)) t := fun t ht ↦ by
        have h1 : HasDerivAt (fun s ↦ 4 * (s - φ) ^ 2) (8 * (t - φ)) t :=
          ((((hasDerivAt_id' t).sub_const φ).fun_pow 2).const_mul 4).congr_deriv (by ring)
        exact h1.sub (hasDerivAt_sin_sq_kl hφ0 hφ.2 (lt_of_lt_of_le hφ0 ht.1) (ht.2.trans hψ.2))
      have hmono : MonotoneOn g (Icc φ ψ) := monotoneOn_of_deriv_nonneg (convex_Icc φ ψ)
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht' := interior_subset ht
          have htIcc : t ∈ Icc 0 (π / 4) := ⟨hφ0.le.trans ht'.1, ht'.2.trans hψ.2⟩
          have ht0 : 0 < t := lt_of_lt_of_le hφ0 ht'.1
          have hst : 0 < Real.sin t := sin_pos_of_mem_Ioc_quarter ht0 htIcc.2
          have hct : (1 / 2 : ℝ) < Real.cos t := half_lt_cos_of_mem_Icc htIcc
          have hs_le : Real.sin φ ≤ Real.sin t := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [pi_pos, hφ.1], by linarith [pi_pos, hφ.2]⟩
            ⟨by linarith [pi_pos, htIcc.1], by linarith [pi_pos, htIcc.2]⟩ ht'.1
          have hsin_diff : Real.sin t - Real.sin φ ≤ t - φ := by
            have := Real.abs_sin_sub_sin_le t φ
            rwa [abs_of_nonneg (sub_nonneg.mpr hs_le), abs_of_nonneg (sub_nonneg.mpr ht'.1)] at this
          have h1 : Real.sin t + Real.sin φ ≤ 2 * Real.sin t := by linarith
          have h2 : 0 ≤ Real.sin t - Real.sin φ := sub_nonneg.mpr hs_le
          have h3 : 0 ≤ Real.sin t + Real.sin φ :=
            by linarith [Real.sin_nonneg_of_mem_Icc ⟨hφ.1, by linarith [pi_pos, hφ.2]⟩]
          have htp : 0 ≤ t - φ := sub_nonneg.mpr ht'.1
          have h4 : 2 * (Real.sin t - Real.sin φ) * (Real.sin t + Real.sin φ) ≤
              4 * (t - φ) * Real.sin t := by nlinarith
          have h5 : 4 * (t - φ) * Real.sin t ≤ 8 * (t - φ) * (Real.sin t * Real.cos t) := by
            nlinarith [mul_nonneg htp hst.le]
          rw [(hg_deriv t ht').deriv, sub_nonneg, div_le_iff₀ (mul_pos hst (by linarith))]
          exact h4.trans h5
      have hval := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hFφ : F φ = 0 := by dsimp [F]; simp
      have hFψ : F ψ = (p : ℝ) * Real.log ((p : ℝ) / q) +
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
        dsimp [F, p, q]
        rw [show 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
          show 1 - Real.sin ψ ^ 2 = Real.cos ψ ^ 2 by linarith [Real.sin_sq_add_cos_sq ψ]]
      dsimp [g] at hval; rw [hFφ, hFψ, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hval
      linarith
  · have hφ0 : 0 < φ := lt_trans hψ0 hlt
    have hp0 : 0 < (p : ℝ) := pow_pos (sin_pos_of_mem_Ioc_quarter hφ0 hφ.2) 2
    have hq0 : 0 < (q : ℝ) := pow_pos (sin_pos_of_mem_Ioc_quarter hψ0 hψ.2) 2
    have hq1 : (q : ℝ) < 1 := sin_sq_lt_one_of_mem_Icc_quarter hψ
    rw [binaryKL_of_pos_of_lt_one p hq0 hq1]
    refine ENNReal.ofReal_le_ofReal ?_
    let F (t : ℝ) : ℝ :=
      Real.sin φ ^ 2 * Real.log (Real.sin φ ^ 2 / Real.sin t ^ 2) +
        Real.cos φ ^ 2 * Real.log (Real.cos φ ^ 2 / Real.cos t ^ 2)
    let g (t : ℝ) : ℝ := 4 * (φ - t) ^ 2 * (φ / ψ) - F t
    have hg_deriv : ∀ t ∈ Icc ψ φ, HasDerivAt g (-8 * (φ - t) * (φ / ψ) -
        2 * (Real.sin t - Real.sin φ) * (Real.sin t + Real.sin φ) /
          (Real.sin t * Real.cos t)) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s ↦ 4 * (φ - s) ^ 2 * (φ / ψ)) (-8 * (φ - t) * (φ / ψ)) t := by
        have hs : HasDerivAt (fun s ↦ φ - s) (-1) t := by
          simpa using (hasDerivAt_const t φ).fun_sub (hasDerivAt_id' t)
        have hsq : HasDerivAt (fun s ↦ (φ - s) ^ 2) (2 * (φ - t) * (-1)) t := by
          simpa using hs.fun_pow 2
        exact ((hsq.const_mul 4).mul_const (φ / ψ)).congr_deriv (by ring)
      exact h1.sub (hasDerivAt_sin_sq_kl hφ0 hφ.2 (lt_of_lt_of_le hψ0 ht.1) (ht.2.trans hφ.2))
    have hanti : AntitoneOn g (Icc ψ φ) := antitoneOn_of_deriv_nonpos (convex_Icc ψ φ)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        have htIcc : t ∈ Icc 0 (π / 4) := ⟨hψ0.le.trans ht'.1, ht'.2.trans hφ.2⟩
        have ht0 : 0 < t := lt_of_lt_of_le hψ0 ht'.1
        have hst : 0 < Real.sin t := sin_pos_of_mem_Ioc_quarter ht0 htIcc.2
        have hct : (1 / 2 : ℝ) < Real.cos t := half_lt_cos_of_mem_Icc htIcc
        have hs_le : Real.sin t ≤ Real.sin φ := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [pi_pos, htIcc.1], by linarith [pi_pos, htIcc.2]⟩
          ⟨by linarith [pi_pos, hφ.1], by linarith [pi_pos, hφ.2]⟩ ht'.2
        have hsin_diff : Real.sin φ - Real.sin t ≤ φ - t := by
          have := Real.abs_sin_sub_sin_le φ t
          rwa [abs_of_nonneg (sub_nonneg.mpr hs_le), abs_of_nonneg (sub_nonneg.mpr ht'.2)] at this
        have hconc : (t / φ) * Real.sin φ ≤ Real.sin t := by
          have hc := strictConcaveOn_sin_Icc.concaveOn
          have hcomb := hc.2 ⟨le_rfl, pi_pos.le⟩ ⟨hφ.1, by linarith [hφ.2, pi_pos]⟩
            (sub_nonneg.mpr ((div_le_one hφ0).mpr ht'.2)) (div_nonneg ht0.le hφ0.le)
            (sub_add_cancel 1 (t / φ))
          simp only [Real.sin_zero, smul_eq_mul, mul_zero, zero_add] at hcomb
          simpa [div_mul_cancel₀ _ hφ0.ne'] using hcomb
        have hsin_sum : Real.sin φ + Real.sin t ≤ 2 * (φ / ψ) * Real.sin t := by
          have h1 : Real.sin φ ≤ (φ / t) * Real.sin t := by
            have hmul := mul_le_mul_of_nonneg_left hconc hφ0.le
            rw [show φ * (t / φ * Real.sin φ) = t * Real.sin φ by field_simp [hφ0.ne']] at hmul
            calc Real.sin φ = (t * Real.sin φ) / t := by field_simp [ht0.ne']
              _ ≤ (φ * Real.sin t) / t := div_le_div_of_nonneg_right hmul ht0.le
              _ = (φ / t) * Real.sin t := by ring
          have h2 : (1 : ℝ) ≤ φ / t := (one_le_div ht0).mpr ht'.2
          have h3 : φ / t ≤ φ / ψ := div_le_div_of_nonneg_left hφ0.le hψ0 ht'.1
          nlinarith [hst.le]
        have h1 : 0 ≤ Real.sin φ - Real.sin t := sub_nonneg.mpr hs_le
        have h2 : 0 ≤ Real.sin φ + Real.sin t :=
          by linarith [Real.sin_nonneg_of_mem_Icc ⟨hφ.1, by linarith [pi_pos, hφ.2]⟩, hst]
        have h3 : 2 * (Real.sin φ - Real.sin t) * (Real.sin φ + Real.sin t) ≤
            4 * (φ - t) * (φ / ψ) * Real.sin t := by nlinarith
        have h4 : 0 ≤ (φ - t) * (φ / ψ) * Real.sin t :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr ht'.2) (div_nonneg hφ0.le hψ0.le)) hst.le
        have hnum : 2 * (Real.sin φ - Real.sin t) * (Real.sin φ + Real.sin t) ≤
            8 * (φ - t) * (φ / ψ) * (Real.sin t * Real.cos t) := by nlinarith
        rw [(hg_deriv t ht').deriv]
        have hle' : 2 * (Real.sin φ - Real.sin t) * (Real.sin φ + Real.sin t) /
            (Real.sin t * Real.cos t) ≤ 8 * (φ - t) * (φ / ψ) :=
          (div_le_iff₀ (mul_pos hst (by linarith))).mpr hnum
        have hneg : -(2 * (Real.sin t - Real.sin φ) * (Real.sin t + Real.sin φ) /
            (Real.sin t * Real.cos t)) =
            2 * (Real.sin φ - Real.sin t) * (Real.sin φ + Real.sin t) /
              (Real.sin t * Real.cos t) := by ring
        linarith
    have hval := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    have hFφ : F φ = 0 := by dsimp [F]; simp
    have hFψ : F ψ = (p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
      dsimp [F, p, q]
      rw [show 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
        show 1 - Real.sin ψ ^ 2 = Real.cos ψ ^ 2 by linarith [Real.sin_sq_add_cos_sq ψ]]
    dsimp [g] at hval; rw [hFφ, hFψ, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul,
      sub_zero] at hval
    linarith

/-! ### 4. Reference arcsine partition and uniform cell mass bound (`lem:reference_partition`) -/

/-- Even partition size $N = 2 \lceil \frac{5\pi}{4} \sqrt{n} \rceil$ from Lemma 6. -/
noncomputable def refPartitionN (n : ℕ) : ℕ :=
  2 * Nat.ceil ((5 * Real.pi / 4) * √(n : ℝ))

theorem refPartitionN_def (n : ℕ) :
    refPartitionN n = 2 * Nat.ceil ((5 * Real.pi / 4) * √(n : ℝ)) := by rfl

theorem even_refPartitionN (n : ℕ) : Even (refPartitionN n) :=
  ⟨Nat.ceil ((5 * Real.pi / 4) * √(n : ℝ)), by rw [refPartitionN_def]; ring⟩

theorem two_le_refPartitionN {n : ℕ} (hn : 1 ≤ n) : 2 ≤ refPartitionN n := by
  rw [refPartitionN_def]
  have hceil : 1 ≤ Nat.ceil ((5 * Real.pi / 4) * √(n : ℝ)) := by
    rw [Nat.one_le_ceil_iff]
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  omega

theorem refPartitionN_pos {n : ℕ} (hn : 1 ≤ n) : 0 < refPartitionN n :=
  lt_of_lt_of_le (by decide) (two_le_refPartitionN hn)

theorem five_pi_div_two_sqrt_le_refPartitionN (n : ℕ) :
    (5 * Real.pi / 2) * √(n : ℝ) ≤ (refPartitionN n : ℝ) := by
  rw [refPartitionN_def]; push_cast
  have := Nat.le_ceil ((5 * Real.pi / 4) * √(n : ℝ))
  linarith

theorem refPartitionN_le_five_pi_div_two_sqrt_add_two (n : ℕ) :
    (refPartitionN n : ℝ) ≤ (5 * Real.pi / 2) * √(n : ℝ) + 2 := by
  rw [refPartitionN_def]; push_cast
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (5 * Real.pi / 4) * √(n : ℝ))
  linarith

/-- Partition grid point $a_j = F_r^{-1}(j / N) = \sin^2(j \pi / (2 N))$ in `[0, 1]`. -/
noncomputable def refPartitionPt (n j : ℕ) : ℝ :=
  Real.sin ((j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ))) ^ 2

theorem refPartitionPt_def (n j : ℕ) :
    refPartitionPt n j = Real.sin ((j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ))) ^ 2 := by rfl

theorem refPartitionPt_nonneg (n j : ℕ) : 0 ≤ refPartitionPt n j := sq_nonneg _

theorem refPartitionPt_le_one (n j : ℕ) : refPartitionPt n j ≤ 1 := by
  rw [refPartitionPt_def]
  have h1 := Real.sin_le_one ((j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)))
  have h2 := Real.neg_one_le_sin ((j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)))
  nlinarith

@[simp] theorem refPartitionPt_zero (n : ℕ) : refPartitionPt n 0 = 0 := by
  simp [refPartitionPt_def]

theorem refPartitionPt_top {n : ℕ} (hn : 1 ≤ n) : refPartitionPt n (refPartitionN n) = 1 := by
  have hN : (refPartitionN n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (refPartitionN_pos hn).ne'
  rw [refPartitionPt_def, show (refPartitionN n : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) =
    Real.pi / 2 by field_simp [hN], Real.sin_pi_div_two, one_pow]

theorem refPartitionPt_half {n : ℕ} (hn : 1 ≤ n) :
    refPartitionPt n (refPartitionN n / 2) = 1 / 2 := by
  rw [refPartitionPt_def, refPartitionN_def, Nat.mul_div_right _ (by decide : 0 < 2)]
  set M := Nat.ceil ((5 * Real.pi / 4) * √(n : ℝ))
  have hM : (M : ℝ) ≠ 0 := by
    have : 1 ≤ M := Nat.one_le_ceil_iff.mpr
      (mul_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
    exact Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [show (M : ℝ) * Real.pi / (2 * (2 * (M : ℝ))) = Real.pi / 4 by field_simp [hM]; ring,
    Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem refPartitionPt_mono {n j k : ℕ} (hn : 1 ≤ n) (hjk : j ≤ k)
    (hk : k ≤ refPartitionN n) : refPartitionPt n j ≤ refPartitionPt n k := by
  have hN : (0 : ℝ) < refPartitionN n := Nat.cast_pos.mpr (refPartitionN_pos hn)
  have hj_nn : 0 ≤ (j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) := by positivity
  have hk_nn : 0 ≤ (k : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) := by positivity
  have hj_le : (j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (j : ℝ) ≤ refPartitionN n := mod_cast hjk.trans hk
    nlinarith [pi_pos]
  have hk_le : (k : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (k : ℝ) ≤ refPartitionN n := mod_cast hk
    nlinarith [pi_pos]
  have hsin_j : 0 ≤ Real.sin ((j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ))) :=
    Real.sin_nonneg_of_mem_Icc ⟨hj_nn, by linarith [pi_pos]⟩
  have hsin_le : Real.sin ((j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ))) ≤
      Real.sin ((k : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ))) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [pi_pos], hj_le⟩ ⟨by linarith [pi_pos], hk_le⟩
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mod_cast hjk) pi_pos.le)
        (by positivity))
  exact pow_le_pow_left₀ hsin_j hsin_le 2

theorem one_sub_refPartitionPt {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ refPartitionN n) :
    1 - refPartitionPt n j = refPartitionPt n (refPartitionN n - j) := by
  have hN : (refPartitionN n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (refPartitionN_pos hn).ne'
  rw [refPartitionPt_def, refPartitionPt_def, Nat.cast_sub hj,
    show ((refPartitionN n : ℝ) - j) * Real.pi / (2 * (refPartitionN n : ℝ)) =
      Real.pi / 2 - (j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) by field_simp [hN],
    Real.sin_pi_div_two_sub]
  linarith [Real.sin_sq_add_cos_sq ((j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)))]

/-- Arcsine partition cell $\mathcal{A}_j \subseteq [0, 1]$ from Lemma 6. -/
noncomputable def refPartitionSet (n j : ℕ) : Set unitInterval :=
  if j + 1 < refPartitionN n then
    {x : unitInterval | refPartitionPt n j ≤ (x : ℝ) ∧ (x : ℝ) < refPartitionPt n (j + 1)}
  else if j + 1 = refPartitionN n then
    {x : unitInterval | refPartitionPt n j ≤ (x : ℝ)}
  else ∅

theorem measurableSet_refPartitionSet (n j : ℕ) : MeasurableSet (refPartitionSet n j) := by
  dsimp [refPartitionSet]; split_ifs
  · exact (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  · exact measurableSet_le measurable_const measurable_subtype_coe
  · exact MeasurableSet.empty

theorem pairwiseDisjoint_refPartitionSet {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.range (refPartitionN n) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (refPartitionSet n) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have hi_lt : i + 1 < refPartitionN n := by omega
  have hxi' : refPartitionPt n i ≤ (x : ℝ) ∧ (x : ℝ) < refPartitionPt n (i + 1) := by
    simpa [refPartitionSet, hi_lt] using hxi
  have hxj' : refPartitionPt n j ≤ (x : ℝ) := by
    dsimp [refPartitionSet] at hxj
    split_ifs at hxj with hj1 hj2
    · exact hxj.1
    · exact hxj
    · omega
  exact absurd (hxi'.2.trans_le ((refPartitionPt_mono hn (by omega) hj.le).trans hxj'))
    (lt_irrefl _)

theorem iUnion_refPartitionSet {n : ℕ} (hn : 1 ≤ n) :
    (⋃ j ∈ Finset.range (refPartitionN n), refPartitionSet n j) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_univ, iff_true]
  have hN := refPartitionN_pos hn
  have hzero : refPartitionPt n 0 ≤ (x : ℝ) :=
    (refPartitionPt_zero n).symm ▸ unitInterval.nonneg x
  let S := (Finset.range (refPartitionN n)).filter fun j ↦ refPartitionPt n j ≤ (x : ℝ)
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, hzero⟩⟩
  set j := S.max' hSne
  have hjS := Finset.mem_filter.mp (S.max'_mem hSne)
  have hj_lt : j < refPartitionN n := Finset.mem_range.mp hjS.1
  refine ⟨j, hj_lt, ?_⟩
  by_cases hlast : j + 1 = refPartitionN n
  · simpa [refPartitionSet, hlast] using hjS.2
  · have hj1 : j + 1 < refPartitionN n := by omega
    have hnot : ¬ refPartitionPt n (j + 1) ≤ (x : ℝ) := fun hle ↦ by
      have hm := S.le_max' (j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, hle⟩)
      omega
    simpa [refPartitionSet, hj1] using ⟨hjS.2, not_le.mp hnot⟩

theorem mem_refPartitionSet_bounds {n j : ℕ} (hn : 1 ≤ n) (hj : j < refPartitionN n)
    {x : unitInterval} (hx : x ∈ refPartitionSet n j) :
    refPartitionPt n j ≤ (x : ℝ) ∧ (x : ℝ) ≤ refPartitionPt n (j + 1) := by
  dsimp [refPartitionSet] at hx; split_ifs at hx with h1 h2
  · exact ⟨hx.1, hx.2.le⟩
  · refine ⟨hx, ?_⟩
    rw [h2, refPartitionPt_top hn]
    exact unitInterval.le_one x
  · omega

theorem zero_mem_refPartitionSet_zero {n : ℕ} (hn : 1 ≤ n) :
    (0 : unitInterval) ∈ refPartitionSet n 0 := by
  have h2 := two_le_refPartitionN hn
  have hpt1 : 0 < refPartitionPt n 1 := by
    rw [refPartitionPt_def, Nat.cast_one, one_mul]
    have hlt_pi : Real.pi / (2 * (refPartitionN n : ℝ)) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have hN2 : (2 : ℝ) ≤ refPartitionN n := mod_cast h2
      nlinarith [pi_pos]
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi) 2
  simpa [refPartitionSet, show (0 : ℕ) + 1 < refPartitionN n by omega] using hpt1

theorem one_mem_refPartitionSet_last {n : ℕ} (hn : 1 ≤ n) :
    (1 : unitInterval) ∈ refPartitionSet n (refPartitionN n - 1) := by
  have hN := refPartitionN_pos hn
  have hlast : refPartitionN n - 1 + 1 = refPartitionN n := Nat.sub_add_cancel hN
  simp only [refPartitionSet, hlast, lt_self_iff_false, ↓reduceIte, Set.mem_ofPred_eq,
    Set.Icc.coe_one]
  exact refPartitionPt_le_one n (refPartitionN n - 1)

private lemma mem_support_inter_of_measureReal_pos {n : ℕ} (hn : 1 ≤ n) {A : Set unitInterval}
    (hA : MeasurableSet A) (hA_pos : 0 < (optimalInput n).real A) :
    (A ∩ (optimalInput n).support).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hfin := finite_support_optimalInput hn
  have hμ := eq_sum_dirac_of_finite_support hfin
  have h0 : (optimalInput n) A = 0 := by
    conv_lhs => rw [hμ]
    rw [sum_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxA : x ∉ A := fun h ↦
      Set.eq_empty_iff_forall_notMem.mp hemp x ⟨h, hfin.mem_toFinset.mp hx⟩
    rw [smul_apply, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hxA, smul_zero]
  rw [Measure.real, h0, ENNReal.toReal_zero] at hA_pos
  exact lt_irrefl _ hA_pos

private lemma sin_sq_angle_binaryKL_le {N j : ℕ} (hN : 1 ≤ N) (hj : 2 * j + 2 ≤ N)
    {x₀ x : ℝ} (hx₀ : Real.sin ((j : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 ≤ x₀ ∧
      x₀ ≤ Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2)
    (hx : Real.sin ((j : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 ≤ x ∧
      x ≤ Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2)
    (hx₀_zero : j = 0 → x₀ = 0) :
    let p₀ : unitInterval := ⟨x₀, (sq_nonneg _).trans hx₀.1,
      hx₀.2.trans (by nlinarith [Real.sin_le_one (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))),
        Real.neg_one_le_sin (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)))])⟩
    let p : unitInterval := ⟨x, (sq_nonneg _).trans hx.1,
      hx.2.trans (by nlinarith [Real.sin_le_one (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))),
        Real.neg_one_le_sin (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)))])⟩
    binaryKL p₀ p ≤ ENNReal.ofReal (2 * Real.pi ^ 2 / (N : ℝ) ^ 2) := by
  intro p₀ p
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let αj : ℝ := (j : ℝ) * Real.pi / (2 * (N : ℝ))
  let βj : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))
  have hαj0 : 0 ≤ αj := by dsimp [αj]; positivity
  have hβj_le : βj ≤ Real.pi / 4 := by
    dsimp [βj]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : ((j + 1 : ℕ) : ℝ) * 2 ≤ N := mod_cast (show (j + 1) * 2 ≤ N by omega)
    nlinarith [pi_pos]
  have hαβ : αj ≤ βj := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) pi_pos.le) (by positivity)
  let φ : ℝ := Real.arcsin √x₀
  let ψ : ℝ := Real.arcsin √x
  have hangle {u : ℝ} (hu : Real.sin αj ^ 2 ≤ u ∧ u ≤ Real.sin βj ^ 2) :
      Real.arcsin √u ∈ Icc αj βj ∧ Real.sin (Real.arcsin √u) ^ 2 = u := by
    have hu0 : 0 ≤ u := (sq_nonneg _).trans hu.1
    have hu1 : u ≤ 1 := hu.2.trans (by nlinarith [Real.sin_le_one βj, Real.neg_one_le_sin βj])
    have hsq_eq : Real.sin (Real.arcsin √u) ^ 2 = u := by
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg u])
        (Real.sqrt_le_one.mpr hu1), Real.sq_sqrt hu0]
    have hsα : 0 ≤ Real.sin αj := Real.sin_nonneg_of_mem_Icc
      ⟨hαj0, by linarith [hαβ, hβj_le, pi_pos]⟩
    have hsβ : 0 ≤ Real.sin βj := Real.sin_nonneg_of_mem_Icc
      ⟨hαj0.trans hαβ, by linarith [hβj_le, pi_pos]⟩
    have hsqrt_le_β : √u ≤ Real.sin βj := (Real.sqrt_le_left hsβ).mpr hu.2
    have hα_le_sqrt : Real.sin αj ≤ √u := Real.le_sqrt_of_sq_le hu.1
    have harc_β : Real.arcsin √u ≤ βj := by
      calc Real.arcsin √u ≤ Real.arcsin (Real.sin βj) := Real.arcsin_le_arcsin hsqrt_le_β
        _ = βj := Real.arcsin_sin (by linarith [hαj0, hαβ]) (by linarith [hβj_le, pi_pos])
    have harc_α : αj ≤ Real.arcsin √u := by
      calc αj = Real.arcsin (Real.sin αj) :=
            (Real.arcsin_sin (by linarith [hαj0, pi_pos]) (by linarith [hαβ, hβj_le, pi_pos])).symm
        _ ≤ Real.arcsin √u := Real.arcsin_le_arcsin hα_le_sqrt
    exact ⟨⟨harc_α, harc_β⟩, hsq_eq⟩
  obtain ⟨hφ_mem, hφ_eq⟩ := hangle hx₀
  obtain ⟨hψ_mem, hψ_eq⟩ := hangle hx
  have hφ_Icc : φ ∈ Icc 0 (Real.pi / 4) := ⟨hαj0.trans hφ_mem.1, hφ_mem.2.trans hβj_le⟩
  have hψ_Icc : ψ ∈ Icc 0 (Real.pi / 4) := ⟨hαj0.trans hψ_mem.1, hψ_mem.2.trans hβj_le⟩
  have hkl := binaryKL_sin_sq_le hφ_Icc hψ_Icc
  have hp₀_eq : p₀ = ⟨Real.sin φ ^ 2, sq_nonneg _,
      by nlinarith [Real.sin_le_one φ, Real.neg_one_le_sin φ]⟩ := Subtype.ext hφ_eq.symm
  have hp_eq : p = ⟨Real.sin ψ ^ 2, sq_nonneg _,
      by nlinarith [Real.sin_le_one ψ, Real.neg_one_le_sin ψ]⟩ := Subtype.ext hψ_eq.symm
  rw [hp₀_eq, hp_eq]
  have hdiff_sq : (ψ - φ) ^ 2 ≤ (Real.pi / (2 * (N : ℝ))) ^ 2 := by
    have hdiff_eq : βj - αj = Real.pi / (2 * (N : ℝ)) := by
      dsimp [αj, βj]; push_cast; ring
    have h1 : |ψ - φ| ≤ Real.pi / (2 * (N : ℝ)) := abs_sub_le_iff.mpr
      ⟨by linarith [hψ_mem.2, hφ_mem.1], by linarith [hφ_mem.2, hψ_mem.1]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h8 : 8 * (Real.pi / (2 * (N : ℝ))) ^ 2 = 2 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by
    field_simp [hN0.ne']; ring
  rcases le_or_gt φ ψ with hle | hgt
  · refine (hkl.1 hle).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : 4 * (ψ - φ) ^ 2 ≤ 8 * (Real.pi / (2 * (N : ℝ))) ^ 2 := by
      nlinarith [sq_nonneg (ψ - φ)]
    exact h4.trans_eq h8
  · rcases eq_or_ne j 0 with rfl | hj0
    · have hφ0 : φ = 0 := by dsimp [φ]; rw [hx₀_zero rfl, Real.sqrt_zero, Real.arcsin_zero]
      linarith [hψ_Icc.1]
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hαj_pos : 0 < αj := by dsimp [αj]; positivity
      have hψ_pos : 0 < ψ := lt_of_lt_of_le hαj_pos hψ_mem.1
      have hratio : φ / ψ ≤ 2 := by
        have hnum : φ ≤ ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) := hφ_mem.2
        have hden : (j : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ ψ := hψ_mem.1
        rw [div_le_iff₀ hψ_pos]
        have hjr : (1 : ℝ) ≤ j := mod_cast hj1
        have h2j : ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) ≤
            2 * ((j : ℝ) * Real.pi / (2 * (N : ℝ))) := by
          calc ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))
              = ((j : ℝ) + 1) * Real.pi / (2 * (N : ℝ)) := by push_cast; rfl
            _ ≤ (2 * (j : ℝ)) * Real.pi / (2 * (N : ℝ)) := by
                have hpi : 0 ≤ Real.pi := pi_pos.le
                have hden2 : 0 ≤ 2 * (N : ℝ) := by positivity
                gcongr; linarith
            _ = 2 * ((j : ℝ) * Real.pi / (2 * (N : ℝ))) := by ring
        linarith
      refine (hkl.2 hψ_pos hgt).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsq_eq : (φ - ψ) ^ 2 = (ψ - φ) ^ 2 := by ring
      have hrat0 : 0 ≤ φ / ψ := div_nonneg hφ_Icc.1 hψ_pos.le
      have hmul : 4 * (φ - ψ) ^ 2 * (φ / ψ) ≤ 8 * (Real.pi / (2 * (N : ℝ))) ^ 2 := by
        calc 4 * (φ - ψ) ^ 2 * (φ / ψ)
            = 4 * (ψ - φ) ^ 2 * (φ / ψ) := by rw [hsq_eq]
          _ ≤ 4 * (Real.pi / (2 * (N : ℝ))) ^ 2 * 2 := by gcongr
          _ = 8 * (Real.pi / (2 * (N : ℝ))) ^ 2 := by ring
      exact hmul.trans_eq h8

/-- **Lemma 6 (`\label{lem:reference_partition}`, Eq. `\label{eq:uniform_cell_mass_bound}`)**:
for `1 ≤ n` and every `j < refPartitionN n`,
$P_{X^\star}(\mathcal{A}_j) \le \exp(8 / 25 - C(n))$. -/
theorem optimalInput_real_refPartitionSet_le {n j : ℕ} (hn : 1 ≤ n) (hj : j < refPartitionN n) :
    (optimalInput n).real (refPartitionSet n j) ≤ Real.exp (8 / 25 - binomialCapacity n) := by
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ (optimalInput n).real (refPartitionSet n j)) with
    h0 | hpos
  · rw [← h0]; exact (Real.exp_pos _).le
  set N := refPartitionN n
  have hN := refPartitionN_pos hn
  have hN_even : 2 * (N / 2) = N := Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_refPartitionN n))
  have hx₀_ex : ∃ x₀ ∈ refPartitionSet n j ∩ (optimalInput n).support,
      (j = 0 → x₀ = 0) ∧ (j + 1 = N → x₀ = 1) := by
    rcases eq_or_ne j 0 with rfl | hj0
    · refine ⟨0, ⟨zero_mem_refPartitionSet_zero hn, (isCAID_optimalInput n).zero_mem_support hn⟩,
        fun _ ↦ rfl, fun h1 ↦ False.elim (by have := two_le_refPartitionN hn; omega)⟩
    · rcases eq_or_ne (j + 1) N with hlast | hmid
      · have hj_eq : j = N - 1 := by omega
        subst hj_eq
        refine ⟨1, ⟨one_mem_refPartitionSet_last hn, (isCAID_optimalInput n).one_mem_support hn⟩,
          fun h0 ↦ False.elim (hj0 h0), fun _ ↦ rfl⟩
      · obtain ⟨x₀, hx₀⟩ :=
          mem_support_inter_of_measureReal_pos hn (measurableSet_refPartitionSet n j) hpos
        exact ⟨x₀, hx₀, fun h ↦ False.elim (hj0 h), fun h ↦ False.elim (hmid h)⟩
  obtain ⟨x₀, ⟨hx₀_mem, hx₀_supp⟩, hx₀_0, hx₀_1⟩ := hx₀_ex
  have hn_kl : (n : ℝ) * (2 * Real.pi ^ 2 / (N : ℝ) ^ 2) ≤ 8 / 25 := by
    have hN_lb := five_pi_div_two_sqrt_le_refPartitionN n
    have hsq_lb : (5 * Real.pi / 2) ^ 2 * (n : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : ((5 * Real.pi / 2) * √(n : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hN_lb 2
      rwa [mul_pow, Real.sq_sqrt hn0] at h1
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hN) 2)]
    have : (n : ℝ) * (2 * Real.pi ^ 2) = (8 / 25 : ℝ) * ((5 * Real.pi / 2) ^ 2 * (n : ℝ)) := by
      ring
    nlinarith
  have hcell : ∀ x ∈ refPartitionSet n j,
      binaryKL x₀ x ≤ ENNReal.ofReal (2 * Real.pi ^ 2 / (N : ℝ) ^ 2) := by
    intro x hx_mem
    have hx₀_b := mem_refPartitionSet_bounds hn hj hx₀_mem
    have hx_b := mem_refPartitionSet_bounds hn hj hx_mem
    by_cases hleft : j < N / 2
    · exact sin_sq_angle_binaryKL_le hN (by omega) hx₀_b hx_b fun hj0 ↦ congrArg Subtype.val
        (hx₀_0 hj0)
    · have hright : N / 2 ≤ j := not_lt.mp hleft
      let j' : ℕ := N - (j + 1)
      have hj' : 2 * j' + 2 ≤ N := by omega
      have h1 : 1 - refPartitionPt n (j + 1) = refPartitionPt n j' :=
        one_sub_refPartitionPt hn hj
      have h2 : 1 - refPartitionPt n j = refPartitionPt n (j' + 1) := by
        simpa only [j', show N - (j + 1) + 1 = N - j by omega] using
          one_sub_refPartitionPt hn hj.le
      simp_rw [refPartitionPt_def] at hx₀_b hx_b h1 h2
      have hx₀_symm : Real.sin ((j' : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 ≤
          (unitInterval.symm x₀ : ℝ) ∧ (unitInterval.symm x₀ : ℝ) ≤
          Real.sin (((j' + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 := by
        rw [unitInterval.coe_symm_eq, ← h1, ← h2]
        exact ⟨by linarith [hx₀_b.2], by linarith [hx₀_b.1]⟩
      have hx_symm : Real.sin ((j' : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 ≤
          (unitInterval.symm x : ℝ) ∧ (unitInterval.symm x : ℝ) ≤
          Real.sin (((j' + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 := by
        rw [unitInterval.coe_symm_eq, ← h1, ← h2]
        exact ⟨by linarith [hx_b.2], by linarith [hx_b.1]⟩
      rw [← binaryKL_symm]
      exact sin_sq_angle_binaryKL_le hN hj' hx₀_symm hx_symm fun hj'0 ↦ by
        rw [unitInterval.coe_symm_eq, hx₀_1 (by omega), Set.Icc.coe_one, sub_self]
  refine (optimalInput_real_le_exp_sub_of_binaryKL_le (measurableSet_refPartitionSet n j)
    hx₀_supp (by positivity) hcell).trans ?_
  exact Real.exp_le_exp.mpr (by linarith)

end Papers.arxiv_2607_02683
