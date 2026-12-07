module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.GrowingDimension
public import Papers.arxiv_2609_25457.GrowingDimensionAux

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Comparison with Independent Points and Growing-Box Example in High Dimension

Formalizes Section 7.2 of Francesco Cellarosi, *Density of large holes among power-free lattice
points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`, lines 4022–4122), under
standard Lean axioms: the large-$s$ zeta expansion `eq:dimension-zeta`, the independent-model
comparison Corollary 7.2 (`cor:dimension-iid`), and the growing-box visible-lattice-point example
Corollary 7.3 (`cor:dimension-box-example`).

## Main declarations

- **Independent model & box sequence**: `iidNonRFreeProb`, `deepDensityIID`, `boxRadius`,
  `boxWindowCount`, `windowCount_top_nat`, `boxWindowCount_eq`.
- **Large-$s$ zeta expansion (`eq:dimension-zeta`)**: `zetaReal_sub_one_sub_two_rpow_bounds`,
  `abs_one_sub_inv_zetaReal_div_two_rpow_sub_one_le`, `one_sub_inv_zetaReal_asymp`,
  `abs_neg_log_one_sub_inv_zetaReal_sub_le`.
- **Corollary 7.2 (`cor:dimension-iid`)**: `cor_dimension_iid_uniform`, `cor_dimension_iid_seq`.
- **Corollary 7.3 (`cor:dimension-box-example`)**: `cor_dimension_box_expansion`,
  `cor_dimension_box_iid`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:dimension-zeta}` (lines 4048–4052): `zetaReal_sub_one_sub_two_rpow_bounds`,
  `abs_one_sub_inv_zetaReal_div_two_rpow_sub_one_le`, `one_sub_inv_zetaReal_asymp`,
  `abs_neg_log_one_sub_inv_zetaReal_sub_le`.
- `\label{cor:dimension-iid}` (`\label{eq:dimension-leading}`, lines 4024–4063):
  `iidNonRFreeProb`, `deepDensityIID`, `cor_dimension_iid_uniform`, `cor_dimension_iid_seq`.
- `\label{cor:dimension-box-example}` (`\label{eq:dimension-box-sequence}`, lines 4073–4122):
  `boxRadius`, `boxWindowCount`, `boxWindowCount_eq`, `cor_dimension_box_expansion`,
  `cor_dimension_box_iid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset Asymptotics
open scoped BigOperators ENNReal Topology

/-! ### Independent-model densities and explicit box sequence -/

section IIDAndBoxDefs

/-- Single-point non-$r$-free density $b_{d,r} := 1 - \zeta(dr)^{-1}$ from `cor:dimension-iid`. -/
noncomputable def iidNonRFreeProb (d r : ℕ) : ℝ :=
  1 - (zetaReal ((d * r : ℕ) : ℝ))⁻¹

theorem iidNonRFreeProb_def (d r : ℕ) :
    iidNonRFreeProb d r = 1 - (zetaReal ((d * r : ℕ) : ℝ))⁻¹ := by rfl

/-- Positivity $0 < b_{d,r}$ for $dr > 1$. -/
theorem iidNonRFreeProb_pos {d r : ℕ} (hdr : 1 < d * r) : 0 < iidNonRFreeProb d r := by
  rw [iidNonRFreeProb_def]
  have hs : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hz : 1 < zetaReal ((d * r : ℕ) : ℝ) := one_lt_zetaReal hs
  have hinv : (zetaReal ((d * r : ℕ) : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  linarith

/-- Upper bound $b_{d,r} < 1$ for $dr > 1$. -/
theorem iidNonRFreeProb_lt_one {d r : ℕ} (hdr : 1 < d * r) : iidNonRFreeProb d r < 1 := by
  rw [iidNonRFreeProb_def]
  have hs : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hz : 0 < zetaReal ((d * r : ℕ) : ℝ) := zetaReal_pos hs
  linarith [inv_pos.mpr hz]

/-- Independent-model probability $\eta^{\mathrm{iid}}_{d,r,q}(R) := b_{d,r}^{N_{d,q}(R)}$
(`eq:dimension-iid-definition`). -/
noncomputable def deepDensityIID (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : ℝ :=
  (iidNonRFreeProb d r) ^ (windowCount d q R)

theorem deepDensityIID_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    deepDensityIID d r q R = (iidNonRFreeProb d r) ^ (windowCount d q R) := by rfl

/-- Positivity $0 < \eta^{\mathrm{iid}}_{d,r,q}(R)$ for $dr > 1$. -/
theorem deepDensityIID_pos {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) (R : ℝ) :
    0 < deepDensityIID d r q R := by
  rw [deepDensityIID_def]
  exact pow_pos (iidNonRFreeProb_pos hdr) _

/-- Logarithm formula $-\log \eta^{\mathrm{iid}}_{d,r,q}(R) = N_{d,q}(R) (-\log b_{d,r})$. -/
theorem neg_log_deepDensityIID (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    -Real.log (deepDensityIID d r q R) =
      (windowCount d q R : ℝ) * (-Real.log (iidNonRFreeProb d r)) := by
  rw [deepDensityIID_def, Real.log_pow]
  ring

/-- Explicit box radius $R_d := \lceil e^{d^2} \rceil$ from `eq:dimension-box-sequence`. -/
noncomputable def boxRadius (d : ℕ) : ℕ := ⌈Real.exp ((d : ℝ) ^ 2)⌉₊

theorem boxRadius_def (d : ℕ) : boxRadius d = ⌈Real.exp ((d : ℝ) ^ 2)⌉₊ := by rfl

/-- Explicit box window size $N_d := N_{d,\infty}(R_d)$ from `eq:dimension-box-sequence`. -/
noncomputable def boxWindowCount (d : ℕ) : ℕ := windowCount d ⊤ (boxRadius d : ℝ)

theorem boxWindowCount_def (d : ℕ) :
    boxWindowCount d = windowCount d ⊤ (boxRadius d : ℝ) := by rfl

/-- Exact $\ell_\infty$-window count $N_{d,\infty}(R) = (2R + 1)^d$ for integer radii $R$. -/
theorem windowCount_top_nat (d R : ℕ) : windowCount d ⊤ (R : ℝ) = (2 * R + 1) ^ d := by
  rw [windowCount_def, ← card_boxFinset d R]
  congr 1
  ext n
  rw [mem_windowFinset_iff le_top, mem_boxFinset_iff_natAbs]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lqNorm_top]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [lqNorm_top, ciSup_le_iff (Set.finite_range _).bddAbove]
    refine forall_congr' fun i ↦ ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact Nat.cast_le

/-- Exact cardinality $N_d = N_{d,\infty}(R_d) = (2 R_d + 1)^d$ (`eq:dimension-box-sequence`). -/
theorem boxWindowCount_eq (d : ℕ) :
    windowCount d ⊤ (boxRadius d : ℝ) = (2 * boxRadius d + 1) ^ d :=
  windowCount_top_nat d (boxRadius d)

end IIDAndBoxDefs

/-! ### Large-$s$ zeta tail expansion (`eq:dimension-zeta`) -/

section ZetaExpansion

private lemma rpow_neg_succ_le_sub_div {s a : ℝ} (hs : 1 < s) (ha : 0 < a) :
    (a + 1) ^ (-s) ≤ (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) := by
  have hlt : a < a + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - s)) (Set.Icc a (a + 1)) :=
    fun t ht ↦ (Real.continuousAt_rpow_const t (1 - s)
      (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a (a + 1),
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - s)) ((1 - s) * t ^ (-s)) t := by
    intro t ht
    have h := Real.hasDerivAt_rpow_const (x := t) (p := 1 - s) (Or.inl (ha.trans ht.1).ne')
    simpa [show (1 - s) - 1 = -s by ring] using h
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - s))
    (fun t ↦ (1 - s) * t ^ (-s)) hlt hcont hderiv
  have hdiff : a ^ (1 - s) - (a + 1) ^ (1 - s) = (s - 1) * c ^ (-s) := by
    have h1 : (a + 1) ^ (1 - s) - a ^ (1 - s) = (1 - s) * c ^ (-s) := by
      simpa [show a + 1 - a = (1 : ℝ) by ring] using hslope.symm
    linarith
  have hc_pos : 0 < c := ha.trans hc.1
  have hrpow : (a + 1) ^ (-s) ≤ c ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  rw [le_div_iff₀ (by linarith), hdiff, mul_comm]
  exact mul_le_mul_of_nonneg_left hrpow (by linarith)

/-- Tail bound $0 \le \zeta(s) - (1 + 2^{-s}) \le 3^{-s} + 3^{1-s} / (s - 1)$ for $s \ge 2$. -/
theorem zetaReal_sub_one_sub_two_rpow_bounds {s : ℝ} (hs : 2 ≤ s) :
    0 ≤ zetaReal s - (1 + (2 : ℝ) ^ (-s)) ∧
      zetaReal s - (1 + (2 : ℝ) ^ (-s)) ≤ (3 : ℝ) ^ (-s) + (3 : ℝ) ^ (1 - s) / (s - 1) := by
  have hs1 : 1 < s := by linarith
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs1
  have htail : HasSum (fun k : ℕ ↦ ((k : ℝ) + 3) ^ (-s))
      (zetaReal s - (1 + (2 : ℝ) ^ (-s))) := by
    have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s)) 2).mpr hsum
    have hval : ∑ i ∈ Finset.range 2, ((i : ℝ) + 1) ^ (-s) = 1 + (2 : ℝ) ^ (-s) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hval] at hshift
    refine hshift.congr_fun fun k ↦ ?_
    push_cast
    ring_nf
  constructor
  · exact htail.nonneg fun k ↦ Real.rpow_nonneg (by positivity) _
  · refine le_of_tendsto htail.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦ ?_)
    cases N with
    | zero =>
      simp only [Finset.sum_range_zero]
      have : 0 < s - 1 := by linarith
      positivity
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add]
      have htele : ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) + 3) ^ (-s) ≤
          (3 : ℝ) ^ (1 - s) / (s - 1) := by
        let g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3) ^ (1 - s)
        have hstep : ∀ k ∈ Finset.range M,
            (((k + 1 : ℕ) : ℝ) + 3) ^ (-s) ≤ (g k - g (k + 1)) / (s - 1) := by
          intro k _
          have ha : (0 : ℝ) < (k : ℝ) + 3 := by positivity
          have h := rpow_neg_succ_le_sub_div hs1 ha
          have hcast : (((k + 1 : ℕ) : ℝ) + 3) = ((k : ℝ) + 3) + 1 := by push_cast; ring
          simpa only [g, hcast] using h
        calc ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) + 3) ^ (-s)
            ≤ ∑ k ∈ Finset.range M, (g k - g (k + 1)) / (s - 1) := Finset.sum_le_sum hstep
          _ = (∑ k ∈ Finset.range M, (g k - g (k + 1))) / (s - 1) := (Finset.sum_div _ _ _).symm
          _ = (g 0 - g M) / (s - 1) := by rw [Finset.sum_range_sub' g M]
          _ ≤ g 0 / (s - 1) := by
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              have hnn : 0 ≤ g M := Real.rpow_nonneg (by positivity) _
              linarith
          _ = (3 : ℝ) ^ (1 - s) / (s - 1) := by simp [g]
      linarith

/-- Simplified bound $0 \le \zeta(s) - (1 + 2^{-s}) \le 4 \cdot 3^{-s}$ for $s \ge 2$. -/
theorem zetaReal_sub_one_sub_two_rpow_le_four {s : ℝ} (hs : 2 ≤ s) :
    0 ≤ zetaReal s - (1 + (2 : ℝ) ^ (-s)) ∧
      zetaReal s - (1 + (2 : ℝ) ^ (-s)) ≤ 4 * (3 : ℝ) ^ (-s) := by
  obtain ⟨hlo, hhi⟩ := zetaReal_sub_one_sub_two_rpow_bounds hs
  refine ⟨hlo, hhi.trans ?_⟩
  have h1 : (3 : ℝ) ^ (1 - s) = 3 * (3 : ℝ) ^ (-s) := by
    rw [show (1 : ℝ) - s = 1 + (-s) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      Real.rpow_one]
  have h2 : (3 : ℝ) ^ (1 - s) / (s - 1) ≤ 3 * (3 : ℝ) ^ (-s) := by
    rw [h1]
    exact div_le_self (by positivity) (by linarith)
  linarith

/-- Explicit quantitative form of `eq:dimension-zeta`: for all $s \ge 2$,
$\left|\frac{1 - \zeta(s)^{-1}}{2^{-s}} - 1\right| \le 5 (2/3)^s$. -/
theorem abs_one_sub_inv_zetaReal_div_two_rpow_sub_one_le {s : ℝ} (hs : 2 ≤ s) :
    |(1 - (zetaReal s)⁻¹) / (2 : ℝ) ^ (-s) - 1| ≤ 5 * (2 / 3 : ℝ) ^ s := by
  obtain ⟨hE_nn, hE_le⟩ := zetaReal_sub_one_sub_two_rpow_le_four hs
  set E : ℝ := zetaReal s - (1 + (2 : ℝ) ^ (-s))
  have hz_eq : zetaReal s = 1 + (2 : ℝ) ^ (-s) + E := by ring
  have hz_ge1 : 1 ≤ zetaReal s := (one_lt_zetaReal (by linarith)).le
  have hz_pos : 0 < zetaReal s := by linarith
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-s) := by positivity
  have h2_mul : (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have hratio : (1 - (zetaReal s)⁻¹) / (2 : ℝ) ^ (-s) - 1 =
      ((2 : ℝ) ^ s * E - (2 : ℝ) ^ (-s) - E) / zetaReal s := by
    have hnum : 1 - (zetaReal s)⁻¹ = ((2 : ℝ) ^ (-s) + E) / zetaReal s := by
      field_simp [hz_pos.ne']
      linarith
    rw [hnum, div_div, div_sub_one (mul_pos hz_pos h2_pos).ne']
    have hmul : (((2 : ℝ) ^ (-s) + E) - zetaReal s * (2 : ℝ) ^ (-s)) /
        (zetaReal s * (2 : ℝ) ^ (-s)) =
        (((2 : ℝ) ^ s * (((2 : ℝ) ^ (-s) + E) - zetaReal s * (2 : ℝ) ^ (-s)))) /
        ((2 : ℝ) ^ s * (zetaReal s * (2 : ℝ) ^ (-s))) := by
      rw [mul_div_mul_left _ _ (by positivity)]
    rw [hmul]
    have hden : (2 : ℝ) ^ s * (zetaReal s * (2 : ℝ) ^ (-s)) = zetaReal s := by
      calc (2 : ℝ) ^ s * (zetaReal s * (2 : ℝ) ^ (-s))
          = ((2 : ℝ) ^ s * (2 : ℝ) ^ (-s)) * zetaReal s := by ring
        _ = zetaReal s := by rw [h2_mul, one_mul]
    rw [hden]
    congr 1
    calc (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s) + E - zetaReal s * (2 : ℝ) ^ (-s))
        = ((2 : ℝ) ^ s * (2 : ℝ) ^ (-s)) * (1 - zetaReal s) + (2 : ℝ) ^ s * E := by ring
      _ = 1 - zetaReal s + (2 : ℝ) ^ s * E := by rw [h2_mul, one_mul]
      _ = (2 : ℝ) ^ s * E - (2 : ℝ) ^ (-s) - E := by linarith
  have h23_eq : (2 : ℝ) ^ s * (3 : ℝ) ^ (-s) = (2 / 3 : ℝ) ^ s := by
    rw [Real.div_rpow zero_le_two (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv]
  have h2E_le : (2 : ℝ) ^ s * E ≤ 4 * (2 / 3 : ℝ) ^ s := by
    calc (2 : ℝ) ^ s * E ≤ (2 : ℝ) ^ s * (4 * (3 : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = 4 * ((2 : ℝ) ^ s * (3 : ℝ) ^ (-s)) := by ring
      _ = 4 * (2 / 3 : ℝ) ^ s := by rw [h23_eq]
  have h2_le_23 : (2 : ℝ) ^ (-s) ≤ (2 / 3 : ℝ) ^ s := by
    rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by linarith)
  have h3_le_23 : (3 : ℝ) ^ (-s) ≤ (2 / 3 : ℝ) ^ s := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by linarith)
  rw [hratio, abs_div, abs_of_pos hz_pos]
  refine (div_le_self (abs_nonneg _) hz_ge1).trans ?_
  rw [abs_le]
  have h23_nn : 0 ≤ (2 / 3 : ℝ) ^ s := by positivity
  have h2E_nn : 0 ≤ (2 : ℝ) ^ s * E := mul_nonneg (by positivity) hE_nn
  constructor <;> linarith

/-- Big-$O$ form of `eq:dimension-zeta`:
$1 - \zeta(s)^{-1} = 2^{-s}(1 + O((2/3)^s))$ as $s \to \infty$. -/
theorem one_sub_inv_zetaReal_asymp :
    (fun s : ℝ ↦ (1 - (zetaReal s)⁻¹) / (2 : ℝ) ^ (-s) - 1) =O[atTop]
      (fun s : ℝ ↦ (2 / 3 : ℝ) ^ s) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_one_sub_inv_zetaReal_div_two_rpow_sub_one_le hs

private lemma abs_log_one_add_le_two_mul_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  rw [abs_le] at hu
  by_cases h0 : 0 ≤ u
  · have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + u) ≤ u := by
      simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg h0]
    linarith
  · push Not at h0
    have hlog_np : Real.log (1 + u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hneg := neg_log_one_sub_le_two_mul (u := -u) (by linarith) (by linarith)
    rw [sub_neg_eq_add] at hneg
    rw [abs_of_nonpos hlog_np, abs_of_neg h0]
    linarith

/-- Quantitative logarithmic expansion from `eq:dimension-zeta`: for all $s \ge 6$,
$|-\log(1 - \zeta(s)^{-1}) - s \log 2| \le 10 (2/3)^s$. -/
theorem abs_neg_log_one_sub_inv_zetaReal_sub_le {s : ℝ} (hs : 6 ≤ s) :
    |(-Real.log (1 - (zetaReal s)⁻¹)) - s * Real.log 2| ≤ 10 * (2 / 3 : ℝ) ^ s := by
  have hs2 : 2 ≤ s := by linarith
  set u : ℝ := (1 - (zetaReal s)⁻¹) / (2 : ℝ) ^ (-s) - 1
  have hu_le : |u| ≤ 5 * (2 / 3 : ℝ) ^ s :=
    abs_one_sub_inv_zetaReal_div_two_rpow_sub_one_le hs2
  have h23_le : (2 / 3 : ℝ) ^ s ≤ (2 / 3 : ℝ) ^ (6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs
  have h23_6 : (2 / 3 : ℝ) ^ (6 : ℝ) = (2 / 3 : ℝ) ^ (6 : ℕ) := Real.rpow_natCast _ 6
  have hu_half : |u| ≤ 1 / 2 := by
    rw [h23_6] at h23_le
    norm_num at h23_le
    linarith
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-s) := by positivity
  have h1u_pos : 0 < 1 + u := by
    have := (abs_le.mp hu_half).1; linarith
  have hfac : 1 - (zetaReal s)⁻¹ = (2 : ℝ) ^ (-s) * (1 + u) := by
    dsimp only [u]
    field_simp [h2_pos.ne']
    ring
  have hlog : -Real.log (1 - (zetaReal s)⁻¹) - s * Real.log 2 = -Real.log (1 + u) := by
    rw [hfac, Real.log_mul h2_pos.ne' h1u_pos.ne', Real.log_rpow two_pos]
    ring
  rw [hlog, abs_neg]
  exact (abs_log_one_add_le_two_mul_abs hu_half).trans (by linarith)

end ZetaExpansion

/-! ### Corollary 7.2: Comparison with independent points (`cor:dimension-iid`) -/

section CorollaryIID

private lemma exists_log_div_self_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → 0 ≤ Real.log t / t ∧ Real.log t / t ≤ δ := by
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound hδ
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ho
  refine ⟨max 2 T₁, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht2 : 2 ≤ t := (le_max_left 2 T₁).trans ht
  have ht_pos : 0 < t := by linarith
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hb := hT₁ t ((le_max_right 2 T₁).trans ht)
  rw [Real.rpow_one, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg ht_pos.le] at hb
  exact ⟨div_nonneg hlog_nn ht_pos.le, (div_le_iff₀ ht_pos).mpr (by linarith)⟩

private lemma exists_rpow_half_ge_log_pow (r : ℕ) :
    ∃ R₁ : ℝ, 4 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → (Real.log R) ^ r ≤ R ^ (1 / 2 : ℝ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (r : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ho
  refine ⟨max 4 R₁, le_max_left _ _, fun R hR ↦ ?_⟩
  have hR4 : 4 ≤ R := (le_max_left 4 R₁).trans hR
  have hb := hR₁ R ((le_max_right 4 R₁).trans hR)
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.rpow_natCast, one_mul] at hb
  exact hb

/-- Corollary 7.2 (`cor:dimension-iid`, `eq:dimension-leading`, `eq:dimension-iid-comparison`),
quantitative uniform-in-$q$ form: for every integer $r \ge 1$ and $\varepsilon > 0$, there exist
thresholds $D_0, R_0$ such that for all $d \ge D_0$, $R \ge R_0$ with
$d \le c_8(r)(\log R)^r$, and all $1 \le q \le \infty$, writing $N := N_{d,q}(R)$,
(i) $\left|\frac{-\log \eta_{d,r,q}(R)}{dr\, N \log N} - 1\right| \le \varepsilon$,
(ii) $\left|\frac{-\log \eta^{\mathrm{iid}}_{d,r,q}(R)}{dr (\log 2) N} - 1\right| \le \varepsilon$,
(iii) $\left|\frac{-\log \eta_{d,r,q}(R)}{-\log \eta^{\mathrm{iid}}_{d,r,q}(R)} \big/
\frac{\log N}{\log 2} - 1\right| \le \varepsilon$. -/
theorem cor_dimension_iid_uniform {r : ℕ} (hr : 1 ≤ r) :
    ∀ ε > 0, ∃ (D₀ : ℕ) (R₀ : ℝ), 2 ≤ D₀ ∧ 2 ≤ R₀ ∧
      ∀ {d : ℕ} {R : ℝ} {q : ℝ≥0∞},
        D₀ ≤ d → R₀ ≤ R → (d : ℝ) ≤ c8Const r * (Real.log R) ^ r → 1 ≤ q →
        let N : ℝ := (windowCount d q R : ℝ)
        |(-Real.log (deepDensity d r q R)) / (((d * r : ℕ) : ℝ) * N * Real.log N) - 1| ≤ ε ∧
        |(-Real.log (deepDensityIID d r q R)) / (((d * r : ℕ) : ℝ) * Real.log 2 * N) - 1| ≤ ε ∧
        |((-Real.log (deepDensity d r q R)) / (-Real.log (deepDensityIID d r q R))) /
            (Real.log N / Real.log 2) - 1| ≤ ε := by
  obtain ⟨R₅, hR₅_ge2, C₅, hC₅_pos, hthm⟩ := exists_dimension_uniform_asymptotic hr
  obtain ⟨R₁, hR₁_ge4, hR₁⟩ := exists_rpow_half_ge_log_pow r
  intro ε hε
  let δ : ℝ := min (ε / 20) (1 / 12)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : 4 * (5 * δ) ≤ ε := by
    have : δ ≤ ε / 20 := min_le_left _ _
    linarith
  have hδ_le_12 : δ ≤ 1 / 12 := min_le_right _ _
  obtain ⟨T₀, hT₀_ge2, hT₀⟩ := exists_log_div_self_le hδ_pos
  let D₀ : ℕ := max 6 (⌈max (5 / δ) (10 / (Real.log 2 * (5 * δ)))⌉₊ + 1)
  let R₀ : ℝ := max (max R₅ R₁) (Real.exp (max (max T₀ (C₅ / δ)) (1 / δ + 2)))
  have hD₀_ge2 : 2 ≤ D₀ := le_trans (by norm_num) (le_max_left _ _)
  have hR₀_ge2 : 2 ≤ R₀ := le_trans hR₅_ge2 ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨D₀, R₀, hD₀_ge2, hR₀_ge2, fun {d R q} hd hR hdR hq ↦ ?_⟩
  intro N
  have hd_ge6 : 6 ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 1 ≤ d := by omega
  have hdr : 1 < d * r := by
    have : 6 * 1 ≤ d * r := Nat.mul_le_mul hd_ge6 hr
    omega
  have hs_ge_d : (d : ℝ) ≤ ((d * r : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_right (Nat.cast_nonneg d) (by exact_mod_cast hr)
  have hs_ge6 : (6 : ℝ) ≤ ((d * r : ℕ) : ℝ) :=
    (by exact_mod_cast hd_ge6 : (6 : ℝ) ≤ (d : ℝ)).trans hs_ge_d
  have hs_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hR_ge_R5 : R₅ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR_ge_R1 : R₁ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hR_ge_exp : Real.exp (max (max T₀ (C₅ / δ)) (1 / δ + 2)) ≤ R :=
    (le_max_right _ _).trans hR
  have hR_pos : 0 < R := (Real.exp_pos _).trans_le hR_ge_exp
  have hlogR_ge : max (max T₀ (C₅ / δ)) (1 / δ + 2) ≤ Real.log R := by
    rw [← Real.log_exp (max (max T₀ (C₅ / δ)) (1 / δ + 2))]
    exact Real.log_le_log (Real.exp_pos _) hR_ge_exp
  have hlogR_ge_T0 : T₀ ≤ Real.log R := ((le_max_left _ _).trans (le_max_left _ _)).trans hlogR_ge
  have hlogR_ge_C5 : C₅ / δ ≤ Real.log R :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hlogR_ge
  have hlogR_ge_inv : 1 / δ + 2 ≤ Real.log R := (le_max_right _ _).trans hlogR_ge
  have hlogR_pos : 0 < Real.log R := by linarith
  -- Lower bound N ≥ R
  have hN_ge_R : R ≤ N := by
    have hd_le_sqrtR : (d : ℝ) ≤ R ^ (1 / 2 : ℝ) := by
      have h1 : (d : ℝ) ≤ (Real.log R) ^ r :=
        hdR.trans (mul_le_of_le_one_left (pow_nonneg hlogR_pos.le r) (c8Const_le_one hr))
      exact h1.trans (hR₁ R hR_ge_R1)
    have hRd_ge : R ^ (1 / 2 : ℝ) ≤ R / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      calc R ^ (1 / 2 : ℝ) * (d : ℝ)
          ≤ R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hd_le_sqrtR (Real.rpow_nonneg hR_pos.le _)
        _ = R := by rw [← Real.rpow_add hR_pos]; norm_num
    have hR4 : 4 ≤ R := hR₁_ge4.trans hR_ge_R1
    have hsqrt_ge1 : 1 ≤ R ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hd2 : 2 ≤ d := by omega
    have hN_lo := (windowCount_bounds hd1 hq hR_pos.le).1
    calc R = R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hR_pos]; norm_num
      _ = (R ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ ≤ (R / (d : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hRd_ge 2
      _ ≤ (R / (d : ℝ)) ^ d := pow_le_pow_right₀ (hsqrt_ge1.trans hRd_ge) hd2
      _ ≤ N := hN_lo
  have hN_pos : 0 < N := hR_pos.trans_le hN_ge_R
  have hlogN_ge_logR : Real.log R ≤ Real.log N := Real.log_le_log hR_pos hN_ge_R
  have hlogN_pos : 0 < Real.log N := hlogR_pos.trans_le hlogN_ge_logR
  -- Apply Theorem 7.1
  obtain ⟨_, _, _, _, _, hdeep⟩ := hthm hd1 hdr hR_ge_R5 hdR hq
  -- Part (i) with tolerance 5 * δ
  set s : ℝ := ((d * r : ℕ) : ℝ)
  have h5_div_s : 5 / s ≤ δ := by
    have hceil : max (5 / δ) (10 / (Real.log 2 * (5 * δ))) ≤ (d : ℝ) := by
      have hd_ge : ⌈max (5 / δ) (10 / (Real.log 2 * (5 * δ)))⌉₊ ≤ d :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans hd)
      exact (Nat.le_ceil _).trans (by exact_mod_cast hd_ge)
    have h5d : 5 / δ ≤ s := (le_max_left _ _).trans (hceil.trans hs_ge_d)
    rw [div_le_iff₀ hs_pos]
    have := (div_le_iff₀ hδ_pos).mp h5d
    linarith
  have h1_div_s : 1 / s ≤ δ := by
    have : 1 / s ≤ 5 / s := div_le_div_of_nonneg_right (by norm_num) hs_pos.le
    linarith
  have hpart1 : |(-Real.log (deepDensity d r q R)) / (s * N * Real.log N) - 1| ≤ 5 * δ := by
    have hK0_eq : K0Const d r q R = N / zetaReal s := K0Const_def d r q R
    have hz_gt1 : 1 < zetaReal s := one_lt_zetaReal (by linarith)
    have hz_lt2 : zetaReal s < 2 := zetaReal_lt_two (by linarith)
    have hz_pos : 0 < zetaReal s := by linarith
    have hK0_pos : 0 < K0Const d r q R := by rw [hK0_eq]; exact div_pos hN_pos hz_pos
    have hK0_le_N : K0Const d r q R ≤ N := by
      rw [hK0_eq]; exact div_le_self hN_pos.le hz_gt1.le
    have hlogK0_eq : Real.log (K0Const d r q R) = Real.log N - Real.log (zetaReal s) := by
      rw [hK0_eq, Real.log_div hN_pos.ne' hz_pos.ne']
    have hlogz_nn : 0 ≤ Real.log (zetaReal s) := Real.log_nonneg hz_gt1.le
    have hlogz_le1 : Real.log (zetaReal s) ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [← Real.log_exp 1]
      exact Real.log_le_log hz_pos (hz_lt2.le.trans h2e)
    have hlogK0_ge1 : 1 ≤ Real.log (K0Const d r q R) := by
      rw [hlogK0_eq]
      have : 2 ≤ Real.log R := by linarith [div_pos one_pos hδ_pos]
      linarith
    have hphi_div : Phi s (K0Const d r q R) / (s * N * Real.log N) =
        ((s - 1) / s) * (zetaReal s)⁻¹ * (Real.log (K0Const d r q R) / Real.log N) +
        (zetaReal s)⁻¹ * (Real.log (Real.log (K0Const d r q R)) / Real.log N) := by
      rw [Phi_def, hK0_eq]
      field_simp [hs_pos.ne', hN_pos.ne', hlogN_pos.ne', hz_pos.ne']
    have hstep_thm : |(-Real.log (deepDensity d r q R)) / (s * N * Real.log N) -
        Phi s (K0Const d r q R) / (s * N * Real.log N)| ≤ δ := by
      rw [← sub_div, abs_div, abs_of_pos (mul_pos (mul_pos hs_pos hN_pos) hlogN_pos)]
      calc |(-Real.log (deepDensity d r q R)) - Phi s (K0Const d r q R)| /
            (s * N * Real.log N)
          ≤ (C₅ * s * N) / (s * N * Real.log N) :=
            div_le_div_of_nonneg_right hdeep (by positivity)
        _ = C₅ / Real.log N := by field_simp [hs_pos.ne', hN_pos.ne', hlogN_pos.ne']
        _ ≤ C₅ / Real.log R := div_le_div_of_nonneg_left hC₅_pos.le hlogR_pos hlogN_ge_logR
        _ ≤ δ := (div_le_iff₀ hlogR_pos).mpr ((div_le_iff₀ hδ_pos).mp hlogR_ge_C5 |>.trans_eq
            (mul_comm _ _))
    -- Bound the three factors in [1 - δ, 1]
    have ha_bounds : 1 - δ ≤ (s - 1) / s ∧ (s - 1) / s ≤ 1 := by
      rw [sub_div, div_self hs_pos.ne']
      exact ⟨by linarith, by linarith [div_pos one_pos hs_pos]⟩
    have hb_bounds : 1 - δ ≤ (zetaReal s)⁻¹ ∧ (zetaReal s)⁻¹ ≤ 1 := by
      obtain ⟨_, hE_le⟩ := zetaReal_sub_one_sub_two_rpow_le_four (by linarith : 2 ≤ s)
      have h2_le_inv : (2 : ℝ) ^ (-s) ≤ 1 / s := by
        have hs_le_2s : s ≤ (2 : ℝ) ^ s := by
          have : Real.log s ≤ s * Real.log 2 := by
            have h1 : Real.log s ≤ s / 2 := by
              have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
              have := Real.log_le_sub_one_of_pos (show 0 < s / 2 by linarith)
              have hls : Real.log s = Real.log 2 + Real.log (s / 2) := by
                rw [← Real.log_mul two_ne_zero (by linarith),
                  show 2 * (s / 2) = s by ring]
              linarith [Real.log_two_lt_d9]
            have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have h2e : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
                  rw [← Real.exp_nat_mul]
                  norm_num
                  linarith [Real.exp_one_lt_d9]
                exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le zero_le_two (by norm_num)).mp hsq
              rw [← Real.log_exp (1 / 2 : ℝ)]
              exact Real.log_le_log (Real.exp_pos _) h2e
            nlinarith only [h1, hlog2_gt, hs_pos]
          calc s = Real.exp (Real.log s) := (Real.exp_log hs_pos).symm
            _ ≤ Real.exp (Real.log 2 * s) := Real.exp_le_exp.mpr (by linarith)
            _ = (2 : ℝ) ^ s := (Real.rpow_def_of_pos two_pos s).symm
        rw [Real.rpow_neg zero_le_two, one_div]
        exact inv_anti₀ hs_pos hs_le_2s
      have h3_le_2 : (3 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos two_pos (by norm_num) (by linarith)
      have hsub_le : 1 - (zetaReal s)⁻¹ ≤ 5 / s := by
        have h1 : 1 - (zetaReal s)⁻¹ = (zetaReal s - 1) / zetaReal s := by
          field_simp [hz_pos.ne']
        rw [h1]
        refine (div_le_self (by linarith) hz_gt1.le).trans ?_
        have h5s : 1 / s + 4 * (1 / s) = 5 / s := by ring
        linarith
      exact ⟨by linarith, inv_le_one_of_one_le₀ hz_gt1.le⟩
    have hc_bounds : 1 - δ ≤ Real.log (K0Const d r q R) / Real.log N ∧
        Real.log (K0Const d r q R) / Real.log N ≤ 1 := by
      rw [hlogK0_eq, sub_div, div_self hlogN_pos.ne']
      have hdiv_le : Real.log (zetaReal s) / Real.log N ≤ δ := by
        calc Real.log (zetaReal s) / Real.log N
            ≤ 1 / Real.log R := div_le_div₀ zero_le_one hlogz_le1 hlogR_pos hlogN_ge_logR
          _ ≤ δ := (div_le_iff₀ hlogR_pos).mpr (by
              have : 1 / δ ≤ Real.log R := by linarith
              have := (div_le_iff₀ hδ_pos).mp this
              linarith)
      exact ⟨by linarith, by linarith [div_nonneg hlogz_nn hlogN_pos.le]⟩
    have habc_err : |((s - 1) / s) * (zetaReal s)⁻¹ *
        (Real.log (K0Const d r q R) / Real.log N) - 1| ≤ 3 * δ := by
      set a := (s - 1) / s
      set b := (zetaReal s)⁻¹
      set c := Real.log (K0Const d r q R) / Real.log N
      have h1d_nn : 0 ≤ 1 - δ := by linarith
      have hab_lo : 1 - 2 * δ ≤ a * b := by
        calc 1 - 2 * δ ≤ (1 - δ) * (1 - δ) := by nlinarith only [hδ_pos]
          _ ≤ a * b := mul_le_mul ha_bounds.1 hb_bounds.1 h1d_nn (by linarith)
      have hab_hi : a * b ≤ 1 := by nlinarith only [ha_bounds.1, ha_bounds.2, hb_bounds.1,
        hb_bounds.2, hδ_le_12]
      have habc_lo : 1 - 3 * δ ≤ a * b * c := by
        have h2d_nn : 0 ≤ 1 - 2 * δ := by linarith
        calc 1 - 3 * δ ≤ (1 - 2 * δ) * (1 - δ) := by nlinarith only [hδ_pos]
          _ ≤ (a * b) * c := mul_le_mul hab_lo hc_bounds.1 h1d_nn (by linarith)
      have habc_hi : a * b * c ≤ 1 := by nlinarith only [hab_lo, hab_hi, hc_bounds.1,
        hc_bounds.2, hδ_le_12]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hll_err : 0 ≤ (zetaReal s)⁻¹ * (Real.log (Real.log (K0Const d r q R)) / Real.log N) ∧
        (zetaReal s)⁻¹ * (Real.log (Real.log (K0Const d r q R)) / Real.log N) ≤ δ := by
      have hll_nn : 0 ≤ Real.log (Real.log (K0Const d r q R)) := Real.log_nonneg hlogK0_ge1
      have hll_le : Real.log (Real.log (K0Const d r q R)) ≤ Real.log (Real.log N) :=
        Real.log_le_log (by linarith) (Real.log_le_log hK0_pos hK0_le_N)
      have hT := hT₀ (Real.log N) (hlogR_ge_T0.trans hlogN_ge_logR)
      refine ⟨mul_nonneg (inv_nonneg.mpr hz_pos.le) (div_nonneg hll_nn hlogN_pos.le), ?_⟩
      calc (zetaReal s)⁻¹ * (Real.log (Real.log (K0Const d r q R)) / Real.log N)
          ≤ 1 * (Real.log (Real.log N) / Real.log N) :=
            mul_le_mul hb_bounds.2 (div_le_div_of_nonneg_right hll_le hlogN_pos.le)
              (div_nonneg hll_nn hlogN_pos.le) zero_le_one
        _ ≤ δ := by linarith [hT.2]
    have hphi_err : |Phi s (K0Const d r q R) / (s * N * Real.log N) - 1| ≤ 4 * δ := by
      rw [hphi_div]
      have h1 := (abs_le.mp habc_err).1
      have h2 := (abs_le.mp habc_err).2
      rw [abs_le]
      exact ⟨by linarith [hll_err.1], by linarith [hll_err.2]⟩
    have htri := abs_sub_le ((-Real.log (deepDensity d r q R)) / (s * N * Real.log N))
      (Phi s (K0Const d r q R) / (s * N * Real.log N)) 1
    linarith
  -- Part (ii) with tolerance 5 * δ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpart2 : |(-Real.log (deepDensityIID d r q R)) / (s * Real.log 2 * N) - 1| ≤ 5 * δ := by
    have hsimp : (-Real.log (deepDensityIID d r q R)) / (s * Real.log 2 * N) - 1 =
        ((-Real.log (1 - (zetaReal s)⁻¹)) - s * Real.log 2) / (s * Real.log 2) := by
      rw [neg_log_deepDensityIID, iidNonRFreeProb_def]
      field_simp [hs_pos.ne', hlog2_pos.ne', hN_pos.ne']
      dsimp only [s, N]; ring
    rw [hsimp, abs_div, abs_of_pos (mul_pos hs_pos hlog2_pos)]
    have hzeta_log := abs_neg_log_one_sub_inv_zetaReal_sub_le hs_ge6
    have h23_le1 : (2 / 3 : ℝ) ^ s ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have h10_le : 10 / (s * Real.log 2) ≤ 5 * δ := by
      have hceil : max (5 / δ) (10 / (Real.log 2 * (5 * δ))) ≤ (d : ℝ) := by
        have hd_ge : ⌈max (5 / δ) (10 / (Real.log 2 * (5 * δ)))⌉₊ ≤ d :=
          (Nat.le_succ _).trans ((le_max_right _ _).trans hd)
        exact (Nat.le_ceil _).trans (by exact_mod_cast hd_ge)
      have h10s : 10 / (Real.log 2 * (5 * δ)) ≤ s := (le_max_right _ _).trans (hceil.trans hs_ge_d)
      rw [div_le_iff₀ (mul_pos hs_pos hlog2_pos)]
      have := (div_le_iff₀ (by positivity : 0 < Real.log 2 * (5 * δ))).mp h10s
      linarith
    calc |(-Real.log (1 - (zetaReal s)⁻¹)) - s * Real.log 2| / (s * Real.log 2)
        ≤ (10 * (2 / 3 : ℝ) ^ s) / (s * Real.log 2) :=
          div_le_div_of_nonneg_right hzeta_log (by positivity)
      _ ≤ 10 / (s * Real.log 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith
      _ ≤ 5 * δ := h10_le
  -- Part (iii) from parts (i) and (ii)
  have hpart3 : |((-Real.log (deepDensity d r q R)) / (-Real.log (deepDensityIID d r q R))) /
      (Real.log N / Real.log 2) - 1| ≤ ε := by
    set X := (-Real.log (deepDensity d r q R)) / (s * N * Real.log N)
    set Y := (-Real.log (deepDensityIID d r q R)) / (s * Real.log 2 * N)
    have hY_ge : 1 / 2 ≤ Y := by
      have := (abs_le.mp hpart2).1
      linarith
    have hY_pos : 0 < Y := by linarith
    have hratio : ((-Real.log (deepDensity d r q R)) / (-Real.log (deepDensityIID d r q R))) /
        (Real.log N / Real.log 2) = X / Y := by
      have hηiid_ne : -Real.log (deepDensityIID d r q R) ≠ 0 := by
        intro h0
        have : Y = 0 := by simp [Y, h0]
        linarith
      dsimp only [X, Y]
      field_simp [hs_pos.ne', hN_pos.ne', hlogN_pos.ne', hlog2_pos.ne', hηiid_ne]
    rw [hratio, div_sub_one hY_pos.ne', abs_div, abs_of_pos hY_pos]
    have hXY : |X - Y| ≤ 10 * δ := by
      have htri := abs_sub_le X 1 Y
      rw [abs_sub_comm 1 Y] at htri
      linarith
    calc |X - Y| / Y ≤ (10 * δ) / (1 / 2) := div_le_div₀ (by positivity) hXY (by norm_num) hY_ge
      _ = 20 * δ := by ring
      _ ≤ ε := by linarith
  exact ⟨hpart1.trans (by linarith), hpart2.trans (by linarith), hpart3⟩

/-- Corollary 7.2 (`cor:dimension-iid`), sequence form: along any integer sequences
$d_n, R_n \to \infty$ with $d_n \le c_8(r)(\log R_n)^r$ and arbitrary $1 \le q_n \le \infty$,
all three asymptotic ratios converge to $1$. -/
theorem cor_dimension_iid_seq {r : ℕ} (hr : 1 ≤ r)
    {d R : ℕ → ℕ} {q : ℕ → ℝ≥0∞}
    (hd : Tendsto d atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hdR : ∀ᶠ n in atTop, (d n : ℝ) ≤ c8Const r * (Real.log (R n : ℝ)) ^ r)
    (hq : ∀ᶠ n in atTop, 1 ≤ q n) :
    Tendsto (fun n ↦
        (-Real.log (deepDensity (d n) r (q n) (R n : ℝ))) /
          (((d n * r : ℕ) : ℝ) * (windowCount (d n) (q n) (R n : ℝ) : ℝ) *
            Real.log (windowCount (d n) (q n) (R n : ℝ) : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun n ↦
        (-Real.log (deepDensityIID (d n) r (q n) (R n : ℝ))) /
          (((d n * r : ℕ) : ℝ) * Real.log 2 *
            (windowCount (d n) (q n) (R n : ℝ) : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun n ↦
        ((-Real.log (deepDensity (d n) r (q n) (R n : ℝ))) /
          (-Real.log (deepDensityIID (d n) r (q n) (R n : ℝ)))) /
          (Real.log (windowCount (d n) (q n) (R n : ℝ) : ℝ) / Real.log 2)) atTop (𝓝 1) := by
  have h1 : ∀ ε > 0, ∀ᶠ n in atTop,
      |(-Real.log (deepDensity (d n) r (q n) (R n : ℝ))) /
          (((d n * r : ℕ) : ℝ) * (windowCount (d n) (q n) (R n : ℝ) : ℝ) *
            Real.log (windowCount (d n) (q n) (R n : ℝ) : ℝ)) - 1| ≤ ε ∧
      |(-Real.log (deepDensityIID (d n) r (q n) (R n : ℝ))) /
          (((d n * r : ℕ) : ℝ) * Real.log 2 *
            (windowCount (d n) (q n) (R n : ℝ) : ℝ)) - 1| ≤ ε ∧
      |((-Real.log (deepDensity (d n) r (q n) (R n : ℝ))) /
          (-Real.log (deepDensityIID (d n) r (q n) (R n : ℝ)))) /
          (Real.log (windowCount (d n) (q n) (R n : ℝ) : ℝ) / Real.log 2) - 1| ≤ ε := by
    intro ε hε
    obtain ⟨D₀, R₀, _, _, hunif⟩ := cor_dimension_iid_uniform hr ε hε
    have hev_d : ∀ᶠ n in atTop, D₀ ≤ d n := hd.eventually_ge_atTop D₀
    have hev_R : ∀ᶠ n in atTop, R₀ ≤ (R n : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hR).eventually_ge_atTop R₀
    filter_upwards [hev_d, hev_R, hdR, hq] with n hdn hRn hdRn hqn
    exact hunif hdn hRn hdRn hqn
  refine ⟨?_, ?_, ?_⟩ <;> rw [Metric.tendsto_atTop] <;> intro ε hε
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h1 (ε / 2) (half_pos hε))
    exact ⟨N, fun n hn ↦ (hN n hn).1.trans_lt (half_lt_self hε)⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h1 (ε / 2) (half_pos hε))
    exact ⟨N, fun n hn ↦ (hN n hn).2.1.trans_lt (half_lt_self hε)⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h1 (ε / 2) (half_pos hε))
    exact ⟨N, fun n hn ↦ (hN n hn).2.2.trans_lt (half_lt_self hε)⟩

end CorollaryIID

/-! ### Corollary 7.3: Explicit growing-box example (`cor:dimension-box-example`) -/

section CorollaryBoxExample

private lemma boxRadius_bounds (d : ℕ) :
    Real.exp ((d : ℝ) ^ 2) ≤ (boxRadius d : ℝ) ∧
      (boxRadius d : ℝ) < Real.exp ((d : ℝ) ^ 2) + 1 := by
  rw [boxRadius_def]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (Real.exp_pos _).le⟩

private lemma boxWindowCount_log_bounds {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) ≤ Real.log (boxWindowCount d : ℝ) ∧
      Real.log (boxWindowCount d : ℝ) ≤
        (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) +
          (3 / 2 : ℝ) * (d : ℝ) * Real.exp (-((d : ℝ) ^ 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨hR_lo, hR_hi⟩ := boxRadius_bounds d
  have he_pos : 0 < Real.exp ((d : ℝ) ^ 2) := Real.exp_pos _
  have hN_eq : (boxWindowCount d : ℝ) = (2 * (boxRadius d : ℝ) + 1) ^ d := by
    rw [boxWindowCount_def, boxWindowCount_eq]
    push_cast; rfl
  have hlog_eq : Real.log (boxWindowCount d : ℝ) =
      (d : ℝ) * Real.log (2 * (boxRadius d : ℝ) + 1) := by
    rw [hN_eq, Real.log_pow]
  rw [hlog_eq]
  have hlo_base : Real.log 2 + (d : ℝ) ^ 2 ≤ Real.log (2 * (boxRadius d : ℝ) + 1) := by
    have h1 : 2 * Real.exp ((d : ℝ) ^ 2) ≤ 2 * (boxRadius d : ℝ) + 1 := by linarith
    calc Real.log 2 + (d : ℝ) ^ 2
        = Real.log (2 * Real.exp ((d : ℝ) ^ 2)) := by
            rw [Real.log_mul two_ne_zero he_pos.ne', Real.log_exp]
      _ ≤ Real.log (2 * (boxRadius d : ℝ) + 1) := Real.log_le_log (by positivity) h1
  have hhi_base : Real.log (2 * (boxRadius d : ℝ) + 1) ≤
      Real.log 2 + (d : ℝ) ^ 2 + (3 / 2 : ℝ) * Real.exp (-((d : ℝ) ^ 2)) := by
    have h1 : 2 * (boxRadius d : ℝ) + 1 ≤
        2 * Real.exp ((d : ℝ) ^ 2) * (1 + (3 / 2 : ℝ) * Real.exp (-((d : ℝ) ^ 2))) := by
      have hmul : 2 * Real.exp ((d : ℝ) ^ 2) * (1 + (3 / 2 : ℝ) * Real.exp (-((d : ℝ) ^ 2))) =
          2 * Real.exp ((d : ℝ) ^ 2) + 3 := by
        rw [mul_add, mul_one, Real.exp_neg]
        field_simp [he_pos.ne']
      rw [hmul]; linarith
    have hfac_pos : 0 < 1 + (3 / 2 : ℝ) * Real.exp (-((d : ℝ) ^ 2)) := by positivity
    calc Real.log (2 * (boxRadius d : ℝ) + 1)
        ≤ Real.log (2 * Real.exp ((d : ℝ) ^ 2) *
            (1 + (3 / 2 : ℝ) * Real.exp (-((d : ℝ) ^ 2)))) :=
          Real.log_le_log (by linarith) h1
      _ = Real.log 2 + (d : ℝ) ^ 2 +
            Real.log (1 + (3 / 2 : ℝ) * Real.exp (-((d : ℝ) ^ 2))) := by
          rw [Real.log_mul (by positivity) hfac_pos.ne',
            Real.log_mul two_ne_zero he_pos.ne', Real.log_exp]
      _ ≤ Real.log 2 + (d : ℝ) ^ 2 + (3 / 2 : ℝ) * Real.exp (-((d : ℝ) ^ 2)) := by
          linarith [Real.log_le_sub_one_of_pos hfac_pos]
  constructor
  · calc (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ)
        = (d : ℝ) * (Real.log 2 + (d : ℝ) ^ 2) := by ring
      _ ≤ (d : ℝ) * Real.log (2 * (boxRadius d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlo_base hd_pos.le
  · calc (d : ℝ) * Real.log (2 * (boxRadius d : ℝ) + 1)
        ≤ (d : ℝ) * (Real.log 2 + (d : ℝ) ^ 2 +
            (3 / 2 : ℝ) * Real.exp (-((d : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hhi_base hd_pos.le
      _ = (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) +
            (3 / 2 : ℝ) * (d : ℝ) * Real.exp (-((d : ℝ) ^ 2)) := by ring

/-- Corollary 7.3 (`cor:dimension-box-example`, `eq:dimension-box-expansion`):
for $R_d = \lceil e^{d^2} \rceil$ and $N_d = N_{d,\infty}(R_d) = (2 R_d + 1)^d$,
$\frac{-\log \eta_{d,1,\infty}(R_d)}{N_d} = d^4 - d^3 + (\log 2) d^2 + 3 d \log d + O(d)$
as $d \to \infty$. -/
theorem cor_dimension_box_expansion :
    (fun d : ℕ ↦
        (-Real.log (deepDensity d 1 ⊤ (boxRadius d : ℝ))) / (boxWindowCount d : ℝ) -
          ((d : ℝ) ^ 4 - (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) ^ 2 +
            3 * (d : ℝ) * Real.log (d : ℝ))) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ)) := by
  obtain ⟨R₅, _, C₅, hC₅_pos, hthm⟩ := exists_dimension_uniform_asymptotic (r := 1) le_rfl
  have hR_tendsto : Tendsto (fun d : ℕ ↦ (boxRadius d : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun d ↦ (boxRadius_bounds d).1) ?_
    refine Real.tendsto_exp_atTop.comp ?_
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact hsq.comp tendsto_natCast_atTop_atTop
  have hpoly_zero : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 4 / (2 : ℝ) ^ d) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 4 one_lt_two
  have hpoly_le1 : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 4 / (2 : ℝ) ^ d ≤ 1 := by
    filter_upwards [hpoly_zero.eventually (Iio_mem_nhds one_pos)] with d hd
    exact hd.le
  refine IsBigO.of_bound (C₅ + 100) ?_
  filter_upwards [eventually_ge_atTop 128, hR_tendsto.eventually_ge_atTop R₅, hpoly_le1] with
      d hd128 hR5 hpoly
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hdr : 1 < d * 1 := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hd_ge128 : (128 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd128
  have hR_lo : Real.exp ((d : ℝ) ^ 2) ≤ (boxRadius d : ℝ) := (boxRadius_bounds d).1
  have hlogR_ge : (d : ℝ) ^ 2 ≤ Real.log (boxRadius d : ℝ) := by
    rw [← Real.log_exp ((d : ℝ) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hR_lo
  have hdR : (d : ℝ) ≤ c8Const 1 * (Real.log (boxRadius d : ℝ)) ^ 1 := by
    rw [c8Const_def, pow_one, pow_one]
    norm_num
    nlinarith only [hd_ge128, hlogR_ge]
  obtain ⟨_, _, _, _, _, hdeep⟩ := hthm hd1 hdr hR5 hdR le_top
  simp only [mul_one] at hdeep
  set N : ℝ := (boxWindowCount d : ℝ)
  have hN_eq_win : (windowCount d ⊤ (boxRadius d : ℝ) : ℝ) = N := by
    rw [show N = (boxWindowCount d : ℝ) from rfl, boxWindowCount_def]
  rw [hN_eq_win] at hdeep
  have hN_ge3 : (3 : ℝ) ≤ N := by
    have hR1 : 1 ≤ boxRadius d := by
      have : (1 : ℝ) ≤ (boxRadius d : ℝ) := (Real.one_le_exp (sq_nonneg _)).trans hR_lo
      exact_mod_cast this
    have hcard : 3 ≤ boxWindowCount d := by
      rw [boxWindowCount_def, boxWindowCount_eq]
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ (2 * boxRadius d + 1) ^ 1 := pow_le_pow_left' (by omega) 1
        _ ≤ (2 * boxRadius d + 1) ^ d := Nat.pow_le_pow_right (by omega) hd1
    rw [show N = (boxWindowCount d : ℝ) from rfl]
    exact_mod_cast hcard
  have hN_pos : 0 < N := by linarith
  -- Step 1: Theorem 7.1 error divided by N
  have hstep1 : |(-Real.log (deepDensity d 1 ⊤ (boxRadius d : ℝ))) / N -
      Phi (d : ℝ) (K0Const d 1 ⊤ (boxRadius d : ℝ)) / N| ≤ C₅ * (d : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    exact hdeep
  -- Step 2: Stability error |Phi d K0 - Phi d N| / N ≤ 60 * d^4 / 2^d ≤ 60
  obtain ⟨hlogN_lo, hlogN_hi⟩ := boxWindowCount_log_bounds hd2
  have hlogN_le_2d3 : Real.log N ≤ 2 * (d : ℝ) ^ 3 := by
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hexp_le1 : Real.exp (-((d : ℝ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hlin : Real.log 2 * (d : ℝ) + (3 / 2 : ℝ) * (d : ℝ) * Real.exp (-((d : ℝ) ^ 2)) ≤
        3 * (d : ℝ) := by nlinarith only [hlog2_lt1, hexp_le1, hd_pos]
    have h3d : 3 * (d : ℝ) ≤ (d : ℝ) ^ 3 := by
      have hsq : 4 ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_ge2]
      nlinarith only [hsq, hd_pos]
    linarith
  have hstep2 : |Phi (d : ℝ) (K0Const d 1 ⊤ (boxRadius d : ℝ)) / N -
      Phi (d : ℝ) N / N| ≤ 60 := by
    rw [← sub_div, abs_div, abs_of_pos hN_pos]
    have hK0_eq : K0Const d 1 ⊤ (boxRadius d : ℝ) = N / zetaReal (d : ℝ) := by
      rw [K0Const_def, mul_one, hN_eq_win]
    have hzeta_gt1 : 1 < zetaReal (d : ℝ) := one_lt_zetaReal (by linarith)
    have hzeta_pos : 0 < zetaReal (d : ℝ) := by linarith
    obtain ⟨_, hE_le⟩ := zetaReal_sub_one_sub_two_rpow_le_four hd_ge2
    have h3_le_2 : (3 : ℝ) ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos two_pos (by norm_num) (by linarith)
    have h1_sub_inv : 1 - (zetaReal (d : ℝ))⁻¹ ≤ 5 / (2 : ℝ) ^ d := by
      have h1 : 1 - (zetaReal (d : ℝ))⁻¹ = (zetaReal (d : ℝ) - 1) / zetaReal (d : ℝ) := by
        field_simp [hzeta_pos.ne']
      rw [h1]
      have h2eq : (2 : ℝ) ^ (-(d : ℝ)) = ((2 : ℝ) ^ d)⁻¹ := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
      refine (div_le_self (by linarith) hzeta_gt1.le).trans ?_
      rw [div_eq_mul_inv, ← h2eq]
      linarith
    have hE_abs : |K0Const d 1 ⊤ (boxRadius d : ℝ) - N| ≤ N * (5 / (2 : ℝ) ^ d) := by
      have hsub : K0Const d 1 ⊤ (boxRadius d : ℝ) - N = -N * (1 - (zetaReal (d : ℝ))⁻¹) := by
        rw [hK0_eq, div_eq_mul_inv]; ring
      have hnn : 0 ≤ 1 - (zetaReal (d : ℝ))⁻¹ := by
        linarith [inv_le_one_of_one_le₀ hzeta_gt1.le]
      rw [hsub, abs_mul, abs_neg, abs_of_pos hN_pos, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left h1_sub_inv hN_pos.le
    have h5_div_2d : 5 / (2 : ℝ) ^ d ≤ 1 / 2 := by
      have h2d : (10 : ℝ) ≤ (2 : ℝ) ^ d := by
        have h2_4 : (16 : ℝ) ≤ (2 : ℝ) ^ d := by
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ one_le_two (by omega)
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hE_half : |K0Const d 1 ⊤ (boxRadius d : ℝ) - N| ≤ N / 2 := by
      calc |K0Const d 1 ⊤ (boxRadius d : ℝ) - N|
          ≤ N * (5 / (2 : ℝ) ^ d) := hE_abs
        _ ≤ N * (1 / 2) := mul_le_mul_of_nonneg_left h5_div_2d hN_pos.le
        _ = N / 2 := by ring
    have hstab := abs_Phi_add_sub_Phi_le hd2 (K := N)
      (E := K0Const d 1 ⊤ (boxRadius d : ℝ) - N) hN_ge3 hE_half
    rw [add_sub_cancel, c2Const_def] at hstab
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    calc |Phi (d : ℝ) (K0Const d 1 ⊤ (boxRadius d : ℝ)) - Phi (d : ℝ) N| / N
        ≤ (6 * (d : ℝ) * |K0Const d 1 ⊤ (boxRadius d : ℝ) - N| * Real.log N) / N :=
          div_le_div_of_nonneg_right hstab hN_pos.le
      _ ≤ (6 * (d : ℝ) * (N * (5 / (2 : ℝ) ^ d)) * (2 * (d : ℝ) ^ 3)) / N := by gcongr
      _ = 60 * ((d : ℝ) ^ 4 / (2 : ℝ) ^ d) := by field_simp [hN_pos.ne']; ring
      _ ≤ 60 * 1 := by gcongr
      _ = 60 := mul_one _
  -- Step 3: Expand Phi d N / N
  have hstep3 : |Phi (d : ℝ) N / N -
      ((d : ℝ) ^ 4 - (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) ^ 2 +
        3 * (d : ℝ) * Real.log (d : ℝ))| ≤ 6 * (d : ℝ) := by
    have hphi_eq : Phi (d : ℝ) N / N =
        ((d : ℝ) - 1) * Real.log N + (d : ℝ) * Real.log (Real.log N) := by
      rw [Phi_def]; field_simp [hN_pos.ne']
    rw [hphi_eq]
    have hE1_le : (3 / 2 : ℝ) * (d : ℝ) * Real.exp (-((d : ℝ) ^ 2)) ≤ 3 / (2 * (d : ℝ)) := by
      have hexp_ge : (d : ℝ) ^ 2 ≤ Real.exp ((d : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp ((d : ℝ) ^ 2)]
      rw [Real.exp_neg]
      calc (3 / 2 : ℝ) * (d : ℝ) * (Real.exp ((d : ℝ) ^ 2))⁻¹
          ≤ (3 / 2 : ℝ) * (d : ℝ) * ((d : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hd_pos) hexp_ge) (by positivity)
        _ = 3 / (2 * (d : ℝ)) := by field_simp [hd_pos.ne']
    have hterm1 : |((d : ℝ) - 1) * Real.log N -
        ((d : ℝ) ^ 4 - (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) ^ 2)| ≤ 3 * (d : ℝ) := by
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hd1_nn : 0 ≤ (d : ℝ) - 1 := by linarith
      have hlo : ((d : ℝ) - 1) * ((d : ℝ) ^ 3 + Real.log 2 * (d : ℝ)) ≤
          ((d : ℝ) - 1) * Real.log N := mul_le_mul_of_nonneg_left hlogN_lo hd1_nn
      have hhi : ((d : ℝ) - 1) * Real.log N ≤
          ((d : ℝ) - 1) * ((d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) + 3 / (2 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (hlogN_hi.trans (by linarith)) hd1_nn
      have hrem : ((d : ℝ) - 1) * (3 / (2 * (d : ℝ))) ≤ 2 := by
        have : ((d : ℝ) - 1) * (3 / (2 * (d : ℝ))) = 3 / 2 - 3 / (2 * (d : ℝ)) := by
          field_simp [hd_pos.ne']
        rw [this]
        linarith [div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 2 * (d : ℝ))]
      rw [abs_le]
      constructor
      · nlinarith only [hlo, hlog2_le1, hd_pos]
      · nlinarith only [hhi, hrem, hlog2_pos, hd_ge2]
    have hterm2 : |(d : ℝ) * Real.log (Real.log N) - 3 * (d : ℝ) * Real.log (d : ℝ)| ≤
        3 * (d : ℝ) := by
      have hd3_pos : 0 < (d : ℝ) ^ 3 := pow_pos hd_pos 3
      have hlogN_ge_d3 : (d : ℝ) ^ 3 ≤ Real.log N := by
        linarith [mul_pos (Real.log_pos one_lt_two) hd_pos]
      have hlogN_le_fac : Real.log N ≤ (d : ℝ) ^ 3 * (1 + 3 / (d : ℝ) ^ 2) := by
        have hmul : (d : ℝ) ^ 3 * (1 + 3 / (d : ℝ) ^ 2) = (d : ℝ) ^ 3 + 3 * (d : ℝ) := by
          field_simp [hd_pos.ne']
        rw [hmul]
        have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        have h32 : 3 / (2 * (d : ℝ)) ≤ (d : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hd_ge2]
        nlinarith only [hlogN_hi, hE1_le, hlog2_lt1, h32, hd_pos]
      have hll_lo : 3 * Real.log (d : ℝ) ≤ Real.log (Real.log N) := by
        calc 3 * Real.log (d : ℝ) = Real.log ((d : ℝ) ^ 3) := by rw [Real.log_pow]; push_cast; ring
          _ ≤ Real.log (Real.log N) := Real.log_le_log hd3_pos hlogN_ge_d3
      have hll_hi : Real.log (Real.log N) ≤ 3 * Real.log (d : ℝ) + 3 / (d : ℝ) ^ 2 := by
        have hfac_pos : 0 < 1 + 3 / (d : ℝ) ^ 2 := by positivity
        calc Real.log (Real.log N)
            ≤ Real.log ((d : ℝ) ^ 3 * (1 + 3 / (d : ℝ) ^ 2)) :=
              Real.log_le_log (hd3_pos.trans_le hlogN_ge_d3) hlogN_le_fac
          _ = Real.log ((d : ℝ) ^ 3) + Real.log (1 + 3 / (d : ℝ) ^ 2) :=
              Real.log_mul hd3_pos.ne' hfac_pos.ne'
          _ = 3 * Real.log (d : ℝ) + Real.log (1 + 3 / (d : ℝ) ^ 2) := by
              rw [Real.log_pow]; push_cast; ring
          _ ≤ 3 * Real.log (d : ℝ) + 3 / (d : ℝ) ^ 2 := by
              linarith [Real.log_le_sub_one_of_pos hfac_pos]
      have hrem2 : (d : ℝ) * (3 / (d : ℝ) ^ 2) ≤ 3 * (d : ℝ) := by
        have : (d : ℝ) * (3 / (d : ℝ) ^ 2) = 3 / (d : ℝ) := by field_simp [hd_pos.ne']
        rw [this, div_le_iff₀ hd_pos]
        nlinarith only [hd_ge2]
      rw [abs_le]
      constructor
      · nlinarith only [hll_lo, hd_pos]
      · nlinarith only [hll_hi, hrem2, hd_pos]
    have hsplit : ((d : ℝ) - 1) * Real.log N + (d : ℝ) * Real.log (Real.log N) -
        ((d : ℝ) ^ 4 - (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) ^ 2 +
          3 * (d : ℝ) * Real.log (d : ℝ)) =
        (((d : ℝ) - 1) * Real.log N -
          ((d : ℝ) ^ 4 - (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) ^ 2)) +
        ((d : ℝ) * Real.log (Real.log N) - 3 * (d : ℝ) * Real.log (d : ℝ)) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  -- Combine Steps 1–3
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hd_pos.le]
  have htri1 := abs_sub_le ((-Real.log (deepDensity d 1 ⊤ (boxRadius d : ℝ))) / N)
    (Phi (d : ℝ) (K0Const d 1 ⊤ (boxRadius d : ℝ)) / N)
    ((d : ℝ) ^ 4 - (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) ^ 2 + 3 * (d : ℝ) * Real.log (d : ℝ))
  have htri2 := abs_sub_le (Phi (d : ℝ) (K0Const d 1 ⊤ (boxRadius d : ℝ)) / N)
    (Phi (d : ℝ) N / N)
    ((d : ℝ) ^ 4 - (d : ℝ) ^ 3 + Real.log 2 * (d : ℝ) ^ 2 + 3 * (d : ℝ) * Real.log (d : ℝ))
  linarith

/-- Corollary 7.3 (`cor:dimension-box-example`, `eq:dimension-box-iid`):
for the independent model along $R_d = \lceil e^{d^2} \rceil$,
$\frac{-\log \eta^{\mathrm{iid}}_{d,1,\infty}(R_d)}{N_d} = d \log 2 + o(1)$ as $d \to \infty$. -/
theorem cor_dimension_box_iid :
    Tendsto (fun d : ℕ ↦
        (-Real.log (deepDensityIID d 1 ⊤ (boxRadius d : ℝ))) / (boxWindowCount d : ℝ) -
          (d : ℝ) * Real.log 2)
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun d : ℕ ↦ 10 * (2 / 3 : ℝ) ^ d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul 10
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 6] with d hd
  have hN_pos : (0 : ℝ) < (boxWindowCount d : ℝ) := by
    rw [boxWindowCount_def, boxWindowCount_eq]
    have : 0 < (2 * boxRadius d + 1) ^ d := pow_pos (by omega) d
    exact_mod_cast this
  have hsimp : (-Real.log (deepDensityIID d 1 ⊤ (boxRadius d : ℝ))) / (boxWindowCount d : ℝ) =
      -Real.log (1 - (zetaReal (d : ℝ))⁻¹) := by
    rw [neg_log_deepDensityIID, iidNonRFreeProb_def, mul_one, ← boxWindowCount_def,
      mul_div_cancel_left₀ _ hN_pos.ne']
  rw [Real.norm_eq_abs, hsimp]
  simpa [Real.rpow_natCast] using
    abs_neg_log_one_sub_inv_zetaReal_sub_le (s := (d : ℝ)) (by exact_mod_cast hd)

end CorollaryBoxExample

end Papers.arxiv_2609_25457
