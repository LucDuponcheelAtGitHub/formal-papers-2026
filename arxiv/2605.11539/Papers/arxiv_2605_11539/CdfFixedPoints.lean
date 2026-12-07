module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Cdf

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Integer Cumulative Distribution Functions and Fixed Points of the Min-Max Recursion

This module develops the discrete cumulative distribution function framework on `ℤ`, bridges it to
`MeasureTheory.Measure ℤ`, `MeasureTheory.ProbabilityMeasure ℝ`, and `ProbabilityTheory.cdf`,
formalizes the one-step and full-round distributional operators of the noisy min-max game on
$d$-ary trees, and establishes the fixed-point classification for $d = 2$ and nonexistence for
$d \ge 3$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.IsIntCdf`, `Papers.arxiv_2605_11539.IsEvenIntCdf`,
  `Papers.arxiv_2605_11539.measureIntOfCdf`, `Papers.arxiv_2605_11539.probMeasureRealOfIntCdf`,
  `Papers.arxiv_2605_11539.tendsto_probMeasureRealOfIntCdf_iff`: integer CDFs, Stieltjes measures
  on `ℤ` and `ℝ`, and equivalence between weak convergence and pointwise CDF convergence.
* `Papers.arxiv_2605_11539.phiOp`, `Papers.arxiv_2605_11539.phiPrimeOp`,
  `Papers.arxiv_2605_11539.psiOp`, `Papers.arxiv_2605_11539.shiftOp`,
  `Papers.arxiv_2605_11539.reflectOp`, `Papers.arxiv_2605_11539.roundStepG`,
  `Papers.arxiv_2605_11539.upperStepH`: distributional operators and one-step cookie recursions.
* `Papers.arxiv_2605_11539.evenFixedPointCdfTwo`,
  `Papers.arxiv_2605_11539.twoParamFixedPointCdfTwo`,
  `Papers.arxiv_2605_11539.existsUnique_intCdf_fixedPoint_two`,
  `Papers.arxiv_2605_11539.existsUnique_evenIntCdf_fixedPoint_two`: fixed-point families and
  uniqueness for $d = 2$.
* `Papers.arxiv_2605_11539.not_exists_intCdf_fixedPoint_shift_of_three_le`,
  `Papers.arxiv_2605_11539.not_exists_evenIntCdf_fixedPoint_shift_of_three_le`: nonexistence of
  shift-symmetric fixed points for $d \ge 3$.

## Source correspondence

* Section 1.2: `IsEvenIntCdf`, `phiOp`, `phiPrimeOp`, `psiOp`, `shiftOp`, `reflectOp`,
  `roundStepG`, `intCdf_sup_add_cookie_eq_phiOp`, `intCdf_inf_add_cookie_eq_phiPrimeOp`.
* Section 2, Theorem 1.4(i)–(ii) & Remark: `evenFixedPointCdfTwo`, `twoParamFixedPointCdfTwo`,
  `existsUnique_evenIntCdf_fixedPoint_two`, `existsUnique_intCdf_fixedPoint_two`,
  `not_exists_intCdf_fixedPoint_shift_of_three_le`.
* Section 3, Equations (4)–(7): `psiOp_apply_eq_roundStepG`, `upperStepH_eq_one_sub_roundStepG`,
  `roundStepG_mono`, `upperStepH_mono`, `roundStepG_diag_le`, `upperStepH_diag_le`.

## Formalization notes

* In Section 2, Proof of Theorem 1.4(i), fixing $F_\alpha(0) = \alpha$ determines the full CDF
  under the Section 1.2 even-CDF convention ($F(2i) = F(2i+1)$); for general CDFs, the Section 2
  Remark gives the family $F_{\alpha,\beta}$ ($\beta \in [\alpha, h(\alpha)]$). Both are proved.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2605_11539

/-! ### Part 1: Integer CDFs, Even CDFs, and Measure Bridges -/

/-- An integer cumulative distribution function is a monotone map `F : ℤ → ℝ` tending to `0` at
`-∞` and to `1` at `+∞`. -/
def IsIntCdf (F : ℤ → ℝ) : Prop := Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1)
theorem isIntCdf_def (F : ℤ → ℝ) :
    IsIntCdf F ↔ Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) := by exact Iff.rfl
theorem IsIntCdf.monotone {F : ℤ → ℝ} (hF : IsIntCdf F) : Monotone F := hF.1
theorem IsIntCdf.tendsto_atBot {F : ℤ → ℝ} (hF : IsIntCdf F) : Tendsto F atBot (𝓝 0) := hF.2.1
theorem IsIntCdf.tendsto_atTop {F : ℤ → ℝ} (hF : IsIntCdf F) : Tendsto F atTop (𝓝 1) := hF.2.2

/-- Every value of an integer cumulative distribution function is nonnegative. -/
theorem IsIntCdf.nonneg {F : ℤ → ℝ} (hF : IsIntCdf F) (i : ℤ) : 0 ≤ F i :=
  le_of_tendsto hF.tendsto_atBot ((eventually_le_atBot i).mono fun _ hk ↦ hF.monotone hk)

/-- Every value of an integer cumulative distribution function is at most `1`. -/
theorem IsIntCdf.le_one {F : ℤ → ℝ} (hF : IsIntCdf F) (i : ℤ) : F i ≤ 1 :=
  ge_of_tendsto hF.tendsto_atTop ((eventually_ge_atTop i).mono fun _ hk ↦ hF.monotone hk)

/-- Every value of an integer cumulative distribution function lies in `[0, 1]`. -/
theorem IsIntCdf.mem_Icc {F : ℤ → ℝ} (hF : IsIntCdf F) (i : ℤ) : F i ∈ Icc (0 : ℝ) 1 :=
  ⟨hF.nonneg i, hF.le_one i⟩

/-- An integer cumulative distribution function is even (supported on even integers) when it
satisfies `F (2 * i) = F (2 * i + 1)` for every integer `i`. -/
def IsEvenIntCdf (F : ℤ → ℝ) : Prop := IsIntCdf F ∧ ∀ i : ℤ, F (2 * i) = F (2 * i + 1)
theorem isEvenIntCdf_def (F : ℤ → ℝ) :
    IsEvenIntCdf F ↔ IsIntCdf F ∧ ∀ i : ℤ, F (2 * i) = F (2 * i + 1) := by exact Iff.rfl
theorem IsEvenIntCdf.isIntCdf {F : ℤ → ℝ} (hF : IsEvenIntCdf F) : IsIntCdf F := hF.1
theorem IsEvenIntCdf.apply_two_mul_add_one {F : ℤ → ℝ} (hF : IsEvenIntCdf F) (i : ℤ) :
    F (2 * i + 1) = F (2 * i) := (hF.2 i).symm

/-- The integer cumulative distribution function associated with a measure `μ` on `ℤ`. -/
noncomputable def intCdfOfLaw (μ : Measure ℤ) (i : ℤ) : ℝ := μ.real (Iic i)
theorem intCdfOfLaw_def (μ : Measure ℤ) : intCdfOfLaw μ = fun i ↦ μ.real (Iic i) := by rfl

@[simp]
theorem intCdfOfLaw_apply (μ : Measure ℤ) (i : ℤ) : intCdfOfLaw μ i = μ.real (Iic i) := by rfl

/-- The integer cumulative distribution function of an integer-valued random variable `Z` under a
measure `P`. -/
noncomputable def intCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℤ) (i : ℤ) : ℝ :=
  P.real {ω | Z ω ≤ i}

theorem intCdf_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℤ) :
    intCdf P Z = fun i ↦ P.real {ω | Z ω ≤ i} := by rfl

@[simp]
theorem intCdf_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℤ) (i : ℤ) :
    intCdf P Z i = P.real {ω | Z ω ≤ i} := by rfl

/-- For an almost-everywhere measurable integer-valued random variable `Z`, `intCdf P Z` agrees
with `intCdfOfLaw (P.map Z)`. -/
theorem intCdf_eq_intCdfOfLaw_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℤ} (hZ : AEMeasurable Z P) : intCdf P Z = intCdfOfLaw (P.map Z) := by
  ext i; rw [intCdf_apply, intCdfOfLaw_apply,
    map_measureReal_apply_of_aemeasurable hZ MeasurableSet.of_discrete]; rfl

/-- The cumulative distribution function of `P.map (fun ω ↦ (Z ω : ℝ))` evaluated at `(i : ℝ)`
equals `intCdf P Z i`. -/
theorem cdf_map_intCast_comp_eq_intCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℤ} (hZ : AEMeasurable Z P) (i : ℤ) :
    cdf (P.map (fun ω ↦ (Z ω : ℝ))) (i : ℝ) = intCdf P Z i := by
  have hcast : AEMeasurable (fun ω ↦ (Z ω : ℝ)) P :=
    (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp_aemeasurable hZ
  rw [Measure.cdf_map P _ hcast, intCdf_apply]; congr 1; ext ω; simp

private lemma tendsto_intCast_atBot_real : Tendsto (Int.cast : ℤ → ℝ) atBot atBot :=
  tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr
    ⟨⌊b⌋ - 1, fun _ hi ↦ (Int.cast_le.mpr hi).trans (by push_cast; linarith [Int.floor_le b])⟩

private lemma tendsto_intCast_atTop_real : Tendsto (Int.cast : ℤ → ℝ) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
    ⟨⌈b⌉, fun _ hi ↦ (Int.le_ceil b).trans (Int.cast_le.mpr hi)⟩

/-- The integer cumulative distribution function of a probability measure on `ℤ` satisfies
`IsIntCdf`. -/
theorem isIntCdf_intCdfOfLaw (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    IsIntCdf (intCdfOfLaw μ) := by
  let ν : Measure ℝ := μ.map (Int.cast : ℤ → ℝ)
  have heq : intCdfOfLaw μ = fun i : ℤ ↦ cdf ν (i : ℝ) := funext fun i ↦ by
    rw [Measure.cdf_map_intCast μ (i : ℝ), Int.floor_intCast, intCdfOfLaw_apply]
  refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩ <;> rw [heq]
  · exact monotone_cdf ν (Int.cast_le.mpr hij)
  · exact (tendsto_cdf_atBot ν).comp tendsto_intCast_atBot_real
  · exact (tendsto_cdf_atTop ν).comp tendsto_intCast_atTop_real

/-- For an almost-everywhere measurable integer-valued random variable `Z` on a probability space,
`intCdf P Z` satisfies `IsIntCdf`. -/
theorem isIntCdf_intCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → ℤ} (hZ : AEMeasurable Z P) : IsIntCdf (intCdf P Z) := by
  rw [intCdf_eq_intCdfOfLaw_map P hZ]; exact isIntCdf_intCdfOfLaw (P.map Z)

/-- If `Z` is almost surely even on a probability space, then `intCdf P Z` satisfies
`IsEvenIntCdf`. -/
theorem isEvenIntCdf_intCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℤ} (hZ : AEMeasurable Z P) (heven : ∀ᵐ ω ∂P, Even (Z ω)) :
    IsEvenIntCdf (intCdf P Z) := by
  refine ⟨isIntCdf_intCdf P hZ, fun i ↦ measureReal_congr ?_⟩
  filter_upwards [heven] with ω ⟨m, hm⟩
  change (Z ω ≤ 2 * i) ↔ (Z ω ≤ 2 * i + 1); rw [hm]; lia

/-- Discrete Lebesgue–Stieltjes measure on `ℤ` placing mass `F k - F (k - 1)` at each `k : ℤ`. -/
noncomputable def measureIntOfCdf (F : ℤ → ℝ) : Measure ℤ :=
  Measure.sum (fun k : ℤ ↦ ENNReal.ofReal (F k - F (k - 1)) • Measure.dirac k)

theorem measureIntOfCdf_def (F : ℤ → ℝ) :
    measureIntOfCdf F =
      Measure.sum (fun k : ℤ ↦ ENNReal.ofReal (F k - F (k - 1)) • Measure.dirac k) := by rfl

@[simp]
theorem measureIntOfCdf_singleton (F : ℤ → ℝ) (k : ℤ) :
    measureIntOfCdf F {k} = ENNReal.ofReal (F k - F (k - 1)) := by
  rw [measureIntOfCdf, Measure.sum_apply_of_countable, tsum_eq_single k]
  · simp
  · intro j hj; simp [Set.mem_singleton_iff, hj]

/-- For `hF : IsIntCdf F`, the real atom mass of `measureIntOfCdf F` at `k` is `F k - F (k - 1)`. -/
theorem measureIntOfCdf_real_singleton {F : ℤ → ℝ} (hF : IsIntCdf F) (k : ℤ) :
    (measureIntOfCdf F).real {k} = F k - F (k - 1) := by
  rw [measureReal_def, measureIntOfCdf_singleton,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hF.monotone (by lia)))]

private lemma sum_Icc_int_cdf_diff_nat (F : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Icc a (a - 1 + n), (F k - F (k - 1)) = F (a - 1 + n) - F (a - 1) := by
  induction n with
  | zero =>
    have hempty : Finset.Icc a (a - 1 + (0 : ℕ)) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]
      lia
    rw [hempty]; simp
  | succ m ih =>
    have hsplit : Finset.Icc a (a - 1 + ↑(m + 1)) = insert (a + m) (Finset.Icc a (a - 1 + m)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; lia
    have hnotmem : a + (m : ℤ) ∉ Finset.Icc a (a - 1 + m) := by simp only [Finset.mem_Icc]; lia
    rw [hsplit, Finset.sum_insert hnotmem, ih, show a + (m : ℤ) - 1 = a - 1 + m by ring,
      show a - 1 + ((m + 1 : ℕ) : ℤ) = a + m by push_cast; ring]; ring

private lemma sum_Icc_int_cdf_diff (F : ℤ → ℝ) {a b : ℤ} (hab : a - 1 ≤ b) :
    ∑ k ∈ Finset.Icc a b, (F k - F (k - 1)) = F b - F (a - 1) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  rw [show b = a - 1 + n by lia, sum_Icc_int_cdf_diff_nat]

private lemma hasSum_cdf_diff {F : ℤ → ℝ} (hF : IsIntCdf F) :
    HasSum (fun k : ℤ ↦ F k - F (k - 1)) 1 := by
  have hnn : ∀ k : ℤ, 0 ≤ F k - F (k - 1) := fun k ↦ sub_nonneg.mpr (hF.monotone (by lia))
  let f : ℤ → ℝ := fun k ↦ F k - F (k - 1)
  have hsum_nat : HasSum (fun n : ℕ ↦ f n) (1 - F (-1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ hnn n)]
    have heq : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, f k) =
        fun n : ℕ ↦ F ((n : ℤ) - 1) - F (-1) := funext fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]; dsimp [f]
        rw [show (m : ℤ) + 1 - 1 = m by ring]; ring
    rw [heq]
    have htop : Tendsto (fun n : ℕ ↦ (n : ℤ) - 1) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨Int.toNat (b + 1), fun _ _ ↦ by lia⟩
    exact (hF.tendsto_atTop.comp htop).sub tendsto_const_nhds
  have hsum_neg : HasSum (fun n : ℕ ↦ f (-(n + 1))) (F (-1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ hnn _)]
    have heq : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, f (-(k + 1))) =
        fun n : ℕ ↦ F (-1) - F (-(n : ℤ) - 1) := funext fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]; dsimp [f]
        rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by ring]; ring
    rw [heq]
    have hbot : Tendsto (fun n : ℕ ↦ -(n : ℤ) - 1) atTop atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨Int.toNat (-b), fun _ _ ↦ by lia⟩
    have hlim := (tendsto_const_nhds (x := F (-1))).sub (hF.tendsto_atBot.comp hbot)
    rwa [sub_zero] at hlim
  have htotal : HasSum f (1 - F (-1) + F (-1)) := HasSum.of_nat_of_neg_add_one hsum_nat hsum_neg
  rwa [sub_add_cancel] at htotal

private lemma hasSum_cdf_diff_Iic {F : ℤ → ℝ} (hF : IsIntCdf F) (i : ℤ) :
    HasSum (fun n : ℕ ↦ F (i - n) - F (i - n - 1)) (F i) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ sub_nonneg.mpr (hF.monotone (by lia))]
  have heq : ∀ n : ℕ, (∑ k ∈ Finset.range n, (F (i - k) - F (i - k - 1))) = F i - F (i - n) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih,
        show i - ((m + 1 : ℕ) : ℤ) = i - (m : ℤ) - 1 by push_cast; ring]
      ring
  simp_rw [heq]
  have hbot : Tendsto (fun n : ℕ ↦ i - (n : ℤ)) atTop atBot :=
    tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨Int.toNat (i - b), fun _ _ ↦ by lia⟩
  simpa using (tendsto_const_nhds (x := F i)).sub (hF.tendsto_atBot.comp hbot)

/-- If `F` is an integer cumulative distribution function, then `measureIntOfCdf F` is a
probability measure on `ℤ`. -/
theorem isProbabilityMeasure_measureIntOfCdf {F : ℤ → ℝ} (hF : IsIntCdf F) :
    IsProbabilityMeasure (measureIntOfCdf F) := by
  constructor
  rw [measureIntOfCdf, Measure.sum_apply_of_countable]
  have hnn : ∀ k : ℤ, 0 ≤ F k - F (k - 1) := fun k ↦ sub_nonneg.mpr (hF.monotone (by lia))
  simp_rw [show ∀ k : ℤ, (ENNReal.ofReal (F k - F (k - 1)) • Measure.dirac k) univ =
      ((Real.toNNReal (F k - F (k - 1)) : ℝ≥0) : ℝ≥0∞) by intro k; simp [ENNReal.ofReal]]
  refine ENNReal.tsum_coe_eq (NNReal.hasSum_coe.mp ?_)
  simpa [Real.coe_toNNReal _ (hnn _)] using hasSum_cdf_diff hF

/-- Real probability measure on `ℝ` obtained by pushing `measureIntOfCdf F` forward along
`(Int.cast : ℤ → ℝ)`. -/
noncomputable def probMeasureRealOfIntCdf (F : ℤ → ℝ) (hF : IsIntCdf F) : ProbabilityMeasure ℝ :=
  ⟨(measureIntOfCdf F).map (Int.cast : ℤ → ℝ), by
    let _ : IsProbabilityMeasure (measureIntOfCdf F) := isProbabilityMeasure_measureIntOfCdf hF
    infer_instance⟩

theorem probMeasureRealOfIntCdf_def (F : ℤ → ℝ) (hF : IsIntCdf F) :
    (probMeasureRealOfIntCdf F hF : Measure ℝ) = (measureIntOfCdf F).map (Int.cast : ℤ → ℝ) := by
  rfl

@[simp]
theorem coe_probMeasureRealOfIntCdf (F : ℤ → ℝ) (hF : IsIntCdf F) :
    (probMeasureRealOfIntCdf F hF : Measure ℝ) = (measureIntOfCdf F).map (Int.cast : ℤ → ℝ) := by
  rfl

/-- Recovering `F` as the integer cumulative distribution function of `measureIntOfCdf F`. -/
theorem intCdfOfLaw_measureIntOfCdf {F : ℤ → ℝ} (hF : IsIntCdf F) :
    intCdfOfLaw (measureIntOfCdf F) = F := by
  let _ : IsProbabilityMeasure (measureIntOfCdf F) := isProbabilityMeasure_measureIntOfCdf hF
  ext i
  rw [intCdfOfLaw_apply, measureReal_def, measureIntOfCdf, Measure.sum_apply_of_countable]
  have hnn : ∀ k : ℤ, 0 ≤ F k - F (k - 1) := fun k ↦ sub_nonneg.mpr (hF.monotone (by lia))
  let term : ℤ → ℝ≥0∞ := fun k ↦
    if k ≤ i then ((Real.toNNReal (F k - F (k - 1)) : ℝ≥0) : ℝ≥0∞) else 0
  simp_rw [show ∀ k : ℤ, (ENNReal.ofReal (F k - F (k - 1)) • Measure.dirac k) (Iic i) = term k by
    intro k; by_cases hk : k ≤ i <;> simp [term, hk, ENNReal.ofReal]]
  let g : ℕ → ℤ := fun n ↦ i - n
  have hg_inj : Injective g := fun m n hmn ↦ by dsimp [g] at hmn; lia
  have htsum : (∑' k : ℤ, term k) = ∑' n : ℕ, term (g n) := by
    symm; refine Function.Injective.tsum_eq (f := term) hg_inj fun k hk ↦ ?_
    have hki : k ≤ i := by by_contra hnot; exact hk (by simp [term, hnot])
    exact ⟨Int.toNat (i - k), by dsimp [g]; lia⟩
  rw [htsum]
  simp_rw [show ∀ n : ℕ, term (g n) = ((Real.toNNReal (F (i - n) - F (i - n - 1)) : ℝ≥0) : ℝ≥0∞) by
    intro n; simp [term, g, show i - (n : ℤ) ≤ i by lia]]
  have hsum_nn : HasSum (fun n : ℕ ↦ Real.toNNReal (F (i - n) - F (i - n - 1)))
      (Real.toNNReal (F i)) := NNReal.hasSum_coe.mp <| by
    simpa [Real.coe_toNNReal _ (hnn _), Real.coe_toNNReal _ (hF.nonneg i)] using
      hasSum_cdf_diff_Iic hF i
  rw [ENNReal.tsum_coe_eq hsum_nn, ENNReal.coe_toReal, Real.coe_toNNReal _ (hF.nonneg i)]

/-- Reconstructing a probability measure `μ` on `ℤ` from `intCdfOfLaw μ`. -/
theorem measureIntOfCdf_intCdfOfLaw (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    measureIntOfCdf (intCdfOfLaw μ) = μ := by
  have hdiff : ∀ k : ℤ, ENNReal.ofReal (intCdfOfLaw μ k - intCdfOfLaw μ (k - 1)) = μ {k} := by
    intro k
    have hsplit : Iic k = Iic (k - 1) ∪ {k} := by
      ext m; simp only [mem_Iic, mem_union, mem_singleton_iff]; lia
    have hdisj : Disjoint (Iic (k - 1)) ({k} : Set ℤ) := by
      rw [Set.disjoint_singleton_right, mem_Iic]; lia
    rw [intCdfOfLaw_apply, intCdfOfLaw_apply, hsplit,
      measureReal_union hdisj MeasurableSet.of_discrete, add_sub_cancel_left,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {k})]
  ext s _; rw [measureIntOfCdf, Measure.sum_apply_of_countable]
  simp_rw [hdiff]; rw [← Measure.sum_apply_of_countable, Measure.sum_smul_dirac]

/-- The real cumulative distribution function of `probMeasureRealOfIntCdf F hF` at `x : ℝ` equals
`F ⌊x⌋`. -/
theorem cdf_probMeasureRealOfIntCdf {F : ℤ → ℝ} (hF : IsIntCdf F) (x : ℝ) :
    cdf (probMeasureRealOfIntCdf F hF : Measure ℝ) x = F ⌊x⌋ := by
  let _ : IsProbabilityMeasure (measureIntOfCdf F) := isProbabilityMeasure_measureIntOfCdf hF
  rw [coe_probMeasureRealOfIntCdf, Measure.cdf_map_intCast, ← intCdfOfLaw_apply,
    intCdfOfLaw_measureIntOfCdf hF]

theorem cdf_probMeasureRealOfIntCdf_intCast {F : ℤ → ℝ} (hF : IsIntCdf F) (i : ℤ) :
    cdf (probMeasureRealOfIntCdf F hF : Measure ℝ) (i : ℝ) = F i := by
  rw [cdf_probMeasureRealOfIntCdf hF, Int.floor_intCast]

/-- For an even integer cumulative distribution function `F`, the atom mass of `measureIntOfCdf F`
at `2 * m` is `F (2 * m) - F (2 * m - 2)`. -/
theorem measureIntOfCdf_real_singleton_two_mul {F : ℤ → ℝ} (hF : IsEvenIntCdf F) (m : ℤ) :
    (measureIntOfCdf F).real {2 * m} = F (2 * m) - F (2 * m - 2) := by
  rw [measureIntOfCdf_real_singleton hF.isIntCdf, show 2 * m - 1 = 2 * (m - 1) + 1 by ring,
    hF.apply_two_mul_add_one, show 2 * m - 2 = 2 * (m - 1) by ring]

/-- For an even integer cumulative distribution function `F`, the atom mass of `measureIntOfCdf F`
at `0` is `F 0 - F (-2)`. -/
theorem measureIntOfCdf_real_singleton_zero {F : ℤ → ℝ} (hF : IsEvenIntCdf F) :
    (measureIntOfCdf F).real {0} = F 0 - F (-2) := by
  simpa using measureIntOfCdf_real_singleton_two_mul hF 0

/-- For an even integer cumulative distribution function `F`, `measureIntOfCdf F` puts zero mass on
odd integers. -/
theorem measureIntOfCdf_setOf_not_even {F : ℤ → ℝ} (hF : IsEvenIntCdf F) :
    measureIntOfCdf F {k : ℤ | ¬ Even k} = 0 := by
  rw [measureIntOfCdf, Measure.sum_apply_eq_zero]
  intro k
  by_cases hk : Even k
  · simp [hk]
  · obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp hk
    rw [show 2 * m + 1 - 1 = 2 * m by ring, hF.apply_two_mul_add_one, sub_self,
      ENNReal.ofReal_zero, zero_smul, FunLike.coe_zero, Pi.zero_apply]

private lemma integral_probMeasureRealOfIntCdf {F : ℤ → ℝ} (hF : IsIntCdf F) (g : ℝ →ᵇ ℝ) :
    ∫ x, g x ∂(probMeasureRealOfIntCdf F hF : Measure ℝ) =
      ∑' k : ℤ, (F k - F (k - 1)) * g (k : ℝ) := by
  let μ : Measure ℤ := measureIntOfCdf F
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_measureIntOfCdf hF
  let gZ : ℤ →ᵇ ℝ :=
    { toFun := fun k ↦ g (k : ℝ)
      continuous_toFun := continuous_of_discreteTopology
      map_bounded' := let ⟨C, hC⟩ := g.map_bounded'; ⟨C, fun i j ↦ hC (i : ℝ) (j : ℝ)⟩ }
  have hmap : ∫ x, g x ∂(probMeasureRealOfIntCdf F hF : Measure ℝ) = ∫ k : ℤ, gZ k ∂μ := by
    rw [coe_probMeasureRealOfIntCdf]
    exact integral_map Measurable.of_discrete.aemeasurable g.continuous.aestronglyMeasurable
  rw [hmap, integral_countable (gZ.integrable μ)]
  congr 1 with k
  change μ.real {k} • g (k : ℝ) = (F k - F (k - 1)) * g (k : ℝ)
  rw [smul_eq_mul, measureIntOfCdf_real_singleton hF]

private lemma abs_integral_probMeasureRealOfIntCdf_sub_sum_Icc_le {F : ℤ → ℝ} (hF : IsIntCdf F)
    (g : ℝ →ᵇ ℝ) (K : ℕ) :
    |∫ x, g x ∂(probMeasureRealOfIntCdf F hF : Measure ℝ) -
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (F k - F (k - 1)) * g (k : ℝ)| ≤
      ‖g‖ * (1 - F (K : ℤ) + F (-(K : ℤ) - 1)) := by
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hnn : ∀ k : ℤ, 0 ≤ F k - F (k - 1) := fun k ↦ sub_nonneg.mpr (hF.monotone (by lia))
  have hsum_diff : Summable (fun k : ℤ ↦ F k - F (k - 1)) := (hasSum_cdf_diff hF).summable
  have hsum_g : Summable (fun k : ℤ ↦ (F k - F (k - 1)) * g (k : ℝ)) :=
    Summable.of_norm_bounded (hsum_diff.mul_left ‖g‖) fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs (F k - F (k - 1)), abs_of_nonneg (hnn k), mul_comm]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm (k : ℝ)) (hnn k)
  rw [integral_probMeasureRealOfIntCdf hF g, ← hsum_g.sum_add_tsum_compl (s := S),
    add_sub_cancel_left, ← Real.norm_eq_abs]
  have hcompl_sum : Summable (fun k : ↥(S : Set ℤ)ᶜ ↦ (F ↑k - F (↑k - 1)) * g (↑k : ℝ)) :=
    hsum_g.subtype _
  have hcompl_diff : Summable (fun k : ↥(S : Set ℤ)ᶜ ↦ F ↑k - F (↑k - 1)) := hsum_diff.subtype _
  have hle1 : ‖∑' k : ↥(S : Set ℤ)ᶜ, (F ↑k - F (↑k - 1)) * g (↑k : ℝ)‖ ≤
      ∑' k : ↥(S : Set ℤ)ᶜ, ‖g‖ * (F ↑k - F (↑k - 1)) :=
    (norm_tsum_le_tsum_norm hcompl_sum.norm).trans <|
      hcompl_sum.norm.tsum_le_tsum (fun k ↦ by
        rw [norm_mul, Real.norm_eq_abs (F ↑k - F (↑k - 1)), abs_of_nonneg (hnn _), mul_comm]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (hnn _))
        (hcompl_diff.mul_left ‖g‖)
  have htail_eq : (∑' k : ↥(S : Set ℤ)ᶜ, (F ↑k - F (↑k - 1))) =
      1 - F (K : ℤ) + F (-(K : ℤ) - 1) := by
    have htot := hsum_diff.sum_add_tsum_compl (s := S)
    rw [(hasSum_cdf_diff hF).tsum_eq] at htot
    linarith [sum_Icc_int_cdf_diff F (a := -(K : ℤ)) (b := (K : ℤ)) (by lia)]
  exact hle1.trans_eq (tsum_mul_left.trans (by rw [htail_eq]))

/-- **Weak convergence of integer laws on `ℝ` ↔ pointwise CDF convergence on `ℤ`**:
a sequence `probMeasureRealOfIntCdf (F_seq n) (h_seq n)` converges weakly in
`ProbabilityMeasure ℝ` to `probMeasureRealOfIntCdf F hF` if and only if `F_seq n i → F i` for every
`i : ℤ`. -/
theorem tendsto_probMeasureRealOfIntCdf_iff {F_seq : ℕ → ℤ → ℝ} (h_seq : ∀ n, IsIntCdf (F_seq n))
    {F : ℤ → ℝ} (hF : IsIntCdf F) :
    Tendsto (fun n ↦ probMeasureRealOfIntCdf (F_seq n) (h_seq n)) atTop
        (𝓝 (probMeasureRealOfIntCdf F hF)) ↔
      ∀ i : ℤ, Tendsto (fun n ↦ F_seq n i) atTop (𝓝 (F i)) := by
  constructor
  · intro hweak i
    let x : ℝ := (i : ℝ) + 1 / 2
    have hfloor : ⌊x⌋ = i := Int.floor_eq_iff.mpr ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hx_not_int : ∀ k : ℤ, (k : ℝ) ≠ x := fun k hk ↦ by
      have hki : k = i := (by rw [← hk, Int.floor_intCast] : ⌊x⌋ = k).symm.trans hfloor
      rw [hki] at hk; dsimp [x] at hk; linarith
    have hpre : (Int.cast : ℤ → ℝ) ⁻¹' ({x} : Set ℝ) = ∅ := by ext k; simp [hx_not_int k]
    have hfront : (probMeasureRealOfIntCdf F hF : Measure ℝ) (frontier (Iic x)) = 0 := by
      rw [frontier_Iic, coe_probMeasureRealOfIntCdf,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton x), hpre, measure_empty]
    have htoReal : Tendsto
        (fun n ↦ ((probMeasureRealOfIntCdf (F_seq n) (h_seq n) : Measure ℝ) (Iic x)).toReal)
        atTop (𝓝 (((probMeasureRealOfIntCdf F hF : Measure ℝ) (Iic x)).toReal)) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ (Iic x))).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hfront)
    have heq_n : (fun n ↦
        ((probMeasureRealOfIntCdf (F_seq n) (h_seq n) : Measure ℝ) (Iic x)).toReal) =
        fun n ↦ F_seq n i := funext fun n ↦ by
      rw [← measureReal_def, ← cdf_eq_real, cdf_probMeasureRealOfIntCdf (h_seq n) x, hfloor]
    have heq_lim : ((probMeasureRealOfIntCdf F hF : Measure ℝ) (Iic x)).toReal = F i := by
      rw [← measureReal_def, ← cdf_eq_real, cdf_probMeasureRealOfIntCdf hF x, hfloor]
    rwa [heq_n, heq_lim] at htoReal
  · intro hpt
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g; rw [Metric.tendsto_nhds]; intro ε hε
    let C : ℝ := ‖g‖ + 1
    have hC_pos : 0 < C := by positivity
    have hη : 0 < ε / (8 * C) := by positivity
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp <|
      hF.tendsto_atTop.eventually (lt_mem_nhds (sub_lt_self 1 hη))
    obtain ⟨K₂, hK₂⟩ := eventually_atBot.mp <| hF.tendsto_atBot.eventually (gt_mem_nhds hη)
    let K : ℕ := max (Int.toNat K₁) (Int.toNat (-K₂))
    have hFK_hi : 1 - F (K : ℤ) < ε / (8 * C) := by linarith [hK₁ (K : ℤ) (by lia)]
    have hFK_lo : F (-(K : ℤ) - 1) < ε / (8 * C) := hK₂ (-(K : ℤ) - 1) (by lia)
    let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hfin_lim : Tendsto
        (fun n ↦ ∑ k ∈ S, (F_seq n k - F_seq n (k - 1)) * g (k : ℝ)) atTop
        (𝓝 (∑ k ∈ S, (F k - F (k - 1)) * g (k : ℝ))) :=
      tendsto_finsetSum S fun k _ ↦ ((hpt k).sub (hpt (k - 1))).mul_const (g (k : ℝ))
    have hev_fin : ∀ᶠ n in atTop,
        |(∑ k ∈ S, (F_seq n k - F_seq n (k - 1)) * g (k : ℝ)) -
          ∑ k ∈ S, (F k - F (k - 1)) * g (k : ℝ)| < ε / 4 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hfin_lim (ε / 4) (by positivity)
    have hev_hi : ∀ᶠ n in atTop, |F_seq n (K : ℤ) - F (K : ℤ)| < ε / (8 * C) := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hpt (K : ℤ)) (ε / (8 * C)) hη
    have hev_lo : ∀ᶠ n in atTop, |F_seq n (-(K : ℤ) - 1) - F (-(K : ℤ) - 1)| < ε / (8 * C) := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hpt (-(K : ℤ) - 1)) (ε / (8 * C)) hη
    filter_upwards [hev_fin, hev_hi, hev_lo] with n hn_fin hn_hi hn_lo
    have htail_F := abs_integral_probMeasureRealOfIntCdf_sub_sum_Icc_le hF g K
    have htail_n := abs_integral_probMeasureRealOfIntCdf_sub_sum_Icc_le (h_seq n) g K
    have hg_le : ‖g‖ ≤ C := by dsimp [C]; linarith
    have htail_F_lt : ‖g‖ * (1 - F (K : ℤ) + F (-(K : ℤ) - 1)) ≤ ε / 4 := by
      have hnn : 0 ≤ 1 - F (K : ℤ) + F (-(K : ℤ) - 1) := by
        linarith [hF.le_one (K : ℤ), hF.nonneg (-(K : ℤ) - 1)]
      calc
        ‖g‖ * (1 - F (K : ℤ) + F (-(K : ℤ) - 1))
          ≤ C * (1 - F (K : ℤ) + F (-(K : ℤ) - 1)) := mul_le_mul_of_nonneg_right hg_le hnn
        _ ≤ C * (2 * (ε / (8 * C))) := mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
        _ = ε / 4 := by field_simp [hC_pos.ne']; ring
    have htail_n_lt : ‖g‖ * (1 - F_seq n (K : ℤ) + F_seq n (-(K : ℤ) - 1)) ≤ ε / 2 := by
      have hnn : 0 ≤ 1 - F_seq n (K : ℤ) + F_seq n (-(K : ℤ) - 1) := by
        linarith [(h_seq n).le_one (K : ℤ), (h_seq n).nonneg (-(K : ℤ) - 1)]
      have h1 : 1 - F_seq n (K : ℤ) < 2 * (ε / (8 * C)) := by linarith [(abs_lt.mp hn_hi).1, hFK_hi]
      have h2 : F_seq n (-(K : ℤ) - 1) < 2 * (ε / (8 * C)) := by
        linarith [(abs_lt.mp hn_lo).2, hFK_lo]
      calc
        ‖g‖ * (1 - F_seq n (K : ℤ) + F_seq n (-(K : ℤ) - 1))
          ≤ C * (1 - F_seq n (K : ℤ) + F_seq n (-(K : ℤ) - 1)) :=
            mul_le_mul_of_nonneg_right hg_le hnn
        _ ≤ C * (4 * (ε / (8 * C))) := mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
        _ = ε / 2 := by field_simp [hC_pos.ne']; ring
    rw [Real.dist_eq]
    set I_n := ∫ x, g x ∂(probMeasureRealOfIntCdf (F_seq n) (h_seq n) : Measure ℝ)
    set I_F := ∫ x, g x ∂(probMeasureRealOfIntCdf F hF : Measure ℝ)
    set S_n := ∑ k ∈ S, (F_seq n k - F_seq n (k - 1)) * g (k : ℝ)
    set S_F := ∑ k ∈ S, (F k - F (k - 1)) * g (k : ℝ)
    have htri : |I_n - I_F| ≤ |I_n - S_n| + |S_n - S_F| + |I_F - S_F| := by
      rw [show I_n - I_F = (I_n - S_n) + (S_n - S_F) - (I_F - S_F) by ring]
      exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    linarith

/-- The integer cumulative distribution function of the constant value `0`, i.e., the step function
at `0`. -/
def zeroIntCdf (i : ℤ) : ℝ := if 0 ≤ i then 1 else 0

theorem zeroIntCdf_def : zeroIntCdf = fun i : ℤ ↦ if 0 ≤ i then 1 else 0 := by rfl

@[simp]
theorem zeroIntCdf_apply (i : ℤ) : zeroIntCdf i = if 0 ≤ i then 1 else 0 := by rfl

/-- `zeroIntCdf` is an even integer cumulative distribution function. -/
theorem isEvenIntCdf_zeroIntCdf : IsEvenIntCdf zeroIntCdf := by
  refine ⟨⟨fun i j hij ↦ ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · simp only [zeroIntCdf_apply]; split_ifs <;> first | exact le_rfl | lia | norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with i hi; simp [zeroIntCdf_apply, not_le.mpr hi]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with i hi; simp [zeroIntCdf_apply, hi]
  · simp only [zeroIntCdf_apply]
    by_cases hi : 0 ≤ i <;>
      simp [show (0 ≤ 2 * i) ↔ 0 ≤ i by lia, show (0 ≤ 2 * i + 1) ↔ 0 ≤ i by lia, hi]

theorem isIntCdf_zeroIntCdf : IsIntCdf zeroIntCdf := isEvenIntCdf_zeroIntCdf.isIntCdf

/-! ### Part 2: Distributional Operators and One-Step Recursion -/

/-- One-step maximization operator `Φ` on integer functions:
`phiOp d F i = ((F (i - 1) + F (i + 1)) / 2) ^ d`. -/
noncomputable def phiOp (d : ℕ) (F : ℤ → ℝ) (i : ℤ) : ℝ :=
  ((F (i - 1) + F (i + 1)) / 2) ^ d

theorem phiOp_def (d : ℕ) (F : ℤ → ℝ) :
    phiOp d F = fun i ↦ ((F (i - 1) + F (i + 1)) / 2) ^ d := by rfl

@[simp]
theorem phiOp_apply (d : ℕ) (F : ℤ → ℝ) (i : ℤ) :
    phiOp d F i = ((F (i - 1) + F (i + 1)) / 2) ^ d := by rfl

/-- One-step minimization operator `Φ'` on integer functions:
`phiPrimeOp d F i = 1 - (1 - (F (i - 1) + F (i + 1)) / 2) ^ d`. -/
noncomputable def phiPrimeOp (d : ℕ) (F : ℤ → ℝ) (i : ℤ) : ℝ :=
  1 - (1 - (F (i - 1) + F (i + 1)) / 2) ^ d

theorem phiPrimeOp_def (d : ℕ) (F : ℤ → ℝ) :
    phiPrimeOp d F = fun i ↦ 1 - (1 - (F (i - 1) + F (i + 1)) / 2) ^ d := by rfl

@[simp]
theorem phiPrimeOp_apply (d : ℕ) (F : ℤ → ℝ) (i : ℤ) :
    phiPrimeOp d F i = 1 - (1 - (F (i - 1) + F (i + 1)) / 2) ^ d := by rfl

/-- Full-round operator `Ψ = Φ ∘ Φ'` on integer functions. -/
noncomputable def psiOp (d : ℕ) (F : ℤ → ℝ) : ℤ → ℝ := phiOp d (phiPrimeOp d F)

theorem psiOp_def (d : ℕ) (F : ℤ → ℝ) : psiOp d F = phiOp d (phiPrimeOp d F) := by rfl

@[simp]
theorem psiOp_apply (d : ℕ) (F : ℤ → ℝ) (i : ℤ) : psiOp d F i = phiOp d (phiPrimeOp d F) i := by
  rfl

/-- Forward shift operator `(SF)(i) = F(i + 1)` corresponding to `V ↦ V - 1`. -/
def shiftOp (F : ℤ → ℝ) (i : ℤ) : ℝ := F (i + 1)
theorem shiftOp_def (F : ℤ → ℝ) : shiftOp F = fun i ↦ F (i + 1) := by rfl
@[simp] theorem shiftOp_apply (F : ℤ → ℝ) (i : ℤ) : shiftOp F i = F (i + 1) := by rfl

/-- Inverse shift operator `(S⁻¹F)(i) = F(i - 1)` corresponding to `V ↦ V + 1`. -/
def invShiftOp (F : ℤ → ℝ) (i : ℤ) : ℝ := F (i - 1)
theorem invShiftOp_def (F : ℤ → ℝ) : invShiftOp F = fun i ↦ F (i - 1) := by rfl
@[simp] theorem invShiftOp_apply (F : ℤ → ℝ) (i : ℤ) : invShiftOp F i = F (i - 1) := by rfl

/-- Reflection operator `(RF)(i) = 1 - F(-i - 2)` corresponding to `V ↦ -(V + 1)`. -/
def reflectOp (F : ℤ → ℝ) (i : ℤ) : ℝ := 1 - F (-i - 2)
theorem reflectOp_def (F : ℤ → ℝ) : reflectOp F = fun i ↦ 1 - F (-i - 2) := by rfl
@[simp] theorem reflectOp_apply (F : ℤ → ℝ) (i : ℤ) : reflectOp F i = 1 - F (-i - 2) := by rfl

/-- Three-point lower-tail step function `g(x, y, z)` governing one full round `Ψ`. -/
noncomputable def roundStepG (d : ℕ) (x y z : ℝ) : ℝ :=
  (1 - (1 / 2 : ℝ) * (1 - (x + y) / 2) ^ d - (1 / 2 : ℝ) * (1 - (y + z) / 2) ^ d) ^ d

theorem roundStepG_def (d : ℕ) :
    roundStepG d = fun x y z ↦
      (1 - (1 / 2 : ℝ) * (1 - (x + y) / 2) ^ d - (1 / 2 : ℝ) * (1 - (y + z) / 2) ^ d) ^ d := by
  rfl

/-- Three-point upper-tail step function `h(x, y, z)` governing one full round on upper tails. -/
noncomputable def upperStepH (d : ℕ) (x y z : ℝ) : ℝ :=
  1 - (1 - (1 / 2 : ℝ) * ((x + y) / 2) ^ d - (1 / 2 : ℝ) * ((y + z) / 2) ^ d) ^ d

theorem upperStepH_def (d : ℕ) :
    upperStepH d = fun x y z ↦
      1 - (1 - (1 / 2 : ℝ) * ((x + y) / 2) ^ d - (1 / 2 : ℝ) * ((y + z) / 2) ^ d) ^ d := by
  rfl

/-- Evaluating `psiOp d F i` gives `roundStepG d (F (i - 2)) (F i) (F (i + 2))`. -/
theorem psiOp_apply_eq_roundStepG (d : ℕ) (F : ℤ → ℝ) (i : ℤ) :
    psiOp d F i = roundStepG d (F (i - 2)) (F i) (F (i + 2)) := by
  simp only [psiOp_apply, phiOp_apply, phiPrimeOp_apply, roundStepG,
    show i - 1 - 1 = i - 2 by ring, sub_add_cancel, add_sub_cancel_right,
    show i + 1 + 1 = i + 2 by ring]; ring

/-- Duality between `upperStepH` and `roundStepG`. -/
theorem upperStepH_eq_one_sub_roundStepG (d : ℕ) (x y z : ℝ) :
    upperStepH d x y z = 1 - roundStepG d (1 - x) (1 - y) (1 - z) := by
  simp only [upperStepH, roundStepG]
  rw [show 1 - (1 - x + (1 - y)) / 2 = (x + y) / 2 by ring,
    show 1 - (1 - y + (1 - z)) / 2 = (y + z) / 2 by ring]

/-- `roundStepG d` maps `[0, 1]^3` into `[0, 1]`. -/
theorem roundStepG_mem_Icc (d : ℕ) {x y z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    roundStepG d x y z ∈ Icc (0 : ℝ) 1 := by
  have hup : (1 - (x + y) / 2) ^ d ∈ Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (by linarith [hx.2, hy.2]) d,
      pow_le_one₀ (by linarith [hx.2, hy.2]) (by linarith [hx.1, hy.1])⟩
  have hvp : (1 - (y + z) / 2) ^ d ∈ Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (by linarith [hy.2, hz.2]) d,
      pow_le_one₀ (by linarith [hy.2, hz.2]) (by linarith [hy.1, hz.1])⟩
  exact ⟨pow_nonneg (by linarith [hup.2, hvp.2]) d,
    pow_le_one₀ (by linarith [hup.2, hvp.2]) (by linarith [hup.1, hvp.1])⟩

/-- `upperStepH d` maps `[0, 1]^3` into `[0, 1]`. -/
theorem upperStepH_mem_Icc (d : ℕ) {x y z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    upperStepH d x y z ∈ Icc (0 : ℝ) 1 := by
  rw [upperStepH_eq_one_sub_roundStepG]
  have hr := roundStepG_mem_Icc d (x := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (y := 1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    (z := 1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  exact ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- Coordinatewise monotonicity of `roundStepG d` on `[0, 1]^3`. -/
theorem roundStepG_mono (d : ℕ) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx₁ : x₁ ∈ Icc (0 : ℝ) 1) (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) (hz₁ : z₁ ∈ Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    roundStepG d x₁ y₁ z₁ ≤ roundStepG d x₂ y₂ z₂ := by
  have hup : (1 - (x₂ + y₂) / 2) ^ d ≤ (1 - (x₁ + y₁) / 2) ^ d :=
    pow_le_pow_left₀ (by linarith [hx₂.2, hy₂.2]) (by linarith) d
  have hvp : (1 - (y₂ + z₂) / 2) ^ d ≤ (1 - (y₁ + z₁) / 2) ^ d :=
    pow_le_pow_left₀ (by linarith [hy₂.2, hz₂.2]) (by linarith) d
  have hu1 : (1 - (x₁ + y₁) / 2) ^ d ≤ 1 :=
    pow_le_one₀ (by linarith [hx₁.2, hy₁.2]) (by linarith [hx₁.1, hy₁.1])
  have hv1 : (1 - (y₁ + z₁) / 2) ^ d ≤ 1 :=
    pow_le_one₀ (by linarith [hy₁.2, hz₁.2]) (by linarith [hy₁.1, hz₁.1])
  exact pow_le_pow_left₀ (by linarith) (by linarith) d

/-- Coordinatewise monotonicity of `upperStepH d` on `[0, 1]^3`. -/
theorem upperStepH_mono (d : ℕ) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx₁ : x₁ ∈ Icc (0 : ℝ) 1) (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) (hz₁ : z₁ ∈ Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    upperStepH d x₁ y₁ z₁ ≤ upperStepH d x₂ y₂ z₂ := by
  rw [upperStepH_eq_one_sub_roundStepG, upperStepH_eq_one_sub_roundStepG]
  have hr := roundStepG_mono d (x₁ := 1 - x₂) (y₁ := 1 - y₂) (z₁ := 1 - z₂)
    (x₂ := 1 - x₁) (y₂ := 1 - y₁) (z₂ := 1 - z₁)
    ⟨by linarith [hx₂.2], by linarith [hx₂.1]⟩ ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩
    ⟨by linarith [hz₂.2], by linarith [hz₂.1]⟩ ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
    ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩ ⟨by linarith [hz₁.2], by linarith [hz₁.1]⟩
    (by linarith) (by linarith) (by linarith)
  linarith

private lemma one_sub_pow_le_mul (d : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (1 - t) ^ d ≤ (d : ℝ) * t := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hpow_le : (1 - t) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hmul : t * (1 - t) ^ n ≤ t := by nlinarith
    have hstep : 1 - (1 - t) ^ (n + 1) = (1 - (1 - t) ^ n) + t * (1 - t) ^ n := by
      rw [pow_succ]; ring
    push_cast; linarith

/-- Diagonal identity `roundStepG d x x x = (1 - (1 - x) ^ d) ^ d`. -/
theorem roundStepG_diag (d : ℕ) (x : ℝ) : roundStepG d x x x = (1 - (1 - x) ^ d) ^ d := by
  simp only [roundStepG]; congr 1; rw [show (x + x) / 2 = x by ring]; ring

/-- Diagonal upper bound `roundStepG d x x x ≤ (d * x) ^ d` for `x ∈ [0, 1]`. -/
theorem roundStepG_diag_le (d : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    roundStepG d x x x ≤ ((d : ℝ) * x) ^ d := by
  rw [roundStepG_diag]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])))
    (one_sub_pow_le_mul d hx.1 hx.2) d

/-- Diagonal identity `upperStepH d x x x = 1 - (1 - x ^ d) ^ d`. -/
theorem upperStepH_diag (d : ℕ) (x : ℝ) : upperStepH d x x x = 1 - (1 - x ^ d) ^ d := by
  simp only [upperStepH]; rw [show (x + x) / 2 = x by ring]; ring

/-- Diagonal upper bound `upperStepH d x x x ≤ d * x ^ d` for `x ∈ [0, 1]`. -/
theorem upperStepH_diag_le (d : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    upperStepH d x x x ≤ (d : ℝ) * x ^ d := by
  rw [upperStepH_diag]; exact one_sub_pow_le_mul d (pow_nonneg hx.1 d) (pow_le_one₀ hx.1 hx.2)

@[simp] theorem shiftOp_invShiftOp (F : ℤ → ℝ) : shiftOp (invShiftOp F) = F := by
  ext i; simp [add_sub_cancel_right]

@[simp] theorem invShiftOp_shiftOp (F : ℤ → ℝ) : invShiftOp (shiftOp F) = F := by
  ext i; simp [sub_add_cancel]

@[simp] theorem reflectOp_comp_reflectOp (F : ℤ → ℝ) : reflectOp (reflectOp F) = F := by
  ext i; simp only [reflectOp_apply]; rw [show -(-i - 2) - 2 = i by ring, sub_sub_cancel]

/-- Conjugating `phiOp d` by `reflectOp` yields `phiPrimeOp d`. -/
theorem reflectOp_phiOp_reflectOp (d : ℕ) (F : ℤ → ℝ) :
    reflectOp (phiOp d (reflectOp F)) = phiPrimeOp d F := by
  ext i; simp only [reflectOp_apply, phiOp_apply, phiPrimeOp_apply]
  rw [show -(-i - 2 - 1) - 2 = i + 1 by ring, show -(-i - 2 + 1) - 2 = i - 1 by ring]
  congr 2; ring

theorem phiOp_shiftOp (d : ℕ) (F : ℤ → ℝ) : phiOp d (shiftOp F) = shiftOp (phiOp d F) := by
  ext i; simp only [phiOp_apply, shiftOp_apply, show i - 1 + 1 = i + 1 - 1 by ring]

theorem phiOp_invShiftOp (d : ℕ) (F : ℤ → ℝ) :
    phiOp d (invShiftOp F) = invShiftOp (phiOp d F) := by
  ext i; simp only [phiOp_apply, invShiftOp_apply, show i + 1 - 1 = i - 1 + 1 by ring]

theorem phiPrimeOp_shiftOp (d : ℕ) (F : ℤ → ℝ) :
    phiPrimeOp d (shiftOp F) = shiftOp (phiPrimeOp d F) := by
  ext i; simp only [phiPrimeOp_apply, shiftOp_apply, show i - 1 + 1 = i + 1 - 1 by ring]

theorem phiPrimeOp_invShiftOp (d : ℕ) (F : ℤ → ℝ) :
    phiPrimeOp d (invShiftOp F) = invShiftOp (phiPrimeOp d F) := by
  ext i; simp only [phiPrimeOp_apply, invShiftOp_apply, show i + 1 - 1 = i - 1 + 1 by ring]

theorem psiOp_shiftOp (d : ℕ) (F : ℤ → ℝ) : psiOp d (shiftOp F) = shiftOp (psiOp d F) := by
  rw [psiOp_def, phiPrimeOp_shiftOp, phiOp_shiftOp, psiOp_def]

theorem psiOp_invShiftOp (d : ℕ) (F : ℤ → ℝ) :
    psiOp d (invShiftOp F) = invShiftOp (psiOp d F) := by
  rw [psiOp_def, phiPrimeOp_invShiftOp, phiOp_invShiftOp, psiOp_def]

private lemma tendsto_add_const_atBot_int (c : ℤ) : Tendsto (fun i : ℤ ↦ i + c) atBot atBot :=
  tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b - c, fun _ _ ↦ by lia⟩

private lemma tendsto_add_const_atTop_int (c : ℤ) : Tendsto (fun i : ℤ ↦ i + c) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b - c, fun _ _ ↦ by lia⟩

/-- `shiftOp` preserves `IsIntCdf`. -/
theorem isIntCdf_shiftOp {F : ℤ → ℝ} (hF : IsIntCdf F) : IsIntCdf (shiftOp F) :=
  ⟨fun _ _ _ ↦ hF.monotone (by lia), hF.tendsto_atBot.comp (tendsto_add_const_atBot_int 1),
    hF.tendsto_atTop.comp (tendsto_add_const_atTop_int 1)⟩

/-- `invShiftOp` preserves `IsIntCdf`. -/
theorem isIntCdf_invShiftOp {F : ℤ → ℝ} (hF : IsIntCdf F) : IsIntCdf (invShiftOp F) := by
  have heq : invShiftOp F = fun i ↦ F (i + (-1)) := funext fun i ↦ by simp [sub_eq_add_neg]
  exact ⟨fun _ _ _ ↦ hF.monotone (by lia),
    heq ▸ hF.tendsto_atBot.comp (tendsto_add_const_atBot_int (-1)),
    heq ▸ hF.tendsto_atTop.comp (tendsto_add_const_atTop_int (-1))⟩

/-- `reflectOp` preserves `IsIntCdf`. -/
theorem isIntCdf_reflectOp {F : ℤ → ℝ} (hF : IsIntCdf F) : IsIntCdf (reflectOp F) := by
  refine ⟨fun i j hij ↦ sub_le_sub_left (hF.monotone (by lia)) 1, ?_, ?_⟩ <;> rw [reflectOp_def]
  · have htop : Tendsto (fun i : ℤ ↦ -i - 2) atBot atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atBot.mpr ⟨-b - 2, fun _ _ ↦ by lia⟩
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hF.tendsto_atTop.comp htop)
    rwa [sub_self] at hlim
  · have hbot : Tendsto (fun i : ℤ ↦ -i - 2) atTop atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨-b - 2, fun _ _ ↦ by lia⟩
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hF.tendsto_atBot.comp hbot)
    rwa [sub_zero] at hlim

/-- For `d ≥ 1`, `phiOp d` preserves `IsIntCdf`. -/
theorem isIntCdf_phiOp {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ} (hF : IsIntCdf F) :
    IsIntCdf (phiOp d F) := by
  refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
  · simp only [phiOp_apply]
    exact pow_le_pow_left₀ (by linarith [hF.nonneg (i - 1), hF.nonneg (i + 1)])
      (by linarith [hF.monotone (show i - 1 ≤ j - 1 by lia),
        hF.monotone (show i + 1 ≤ j + 1 by lia)]) d
  · have havg : Tendsto (fun i : ℤ ↦ (F (i - 1) + F (i + 1)) / 2) atBot (𝓝 0) := by
      simpa using ((isIntCdf_invShiftOp hF).tendsto_atBot.add
        (isIntCdf_shiftOp hF).tendsto_atBot).div_const (2 : ℝ)
    simpa [phiOp_def, zero_pow (show d ≠ 0 by lia)] using havg.pow d
  · have havg : Tendsto (fun i : ℤ ↦ (F (i - 1) + F (i + 1)) / 2) atTop (𝓝 1) := by
      simpa using ((isIntCdf_invShiftOp hF).tendsto_atTop.add
        (isIntCdf_shiftOp hF).tendsto_atTop).div_const (2 : ℝ)
    simpa [phiOp_def] using havg.pow d

/-- For `d ≥ 1`, `phiPrimeOp d` preserves `IsIntCdf`. -/
theorem isIntCdf_phiPrimeOp {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ} (hF : IsIntCdf F) :
    IsIntCdf (phiPrimeOp d F) := by
  rw [← reflectOp_phiOp_reflectOp]
  exact isIntCdf_reflectOp (isIntCdf_phiOp hd (isIntCdf_reflectOp hF))

/-- For `d ≥ 1`, `psiOp d` preserves `IsIntCdf`. -/
theorem isIntCdf_psiOp {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ} (hF : IsIntCdf F) :
    IsIntCdf (psiOp d F) := isIntCdf_phiOp hd (isIntCdf_phiPrimeOp hd hF)

/-- If `F` is an even integer cumulative distribution function, then `phiPrimeOp d F` is constant
across each step `(2 * i - 1, 2 * i)`, reflecting support on odd integers. -/
theorem phiPrimeOp_two_mul_sub_one_eq {d : ℕ} {F : ℤ → ℝ} (hF : IsEvenIntCdf F) (i : ℤ) :
    phiPrimeOp d F (2 * i - 1) = phiPrimeOp d F (2 * i) := by
  simp only [phiPrimeOp_apply]
  rw [show 2 * i - 1 - 1 = 2 * (i - 1) by ring, sub_add_cancel,
    show 2 * i - 1 = 2 * (i - 1) + 1 by ring, hF.apply_two_mul_add_one (i - 1),
    hF.apply_two_mul_add_one i]

/-- If `G : ℤ → ℝ` satisfies `G (2 * i - 1) = G (2 * i)` for all `i : ℤ`, then `phiOp d G`
satisfies `phiOp d G (2 * i) = phiOp d G (2 * i + 1)` for all `i : ℤ`. -/
theorem phiOp_even_of_odd_supported (d : ℕ) {G : ℤ → ℝ}
    (hG : ∀ i : ℤ, G (2 * i - 1) = G (2 * i)) (i : ℤ) :
    phiOp d G (2 * i) = phiOp d G (2 * i + 1) := by
  simp only [phiOp_apply]; rw [add_sub_cancel_right, show 2 * i + 1 + 1 = 2 * (i + 1) by ring,
    hG i, show 2 * i + 1 = 2 * (i + 1) - 1 by ring, hG (i + 1)]

/-- If `G` is an odd-supported integer CDF (`G (2 * i - 1) = G (2 * i)`), then `phiOp d G` is an
even integer CDF (`IsEvenIntCdf (phiOp d G)`) for `d ≥ 1`. -/
theorem isEvenIntCdf_phiOp_of_odd_supported {d : ℕ} (hd : 1 ≤ d) {G : ℤ → ℝ}
    (hG_cdf : IsIntCdf G) (hG_odd : ∀ i : ℤ, G (2 * i - 1) = G (2 * i)) :
    IsEvenIntCdf (phiOp d G) := ⟨isIntCdf_phiOp hd hG_cdf, phiOp_even_of_odd_supported d hG_odd⟩

/-- For `d ≥ 1`, `psiOp d` preserves `IsEvenIntCdf`. -/
theorem isEvenIntCdf_psiOp {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ} (hF : IsEvenIntCdf F) :
    IsEvenIntCdf (psiOp d F) :=
  isEvenIntCdf_phiOp_of_odd_supported hd (isIntCdf_phiPrimeOp hd hF.isIntCdf)
    (phiPrimeOp_two_mul_sub_one_eq hF)

private lemma cookie_pm_one_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℤ} (hX : Measurable X)
    (h1 : P.real {ω | X ω = 1} = 1 / 2) (hm1 : P.real {ω | X ω = -1} = 1 / 2) :
    ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = -1 := by
  have hm_one : MeasurableSet {ω | X ω = 1} := hX (measurableSet_singleton 1)
  have hm_neg : MeasurableSet {ω | X ω = -1} := hX (measurableSet_singleton (-1))
  have hdisj : Disjoint {ω | X ω = 1} {ω | X ω = -1} :=
    Set.disjoint_left.mpr fun ω (ha : X ω = 1) (hb : X ω = -1) ↦ by lia
  have hcompl : P.real ({ω | X ω = 1} ∪ {ω | X ω = -1})ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (hm_one.union hm_neg), measureReal_union hdisj hm_neg, h1, hm1]
    norm_num
  rw [measureReal_eq_zero_iff] at hcompl
  exact mem_ae_iff.mpr hcompl

private lemma measureReal_cookie_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℤ} (hX : Measurable X) (hZ : Measurable Z)
    (hind : IndepFun X Z P)
    (hX_prob : P.real {ω | X ω = 1} = 1 / 2 ∧ P.real {ω | X ω = -1} = 1 / 2) (i : ℤ) :
    P.real {ω | X ω + Z ω ≤ i} = (intCdf P Z (i - 1) + intCdf P Z (i + 1)) / 2 := by
  let A1 : Set Ω := X ⁻¹' {1} ∩ Z ⁻¹' Iic (i - 1)
  let Am1 : Set Ω := X ⁻¹' {-1} ∩ Z ⁻¹' Iic (i + 1)
  have hAm1_meas : MeasurableSet Am1 :=
    (hX (measurableSet_singleton (-1))).inter (hZ MeasurableSet.of_discrete)
  have hdisj : Disjoint A1 Am1 :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by have : X ω = 1 := h1.1; have : X ω = -1 := h2.1; lia
  have hcongr : {ω | X ω + Z ω ≤ i} =ᵐ[P] A1 ∪ Am1 := by
    filter_upwards [cookie_pm_one_ae hX hX_prob.1 hX_prob.2] with ω hω
    simp only [A1, Am1, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff,
      mem_Iic]
    rcases hω with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> lia
  have hPA1 : P.real A1 = (1 / 2 : ℝ) * intCdf P Z (i - 1) := by
    rw [measureReal_def,
      hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1) MeasurableSet.of_discrete,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      show P.real (X ⁻¹' {1}) = 1 / 2 from hX_prob.1]; rfl
  have hPAm1 : P.real Am1 = (1 / 2 : ℝ) * intCdf P Z (i + 1) := by
    rw [measureReal_def,
      hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton (-1))
        MeasurableSet.of_discrete,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      show P.real (X ⁻¹' {-1}) = 1 / 2 from hX_prob.2]; rfl
  rw [measureReal_congr hcongr, measureReal_union hdisj hAm1_meas, hPA1, hPAm1]; ring

/-- **One-step probabilistic maximization CDF formula**:
for `d ≥ 1` independent pairs `(X_j, Z_j)` where each `X_j` is independent of `Z_j`, uniform on
`{+1, -1}`, and each `Z_j` has integer CDF `F`, the maximum `max_j (X_j + Z_j)` has integer CDF
`phiOp d F`. -/
theorem intCdf_sup_add_cookie_eq_phiOp {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Fin d → Ω → ℤ} {F : ℤ → ℝ}
    (hX : ∀ j, Measurable (X j)) (hZ : ∀ j, Measurable (Z j))
    (hind_pairs : iIndepFun (fun j ω ↦ (X j ω, Z j ω)) P)
    (hind_XZ : ∀ j, IndepFun (X j) (Z j) P)
    (hcookie : ∀ j, P.real {ω | X j ω = 1} = 1 / 2 ∧ P.real {ω | X j ω = -1} = 1 / 2)
    (hlaw : ∀ j, intCdf P (Z j) = F) :
    intCdf P (fun ω ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun j ↦ X j ω + Z j ω)) =
      phiOp d F := by
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hind_sum : iIndepFun (fun j ω ↦ X j ω + Z j ω) P :=
    hind_pairs.comp (fun _ (p : ℤ × ℤ) ↦ p.1 + p.2) (fun _ ↦ Measurable.of_discrete)
  ext i; rw [intCdf_apply, phiOp_apply]
  have hset : {ω | Finset.univ.sup' hne (fun j ↦ X j ω + Z j ω) ≤ i} =
      ⋂ j : Fin d, (fun ω ↦ X j ω + Z j ω) ⁻¹' Iic i := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iic, Finset.sup'_le_iff,
      Finset.mem_univ, forall_true_left]
  have hmeas_inter : P (⋂ j : Fin d, (fun ω ↦ X j ω + Z j ω) ⁻¹' Iic i) =
      ∏ j : Fin d, P ((fun ω ↦ X j ω + Z j ω) ⁻¹' Iic i) := by
    simpa using hind_sum.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ ↦ Iic i) (fun _ _ ↦ MeasurableSet.of_discrete)
  rw [hset, measureReal_def, hmeas_inter, ENNReal.toReal_prod]
  have hfactor : ∀ j : Fin d,
      (P ((fun ω ↦ X j ω + Z j ω) ⁻¹' Iic i)).toReal = (F (i - 1) + F (i + 1)) / 2 := fun j ↦ by
    change P.real {ω | X j ω + Z j ω ≤ i} = (F (i - 1) + F (i + 1)) / 2
    rw [measureReal_cookie_add_le (hX j) (hZ j) (hind_XZ j) (hcookie j) i, hlaw j]
  simp only [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **One-step probabilistic minimization CDF formula**:
for `d ≥ 1` independent pairs `(X_j, Z_j)` where each `X_j` is independent of `Z_j`, uniform on
`{+1, -1}`, and each `Z_j` has integer CDF `F`, the minimum `min_j (X_j + Z_j)` has integer CDF
`phiPrimeOp d F`. -/
theorem intCdf_inf_add_cookie_eq_phiPrimeOp {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Fin d → Ω → ℤ} {F : ℤ → ℝ}
    (hX : ∀ j, Measurable (X j)) (hZ : ∀ j, Measurable (Z j))
    (hind_pairs : iIndepFun (fun j ω ↦ (X j ω, Z j ω)) P)
    (hind_XZ : ∀ j, IndepFun (X j) (Z j) P)
    (hcookie : ∀ j, P.real {ω | X j ω = 1} = 1 / 2 ∧ P.real {ω | X j ω = -1} = 1 / 2)
    (hlaw : ∀ j, intCdf P (Z j) = F) :
    intCdf P (fun ω ↦
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun j ↦ X j ω + Z j ω)) =
      phiPrimeOp d F := by
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hind_sum : iIndepFun (fun j ω ↦ X j ω + Z j ω) P :=
    hind_pairs.comp (fun _ (p : ℤ × ℤ) ↦ p.1 + p.2) (fun _ ↦ Measurable.of_discrete)
  ext i; rw [intCdf_apply, phiPrimeOp_apply]
  let S : Set Ω := {ω | Finset.univ.inf' hne (fun j ↦ X j ω + Z j ω) ≤ i}
  have hS_compl : Sᶜ = ⋂ j : Fin d, (fun ω ↦ X j ω + Z j ω) ⁻¹' Ioi i := by
    ext ω; simp only [S, mem_compl_iff, mem_ofPred_eq, not_le, mem_iInter, mem_preimage, mem_Ioi,
      Finset.lt_inf'_iff, Finset.mem_univ, forall_true_left]
  have hS_meas : MeasurableSet S := by
    rw [← compl_compl S, hS_compl]
    exact (MeasurableSet.iInter fun j ↦ ((hX j).add (hZ j)) MeasurableSet.of_discrete).compl
  have hprob_S : P.real S = 1 - P.real Sᶜ := by
    linarith [probReal_compl_eq_one_sub (μ := P) hS_meas]
  have hmeas_inter : P (⋂ j : Fin d, (fun ω ↦ X j ω + Z j ω) ⁻¹' Ioi i) =
      ∏ j : Fin d, P ((fun ω ↦ X j ω + Z j ω) ⁻¹' Ioi i) := by
    simpa using hind_sum.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ ↦ Ioi i) (fun _ _ ↦ MeasurableSet.of_discrete)
  change P.real S = _
  rw [hprob_S, hS_compl, measureReal_def, hmeas_inter, ENNReal.toReal_prod]
  have hfactor : ∀ j : Fin d,
      (P ((fun ω ↦ X j ω + Z j ω) ⁻¹' Ioi i)).toReal = 1 - (F (i - 1) + F (i + 1)) / 2 := fun j ↦ by
    have hexpr : (fun ω ↦ X j ω + Z j ω) ⁻¹' Ioi i = ((fun ω ↦ X j ω + Z j ω) ⁻¹' Iic i)ᶜ := by
      ext ω; simp
    have hm : MeasurableSet ((fun ω ↦ X j ω + Z j ω) ⁻¹' Iic i) :=
      ((hX j).add (hZ j)) MeasurableSet.of_discrete
    rw [← measureReal_def, hexpr, probReal_compl_eq_one_sub hm]
    change 1 - P.real {ω | X j ω + Z j ω ≤ i} = _
    rw [measureReal_cookie_add_le (hX j) (hZ j) (hind_XZ j) (hcookie j) i, hlaw j]
  simp only [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Part 3: Classification of Fixed Points for $d = 2$ -/

/-- Forward one-step iteration map $h_2(x) = 2\sqrt{x} - x$ on $[0, 1]$ from the $d = 2$ fixed-point
recursion. -/
noncomputable def forwardIterTwo (x : ℝ) : ℝ := 2 * Real.sqrt x - x
theorem forwardIterTwo_def : forwardIterTwo = fun x ↦ 2 * Real.sqrt x - x := by rfl
@[simp] theorem forwardIterTwo_apply (x : ℝ) : forwardIterTwo x = 2 * Real.sqrt x - x := by rfl

/-- Algebraic conjugate identity $1 - h_2(x) = (1 - \sqrt{x})^2$ for $x \ge 0$, which linearizes
the $d = 2$ recursion under $x \mapsto 1 - \sqrt{x}$. -/
theorem one_sub_forwardIterTwo {x : ℝ} (hx : 0 ≤ x) :
    1 - forwardIterTwo x = (1 - Real.sqrt x) ^ (2 : ℕ) := by
  rw [forwardIterTwo_apply]; linarith [Real.sq_sqrt hx]

/-- On $[0, 1]$, `forwardIterTwo` takes values in $[0, 1]$ and satisfies $x \le h_2(x)$. -/
theorem forwardIterTwo_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    forwardIterTwo x ∈ Icc (0 : ℝ) 1 := by
  have hs_ge : x ≤ Real.sqrt x := by
    nlinarith [Real.mul_self_sqrt hx.1, Real.sqrt_nonneg x, Real.sqrt_le_one.mpr hx.2]
  have h1 := one_sub_forwardIterTwo hx.1
  rw [forwardIterTwo_apply] at h1 ⊢
  exact ⟨by linarith [hx.1], by nlinarith⟩

/-- Strict monotonicity of `forwardIterTwo` on $[0, 1]$. -/
theorem strictMonoOn_forwardIterTwo : StrictMonoOn forwardIterTwo (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  nlinarith [Real.sqrt_lt_sqrt hx.1 hxy, Real.sqrt_le_one.mpr hy.2, one_sub_forwardIterTwo hx.1,
    one_sub_forwardIterTwo hy.1, Real.sqrt_nonneg x]

/-- For $d = 2$, $\Phi(F) + \Phi'(F) = SF + S^{-1}F$ holds identically for every
$F : \mathbb{Z} \to \mathbb{R}$. -/
theorem phiOp_two_add_phiPrimeOp_two (F : ℤ → ℝ) (i : ℤ) :
    phiOp 2 F i + phiPrimeOp 2 F i = shiftOp F i + invShiftOp F i := by
  simp only [phiOp_apply, phiPrimeOp_apply, shiftOp_apply, invShiftOp_apply]; ring

/-- For $d = 2$, $\Phi'(F) = SF$ is equivalent to $\Phi(F) = S^{-1}F$. -/
theorem phiPrimeOp_two_eq_shiftOp_iff (F : ℤ → ℝ) :
    phiPrimeOp 2 F = shiftOp F ↔ phiOp 2 F = invShiftOp F :=
  ⟨fun h ↦ funext fun i ↦ by linarith [phiOp_two_add_phiPrimeOp_two F i, congr_fun h i],
    fun h ↦ funext fun i ↦ by linarith [phiOp_two_add_phiPrimeOp_two F i, congr_fun h i]⟩

/-- Any solution of $\Phi'(F) = SF$ and $\Phi(F) = S^{-1}F$ is automatically a fixed point of
$\Psi = \Phi \circ \Phi'$. -/
theorem psiOp_eq_self_of_phiPrimeOp_eq_shiftOp {d : ℕ} {F : ℤ → ℝ}
    (h1 : phiPrimeOp d F = shiftOp F) (h2 : phiOp d F = invShiftOp F) : psiOp d F = F := by
  rw [psiOp_def, h1, phiOp_shiftOp, h2, shiftOp_invShiftOp]

/-- Inverse of `forwardIterTwo` on $[0, 1]$, given by $h_2^{-1}(y) = (1 - \sqrt{1 - y})^2$. -/
noncomputable def backwardIterTwo (y : ℝ) : ℝ := (1 - Real.sqrt (1 - y)) ^ (2 : ℕ)
theorem backwardIterTwo_def : backwardIterTwo = fun y ↦ (1 - Real.sqrt (1 - y)) ^ (2 : ℕ) := by
  rfl
@[simp] theorem backwardIterTwo_apply (y : ℝ) :
    backwardIterTwo y = (1 - Real.sqrt (1 - y)) ^ (2 : ℕ) := by rfl

/-- `backwardIterTwo` maps $[0, 1]$ into $[0, 1]$. -/
theorem backwardIterTwo_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    backwardIterTwo y ∈ Icc (0 : ℝ) 1 := by
  have hs0 : 0 ≤ Real.sqrt (1 - y) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - y) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hy.1])
  rw [backwardIterTwo_apply]; exact ⟨sq_nonneg _, pow_le_one₀ (by linarith) (by linarith)⟩

/-- Left inverse identity $h_2^{-1}(h_2(x)) = x$ on $[0, 1]$. -/
theorem backwardIterTwo_forwardIterTwo {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    backwardIterTwo (forwardIterTwo x) = x := by
  have hs1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx.2
  rw [backwardIterTwo_apply, one_sub_forwardIterTwo hx.1, Real.sqrt_sq (by linarith),
    sub_sub_cancel, Real.sq_sqrt hx.1]

/-- Right inverse identity $h_2(h_2^{-1}(y)) = y$ on $[0, 1]$. -/
theorem forwardIterTwo_backwardIterTwo {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    forwardIterTwo (backwardIterTwo y) = y := by
  have hs1 : Real.sqrt (1 - y) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hy.1])
  have hsub : 1 - forwardIterTwo (backwardIterTwo y) = 1 - y := by
    rw [one_sub_forwardIterTwo (backwardIterTwo_mem_Icc hy).1, backwardIterTwo_apply,
      Real.sqrt_sq (by linarith), sub_sub_cancel, Real.sq_sqrt (by linarith [hy.2])]
  linarith

/-- Strict monotonicity of `backwardIterTwo` on $[0, 1]$. -/
theorem strictMonoOn_backwardIterTwo : StrictMonoOn backwardIterTwo (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy; by_contra hnot; push Not at hnot
  rcases hnot.eq_or_lt with heq | hlt
  · have h := congrArg forwardIterTwo heq
    rw [forwardIterTwo_backwardIterTwo hx, forwardIterTwo_backwardIterTwo hy] at h; linarith
  · have h := strictMonoOn_forwardIterTwo (backwardIterTwo_mem_Icc hy)
      (backwardIterTwo_mem_Icc hx) hlt
    rw [forwardIterTwo_backwardIterTwo hy, forwardIterTwo_backwardIterTwo hx] at h; linarith

/-- Integer-indexed iteration $h_2^{(m)}(x)$: forward iterates of `forwardIterTwo` for $m \ge 0$,
and iterates of `backwardIterTwo` for $m < 0$. -/
noncomputable def iterTwoZ : ℤ → ℝ → ℝ
  | Int.ofNat n => forwardIterTwo^[n]
  | Int.negSucc n => backwardIterTwo^[n + 1]

@[simp] theorem iterTwoZ_zero (x : ℝ) : iterTwoZ 0 x = x := by rfl

private lemma iterTwoZ_mem_Icc (m : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iterTwoZ m x ∈ Icc (0 : ℝ) 1 := by
  cases m with
  | ofNat n =>
    dsimp [iterTwoZ]; induction n with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact forwardIterTwo_mem_Icc ih
  | negSucc n =>
    dsimp [iterTwoZ]; induction n with
    | zero => exact backwardIterTwo_mem_Icc hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact backwardIterTwo_mem_Icc ih

private lemma iterTwoZ_succ (m : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iterTwoZ (m + 1) x = forwardIterTwo (iterTwoZ m x) := by
  cases m with
  | ofNat n => exact Function.iterate_succ_apply' _ n x
  | negSucc n =>
    cases n with
    | zero => exact (forwardIterTwo_backwardIterTwo hx).symm
    | succ k =>
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by lia]
      have hmem : backwardIterTwo^[k + 1] x ∈ Icc (0 : ℝ) 1 := iterTwoZ_mem_Icc (Int.negSucc k) hx
      change backwardIterTwo^[k + 1] x = forwardIterTwo (backwardIterTwo^[k + 2] x)
      rw [Function.iterate_succ_apply' backwardIterTwo (k + 1) x,
        forwardIterTwo_backwardIterTwo hmem]

private lemma iterTwoZ_mono_param (m : ℤ) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) : iterTwoZ m x ≤ iterTwoZ m y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · cases m with
    | ofNat n =>
      dsimp [iterTwoZ]; induction n with
      | zero => exact hlt.le
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rcases ih.eq_or_lt with heq | hlt'
        · rw [heq]
        · exact (strictMonoOn_forwardIterTwo (iterTwoZ_mem_Icc k hx)
            (iterTwoZ_mem_Icc k hy) hlt').le
    | negSucc n =>
      dsimp [iterTwoZ]; induction n with
      | zero => exact (strictMonoOn_backwardIterTwo hx hy hlt).le
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rcases ih.eq_or_lt with heq | hlt'
        · rw [heq]
        · exact (strictMonoOn_backwardIterTwo (iterTwoZ_mem_Icc (Int.negSucc k) hx)
            (iterTwoZ_mem_Icc (Int.negSucc k) hy) hlt').le

private lemma tendsto_two_pow_atTop : Tendsto (fun n : ℕ ↦ (2 : ℕ) ^ n) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) tendsto_id

private lemma tendsto_iterTwoZ_atTop {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℤ ↦ iterTwoZ m x) atTop (𝓝 1) := by
  have hgap : ∀ n : ℕ, 1 - forwardIterTwo^[n] x ≤ (1 - x) ^ (2 ^ n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk_mem : forwardIterTwo^[k] x ∈ Icc (0 : ℝ) 1 := iterTwoZ_mem_Icc k ⟨hx.1.le, hx.2.le⟩
      have hs1 : Real.sqrt (forwardIterTwo^[k] x) ≤ 1 := Real.sqrt_le_one.mpr hk_mem.2
      have hle_sqrt : forwardIterTwo^[k] x ≤ Real.sqrt (forwardIterTwo^[k] x) := by
        nlinarith [Real.mul_self_sqrt hk_mem.1, Real.sqrt_nonneg (forwardIterTwo^[k] x)]
      calc
        1 - forwardIterTwo (forwardIterTwo^[k] x)
          = (1 - Real.sqrt (forwardIterTwo^[k] x)) ^ (2 : ℕ) := one_sub_forwardIterTwo hk_mem.1
        _ ≤ (1 - forwardIterTwo^[k] x) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ ≤ ((1 - x) ^ (2 ^ k)) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith [hk_mem.2]) ih 2
        _ = (1 - x) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
  have hpow_lim : Tendsto (fun n : ℕ ↦ (1 - x) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hx.2]) (by linarith [hx.1])
  have hnat_lim : Tendsto (fun n : ℕ ↦ forwardIterTwo^[n] x) atTop (𝓝 1) := by
    have hsub_lim : Tendsto (fun n : ℕ ↦ 1 - forwardIterTwo^[n] x) atTop (𝓝 0) :=
      squeeze_zero (fun n : ℕ ↦ sub_nonneg.mpr (iterTwoZ_mem_Icc (n : ℤ) ⟨hx.1.le, hx.2.le⟩).2)
        hgap (hpow_lim.comp tendsto_two_pow_atTop)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_lim
  rw [Metric.tendsto_nhds] at hnat_lim ⊢
  intro ε hε; obtain ⟨N, hN⟩ := eventually_atTop.mp (hnat_lim ε hε)
  refine eventually_atTop.mpr ⟨(N : ℤ), fun m hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Nat.cast_nonneg N) hm)
  exact hN n (Int.ofNat_le.mp hm)

private lemma tendsto_iterTwoZ_atBot {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℤ ↦ iterTwoZ m x) atBot (𝓝 0) := by
  have hgap : ∀ n : ℕ, backwardIterTwo^[n] x ≤ x ^ (2 ^ n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk_mem : backwardIterTwo^[k] x ∈ Icc (0 : ℝ) 1 := by
        cases k with
        | zero => exact ⟨hx.1.le, hx.2.le⟩
        | succ j => exact iterTwoZ_mem_Icc (Int.negSucc j) ⟨hx.1.le, hx.2.le⟩
      have hs1 : Real.sqrt (1 - backwardIterTwo^[k] x) ≤ 1 :=
        Real.sqrt_le_one.mpr (by linarith [hk_mem.1])
      have h1 : 1 - backwardIterTwo^[k] x ≤ Real.sqrt (1 - backwardIterTwo^[k] x) := by
        nlinarith [Real.mul_self_sqrt (show 0 ≤ 1 - backwardIterTwo^[k] x by linarith [hk_mem.2]),
          Real.sqrt_nonneg (1 - backwardIterTwo^[k] x)]
      calc
        backwardIterTwo (backwardIterTwo^[k] x)
          = (1 - Real.sqrt (1 - backwardIterTwo^[k] x)) ^ (2 : ℕ) := rfl
        _ ≤ (backwardIterTwo^[k] x) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ ≤ (x ^ (2 ^ k)) ^ (2 : ℕ) := pow_le_pow_left₀ hk_mem.1 ih 2
        _ = x ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
  have hpow_lim : Tendsto (fun n : ℕ ↦ x ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2
  have hnat_lim : Tendsto (fun n : ℕ ↦ backwardIterTwo^[n + 1] x) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (iterTwoZ_mem_Icc (Int.negSucc n) ⟨hx.1.le, hx.2.le⟩).1)
      (fun n ↦ hgap (n + 1)) ((hpow_lim.comp tendsto_two_pow_atTop).comp (tendsto_add_atTop_nat 1))
  rw [Metric.tendsto_nhds] at hnat_lim ⊢
  intro ε hε; obtain ⟨N, hN⟩ := eventually_atTop.mp (hnat_lim ε hε)
  refine eventually_atBot.mpr ⟨Int.negSucc N, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero (lt_of_le_of_lt hm (Int.negSucc_lt_zero N))
  exact hN k (by lia)

/-- Two-parameter family $F_{\alpha,\beta}$ of fixed points of $\Psi$ for $d = 2$, defined by
$F_{\alpha,\beta}(2m) = h_2^{(m)}(\alpha)$ and $F_{\alpha,\beta}(2m + 1) = h_2^{(m)}(\beta)$. -/
noncomputable def twoParamFixedPointCdfTwo (α β : ℝ) (i : ℤ) : ℝ :=
  if Even i then iterTwoZ (i / 2) α else iterTwoZ ((i - 1) / 2) β

theorem twoParamFixedPointCdfTwo_def (α β : ℝ) :
    twoParamFixedPointCdfTwo α β = fun i ↦
      if Even i then iterTwoZ (i / 2) α else iterTwoZ ((i - 1) / 2) β := by rfl

@[simp] theorem twoParamFixedPointCdfTwo_two_mul (α β : ℝ) (m : ℤ) :
    twoParamFixedPointCdfTwo α β (2 * m) = iterTwoZ m α := by
  have hev : Even (2 * m) := ⟨m, by ring⟩
  have hdiv : (2 * m) / 2 = m := Int.mul_ediv_cancel_left m (by decide : (2 : ℤ) ≠ 0)
  simp [twoParamFixedPointCdfTwo, hev, hdiv]

@[simp] theorem twoParamFixedPointCdfTwo_two_mul_add_one (α β : ℝ) (m : ℤ) :
    twoParamFixedPointCdfTwo α β (2 * m + 1) = iterTwoZ m β := by
  have hodd : ¬ Even (2 * m + 1) := Int.not_even_iff_odd.mpr ⟨m, rfl⟩
  have hdiv : (2 * m) / 2 = m := Int.mul_ediv_cancel_left m (by decide : (2 : ℤ) ≠ 0)
  simp [twoParamFixedPointCdfTwo, hodd, show 2 * m + 1 - 1 = 2 * m by ring, hdiv]

@[simp] theorem twoParamFixedPointCdfTwo_zero (α β : ℝ) : twoParamFixedPointCdfTwo α β 0 = α := by
  simpa using twoParamFixedPointCdfTwo_two_mul α β 0

@[simp] theorem twoParamFixedPointCdfTwo_one (α β : ℝ) : twoParamFixedPointCdfTwo α β 1 = β := by
  simpa using twoParamFixedPointCdfTwo_two_mul_add_one α β 0

/-- The even-supported one-parameter fixed-point family $F_\alpha = F_{\alpha,\alpha}$ for $d = 2$
and $\alpha \in (0, 1)$, satisfying $F_\alpha(2m) = F_\alpha(2m + 1) = h_2^{(m)}(\alpha)$. -/
noncomputable def evenFixedPointCdfTwo (α : ℝ) : ℤ → ℝ := twoParamFixedPointCdfTwo α α
theorem evenFixedPointCdfTwo_def (α : ℝ) :
    evenFixedPointCdfTwo α = twoParamFixedPointCdfTwo α α := by rfl

@[simp] theorem evenFixedPointCdfTwo_two_mul (α : ℝ) (m : ℤ) :
    evenFixedPointCdfTwo α (2 * m) = iterTwoZ m α := by
  rw [evenFixedPointCdfTwo_def, twoParamFixedPointCdfTwo_two_mul]

@[simp] theorem evenFixedPointCdfTwo_two_mul_add_one (α : ℝ) (m : ℤ) :
    evenFixedPointCdfTwo α (2 * m + 1) = iterTwoZ m α := by
  rw [evenFixedPointCdfTwo_def, twoParamFixedPointCdfTwo_two_mul_add_one]

@[simp] theorem evenFixedPointCdfTwo_zero (α : ℝ) : evenFixedPointCdfTwo α 0 = α := by
  rw [evenFixedPointCdfTwo_def, twoParamFixedPointCdfTwo_zero]

private lemma twoParamFixedPointCdfTwo_step {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (i : ℤ) :
    twoParamFixedPointCdfTwo α β (i + 2) = forwardIterTwo (twoParamFixedPointCdfTwo α β i) := by
  rcases Int.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, show 2 * m + 2 = 2 * (m + 1) by ring,
      twoParamFixedPointCdfTwo_two_mul, twoParamFixedPointCdfTwo_two_mul, iterTwoZ_succ m hα]
  · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, twoParamFixedPointCdfTwo_two_mul_add_one,
      twoParamFixedPointCdfTwo_two_mul_add_one, iterTwoZ_succ m hβ]

/-- For $\alpha \in (0, 1)$ and $\beta \in [\alpha, 2\sqrt{\alpha} - \alpha]$, the two-parameter
family `twoParamFixedPointCdfTwo α β` is a valid integer CDF satisfying
$\Phi(F_{\alpha,\beta}) = S^{-1}F_{\alpha,\beta}$, $\Phi'(F_{\alpha,\beta}) = SF_{\alpha,\beta}$,
and $\Psi(F_{\alpha,\beta}) = F_{\alpha,\beta}$. -/
theorem isIntCdf_and_fixedPoint_twoParamFixedPointCdfTwo {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Icc α (forwardIterTwo α)) :
    IsIntCdf (twoParamFixedPointCdfTwo α β) ∧
      phiOp 2 (twoParamFixedPointCdfTwo α β) = invShiftOp (twoParamFixedPointCdfTwo α β) ∧
      phiPrimeOp 2 (twoParamFixedPointCdfTwo α β) = shiftOp (twoParamFixedPointCdfTwo α β) ∧
      psiOp 2 (twoParamFixedPointCdfTwo α β) = twoParamFixedPointCdfTwo α β := by
  have hα_Icc : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
  have hiter_lt_one : forwardIterTwo α < 1 := by
    have hs : Real.sqrt α < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hα.1.le hα.2
    linarith [one_sub_forwardIterTwo hα.1.le, sq_pos_of_pos (show 0 < 1 - Real.sqrt α by linarith)]
  have hβ_Ioo : β ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hα.1 hβ.1, lt_of_le_of_lt hβ.2 hiter_lt_one⟩
  have hβ_Icc : β ∈ Icc (0 : ℝ) 1 := ⟨hβ_Ioo.1.le, hβ_Ioo.2.le⟩
  have hstep1 : ∀ i : ℤ, twoParamFixedPointCdfTwo α β i ≤ twoParamFixedPointCdfTwo α β (i + 1) := by
    intro i; rcases Int.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by ring, twoParamFixedPointCdfTwo_two_mul,
        twoParamFixedPointCdfTwo_two_mul_add_one]
      exact iterTwoZ_mono_param m hα_Icc hβ_Icc hβ.1
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, twoParamFixedPointCdfTwo_two_mul_add_one,
        twoParamFixedPointCdfTwo_two_mul]
      have hcomm : iterTwoZ (m + 1) α = iterTwoZ m (forwardIterTwo α) := by
        cases m with
        | ofNat n => exact Function.iterate_succ_apply _ n α
        | negSucc n =>
          cases n with
          | zero => exact (backwardIterTwo_forwardIterTwo hα_Icc).symm
          | succ k =>
            rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by lia]
            change backwardIterTwo^[k + 1] α = backwardIterTwo^[k + 2] (forwardIterTwo α)
            rw [Function.iterate_succ_apply backwardIterTwo (k + 1) (forwardIterTwo α),
              backwardIterTwo_forwardIterTwo hα_Icc]
      rw [hcomm]; exact iterTwoZ_mono_param m hβ_Icc (forwardIterTwo_mem_Icc hα_Icc) hβ.2
  have hmono : Monotone (twoParamFixedPointCdfTwo α β) := monotone_int_of_le_succ hstep1
  have hmem : ∀ i : ℤ, twoParamFixedPointCdfTwo α β i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    rcases Int.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring, twoParamFixedPointCdfTwo_two_mul]
      exact iterTwoZ_mem_Icc k hα_Icc
    · rw [twoParamFixedPointCdfTwo_two_mul_add_one]; exact iterTwoZ_mem_Icc k hβ_Icc
  have hbot : Tendsto (twoParamFixedPointCdfTwo α β) atBot (𝓝 0) := by
    have hα_bot := tendsto_iterTwoZ_atBot hα
    rw [Metric.tendsto_nhds] at hα_bot ⊢
    intro ε hε; obtain ⟨M, hM⟩ := eventually_atBot.mp (hα_bot ε hε)
    refine eventually_atBot.mpr ⟨2 * M - 2, fun i hi ↦ ?_⟩
    have hle2 : twoParamFixedPointCdfTwo α β i ≤ iterTwoZ M α :=
      (hmono (show i ≤ 2 * M by lia)).trans_eq (twoParamFixedPointCdfTwo_two_mul α β M)
    have hMM := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (iterTwoZ_mem_Icc M hα_Icc).1] at hMM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmem i).1]
    exact lt_of_le_of_lt hle2 hMM
  have htop : Tendsto (twoParamFixedPointCdfTwo α β) atTop (𝓝 1) := by
    have hα_top := tendsto_iterTwoZ_atTop hα
    rw [Metric.tendsto_nhds] at hα_top ⊢
    intro ε hε; obtain ⟨M, hM⟩ := eventually_atTop.mp (hα_top ε hε)
    refine eventually_atTop.mpr ⟨2 * M, fun i hi ↦ ?_⟩
    have hge : iterTwoZ M α ≤ twoParamFixedPointCdfTwo α β i := by
      rw [← twoParamFixedPointCdfTwo_two_mul α β M]; exact hmono hi
    have hMM := hM M le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (iterTwoZ_mem_Icc M hα_Icc).2)]
      at hMM
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmem i).2)]; linarith
  have hphi :
      phiOp 2 (twoParamFixedPointCdfTwo α β) = invShiftOp (twoParamFixedPointCdfTwo α β) := by
    ext i; rw [phiOp_apply, invShiftOp_apply, show i + 1 = (i - 1) + 2 by ring,
      twoParamFixedPointCdfTwo_step hα_Icc hβ_Icc (i - 1), forwardIterTwo_apply]
    have havg : (twoParamFixedPointCdfTwo α β (i - 1) +
        (2 * Real.sqrt (twoParamFixedPointCdfTwo α β (i - 1)) -
          twoParamFixedPointCdfTwo α β (i - 1))) / 2 =
        Real.sqrt (twoParamFixedPointCdfTwo α β (i - 1)) := by ring
    rw [havg, Real.sq_sqrt (hmem (i - 1)).1]
  have hphi' := (phiPrimeOp_two_eq_shiftOp_iff _).mpr hphi
  exact ⟨⟨hmono, hbot, htop⟩, hphi, hphi', psiOp_eq_self_of_phiPrimeOp_eq_shiftOp hphi' hphi⟩

/-- Any integer CDF $F$ satisfying $\Phi(F) = S^{-1}F$ for $d = 2$ obeys the forward recursion
$F(i) = 2\sqrt{F(i - 2)} - F(i - 2)$ for all $i \in \mathbb{Z}$. -/
theorem eq_forwardIterTwo_of_phiOp_two_eq_invShiftOp {F : ℤ → ℝ} (hF : IsIntCdf F)
    (hphi : phiOp 2 F = invShiftOp F) (i : ℤ) : F i = forwardIterTwo (F (i - 2)) := by
  have hi := congr_fun hphi (i - 1)
  simp only [phiOp_apply, invShiftOp_apply] at hi
  rw [show i - 1 - 1 = i - 2 by ring, sub_add_cancel] at hi
  have hsqrt := congrArg Real.sqrt hi
  rw [Real.sqrt_sq (by linarith [hF.nonneg (i - 2), hF.nonneg i])] at hsqrt
  rw [forwardIterTwo_apply, ← hsqrt]; ring

private lemma eq_iterTwoZ_of_step_aux {g : ℤ → ℝ} (hg : ∀ k : ℤ, g k ∈ Icc (0 : ℝ) 1)
    (hstep : ∀ k : ℤ, g (k + 1) = forwardIterTwo (g k)) (m : ℤ) : g m = iterTwoZ m (g 0) := by
  cases m with
  | ofNat n =>
    dsimp [iterTwoZ]; induction n with
    | zero => rfl
    | succ k ih => rw [Nat.cast_succ, hstep k, ih, Function.iterate_succ_apply']
  | negSucc n =>
    dsimp [iterTwoZ]; induction n with
    | zero =>
      have hback := congrArg backwardIterTwo (hstep (-1))
      simp only [neg_add_cancel] at hback
      rw [backwardIterTwo_forwardIterTwo (hg (-1))] at hback; exact hback.symm
    | succ k ih =>
      have hk := hstep (Int.negSucc (k + 1))
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by lia] at hk
      have hback := congrArg backwardIterTwo hk
      rw [backwardIterTwo_forwardIterTwo (hg _), ih] at hback
      exact hback.symm.trans (Function.iterate_succ_apply' backwardIterTwo (k + 1) (g 0)).symm

/-- **Uniqueness of the two-parameter fixed points for $d = 2$**: any integer CDF $F$ satisfying
$\Phi'(F) = SF$ (equivalently $\Phi(F) = S^{-1}F$) is uniquely determined by $(F(0), F(1))$ as
`twoParamFixedPointCdfTwo (F 0) (F 1)`. -/
theorem eq_twoParamFixedPointCdfTwo_of_phiPrimeOp_eq_shiftOp {F : ℤ → ℝ} (hF : IsIntCdf F)
    (hphi' : phiPrimeOp 2 F = shiftOp F) : F = twoParamFixedPointCdfTwo (F 0) (F 1) := by
  have hstep := eq_forwardIterTwo_of_phiOp_two_eq_invShiftOp hF
    ((phiPrimeOp_two_eq_shiftOp_iff F).mp hphi')
  have heven : ∀ m : ℤ, F (2 * m) = iterTwoZ m (F 0) :=
    eq_iterTwoZ_of_step_aux (g := fun m ↦ F (2 * m)) (fun m ↦ hF.mem_Icc _) (fun k ↦ by
      have h := hstep (2 * (k + 1)); rwa [show 2 * (k + 1) - 2 = 2 * k by ring] at h)
  have hodd : ∀ m : ℤ, F (2 * m + 1) = iterTwoZ m (F 1) :=
    eq_iterTwoZ_of_step_aux (g := fun m ↦ F (2 * m + 1)) (fun m ↦ hF.mem_Icc _) (fun k ↦ by
      have h := hstep (2 * (k + 1) + 1); rwa [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by ring] at h)
  ext i; rcases Int.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, heven m, twoParamFixedPointCdfTwo_two_mul]
  · rw [hodd m, twoParamFixedPointCdfTwo_two_mul_add_one]

/-- Continuity of the one-parameter family $\alpha \mapsto F_\alpha(i)$ on $[0, 1]$ for every
$i \in \mathbb{Z}$. -/
theorem continuousOn_evenFixedPointCdfTwo (i : ℤ) :
    ContinuousOn (fun α : ℝ ↦ evenFixedPointCdfTwo α i) (Icc (0 : ℝ) 1) := by
  have hcont_f : Continuous forwardIterTwo := by
    rw [forwardIterTwo_def]; exact (continuous_const.mul Real.continuous_sqrt).sub continuous_id
  have hcont_b : Continuous backwardIterTwo := by
    rw [backwardIterTwo_def]
    exact
      (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).pow 2
  have hcont_iter : ∀ m : ℤ, Continuous (iterTwoZ m) := fun m ↦ by
    cases m with | ofNat n => exact hcont_f.iterate n | negSucc n => exact hcont_b.iterate (n + 1)
  rcases Int.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring]; simp_rw [evenFixedPointCdfTwo_two_mul]
    exact (hcont_iter m).continuousOn
  · simp_rw [evenFixedPointCdfTwo_two_mul_add_one]; exact (hcont_iter m).continuousOn

/-- **Classification of Fixed Points for $d = 2$ (General Integer CDFs)**:
for every $\alpha \in (0, 1)$ and $\beta \in [\alpha, 2\sqrt{\alpha} - \alpha]$,
`twoParamFixedPointCdfTwo α β` is the unique integer CDF $F$ satisfying $F(0) = \alpha$,
$F(1) = \beta$, and $\Phi'(F) = SF$ (equivalently $\Phi(F) = S^{-1}F$), and it is a fixed point of
$\Psi$. -/
theorem existsUnique_intCdf_fixedPoint_two {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Icc α (forwardIterTwo α)) :
    ∃! F : ℤ → ℝ,
      IsIntCdf F ∧ F 0 = α ∧ F 1 = β ∧ psiOp 2 F = F ∧ phiPrimeOp 2 F = shiftOp F := by
  obtain ⟨hcdf, _, hphi', hpsi⟩ := isIntCdf_and_fixedPoint_twoParamFixedPointCdfTwo hα hβ
  refine ⟨twoParamFixedPointCdfTwo α β,
    ⟨hcdf, twoParamFixedPointCdfTwo_zero α β, twoParamFixedPointCdfTwo_one α β, hpsi, hphi'⟩, ?_⟩
  rintro F ⟨hF, hF0, hF1, -, hFphi'⟩
  rw [eq_twoParamFixedPointCdfTwo_of_phiPrimeOp_eq_shiftOp hF hFphi', hF0, hF1]

/-- **Classification of Fixed Points for $d = 2$ (Even CDFs)**:
for every $\alpha \in (0, 1)$, `evenFixedPointCdfTwo α` is the unique even integer CDF $F$
satisfying $F(0) = \alpha$ and $\Phi'(F) = SF$ (equivalently $\Phi(F) = S^{-1}F$), and it is a
fixed point of $\Psi$. -/
theorem existsUnique_evenIntCdf_fixedPoint_two {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃! F : ℤ → ℝ, IsEvenIntCdf F ∧ F 0 = α ∧ psiOp 2 F = F ∧ phiPrimeOp 2 F = shiftOp F := by
  have hα_le : α ≤ forwardIterTwo α := by
    rw [forwardIterTwo_apply]
    nlinarith [Real.mul_self_sqrt hα.1.le, Real.sqrt_nonneg α, Real.sqrt_le_one.mpr hα.2.le]
  obtain ⟨hcdf, _, hphi', hpsi⟩ :=
    isIntCdf_and_fixedPoint_twoParamFixedPointCdfTwo hα ⟨le_rfl, hα_le⟩
  refine ⟨evenFixedPointCdfTwo α,
    ⟨⟨hcdf, fun m ↦ ?_⟩, evenFixedPointCdfTwo_zero α, hpsi, hphi'⟩, ?_⟩
  · rw [evenFixedPointCdfTwo_two_mul, evenFixedPointCdfTwo_two_mul_add_one]
  · rintro F ⟨hFeven, hF0, -, hFphi'⟩
    have hF1 : F 1 = α := by simpa [hF0] using hFeven.apply_two_mul_add_one 0
    rw [eq_twoParamFixedPointCdfTwo_of_phiPrimeOp_eq_shiftOp hFeven.isIntCdf hFphi', hF0, hF1,
      ← evenFixedPointCdfTwo_def]

/-! ### Part 4: Nonexistence of Shift-Symmetric Fixed Points for $d \ge 3$ -/

/-- General degree-$d$ step function $h_d(x) = 2 x^{1/d} - x$. -/
noncomputable def forwardIterD (d : ℕ) (x : ℝ) : ℝ := 2 * x ^ ((d : ℝ)⁻¹) - x
theorem forwardIterD_def (d : ℕ) : forwardIterD d = fun x ↦ 2 * x ^ ((d : ℝ)⁻¹) - x := by rfl
@[simp] theorem forwardIterD_apply (d : ℕ) (x : ℝ) :
    forwardIterD d x = 2 * x ^ ((d : ℝ)⁻¹) - x := by rfl

private lemma eq_forwardIterD_of_phiOp_eq_invShiftOp {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ}
    (hF : IsIntCdf F) (hphi : phiOp d F = invShiftOp F) (i : ℤ) :
    F i = forwardIterD d (F (i - 2)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by lia)
  have hi := congr_fun hphi (i - 1)
  simp only [phiOp_apply, invShiftOp_apply] at hi
  rw [show i - 1 - 1 = i - 2 by ring, sub_add_cancel] at hi
  have hrpow : (((F (i - 2) + F i) / 2) ^ d) ^ ((d : ℝ)⁻¹) = (F (i - 2)) ^ ((d : ℝ)⁻¹) :=
    congrArg (fun t : ℝ ↦ t ^ ((d : ℝ)⁻¹)) hi
  rw [← Real.rpow_natCast ((F (i - 2) + F i) / 2) d,
    ← Real.rpow_mul (by linarith [hF.nonneg (i - 2), hF.nonneg i]),
    mul_inv_cancel₀ hd_pos.ne', Real.rpow_one] at hrpow
  rw [forwardIterD_apply, ← hrpow]; ring

private lemma tilde_eq_forwardIterD_of_phiPrimeOp_eq_shiftOp {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ}
    (hF : IsIntCdf F) (hphi' : phiPrimeOp d F = shiftOp F) (i : ℤ) :
    1 - F (i - 2) = forwardIterD d (1 - F i) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by lia)
  have hi := congr_fun hphi' (i - 1)
  simp only [phiPrimeOp_apply, shiftOp_apply] at hi
  rw [show i - 1 - 1 = i - 2 by ring, sub_add_cancel] at hi
  have hrpow : ((1 - (F (i - 2) + F i) / 2) ^ d) ^ ((d : ℝ)⁻¹) = (1 - F i) ^ ((d : ℝ)⁻¹) :=
    congrArg (fun t : ℝ ↦ t ^ ((d : ℝ)⁻¹)) (by linarith : (1 - (F (i - 2) + F i) / 2) ^ d = 1 - F i)
  rw [← Real.rpow_natCast (1 - (F (i - 2) + F i) / 2) d,
    ← Real.rpow_mul (by linarith [hF.le_one (i - 2), hF.le_one i]),
    mul_inv_cancel₀ hd_pos.ne', Real.rpow_one,
    show 1 - (F (i - 2) + F i) / 2 = ((1 - F (i - 2)) + (1 - F i)) / 2 by ring] at hrpow
  rw [forwardIterD_apply, ← hrpow]; ring

private lemma one_sub_pow_eq_mul_sum_range (d : ℕ) (y : ℝ) :
    1 - y ^ d = (1 - y) * ∑ k ∈ Finset.range d, y ^ k := by
  induction d with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring

private lemma gt_one_forwardIterD_near_one {d : ℕ} (hd : 3 ≤ d) :
    ∀ x ∈ Ioo ((3 / 4 : ℝ) ^ d) 1, 1 < forwardIterD d x := by
  intro x hx
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by lia)
  have hx_pos : 0 < x := lt_trans (pow_pos (by norm_num) d) hx.1
  let y : ℝ := x ^ ((d : ℝ)⁻¹)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hy_lt_one : y < 1 := Real.rpow_lt_one hx_pos.le hx.2 (inv_pos.mpr hd_pos)
  have hyd : y ^ d = x := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, inv_mul_cancel₀ hd_pos.ne',
      Real.rpow_one]
  have hy_gt : (3 / 4 : ℝ) < y := by
    have hlt := Real.rpow_lt_rpow (pow_nonneg (by norm_num) d) hx.1 (inv_pos.mpr hd_pos)
    rwa [← Real.rpow_natCast (3 / 4 : ℝ) d, ← Real.rpow_mul (by norm_num),
      mul_inv_cancel₀ hd_pos.ne', Real.rpow_one] at hlt
  have hsum_ge : 1 + y + y ^ (2 : ℕ) ≤ ∑ k ∈ Finset.range d, y ^ k := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd)
      (fun k _ _ ↦ pow_nonneg hy_pos.le k)
    have hr3 : ∑ k ∈ Finset.range 3, y ^ k = 1 + y + y ^ (2 : ℕ) := by simp [Finset.sum_range_succ]
    linarith
  have hident : forwardIterD d x - 1 = (1 - y) * ((∑ k ∈ Finset.range d, y ^ k) - 2) := by
    rw [forwardIterD_apply, show x ^ ((d : ℝ)⁻¹) = y from rfl, ← hyd]
    linarith [one_sub_pow_eq_mul_sum_range d y]
  linarith [mul_pos (show 0 < 1 - y by linarith) (show 0 < (∑ k ∈ Finset.range d, y ^ k) - 2 by
    nlinarith)]

/-- **Nonexistence of Shift-Symmetric Fixed Points for $d \ge 3$**:
for every $d \ge 3$, there is no integer cumulative distribution function $F$ satisfying both
$\Psi(F) = F$ and $\Phi'(F) = SF$. -/
theorem not_exists_intCdf_fixedPoint_shift_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ F : ℤ → ℝ, IsIntCdf F ∧ psiOp d F = F ∧ phiPrimeOp d F = shiftOp F := by
  rintro ⟨F, hF, hpsi, hphi'⟩
  have hd1 : 1 ≤ d := by lia
  have hshift_phi : shiftOp (phiOp d F) = F :=
    (phiOp_shiftOp d F).symm.trans ((congrArg (phiOp d) hphi'.symm).trans hpsi)
  have hphi : phiOp d F = invShiftOp F :=
    (invShiftOp_shiftOp (phiOp d F)).symm.trans (congrArg invShiftOp hshift_phi)
  have hrec_F := eq_forwardIterD_of_phiOp_eq_invShiftOp hd1 hF hphi
  have hrec_tilde := tilde_eq_forwardIterD_of_phiPrimeOp_eq_shiftOp hd1 hF hphi'
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| hF.tendsto_atTop.eventually <|
    lt_mem_nhds (pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) (by lia : d ≠ 0))
  have hF_N_eq_one : F N = 1 := by
    by_contra hne
    have hgt := gt_one_forwardIterD_near_one hd (F N)
      ⟨hN N le_rfl, lt_of_le_of_ne (hF.le_one N) hne⟩
    have hnext : F (N + 2) = forwardIterD d (F N) := by
      simpa [show N + 2 - 2 = N by ring] using hrec_F (N + 2)
    linarith [hF.le_one (N + 2)]
  have hback_one : ∀ n : ℕ, F (N - 2 * (n : ℤ)) = 1 := fun n ↦ by
    induction n with
    | zero => simpa using hF_N_eq_one
    | succ k ih =>
      have hk := hrec_tilde (N - 2 * (k : ℤ))
      rw [show N - 2 * (k : ℤ) - 2 = N - 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring, ih, sub_self,
        forwardIterD_apply, Real.zero_rpow (inv_ne_zero (by positivity)), mul_zero, sub_zero] at hk
      linarith
  obtain ⟨M, hM⟩ := eventually_atBot.mp <|
    hF.tendsto_atBot.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  let n₀ : ℕ := Int.toNat (N - M) + 1
  linarith [hM (N - 2 * (n₀ : ℤ)) (by dsimp [n₀]; lia), hback_one n₀]

/-- Specialization of `not_exists_intCdf_fixedPoint_shift_of_three_le` to even integer CDFs. -/
theorem not_exists_evenIntCdf_fixedPoint_shift_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ F : ℤ → ℝ, IsEvenIntCdf F ∧ psiOp d F = F ∧ phiPrimeOp d F = shiftOp F := by
  rintro ⟨F, hF, hpsi, hphi'⟩
  exact not_exists_intCdf_fixedPoint_shift_of_three_le hd ⟨F, hF.isIntCdf, hpsi, hphi'⟩

end Papers.arxiv_2605_11539
