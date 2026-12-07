module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07198.AnalyticKernelTools
public import Papers.arxiv_2608_07198.FractionalDivisor
public import Papers.arxiv_2608_07198.MainMinorArcs
public import Papers.arxiv_2608_07198.SelbergDelangeInput

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2608_07198.ArithAppTools
import Papers.arxiv_2608_07198.ExpSumTools
import Papers.arxiv_2608_07198.MajorArcs

/-!
# Major and Minor Arcs and Minor-Arc Moment Bound

Formalizes the major/minor arc decomposition on the shifted fundamental domain
$[-P/X, 1 - P/X)$, Proposition 5.12 (`prop:minor-arcs`), Lemma 5.15 (`lem:model-integral`), and
the parameter choices Eq. (5.16) (`eq:BJ-choice`) from Section 5.5 of Nicolas Robles,
"Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`). All proofs use
only standard Lean axioms.

## Main declarations

- `majorArc`, `majorArcs`, `minorArcs`, `majorArcModel`: major/minor arc sets and major-arc model.
- `momentParamB`, `momentParamJ`: the parameters $B$ and $J_1$ from Eq. (5.16) (`eq:BJ-choice`).
- `integral_expSum_rpow_eq_major_add_minor`, `integral_majorArcs_eq_sum`: arc decomposition.
- `prop_minor_arcs`: Proposition 5.12 (`prop:minor-arcs`) bounding the $L^s$ minor-arc moment.
- `lem_model_integral`: Lemma 5.15 (`lem:model-integral`) evaluating the major-arc model integral.
-/

public section

namespace Papers.arxiv_2608_07198

open Complex Finset MeasureTheory Real Set

/-! ### Definitions and parameter choices -/

/-- Individual major arc $\mathfrak{M}(q, r) = [r/q - P/X, r/q + P/X]$. -/
noncomputable def majorArc (X P : ℝ) (q r : ℕ) : Set ℝ :=
  Set.Icc ((r : ℝ) / (q : ℝ) - P / X) ((r : ℝ) / (q : ℝ) + P / X)

/-- Definitional equality for `majorArc`. -/
theorem majorArc_def (X P : ℝ) (q r : ℕ) :
    majorArc X P q r = Set.Icc ((r : ℝ) / (q : ℝ) - P / X) ((r : ℝ) / (q : ℝ) + P / X) := by rfl

/-- Union of major arcs $\mathfrak{M}$ inside the shifted fundamental domain $[-P/X, 1 - P/X)$. -/
noncomputable def majorArcs (X P : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 ⌊P⌋₊, ⋃ r ∈ (Finset.range q).filter (·.Coprime q), majorArc X P q r

/-- Definitional equality for `majorArcs`. -/
theorem majorArcs_def (X P : ℝ) :
    majorArcs X P =
      ⋃ q ∈ Finset.Icc 1 ⌊P⌋₊, ⋃ r ∈ (Finset.range q).filter (·.Coprime q), majorArc X P q r := by
  rfl

/-- Minor arcs $\mathfrak{m} = [-P/X, 1 - P/X) \setminus \mathfrak{M}$. -/
noncomputable def minorArcs (X P : ℝ) : Set ℝ :=
  Set.Ico (-P / X) (1 - P / X) \ majorArcs X P

/-- Definitional equality for `minorArcs`. -/
theorem minorArcs_def (X P : ℝ) :
    minorArcs X P = Set.Ico (-P / X) (1 - P / X) \ majorArcs X P := by rfl

/-- Major-arc model $T_q(\beta) = \sum_{j = 0}^{J - 1} \lambda_j(z, q) W_{z - 1 - j}(X, \beta)$. -/
noncomputable def majorArcModel (z : ℝ) (J : ℕ) (X : ℝ) (q : ℕ) (β : ℝ) : ℂ :=
  ∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) X β

/-- Definitional equality for `majorArcModel`. -/
theorem majorArcModel_def (z : ℝ) (J : ℕ) (X : ℝ) (q : ℕ) (β : ℝ) :
    majorArcModel z J X q β =
      ∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) X β := by rfl

/-- Major-arc width exponent $B = 2 C(a, b) + 2 (s (1 - z) + 1) / (s - 2)$. -/
noncomputable def momentParamB (z : ℚ) (s : ℝ) : ℝ :=
  2 * mainLogExp z.num.natAbs z.den + 2 * (s * (1 - (z : ℝ)) + 1) / (s - 2)

/-- Definitional equality for `momentParamB`. -/
theorem momentParamB_def (z : ℚ) (s : ℝ) :
    momentParamB z s =
      2 * mainLogExp z.num.natAbs z.den + 2 * (s * (1 - (z : ℝ)) + 1) / (s - 2) := by rfl

/-- Major-arc expansion depth $J_1 = \lceil 4 B + 4 s + 8 \rceil$. -/
noncomputable def momentParamJ (z : ℚ) (s : ℝ) : ℕ :=
  ⌈4 * momentParamB z s + 4 * s + 8⌉₊

/-- Definitional equality for `momentParamJ`. -/
theorem momentParamJ_def (z : ℚ) (s : ℝ) :
    momentParamJ z s = ⌈4 * momentParamB z s + 4 * s + 8⌉₊ := by rfl

/-! ### Logarithmic growth thresholds and continuity -/

private lemma exists_log_rpow_le_mul_rpow {a α : ℝ} (ha : 0 ≤ a) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → (Real.log X) ^ a ≤ C * X ^ α := by
  let k : ℕ := ⌊a⌋₊ + 1
  have hak : a ≤ (k : ℝ) := by push_cast [k]; exact (Nat.lt_floor_add_one a).le
  refine ⟨max 1 ((k.factorial : ℝ) / α ^ k), by positivity, fun X hX ↦ ?_⟩
  have hXα : 1 ≤ X ^ α := Real.one_le_rpow hX hα.le
  by_cases h1 : Real.log X ≤ 1
  · exact (Real.rpow_le_rpow (Real.log_nonneg hX) h1 ha).trans
      ((Real.one_rpow a).trans_le (by nlinarith [le_max_left (1 : ℝ) ((k.factorial : ℝ) / α ^ k)]))
  · push Not at h1
    have hexp := Real.pow_div_factorial_le_exp (α * Real.log X) (by positivity) k
    rw [show Real.exp (α * Real.log X) = X ^ α by rw [Real.rpow_def_of_pos (by linarith), mul_comm],
      mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hexp
    have hlogk : (Real.log X) ^ k ≤ ((k.factorial : ℝ) / α ^ k) * X ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα k)]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le h1.le hak).trans
      ((Real.rpow_natCast _ _).trans_le
        (hlogk.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))

/-- Threshold $X_0 \ge 4$ ensuring $P = (\log X)^B \ge 1$ and $2 P^3 < X$ for all $X \ge X_0$. -/
theorem exists_majorArcs_threshold {B : ℝ} (hB : 0 < B) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      1 ≤ (Real.log X) ^ B ∧ 2 * ((Real.log X) ^ B) ^ 3 < X := by
  obtain ⟨C, hC, hbd⟩ := exists_log_rpow_le_mul_rpow (a := 3 * B) (α := 1 / 2)
    (by positivity) (by norm_num)
  refine ⟨max 4 ((2 * C + 1) ^ 2), le_max_left _ _, fun X hX ↦ ?_⟩
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hL1 : 1 < Real.log X := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log X := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  refine ⟨(Real.one_lt_rpow hL1 hB).le, ?_⟩
  have hpow : ((Real.log X) ^ B) ^ 3 = (Real.log X) ^ (3 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
  have h1 : (Real.log X) ^ (3 * B) ≤ C * X ^ ((1 : ℝ) / 2) := hbd X (by linarith)
  have hsq : 2 * C + 1 ≤ X ^ ((1 : ℝ) / 2) := by
    have hX2 : (2 * C + 1) ^ 2 ≤ X := (le_max_right _ _).trans hX
    have := Real.rpow_le_rpow (by positivity) hX2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
    simpa using this
  have hXeq : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = X := by
    rw [← Real.rpow_add hXpos]; norm_num
  have hXhalf_pos : 0 < X ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hXpos _
  rw [hpow]
  nlinarith

private lemma continuous_logOscIntegral (w : ℝ) {X : ℝ} (hX : 2 ≤ X) :
    Continuous (logOscIntegral w X) := by
  have hfun : logOscIntegral w X =
      fun β : ℝ ↦ ∫ t in (2 : ℝ)..X, ((Real.log (max 2 t)) ^ w : ℝ) *
        CircleMethod.stdExp (β * t) := by
    ext β
    rw [logOscIntegral_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hX] at ht
    rw [max_eq_right ht.1]
  rw [hfun]
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      (((Real.log (max 2 p.2)) ^ w : ℝ) : ℂ) * CircleMethod.stdExp (p.1 * p.2)) := by
    have hlog : Continuous (fun p : ℝ × ℝ ↦ Real.log (max 2 p.2)) :=
      Continuous.log (continuous_const.max continuous_snd)
        fun p ↦ (lt_of_lt_of_le zero_lt_two (le_max_left 2 p.2)).ne'
    have hrpow : Continuous (fun p : ℝ × ℝ ↦ (Real.log (max 2 p.2)) ^ w) :=
      hlog.rpow_const fun p ↦
        Or.inl (Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_left 2 p.2))).ne'
    exact (Complex.continuous_ofReal.comp hrpow).mul
      (CircleMethod.continuous_stdExp.comp (continuous_fst.mul continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 2 X

/-- Continuity of the major-arc model $\beta \mapsto T_q(\beta)$ for $X \ge 2$. -/
theorem continuous_majorArcModel (z : ℝ) (J : ℕ) {X : ℝ} (hX : 2 ≤ X) (q : ℕ) :
    Continuous (majorArcModel z J X q) := by
  have hfun : majorArcModel z J X q =
      fun β ↦ ∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) X β :=
    funext fun β ↦ majorArcModel_def z J X q β
  rw [hfun]
  have hsum : ∀ (S : Finset ℕ),
      Continuous (fun β ↦ ∑ j ∈ S, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) X β) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have : (fun β ↦ ∑ j ∈ insert a s,
          majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) X β) =
          fun β ↦ majorArcCoeff z q a * logOscIntegral (z - 1 - (a : ℝ)) X β +
            ∑ j ∈ s, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) X β :=
        funext fun β ↦ Finset.sum_insert ha
      rw [this]
      exact (continuous_const.mul (continuous_logOscIntegral _ hX)).add ih
  exact hsum (Finset.range J)

/-! ### Major/minor arc geometry and integral decomposition -/

private lemma majorArc_subset_Ico {X P : ℝ} (hP : 1 ≤ P) (hXP : 2 * P ^ 3 < X)
    {q r : ℕ} (hq1 : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (hr : r < q) :
    majorArc X P q r ⊆ Set.Ico (-P / X) (1 - P / X) := by
  intro α hα
  rw [majorArc_def, Set.mem_Icc] at hα
  have hXpos : 0 < X := by nlinarith [pow_pos (by linarith : (0 : ℝ) < P) 3]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hneg : -P / X = -(P / X) := neg_div X P
  refine ⟨?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ (r : ℝ) / (q : ℝ) := by positivity
    linarith [hα.1]
  · by_cases hq_eq : q = 1
    · subst hq_eq
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add] at hα
      have h2P : 2 * P < X := by nlinarith [sq_nonneg (P - 1)]
      have hPX : 2 * (P / X) < 1 := by
        rw [← mul_div_assoc]; exact (div_lt_one hXpos).mpr h2P
      linarith [hα.2]
    · have hr_le : (r : ℝ) ≤ (q : ℝ) - 1 := by
        have : r + 1 ≤ q := hr
        have hcast : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have hdiv : (r : ℝ) / (q : ℝ) ≤ 1 - 1 / P := by
        have h1 : (r : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
          rw [div_le_iff₀ hqpos]; field_simp [hqpos.ne']; linarith
        have h2 : 1 / P ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hqpos hqP
        linarith
      have h2P2 : 2 * P ^ 2 < X := by nlinarith [sq_nonneg P]
      have hPX : 2 * (P / X) < 1 / P := by
        rw [← mul_div_assoc, div_lt_div_iff₀ hXpos (by linarith)]; nlinarith
      linarith [hα.2]

private lemma majorArcs_subset_Ico {X P : ℝ} (hP : 1 ≤ P) (hXP : 2 * P ^ 3 < X) :
    majorArcs X P ⊆ Set.Ico (-P / X) (1 - P / X) := by
  rw [majorArcs_def]
  refine Set.iUnion₂_subset fun q hq ↦ Set.iUnion₂_subset fun r hr ↦ ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqP : (q : ℝ) ≤ P :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le (by linarith))
  have hrlt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  exact majorArc_subset_Ico hP hXP hq1 hqP hrlt

private lemma majorArc_disjoint {X P : ℝ} (hP : 1 ≤ P) (hXP : 2 * P ^ 3 < X)
    {q₁ r₁ q₂ r₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₁P : (q₁ : ℝ) ≤ P) (hc₁ : r₁.Coprime q₁)
    (hq₂ : 1 ≤ q₂) (hq₂P : (q₂ : ℝ) ≤ P) (hc₂ : r₂.Coprime q₂)
    (hne : (q₁, r₁) ≠ (q₂, r₂)) :
    Disjoint (majorArc X P q₁ r₁) (majorArc X P q₂ r₂) := by
  rw [Set.disjoint_left]
  intro α h₁ h₂
  rw [majorArc_def, Set.mem_Icc] at h₁ h₂
  have hXpos : 0 < X := by nlinarith [pow_pos (by linarith : (0 : ℝ) < P) 3]
  have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
  have hmul_ne : (r₁ : ℤ) * (q₂ : ℤ) ≠ (r₂ : ℤ) * (q₁ : ℤ) := by
    intro heq
    have hnat : r₁ * q₂ = r₂ * q₁ := by exact_mod_cast heq
    have hd1 : q₁ ∣ q₂ := hc₁.symm.dvd_of_dvd_mul_left ⟨r₂, by linarith⟩
    have hd2 : q₂ ∣ q₁ := hc₂.symm.dvd_of_dvd_mul_left ⟨r₁, by linarith⟩
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hd1 hd2
    subst hqeq
    have hreq : r₁ = r₂ := mul_right_cancel₀ (by omega : q₁ ≠ 0) hnat
    exact hne (by simp [hreq])
  have habs_int : (1 : ℝ) ≤ |(r₁ : ℝ) * (q₂ : ℝ) - (q₁ : ℝ) * (r₂ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(r₁ : ℤ) * (q₂ : ℤ) - (q₁ : ℤ) * (r₂ : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr (by rw [mul_comm (q₁ : ℤ)]; exact hmul_ne))
    exact_mod_cast h1
  have hdiff : 1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ)| := by
    rw [div_sub_div _ _ hq₁pos.ne' hq₂pos.ne', abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
    exact div_le_div_of_nonneg_right habs_int (mul_pos hq₁pos hq₂pos).le
  have hP2 : 1 / P ^ 2 ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hq₁pos hq₂pos) (by nlinarith)
  have hlt : 2 * P / X < 1 / P ^ 2 := by
    rw [div_lt_div_iff₀ hXpos (pow_pos (by linarith) 2)]; linarith
  have htri : |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ)| ≤ 2 * P / X := by
    have ha1 : |α - (r₁ : ℝ) / (q₁ : ℝ)| ≤ P / X := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have ha2 : |α - (r₂ : ℝ) / (q₂ : ℝ)| ≤ P / X := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ)|
        = |((r₁ : ℝ) / (q₁ : ℝ) - α) + (α - (r₂ : ℝ) / (q₂ : ℝ))| := by ring_nf
      _ ≤ |(r₁ : ℝ) / (q₁ : ℝ) - α| + |α - (r₂ : ℝ) / (q₂ : ℝ)| := abs_add_le _ _
      _ = |α - (r₁ : ℝ) / (q₁ : ℝ)| + |α - (r₂ : ℝ) / (q₂ : ℝ)| := by rw [abs_sub_comm]
      _ ≤ P / X + P / X := add_le_add ha1 ha2
      _ = 2 * P / X := by ring
  linarith

private lemma measurableSet_majorArc (X P : ℝ) (q r : ℕ) : MeasurableSet (majorArc X P q r) := by
  rw [majorArc_def]; exact measurableSet_Icc

private lemma measurableSet_majorArcs (X P : ℝ) : MeasurableSet (majorArcs X P) := by
  rw [majorArcs_def]
  exact Finset.measurableSet_biUnion _ fun q _ ↦
    Finset.measurableSet_biUnion _ fun r _ ↦ measurableSet_majorArc X P q r

private lemma measurableSet_minorArcs (X P : ℝ) : MeasurableSet (minorArcs X P) :=
  measurableSet_Ico.diff (measurableSet_majorArcs X P)

/-- Splitting the unit-interval integral of a continuous $1$-periodic function into major and
minor arcs on $[-P/X, 1 - P/X)$. -/
theorem integral_expSum_rpow_eq_major_add_minor {z : ℝ} {s X P : ℝ} (hs : 0 < s)
    (hP : 1 ≤ P) (hXP : 2 * P ^ 3 < X) :
    ∫ α in (0 : ℝ)..1, ‖expSum (z : ℂ) X α‖ ^ s =
      (∫ α in majorArcs X P, ‖expSum (z : ℂ) X α‖ ^ s) +
        (∫ α in minorArcs X P, ‖expSum (z : ℂ) X α‖ ^ s) := by
  let f : ℝ → ℝ := fun α ↦ ‖expSum (z : ℂ) X α‖ ^ s
  have hf_cont : Continuous f :=
    ((continuous_expSum (z : ℂ) X).norm).rpow_const fun _ ↦ Or.inr hs.le
  have hf_per : Function.Periodic f 1 := fun α ↦ by
    dsimp [f]; rw [expSum_periodic (z : ℂ) X α]
  have hshift : ∫ α in (0 : ℝ)..1, f α = ∫ α in (-P / X)..(1 - P / X), f α := by
    have h := hf_per.intervalIntegral_add_eq (-P / X) 0
    simpa [show -P / X + 1 = 1 - P / X by ring] using h.symm
  have hle : -P / X ≤ 1 - P / X := by rw [neg_div]; linarith
  have hIco : ∫ α in (-P / X)..(1 - P / X), f α = ∫ α in Set.Ico (-P / X) (1 - P / X), f α := by
    rw [intervalIntegral.integral_of_le hle, ← setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc]
  have hsub : majorArcs X P ⊆ Set.Ico (-P / X) (1 - P / X) := majorArcs_subset_Ico hP hXP
  have hint_Ico : IntegrableOn f (Set.Ico (-P / X) (1 - P / X)) :=
    (hf_cont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hunion : Set.Ico (-P / X) (1 - P / X) = majorArcs X P ∪ minorArcs X P := by
    rw [minorArcs_def, Set.union_sdiff_cancel hsub]
  have hdisj : Disjoint (majorArcs X P) (minorArcs X P) := by
    rw [minorArcs_def]; exact disjoint_sdiff_self_right
  rw [hshift, hIco, hunion, setIntegral_union hdisj (measurableSet_minorArcs X P)
    (hint_Ico.mono_set hsub) (hint_Ico.mono_set Set.sdiff_subset)]

/-- Expressing the major-arc integral of any continuous function as a double sum over moduli $q$
and reduced residues $r$. -/
theorem integral_majorArcs_eq_sum {X P : ℝ} (hP : 1 ≤ P) (hXP : 2 * P ^ 3 < X)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ α in majorArcs X P, f α =
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, ∑ r ∈ (Finset.range q).filter (·.Coprime q),
        ∫ β in (-P / X)..(P / X), f ((r : ℝ) / (q : ℝ) + β) := by
  have hXpos : 0 < X := by nlinarith [pow_pos (by linarith : (0 : ℝ) < P) 3]
  have hPX_nn : 0 ≤ P / X := by positivity
  have hint_Ico : IntegrableOn f (Set.Ico (-P / X) (1 - P / X)) :=
    (hf.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hq_disj : Set.PairwiseDisjoint (Finset.Icc 1 ⌊P⌋₊ : Set ℕ)
      (fun q ↦ ⋃ r ∈ (Finset.range q).filter (·.Coprime q), majorArc X P q r) := by
    intro q₁ hq₁ q₂ hq₂ hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hq₁ hq₂
    refine Set.disjoint_iUnion₂_left.mpr fun r₁ hr₁ ↦ Set.disjoint_iUnion₂_right.mpr fun r₂ hr₂ ↦ ?_
    exact majorArc_disjoint hP hXP hq₁.1
      ((Nat.cast_le.mpr hq₁.2).trans (Nat.floor_le (by linarith)))
      (Finset.mem_filter.mp hr₁).2 hq₂.1
      ((Nat.cast_le.mpr hq₂.2).trans (Nat.floor_le (by linarith)))
      (Finset.mem_filter.mp hr₂).2 (fun h ↦ hne (congrArg Prod.fst h))
  rw [majorArcs_def, MeasureTheory.integral_biUnion_finset (Finset.Icc 1 ⌊P⌋₊)
    (fun q _ ↦ Finset.measurableSet_biUnion _ fun r _ ↦ measurableSet_majorArc X P q r) hq_disj
    (fun q hq ↦ hint_Ico.mono_set (Set.iUnion₂_subset fun r hr ↦
      majorArc_subset_Ico hP hXP (Finset.mem_Icc.mp hq).1
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le (by linarith)))
        (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)))]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqP : (q : ℝ) ≤ P :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le (by linarith))
  have hr_disj : Set.PairwiseDisjoint (((Finset.range q).filter (·.Coprime q)) : Set ℕ)
      (fun r ↦ majorArc X P q r) := by
    intro r₁ hr₁ r₂ hr₂ hne
    simp only [Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
    exact majorArc_disjoint hP hXP hq1 hqP hr₁.2 hq1 hqP hr₂.2
      (fun h ↦ hne (congrArg Prod.snd h))
  rw [MeasureTheory.integral_biUnion_finset _ (fun r _ ↦ measurableSet_majorArc X P q r) hr_disj
    (fun r hr ↦ hint_Ico.mono_set (majorArc_subset_Ico hP hXP hq1 hqP
      (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [majorArc_def, setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : (r : ℝ) / (q : ℝ) - P / X ≤
      (r : ℝ) / (q : ℝ) + P / X),
    show (r : ℝ) / (q : ℝ) - P / X = (r : ℝ) / (q : ℝ) + -P / X by ring]
  exact (intervalIntegral.integral_comp_add_left f ((r : ℝ) / (q : ℝ))
    (a := -P / X) (b := P / X)).symm

/-! ### Proposition `prop:minor-arcs` -/

private lemma minorArcs_dirichlet_approx {X P α : ℝ} (hP : 1 ≤ P) (hXP : 2 * P ^ 3 < X)
    (hα : α ∈ minorArcs X P) :
    ∃ (r : ℤ) (q : ℕ), 1 ≤ q ∧ P < (q : ℝ) ∧ (q : ℝ) ≤ X / P ∧ IsCoprime r (q : ℤ) ∧
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
  have hPpos : 0 < P := by linarith
  have hXpos : 0 < X := by nlinarith [pow_pos hPpos 3]
  have hQ : 1 ≤ X / P := (one_le_div hPpos).mpr (by nlinarith [sq_nonneg (P - 1)])
  obtain ⟨r, q, hq1, hqQ, hcop, hdist1, hdist2⟩ := exists_coprime_rat_approx α hQ
  refine ⟨r, q, hq1, ?_, hqQ, hcop, hdist2⟩
  by_contra hqle
  push Not at hqle
  rw [minorArcs_def, Set.mem_sdiff] at hα
  have hαIco := hα.1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hdistP : |α - (r : ℝ) / (q : ℝ)| ≤ P / X := by
    have h1 : 1 / ((q : ℝ) * (X / P)) = P / ((q : ℝ) * X) := by field_simp [hPpos.ne', hXpos.ne']
    rw [h1] at hdist1
    exact hdist1.trans (div_le_div_of_nonneg_left hPpos.le (by positivity)
      (by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq1]))
  have h2P2 : 2 * P ^ 2 < X := by nlinarith [sq_nonneg P]
  have hr_gt : -1 < (r : ℝ) := by
    have h1 : (r : ℝ) / (q : ℝ) ≥ α - P / X := by linarith [(abs_sub_le_iff.mp hdistP).1]
    have h2 : -(1 / (q : ℝ)) < -(2 * (P / X)) := by
      rw [neg_lt_neg_iff, ← mul_div_assoc, div_lt_div_iff₀ hXpos hqpos]
      nlinarith
    have hnegP : -P / X = -(P / X) := neg_div X P
    have h3 : -1 / (q : ℝ) < (r : ℝ) / (q : ℝ) := by
      rw [neg_div]; linarith [hαIco.1]
    rwa [div_lt_div_iff_of_pos_right hqpos] at h3
  have hr_lt : (r : ℝ) < (q : ℝ) := by
    have h1 : (r : ℝ) / (q : ℝ) ≤ α + P / X := by linarith [(abs_sub_le_iff.mp hdistP).2]
    have h2 : (r : ℝ) / (q : ℝ) < 1 := by linarith [hαIco.2]
    rwa [div_lt_one hqpos] at h2
  have hr_nn : 0 ≤ r := by
    have : (-1 : ℤ) < r := by exact_mod_cast hr_gt
    omega
  let r₀ : ℕ := r.toNat
  have hr₀_eq : (r₀ : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hr₀_real : (r₀ : ℝ) = (r : ℝ) := by exact_mod_cast hr₀_eq
  have hr₀_lt : r₀ < q := by exact_mod_cast (hr₀_real.symm ▸ hr_lt)
  have hr₀_cop : r₀.Coprime q := by
    have h := Int.isCoprime_iff_nat_coprime.mp (hr₀_eq ▸ hcop)
    simpa [Int.natAbs_natCast] using h
  have hmem : α ∈ majorArcs X P := by
    rw [majorArcs_def]
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hqle⟩) ?_
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₀_lt, hr₀_cop⟩) ?_
    rw [majorArc_def, Set.mem_Icc, hr₀_real]
    exact ⟨by linarith [(abs_sub_le_iff.mp hdistP).2], by linarith [(abs_sub_le_iff.mp hdistP).1]⟩
  exact hα.2 hmem

/-- Proposition 5.12 (`prop:minor-arcs`): for rational $z$ with
$0 < |z| < 1$, real $s > 2$, and $B > 0$,
$\int_{\mathfrak{m}} |S_z(\alpha)|^s\,d\alpha \ll_{s, z, B}
X^{s - 1} (\log X)^{(s - 2) (C - B / 2)}$. -/
theorem prop_minor_arcs {z : ℚ} (hz0 : 0 < |z|) (hz1 : |z| < 1) {s B : ℝ}
    (hs : 2 < s) (hB : 0 < B) :
    ∃ X₀ M : ℝ, 3 ≤ X₀ ∧ 0 < M ∧ ∀ X : ℝ, X₀ ≤ X →
      ∫ α in minorArcs X ((Real.log X) ^ B), ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s ≤
        M * X ^ (s - 1) * (Real.log X) ^ ((s - 2) * (mainLogExp z.num.natAbs z.den - B / 2)) := by
  set C := mainLogExp z.num.natAbs z.den
  have hCpos : 0 < C := mainLogExp_pos z.num.natAbs z.den
  obtain ⟨M₀, hM₀, hmain⟩ := thm_main_rat hz0 hz1
  obtain ⟨X₁, hX₁4, hX₁⟩ := exists_majorArcs_threshold hB
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_log_rpow_le_mul_rpow (a := B / 2) (α := 1 / 10)
    (by positivity) (by norm_num)
  let K : ℝ := 3 * M₀ * (2 : ℝ) ^ C
  have hKpos : 0 < K := by positivity
  refine ⟨max X₁ (C₂ ^ 10), K ^ (s - 2), by linarith [le_max_left X₁ (C₂ ^ 10)],
    by positivity, fun X hX ↦ ?_⟩
  have hX_ge1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX4 : 4 ≤ X := hX₁4.trans hX_ge1
  have hXpos : 0 < X := by linarith
  set L := Real.log X
  set P := L ^ B
  have hL1 : 1 < L := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log X := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLpos : 0 < L := by linarith
  obtain ⟨hP1, hXP⟩ := hX₁ X hX_ge1
  have hPpos : 0 < P := by linarith
  have hX45 : X ^ ((4 : ℝ) / 5) ≤ X * L ^ (-B / 2) := by
    have h1 : L ^ (B / 2) ≤ C₂ * X ^ ((1 : ℝ) / 10) := hbd₂ X (by linarith)
    have h2 : C₂ ≤ X ^ ((1 : ℝ) / 10) := by
      have hC2X : C₂ ^ 10 ≤ X := (le_max_right _ _).trans hX
      have := Real.rpow_le_rpow (by positivity) hC2X (show (0 : ℝ) ≤ 1 / 10 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      simpa using this
    have h3 : L ^ (B / 2) ≤ X ^ ((1 : ℝ) / 5) := by
      have hmul : X ^ ((1 : ℝ) / 10) * X ^ ((1 : ℝ) / 10) = X ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hXpos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 10)]
    have hLB_pos : 0 < L ^ (B / 2) := Real.rpow_pos_of_pos hLpos _
    rw [show (-B / 2 : ℝ) = -(B / 2) by ring, Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
      le_div_iff₀ hLB_pos]
    calc X ^ ((4 : ℝ) / 5) * L ^ (B / 2)
        ≤ X ^ ((4 : ℝ) / 5) * X ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hXpos.le _)
      _ = X := by rw [← Real.rpow_add hXpos]; norm_num
  have hlog2 : Real.log (2 * X) ≤ 2 * L := by
    rw [Real.log_mul two_ne_zero hXpos.ne']
    have hlog2_lt : Real.log 2 < L := Real.log_lt_log zero_lt_two (by linarith)
    linarith
  have hsup : ∀ α ∈ minorArcs X P,
      ‖expSum ((z : ℝ) : ℂ) X α‖ ≤ K * X * L ^ (C - B / 2) := fun α hα ↦ by
    obtain ⟨r, q, hq1, hqP, hqXP, hcop, hdist⟩ := minorArcs_dirichlet_approx hP1 hXP hα
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h1 := hmain X α r q (by linarith) hq1 hcop hdist
    have hrtP : Real.sqrt P = L ^ (B / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; ring_nf
    have hinvP : X / Real.sqrt P = X * L ^ (-B / 2) := by
      rw [hrtP, show (-B / 2 : ℝ) = -(B / 2) by ring, Real.rpow_neg hLpos.le, div_eq_mul_inv]
    have ht1 : X / Real.sqrt (q : ℝ) ≤ X * L ^ (-B / 2) := by
      rw [← hinvP]
      exact div_le_div_of_nonneg_left hXpos.le (Real.sqrt_pos.mpr hPpos)
        (Real.sqrt_le_sqrt hqP.le)
    have ht3 : Real.sqrt (X * (q : ℝ)) ≤ X * L ^ (-B / 2) := by
      rw [← hinvP]
      calc Real.sqrt (X * (q : ℝ))
          ≤ Real.sqrt (X * (X / P)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqXP hXpos.le)
        _ = Real.sqrt (X ^ 2 / P) := by ring_nf
        _ = X / Real.sqrt P := by rw [Real.sqrt_div (sq_nonneg X), Real.sqrt_sq hXpos.le]
    have hlogC : (Real.log (2 * X)) ^ C ≤ (2 : ℝ) ^ C * L ^ C := by
      calc (Real.log (2 * X)) ^ C
          ≤ (2 * L) ^ C := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog2 hCpos.le
        _ = (2 : ℝ) ^ C * L ^ C := Real.mul_rpow zero_le_two hLpos.le
    have hsum3 : X / Real.sqrt (q : ℝ) + X ^ ((4 : ℝ) / 5) + Real.sqrt (X * (q : ℝ)) ≤
        3 * (X * L ^ (-B / 2)) := by linarith
    have hlog2_nn : 0 ≤ (Real.log (2 * X)) ^ C := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    calc ‖expSum ((z : ℝ) : ℂ) X α‖
        ≤ M₀ * (X / Real.sqrt (q : ℝ) + X ^ ((4 : ℝ) / 5) + Real.sqrt (X * (q : ℝ))) *
            (Real.log (2 * X)) ^ C := h1
      _ ≤ M₀ * (3 * (X * L ^ (-B / 2))) * ((2 : ℝ) ^ C * L ^ C) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum3 hM₀.le) hlogC hlog2_nn (by positivity)
      _ = K * X * (L ^ C * L ^ (-B / 2)) := by dsimp [K]; ring
      _ = K * X * L ^ (C - B / 2) := by
          rw [← Real.rpow_add hLpos, show C + -B / 2 = C - B / 2 by ring]
  have hpoint : ∀ α ∈ minorArcs X P,
      ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s ≤
        (K * X * L ^ (C - B / 2)) ^ (s - 2) * ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2 := fun α hα ↦ by
    set w := ‖expSum ((z : ℝ) : ℂ) X α‖
    have hw_nn : 0 ≤ w := norm_nonneg _
    by_cases hw0 : w = 0
    · simp [hw0, Real.zero_rpow (by linarith : s ≠ 0)]
    · have hw_pos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
      have hsplit : w ^ s = w ^ (s - 2) * w ^ 2 := by
        rw [← Real.rpow_natCast w 2, ← Real.rpow_add hw_pos]; push_cast; ring_nf
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hw_nn (hsup α hα) (by linarith)) (sq_nonneg w)
  have hf_cont : Continuous (fun α : ℝ ↦ ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) :=
    ((continuous_expSum ((z : ℝ) : ℂ) X).norm).rpow_const fun _ ↦ Or.inr (by linarith)
  have hf2_cont : Continuous (fun α : ℝ ↦ ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2) :=
    ((continuous_expSum ((z : ℝ) : ℂ) X).norm).pow 2
  have hint_s : IntegrableOn (fun α : ℝ ↦ ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) (minorArcs X P) :=
    (hf_cont.integrableOn_Icc).mono_set ((Set.sdiff_subset).trans Set.Ico_subset_Icc_self)
  have hint_2 : IntegrableOn (fun α : ℝ ↦ ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2)
      (Set.Ico (-P / X) (1 - P / X)) :=
    (hf2_cont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hmono : ∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s ≤
      (K * X * L ^ (C - B / 2)) ^ (s - 2) *
        ∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_mono_on hint_s ((hint_2.mono_set Set.sdiff_subset).const_mul _)
      (measurableSet_minorArcs X P) hpoint
  have hL2 : ∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2 ≤ X := by
    have hsub : ∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2 ≤
        ∫ α in Set.Ico (-P / X) (1 - P / X), ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2 :=
      setIntegral_mono_set hint_2 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall Set.sdiff_subset)
    have hper : Function.Periodic (fun α : ℝ ↦ ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2) 1 := fun α ↦ by
      dsimp only; rw [expSum_periodic ((z : ℝ) : ℂ) X α]
    have hshift : ∫ α in Set.Ico (-P / X) (1 - P / X), ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2 =
        ∫ α in (0 : ℝ)..1, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2 := by
      have hle : -P / X ≤ 1 - P / X := by rw [neg_div]; linarith
      rw [setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hle]
      have h := hper.intervalIntegral_add_eq (-P / X) 0
      simpa [show -P / X + 1 = 1 - P / X by ring] using h
    have hparseval : ∫ α in (0 : ℝ)..1, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ 2 ≤ X := by
      rw [integral_norm_expSum_sq]
      have hz_le : |(z : ℝ)| ≤ 1 := by exact_mod_cast hz1.le
      calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖generalizedDivisor ((z : ℝ) : ℂ) n‖ ^ 2
          ≤ ∑ _n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            have h1 := norm_generalizedDivisor_le_one hz_le n
            nlinarith [norm_nonneg (generalizedDivisor ((z : ℝ) : ℂ) n)]
        _ = (⌊X⌋₊ : ℝ) := by simp
        _ ≤ X := Nat.floor_le hXpos.le
    linarith
  have hpow_alg : (K * X * L ^ (C - B / 2)) ^ (s - 2) * X =
      K ^ (s - 2) * X ^ (s - 1) * L ^ ((s - 2) * (C - B / 2)) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _),
      Real.mul_rpow hKpos.le hXpos.le, ← Real.rpow_mul hLpos.le,
      mul_comm (C - B / 2) (s - 2)]
    have hXpow : X ^ (s - 2) * X = X ^ (s - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hXpos]; ring_nf
    calc K ^ (s - 2) * X ^ (s - 2) * L ^ ((s - 2) * (C - B / 2)) * X
        = K ^ (s - 2) * (X ^ (s - 2) * X) * L ^ ((s - 2) * (C - B / 2)) := by ring
      _ = K ^ (s - 2) * X ^ (s - 1) * L ^ ((s - 2) * (C - B / 2)) := by rw [hXpow]
  calc ∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s
      ≤ (K * X * L ^ (C - B / 2)) ^ (s - 2) * X :=
        hmono.trans (mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg (by positivity) _))
    _ = K ^ (s - 2) * X ^ (s - 1) * L ^ ((s - 2) * (C - B / 2)) := hpow_alg

/-! ### Lemma `lem:model-integral` -/

private lemma integral_Ioi_rpow_neg_le_div {a c : ℝ} (ha : 1 < a) (hc : 0 < c) :
    ∫ u in Set.Ioi c, u ^ (-a) ≤ c ^ (1 - a) / (a - 1) := by
  have heq := integral_Ioi_rpow_of_lt (a := -a) (c := c) (by linarith) hc
  rw [heq]
  have h1 : -c ^ (-a + 1) / (-a + 1) = c ^ (1 - a) / (a - 1) := by
    rw [show (-a + 1 : ℝ) = -(a - 1) by ring, show (1 - a : ℝ) = -(a - 1) by ring]
    field_simp [(by linarith : a - 1 ≠ 0)]
  exact h1.le

private lemma integral_model_diff_weight_le {s L P : ℝ} (hs : 2 < s) (hL : 1 ≤ L) (hP : 0 ≤ P) :
    let m₀ : ℝ → ℝ := fun u ↦ if u = 0 then 1 else min 1 (1 / |u|)
    let h : ℝ → ℝ := fun u ↦ if u = 0 then 1 / L else min (1 / L) (1 / (|u| * Real.sqrt L))
    Integrable (fun u : ℝ ↦ (m₀ u) ^ (s - 1) * h u) ∧
      ∫ u in (-P)..P, (m₀ u) ^ (s - 1) * h u ≤
        2 * (1 + 1 / (s - 2) + 1 / (s - 1)) / L := by
  intro m₀ h
  have hLpos : 0 < L := by linarith
  have hrtL_ge : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hrtL_pos : 0 < Real.sqrt L := by linarith
  let g : ℝ → ℝ := fun u ↦ (m₀ u) ^ (s - 1) * h u
  have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u ↦ by
    dsimp [g, m₀, h]
    split_ifs
    · positivity
    · exact mul_nonneg (Real.rpow_nonneg (le_min zero_le_one (by positivity)) _)
        (le_min (by positivity) (by positivity))
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by
    dsimp [g, m₀, h]
    by_cases hu : u = 0
    · simp [hu]
    · simp [hu, neg_ne_zero.mpr hu]
  have hg_meas : Measurable g := by
    have hm₀ : Measurable m₀ :=
      Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.min (measurable_const.div continuous_abs.measurable))
    have hh : Measurable h :=
      Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.min (measurable_const.div
          (continuous_abs.measurable.mul measurable_const)))
    exact (hm₀.pow_const (s - 1)).mul hh
  have hIoc1 : IntegrableOn g (Set.Ioc (0 : ℝ) 1) ∧
      ∫ u in Set.Ioc (0 : ℝ) 1, g u ≤ 1 / L := by
    have hbd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, g u ≤ 1 / L := fun u hu ↦ by
      have hu0 : u ≠ 0 := hu.1.ne'
      have hm1 : m₀ u ≤ 1 := by simp [m₀, hu0]
      have hh1 : h u ≤ 1 / L := by simp [h, hu0]
      have hm_nn : 0 ≤ m₀ u := by
        simp only [m₀, hu0, ite_false]; exact le_min zero_le_one (by positivity)
      calc g u ≤ 1 ^ (s - 1) * (1 / L) :=
            mul_le_mul (Real.rpow_le_rpow hm_nn hm1 (by linarith)) hh1
              (by simp only [h, hu0, ite_false]; exact le_min (by positivity) (by positivity))
              (by norm_num)
        _ = 1 / L := by simp
    have hint : IntegrableOn g (Set.Ioc (0 : ℝ) 1) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 1 / L)).mono'
        hg_meas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (hg_nn u)]
      exact hbd u hu
    refine ⟨hint, ?_⟩
    have hle := setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hbd
    simpa [Measure.real_def, Real.volume_Ioc] using hle
  have hIoc2 : IntegrableOn g (Set.Ioc (1 : ℝ) (Real.sqrt L)) ∧
      ∫ u in Set.Ioc (1 : ℝ) (Real.sqrt L), g u ≤ (1 / (s - 2)) / L := by
    have hbd : ∀ u ∈ Set.Ioc (1 : ℝ) (Real.sqrt L), g u ≤ (1 / L) * u ^ (-(s - 1)) := fun u hu ↦ by
      have hupos : 0 < u := lt_trans zero_lt_one hu.1
      have hu0 : u ≠ 0 := hupos.ne'
      have hm : m₀ u ≤ 1 / u := by
        simp only [m₀, hu0, ite_false, abs_of_pos hupos]; exact min_le_right _ _
      have hh : h u ≤ 1 / L := by simp [h, hu0]
      have hm_nn : 0 ≤ m₀ u := by
        simp only [m₀, hu0, ite_false]; exact le_min zero_le_one (by positivity)
      have hrpow : (1 / u) ^ (s - 1) = u ^ (-(s - 1)) := by
        rw [one_div, Real.inv_rpow hupos.le, Real.rpow_neg hupos.le]
      calc g u ≤ (1 / u) ^ (s - 1) * (1 / L) :=
            mul_le_mul (Real.rpow_le_rpow hm_nn hm (by linarith)) hh
              (by simp only [h, hu0, ite_false]; exact le_min (by positivity) (by positivity))
              (by positivity)
        _ = (1 / L) * u ^ (-(s - 1)) := by rw [hrpow, mul_comm]
    have hint_dom : IntegrableOn (fun u : ℝ ↦ (1 / L) * u ^ (-(s - 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(s - 1)) (c := 1) (by linarith) zero_lt_one).const_mul _
    have hint : IntegrableOn g (Set.Ioc (1 : ℝ) (Real.sqrt L)) := by
      refine (hint_dom.mono_set Set.Ioc_subset_Ioi_self).mono'
        hg_meas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (hg_nn u)]
      exact hbd u hu
    refine ⟨hint, ?_⟩
    have h1 : ∫ u in Set.Ioc (1 : ℝ) (Real.sqrt L), g u ≤
        ∫ u in Set.Ioc (1 : ℝ) (Real.sqrt L), (1 / L) * u ^ (-(s - 1)) :=
      setIntegral_mono_on hint (hint_dom.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hbd
    have h2 : ∫ u in Set.Ioc (1 : ℝ) (Real.sqrt L), (1 / L) * u ^ (-(s - 1)) ≤
        ∫ u in Set.Ioi (1 : ℝ), (1 / L) * u ^ (-(s - 1)) := by
      refine setIntegral_mono_set hint_dom ?_ (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans zero_lt_one hu).le _)
    have h3 : ∫ u in Set.Ioi (1 : ℝ), (1 / L) * u ^ (-(s - 1)) ≤ (1 / (s - 2)) / L := by
      rw [MeasureTheory.integral_const_mul]
      have hi := integral_Ioi_rpow_neg_le_div (a := s - 1) (c := 1) (by linarith) zero_lt_one
      rw [Real.one_rpow, show s - 1 - 1 = s - 2 by ring] at hi
      exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring)
    exact (h1.trans h2).trans h3
  have hIoi3 : IntegrableOn g (Set.Ioi (Real.sqrt L)) ∧
      ∫ u in Set.Ioi (Real.sqrt L), g u ≤ (1 / (s - 1)) / L := by
    have hbd : ∀ u ∈ Set.Ioi (Real.sqrt L), g u ≤ (1 / Real.sqrt L) * u ^ (-s) := fun u hu ↦ by
      have hupos : 0 < u := lt_trans hrtL_pos hu
      have hu0 : u ≠ 0 := hupos.ne'
      have hm : m₀ u ≤ 1 / u := by
        simp only [m₀, hu0, ite_false, abs_of_pos hupos]; exact min_le_right _ _
      have hh : h u ≤ 1 / (u * Real.sqrt L) := by
        simp only [h, hu0, ite_false, abs_of_pos hupos]; exact min_le_right _ _
      have hm_nn : 0 ≤ m₀ u := by
        simp only [m₀, hu0, ite_false]; exact le_min zero_le_one (by positivity)
      have hrpow : (1 / u) ^ (s - 1) * (1 / (u * Real.sqrt L)) = (1 / Real.sqrt L) * u ^ (-s) := by
        rw [one_div u, Real.inv_rpow hupos.le, ← Real.rpow_neg hupos.le, one_div (u * Real.sqrt L),
          mul_inv, ← Real.rpow_neg_one u]
        calc u ^ (-(s - 1)) * (u ^ (-1 : ℝ) * (Real.sqrt L)⁻¹)
            = (Real.sqrt L)⁻¹ * (u ^ (-(s - 1)) * u ^ (-1 : ℝ)) := by ring
          _ = (1 / Real.sqrt L) * u ^ (-s) := by
              rw [one_div, ← Real.rpow_add hupos, show -(s - 1) + -1 = -s by ring]
      calc g u ≤ (1 / u) ^ (s - 1) * (1 / (u * Real.sqrt L)) :=
            mul_le_mul (Real.rpow_le_rpow hm_nn hm (by linarith)) hh
              (by simp only [h, hu0, ite_false]; exact le_min (by positivity) (by positivity))
              (by positivity)
        _ = (1 / Real.sqrt L) * u ^ (-s) := hrpow
    have hint_dom :
        IntegrableOn (fun u : ℝ ↦ (1 / Real.sqrt L) * u ^ (-s)) (Set.Ioi (Real.sqrt L)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -s) (c := Real.sqrt L) (by linarith) hrtL_pos).const_mul _
    have hint : IntegrableOn g (Set.Ioi (Real.sqrt L)) := by
      refine hint_dom.mono' hg_meas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (hg_nn u)]
      exact hbd u hu
    refine ⟨hint, ?_⟩
    have h1 : ∫ u in Set.Ioi (Real.sqrt L), g u ≤
        ∫ u in Set.Ioi (Real.sqrt L), (1 / Real.sqrt L) * u ^ (-s) :=
      setIntegral_mono_on hint hint_dom measurableSet_Ioi hbd
    have h2 : ∫ u in Set.Ioi (Real.sqrt L), (1 / Real.sqrt L) * u ^ (-s) ≤
        (1 / Real.sqrt L) * ((Real.sqrt L) ^ (1 - s) / (s - 1)) := by
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_Ioi_rpow_neg_le_div (a := s) (c := Real.sqrt L) (by linarith) hrtL_pos)
        (by positivity)
    have h3 : (1 / Real.sqrt L) * (Real.sqrt L) ^ (1 - s) ≤ 1 / L := by
      rw [one_div (Real.sqrt L), ← Real.rpow_neg_one (Real.sqrt L), ← Real.rpow_add hrtL_pos,
        show -1 + (1 - s) = -s by ring, Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le,
        one_div L, ← Real.rpow_neg_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    calc ∫ u in Set.Ioi (Real.sqrt L), g u
        ≤ (1 / Real.sqrt L) * ((Real.sqrt L) ^ (1 - s) / (s - 1)) := h1.trans h2
      _ = ((1 / Real.sqrt L) * (Real.sqrt L) ^ (1 - s)) / (s - 1) := by ring
      _ ≤ (1 / L) / (s - 1) := div_le_div_of_nonneg_right h3 (by linarith)
      _ = (1 / (s - 1)) / L := by ring
  have hIoi1 : IntegrableOn g (Set.Ioi (1 : ℝ)) ∧
      ∫ u in Set.Ioi (1 : ℝ), g u ≤ (1 / (s - 2) + 1 / (s - 1)) / L := by
    have hunion : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (Real.sqrt L) ∪ Set.Ioi (Real.sqrt L) :=
      (Set.Ioc_union_Ioi_eq_Ioi hrtL_ge).symm
    refine ⟨by rw [hunion]; exact hIoc2.1.union hIoi3.1, ?_⟩
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc2.1 hIoi3.1]
    linarith [hIoc2.2, hIoi3.2, show (1 / (s - 2)) / L + (1 / (s - 1)) / L =
      (1 / (s - 2) + 1 / (s - 1)) / L by ring]
  have hIoi0 : IntegrableOn g (Set.Ioi (0 : ℝ)) ∧
      ∫ u in Set.Ioi (0 : ℝ), g u ≤ (1 + 1 / (s - 2) + 1 / (s - 1)) / L := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    refine ⟨by rw [hunion]; exact hIoc1.1.union hIoi1.1, ?_⟩
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc1.1 hIoi1.1]
    linarith [hIoc1.2, hIoi1.2, show 1 / L + (1 / (s - 2) + 1 / (s - 1)) / L =
      (1 + 1 / (s - 2) + 1 / (s - 1)) / L by ring]
  have hg_int : Integrable g := by
    have hneg : IntegrableOn g (Set.Iio (0 : ℝ)) := by
      have hcomp := hIoi0.1.comp_neg
      simp only [hg_even, neg_Ioi, neg_zero] at hcomp
      exact hcomp
    have hset_eq : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
        Set.mem_singleton_iff, ← lt_or_lt_iff_ne]
    have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [hset_eq]
      exact ae_eq_univ.mpr (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
    exact integrableOn_univ.mp ((hneg.union hIoi0.1).congr_set_ae hae.symm)
  refine ⟨hg_int, ?_⟩
  have hfull : ∫ u : ℝ, g u = 2 * ∫ u in Set.Ioi (0 : ℝ), g u := by
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hg_int.integrableOn hg_int.integrableOn
    have hIic : ∫ u in Set.Iic (0 : ℝ), g u = ∫ u in Set.Ioi (0 : ℝ), g u := by
      have hc := integral_comp_neg_Ioi (0 : ℝ) g
      simpa [hg_even] using hc.symm
    linarith
  have hle : ∫ u in (-P)..P, g u ≤ ∫ u : ℝ, g u := by
    rw [intervalIntegral.integral_of_le (by linarith : -P ≤ P)]
    exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn)
  linarith [hIoi0.2, show 2 * ((1 + 1 / (s - 2) + 1 / (s - 1)) / L) =
    2 * (1 + 1 / (s - 2) + 1 / (s - 1)) / L by ring]

/-- Lemma 5.15 (`lem:model-integral`): asymptotic evaluation of the
$L^s$ integral of the major-arc model $T_q(\beta)$ over $|\beta| \le P/X$. -/
theorem lem_model_integral {z : ℝ} (hz1 : |z| < 1) {s B ε : ℝ}
    (hs : 2 < s) (hB : 2 / (s - 2) ≤ B) (hε0 : 0 < ε) (J₁ : ℕ) (hJ₁ : 1 ≤ J₁) :
    ∃ X₀ M : ℝ, 4 ≤ X₀ ∧ 0 < M ∧ ∀ X : ℝ, X₀ ≤ X →
      let L := Real.log X
      let P := L ^ B
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ P →
        |(∫ β in (-P / X)..(P / X), ‖majorArcModel z J₁ X q β‖ ^ s) -
          X ^ (s - 1) * L ^ (s * (z - 1)) * (‖majorArcCoeff z q 0‖ ^ s * kernelMomentConst s)| ≤
          M * X ^ (s - 1) * L ^ (s * (z - 1)) * ((q : ℝ) ^ ((-1 + ε) * s) / L) := by
  have hz_lt1 : z < 1 := (abs_lt.mp hz1).2
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  choose Xu Cu hXu4 hCu_pos _hCu_bd hApproxA using fun j : ℕ ↦
    exists_scaledKernel_approx (w := z - 1 - (j : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
  choose Xk Ck' hXk_ge _hCk'_pos hCk_bd1' hCk_bd2' using fun j : ℕ ↦ hApproxA j hBpos
  let Ck : ℕ → ℝ := fun j ↦ max (Cu j) (Ck' j)
  have hXk4 : ∀ j : ℕ, 4 ≤ Xk j := fun j ↦ (hXu4 j).trans (hXk_ge j)
  have hCk_pos : ∀ j : ℕ, 0 < Ck j := fun j ↦ lt_of_lt_of_le (hCu_pos j) (le_max_left _ _)
  choose Clam hClam_pos hClam_bd using fun j : ℕ ↦ exists_norm_majorArcCoeff_le hz1 j hε0
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_abs_norm_rpow_sub_norm_rpow_le_alt (s := s) (by linarith)
  obtain ⟨Ct, hCt_pos, hCt⟩ := exists_integral_norm_modelKernel_tail_le (s := s) (by linarith)
  let X₀ : ℝ := 4 + ∑ j ∈ Finset.range J₁, Xk j
  let C₀ : ℝ := Clam 0
  let CΔ : ℝ := Clam 0 * Ck 0 + ∑ j ∈ Finset.Ico 1 J₁, Clam j * (1 + Ck j)
  have hC₀_pos : 0 < C₀ := hClam_pos 0
  have hCΔ_pos : 0 < CΔ := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 J₁, Clam j * (1 + Ck j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hClam_pos j).le (by linarith [hCk_pos j])
    have h0_pos : 0 < Clam 0 * Ck 0 := mul_pos (hClam_pos 0) (hCk_pos 0)
    linarith
  let W : ℝ := 2 * (1 + 1 / (s - 2) + 1 / (s - 1))
  have hW_pos : 0 < W := by
    have : 0 < 1 / (s - 2) := one_div_pos.mpr (by linarith)
    have : 0 < 1 / (s - 1) := one_div_pos.mpr (by linarith)
    dsimp [W]; linarith
  let M : ℝ := Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ * W + C₀ ^ s * Ct
  have hX₀4 : 4 ≤ X₀ := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J₁, Xk j :=
      Finset.sum_nonneg fun j _ ↦ by linarith [hXk4 j]
    dsimp [X₀]; linarith
  have hM_pos : 0 < M := by
    have h1 : 0 < Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ * W := by positivity
    have h2 : 0 < C₀ ^ s * Ct := by positivity
    dsimp [M]; linarith
  refine ⟨X₀, M, hX₀4, hM_pos, fun X hX q hq1 hqP ↦ ?_⟩
  set L := Real.log X
  set P := L ^ B
  have hX4 : 4 ≤ X := hX₀4.trans hX
  have hXpos : 0 < X := by linarith
  have hL1 : 1 < L := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log X := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLpos : 0 < L := by linarith
  have hP1 : 1 ≤ P := (Real.one_lt_rpow hL1 hBpos).le
  have hPpos : 0 < P := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hXj_le : ∀ j ∈ Finset.range J₁, Xk j ≤ X := fun j hj ↦ by
    have h1 : Xk j ≤ ∑ i ∈ Finset.range J₁, Xk i :=
      Finset.single_le_sum (fun i _ ↦ by linarith [hXk4 i]) hj
    linarith
  let G : ℝ → ℂ := fun u ↦
    ∑ j ∈ Finset.range J₁,
      majorArcCoeff z q j * ((L ^ (-(j : ℝ)) : ℝ) : ℂ) * scaledKernel (z - 1 - (j : ℝ)) X u
  have hscale : ∀ u : ℝ,
      majorArcModel z J₁ X q (u / X) = (X : ℂ) * ((L ^ (z - 1) : ℝ) : ℂ) * G u := fun u ↦ by
    rw [majorArcModel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [logOscIntegral_eq_mul_scaledKernel (by linarith), div_mul_cancel₀ _ hXpos.ne',
      show z - 1 - (j : ℝ) = (z - 1) + -(j : ℝ) by ring, Real.rpow_add hLpos,
      Complex.ofReal_mul]
    ring
  have hnorm_scale : ∀ u : ℝ,
      ‖majorArcModel z J₁ X q (u / X)‖ ^ s = X ^ s * L ^ (s * (z - 1)) * ‖G u‖ ^ s := fun u ↦ by
    rw [hscale u, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hXpos.le, Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
      Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow hXpos.le (Real.rpow_nonneg hLpos.le _), ← Real.rpow_mul hLpos.le,
      mul_comm (z - 1) s]
  have hsub_int : ∫ β in (-P / X)..(P / X), ‖majorArcModel z J₁ X q β‖ ^ s =
      X ^ (s - 1) * L ^ (s * (z - 1)) * ∫ u in (-P)..P, ‖G u‖ ^ s := by
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun β : ℝ ↦ ‖majorArcModel z J₁ X q β‖ ^ s) (a := -P) (b := P) hXpos.ne'
    simp_rw [hnorm_scale, intervalIntegral.integral_const_mul] at hcomp
    rw [smul_eq_mul] at hcomp
    have hXpow : X⁻¹ * X ^ s = X ^ (s - 1) := by
      rw [← Real.rpow_neg_one X, ← Real.rpow_add hXpos]; ring_nf
    have heq := congrArg (X⁻¹ * ·) hcomp
    rw [inv_mul_cancel_left₀ hXpos.ne'] at heq
    rw [← heq]
    calc X⁻¹ * (X ^ s * L ^ (s * (z - 1)) * ∫ u in (-P)..P, ‖G u‖ ^ s)
        = (X⁻¹ * X ^ s) * L ^ (s * (z - 1)) * ∫ u in (-P)..P, ‖G u‖ ^ s := by ring
      _ = X ^ (s - 1) * L ^ (s * (z - 1)) * ∫ u in (-P)..P, ‖G u‖ ^ s := by rw [hXpow]
  have hG_int : IntervalIntegrable (fun u : ℝ ↦ ‖G u‖ ^ s) volume (-P) P := by
    have hcont : Continuous (fun u : ℝ ↦ ‖majorArcModel z J₁ X q (u / X)‖ ^ s) :=
      (((continuous_majorArcModel z J₁ (by linarith) q).comp
        (continuous_id.div_const X)).norm).rpow_const fun _ ↦ Or.inr (by linarith)
    have hfac_ne : X ^ s * L ^ (s * (z - 1)) ≠ 0 := by positivity
    have hfun : (fun u : ℝ ↦ ‖G u‖ ^ s) =
        fun u ↦ (X ^ s * L ^ (s * (z - 1)))⁻¹ * ‖majorArcModel z J₁ X q (u / X)‖ ^ s := by
      ext u; rw [hnorm_scale u, inv_mul_cancel_left₀ hfac_ne]
    rw [hfun]
    exact (hcont.intervalIntegrable (-P) P).const_mul _
  have hK0_int : Integrable (fun u : ℝ ↦ ‖modelKernel u‖ ^ s) :=
    integrable_norm_modelKernel_rpow (by linarith)
  have hmain_int : IntervalIntegrable
      (fun u : ℝ ↦ ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s) volume (-P) P := by
    have hfun : (fun u : ℝ ↦ ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s) =
        fun u ↦ ‖majorArcCoeff z q 0‖ ^ s * ‖modelKernel u‖ ^ s := by
      ext u; rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [hfun]
    exact (hK0_int.const_mul _).intervalIntegrable
  let m₀ : ℝ → ℝ := fun u ↦ if u = 0 then 1 else min 1 (1 / |u|)
  let h : ℝ → ℝ := fun u ↦ if u = 0 then 1 / L else min (1 / L) (1 / (|u| * Real.sqrt L))
  have hm₀_nn : ∀ u : ℝ, 0 ≤ m₀ u := fun u ↦ by
    dsimp [m₀]; split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one (by positivity)
  have hh_nn : ∀ u : ℝ, 0 ≤ h u := fun u ↦ by
    dsimp [h]; split_ifs
    · positivity
    · exact le_min (by positivity) (by positivity)
  have hK0_le : ∀ u : ℝ, ‖modelKernel u‖ ≤ m₀ u := fun u ↦ by
    dsimp [m₀]; split_ifs with hu
    · subst hu; simp
    · exact le_min (norm_modelKernel_le_one u) (norm_modelKernel_le_inv hu)
  have h_le_m₀ : ∀ u : ℝ, h u ≤ m₀ u := fun u ↦ by
    dsimp [h, m₀]; split_ifs with hu
    · exact (div_le_one hLpos).mpr hL1.le
    · refine min_le_min ((div_le_one hLpos).mpr hL1.le) ?_
      have hrtL1 : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL1.le
      exact div_le_div_of_nonneg_left zero_le_one (abs_pos.mpr hu)
        (le_mul_of_one_le_right (abs_nonneg u) hrtL1)
  have h_invL_m₀ : ∀ u : ℝ, (1 / L) * m₀ u ≤ h u := fun u ↦ by
    dsimp [h, m₀]; split_ifs with hu
    · simp
    · refine le_min ?_ ?_
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _)
      · have hrt_le : Real.sqrt L ≤ L := by
          have := Real.sqrt_le_sqrt (show L ≤ L ^ 2 by nlinarith)
          rwa [Real.sqrt_sq hLpos.le] at this
        calc (1 / L) * min 1 (1 / |u|)
            ≤ (1 / L) * (1 / |u|) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = 1 / (|u| * L) := by ring
          _ ≤ 1 / (|u| * Real.sqrt L) :=
              div_le_div_of_nonneg_left zero_le_one
                (mul_pos (abs_pos.mpr hu) (Real.sqrt_pos.mpr hLpos))
                (mul_le_mul_of_nonneg_left hrt_le (abs_nonneg u))
  have hscaled_diff : ∀ j ∈ Finset.range J₁, ∀ u : ℝ, |u| ≤ P →
      ‖scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u‖ ≤ Ck j * h u := fun j hj u huP ↦ by
    have hX_ge := hXj_le j hj
    dsimp [h]; split_ifs with hu0
    · rw [mul_one_div]
      exact (hCk_bd2' j X hX_ge u).trans (div_le_div_of_nonneg_right (le_max_left _ _) hLpos.le)
    · exact (hCk_bd1' j X hX_ge u (abs_pos.mpr hu0) huP).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (le_min (by positivity) (by positivity)))
  have hΔ_bd : ∀ u : ℝ, |u| ≤ P →
      ‖G u - majorArcCoeff z q 0 * modelKernel u‖ ≤ CΔ * (q : ℝ) ^ (-1 + ε) * h u := fun u huP ↦ by
    have hsplit_G : G u - majorArcCoeff z q 0 * modelKernel u =
        majorArcCoeff z q 0 * (scaledKernel (z - 1) X u - modelKernel u) +
          ∑ j ∈ Finset.Ico 1 J₁,
            majorArcCoeff z q j * ((L ^ (-(j : ℝ)) : ℝ) : ℂ) *
              (modelKernel u + (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u)) := by
      dsimp only [G]
      rw [Finset.sum_range_eq_add_Ico _ hJ₁]
      simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, sub_zero]
      have hrest : ∑ j ∈ Finset.Ico 1 J₁,
          majorArcCoeff z q j * ((L ^ (-(j : ℝ)) : ℝ) : ℂ) * scaledKernel (z - 1 - (j : ℝ)) X u =
          ∑ j ∈ Finset.Ico 1 J₁,
            majorArcCoeff z q j * ((L ^ (-(j : ℝ)) : ℝ) : ℂ) *
              (modelKernel u + (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrest]; ring
    rw [hsplit_G]
    have ht0 : ‖majorArcCoeff z q 0 * (scaledKernel (z - 1) X u - modelKernel u)‖ ≤
        (Clam 0 * Ck 0) * (q : ℝ) ^ (-1 + ε) * h u := by
      rw [norm_mul]
      have h1 := hClam_bd 0 q hq1
      have h2 := hscaled_diff 0 (Finset.mem_range.mpr hJ₁) u huP
      simp only [Nat.cast_zero, sub_zero] at h2
      calc ‖majorArcCoeff z q 0‖ * ‖scaledKernel (z - 1) X u - modelKernel u‖
          ≤ (Clam 0 * (q : ℝ) ^ (-1 + ε)) * (Ck 0 * h u) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (Clam 0 * Ck 0) * (q : ℝ) ^ (-1 + ε) * h u := by ring
    have hrest_bd : ‖∑ j ∈ Finset.Ico 1 J₁,
          majorArcCoeff z q j * ((L ^ (-(j : ℝ)) : ℝ) : ℂ) *
            (modelKernel u + (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u))‖ ≤
        (∑ j ∈ Finset.Ico 1 J₁, Clam j * (1 + Ck j)) * (q : ℝ) ^ (-1 + ε) * h u := by
      calc _ ≤ ∑ j ∈ Finset.Ico 1 J₁,
            ‖majorArcCoeff z q j * ((L ^ (-(j : ℝ)) : ℝ) : ℂ) *
              (modelKernel u + (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico 1 J₁, (Clam j * (1 + Ck j)) * (q : ℝ) ^ (-1 + ε) * h u := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have hj_lt : j < J₁ := (Finset.mem_Ico.mp hj).2
            have hLpow_le : L ^ (-(j : ℝ)) ≤ 1 / L := by
              rw [one_div, ← Real.rpow_neg_one L]
              exact Real.rpow_le_rpow_of_exponent_le hL1.le (by
                have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
                linarith)
            have hLpow_le1 : L ^ (-(j : ℝ)) ≤ 1 := hLpow_le.trans ((div_le_one hLpos).mpr hL1.le)
            have hinner : L ^ (-(j : ℝ)) *
                ‖modelKernel u + (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u)‖ ≤
                (1 + Ck j) * h u := by
              have htri := norm_add_le (modelKernel u)
                (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u)
              have ha : L ^ (-(j : ℝ)) * ‖modelKernel u‖ ≤ h u :=
                (mul_le_mul hLpow_le (hK0_le u) (norm_nonneg _) (by positivity)).trans
                  (h_invL_m₀ u)
              have hb : L ^ (-(j : ℝ)) * ‖scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u‖ ≤
                  Ck j * h u :=
                (mul_le_mul hLpow_le1 (hscaled_diff j (Finset.mem_range.mpr hj_lt) u huP)
                  (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
              calc L ^ (-(j : ℝ)) *
                    ‖modelKernel u + (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u)‖
                  ≤ L ^ (-(j : ℝ)) * (‖modelKernel u‖ +
                      ‖scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u‖) :=
                    mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hLpos.le _)
                _ = L ^ (-(j : ℝ)) * ‖modelKernel u‖ +
                    L ^ (-(j : ℝ)) * ‖scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u‖ := by ring
                _ ≤ h u + Ck j * h u := add_le_add ha hb
                _ = (1 + Ck j) * h u := by ring
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _), mul_assoc]
            calc ‖majorArcCoeff z q j‖ * (L ^ (-(j : ℝ)) *
                  ‖modelKernel u + (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u)‖)
                ≤ (Clam j * (q : ℝ) ^ (-1 + ε)) * ((1 + Ck j) * h u) :=
                  mul_le_mul (hClam_bd j q hq1) hinner
                    (mul_nonneg (Real.rpow_nonneg hLpos.le _) (norm_nonneg _))
                    (mul_nonneg (hClam_pos j).le (Real.rpow_nonneg hqpos.le _))
              _ = (Clam j * (1 + Ck j)) * (q : ℝ) ^ (-1 + ε) * h u := by ring
        _ = (∑ j ∈ Finset.Ico 1 J₁, Clam j * (1 + Ck j)) * (q : ℝ) ^ (-1 + ε) * h u := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
    calc ‖majorArcCoeff z q 0 * (scaledKernel (z - 1) X u - modelKernel u) +
            ∑ j ∈ Finset.Ico 1 J₁,
              majorArcCoeff z q j * ((L ^ (-(j : ℝ)) : ℝ) : ℂ) *
                (modelKernel u + (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u))‖
        ≤ ‖majorArcCoeff z q 0 * (scaledKernel (z - 1) X u - modelKernel u)‖ +
            ‖∑ j ∈ Finset.Ico 1 J₁,
              majorArcCoeff z q j * ((L ^ (-(j : ℝ)) : ℝ) : ℂ) *
                (modelKernel u + (scaledKernel (z - 1 - (j : ℝ)) X u - modelKernel u))‖ :=
          norm_add_le _ _
      _ ≤ (Clam 0 * Ck 0) * (q : ℝ) ^ (-1 + ε) * h u +
            (∑ j ∈ Finset.Ico 1 J₁, Clam j * (1 + Ck j)) * (q : ℝ) ^ (-1 + ε) * h u :=
          add_le_add ht0 hrest_bd
      _ = CΔ * (q : ℝ) ^ (-1 + ε) * h u := by dsimp [CΔ]; ring
  have hdiff_pt : ∀ u : ℝ, |u| ≤ P →
      |‖G u‖ ^ s - ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s| ≤
        (Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ * (q : ℝ) ^ ((-1 + ε) * s)) *
          ((m₀ u) ^ (s - 1) * h u) := fun u huP ↦ by
    have h0 : ‖majorArcCoeff z q 0 * modelKernel u‖ ≤ C₀ * (q : ℝ) ^ (-1 + ε) * m₀ u := by
      rw [norm_mul]
      exact mul_le_mul (hClam_bd 0 q hq1) (hK0_le u) (norm_nonneg _)
        (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hqpos.le _))
    have hd : ‖G u - majorArcCoeff z q 0 * modelKernel u‖ ≤ CΔ * (q : ℝ) ^ (-1 + ε) * h u :=
      hΔ_bd u huP
    have hd_m : ‖G u - majorArcCoeff z q 0 * modelKernel u‖ ≤ CΔ * (q : ℝ) ^ (-1 + ε) * m₀ u :=
      hd.trans (mul_le_mul_of_nonneg_left (h_le_m₀ u) (by positivity))
    have h0p : ‖majorArcCoeff z q 0 * modelKernel u‖ ^ (s - 1) ≤
        C₀ ^ (s - 1) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) * (m₀ u) ^ (s - 1) := by
      calc _ ≤ (C₀ * (q : ℝ) ^ (-1 + ε) * m₀ u) ^ (s - 1) :=
            Real.rpow_le_rpow (norm_nonneg _) h0 (by linarith)
        _ = (C₀ * (q : ℝ) ^ (-1 + ε)) ^ (s - 1) * (m₀ u) ^ (s - 1) :=
            Real.mul_rpow (by positivity) (hm₀_nn u)
        _ = C₀ ^ (s - 1) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) * (m₀ u) ^ (s - 1) := by
            rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hqpos.le _), ← Real.rpow_mul hqpos.le]
    have hdp : ‖G u - majorArcCoeff z q 0 * modelKernel u‖ ^ (s - 1) ≤
        CΔ ^ (s - 1) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) * (m₀ u) ^ (s - 1) := by
      calc _ ≤ (CΔ * (q : ℝ) ^ (-1 + ε) * m₀ u) ^ (s - 1) :=
            Real.rpow_le_rpow (norm_nonneg _) hd_m (by linarith)
        _ = (CΔ * (q : ℝ) ^ (-1 + ε)) ^ (s - 1) * (m₀ u) ^ (s - 1) :=
            Real.mul_rpow (by positivity) (hm₀_nn u)
        _ = CΔ ^ (s - 1) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) * (m₀ u) ^ (s - 1) := by
            rw [Real.mul_rpow hCΔ_pos.le (Real.rpow_nonneg hqpos.le _), ← Real.rpow_mul hqpos.le]
    have hqmul : (q : ℝ) ^ ((-1 + ε) * (s - 1)) * (q : ℝ) ^ (-1 + ε) =
        (q : ℝ) ^ ((-1 + ε) * s) := by
      rw [← Real.rpow_add hqpos]; ring_nf
    calc |‖G u‖ ^ s - ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s|
        ≤ Cp * (‖majorArcCoeff z q 0 * modelKernel u‖ ^ (s - 1) +
            ‖G u - majorArcCoeff z q 0 * modelKernel u‖ ^ (s - 1)) *
            ‖G u - majorArcCoeff z q 0 * modelKernel u‖ := hCp _ _
      _ ≤ Cp * ((C₀ ^ (s - 1) + CΔ ^ (s - 1)) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) *
            (m₀ u) ^ (s - 1)) * (CΔ * (q : ℝ) ^ (-1 + ε) * h u) := by
          have hsum_p : ‖majorArcCoeff z q 0 * modelKernel u‖ ^ (s - 1) +
              ‖G u - majorArcCoeff z q 0 * modelKernel u‖ ^ (s - 1) ≤
              (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) *
                (m₀ u) ^ (s - 1) := by
            linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_p hCp_pos.le) hd (norm_nonneg _)
            (mul_nonneg hCp_pos.le (mul_nonneg (mul_nonneg (by positivity)
              (Real.rpow_nonneg hqpos.le _)) (Real.rpow_nonneg (hm₀_nn u) _)))
      _ = Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ *
            ((q : ℝ) ^ ((-1 + ε) * (s - 1)) * (q : ℝ) ^ (-1 + ε)) * ((m₀ u) ^ (s - 1) * h u) := by
          ring
      _ = (Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ * (q : ℝ) ^ ((-1 + ε) * s)) *
            ((m₀ u) ^ (s - 1) * h u) := by rw [hqmul]
  obtain ⟨hw_int, hw_le⟩ := integral_model_diff_weight_le hs hL1.le hPpos.le
  have hpart1 : |(∫ u in (-P)..P, ‖G u‖ ^ s) -
      ∫ u in (-P)..P, ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s| ≤
      (Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ * W) * ((q : ℝ) ^ ((-1 + ε) * s) / L) := by
    rw [← intervalIntegral.integral_sub hG_int hmain_int]
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := -P) (b := P)
      (f := fun u ↦ ‖G u‖ ^ s - ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s) (by linarith)
    have hmono := intervalIntegral.integral_mono_on (a := -P) (b := P) (by linarith)
      (hG_int.sub hmain_int).abs (hw_int.intervalIntegrable.const_mul _)
      fun u hu ↦ hdiff_pt u (abs_le.mpr hu)
    rw [intervalIntegral.integral_const_mul] at hmono
    calc |∫ u in (-P)..P, (‖G u‖ ^ s - ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s)|
        ≤ (Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ * (q : ℝ) ^ ((-1 + ε) * s)) *
            ∫ u in (-P)..P, (m₀ u) ^ (s - 1) * h u := habs.trans hmono
      _ ≤ (Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ * (q : ℝ) ^ ((-1 + ε) * s)) * (W / L) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ = (Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ * W) * ((q : ℝ) ^ ((-1 + ε) * s) / L) := by
          ring
  have hpart2 : |(∫ u in (-P)..P, ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s) -
      ‖majorArcCoeff z q 0‖ ^ s * kernelMomentConst s| ≤
      (C₀ ^ s * Ct) * ((q : ℝ) ^ ((-1 + ε) * s) / L) := by
    have hfac : ∫ u in (-P)..P, ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s =
        ‖majorArcCoeff z q 0‖ ^ s * ∫ u in (-P)..P, ‖modelKernel u‖ ^ s := by
      have hfun : (fun u : ℝ ↦ ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s) =
          fun u ↦ ‖majorArcCoeff z q 0‖ ^ s * ‖modelKernel u‖ ^ s := by
        ext u; rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      rw [hfun, intervalIntegral.integral_const_mul]
    have htail_eq : kernelMomentConst s - ∫ u in (-P)..P, ‖modelKernel u‖ ^ s =
        ∫ u in {u : ℝ | P < |u|}, ‖modelKernel u‖ ^ s := by
      rw [← integral_norm_modelKernel_rpow (by linarith),
        intervalIntegral.integral_of_le (by linarith : -P ≤ P)]
      have hdisj : Disjoint (Set.Ioc (-P) P) {u : ℝ | P < |u|} :=
        Set.disjoint_left.mpr fun u h1 h2 ↦ by
          have : |u| ≤ P := abs_le.mpr ⟨h1.1.le, h1.2⟩
          exact not_lt_of_ge this h2
      have hmeas_tail : MeasurableSet {u : ℝ | P < |u|} :=
        isOpen_lt continuous_const continuous_abs |>.measurableSet
      have hae : (Set.Ioc (-P) P ∪ {u : ℝ | P < |u|} : Set ℝ) =ᵐ[volume] Set.univ := by
        have hcompl : (Set.Ioc (-P) P ∪ {u : ℝ | P < |u|}) = ({-P} : Set ℝ)ᶜ := by
          ext u
          simp only [Set.mem_union, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_compl_iff,
            Set.mem_singleton_iff, lt_abs]
          constructor
          · rintro (⟨h1, _⟩ | (h1 | h1)) <;> linarith
          · intro hne
            rcases lt_trichotomy u (-P) with hlt | rfl | hgt
            · exact Or.inr (Or.inr (by linarith))
            · exact absurd rfl hne
            · rcases le_or_gt u P with hle | hgt2
              · exact Or.inl ⟨hgt, hle⟩
              · exact Or.inr (Or.inl hgt2)
        rw [hcompl]
        exact ae_eq_univ.mpr (compl_mem_ae_iff.mpr (measure_singleton (-P)))
      have hfull := setIntegral_union hdisj hmeas_tail hK0_int.integrableOn hK0_int.integrableOn
      rw [setIntegral_congr_set hae, setIntegral_univ] at hfull
      linarith
    have hPtail : P ^ (1 - s) ≤ 1 / L := by
      dsimp [P]
      rw [← Real.rpow_mul hLpos.le, one_div, ← Real.rpow_neg_one L]
      refine Real.rpow_le_rpow_of_exponent_le hL1.le ?_
      have h1 : 2 / (s - 2) * (s - 1) ≥ 2 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ s - 1)]
    have hlam0 : ‖majorArcCoeff z q 0‖ ^ s ≤ C₀ ^ s * (q : ℝ) ^ ((-1 + ε) * s) := by
      calc ‖majorArcCoeff z q 0‖ ^ s ≤ (C₀ * (q : ℝ) ^ (-1 + ε)) ^ s :=
            Real.rpow_le_rpow (norm_nonneg _) (hClam_bd 0 q hq1) (by linarith)
        _ = C₀ ^ s * (q : ℝ) ^ ((-1 + ε) * s) := by
            rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hqpos.le _), ← Real.rpow_mul hqpos.le]
    have hdiff_tail : |(∫ u in (-P)..P, ‖modelKernel u‖ ^ s) - kernelMomentConst s| ≤ Ct / L := by
      rw [abs_sub_comm, htail_eq, abs_of_nonneg (setIntegral_nonneg
        (isOpen_lt continuous_const continuous_abs).measurableSet
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) s)]
      calc ∫ u in {u : ℝ | P < |u|}, ‖modelKernel u‖ ^ s ≤ Ct * P ^ (1 - s) := hCt P hP1
        _ ≤ Ct * (1 / L) := mul_le_mul_of_nonneg_left hPtail hCt_pos.le
        _ = Ct / L := by ring
    rw [hfac, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]
    calc ‖majorArcCoeff z q 0‖ ^ s * |(∫ u in (-P)..P, ‖modelKernel u‖ ^ s) - kernelMomentConst s|
        ≤ (C₀ ^ s * (q : ℝ) ^ ((-1 + ε) * s)) * (Ct / L) :=
          mul_le_mul hlam0 hdiff_tail (abs_nonneg _) (by positivity)
      _ = (C₀ ^ s * Ct) * ((q : ℝ) ^ ((-1 + ε) * s) / L) := by ring
  have hinner : |(∫ u in (-P)..P, ‖G u‖ ^ s) - ‖majorArcCoeff z q 0‖ ^ s * kernelMomentConst s| ≤
      M * ((q : ℝ) ^ ((-1 + ε) * s) / L) := by
    calc _ = |((∫ u in (-P)..P, ‖G u‖ ^ s) -
            ∫ u in (-P)..P, ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s) +
          ((∫ u in (-P)..P, ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s) -
            ‖majorArcCoeff z q 0‖ ^ s * kernelMomentConst s)| := by ring_nf
      _ ≤ |(∫ u in (-P)..P, ‖G u‖ ^ s) -
            ∫ u in (-P)..P, ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s| +
          |(∫ u in (-P)..P, ‖majorArcCoeff z q 0 * modelKernel u‖ ^ s) -
            ‖majorArcCoeff z q 0‖ ^ s * kernelMomentConst s| := abs_add_le _ _
      _ ≤ (Cp * (C₀ ^ (s - 1) + CΔ ^ (s - 1)) * CΔ * W) * ((q : ℝ) ^ ((-1 + ε) * s) / L) +
          (C₀ ^ s * Ct) * ((q : ℝ) ^ ((-1 + ε) * s) / L) := add_le_add hpart1 hpart2
      _ = M * ((q : ℝ) ^ ((-1 + ε) * s) / L) := by dsimp [M]; ring
  rw [hsub_int, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ X ^ (s - 1) * L ^ (s * (z - 1)))]
  calc X ^ (s - 1) * L ^ (s * (z - 1)) *
        |(∫ u in (-P)..P, ‖G u‖ ^ s) - ‖majorArcCoeff z q 0‖ ^ s * kernelMomentConst s|
      ≤ X ^ (s - 1) * L ^ (s * (z - 1)) * (M * ((q : ℝ) ^ ((-1 + ε) * s) / L)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = M * X ^ (s - 1) * L ^ (s * (z - 1)) * ((q : ℝ) ^ ((-1 + ε) * s) / L) := by ring

end Papers.arxiv_2608_07198
