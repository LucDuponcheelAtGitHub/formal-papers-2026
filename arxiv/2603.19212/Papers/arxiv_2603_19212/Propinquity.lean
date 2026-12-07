module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Properties of Divisor Propinquity `L(a)` and Cauchy–Schwarz Bound

Proves Lemma 4.1 (Ford 2008, Lemma 3.1) and Lemma 3.2 (Ford 2006, Lemma 2.2) for the divisor
propinquity measure `L(a) = meas(⋃_{d ∣ a} (log d - log 2, log d])` and close divisor pair count
`W(a)`.

## Main declarations

- `Papers.arxiv_2603_19212.divisorPropinquity_le_min`
- `Papers.arxiv_2603_19212.divisorPropinquity_mul_le`
- `Papers.arxiv_2603_19212.divisorPropinquity_prod_primes_le`
- `Papers.arxiv_2603_19212.divisorPropinquity_prod_primes_le_printed`
- `Papers.arxiv_2603_19212.log_two_mul_sq_tau_le_divisorPropinquity_mul_closeDivisorPairs`
- `Papers.arxiv_2603_19212.cauchy_schwarz_divisorPropinquity_mul`
- `Papers.arxiv_2603_19212.cauchy_schwarz_divisorPropinquity`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- `\label{lemma L properties}`: `divisorPropinquity_le_min`, `divisorPropinquity_mul_le`,
  `divisorPropinquity_prod_primes_le`, `divisorPropinquity_prod_primes_le_printed`
- `\label{cauchy schwarz L}`: `cauchy_schwarz_divisorPropinquity_mul`,
  `cauchy_schwarz_divisorPropinquity`

## Formalization Notes

None. (Lemma 4.1(iii) is proved in its intended sharp form with `p_1 ... p_j`, from which the
printed weaker form with `p_1 ... p_k` follows immediately.)
-/

@[expose] public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Set Finset
open scoped ENNReal

/-- `divisorIntervals a` is measurable for every `a : ℕ`. -/
lemma measurableSet_divisorIntervals (a : ℕ) : MeasurableSet (divisorIntervals a) := by
  refine MeasurableSet.biUnion (Set.to_countable _) fun d _ ↦ measurableSet_Ioc

/-- `divisorIntervals a` has finite Lebesgue measure for every `a : ℕ`. -/
lemma volume_divisorIntervals_lt_top (a : ℕ) : volume (divisorIntervals a) < ⊤ := by
  calc volume (divisorIntervals a)
      ≤ ∑ d ∈ a.divisors, volume (Set.Ioc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ))) :=
        measure_biUnion_finset_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun d _ ↦ by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top

/-- `0 ≤ divisorPropinquity a` for all `a`. -/
lemma divisorPropinquity_nonneg (a : ℕ) : 0 ≤ divisorPropinquity a :=
  ENNReal.toReal_nonneg

/-- `divisorPropinquity 1 = log 2`. -/
@[simp]
lemma divisorPropinquity_one : divisorPropinquity 1 = Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [divisorPropinquity_def, divisorIntervals_def]
  simp [Real.volume_Ioc, ENNReal.toReal_ofReal hlog2]

/-- `divisorPropinquity 0 = 0`. -/
@[simp]
lemma divisorPropinquity_zero : divisorPropinquity 0 = 0 := by
  rw [divisorPropinquity_def, divisorIntervals_def]
  simp

/-- **Lemma 4.1(i) (Ford 2008, Lemma 3.1(i))**:
for every positive integer `a`, `L(a) ≤ min (log 2 · τ(a)) (log 2 + log a)`. -/
theorem divisorPropinquity_le_min {a : ℕ} (ha : 1 ≤ a) :
    divisorPropinquity a ≤ min (Real.log 2 * (a.divisors.card : ℝ)) (Real.log 2 + Real.log a) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine le_min ?_ ?_
  · have hmeas : volume (divisorIntervals a) ≤
        ∑ d ∈ a.divisors, ENNReal.ofReal (Real.log 2) := by
      calc volume (divisorIntervals a)
          ≤ ∑ d ∈ a.divisors,
              volume (Set.Ioc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ))) :=
            measure_biUnion_finset_le _ _
        _ = ∑ d ∈ a.divisors, ENNReal.ofReal (Real.log 2) := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Real.volume_Ioc]; ring_nf
    calc divisorPropinquity a
        ≤ (∑ d ∈ a.divisors, ENNReal.ofReal (Real.log 2)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne hmeas
      _ = Real.log 2 * (a.divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
            ENNReal.toReal_ofReal hlog2, mul_comm]
  · have hsub : divisorIntervals a ⊆ Set.Ioc (-Real.log 2) (Real.log (a : ℝ)) := by
      intro t ht
      rw [divisorIntervals_def] at ht
      simp only [Set.mem_iUnion, Set.mem_Ioc] at ht
      rcases ht with ⟨d, hd, hlo, hhi⟩
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have hda : (d : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
      have hd_log_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
      have hd_log_le : Real.log (d : ℝ) ≤ Real.log (a : ℝ) :=
        Real.log_le_log (by linarith) hda
      exact ⟨by linarith, le_trans hhi hd_log_le⟩
    have hnn : 0 ≤ Real.log (a : ℝ) - (-Real.log 2) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have := Real.log_nonneg ha1
      linarith
    calc divisorPropinquity a
        ≤ (volume (Set.Ioc (-Real.log 2) (Real.log (a : ℝ)))).toReal :=
          ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
            (measure_mono hsub)
      _ = Real.log 2 + Real.log (a : ℝ) := by
          rw [Real.volume_Ioc, ENNReal.toReal_ofReal hnn]; ring

/-- **Lemma 4.1(ii) (Ford 2008, Lemma 3.1(ii))**:
if `a` and `b` are coprime, then `L(ab) ≤ τ(b) · L(a)`. -/
theorem divisorPropinquity_mul_le {a b : ℕ} (hcop : a.Coprime b) :
    divisorPropinquity (a * b) ≤ (b.divisors.card : ℝ) * divisorPropinquity a := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : divisorIntervals (a * b) ⊆
      ⋃ e ∈ b.divisors, (fun t ↦ t + Real.log (e : ℝ)) '' divisorIntervals a := by
    intro t ht
    rw [divisorIntervals_def] at ht
    simp only [Set.mem_iUnion, Set.mem_Ioc] at ht
    rcases ht with ⟨d, hd, hlo, hhi⟩
    have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    let da := Nat.gcd d a
    let db := Nat.gcd d b
    have hda_dvd : da ∣ a := Nat.gcd_dvd_right d a
    have hdb_dvd : db ∣ b := Nat.gcd_dvd_right d b
    have hda : da ∈ a.divisors := Nat.mem_divisors.mpr ⟨hda_dvd, ha⟩
    have hdb : db ∈ b.divisors := Nat.mem_divisors.mpr ⟨hdb_dvd, hb⟩
    have hd_eq : d = da * db := by
      have hcop_d : da.Coprime db := hcop.coprime_dvd_left hda_dvd |>.coprime_dvd_right hdb_dvd
      have h1 : da * db ∣ d :=
        hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      have h2 : d ∣ da * db := by
        have hda' : d ∣ da * b := by
          have : d ∣ d * b := dvd_mul_right d b
          have hmul : d ∣ a * b := hd_dvd
          have := Nat.dvd_gcd this hmul
          rwa [Nat.gcd_mul_right] at this
        have hdb' : d ∣ da * db := by
          have : d ∣ da * d := dvd_mul_left d da
          have := Nat.dvd_gcd this hda'
          rwa [Nat.gcd_mul_left] at this
        exact hdb'
      exact Nat.dvd_antisymm h2 h1
    have hda_pos : (0 : ℝ) < (da : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hda
    have hdb_pos : (0 : ℝ) < (db : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hdb
    refine Set.mem_iUnion₂.mpr ⟨db, hdb, t - Real.log (db : ℝ), ?_, by ring⟩
    refine Set.mem_iUnion₂.mpr ⟨da, hda, ?_⟩
    have hlog : Real.log (d : ℝ) = Real.log (da : ℝ) + Real.log (db : ℝ) := by
      rw [hd_eq, Nat.cast_mul, Real.log_mul hda_pos.ne' hdb_pos.ne']
    rw [hlog] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hmeas : volume (divisorIntervals (a * b)) ≤
      ∑ e ∈ b.divisors, volume (divisorIntervals a) := by
    calc volume (divisorIntervals (a * b))
        ≤ ∑ e ∈ b.divisors,
            volume ((fun t ↦ t + Real.log (e : ℝ)) '' divisorIntervals a) :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ e ∈ b.divisors, volume (divisorIntervals a) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp [Set.image_add_right]
  have hfin : ∑ e ∈ b.divisors, volume (divisorIntervals a) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun _ _ ↦ volume_divisorIntervals_lt_top a
  calc divisorPropinquity (a * b)
      ≤ (∑ e ∈ b.divisors, volume (divisorIntervals a)).toReal :=
        ENNReal.toReal_mono hfin.ne hmeas
    _ = (b.divisors.card : ℝ) * divisorPropinquity a := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
        rfl

/-- **Lemma 4.1(iii) (Ford 2008, Lemma 3.1(iii), sharp form)**:
for strictly increasing primes `p_0 < ... < p_{k-1}` and any `0 ≤ j ≤ k`,
`L(∏_{i < k} p_i) ≤ 2^{k - j} (log(∏_{i < j} p_i) + log 2)`. -/
theorem divisorPropinquity_prod_primes_le {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) {j : ℕ} (hj : j ≤ k) :
    divisorPropinquity (∏ i : Fin k, p i) ≤
      (2 : ℝ) ^ (k - j) * (Real.log ((∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j),
        p i : ℕ) : ℝ) + Real.log 2) := by
  let S₁ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.1 < j)
  let S₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ ¬ i.1 < j)
  let a : ℕ := ∏ i ∈ S₁, p i
  let b : ℕ := ∏ i ∈ S₂, p i
  have hprod : ∏ i : Fin k, p i = a * b := by
    simpa [a, b, S₁, S₂] using
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k ↦ i.1 < j) p).symm
  have hcop : a.Coprime b := by
    refine Nat.coprime_prod_left_iff.mpr fun i₁ hi₁ ↦
      Nat.coprime_prod_right_iff.mpr fun i₂ hi₂ ↦ ?_
    have hlt : i₁.1 < j := (Finset.mem_filter.mp hi₁).2
    have hge : ¬ i₂.1 < j := (Finset.mem_filter.mp hi₂).2
    have hne : p i₁ ≠ p i₂ := (hmono (show i₁ < i₂ by exact Fin.lt_def.mpr (by omega))).ne
    exact (Nat.coprime_primes (hp i₁) (hp i₂)).mpr hne
  have ha_pos : 1 ≤ a := by
    have : 0 < a := Finset.prod_pos fun i _ ↦ (hp i).pos
    omega
  have hcard_S₂ : S₂.card = k - j := by
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : S₁ ∪ S₂ = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hsum : S₁.card + S₂.card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    have hS₁ : S₁.card = j := by
      have heq : S₁ = (Finset.range j).attach.image
          (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hj⟩) := by
        ext i
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, by rintro ⟨m, hm, rfl⟩; exact hm⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
    omega
  have hdiv_b : b.divisors.card = 2 ^ (k - j) := by
    rw [← hcard_S₂]
    have hcard_prod : ∀ T : Finset (Fin k), (∏ i ∈ T, p i).divisors.card = 2 ^ T.card := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert i₀ T hi₀ ih =>
        rw [Finset.prod_insert hi₀, Finset.card_insert_of_notMem hi₀, pow_succ']
        have hcop_i : (p i₀).Coprime (∏ i ∈ T, p i) :=
          Nat.coprime_prod_right_iff.mpr fun i hi ↦
            (Nat.coprime_primes (hp i₀) (hp i)).mpr
              (fun h ↦ hi₀ (hmono.injective h ▸ hi))
        rw [Nat.Coprime.card_divisors_mul hcop_i, (hp i₀).divisors,
          Finset.card_pair (hp i₀).one_lt.ne, ih]
    exact hcard_prod S₂
  calc divisorPropinquity (∏ i : Fin k, p i)
      = divisorPropinquity (a * b) := by rw [hprod]
    _ ≤ (b.divisors.card : ℝ) * divisorPropinquity a := divisorPropinquity_mul_le hcop
    _ = (2 : ℝ) ^ (k - j) * divisorPropinquity a := by rw [hdiv_b]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ (k - j) * (Real.log (a : ℝ) + Real.log 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hmin := (divisorPropinquity_le_min ha_pos).trans (min_le_right _ _)
        linarith

/-- Printed weaker corollary of Lemma 4.1(iii) with `∏_{i < k} p_i` inside the logarithm. -/
theorem divisorPropinquity_prod_primes_le_printed {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) {j : ℕ} (hj : j ≤ k) :
    divisorPropinquity (∏ i : Fin k, p i) ≤
      (2 : ℝ) ^ (k - j) * (Real.log ((∏ i : Fin k, p i : ℕ) : ℝ) + Real.log 2) := by
  have h1 := divisorPropinquity_prod_primes_le hp hmono hj
  have ha_pos : (0 : ℝ) <
      ((∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j), p i : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ ↦ (hp i).pos
  have hdvd :
      (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j), p i) ∣ (∏ i : Fin k, p i) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hle : ((∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j), p i : ℕ) : ℝ) ≤
      ((∏ i : Fin k, p i : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ (hp i).pos) hdvd
  have hlog : Real.log ((∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j), p i : ℕ) : ℝ) +
      Real.log 2 ≤ Real.log ((∏ i : Fin k, p i : ℕ) : ℝ) + Real.log 2 :=
    add_le_add_left (Real.log_le_log ha_pos hle) _
  exact h1.trans (mul_le_mul_of_nonneg_left hlog (by positivity))

private lemma integral_indicator_Ioc_log (d : ℕ) :
    ∫ t : ℝ,
      (Set.Ioc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ))).indicator (fun _ ↦ (1 : ℝ)) t =
      Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal hlog2]

private lemma integrable_indicator_Ioc_log (d : ℕ) :
    Integrable
      ((Set.Ioc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ))).indicator (fun _ ↦ (1 : ℝ)))
      volume :=
  (integrableOn_const (by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Ioc

private lemma integrable_indicator_Ioc_log_inter (d₁ d₂ : ℕ) :
    Integrable
      (fun t : ℝ ↦
        (Set.Ioc (Real.log (d₁ : ℝ) - Real.log 2) (Real.log (d₁ : ℝ))).indicator
          (fun _ ↦ (1 : ℝ)) t *
        (Set.Ioc (Real.log (d₂ : ℝ) - Real.log 2) (Real.log (d₂ : ℝ))).indicator
          (fun _ ↦ (1 : ℝ)) t)
      volume := by
  let I₁ := Set.Ioc (Real.log (d₁ : ℝ) - Real.log 2) (Real.log (d₁ : ℝ))
  let I₂ := Set.Ioc (Real.log (d₂ : ℝ) - Real.log 2) (Real.log (d₂ : ℝ))
  have hprod : (fun t ↦ I₁.indicator (fun _ ↦ (1 : ℝ)) t * I₂.indicator (fun _ ↦ (1 : ℝ)) t) =
      (I₁ ∩ I₂).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t; by_cases h1 : t ∈ I₁ <;> by_cases h2 : t ∈ I₂ <;> simp [h1, h2]
  rw [hprod]
  exact (integrableOn_const ((measure_mono Set.inter_subset_left).trans_lt (by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne).integrable_indicator
    (measurableSet_Ioc.inter measurableSet_Ioc)

private lemma integral_indicator_Ioc_log_mul_le (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    ∫ t : ℝ,
      (Set.Ioc (Real.log (d₁ : ℝ) - Real.log 2) (Real.log (d₁ : ℝ))).indicator
        (fun _ ↦ (1 : ℝ)) t *
      (Set.Ioc (Real.log (d₂ : ℝ) - Real.log 2) (Real.log (d₂ : ℝ))).indicator
        (fun _ ↦ (1 : ℝ)) t ≤
      if |Real.log ((d₁ : ℝ) / (d₂ : ℝ))| ≤ Real.log 2 then Real.log 2 else 0 := by
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd₂
  have hlog_div : Real.log ((d₁ : ℝ) / (d₂ : ℝ)) = Real.log (d₁ : ℝ) - Real.log (d₂ : ℝ) :=
    Real.log_div hd₁_pos.ne' hd₂_pos.ne'
  let I₁ := Set.Ioc (Real.log (d₁ : ℝ) - Real.log 2) (Real.log (d₁ : ℝ))
  let I₂ := Set.Ioc (Real.log (d₂ : ℝ) - Real.log 2) (Real.log (d₂ : ℝ))
  have hmul : ∀ t : ℝ, I₁.indicator (fun _ ↦ (1 : ℝ)) t * I₂.indicator (fun _ ↦ (1 : ℝ)) t =
      (I₁ ∩ I₂).indicator (fun _ ↦ (1 : ℝ)) t := fun t ↦ by
    by_cases h1 : t ∈ I₁ <;> by_cases h2 : t ∈ I₂ <;> simp [h1, h2]
  change ∫ t : ℝ, I₁.indicator (fun _ ↦ (1 : ℝ)) t * I₂.indicator (fun _ ↦ (1 : ℝ)) t ≤ _
  simp_rw [hmul]
  split_ifs with hclose
  · have hsub : I₁ ∩ I₂ ⊆ I₁ := Set.inter_subset_left
    have hint1 : Integrable (I₁.indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
      integrable_indicator_Ioc_log d₁
    have hint12 : Integrable ((I₁ ∩ I₂).indicator fun _ : ℝ ↦ (1 : ℝ)) volume := by
      have heq : (I₁ ∩ I₂).indicator (fun _ : ℝ ↦ (1 : ℝ)) =
          fun t ↦ (Set.Ioc (Real.log (d₁ : ℝ) - Real.log 2) (Real.log (d₁ : ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) t *
          (Set.Ioc (Real.log (d₂ : ℝ) - Real.log 2) (Real.log (d₂ : ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) t := funext fun t ↦ (hmul t).symm
      rw [heq]; exact integrable_indicator_Ioc_log_inter d₁ d₂
    calc ∫ t : ℝ, (I₁ ∩ I₂).indicator (fun _ ↦ (1 : ℝ)) t
        ≤ ∫ t : ℝ, I₁.indicator (fun _ ↦ (1 : ℝ)) t :=
          integral_mono hint12 hint1 fun t ↦
            Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) t
      _ = Real.log 2 := integral_indicator_Ioc_log d₁
  · have hempty : I₁ ∩ I₂ = ∅ := by
      ext t
      simp only [I₁, I₂, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      apply hclose
      rw [hlog_div, abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [hempty]
    simp

/-- Pointwise Cauchy–Schwarz lower bound for `L(a)`: `log 2 · τ(a)^2 ≤ L(a) · W(a)`. -/
theorem log_two_mul_sq_tau_le_divisorPropinquity_mul_closeDivisorPairs (a : ℕ) :
    Real.log 2 * (a.divisors.card : ℝ) ^ 2 ≤
      divisorPropinquity a * (closeDivisorPairs a : ℝ) := by
  by_cases ha : a = 0
  · subst ha; simp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let I : ℕ → Set ℝ := fun d ↦ Set.Ioc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ))
  let f : ℝ → ℝ := fun t ↦ ∑ d ∈ a.divisors, (I d).indicator (fun _ ↦ (1 : ℝ)) t
  have hint_f : Integrable f volume :=
    integrable_finsetSum _ fun d _ ↦ integrable_indicator_Ioc_log d
  have hfsq_eq : (fun t ↦ f t ^ 2) =
      fun t ↦ ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ a.divisors,
        (I d₁).indicator (fun _ ↦ (1 : ℝ)) t * (I d₂).indicator (fun _ ↦ (1 : ℝ)) t := by
    ext t
    simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hint_f_sq : Integrable (fun t ↦ f t ^ 2) volume := by
    rw [hfsq_eq]
    exact integrable_finsetSum _ fun d₁ _ ↦
      integrable_finsetSum _ fun d₂ _ ↦ integrable_indicator_Ioc_log_inter d₁ d₂
  have hf_int : ∫ t, f t = Real.log 2 * (a.divisors.card : ℝ) := by
    rw [integral_finsetSum _ fun d _ ↦ integrable_indicator_Ioc_log d]
    simp_rw [integral_indicator_Ioc_log, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hf_supp : ∀ t, f t = (divisorIntervals a).indicator f t := by
    intro t
    by_cases ht : t ∈ divisorIntervals a
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have htd : t ∉ I d := fun h ↦ ht (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩)
      simp [htd]
  have hcs : (∫ t, f t) ^ 2 ≤ divisorPropinquity a * ∫ t, f t ^ 2 := by
    have hvol_fin : volume (divisorIntervals a) ≠ ⊤ := (volume_divisorIntervals_lt_top a).ne
    have h1 : ∫ t, f t = ∫ t in divisorIntervals a, f t := by
      rw [← integral_indicator (measurableSet_divisorIntervals a)]
      exact integral_congr_ae (Filter.Eventually.of_forall hf_supp)
    have h3 : ∫ t in divisorIntervals a, f t ^ 2 ≤ ∫ t, f t ^ 2 :=
      setIntegral_le_integral hint_f_sq (Filter.Eventually.of_forall fun t ↦ sq_nonneg (f t))
    have hquad : ∀ c : ℝ,
        0 ≤ c ^ 2 * divisorPropinquity a - 2 * c * (∫ t, f t) +
          ∫ t in divisorIntervals a, f t ^ 2 := by
      intro c
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (divisorIntervals a) volume :=
        integrableOn_const hvol_fin
      have hlin_int : IntegrableOn (fun t : ℝ ↦ 2 * c * f t) (divisorIntervals a) volume :=
        hint_f.integrableOn.const_mul (2 * c)
      have hsq_int : IntegrableOn (fun t : ℝ ↦ f t ^ 2) (divisorIntervals a) volume :=
        hint_f_sq.integrableOn
      have hnn : 0 ≤ ∫ t in divisorIntervals a, (c - f t) ^ 2 :=
        setIntegral_nonneg (measurableSet_divisorIntervals a) fun t _ ↦ sq_nonneg _
      have hexp : (fun t : ℝ ↦ (c - f t) ^ 2) = fun t ↦ (c ^ 2 - 2 * c * f t) + f t ^ 2 := by
        ext t; ring
      have hadd := integral_add (hconst_int.sub hlin_int) hsq_int
      have hsub := integral_sub hconst_int hlin_int
      have hmul : ∫ t in divisorIntervals a, 2 * c * f t = 2 * c * ∫ t in divisorIntervals a, f t :=
        integral_const_mul (2 * c) f
      have hc2 : ∫ _ in divisorIntervals a, c ^ 2 = divisorPropinquity a * c ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, ← divisorPropinquity_def]
      have heq1 : ∫ t in divisorIntervals a, (c - f t) ^ 2 =
          (∫ t in divisorIntervals a, (c ^ 2 - 2 * c * f t)) +
            ∫ t in divisorIntervals a, f t ^ 2 := by
        rw [hexp]; exact hadd
      have heq2 : ∫ t in divisorIntervals a, (c ^ 2 - 2 * c * f t) =
          (∫ _ in divisorIntervals a, c ^ 2) - ∫ t in divisorIntervals a, 2 * c * f t := hsub
      rw [heq1, heq2, hmul, hc2, ← h1] at hnn
      linarith
    have hL_pos : 0 < divisorPropinquity a := by
      have h1d : 1 ∈ a.divisors := Nat.one_mem_divisors.mpr ha
      have hsub1 : Set.Ioc (Real.log ((1 : ℕ) : ℝ) - Real.log 2) (Real.log ((1 : ℕ) : ℝ)) ⊆
          divisorIntervals a := fun t ht ↦ Set.mem_iUnion₂.mpr ⟨1, h1d, ht⟩
      have hvol1 : ENNReal.ofReal (Real.log 2) ≤ volume (divisorIntervals a) := by
        have h : volume (Set.Ioc (Real.log ((1 : ℕ) : ℝ) - Real.log 2) (Real.log ((1 : ℕ) : ℝ))) ≤
            volume (divisorIntervals a) := measure_mono hsub1
        simpa [Real.volume_Ioc] using h
      have htoReal := ENNReal.toReal_mono hvol_fin hvol1
      rw [ENNReal.toReal_ofReal hlog2.le, ← divisorPropinquity_def] at htoReal
      linarith
    have hq := hquad ((∫ t, f t) / divisorPropinquity a)
    have hsimp :
        ((∫ t, f t) / divisorPropinquity a) ^ 2 * divisorPropinquity a -
          2 * ((∫ t, f t) / divisorPropinquity a) * (∫ t, f t) =
          -((∫ t, f t) ^ 2 / divisorPropinquity a) := by
      field_simp [hL_pos.ne']; ring
    rw [hsimp] at hq
    have hdiv : (∫ t, f t) ^ 2 / divisorPropinquity a ≤ ∫ t, f t ^ 2 := by linarith
    exact ((div_le_iff₀ hL_pos).mp hdiv).trans_eq (mul_comm _ _)
  have hfsq_le : ∫ t, f t ^ 2 ≤ Real.log 2 * (closeDivisorPairs a : ℝ) := by
    rw [hfsq_eq, integral_finsetSum _ fun d₁ _ ↦
      integrable_finsetSum _ fun d₂ _ ↦ integrable_indicator_Ioc_log_inter d₁ d₂]
    calc ∑ d₁ ∈ a.divisors, ∫ t, ∑ d₂ ∈ a.divisors,
            (I d₁).indicator (fun _ ↦ (1 : ℝ)) t * (I d₂).indicator (fun _ ↦ (1 : ℝ)) t
        = ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ a.divisors,
            ∫ t, (I d₁).indicator (fun _ ↦ (1 : ℝ)) t * (I d₂).indicator (fun _ ↦ (1 : ℝ)) t := by
          refine Finset.sum_congr rfl fun d₁ _ ↦
            integral_finsetSum _ fun d₂ _ ↦ integrable_indicator_Ioc_log_inter d₁ d₂
      _ ≤ ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ a.divisors,
            if |Real.log ((d₁ : ℝ) / (d₂ : ℝ))| ≤ Real.log 2 then Real.log 2 else 0 := by
          refine Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ ?_
          exact integral_indicator_Ioc_log_mul_le d₁ d₂
            (Nat.pos_of_mem_divisors hd₁) (Nat.pos_of_mem_divisors hd₂)
      _ = Real.log 2 * (closeDivisorPairs a : ℝ) := by
          classical
          rw [← Finset.sum_product']
          have hcard :
              ((a.divisors ×ˢ a.divisors).filter
                fun p : ℕ × ℕ ↦ |Real.log ((p.1 : ℝ) / (p.2 : ℝ))| ≤ Real.log 2).card =
                closeDivisorPairs a := by
            rw [closeDivisorPairs_def, ← Set.ncard_coe_finset]
            congr 1; ext p; simp [and_assoc]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
  have hstep : (Real.log 2 * (a.divisors.card : ℝ)) ^ 2 ≤
      divisorPropinquity a * (Real.log 2 * (closeDivisorPairs a : ℝ)) := by
    rw [← hf_int]
    exact hcs.trans (mul_le_mul_of_nonneg_left hfsq_le (divisorPropinquity_nonneg a))
  have hstep2 : Real.log 2 * (Real.log 2 * (a.divisors.card : ℝ) ^ 2) ≤
      Real.log 2 * (divisorPropinquity a * (closeDivisorPairs a : ℝ)) := by linarith
  exact le_of_mul_le_mul_left hstep2 hlog2

/-- **Lemma 3.2 (Ford 2006, Lemma 2.2 — Cauchy–Schwarz for `L(a)`)**:
for any finite set `A` of natural numbers,
`log 2 · (∑_{a ∈ A} τ(a) / a)^2 ≤ (∑_{a ∈ A} L(a) / a) · (∑_{a ∈ A} W(a) / a)`. -/
theorem cauchy_schwarz_divisorPropinquity_mul (A : Finset ℕ) :
    Real.log 2 * (∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 ≤
      (∑ a ∈ A, divisorPropinquity a / (a : ℝ)) *
        (∑ a ∈ A, (closeDivisorPairs a : ℝ) / (a : ℝ)) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpt : ∀ a ∈ A, Real.sqrt (Real.log 2) * ((a.divisors.card : ℝ) / (a : ℝ)) ≤
      Real.sqrt (divisorPropinquity a / (a : ℝ)) *
        Real.sqrt ((closeDivisorPairs a : ℝ) / (a : ℝ)) := by
    intro a _
    by_cases ha : a = 0
    · subst ha; simp
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
    rw [← Real.sqrt_mul (div_nonneg (divisorPropinquity_nonneg a) ha_pos.le)]
    have hsq : (Real.sqrt (Real.log 2) * ((a.divisors.card : ℝ) / (a : ℝ))) ^ 2 ≤
        (divisorPropinquity a / (a : ℝ)) * ((closeDivisorPairs a : ℝ) / (a : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hlog2, div_pow, div_mul_div_comm, ← sq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (log_two_mul_sq_tau_le_divisorPropinquity_mul_closeDivisorPairs a) (sq_nonneg _)
    exact Real.le_sqrt_of_sq_le hsq
  have hsum_le : Real.sqrt (Real.log 2) * ∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ) ≤
      ∑ a ∈ A, Real.sqrt (divisorPropinquity a / (a : ℝ)) *
        Real.sqrt ((closeDivisorPairs a : ℝ) / (a : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A
    (fun a ↦ Real.sqrt (divisorPropinquity a / (a : ℝ)))
    (fun a ↦ Real.sqrt ((closeDivisorPairs a : ℝ) / (a : ℝ)))
  have hsq1 : ∑ a ∈ A, Real.sqrt (divisorPropinquity a / (a : ℝ)) ^ 2 =
      ∑ a ∈ A, divisorPropinquity a / (a : ℝ) :=
    Finset.sum_congr rfl fun a _ ↦
      Real.sq_sqrt (div_nonneg (divisorPropinquity_nonneg a) (Nat.cast_nonneg a))
  have hsq2 : ∑ a ∈ A, Real.sqrt ((closeDivisorPairs a : ℝ) / (a : ℝ)) ^ 2 =
      ∑ a ∈ A, (closeDivisorPairs a : ℝ) / (a : ℝ) :=
    Finset.sum_congr rfl fun a _ ↦
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg a))
  rw [hsq1, hsq2] at hcs
  have hnn : 0 ≤ Real.sqrt (Real.log 2) * ∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun a _ ↦ by positivity)
  calc Real.log 2 * (∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2
      = (Real.sqrt (Real.log 2) * ∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlog2]
    _ ≤ (∑ a ∈ A, Real.sqrt (divisorPropinquity a / (a : ℝ)) *
          Real.sqrt ((closeDivisorPairs a : ℝ) / (a : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hnn hsum_le 2
    _ ≤ (∑ a ∈ A, divisorPropinquity a / (a : ℝ)) *
          (∑ a ∈ A, (closeDivisorPairs a : ℝ) / (a : ℝ)) := hcs

/-- Division form of Lemma 3.2:
`log 2 · (∑_{a ∈ A} τ(a)/a)^2 / (∑_{a ∈ A} W(a)/a) ≤ ∑_{a ∈ A} L(a)/a`. -/
theorem cauchy_schwarz_divisorPropinquity (A : Finset ℕ) :
    Real.log 2 * ((∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 /
      (∑ a ∈ A, (closeDivisorPairs a : ℝ) / (a : ℝ))) ≤
      ∑ a ∈ A, divisorPropinquity a / (a : ℝ) := by
  by_cases hW : ∑ a ∈ A, (closeDivisorPairs a : ℝ) / (a : ℝ) = 0
  · rw [hW, div_zero, mul_zero]
    exact Finset.sum_nonneg fun a _ ↦
      div_nonneg (divisorPropinquity_nonneg a) (Nat.cast_nonneg a)
  · have hW_pos : 0 < ∑ a ∈ A, (closeDivisorPairs a : ℝ) / (a : ℝ) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦ by positivity) (Ne.symm hW)
    rw [mul_div_assoc', div_le_iff₀ hW_pos]
    exact cauchy_schwarz_divisorPropinquity_mul A

end Papers.arxiv_2603_19212
