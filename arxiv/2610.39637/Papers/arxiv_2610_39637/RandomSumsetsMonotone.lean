module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.RandomSumsetsHierarchy

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.TFAE

/-!
# Monotone Probability Sequences and the Gap Example (`thm_monotone`, `ex_gap`)

This module formalizes the complete characterization of almost-sure sumsets for probability
sequences comparable to a non-increasing sequence (`thm_monotone`) and the non-increasing gap
example (`ex_gap`) from Section 12 (`sections/integers_B.tex`) of
Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`):

* **Thick sets contain infinite sumsets (`IsPosNatThick.hasPosSumset`,
  `hasPosSumset_of_isAddThickSet`)**: every thick subset of `ℕ` contains `B + C` for infinite
  `B, C ⊆ posNatSet`.
* **Sequences comparable to a non-increasing sequence (`IsComparableToAntitone`)**: there exist a
  sequence `q : ℕ → ℝ` non-increasing on `posNatSet` (`ℕ_{≥ 1}`) and constants `0 < α ≤ β` with
  `α q_n ≤ p_n ≤ β q_n` for all `n ∈ posNatSet`.
* **Monotone equivalence theorem (`thm_monotone`, `thm_monotone_ae`, `thm_monotone_neg`,
  `thm_monotone_zero_one`)**: under `IsComparableToAntitone p`, the five conditions
  `(1) P_p(E_{BC}) = 1`, `(2) P_p(eventThick) = 1`, `(3) ∀ k ≥ 1, ∑_{n ≥ 1} p_n^k = ∞`,
  `(4) ∀ ε > 0, p_n n^ε ↛ 0`, and `(5) P_p(E_{<ω}) = 1` are all equivalent; when they fail, there
  exists `k ≥ 1` with `P_p(E_k) = 0`; and each of the events in `(1)`, `(2)`, `(5)` has probability
  `0` or `1`.
* **Gap example (`gapN`, `gapProb`, `ex_gap`)**: for `N_1 = 10`, `N_{j+1} = N_j^{j+1}`, and
  `p_n = N_j^{-1/2}` on `[N_j, N_{j+1})`, `p` is non-increasing, `p_{N_j} N_j^ε → 0` for
  `ε < 1/2` (so `p_n n^ε → ∞` fails), `p_{N_{j+1}-1} (N_{j+1}-1)^ε → ∞` for every `ε > 0` (so
  `p_n n^ε ↛ 0`), and `randPosSet ω` is almost surely thick (hence almost surely contains `B + C`).

## Main declarations

* `Papers.arxiv_2610_39637.IsComparableToAntitone`: comparability to a non-increasing sequence on
  `posNatSet`.
* `Papers.arxiv_2610_39637.thm_monotone`, `Papers.arxiv_2610_39637.thm_monotone_ae`: five-way
  `List.TFAE` equivalence for sequences comparable to a non-increasing sequence.
* `Papers.arxiv_2610_39637.thm_monotone_neg`, `Papers.arxiv_2610_39637.thm_monotone_zero_one`:
  failure dichotomy and `0`–`1` law for `eventBC`, `eventThick`, and `eventAllCardShift`.
* `Papers.arxiv_2610_39637.gapN`, `Papers.arxiv_2610_39637.gapProb`,
  `Papers.arxiv_2610_39637.ex_gap`: explicit non-increasing sequence in the survey gap that is
  almost surely thick.

## Source correspondence

* `sections/integers_B.tex`:
  * `\label{IB:thm:monotone}` (lines 600–615, 1037–1061): `IsComparableToAntitone`, `thm_monotone`,
    `thm_monotone_ae`, `thm_monotone_neg`, `thm_monotone_zero_one`.
  * `\label{IB:ex:gap}` (lines 617–625): `gapN`, `gapProb`, `ex_gap`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Infinite Sumsets in Thick Sets -/

section ThickSumset

private lemma exists_gt_interval_of_isPosNatThick {A : Set ℕ} (hA : IsPosNatThick A) (M L : ℕ) :
    ∃ n : ℕ, M < n ∧ ∀ h ≤ L, n + h ∈ A := by
  rw [isPosNatThick_def] at hA
  obtain ⟨n, _, hn⟩ := hA (M + 2 + L)
  refine ⟨n + (M + 1), by omega, fun h hh ↦ ?_⟩
  have hlt : M + 1 + h < M + 2 + L := by omega
  have hmem := hn (M + 1 + h) hlt
  rwa [show n + (M + 1 + h) = n + (M + 1) + h by omega] at hmem

/-- Every interval-thick set `A ⊆ ℕ` contains `B + C` for infinite `B, C ⊆ posNatSet`. -/
theorem IsPosNatThick.hasPosSumset {A : Set ℕ} (hA : IsPosNatThick A) : HasPosSumset A := by
  choose nb hnb using fun c : ℕ ↦ exists_gt_interval_of_isPosNatThick hA c c
  let seq : ℕ → ℕ × ℕ := fun j ↦
    Nat.rec (nb 0, nb (nb 0)) (fun _ x ↦ (nb x.2, nb (nb x.2))) j
  have hs : ∀ j : ℕ, seq (j + 1) = (nb (seq j).2, nb (nb (seq j).2)) := fun _ ↦ rfl
  set b : ℕ → ℕ := fun j ↦ (seq j).1
  set c : ℕ → ℕ := fun j ↦ (seq j).2
  have hcb : ∀ j : ℕ, c j = nb (b j) := fun j ↦ by
    cases j with
    | zero => rfl
    | succ j => simp only [b, c, hs]
  have hbc : ∀ j : ℕ, b (j + 1) = nb (c j) := fun j ↦ by simp only [b, c, hs]
  have hb_lt_c : ∀ j : ℕ, b j < c j := fun j ↦ by rw [hcb]; exact (hnb _).1
  have hc_lt_b : ∀ j : ℕ, c j < b (j + 1) := fun j ↦ by rw [hbc]; exact (hnb _).1
  have hbmono : StrictMono b := strictMono_nat_of_lt_succ fun j ↦ (hb_lt_c j).trans (hc_lt_b j)
  have hcmono : StrictMono c :=
    strictMono_nat_of_lt_succ fun j ↦ (hc_lt_b j).trans (hb_lt_c (j + 1))
  have hIb : ∀ j : ℕ, ∀ h ≤ c j, b (j + 1) + h ∈ A := fun j ↦ by rw [hbc]; exact (hnb _).2
  have hIc : ∀ j : ℕ, ∀ h ≤ b j, c j + h ∈ A := fun j ↦ by rw [hcb]; exact (hnb _).2
  rw [hasPosSumset_iff_unrestricted]
  refine ⟨Set.range b, Set.range c, Set.infinite_range_of_injective hbmono.injective,
    Set.infinite_range_of_injective hcmono.injective, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
  rcases lt_or_ge i j with hij | hij
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact hIb j' (c i) (hcmono.monotone (by omega))
  · change b j + c i ∈ A
    rw [add_comm]
    exact hIc i (b j) (hbmono.monotone hij)

/-- Every additively thick set `A ⊆ ℕ` (`Set.IsAddThickSet A`) contains `B + C` for infinite
`B, C ⊆ posNatSet`. -/
theorem hasPosSumset_of_isAddThickSet {A : Set ℕ} (hA : Set.IsAddThickSet A) : HasPosSumset A :=
  (isPosNatThick_iff_isAddThickSet.mpr hA).hasPosSumset

end ThickSumset

/-! ### 2. Comparability to a Non-Increasing Sequence and Real Power-Series Lemmas -/

section MonotoneComparability

/-- A probability sequence `p : ℕ → unitInterval` is comparable to a non-increasing sequence on
`posNatSet` (`ℕ_{≥ 1}`) if there exist `q : ℕ → ℝ` non-increasing on `posNatSet` and constants
`0 < α ≤ β` with `α * q n ≤ p n ≤ β * q n` for every `n ∈ posNatSet`. -/
def IsComparableToAntitone (p : ℕ → unitInterval) : Prop :=
  ∃ (q : ℕ → ℝ) (α β : ℝ), AntitoneOn q posNatSet ∧ 0 < α ∧ α ≤ β ∧
    ∀ n ∈ posNatSet, α * q n ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ β * q n

lemma isComparableToAntitone_def (p : ℕ → unitInterval) :
    IsComparableToAntitone p =
      (∃ (q : ℕ → ℝ) (α β : ℝ), AntitoneOn q posNatSet ∧ 0 < α ∧ α ≤ β ∧
        ∀ n ∈ posNatSet, α * q n ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ β * q n) := by
  rfl

/-- Extending `q` at `0` by `q 1` shows `IsComparableToAntitone p` is equivalent to existence of a
globally `Antitone` sequence `q : ℕ → ℝ` satisfying `α * q n ≤ p n ≤ β * q n` for all `n ≥ 1`. -/
theorem isComparableToAntitone_iff_antitone (p : ℕ → unitInterval) :
    IsComparableToAntitone p ↔
      ∃ (q : ℕ → ℝ) (α β : ℝ), Antitone q ∧ 0 < α ∧ α ≤ β ∧
        ∀ n : ℕ, 1 ≤ n → α * q n ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ β * q n := by
  rw [isComparableToAntitone_def]
  constructor
  · rintro ⟨q, α, β, hq, hα, hαβ, hc⟩
    let q' : ℕ → ℝ := fun n ↦ if n = 0 then q 1 else q n
    have hq' : Antitone q' := by
      intro m n hmn
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [q']
        · simp only [q', ↓reduceIte, Nat.pos_iff_ne_zero.mp hn]
          exact hq (by simp) (by simp; omega) (by omega)
      · have hn : 0 < n := hm.trans_le hmn
        simp only [q', Nat.pos_iff_ne_zero.mp hm, Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]
        exact hq (by simp; omega) (by simp; omega) hmn
    refine ⟨q', α, β, hq', hα, hαβ, fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by omega
    simpa only [q', hn0, ↓reduceIte] using hc n hn
  · rintro ⟨q, α, β, hq, hα, hαβ, hc⟩
    exact ⟨q, α, β, hq.antitoneOn posNatSet, hα, hαβ, fun n hn ↦ hc n hn⟩

/-- Every sequence `p` that is non-increasing on `posNatSet` satisfies
`IsComparableToAntitone p` (with `q = p` and `α = β = 1`). -/
theorem IsComparableToAntitone.of_antitoneOn_prob {p : ℕ → unitInterval}
    (hp : AntitoneOn (fun n : ℕ ↦ (p n : ℝ)) posNatSet) : IsComparableToAntitone p :=
  ⟨fun n ↦ (p n : ℝ), 1, 1, hp, one_pos, le_rfl, fun _ _ ↦ by simp⟩

/-- Every globally non-increasing sequence `p` satisfies `IsComparableToAntitone p`. -/
theorem IsComparableToAntitone.of_antitone_prob {p : ℕ → unitInterval}
    (hp : Antitone fun n : ℕ ↦ (p n : ℝ)) : IsComparableToAntitone p :=
  IsComparableToAntitone.of_antitoneOn_prob (hp.antitoneOn posNatSet)

private lemma antitone_nonneg_of_comparable {p : ℕ → unitInterval} {q : ℕ → ℝ} {α β : ℝ}
    (hq : Antitone q) (hα : 0 < α) (hαβ : α ≤ β)
    (hc : ∀ n : ℕ, 1 ≤ n → α * q n ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ β * q n) (n : ℕ) :
    0 ≤ q n := by
  have hβ : 0 < β := hα.trans_le hαβ
  have h1 : 0 ≤ q (n + 1) := by
    have hle : 0 ≤ β * q (n + 1) := (p (n + 1)).2.1.trans (hc (n + 1) (by omega)).2
    nlinarith
  exact h1.trans (hq (Nat.le_succ n))

private lemma not_summable_pow_zero (p : ℕ → unitInterval) :
    ¬ Summable fun n : ℕ ↦ (p n : ℝ) ^ 0 := by
  intro h
  have ht := h.tendsto_atTop_zero
  simp only [pow_zero] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Equivalence between `ℝ≥0∞`-divergence `∑_{n ∈ posNatSet} p_n^k = ∞` for all `k ≥ 1` and
non-summability of `(p n : ℝ) ^ k` over `ℕ` for all `k : ℕ`. -/
theorem tsum_probNat_pow_eq_top_iff (p : ℕ → unitInterval) :
    (∀ k : ℕ, 1 ≤ k → ∑' n : posNatSet, probNat p n ^ k = ∞) ↔
      ∀ k : ℕ, ¬ Summable fun n : ℕ ↦ (p n : ℝ) ^ k := by
  have hterm : ∀ (k m : ℕ),
      probNat p (m + 1) ^ k = ((toNNReal (p (m + 1)) ^ k : NNReal) : ℝ≥0∞) := by
    intro k m
    rw [probNat_of_one_le p (by omega), ENNReal.coe_pow]
  have heq : ∀ k : ℕ, (∑' n : posNatSet, probNat p n ^ k = ∞) ↔
      ¬ Summable fun n : ℕ ↦ (p n : ℝ) ^ k := by
    intro k
    let e : ℕ ≃ posNatSet :=
      ⟨fun m ↦ ⟨m + 1, by simp⟩, fun x ↦ x.1 - 1,
        fun m ↦ by simp, fun x ↦ Subtype.ext (by have h1 : 1 ≤ x.1 := x.2; dsimp only; omega)⟩
    rw [← e.tsum_eq]
    have hcongr : (∑' m : ℕ, probNat p (e m) ^ k) =
        ∑' m : ℕ, ((toNNReal (p (m + 1)) ^ k : NNReal) : ℝ≥0∞) :=
      tsum_congr fun m ↦ hterm k m
    rw [hcongr, ← not_iff_not, ← ne_eq, ENNReal.tsum_coe_ne_top_iff_summable_coe]
    simp only [NNReal.coe_pow, coe_toNNReal]
    exact (summable_nat_add_iff (f := fun n : ℕ ↦ (p n : ℝ) ^ k) 1).trans not_not.symm
  constructor
  · intro h k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact not_summable_pow_zero p
    · exact (heq k).mp (h k hk)
  · intro h k _
    exact (heq k).mpr (h k)

private lemma summable_pow_of_tendsto {p : ℕ → ℝ} (hp0 : ∀ n : ℕ, 0 ≤ p n) {ε : ℝ} (hε : 0 < ε)
    (h : Tendsto (fun n : ℕ ↦ p n * (n : ℝ) ^ ε) atTop (𝓝 0)) :
    ∃ k : ℕ, Summable fun n : ℕ ↦ p n ^ k := by
  refine ⟨⌈2 / ε⌉₊, ?_⟩
  set k : ℕ := ⌈2 / ε⌉₊
  have hk : 1 < ε * k := by
    have hceil := Nat.le_ceil (2 / ε)
    have h2 : 2 ≤ ε * k := by
      rw [div_le_iff₀ hε] at hceil
      linarith
    linarith
  have hg : Summable fun n : ℕ ↦ ((n : ℝ) ^ (ε * k))⁻¹ := Real.summable_nat_rpow_inv.mpr hk
  refine hg.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpos : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hnpos ε
  have hle : p n ≤ ((n : ℝ) ^ ε)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hpos).mpr hn.le
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hp0 n) k)]
  calc p n ^ k ≤ (((n : ℝ) ^ ε)⁻¹) ^ k := pow_le_pow_left₀ (hp0 n) hle k
    _ = ((n : ℝ) ^ (ε * k))⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]

private lemma tendsto_of_summable_pow {q : ℕ → ℝ} (hq : Antitone q) (hq0 : ∀ n : ℕ, 0 ≤ q n)
    {k : ℕ} (hk : k ≠ 0) (hs : Summable fun n : ℕ ↦ q n ^ k) :
    Tendsto (fun n : ℕ ↦ q n * (n : ℝ) ^ ((k : ℝ)⁻¹ / 2)) atTop (𝓝 0) := by
  set S : ℝ := ∑' n : ℕ, q n ^ k
  set ε : ℝ := (k : ℝ)⁻¹ / 2
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hε : 0 < ε := by positivity
  have hS0 : 0 ≤ S := tsum_nonneg fun n ↦ pow_nonneg (hq0 n) k
  have h1 : ∀ n : ℕ, (n : ℝ) * q n ^ k ≤ S := by
    intro n
    have hcard := Finset.card_nsmul_le_sum (Finset.range n) (fun m ↦ q m ^ k) (q n ^ k)
      (fun m hm ↦ pow_le_pow_left₀ (hq0 n) (hq (Finset.mem_range.mp hm).le) k)
    rw [Finset.card_range, nsmul_eq_mul] at hcard
    exact hcard.trans (hs.sum_le_tsum _ fun m _ ↦ pow_nonneg (hq0 m) k)
  have h2 : ∀ n : ℕ, 1 ≤ n → q n * (n : ℝ) ^ ε ≤ S ^ (k : ℝ)⁻¹ * (n : ℝ) ^ (-ε) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hqk : q n ^ k ≤ S / n := by
      rw [le_div_iff₀ hnpos, mul_comm]
      exact h1 n
    have hq' : q n ≤ (S / n) ^ (k : ℝ)⁻¹ := by
      calc q n = (q n ^ k) ^ (k : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast (hq0 n) hk).symm
        _ ≤ (S / n) ^ (k : ℝ)⁻¹ := Real.rpow_le_rpow (pow_nonneg (hq0 n) k) hqk (by positivity)
    have hsplit : (n : ℝ) ^ (k : ℝ)⁻¹ = (n : ℝ) ^ ε * (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    have hpos : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hnpos ε
    calc q n * (n : ℝ) ^ ε ≤ (S / n) ^ (k : ℝ)⁻¹ * (n : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hq' hpos.le
      _ = S ^ (k : ℝ)⁻¹ * (n : ℝ) ^ (-ε) := by
          rw [Real.div_rpow hS0 hnpos.le, hsplit, Real.rpow_neg hnpos.le]
          field_simp
  have hg : Tendsto (fun n : ℕ ↦ S ^ (k : ℝ)⁻¹ * (n : ℝ) ^ (-ε)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul
      (S ^ (k : ℝ)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact Eventually.of_forall fun n ↦ mul_nonneg (hq0 n) (Real.rpow_nonneg (Nat.cast_nonneg n) ε)
  · filter_upwards [eventually_ge_atTop 1] with n hn using h2 n hn

private lemma cond3_iff_cond4 {p : ℕ → unitInterval} (hp : IsComparableToAntitone p) :
    (∀ k : ℕ, ¬ Summable fun n : ℕ ↦ (p n : ℝ) ^ k) ↔
      ∀ ε : ℝ, 0 < ε → ¬ Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ ε) atTop (𝓝 0) := by
  obtain ⟨q, α, β, hq, hα, hαβ, hc⟩ := (isComparableToAntitone_iff_antitone p).mp hp
  have hq0 := antitone_nonneg_of_comparable hq hα hαβ hc
  constructor
  · intro h3 ε hε ht
    obtain ⟨k, hk⟩ := summable_pow_of_tendsto (fun n ↦ (p n).2.1) hε ht
    exact h3 k hk
  · intro h4 k hk
    have hk0 : k ≠ 0 := by rintro rfl; exact not_summable_pow_zero p hk
    have hqs : Summable fun n : ℕ ↦ q n ^ k := by
      refine (hk.mul_left ((α⁻¹) ^ k)).of_norm_bounded_eventually ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hq0 n) k), ← mul_pow]
      refine pow_le_pow_left₀ (hq0 n) ?_ k
      rw [← div_eq_inv_mul, le_div_iff₀ hα, mul_comm]
      exact (hc n hn).1
    have ht := tendsto_of_summable_pow hq hq0 hk0 hqs
    refine h4 ((k : ℝ)⁻¹ / 2) (by positivity)
      (squeeze_zero' ?_ ?_ (by simpa using ht.const_mul β))
    · exact Eventually.of_forall fun n ↦
        mul_nonneg (p n).2.1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc n hn).2 (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma seriesInt_ne_top_of_summable {p : ℕ → unitInterval} (hp : IsComparableToAntitone p)
    {k : ℕ} (hk : Summable fun n : ℕ ↦ (p n : ℝ) ^ k) {F : Finset ℤ} (hF : F.Nonempty)
    (hcard : F.card = k) :
    seriesInt p F ≠ ∞ := by
  obtain ⟨q, α, β, hq, hα, hαβ, hc⟩ := (isComparableToAntitone_iff_antitone p).mp hp
  have hq0 := antitone_nonneg_of_comparable hq hα hαβ hc
  have hβ : 0 < β := hα.trans_le hαβ
  rw [seriesInt_eq_tsum_nat_shift p hF]
  have hcoe : (∑' m : ℕ, ∏ f ∈ F, (toNNReal (p (m + 1 + (f - F.min' hF).toNat)) : ℝ≥0∞)) =
      ∑' m : ℕ, ((∏ f ∈ F, toNNReal (p (m + 1 + (f - F.min' hF).toNat)) : NNReal) : ℝ≥0∞) :=
    tsum_congr fun _ ↦ by push_cast; rfl
  rw [hcoe, ENNReal.tsum_coe_ne_top_iff_summable_coe]
  simp only [NNReal.coe_prod, coe_toNNReal]
  have hk1 : Summable fun m : ℕ ↦ (p (m + 1) : ℝ) ^ k := (summable_nat_add_iff 1).mpr hk
  refine (hk1.mul_left ((β / α) ^ k)).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  refine Eventually.of_forall fun m ↦ ?_
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun f _ ↦ (p (m + 1 + (f - F.min' hF).toNat)).2.1)]
  calc ∏ f ∈ F, (p (m + 1 + (f - F.min' hF).toNat) : ℝ)
      ≤ ∏ _f ∈ F, β * q (m + 1) := by
        refine Finset.prod_le_prod₀ (fun f _ ↦ (p _).2.1) fun f _ ↦ ?_
        exact (hc _ (by omega)).2.trans
          (mul_le_mul_of_nonneg_left (hq (Nat.le_add_right (m + 1) _)) hβ.le)
    _ = (β * q (m + 1)) ^ k := by rw [Finset.prod_const, hcard]
    _ ≤ ((β / α) * (p (m + 1) : ℝ)) ^ k := by
        refine pow_le_pow_left₀ (mul_nonneg hβ.le (hq0 (m + 1))) ?_ k
        rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_assoc, mul_comm (q (m + 1))]
        exact mul_le_mul_of_nonneg_left (hc (m + 1) (by omega)).1 hβ.le
    _ = (β / α) ^ k * (p (m + 1) : ℝ) ^ k := mul_pow _ _ _

private lemma seriesInt_Ico_eq_top_of_not_summable {p : ℕ → unitInterval}
    (hp : IsComparableToAntitone p) {L : ℕ} (hL1 : 1 ≤ L)
    (hL : ¬ Summable fun n : ℕ ↦ (p n : ℝ) ^ L) :
    seriesInt p (Finset.Ico 0 (L : ℤ)) = ∞ := by
  obtain ⟨q, α, β, hq, hα, hαβ, hc⟩ := (isComparableToAntitone_iff_antitone p).mp hp
  have hq0 := antitone_nonneg_of_comparable hq hα hαβ hc
  have hβ : 0 < β := hα.trans_le hαβ
  have hneF : (Finset.Ico 0 (L : ℤ)).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  have hmin : (Finset.Ico 0 (L : ℤ)).min' hneF = 0 := by
    refine le_antisymm (Finset.min'_le _ 0 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)) ?_
    exact (Finset.mem_Ico.mp (Finset.min'_mem _ hneF)).1
  by_contra hne
  rw [seriesInt_eq_tsum_nat_shift p hneF, hmin] at hne
  have hprod : ∀ m : ℕ,
      (∏ f ∈ Finset.Ico 0 (L : ℤ), (toNNReal (p (m + 1 + (f - 0).toNat)) : ℝ≥0∞)) =
        ((∏ i ∈ Finset.range L, toNNReal (p (m + 1 + i)) : NNReal) : ℝ≥0∞) := by
    intro m
    push_cast
    have himg : Finset.Ico 0 (L : ℤ) = (Finset.range L).map Nat.castEmbedding := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
      constructor
      · intro hz
        exact ⟨z.toNat, by omega, Int.toNat_of_nonneg hz.1⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [himg, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  have hsum_prod : Summable fun m : ℕ ↦ ∏ i ∈ Finset.range L, (p (m + 1 + i) : ℝ) := by
    have hne' :
        (∑' m : ℕ, ((∏ i ∈ Finset.range L, toNNReal (p (m + 1 + i)) : NNReal) : ℝ≥0∞)) ≠ ∞ := by
      rwa [← tsum_congr hprod]
    rw [ENNReal.tsum_coe_ne_top_iff_summable_coe] at hne'
    simpa only [NNReal.coe_prod, coe_toNNReal] using hne'
  apply hL
  rw [← summable_nat_add_iff (L + 1)]
  refine (hsum_prod.mul_left ((β / α) ^ L)).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  refine Eventually.of_forall fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (p (m + (L + 1))).2.1 L)]
  have hidx : m + (L + 1) = m + 1 + L := by omega
  rw [hidx]
  calc (p (m + 1 + L) : ℝ) ^ L ≤ (β * q (m + 1 + L)) ^ L :=
        pow_le_pow_left₀ (p (m + 1 + L)).2.1 (hc (m + 1 + L) (by omega)).2 L
    _ = ∏ _i ∈ Finset.range L, β * q (m + 1 + L) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range L, (β / α) * (p (m + 1 + i) : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hβ.le (hq0 (m + 1 + L))) fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_assoc, mul_comm (q _)]
        refine mul_le_mul_of_nonneg_left ?_ hβ.le
        exact (mul_le_mul_of_nonneg_left (hq (by omega)) hα.le).trans
          (hc (m + 1 + i) (by omega)).1
    _ = (β / α) ^ L * ∏ i ∈ Finset.range L, (p (m + 1 + i) : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- **Failure dichotomy of `thm_monotone` (`thm_monotone_neg`)**: if `IsComparableToAntitone p`
holds and `∑_{n ≥ 1} p_n^k < ∞` for some `k ≥ 1` (equivalently `¬ ∀ k, ¬ Summable (p_n^k)`), then
there exists `k ≥ 1` such that `P_p(E_k) = 0` and almost surely `randPosSet ω` contains no `B + F`
with `B ⊆ posNatSet` infinite and `F : Finset ℤ` of cardinality `k`. -/
theorem thm_monotone_neg {p : ℕ → unitInterval} (hp : IsComparableToAntitone p)
    (h : ¬ ∀ k : ℕ, ¬ Summable fun n : ℕ ↦ (p n : ℝ) ^ k) :
    ∃ k : ℕ, 1 ≤ k ∧ bernoulliProdMeasure p (eventCardShift k) = 0 ∧
      ∀ᵐ ω ∂bernoulliProdMeasure p, ∀ (B : Set ℕ) (F : Finset ℤ),
        B ⊆ posNatSet → B.Infinite → F.card = k →
          ¬ (((↑) : ℕ → ℤ) '' B) + (F : Set ℤ) ⊆ ((↑) : ℕ → ℤ) '' randPosSet ω := by
  push Not at h
  obtain ⟨k, hk⟩ := h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact absurd hk (not_summable_pow_zero p)
    · exact hpos
  have hp0 : bernoulliProdMeasure p (eventCardShift k) = 0 := by
    refine (thm_finite_card p hk1).2.2.mpr fun F _ hFk ↦ ?_
    have hne : (F.map (Nat.castEmbedding (R := ℤ))).Nonempty := by
      rw [Finset.map_nonempty, ← Finset.card_pos, hFk]
      exact hk1
    rw [seriesNat_def]
    exact seriesInt_ne_top_of_summable hp hk hne (by rw [Finset.card_map, hFk])
  have hae : ∀ᵐ ω ∂bernoulliProdMeasure p, ∀ (F : Finset ℤ), F.card = k →
      ¬ HasPosFiniteShift F (randPosSet ω) := by
    rw [ae_all_iff]
    intro F
    by_cases hFk : F.card = k
    · have hne : F.Nonempty := Finset.card_pos.mp (by omega)
      exact ((thm_finite_ae p hne).2
        (seriesInt_ne_top_of_summable hp hk hne hFk)).mono fun _ hω _ ↦ hω
    · exact ae_of_all _ fun _ h' ↦ absurd h' hFk
  refine ⟨k, hk1, hp0, hae.mono fun ω hω B F hBpos hB hFk hBF ↦ ?_⟩
  exact hω F hFk ((hasPosFiniteShift_def F (randPosSet ω)).mpr ⟨B, hBpos, hB, hBF⟩)

/-- **Monotone sequences (`thm_monotone`)**: if `p : ℕ → unitInterval` is comparable to a
non-increasing sequence on `posNatSet`, then the following five conditions are equivalent:
1. `P_p(E_{BC}) = 1` (`randPosSet ω` almost surely contains `B + C` for infinite `B, C`);
2. `P_p(eventThick) = 1` (`randPosSet ω` is almost surely thick);
3. `∑_{n ∈ posNatSet} p_n^k = ∞` for every `k ≥ 1`;
4. for every `ε > 0`, `p_n n^ε` does not tend to `0` as `n → ∞`;
5. `P_p(E_{<ω}) = 1` (almost surely, for every `k ≥ 1`, `randPosSet ω` contains `B + F` with
   `B ⊆ posNatSet` infinite and `F ⊆ posNatSet`, `|F| = k`). -/
theorem thm_monotone {p : ℕ → unitInterval} (hp : IsComparableToAntitone p) :
    List.TFAE [
      bernoulliProdMeasure p eventBC = 1,
      bernoulliProdMeasure p eventThick = 1,
      ∀ k : ℕ, 1 ≤ k → ∑' n : posNatSet, probNat p n ^ k = ∞,
      ∀ ε : ℝ, 0 < ε → ¬ Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ ε) atTop (𝓝 0),
      bernoulliProdMeasure p eventAllCardShift = 1] := by
  tfae_have 1 → 5 := fun h1 ↦ (thm_hierarchy p).2.2 ((thm_hierarchy p).2.1 h1)
  tfae_have 5 → 3 := by
    intro h5
    rw [tsum_probNat_pow_eq_top_iff]
    by_contra h3
    obtain ⟨k, hk1, hp0, -⟩ := thm_monotone_neg hp h3
    have hae5 := (prob_eq_one_iff_ae
      (measurableSet_eventAllCardShift.nullMeasurableSet (μ := bernoulliProdMeasure p))).mp h5
    have hae0 := prob_eq_zero_iff_ae.mp hp0
    obtain ⟨ω, h5ω, h0ω⟩ := (hae5.and hae0).exists
    rw [mem_eventAllCardShift_iff, hasAllPosCardShift_def] at h5ω
    exact h0ω (mem_eventCardShift_iff.mpr (h5ω k hk1))
  tfae_have 3 → 2 := by
    intro h3
    have h3' := (tsum_probNat_pow_eq_top_iff p).mp h3
    exact (thm_finite_thick p).2.1.mpr fun L hL1 ↦
      seriesInt_Ico_eq_top_of_not_summable hp hL1 (h3' L)
  tfae_have 2 → 1 := by
    intro h2
    have hae2 := (prob_eq_one_iff_ae
      (measurableSet_eventThick.nullMeasurableSet (μ := bernoulliProdMeasure p))).mp h2
    exact (prob_eq_one_iff_ae (nullMeasurableSet_eventBC p)).mpr
      (hae2.mono fun _ hω ↦
        mem_eventBC_iff.mpr (hasPosSumset_of_isAddThickSet (mem_eventThick_iff.mp hω)))
  tfae_have 3 ↔ 4 := (tsum_probNat_pow_eq_top_iff p).trans (cond3_iff_cond4 hp)
  tfae_finish

/-- Almost-everywhere formulation of `thm_monotone`. -/
theorem thm_monotone_ae {p : ℕ → unitInterval} (hp : IsComparableToAntitone p) :
    List.TFAE [
      ∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSumset (randPosSet ω),
      ∀ᵐ ω ∂bernoulliProdMeasure p, Set.IsAddThickSet (randPosSet ω),
      ∀ k : ℕ, ¬ Summable fun n : ℕ ↦ (p n : ℝ) ^ k,
      ∀ ε : ℝ, 0 < ε → ¬ Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ ε) atTop (𝓝 0),
      ∀ᵐ ω ∂bernoulliProdMeasure p, HasAllPosCardShift (randPosSet ω)] := by
  have h := thm_monotone hp
  have e1 : bernoulliProdMeasure p eventBC = 1 ↔
      ∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSumset (randPosSet ω) := by
    simp only [prob_eq_one_iff_ae (nullMeasurableSet_eventBC p), mem_eventBC_iff]
  have e2 : bernoulliProdMeasure p eventThick = 1 ↔
      ∀ᵐ ω ∂bernoulliProdMeasure p, Set.IsAddThickSet (randPosSet ω) := by
    simp only [prob_eq_one_iff_ae
      (measurableSet_eventThick.nullMeasurableSet (μ := bernoulliProdMeasure p)),
      mem_eventThick_iff]
  have e3 : (∀ k : ℕ, 1 ≤ k → ∑' n : posNatSet, probNat p n ^ k = ∞) ↔
      ∀ k : ℕ, ¬ Summable fun n : ℕ ↦ (p n : ℝ) ^ k :=
    tsum_probNat_pow_eq_top_iff p
  have e5 : bernoulliProdMeasure p eventAllCardShift = 1 ↔
      ∀ᵐ ω ∂bernoulliProdMeasure p, HasAllPosCardShift (randPosSet ω) := by
    simp only [prob_eq_one_iff_ae
      (measurableSet_eventAllCardShift.nullMeasurableSet (μ := bernoulliProdMeasure p)),
      mem_eventAllCardShift_iff]
  tfae_have 1 ↔ 2 := e1.symm.trans ((h.out 1 2).trans e2)
  tfae_have 2 ↔ 3 := e2.symm.trans ((h.out 2 3).trans e3)
  tfae_have 3 ↔ 4 := e3.symm.trans (h.out 3 4)
  tfae_have 3 ↔ 5 := e3.symm.trans ((h.out 3 5).trans e5)
  tfae_finish

/-- Zero–one law in `thm_monotone`: each of `eventBC`, `eventThick`, and `eventAllCardShift` has
probability `0` or `1`, and their probabilities coincide under `IsComparableToAntitone p`. -/
theorem thm_monotone_zero_one {p : ℕ → unitInterval} (hp : IsComparableToAntitone p) :
    bernoulliProdMeasure p eventBC ∈ ({0, 1} : Set ℝ≥0∞) ∧
      bernoulliProdMeasure p eventThick ∈ ({0, 1} : Set ℝ≥0∞) ∧
      bernoulliProdMeasure p eventAllCardShift ∈ ({0, 1} : Set ℝ≥0∞) ∧
      bernoulliProdMeasure p eventBC = bernoulliProdMeasure p eventThick ∧
      bernoulliProdMeasure p eventBC = bernoulliProdMeasure p eventAllCardShift := by
  have h1 := (thm_strategy p).1
  have h2 := (thm_finite_thick p).1
  have h5 := (thm_finite_all p).1
  have h1' : bernoulliProdMeasure p eventBC = 0 ∨ bernoulliProdMeasure p eventBC = 1 := by
    simpa using h1
  have h2' : bernoulliProdMeasure p eventThick = 0 ∨ bernoulliProdMeasure p eventThick = 1 := by
    simpa using h2
  have h5' : bernoulliProdMeasure p eventAllCardShift = 0 ∨
      bernoulliProdMeasure p eventAllCardShift = 1 := by
    simpa using h5
  have h := thm_monotone hp
  refine ⟨h1, h2, h5, ?_, ?_⟩
  · rcases h1' with hp0 | hp1
    · rcases h2' with hq0 | hq1
      · exact hp0.trans hq0.symm
      · exact absurd ((h.out 2 1).mp hq1) (by rw [hp0]; exact zero_ne_one)
    · exact hp1.trans (Eq.symm ((h.out 1 2).mp hp1))
  · rcases h1' with hp0 | hp1
    · rcases h5' with hq0 | hq1
      · exact hp0.trans hq0.symm
      · exact absurd ((h.out 5 1).mp hq1) (by rw [hp0]; exact zero_ne_one)
    · exact hp1.trans (Eq.symm ((h.out 1 5).mp hp1))

end MonotoneComparability

/-! ### 3. The Survey-Gap Example (`ex_gap`) -/

section GapExample

/-- Rapidly growing threshold sequence `N_1 = 10`, `N_{j + 1} = N_j^{j + 1}` (`gapN 0 = 10`). -/
def gapN : ℕ → ℕ
  | 0 => 10
  | 1 => 10
  | j + 2 => gapN (j + 1) ^ (j + 2)

@[simp]
lemma gapN_zero : gapN 0 = 10 := by
  rfl

@[simp]
lemma gapN_one : gapN 1 = 10 := by
  rfl

/-- Recurrence `gapN (j + 1) = gapN j ^ (j + 1)` for every `j ≥ 1`. -/
theorem gapN_succ {j : ℕ} (hj : 1 ≤ j) : gapN (j + 1) = gapN j ^ (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  rfl

private lemma ten_le_gapN : ∀ j : ℕ, 10 ≤ gapN j
  | 0 => le_rfl
  | 1 => le_rfl
  | j + 2 => (ten_le_gapN (j + 1)).trans (Nat.le_self_pow (by omega) _)

private lemma gapN_lt_succ {j : ℕ} (hj : 1 ≤ j) : gapN j < gapN (j + 1) := by
  rw [gapN_succ hj]
  have h10 := ten_le_gapN j
  calc gapN j < gapN j ^ 2 := by nlinarith
    _ ≤ gapN j ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma gapN_strictMono : StrictMono fun j : ℕ ↦ gapN (j + 1) :=
  strictMono_nat_of_lt_succ fun _ ↦ gapN_lt_succ (by omega)

private lemma gapN_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : gapN i ≤ gapN j := by
  rcases hij.lt_or_eq with hlt | rfl
  · obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = j' + 1 := ⟨j - 1, by omega⟩
    exact (gapN_strictMono (by omega)).le
  · exact le_rfl

private lemma add_nine_le_gapN : ∀ j : ℕ, j + 9 ≤ gapN j
  | 0 => by decide
  | 1 => le_rfl
  | j + 2 => by
      have h1 := add_nine_le_gapN (j + 1)
      have h2 : gapN (j + 1) < gapN (j + 2) := gapN_lt_succ (j := j + 1) (by omega)
      omega

private lemma lt_gapN (j : ℕ) : j < gapN j := by
  have := add_nine_le_gapN j
  omega

/-- Block index `j ≥ 1` with `gapN j ≤ n < gapN (j + 1)`, or `0` for `n < 10`. -/
private def gapBlock (n : ℕ) : ℕ :=
  Nat.findGreatest (fun j ↦ 1 ≤ j ∧ gapN j ≤ n) n

private lemma gapBlock_eq {j n : ℕ} (hj : 1 ≤ j) (h1 : gapN j ≤ n) (h2 : n < gapN (j + 1)) :
    gapBlock n = j := by
  rw [gapBlock, Nat.findGreatest_eq_iff]
  refine ⟨((lt_gapN j).trans_le h1).le, fun _ ↦ ⟨hj, h1⟩, fun m hjm _ hm ↦ ?_⟩
  exact absurd (hm.2.trans_lt h2) (not_lt.mpr (gapN_le (by omega) hjm))

private lemma gapBlock_eq_zero {n : ℕ} (hn : n < 10) : gapBlock n = 0 := by
  rw [gapBlock, Nat.findGreatest_eq_zero_iff]
  intro j _ _ h
  have := ten_le_gapN j
  omega

private lemma gapBlock_mono : Monotone gapBlock := fun _ _ h ↦
  Nat.findGreatest_mono (fun _ hj ↦ ⟨hj.1, hj.2.trans h⟩) h

private noncomputable def gapProbReal (n : ℕ) : ℝ :=
  if gapBlock n = 0 then 1 else (gapN (gapBlock n) : ℝ) ^ (-(1 / 2 : ℝ))

private lemma one_le_gapN_real (j : ℕ) : (1 : ℝ) ≤ gapN j := by
  have := ten_le_gapN j
  exact_mod_cast (by omega : 1 ≤ gapN j)

private lemma gapProbReal_mem_unitInterval (n : ℕ) : gapProbReal n ∈ unitInterval := by
  unfold gapProbReal
  split_ifs
  · exact unitInterval.one_mem
  · exact ⟨Real.rpow_nonneg (by positivity) _,
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_gapN_real _) (by norm_num)⟩

/-- Non-increasing probability sequence of `ex_gap`: `gapProb n = 1` for `n < 10` and
`gapProb n = (gapN j)^{-1/2}` for `gapN j ≤ n < gapN (j + 1)` (`j ≥ 1`). -/
noncomputable def gapProb (n : ℕ) : unitInterval :=
  ⟨gapProbReal n, gapProbReal_mem_unitInterval n⟩

/-- Formula `gapProb n = 1` for `n < 10`. -/
theorem gapProb_of_lt {n : ℕ} (hn : n < 10) : (gapProb n : ℝ) = 1 := by
  change gapProbReal n = 1
  simp [gapProbReal, gapBlock_eq_zero hn]

/-- Formula `gapProb n = (gapN j)^{-1/2}` on the block `gapN j ≤ n < gapN (j + 1)` (`j ≥ 1`). -/
theorem gapProb_of_mem {j n : ℕ} (hj : 1 ≤ j) (h1 : gapN j ≤ n) (h2 : n < gapN (j + 1)) :
    (gapProb n : ℝ) = (gapN j : ℝ) ^ (-(1 / 2 : ℝ)) := by
  change gapProbReal n = _
  have hblk := gapBlock_eq hj h1 h2
  have hne : j ≠ 0 := by omega
  simp [gapProbReal, hblk, hne]

/-- `gapProb` is non-increasing on all of `ℕ`. -/
theorem antitone_gapProb : Antitone fun n : ℕ ↦ (gapProb n : ℝ) := by
  intro n n' h
  change gapProbReal n' ≤ gapProbReal n
  by_cases hn : gapBlock n = 0
  · have h1 : gapProbReal n = 1 := by simp [gapProbReal, hn]
    rw [h1]
    exact (gapProbReal_mem_unitInterval n').2
  · have hn' : gapBlock n' ≠ 0 := by
      have := gapBlock_mono h
      omega
    simp only [gapProbReal, hn, hn', ↓reduceIte]
    refine Real.rpow_le_rpow_of_nonpos (by linarith [one_le_gapN_real (gapBlock n)]) ?_
      (by norm_num)
    exact_mod_cast gapN_le (by omega) (gapBlock_mono h)

private lemma tendsto_gapN_atTop : Tendsto gapN atTop atTop :=
  tendsto_atTop_mono (fun j ↦ (lt_gapN j).le) tendsto_id

private lemma gapProb_along_gapN {ε : ℝ} (hε : ε < 1 / 2) :
    Tendsto (fun j : ℕ ↦ (gapProb (gapN j) : ℝ) * (gapN j : ℝ) ^ ε) atTop (𝓝 0) := by
  have hpos : 0 < 1 / 2 - ε := by linarith
  have h := (tendsto_rpow_neg_atTop hpos).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_gapN_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hNpos : (0 : ℝ) < gapN j := by linarith [one_le_gapN_real j]
  simp only [Function.comp_apply]
  rw [gapProb_of_mem hj le_rfl (gapN_lt_succ hj), ← Real.rpow_add hNpos]
  congr 1
  ring

private lemma gapProb_along_pred_succ {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun j : ℕ ↦ (gapProb (gapN (j + 1) - 1) : ℝ) * ((gapN (j + 1) - 1 : ℕ) : ℝ) ^ ε)
      atTop atTop := by
  have hbase : Tendsto (fun j : ℕ ↦ (gapN j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_gapN_atTop
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈3 / (2 * ε)⌉₊] with j hj hjε
  have h10 := ten_le_gapN j
  have hN1 := one_le_gapN_real j
  have hNpos : (0 : ℝ) < gapN j := by linarith
  have hpow_lt : gapN j ^ j < gapN (j + 1) := by
    rw [gapN_succ hj]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hle_pred : gapN j ^ j ≤ gapN (j + 1) - 1 := by omega
  have hmem1 : gapN j ≤ gapN (j + 1) - 1 :=
    (Nat.le_self_pow (by omega) (gapN j)).trans hle_pred
  have hmem2 : gapN (j + 1) - 1 < gapN (j + 1) := by
    have := gapN_lt_succ hj
    omega
  have hjε' : 3 / 2 ≤ (j : ℝ) * ε := by
    have hceil := Nat.ceil_le.mp hjε
    rw [div_le_iff₀ (by positivity)] at hceil
    linarith
  rw [gapProb_of_mem hj hmem1 hmem2]
  calc (gapN j : ℝ)
      = (gapN j : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (gapN j : ℝ) ^ (-(1 / 2 : ℝ) + (j : ℝ) * ε) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    _ = (gapN j : ℝ) ^ (-(1 / 2 : ℝ)) * (((gapN j ^ j : ℕ) : ℝ)) ^ ε := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    _ ≤ (gapN j : ℝ) ^ (-(1 / 2 : ℝ)) * ((gapN (j + 1) - 1 : ℕ) : ℝ) ^ ε := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le _)
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle_pred) hε.le

/-- **Gap example (`ex_gap`)**: for `gapProb`, `p` is non-increasing on `ℕ`, along `n = N_j` we
have `p_{N_j} N_j^ε → 0` for every `ε < 1/2` (so `p_n n^ε → ∞` fails), along `n = N_{j+1} - 1` we
have `p_{N_{j+1}-1} (N_{j+1}-1)^ε → ∞` for every `ε > 0` (so `p_n n^ε ↛ 0`), and `randPosSet ω` is
almost surely thick (hence `P_{gapProb}(eventThick) = 1` and `P_{gapProb}(E_{BC}) = 1`). -/
theorem ex_gap :
    Antitone (fun n : ℕ ↦ (gapProb n : ℝ)) ∧
      (∀ ε : ℝ, ε < 1 / 2 →
        Tendsto (fun j : ℕ ↦ (gapProb (gapN j) : ℝ) * (gapN j : ℝ) ^ ε) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, ε < 1 / 2 →
        ¬ Tendsto (fun n : ℕ ↦ (gapProb n : ℝ) * (n : ℝ) ^ ε) atTop atTop) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun j : ℕ ↦ (gapProb (gapN (j + 1) - 1) : ℝ) * ((gapN (j + 1) - 1 : ℕ) : ℝ) ^ ε)
          atTop atTop) ∧
      (∀ ε : ℝ, 0 < ε →
        ¬ Tendsto (fun n : ℕ ↦ (gapProb n : ℝ) * (n : ℝ) ^ ε) atTop (𝓝 0)) ∧
      bernoulliProdMeasure gapProb eventThick = 1 ∧
      bernoulliProdMeasure gapProb eventBC = 1 := by
  have hnot0 : ∀ ε : ℝ, 0 < ε →
      ¬ Tendsto (fun n : ℕ ↦ (gapProb n : ℝ) * (n : ℝ) ^ ε) atTop (𝓝 0) := by
    intro ε hε ht
    have hpred : Tendsto (fun j : ℕ ↦ gapN (j + 1) - 1) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_gapN_atTop
      filter_upwards [eventually_ge_atTop 1] with j hj
      exact (Nat.le_self_pow (n := j) (by omega) (gapN j)).trans (by
        have hlt : gapN j ^ j < gapN (j + 1) := by
          rw [gapN_succ hj]
          exact Nat.pow_lt_pow_right (by have := ten_le_gapN j; omega) (by omega)
        omega)
    exact not_tendsto_atTop_of_tendsto_nhds (ht.comp hpred) (gapProb_along_pred_succ hε)
  have hc : IsComparableToAntitone gapProb :=
    IsComparableToAntitone.of_antitone_prob antitone_gapProb
  have hthick : bernoulliProdMeasure gapProb eventThick = 1 :=
    ((thm_monotone hc).out 4 2).mp hnot0
  have hbc : bernoulliProdMeasure gapProb eventBC = 1 :=
    ((thm_monotone hc).out 4 1).mp hnot0
  refine ⟨antitone_gapProb, fun _ hε ↦ gapProb_along_gapN hε,
    fun _ hε ht ↦
      not_tendsto_atTop_of_tendsto_nhds (gapProb_along_gapN hε) (ht.comp tendsto_gapN_atTop),
    fun _ hε ↦ gapProb_along_pred_succ hε, hnot0, hthick, hbc⟩

end GapExample

end Papers.arxiv_2610_39637
