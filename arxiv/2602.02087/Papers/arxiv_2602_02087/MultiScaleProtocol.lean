module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02087.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Scale Meta-Day Protocol and Master Learner (`alg:multiscale_algo`)

This module formalizes the multi-scale meta-day partition and the Master Multi-Scale Algorithm
(`alg:multiscale_algo`) of Kontogiannis, Pollatos, Mertikopoulos, and Panageas, *Efficient Swap
Regret Minimization in Combinatorial Bandits* (`arXiv:2602.02087v1`), under standard Lean axioms.

## Indexing convention

In `arXiv:2602.02087v1`, scales, restart intervals, meta-days, and rounds are 1-indexed:
$k \in \{1, \dots, K\}$, $l \in \{1, \dots, \lceil T / H^k \rceil\}$, $h \in \{1, \dots, H\}$, and
$t \in \{1, \dots, T\}$. Internally we use 0-indexed `Fin` and `ℕ` indices:
- rounds are indexed by `t : Fin T` (representing 1-indexed round $t.1 + 1$),
- in `metaDayStart H k l h`, `metaDayEnd T H k l h`, and `metaDayRounds T H k l h`, the scale
  exponent `k : ℕ` satisfies `1 ≤ k ≤ K`, while interval `l < numIntervals T H k` and meta-day
  `h < H` are 0-indexed,
- in `multiScaleMasterLearner` and `scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H`,
  `k : Fin K` represents scale exponent $k.1 + 1 \in \{1, \dots, K\}$.

## Main declarations

- `Papers.arxiv_2602_02087.numIntervals`, `Papers.arxiv_2602_02087.metaDayStart`,
  `Papers.arxiv_2602_02087.metaDayEnd`, `Papers.arxiv_2602_02087.metaDayRounds`: restart
  interval counts $\lceil T / H^k \rceil$ and round partitions into meta-days.
- `Papers.arxiv_2602_02087.LazyIntervalPolicy`, `Papers.arxiv_2602_02087.uniformMixturePMF`,
  `Papers.arxiv_2602_02087.multiScaleMasterStep`,
  `Papers.arxiv_2602_02087.multiScaleMasterLearner`: abstract lazy scale-learner policies and
  causal replay implementation of the Master Multi-Scale Algorithm.
- `Papers.arxiv_2602_02087.multiScaleBroadcastEst`, `Papers.arxiv_2602_02087.aggTrueReward`,
  `Papers.arxiv_2602_02087.aggEstReward`, `Papers.arxiv_2602_02087.prefixPrevEstRewards`,
  `Papers.arxiv_2602_02087.scaleMetaDayPolicy`,
  `Papers.arxiv_2602_02087.lazyIntervalExternalRegret`: broadcast reward estimates
  $\widetilde{R}_t$, aggregated meta-day vectors $X_{k,l,h}$ and $\widetilde{X}_{k,l,h}$,
  prefix measurability of completed meta-days, active scale-learner policies $p_{k,l,h}$, and
  per-interval lazy external regret.

## Source correspondence

- `3-multi-scale-algorithm.tex:33–90`:
  `numIntervals`, `metaDayStart`, `metaDayEnd`, `metaDayRounds`, `LazyIntervalPolicy`,
  `uniformMixturePMF`, `multiScaleMasterStep`, `multiScaleMasterLearner`,
  `multiScaleBroadcastEst`, `scaleMetaDayPolicy`, `banditStepKernel_multiScaleMasterLearner_eq`,
  `lazyIntervalExternalRegret`.
- `5-combcp.tex:19–20, 33–35` & `appendix.tex:135–147`:
  `aggTrueReward`, `aggTrueReward_succ_scale`, `aggEstReward`, `prefixPrevEstRewards`,
  `aggEstReward_prev_eq_prefixPrevEstRewards`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

/-! ### 1. Multi-Scale Meta-Day Indexing -/

/-- Number of restart intervals $\lceil T / H^k \rceil$ at scale $k$. -/
@[nolint defsWithUnderscore]
def numIntervals (T H k : ℕ) : ℕ :=
  (T + H ^ k - 1) / H ^ k

theorem numIntervals_def (T H k : ℕ) :
    numIntervals T H k = (T + H ^ k - 1) / H ^ k := by rfl

/-- Upper bound $\lceil T / H^k \rceil \le T / H^k + 1$ in $\mathbb{R}$ when $H \ge 1$. -/
theorem cast_numIntervals_le {T H k : ℕ} (hH : 1 ≤ H) :
    (numIntervals T H k : ℝ) ≤ (T : ℝ) / ((H : ℝ) ^ k) + 1 := by
  have hB : (0 : ℝ) < (H : ℝ) ^ k := by positivity
  rw [numIntervals_def, div_add_one hB.ne', le_div_iff₀ hB]
  have hmul_nat : ((T + H ^ k - 1) / H ^ k) * H ^ k ≤ T + H ^ k :=
    (Nat.div_mul_le_self (T + H ^ k - 1) (H ^ k)).trans (Nat.sub_le _ _)
  have hcast : ((((T + H ^ k - 1) / H ^ k) * H ^ k : ℕ) : ℝ) ≤ ((T + H ^ k : ℕ) : ℝ) :=
    Nat.cast_le.mpr hmul_nat
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hcast

/-- Starting round index (0-indexed) of 0-indexed interval `l` and meta-day `h` at scale `k`. -/
@[nolint defsWithUnderscore]
def metaDayStart (H k l h : ℕ) : ℕ :=
  l * H ^ k + h * H ^ (k - 1)

theorem metaDayStart_def (H k l h : ℕ) :
    metaDayStart H k l h = l * H ^ k + h * H ^ (k - 1) := by rfl

/-- Exclusive ending round index (clipped at horizon `T`) of interval `l` and meta-day `h` at
scale `k`. -/
@[nolint defsWithUnderscore]
def metaDayEnd (T H k l h : ℕ) : ℕ :=
  min (l * H ^ k + (h + 1) * H ^ (k - 1)) T

theorem metaDayEnd_def (T H k l h : ℕ) :
    metaDayEnd T H k l h = min (l * H ^ k + (h + 1) * H ^ (k - 1)) T := by rfl

/-- The finite set of rounds `t : Fin T` belonging to interval `l` and meta-day `h` at scale `k`. -/
@[nolint defsWithUnderscore]
def metaDayRounds (T H k l h : ℕ) : Finset (Fin T) :=
  Finset.univ.filter fun t : Fin T ↦
    metaDayStart H k l h ≤ t.1 ∧ t.1 < metaDayEnd T H k l h

theorem metaDayRounds_def (T H k l h : ℕ) :
    metaDayRounds T H k l h =
      Finset.univ.filter fun t : Fin T ↦
        metaDayStart H k l h ≤ t.1 ∧ t.1 < metaDayEnd T H k l h := by rfl

@[simp]
theorem mem_metaDayRounds_iff {T H k l h : ℕ} {t : Fin T} :
    t ∈ metaDayRounds T H k l h ↔
      metaDayStart H k l h ≤ t.1 ∧ t.1 < metaDayEnd T H k l h := by
  simp [metaDayRounds_def]

/-- For every round $t < T$, its scale-$k$ interval index $t / H^k$ is strictly below
`numIntervals T H k`. -/
theorem div_lt_numIntervals {T H k : ℕ} (hH : 1 ≤ H) (t : Fin T) :
    t.1 / H ^ k < numIntervals T H k := by
  rw [numIntervals_def]
  have hB : 0 < H ^ k := pow_pos hH k
  have hlt : t.1 < T := t.2
  have hrew : T + H ^ k - 1 = (T - 1) + H ^ k := by omega
  rw [hrew, Nat.add_div_right _ hB]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

/-- For $H \ge 1$ and $k \ge 1$, the intra-interval meta-day index $(n \bmod H^k) / H^{k-1}$ lies
strictly below $H$. -/
theorem mod_div_lt_base {H : ℕ} (hH : 1 ≤ H) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (n % H ^ k) / H ^ (k - 1) < H := by
  have hA : 0 < H ^ (k - 1) := pow_pos hH (k - 1)
  have hpow : H ^ k = H * H ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  rw [Nat.div_lt_iff_lt_mul hA, ← hpow]
  exact Nat.mod_lt n (pow_pos hH k)

/-- Exact quotient-remainder characterization of membership in `metaDayRounds T H k l h`. -/
theorem mem_metaDayRounds_iff_eq {T H k l h : ℕ} (hH : 1 ≤ H) (hk : 1 ≤ k) (hh : h < H)
    {t : Fin T} :
    t ∈ metaDayRounds T H k l h ↔
      l = t.1 / H ^ k ∧ h = (t.1 % H ^ k) / H ^ (k - 1) := by
  rw [mem_metaDayRounds_iff, metaDayStart_def, metaDayEnd_def, lt_min_iff]
  have hA : 0 < H ^ (k - 1) := pow_pos hH (k - 1)
  have hpow : H ^ k = H * H ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  have hmod_lt : (t.1 % H ^ k) / H ^ (k - 1) < H := mod_div_lt_base hH hk t.1
  have hdecomp : t.1 / H ^ (k - 1) = (t.1 / H ^ k) * H + (t.1 % H ^ k) / H ^ (k - 1) := by
    conv_lhs => rw [← Nat.div_add_mod t.1 (H ^ k)]
    have hmul : H ^ k * (t.1 / H ^ k) = H ^ (k - 1) * ((t.1 / H ^ k) * H) := by
      rw [hpow]
      ring
    rw [hmul, Nat.mul_add_div hA]
  constructor
  · rintro ⟨hlo, hhi, _⟩
    have hlo' : (l * H + h) * H ^ (k - 1) ≤ t.1 := by
      calc (l * H + h) * H ^ (k - 1) = l * H ^ k + h * H ^ (k - 1) := by rw [hpow]; ring
      _ ≤ t.1 := hlo
    have hhi' : t.1 < (l * H + h + 1) * H ^ (k - 1) := by
      calc t.1 < l * H ^ k + (h + 1) * H ^ (k - 1) := hhi
      _ = (l * H + h + 1) * H ^ (k - 1) := by rw [hpow]; ring
    have hdivA : t.1 / H ^ (k - 1) = l * H + h := by
      have h1 : l * H + h ≤ t.1 / H ^ (k - 1) := (Nat.le_div_iff_mul_le hA).mpr hlo'
      have h2 : t.1 / H ^ (k - 1) < l * H + h + 1 := (Nat.div_lt_iff_lt_mul hA).mpr hhi'
      omega
    rw [hdecomp] at hdivA
    have hl : l = t.1 / H ^ k := by
      have hdivH := congr_arg (· / H) hdivA
      have hHpos : 0 < H := hH
      rw [mul_comm (t.1 / H ^ k) H, Nat.mul_add_div hHpos, Nat.div_eq_of_lt hmod_lt, add_zero,
        mul_comm l H, Nat.mul_add_div hHpos, Nat.div_eq_of_lt hh, add_zero] at hdivH
      exact hdivH.symm
    subst hl
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    have hlo' : ((t.1 / H ^ k) * H + (t.1 % H ^ k) / H ^ (k - 1)) * H ^ (k - 1) ≤ t.1 := by
      rw [← hdecomp]
      exact Nat.div_mul_le_self _ _
    have hhi' : t.1 < ((t.1 / H ^ k) * H + (t.1 % H ^ k) / H ^ (k - 1) + 1) * H ^ (k - 1) := by
      rw [← hdecomp]
      exact (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
    refine ⟨?_, ?_, t.2⟩
    · calc (t.1 / H ^ k) * H ^ k + ((t.1 % H ^ k) / H ^ (k - 1)) * H ^ (k - 1)
          = ((t.1 / H ^ k) * H + (t.1 % H ^ k) / H ^ (k - 1)) * H ^ (k - 1) := by rw [hpow]; ring
        _ ≤ t.1 := hlo'
    · calc t.1
          < ((t.1 / H ^ k) * H + (t.1 % H ^ k) / H ^ (k - 1) + 1) * H ^ (k - 1) := hhi'
        _ = (t.1 / H ^ k) * H ^ k + ((t.1 % H ^ k) / H ^ (k - 1) + 1) * H ^ (k - 1) := by
          rw [hpow]; ring

/-- Every round $t$ belongs to its own quotient-remainder meta-day at scale $k$. -/
theorem mem_metaDayRounds_self {T H k : ℕ} (hH : 1 ≤ H) (hk : 1 ≤ k) (t : Fin T) :
    t ∈ metaDayRounds T H k (t.1 / H ^ k) ((t.1 % H ^ k) / H ^ (k - 1)) :=
  (mem_metaDayRounds_iff_eq hH hk (mod_div_lt_base hH hk t.1)).mpr ⟨rfl, rfl⟩

/-- Partition of any sum over `Fin T` across restart intervals `l < numIntervals T H k` and
meta-days `h : Fin H`. -/
theorem sum_univ_eq_sum_metaDayRounds {T H k : ℕ} {β : Type*} [AddCommMonoid β]
    (hH : 1 ≤ H) (hk : 1 ≤ k) (f : Fin T → β) :
    ∑ t : Fin T, f t =
      ∑ l ∈ Finset.range (numIntervals T H k), ∑ h : Fin H,
        ∑ t ∈ metaDayRounds T H k l h.1, f t := by
  classical
  let idxSet : Finset (ℕ × Fin H) := Finset.range (numIntervals T H k) ×ˢ Finset.univ
  have huniv : (Finset.univ : Finset (Fin T)) =
      idxSet.biUnion (fun p ↦ metaDayRounds T H k p.1 p.2.1) := by
    ext t
    simp only [idxSet, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range,
      and_true, true_iff]
    exact ⟨(t.1 / H ^ k, ⟨(t.1 % H ^ k) / H ^ (k - 1), mod_div_lt_base hH hk t.1⟩),
      div_lt_numIntervals hH t, mem_metaDayRounds_self hH hk t⟩
  change ∑ t ∈ (Finset.univ : Finset (Fin T)), f t = _
  rw [huniv, Finset.sum_biUnion, Finset.sum_product]
  rintro ⟨l₁, h₁⟩ _ ⟨l₂, h₂⟩ _ hne
  refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
  obtain ⟨rfl, hh₁⟩ := (mem_metaDayRounds_iff_eq hH hk h₁.2).mp ht₁
  obtain ⟨hl₂, hh₂⟩ := (mem_metaDayRounds_iff_eq hH hk h₂.2).mp ht₂
  ext
  · exact hl₂.symm
  · exact hh₁.trans hh₂.symm

/-- Each meta-day at scale $k$ contains at most $H^{k-1}$ rounds. -/
theorem card_metaDayRounds_le (T H k l h : ℕ) :
    (metaDayRounds T H k l h).card ≤ H ^ (k - 1) := by
  have hle : (metaDayRounds T H k l h).card ≤ (Finset.range (H ^ (k - 1))).card := by
    refine Finset.card_le_card_of_injOn (fun t : Fin T ↦ t.1 - metaDayStart H k l h) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, mem_metaDayRounds_iff, metaDayStart_def, metaDayEnd_def,
        lt_min_iff] at ht
      dsimp only
      rw [Finset.mem_coe, Finset.mem_range, metaDayStart_def]
      have hstep : l * H ^ k + (h + 1) * H ^ (k - 1) =
          (l * H ^ k + h * H ^ (k - 1)) + H ^ (k - 1) := by ring
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, mem_metaDayRounds_iff] at ht₁ ht₂
      dsimp only at heq
      ext
      omega
  simpa using hle

/-- At bottom scale $k = 1$, each active meta-day of round $t$ is the singleton `{t}`. -/
theorem metaDayRounds_scale_one_self {T H : ℕ} (hH : 1 ≤ H) (t : Fin T) :
    metaDayRounds T H 1 (t.1 / H) (t.1 % H) = {t} := by
  ext s
  have hh : t.1 % H < H := Nat.mod_lt t.1 hH
  rw [Finset.mem_singleton, mem_metaDayRounds_iff_eq hH le_rfl hh]
  simp only [pow_one, Nat.sub_self, pow_zero, Nat.div_one]
  constructor
  · rintro ⟨hq, hr⟩
    ext
    rw [← Nat.div_add_mod s.1 H, ← Nat.div_add_mod t.1 H, hq, hr]
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Hierarchical refinement across scales: meta-day $(l, h)$ at scale $k + 1$ equals the disjoint
union of the $H$ meta-days of restart interval $l H + h$ at scale $k$. -/
theorem metaDayRounds_succ_scale {T H k : ℕ} (hH : 1 ≤ H) (hk : 1 ≤ k) (l h : ℕ) :
    metaDayRounds T H (k + 1) l h =
      Finset.univ.biUnion fun h' : Fin H ↦ metaDayRounds T H k (l * H + h) h'.1 := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [mem_metaDayRounds_iff, metaDayStart_def, metaDayEnd_def, lt_min_iff]
  have hpow : H ^ (k + 1) = H ^ k * H := pow_succ H k
  constructor
  · rintro ⟨hlo, hhi, _⟩
    have hA : 0 < H ^ k := pow_pos hH k
    have hdiv : t.1 / H ^ k = l * H + h := by
      have h1 : l * H + h ≤ t.1 / H ^ k := (Nat.le_div_iff_mul_le hA).mpr (by
        calc (l * H + h) * H ^ k = l * H ^ (k + 1) + h * H ^ k := by rw [hpow]; ring
        _ ≤ t.1 := hlo)
      have h2 : t.1 / H ^ k < l * H + h + 1 := (Nat.div_lt_iff_lt_mul hA).mpr (by
        calc t.1 < l * H ^ (k + 1) + (h + 1) * H ^ k := hhi
        _ = (l * H + h + 1) * H ^ k := by rw [hpow]; ring)
      omega
    refine ⟨⟨(t.1 % H ^ k) / H ^ (k - 1), mod_div_lt_base hH hk t.1⟩, ?_⟩
    rw [mem_metaDayRounds_iff_eq hH hk (mod_div_lt_base hH hk t.1)]
    exact ⟨hdiv.symm, rfl⟩
  · rintro ⟨h', ht⟩
    obtain ⟨hl', _⟩ := (mem_metaDayRounds_iff_eq hH hk h'.2).mp ht
    have hdiv : t.1 / H ^ k = l * H + h := hl'.symm
    refine ⟨?_, ?_, t.2⟩
    · calc l * H ^ (k + 1) + h * H ^ k = (l * H + h) * H ^ k := by rw [hpow]; ring
        _ = (t.1 / H ^ k) * H ^ k := by rw [hdiv]
        _ ≤ t.1 := Nat.div_mul_le_self _ _
    · have hA : 0 < H ^ k := pow_pos hH k
      calc t.1 < (t.1 / H ^ k + 1) * H ^ k :=
            (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
        _ = (l * H + h + 1) * H ^ k := by rw [hdiv]
        _ = l * H ^ (k + 1) + (h + 1) * H ^ k := by rw [hpow]; ring

/-- Any interval index `l ≥ numIntervals T H k` lies past horizon `T` and has empty meta-days. -/
theorem metaDayRounds_eq_empty_of_numIntervals_le {T H k l h : ℕ} (hH : 1 ≤ H) (hk : 1 ≤ k)
    (hh : h < H) (hl : numIntervals T H k ≤ l) :
    metaDayRounds T H k l h = ∅ := by
  ext t
  simp only [Finset.notMem_empty, iff_false]
  intro ht
  obtain ⟨rfl, _⟩ := (mem_metaDayRounds_iff_eq hH hk hh).mp ht
  exact not_lt_of_ge hl (div_lt_numIntervals hH t)

/-- Every active scale-$k$ interval index $l < \mathrm{numIntervals}(T, H, k)$ lies below
$\mathrm{numIntervals}(T, H, k + 1) \cdot H$. -/
theorem numIntervals_le_succ_mul {T H k : ℕ} (hH : 1 ≤ H) :
    numIntervals T H k ≤ numIntervals T H (k + 1) * H := by
  by_cases hT : T = 0
  · subst hT
    simp [numIntervals_def, Nat.div_eq_of_lt (Nat.sub_lt (pow_pos hH k) zero_lt_one)]
  · refine Nat.le_of_lt_add_one ?_
    by_contra! hge
    have hlast_lt : (numIntervals T H k - 1) * H ^ k < T := by
      rw [numIntervals_def]
      have hB : 0 < H ^ k := pow_pos hH k
      have hrew : T + H ^ k - 1 = (T - 1) + H ^ k := by omega
      rw [hrew, Nat.add_div_right _ hB]
      simp only [Nat.add_sub_cancel]
      exact (Nat.le_trans (Nat.div_mul_le_self (T - 1) (H ^ k)) (by omega)).trans_lt
        (Nat.sub_lt (Nat.pos_of_ne_zero hT) zero_lt_one)
    let t0 : Fin T := ⟨(numIntervals T H k - 1) * H ^ k, hlast_lt⟩
    have hpos : 1 ≤ numIntervals T H k := by
      have ht : (⟨0, Nat.pos_of_ne_zero hT⟩ : Fin T).1 / H ^ k < numIntervals T H k :=
        div_lt_numIntervals hH ⟨0, Nat.pos_of_ne_zero hT⟩
      omega
    have hdiv_k : t0.1 / H ^ k = numIntervals T H k - 1 :=
      Nat.mul_div_cancel _ (pow_pos hH k)
    have hdiv_succ : t0.1 / H ^ (k + 1) < numIntervals T H (k + 1) :=
      div_lt_numIntervals hH t0
    have hdiv_eq : t0.1 / H ^ (k + 1) = (t0.1 / H ^ k) / H := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv_eq, hdiv_k] at hdiv_succ
    have hlt_mul : numIntervals T H k - 1 < numIntervals T H (k + 1) * H :=
      (Nat.div_lt_iff_lt_mul hH).mp hdiv_succ
    omega

/-! ### 2. Algorithm 1: Master Multi-Scale Bandit Framework -/

/-- An abstract lazy combinatorial learner policy over $H$ meta-days of a single restart
interval: at meta-day $h < H$, its action distribution depends solely on the aggregated reward
estimates received in the preceding meta-days $0, \dots, h - 1$ of the same interval. -/
@[nolint defsWithUnderscore]
abbrev LazyIntervalPolicy {d : ℕ} (A : Finset (Fin d → ℝ)) (H : ℕ) :=
  (h : Fin H) → (Fin h.1 → Fin d → ℝ) → PMF A

private theorem sum_inv_nat_fin {K : ℕ} (hK : 1 ≤ K) :
    ∑ _ : Fin K, ((K : ℝ≥0∞)⁻¹) = 1 := by
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hK)
  simp [ENNReal.mul_inv_cancel hK0 (ENNReal.natCast_ne_top K)]

/-- Uniform mixture $\frac{1}{K} \sum_{k=0}^{K-1} p_k$ of $K \ge 1$ probability mass
functions. -/
@[nolint defsWithUnderscore]
noncomputable def uniformMixturePMF {K : ℕ} {α : Type*} (hK : 1 ≤ K) (ps : Fin K → PMF α) :
    PMF α :=
  (PMF.ofFintype (fun _ : Fin K ↦ (K : ℝ≥0∞)⁻¹) (sum_inv_nat_fin hK)).bind ps

@[simp]
theorem toReal_uniformMixturePMF_apply {K : ℕ} {α : Type*} (hK : 1 ≤ K)
    (ps : Fin K → PMF α) (a : α) :
    (uniformMixturePMF hK ps a).toReal = (K : ℝ)⁻¹ * ∑ k : Fin K, (ps k a).toReal := by
  rw [uniformMixturePMF, PMF.bind_apply, tsum_fintype]
  simp only [PMF.ofFintype_apply, ← Finset.mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun k _ ↦ PMF.apply_ne_top (ps k) a]

/-- Each component `ps k` contributes at least `(1 / K) * ps k a` to `uniformMixturePMF`. -/
theorem inv_mul_le_toReal_uniformMixturePMF_apply {K : ℕ} {α : Type*} (hK : 1 ≤ K)
    (ps : Fin K → PMF α) (k : Fin K) (a : α) :
    (K : ℝ)⁻¹ * (ps k a).toReal ≤ (uniformMixturePMF hK ps a).toReal := by
  rw [toReal_uniformMixturePMF_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg K))
  exact Finset.single_le_sum (f := fun k' : Fin K ↦ (ps k' a).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ k)

/-- If every component `ps k` satisfies `c ≤ (ps k a).toReal`, then so does their uniform mixture.
-/
theorem le_toReal_uniformMixturePMF_of_forall_le {K : ℕ} {α : Type*} (hK : 1 ≤ K)
    {ps : Fin K → PMF α} {a : α} {c : ℝ} (h : ∀ k : Fin K, c ≤ (ps k a).toReal) :
    c ≤ (uniformMixturePMF hK ps a).toReal := by
  rw [toReal_uniformMixturePMF_apply]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hK)
  calc
    c = (K : ℝ)⁻¹ * ∑ _k : Fin K, c := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hK0]
    _ ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, (ps k a).toReal :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ h k)
        (inv_nonneg.mpr (Nat.cast_nonneg K))

/-- Linearity of `coOccurrenceMatrix` over `uniformMixturePMF`. -/
theorem coOccurrenceMatrix_uniformMixturePMF {d K : ℕ} {A : Finset (Fin d → ℝ)}
    (hK : 1 ≤ K) (ps : Fin K → PMF A) :
    coOccurrenceMatrix (uniformMixturePMF hK ps) =
      (K : ℝ)⁻¹ • ∑ k : Fin K, coOccurrenceMatrix (ps k) := by
  ext i j
  simp only [coOccurrenceMatrix_apply, toReal_uniformMixturePMF_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  ring

/-- Causal round-`n` replay step of the Master Multi-Scale Algorithm (independent of the total
horizon $T$): recursively reconstructs the master policies and broadcast pseudo-inverse reward
estimates on past rounds $s < n$, evaluates each scale learner's lazy policy on its completed
meta-days in the current restart interval, and mixes uniformly over the $K$ scales. -/
@[nolint defsWithUnderscore]
noncomputable def multiScaleMasterStep {d : ℕ} {A : Finset (Fin d → ℝ)}
    (K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (n : ℕ) (histA : Fin n → A) (histR : Fin n → ℝ) : PMF A :=
  let pastEst : Fin n → Fin d → ℝ := fun s ↦
    rewardEstimate
      (multiScaleMasterStep K H hK hH scaleAlg s.1 (takePrefix s histA) (takePrefix s histR))
      (histR s) (histA s).1
  uniformMixturePMF hK fun k ↦
    let l := n / H ^ (k.1 + 1)
    let h := (n % H ^ (k.1 + 1)) / H ^ k.1
    scaleAlg k l ⟨h, by simpa using mod_div_lt_base hH (Nat.succ_le_succ (Nat.zero_le k.1)) n⟩
      fun h' ↦ ∑ s ∈ metaDayRounds n H (k.1 + 1) l h'.1, pastEst s
termination_by n
decreasing_by exact s.2

/-- Master Multi-Scale combinatorial bandit learner (`alg:multiscale_algo`) over horizon $T$
with $K \ge 1$ scales and base meta-day factor $H \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def multiScaleMasterLearner {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H) : BanditLearner A T :=
  fun t histA histR ↦ multiScaleMasterStep K H hK hH scaleAlg t.1 histA histR

theorem multiScaleMasterLearner_def {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H) :
    multiScaleMasterLearner T K H hK hH scaleAlg =
      fun t histA histR ↦ multiScaleMasterStep K H hK hH scaleAlg t.1 histA histR := by rfl

@[simp]
theorem multiScaleMasterLearner_apply {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (t : Fin T) (histA : Fin t → A) (histR : Fin t → ℝ) :
    multiScaleMasterLearner T K H hK hH scaleAlg t histA histR =
      multiScaleMasterStep K H hK hH scaleAlg t.1 histA histR := by rfl

/-- Broadcast pseudo-inverse reward estimate $\widetilde{R}_t(\omega) = r_t \Sigma_t^+ M_t$
computed by the master learner at round $t$ along trajectory $\omega$. -/
@[nolint defsWithUnderscore]
noncomputable def multiScaleBroadcastEst {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (R : Fin T → Fin d → ℝ) (ω : Fin T → A) (t : Fin T) : Fin d → ℝ :=
  rewardEstimate
    (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t (takePrefix t ω))
    (dotProduct (R t) (ω t).1) (ω t).1

theorem multiScaleBroadcastEst_def {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (R : Fin T → Fin d → ℝ) (ω : Fin T → A) (t : Fin T) :
    multiScaleBroadcastEst T K H hK hH scaleAlg R ω t =
      rewardEstimate
        (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t (takePrefix t ω))
        (dotProduct (R t) (ω t).1) (ω t).1 := by rfl

/-- Aggregated true reward vector $X_{k, l, h} = \sum_{t \in \mathrm{metaDayRounds}} R_t$ over
interval `l` and meta-day `h` at scale `k`. -/
@[nolint defsWithUnderscore]
def aggTrueReward {d : ℕ} (T H k l h : ℕ) (R : Fin T → Fin d → ℝ) : Fin d → ℝ :=
  ∑ t ∈ metaDayRounds T H k l h, R t

theorem aggTrueReward_def {d : ℕ} (T H k l h : ℕ) (R : Fin T → Fin d → ℝ) :
    aggTrueReward T H k l h R = ∑ t ∈ metaDayRounds T H k l h, R t := by rfl

@[simp]
theorem aggTrueReward_apply {d : ℕ} (T H k l h : ℕ) (R : Fin T → Fin d → ℝ) (i : Fin d) :
    aggTrueReward T H k l h R i = ∑ t ∈ metaDayRounds T H k l h, R t i := by
  simp [aggTrueReward_def]

/-- Inner product with `aggTrueReward` expands as the sum of per-round inner products. -/
theorem dotProduct_aggTrueReward {d : ℕ} (T H k l h : ℕ) (R : Fin T → Fin d → ℝ)
    (x : Fin d → ℝ) :
    dotProduct (aggTrueReward T H k l h R) x =
      ∑ t ∈ metaDayRounds T H k l h, dotProduct (R t) x := by
  rw [aggTrueReward_def, sum_dotProduct]

/-- Scale-refinement identity $X_{k+1, l, h} = \sum_{h' : \mathrm{Fin}\,H} X_{k, l H + h, h'}$. -/
theorem aggTrueReward_succ_scale {d : ℕ} {T H k : ℕ} (hH : 1 ≤ H) (hk : 1 ≤ k)
    (l h : ℕ) (R : Fin T → Fin d → ℝ) :
    aggTrueReward T H (k + 1) l h R =
      ∑ h' : Fin H, aggTrueReward T H k (l * H + h) h'.1 R := by
  rw [aggTrueReward_def, metaDayRounds_succ_scale hH hk l h, Finset.sum_biUnion]
  · rfl
  · intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
    obtain ⟨_, hh₁⟩ := (mem_metaDayRounds_iff_eq hH hk h₁.2).mp ht₁
    obtain ⟨_, hh₂⟩ := (mem_metaDayRounds_iff_eq hH hk h₂.2).mp ht₂
    ext
    exact hh₁.trans hh₂.symm

/-- `aggTrueReward` vanishes on intervals past `numIntervals T H k`. -/
theorem aggTrueReward_eq_zero_of_numIntervals_le {d : ℕ} {T H k l h : ℕ}
    (hH : 1 ≤ H) (hk : 1 ≤ k) (hh : h < H) (hl : numIntervals T H k ≤ l)
    (R : Fin T → Fin d → ℝ) :
    aggTrueReward T H k l h R = 0 := by
  rw [aggTrueReward_def, metaDayRounds_eq_empty_of_numIntervals_le hH hk hh hl, Finset.sum_empty]

/-- For a valid reward sequence and any $M \in A$, $0 \le X_{k,l,h} \cdot M \le H^{k-1}$. -/
theorem dotProduct_aggTrueReward_bounds {d T H k l h : ℕ} {A : Finset (Fin d → ℝ)}
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) {M : Fin d → ℝ} (hM : M ∈ A) :
    0 ≤ dotProduct (aggTrueReward T H k l h R) M ∧
      dotProduct (aggTrueReward T H k l h R) M ≤ ((H : ℝ) ^ (k - 1)) := by
  rw [dotProduct_aggTrueReward]
  refine ⟨Finset.sum_nonneg fun t _ ↦ hR.nonneg t hM, ?_⟩
  calc
    ∑ t ∈ metaDayRounds T H k l h, dotProduct (R t) M
      ≤ ∑ _t ∈ metaDayRounds T H k l h, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ hR.le_one t hM
    _ = ((metaDayRounds T H k l h).card : ℝ) := by simp
    _ ≤ ((H ^ (k - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (card_metaDayRounds_le T H k l h)
    _ = (H : ℝ) ^ (k - 1) := by simp

/-- Aggregated broadcast reward estimate $\widetilde{X}_{k, l, h}(\omega)$ over interval `l` and
meta-day `h` at scale `k`. -/
@[nolint defsWithUnderscore]
noncomputable def aggEstReward {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (k l h : ℕ) (R : Fin T → Fin d → ℝ) (ω : Fin T → A) : Fin d → ℝ :=
  ∑ t ∈ metaDayRounds T H k l h, multiScaleBroadcastEst T K H hK hH scaleAlg R ω t

theorem aggEstReward_def {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (k l h : ℕ) (R : Fin T → Fin d → ℝ) (ω : Fin T → A) :
    aggEstReward T K H hK hH scaleAlg k l h R ω =
      ∑ t ∈ metaDayRounds T H k l h, multiScaleBroadcastEst T K H hK hH scaleAlg R ω t := by rfl

@[simp]
theorem aggEstReward_apply {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (k l h : ℕ) (R : Fin T → Fin d → ℝ) (ω : Fin T → A) (i : Fin d) :
    aggEstReward T K H hK hH scaleAlg k l h R ω i =
      ∑ t ∈ metaDayRounds T H k l h, multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i := by
  simp [aggEstReward_def]

/-- Prefix-reconstructed aggregated reward estimates of all completed meta-days $h' < h$ in
interval `l` at scale `k` computed purely from a strict trajectory prefix `Fin t → A` prior to
round `t`. -/
@[nolint defsWithUnderscore]
noncomputable def prefixPrevEstRewards {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (R : Fin T → Fin d → ℝ) (k l h : ℕ) (t : Fin T) (hist : Fin t → A) :
    Fin h → Fin d → ℝ :=
  fun h' ↦
    ∑ s ∈ metaDayRounds t.1 H k l h'.1,
      rewardEstimate
        (multiScaleMasterStep K H hK hH scaleAlg s.1 (takePrefix s hist)
          (fun i : Fin s.1 ↦
            dotProduct (R ⟨i.1, lt_trans i.2 (lt_trans s.2 t.2)⟩)
              (hist ⟨i.1, lt_trans i.2 s.2⟩).1))
        (dotProduct (R ⟨s.1, lt_trans s.2 t.2⟩) (hist s).1)
        (hist s).1

/-- Every completed meta-day $h' < h$ in the same restart interval `l` lies strictly before any
round $t \ge \mathrm{metaDayStart}(H, k, l, h)$, so its aggregated estimate $\widetilde{X}_{k,l,h'}$
depends solely on `takePrefix t ω`. -/
theorem aggEstReward_prev_eq_prefixPrevEstRewards {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (R : Fin T → Fin d → ℝ) {k l h : ℕ} (_hk : 1 ≤ k) {t : Fin T}
    (ht : metaDayStart H k l h ≤ t.1) (ω : Fin T → A) :
    (fun h' : Fin h ↦ aggEstReward T K H hK hH scaleAlg k l h'.1 R ω) =
      prefixPrevEstRewards K H hK hH scaleAlg R k l h t (takePrefix t ω) := by
  ext h' i
  rw [aggEstReward_apply]
  simp only [prefixPrevEstRewards, Finset.sum_apply]
  have h_end_le : l * H ^ k + (h'.1 + 1) * H ^ (k - 1) ≤ t.1 := by
    have hh' : h'.1 + 1 ≤ h := h'.2
    have hmul : (h'.1 + 1) * H ^ (k - 1) ≤ h * H ^ (k - 1) :=
      Nat.mul_le_mul_right (H ^ (k - 1)) hh'
    rw [metaDayStart_def] at ht
    omega
  symm
  refine Finset.sum_bij (fun (s : Fin t.1) _ ↦ (⟨s.1, lt_trans s.2 t.2⟩ : Fin T)) ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_metaDayRounds_iff, metaDayEnd_def, lt_min_iff] at hs ⊢
    exact ⟨hs.1, hs.2.1, lt_trans s.2 t.2⟩
  · intro s₁ _ s₂ _ heq
    injection heq with hval
    exact Fin.ext hval
  · intro u hu
    rw [mem_metaDayRounds_iff, metaDayEnd_def, lt_min_iff] at hu
    have hu_lt : u.1 < t.1 := lt_of_lt_of_le hu.2.1 h_end_le
    refine ⟨⟨u.1, hu_lt⟩, ?_, by ext; rfl⟩
    rw [mem_metaDayRounds_iff, metaDayEnd_def, lt_min_iff]
    exact ⟨hu.1, hu.2.1, hu_lt⟩
  · intro s _
    rw [multiScaleBroadcastEst_def]
    simp only [banditStepKernel_apply, multiScaleMasterLearner_apply, takePrefix_apply]
    congr 2
    ext j
    simp [takePrefix_apply]

/-- Meta-day policy $p_{k, l, h}(\omega)$ of scale learner `k` on restart interval `l` and
meta-day `h`. -/
@[nolint defsWithUnderscore]
noncomputable def scaleMetaDayPolicy {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) (ω : Fin T → A) : PMF A :=
  scaleAlg k l h fun h' ↦ aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h'.1 R ω

theorem scaleMetaDayPolicy_def {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) (ω : Fin T → A) :
    scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω =
      scaleAlg k l h fun h' ↦ aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h'.1 R ω := by rfl

/-- Prefix measurability of `scaleMetaDayPolicy`: at any round $t$ in or after meta-day $(l, h)$
at scale $k.1 + 1$, $p_{k, l, h}(\omega)$ is determined solely by `takePrefix t ω`. -/
theorem scaleMetaDayPolicy_eq_of_metaDayStart_le {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) {t : Fin T}
    (ht : metaDayStart H (k.1 + 1) l h.1 ≤ t.1) (ω : Fin T → A) :
    scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω =
      scaleAlg k l h
        (prefixPrevEstRewards K H hK hH scaleAlg R (k.1 + 1) l h.1 t (takePrefix t ω)) := by
  rw [scaleMetaDayPolicy_def,
    aggEstReward_prev_eq_prefixPrevEstRewards K H hK hH scaleAlg R
      (Nat.succ_le_succ (Nat.zero_le k.1)) ht ω]

/-- Master mixture decomposition along a trajectory: at every round $t$, the master step kernel
equals the uniform mixture over $k \in \mathrm{Fin}\,K$ of the active meta-day policies
$p_{k, l_k(t), h_k(t)}(\omega)$, each of which is constant throughout its meta-day. -/
theorem banditStepKernel_multiScaleMasterLearner_eq {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (R : Fin T → Fin d → ℝ) (t : Fin T) (ω : Fin T → A) :
    banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t (takePrefix t ω) =
      uniformMixturePMF hK fun k ↦
        scaleMetaDayPolicy K H hK hH scaleAlg R k
          (t.1 / H ^ (k.1 + 1))
          ⟨(t.1 % H ^ (k.1 + 1)) / H ^ k.1,
            by simpa using mod_div_lt_base hH (Nat.succ_le_succ (Nat.zero_le k.1)) t.1⟩
          ω := by
  rw [banditStepKernel_apply, multiScaleMasterLearner_apply, multiScaleMasterStep]
  congr 1
  ext k a
  have hk1 : 1 ≤ k.1 + 1 := Nat.succ_le_succ (Nat.zero_le k.1)
  have ht_mem : t ∈ metaDayRounds T H (k.1 + 1) (t.1 / H ^ (k.1 + 1))
      ((t.1 % H ^ (k.1 + 1)) / H ^ k.1) := by
    simpa using mem_metaDayRounds_self hH hk1 t
  have ht_start : metaDayStart H (k.1 + 1) (t.1 / H ^ (k.1 + 1))
      ((t.1 % H ^ (k.1 + 1)) / H ^ k.1) ≤ t.1 :=
    (mem_metaDayRounds_iff.mp ht_mem).1
  rw [scaleMetaDayPolicy_eq_of_metaDayStart_le K H hK hH scaleAlg R k _ _ ht_start ω]
  refine congr_arg
    (fun f ↦
      (scaleAlg k (t.1 / H ^ (k.1 + 1))
        ⟨(t.1 % H ^ (k.1 + 1)) / H ^ k.1,
          by simpa using mod_div_lt_base hH (Nat.succ_le_succ (Nat.zero_le k.1)) t.1⟩ f) a) ?_
  ext h' i
  simp only [prefixPrevEstRewards, Finset.sum_apply, takePrefix_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 2
  ext j
  simp [takePrefix_apply]

/-- Expected external regret of the $(k, l)$ lazy interval learner over its $H$ meta-days under
the trajectory distribution induced by the Master Multi-Scale Algorithm. -/
@[nolint defsWithUnderscore]
noncomputable def lazyIntervalExternalRegret {d : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (k : Fin K) (l : ℕ) (R : Fin T → Fin d → ℝ) : ℝ :=
  A.sup' hA (fun Mstar ↦ ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar) -
    ∑ ω : Fin T → A,
      (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
        ∑ h : Fin H, ∑ M : A,
          (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
            dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1

theorem lazyIntervalExternalRegret_def {d : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (k : Fin K) (l : ℕ) (R : Fin T → Fin d → ℝ) :
    lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R =
      A.sup' hA (fun Mstar ↦
          ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar) -
        ∑ ω : Fin T → A,
          (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
            ∑ h : Fin H, ∑ M : A,
              (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
                dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 := by rfl

end Papers.arxiv_2602_02087
