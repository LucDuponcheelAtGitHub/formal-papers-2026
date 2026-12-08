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

public import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.BoundedPrimeGaps.PrimeProducingChain
public import Papers.arxiv_2610_39637.Defs

/-!
# Ordered Sumsets in the Primes with Shifted Prime Summands

This module formalizes Section 13 (`sections/integers_B.tex`) of Shisheng Li
and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), resolving Conjecture 4.5 of Kra, Moreira, Richter, and Robertson (2024)
together with its general integer-shift extension from the Tao–Ziegler prime-producing chain
theorem (`Nat.tao_ziegler_exists_primeProducing_chain`):

* Given a strictly increasing prime-producing chain `h : ℕ → ℕ` and arbitrary shifts `s, t : ℤ`,
  define the translated differences `chainShift h s t i = (h i : ℤ) - (h 0 : ℤ) + t - s` and the
  simultaneous prime witness pools
  `primeShiftWitnessSet h s t k = {m ≥ 1 | m + t ∈ ℙ ∧ ∀ i ≤ k, m + s + β_i ∈ ℙ}`.
* Each witness pool `primeShiftWitnessSet h s t k` is infinite (`infinite_primeShiftWitnessSet`),
  allowing an inductive interlacing `0 < β_{i_0} < c_0 < β_{i_1} < c_1 < ⋯` with `c_j ∈ M_{i_j}`.
* Taking `B = {β_{i_j}}` and `C = {c_j}` proves `thm_c45`, specialized at
  `(s, t) = (0, 1)` to `conjecture_4_5` and at `(s, t) = (1, 1)` to
  `thm_c45_shifted`.

## Main declarations

* `Papers.arxiv_2610_39637.chainShift`, `Papers.arxiv_2610_39637.primeShiftWitnessSet`,
  `Papers.arxiv_2610_39637.infinite_primeShiftWitnessSet`: translated chain shifts `β_i` and
  infinitude of the simultaneous prime witness pools `M_k`.
* `Papers.arxiv_2610_39637.exists_ordered_prime_sumset_of_chain`: interlacing construction from
  any strictly increasing prime-producing chain.
* `Papers.arxiv_2610_39637.thm_c45`: general integer-shift ordered prime sumset theorem.
* `Papers.arxiv_2610_39637.conjecture_4_5`: positive resolution of Conjecture 4.5 (`s = 0`,
  `t = 1`).
* `Papers.arxiv_2610_39637.thm_c45_shifted`: ordered sumset inside `ℙ - 1` (`s = 1`, `t = 1`).

## Source correspondence

* `sections/integers_B.tex` (Section 13, lines 1080–1156):
  * Conjecture 4.5 (lines 1084–1088): `conjecture_4_5`.
  * Theorem 13.1 (lines 1101–1125): `chainShift`, `primeShiftWitnessSet`,
    `infinite_primeShiftWitnessSet`, `exists_ordered_prime_sumset_of_chain`, `thm_c45`,
    `conjecture_4_5`, `thm_c45_shifted`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2610_39637

section ChainInterlacing

/-- Translated chain entries `β_i = h_i - h_0 + t - s` associated to a sequence `h : ℕ → ℕ` and
integer shifts `s, t : ℤ`. -/
@[expose]
def chainShift (h : ℕ → ℕ) (s t : ℤ) (i : ℕ) : ℤ :=
  (h i : ℤ) - (h 0 : ℤ) + t - s

lemma chainShift_def (h : ℕ → ℕ) (s t : ℤ) (i : ℕ) :
    chainShift h s t i = (h i : ℤ) - (h 0 : ℤ) + t - s :=
  rfl

/-- If `h : ℕ → ℕ` is strictly increasing, then `chainShift h s t : ℕ → ℤ` is strictly
increasing. -/
theorem strictMono_chainShift {h : ℕ → ℕ} (hh : StrictMono h) (s t : ℤ) :
    StrictMono (chainShift h s t) := by
  intro i j hij
  have hlt : h i < h j := hh hij
  rw [chainShift_def, chainShift_def]
  omega

/-- Every strictly increasing sequence `h : ℕ → ℕ` has arbitrarily large positive shifted values
`chainShift h s t i`. -/
theorem exists_nat_lt_chainShift {h : ℕ → ℕ} (hh : StrictMono h) (s t : ℤ) (c : ℕ) :
    ∃ i : ℕ, ∃ b : ℕ, c < b ∧ (b : ℤ) = chainShift h s t i := by
  let idx0 : ℕ := c + t.natAbs + s.natAbs + h 0 + 1
  have hid : c + t.natAbs + s.natAbs + h 0 + 1 ≤ h idx0 := hh.id_le idx0
  have hgt : (c : ℤ) < chainShift h s t idx0 := by
    rw [chainShift_def]
    omega
  have hnn : 0 ≤ chainShift h s t idx0 := by omega
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hnn
  refine ⟨idx0, b, ?_, hb.symm⟩
  have hcb : (c : ℤ) < (b : ℤ) := hb ▸ hgt
  exact Int.lt_of_ofNat_lt_ofNat hcb

/-- The simultaneous prime witness pool
`M_k = {m ∈ ℕ_{≥ 1} | m + t ∈ ℙ ∧ ∀ i ≤ k, m + s + β_i ∈ ℙ}` at stage `k`. -/
@[expose]
def primeShiftWitnessSet (h : ℕ → ℕ) (s t : ℤ) (k : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ ((m : ℤ) + t) ∈ primeIntSet ∧
    ∀ i : ℕ, i ≤ k → ((m : ℤ) + s + chainShift h s t i) ∈ primeIntSet}

lemma primeShiftWitnessSet_def (h : ℕ → ℕ) (s t : ℤ) (k : ℕ) :
    primeShiftWitnessSet h s t k =
      {m : ℕ | 1 ≤ m ∧ ((m : ℤ) + t) ∈ primeIntSet ∧
        ∀ i : ℕ, i ≤ k → ((m : ℤ) + s + chainShift h s t i) ∈ primeIntSet} :=
  rfl

@[simp, grind =]
lemma mem_primeShiftWitnessSet_iff {h : ℕ → ℕ} {s t : ℤ} {k m : ℕ} :
    m ∈ primeShiftWitnessSet h s t k ↔
      1 ≤ m ∧ ((m : ℤ) + t) ∈ primeIntSet ∧
        ∀ i : ℕ, i ≤ k → ((m : ℤ) + s + chainShift h s t i) ∈ primeIntSet :=
  Iff.rfl

/-- If every initial segment of `h : ℕ → ℕ` is prime-producing, then `primeShiftWitnessSet h s t k`
is infinite for every `k : ℕ`. -/
theorem infinite_primeShiftWitnessSet {h : ℕ → ℕ}
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) (k : ℕ) :
    (primeShiftWitnessSet h s t k).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  have htuple := Nat.isPrimeProducingTuple_iff_forall_exists_gt.mp (hpp (k + 1))
  obtain ⟨n, hna, hnprime⟩ := htuple (a + t.natAbs + h 0 + 1)
  have hm_int_gt : (a : ℤ) < (n : ℤ) + (h 0 : ℤ) - t := by omega
  have hm_int_pos : 1 ≤ (n : ℤ) + (h 0 : ℤ) - t := by omega
  obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (n : ℤ) + (h 0 : ℤ) - t)
  have hm1 : 1 ≤ m := by omega
  have ham : a < m := by omega
  refine ⟨m, ?_, ham⟩
  rw [mem_primeShiftWitnessSet_iff]
  refine ⟨hm1, ?_, ?_⟩
  · rw [mem_primeIntSet_iff]
    refine ⟨n + h 0, hnprime ⟨0, Nat.succ_pos k⟩, ?_⟩
    push_cast
    omega
  · intro i hi
    rw [mem_primeIntSet_iff]
    refine ⟨n + h i, hnprime ⟨i, Nat.lt_succ_of_le hi⟩, ?_⟩
    rw [chainShift_def]
    push_cast
    omega

private lemma exists_witness_gt_chainShift {h : ℕ → ℕ}
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) (i : ℕ) :
    ∃ m : ℕ, m ∈ primeShiftWitnessSet h s t i ∧ chainShift h s t i < (m : ℤ) := by
  have hinf := infinite_primeShiftWitnessSet hpp s t i
  obtain ⟨m, hm, hgt⟩ := hinf.exists_gt (chainShift h s t i).natAbs
  refine ⟨m, hm, ?_⟩
  have habs : chainShift h s t i ≤ ((chainShift h s t i).natAbs : ℤ) := Int.le_natAbs
  have hlt : ((chainShift h s t i).natAbs : ℤ) < (m : ℤ) := by exact_mod_cast hgt
  omega

private noncomputable def nextChainIdx {h : ℕ → ℕ} (hh : StrictMono h) (s t : ℤ) (c : ℕ) : ℕ :=
  (exists_nat_lt_chainShift hh s t c).choose

private lemma nextChainIdx_spec {h : ℕ → ℕ} (hh : StrictMono h) (s t : ℤ) (c : ℕ) :
    ∃ b : ℕ, c < b ∧ (b : ℤ) = chainShift h s t (nextChainIdx hh s t c) :=
  (exists_nat_lt_chainShift hh s t c).choose_spec

private lemma lt_chainShift_nextChainIdx {h : ℕ → ℕ} (hh : StrictMono h) (s t : ℤ) (c : ℕ) :
    (c : ℤ) < chainShift h s t (nextChainIdx hh s t c) := by
  obtain ⟨b, hcb, hb⟩ := nextChainIdx_spec hh s t c
  rw [← hb]
  exact_mod_cast hcb

private noncomputable def pickWitnessC {h : ℕ → ℕ}
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) (i : ℕ) : ℕ :=
  (exists_witness_gt_chainShift hpp s t i).choose

private lemma pickWitnessC_spec {h : ℕ → ℕ}
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) (i : ℕ) :
    pickWitnessC hpp s t i ∈ primeShiftWitnessSet h s t i ∧
      chainShift h s t i < (pickWitnessC hpp s t i : ℤ) :=
  (exists_witness_gt_chainShift hpp s t i).choose_spec

private noncomputable def interlaceIdx {h : ℕ → ℕ} (hh : StrictMono h)
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) : ℕ → ℕ
  | 0 => nextChainIdx hh s t 0
  | j + 1 => nextChainIdx hh s t (pickWitnessC hpp s t (interlaceIdx hh hpp s t j))

private noncomputable def witnessSeqC {h : ℕ → ℕ} (hh : StrictMono h)
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) (j : ℕ) : ℕ :=
  pickWitnessC hpp s t (interlaceIdx hh hpp s t j)

private lemma interlace_bounds {h : ℕ → ℕ} (hh : StrictMono h)
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) (j : ℕ) :
    chainShift h s t (interlaceIdx hh hpp s t j) < (witnessSeqC hh hpp s t j : ℤ) ∧
      (witnessSeqC hh hpp s t j : ℤ) < chainShift h s t (interlaceIdx hh hpp s t (j + 1)) :=
  ⟨(pickWitnessC_spec hpp s t _).2, lt_chainShift_nextChainIdx hh s t _⟩

private lemma exists_pos_nat_chainShift_interlaceIdx {h : ℕ → ℕ} (hh : StrictMono h)
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) (j : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ (b : ℤ) = chainShift h s t (interlaceIdx hh hpp s t j) := by
  cases j with
  | zero =>
    obtain ⟨b, hb, hbeq⟩ := nextChainIdx_spec hh s t 0
    exact ⟨b, hb, hbeq⟩
  | succ j =>
    obtain ⟨b, hcb, hbeq⟩ := nextChainIdx_spec hh s t (witnessSeqC hh hpp s t j)
    exact ⟨b, by omega, hbeq⟩

private lemma strictMono_chainShift_interlaceIdx {h : ℕ → ℕ} (hh : StrictMono h)
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) :
    StrictMono (fun j : ℕ ↦ chainShift h s t (interlaceIdx hh hpp s t j)) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hbounds := interlace_bounds hh hpp s t j
  exact hbounds.1.trans hbounds.2

private lemma strictMono_witnessSeqC {h : ℕ → ℕ} (hh : StrictMono h)
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) :
    StrictMono (witnessSeqC hh hpp s t) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have h1 := interlace_bounds hh hpp s t j
  have h2 := interlace_bounds hh hpp s t (j + 1)
  have hlt : (witnessSeqC hh hpp s t j : ℤ) < (witnessSeqC hh hpp s t (j + 1) : ℤ) :=
    h1.2.trans h2.1
  exact Int.lt_of_ofNat_lt_ofNat hlt

/-- **Interlacing ordered prime sumset construction from a prime-producing chain**: if `h : ℕ → ℕ`
is strictly increasing and every initial `k`-tuple of `h` is prime-producing, then for all integers
`s, t : ℤ` there exist infinite sets `B, C ⊆ ℕ_{≥ 1}` with `C + t ⊆ ℙ` and `b + c + s ∈ ℙ` whenever
`b ∈ B`, `c ∈ C`, and `b < c`. -/
theorem exists_ordered_prime_sumset_of_chain {h : ℕ → ℕ} (hh : StrictMono h)
    (hpp : ∀ k : ℕ, Nat.IsPrimeProducingTuple (fun i : Fin k ↦ h i)) (s t : ℤ) :
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧ (∀ c ∈ C, 1 ≤ c) ∧
      (∀ c ∈ C, ((c : ℤ) + t) ∈ primeIntSet) ∧
      ∀ b ∈ B, ∀ c ∈ C, b < c → ((b : ℤ) + c + s) ∈ primeIntSet := by
  let bSeq : ℕ → ℕ := fun j ↦ (exists_pos_nat_chainShift_interlaceIdx hh hpp s t j).choose
  have hbSeq_spec : ∀ j : ℕ,
      1 ≤ bSeq j ∧ (bSeq j : ℤ) = chainShift h s t (interlaceIdx hh hpp s t j) :=
    fun j ↦ (exists_pos_nat_chainShift_interlaceIdx hh hpp s t j).choose_spec
  have hbSeq_mono : StrictMono bSeq := by
    intro i j hij
    have hlt := strictMono_chainShift_interlaceIdx hh hpp s t hij
    have hlt_int : (bSeq i : ℤ) < (bSeq j : ℤ) := by
      rw [(hbSeq_spec i).2, (hbSeq_spec j).2]
      exact hlt
    exact Int.lt_of_ofNat_lt_ofNat hlt_int
  let cSeq : ℕ → ℕ := witnessSeqC hh hpp s t
  have hcSeq_mono : StrictMono cSeq := strictMono_witnessSeqC hh hpp s t
  refine ⟨Set.range bSeq, Set.range cSeq,
    Set.infinite_range_of_injective hbSeq_mono.injective,
    Set.infinite_range_of_injective hcSeq_mono.injective, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (hbSeq_spec j).1
  · rintro _ ⟨j, rfl⟩
    exact (mem_primeShiftWitnessSet_iff.mp (pickWitnessC_spec hpp s t _).1).1
  · rintro _ ⟨j, rfl⟩
    exact (mem_primeShiftWitnessSet_iff.mp (pickWitnessC_spec hpp s t _).1).2.1
  · rintro _ ⟨l, rfl⟩ _ ⟨j, rfl⟩ hlt
    have hlj : l ≤ j := by
      by_contra hnot
      have hsucc : j + 1 ≤ l := by omega
      have hmono_le :
          chainShift h s t (interlaceIdx hh hpp s t (j + 1)) ≤
            chainShift h s t (interlaceIdx hh hpp s t l) :=
        (strictMono_chainShift_interlaceIdx hh hpp s t).monotone hsucc
      have hc_lt := (interlace_bounds hh hpp s t j).2
      have hbl_eq := (hbSeq_spec l).2
      have hlt_int : (bSeq l : ℤ) < (cSeq j : ℤ) := by exact_mod_cast hlt
      dsimp only [cSeq] at hlt_int
      omega
    have hidx_le : interlaceIdx hh hpp s t l ≤ interlaceIdx hh hpp s t j :=
      (strictMono_chainShift hh s t).le_iff_le.mp
        ((strictMono_chainShift_interlaceIdx hh hpp s t).monotone hlj)
    have hmem :=
      (mem_primeShiftWitnessSet_iff.mp (pickWitnessC_spec hpp s t _).1).2.2 _ hidx_le
    rw [(hbSeq_spec l).2]
    have hsum_eq :
        chainShift h s t (interlaceIdx hh hpp s t l) + (cSeq j : ℤ) + s =
          (pickWitnessC hpp s t (interlaceIdx hh hpp s t j) : ℤ) + s +
            chainShift h s t (interlaceIdx hh hpp s t l) := by
      dsimp only [cSeq, witnessSeqC]
      ring
    rwa [hsum_eq]

end ChainInterlacing

section MainTheorems

/-- **Ordered Sumsets in the Primes with Arbitrary Shifts**: for all integers `s, t : ℤ`, there
exist infinite sets `B, C ⊆ ℕ_{≥ 1}` such that `C + t ⊆ ℙ` and `b + c + s ∈ ℙ` for all `b ∈ B` and
`c ∈ C` with `b < c`. -/
theorem thm_c45 (s t : ℤ) :
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧ (∀ c ∈ C, 1 ≤ c) ∧
      (∀ c ∈ C, ((c : ℤ) + t) ∈ primeIntSet) ∧
      ∀ b ∈ B, ∀ c ∈ C, b < c → ((b : ℤ) + c + s) ∈ primeIntSet := by
  obtain ⟨h, hh_mono, hh_chain⟩ := Nat.tao_ziegler_exists_primeProducing_chain
  exact exists_ordered_prime_sumset_of_chain hh_mono hh_chain s t

/-- **Resolution of Conjecture 4.5** (Kra, Moreira, Richter, and Robertson 2024): there exist
infinite subsets `B, C ⊆ posNatSet` with `c + 1 ∈ primeNatSet` for all `c ∈ C` (`C ⊆ ℙ - 1`) such
that `{b + c | b ∈ B, c ∈ C, b < c} ⊆ primeNatSet`. -/
theorem conjecture_4_5 :
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ B ⊆ posNatSet ∧ C ⊆ posNatSet ∧
      (∀ c ∈ C, c + 1 ∈ primeNatSet) ∧
      {x : ℕ | ∃ b ∈ B, ∃ c ∈ C, b < c ∧ x = b + c} ⊆ primeNatSet := by
  obtain ⟨B, C, hB_inf, hC_inf, hB_pos, hC_pos, hCt, hBC⟩ := thm_c45 0 1
  refine ⟨B, C, hB_inf, hC_inf,
    fun b hb ↦ mem_posNatSet_iff.mpr (hB_pos b hb),
    fun c hc ↦ mem_posNatSet_iff.mpr (hC_pos c hc),
    fun c hc ↦ ?_, ?_⟩
  · obtain ⟨p, hp, hpeq⟩ := mem_primeIntSet_iff.mp (hCt c hc)
    have hpc : p = c + 1 := by omega
    exact mem_primeNatSet_iff.mpr (hpc ▸ hp)
  · rintro _ ⟨b, hb, c, hc, hbc, rfl⟩
    obtain ⟨p, hp, hpeq⟩ := mem_primeIntSet_iff.mp (hBC b hb c hc hbc)
    have hpc : p = b + c := by omega
    exact mem_primeNatSet_iff.mpr (hpc ▸ hp)

/-- **Shifted Ordered Prime Sumset in `ℙ - 1`** (`s = 1`, `t = 1`): there exist infinite subsets
`B, C ⊆ posNatSet` such that `C ⊆ {n : ℕ | n + 1 ∈ primeNatSet}` and
`{b + c | b ∈ B, c ∈ C, b < c} ⊆ {n : ℕ | n + 1 ∈ primeNatSet}`. -/
theorem thm_c45_shifted :
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ B ⊆ posNatSet ∧ C ⊆ posNatSet ∧
      C ⊆ {n : ℕ | n + 1 ∈ primeNatSet} ∧
      {x : ℕ | ∃ b ∈ B, ∃ c ∈ C, b < c ∧ x = b + c} ⊆ {n : ℕ | n + 1 ∈ primeNatSet} := by
  obtain ⟨B, C, hB_inf, hC_inf, hB_pos, hC_pos, hCt, hBC⟩ := thm_c45 1 1
  refine ⟨B, C, hB_inf, hC_inf,
    fun b hb ↦ mem_posNatSet_iff.mpr (hB_pos b hb),
    fun c hc ↦ mem_posNatSet_iff.mpr (hC_pos c hc),
    fun c hc ↦ ?_, ?_⟩
  · obtain ⟨p, hp, hpeq⟩ := mem_primeIntSet_iff.mp (hCt c hc)
    have hpc : p = c + 1 := by omega
    exact mem_primeNatSet_iff.mpr (hpc ▸ hp)
  · rintro _ ⟨b, hb, c, hc, hbc, rfl⟩
    obtain ⟨p, hp, hpeq⟩ := mem_primeIntSet_iff.mp (hBC b hb c hc hbc)
    have hpc : p = b + c + 1 := by omega
    exact mem_primeNatSet_iff.mpr (hpc ▸ hp)

end MainTheorems

end Papers.arxiv_2610_39637
