module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
   Companion mechanization note: incorporates definitions presented in arXiv:2610.16323 from Jeremy Tan's Redhill Lean 4 library (https://github.com/Parcly-Taxel/Redhill; Copyright (c) 2026 Jeremy Tan, MIT / Apache-2.0).
-/

public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.Coprime.Basic
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import Mathlib.RingTheory.Int.Basic

/-!
# Subsum Conditions, Subsum Blocks, and Block Contraction

This module develops the combinatorial nondegeneracy conditions governing higher-arity variants of
the Masser–Oesterlé $abc$-conjecture for integer $n$-tuples
$a = (a_1, \dots, a_n) \in \mathbb{Z}^n$: the classical subsum condition
(`DiophantineQuality.SSC`), pairwise coprimality (`DiophantineQuality.PairwiseCoprime`), and
Hölzl, Kleine, and Stephan's $\{-1, 0, 1\}$-weighted subsum blocks
(`DiophantineQuality.IsSubsumBlock`) and strong subsum condition
(`DiophantineQuality.StrongSSC`), together with subsum-block contraction
(`DiophantineQuality.tupReduce`) and magnitude dominance criteria.

## Main declarations

* `DiophantineQuality.SSC`, `DiophantineQuality.ssc_def`,
  `DiophantineQuality.ssc_iff_eq_empty_or_eq_univ`,
  `DiophantineQuality.sum_eq_zero_and_ssc_iff_isNondegenerateHomogeneousSolution`,
  `DiophantineQuality.SSC.entry_ne_zero`, `DiophantineQuality.ssc_neg_iff`,
  `DiophantineQuality.ssc_comp_equiv_iff`: the subsum condition (no nonempty proper coordinate
  subset sums to zero), its equivalence on zero-sum tuples with
  `TauCeti.IsNondegenerateHomogeneousSolution`, entry nonvanishing for $n \ge 2$, and invariance
  under negation and coordinate permutations.
* `DiophantineQuality.ssc_of_unique_pos`, `DiophantineQuality.ssc_of_unique_neg`: zero-sum tuples
  with a unique strictly positive (or unique strictly negative) coordinate have arity $n \ge 2$ and
  satisfy `DiophantineQuality.SSC`.
* `DiophantineQuality.PairwiseCoprime`, `DiophantineQuality.pairwiseCoprime_def`,
  `DiophantineQuality.pairwiseCoprime_neg_iff`,
  `DiophantineQuality.pairwiseCoprime_comp_equiv_iff`: pairwise coprimality of tuple coordinates
  and its negation and permutation invariance.
* `DiophantineQuality.IsSubsumBlock`, `DiophantineQuality.isSubsumBlock_def`,
  `DiophantineQuality.StrongSSC`, `DiophantineQuality.strongSSC_def`,
  `DiophantineQuality.strongSSC_iff`, `DiophantineQuality.StrongSSC.ssc`,
  `DiophantineQuality.strongSSC_pair_neg`: subsum blocks under $\{-1, 0, 1\}$-weighted zero-sum
  relations, the strong subsum condition, its implication to `DiophantineQuality.SSC`, and
  strictness witnesses `DiophantineQuality.ssc_and_not_strongSSC_triple` and
  `DiophantineQuality.ssc_and_not_strongSSC_quintuple`.
* `DiophantineQuality.tupReduce`, `DiophantineQuality.sum_tupReduce`,
  `DiophantineQuality.strongSSC_tupReduce`,
  `DiophantineQuality.strongSSC_addCases_of_isSubsumBlock`: contraction of an integer tuple along
  a subsum block and lifting of `DiophantineQuality.StrongSSC` from the contracted tuple.
* `DiophantineQuality.IsSubsumBlock.of_sum_natAbs_lt`,
  `DiophantineQuality.IsSubsumBlock.pair_of_sum_natAbs_lt`: magnitude dominance criteria
  certifying tail subsum blocks on concatenated tuples.
-/

public section

namespace DiophantineQuality

open TauCeti (IsNondegenerateHomogeneousSolution isNondegenerateHomogeneousSolution_iff)

/-! ### 1. Subsum Condition and Pairwise Coprimality -/

/-- An integer $n$-tuple `a : Fin n → ℤ` satisfies the *subsum condition* (`SSC`) if no nonempty
proper subset `b` of indices (meaning both `b` and `bᶜ` are nonempty) has vanishing coordinate sum
`∑ i ∈ b, a i = 0`. -/
def SSC {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ b : Finset (Fin n), b.Nonempty → bᶜ.Nonempty → ∑ i ∈ b, a i ≠ 0

/-- Definitional unfolding of `DiophantineQuality.SSC`. -/
theorem ssc_def {n : ℕ} (a : Fin n → ℤ) :
    SSC a ↔ ∀ b : Finset (Fin n), b.Nonempty → bᶜ.Nonempty → ∑ i ∈ b, a i ≠ 0 :=
  Iff.rfl

/-- Decidability of `DiophantineQuality.SSC` over finite index sets. -/
instance instDecidableSSC {n : ℕ} (a : Fin n → ℤ) : Decidable (SSC a) :=
  decidable_of_iff' _ (ssc_def a)

/-- An integer $n$-tuple `a` satisfies the subsum condition if and only if every index subset whose
coordinates sum to zero is either empty or the full index set `Finset.univ`. -/
theorem ssc_iff_eq_empty_or_eq_univ {n : ℕ} {a : Fin n → ℤ} :
    SSC a ↔ ∀ b : Finset (Fin n), ∑ i ∈ b, a i = 0 → b = ∅ ∨ b = Finset.univ := by
  rw [ssc_def]
  refine ⟨fun h b hsum ↦ ?_, fun h b hb hbc hsum ↦ ?_⟩
  · by_cases hb : b = ∅
    · exact Or.inl hb
    · refine Or.inr ?_
      by_contra hbu
      have hne : b.Nonempty := Finset.nonempty_iff_ne_empty.mpr hb
      have hcne : bᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp [hbu])
      exact h b hne hcne hsum
  · rcases h b hsum with rfl | rfl
    · exact hb.ne_empty rfl
    · simp at hbc

/-- An integer $n$-tuple `a` sums to zero and satisfies the subsum condition if and only if `a` is a
nondegenerate solution of the homogeneous linear equation $\sum_{i=1}^n x_i = 0$ with unit
coefficients. -/
theorem sum_eq_zero_and_ssc_iff_isNondegenerateHomogeneousSolution {n : ℕ} {a : Fin n → ℤ} :
    (∑ i, a i = 0 ∧ SSC a) ↔ IsNondegenerateHomogeneousSolution (fun _ ↦ (1 : ℤ)) a := by
  rw [isNondegenerateHomogeneousSolution_iff, ssc_def]
  refine and_congr (by simp) ⟨fun h I hI hIu ↦ ?_, fun h b hb hbc ↦ ?_⟩
  · have hIc : Iᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp [hIu])
    simpa using h I hI hIc
  · have hbu : b ≠ Finset.univ := fun hbu ↦ by simp [hbu] at hbc
    simpa using h b hb hbu

/-- Every coordinate of an integer $n$-tuple with $n \ge 2$ satisfying the subsum condition is
nonzero. -/
theorem SSC.entry_ne_zero {n : ℕ} {a : Fin n → ℤ} (h : SSC a) (hn : 2 ≤ n) (i : Fin n) :
    a i ≠ 0 := by
  have hcne : ({i}ᶜ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  simpa using h {i} (Finset.singleton_nonempty i) hcne

/-- Negating all coordinates of an integer tuple preserves the subsum condition. -/
@[simp, grind =]
theorem ssc_neg_iff {n : ℕ} {a : Fin n → ℤ} : SSC (-a) ↔ SSC a := by
  simp only [ssc_def, Pi.neg_apply, Finset.sum_neg_distrib, ne_eq, neg_eq_zero]

private lemma ssc_comp_equiv {n m : ℕ} (e : Fin m ≃ Fin n) {a : Fin n → ℤ} (h : SSC a) :
    SSC (a ∘ e) := by
  rw [ssc_def] at h ⊢
  intro b hb hbc
  have hmap : (b.map e.toEmbedding).Nonempty := hb.map
  have hcmap : (b.map e.toEmbedding)ᶜ.Nonempty := by
    obtain ⟨j, hj⟩ := hbc
    exact ⟨e j, Finset.mem_compl.mpr (by simpa using Finset.mem_compl.mp hj)⟩
  simpa [Finset.sum_map] using h (b.map e.toEmbedding) hmap hcmap

/-- Permuting or reindexing coordinates along an equivalence preserves the subsum condition. -/
@[simp]
theorem ssc_comp_equiv_iff {n m : ℕ} (e : Fin m ≃ Fin n) {a : Fin n → ℤ} :
    SSC (a ∘ e) ↔ SSC a :=
  ⟨fun h ↦ by simpa [Function.comp_def] using ssc_comp_equiv e.symm h, ssc_comp_equiv e⟩

/-- If an integer $n$-tuple sums to zero and has a single strictly positive entry with all remaining
entries strictly negative, then $n \ge 2$ and the tuple satisfies the subsum condition. -/
theorem ssc_of_unique_pos {n : ℕ} {a : Fin n → ℤ} (hsum : ∑ i, a i = 0) {i₀ : Fin n}
    (hpos : 0 < a i₀) (hneg : ∀ i ≠ i₀, a i < 0) : 2 ≤ n ∧ SSC a := by
  have hn : 2 ≤ n := by
    have hn0 : 0 < n := i₀.pos
    by_contra! hlt
    have hn1 : n = 1 := by omega
    subst hn1
    rw [Fin.sum_univ_one, ← Subsingleton.elim i₀ 0] at hsum
    omega
  refine ⟨hn, fun b hb hbc ↦ ?_⟩
  by_cases hi₀ : i₀ ∈ b
  · have hcompl_neg : ∑ j ∈ bᶜ, a j < 0 :=
      Finset.sum_neg (fun j hj ↦ hneg j (fun hjeq ↦ Finset.mem_compl.mp hj (hjeq ▸ hi₀))) hbc
    have hsplit : ∑ i ∈ b, a i + ∑ j ∈ bᶜ, a j = 0 := by
      rw [Finset.sum_add_sum_compl, hsum]
    omega
  · have hb_neg : ∑ i ∈ b, a i < 0 :=
      Finset.sum_neg (fun i hi ↦ hneg i (fun hieq ↦ hi₀ (hieq ▸ hi))) hb
    omega

/-- If an integer $n$-tuple sums to zero and has a single strictly negative entry with all remaining
entries strictly positive, then $n \ge 2$ and the tuple satisfies the subsum condition. -/
theorem ssc_of_unique_neg {n : ℕ} {a : Fin n → ℤ} (hsum : ∑ i, a i = 0) {i₀ : Fin n}
    (hneg : a i₀ < 0) (hpos : ∀ i ≠ i₀, 0 < a i) : 2 ≤ n ∧ SSC a := by
  have hsum_neg : ∑ i, (-a) i = 0 := by
    simp [Finset.sum_neg_distrib, hsum]
  have ⟨hn, hssc⟩ := ssc_of_unique_pos hsum_neg (i₀ := i₀) (by simp [hneg])
    (fun i hi ↦ by simp [hpos i hi])
  exact ⟨hn, ssc_neg_iff.mp hssc⟩

/-- An integer $n$-tuple `a : Fin n → ℤ` is *pairwise coprime* if `IsCoprime (a i) (a j)` holds for
all distinct indices `i ≠ j`. -/
abbrev PairwiseCoprime {n : ℕ} (a : Fin n → ℤ) : Prop :=
  Pairwise fun i j ↦ IsCoprime (a i) (a j)

/-- Definitional unfolding of `DiophantineQuality.PairwiseCoprime`. -/
theorem pairwiseCoprime_def {n : ℕ} (a : Fin n → ℤ) :
    PairwiseCoprime a ↔ Pairwise fun i j ↦ IsCoprime (a i) (a j) :=
  Iff.rfl

/-- Negating all coordinates of an integer tuple preserves pairwise coprimality. -/
@[simp]
theorem pairwiseCoprime_neg_iff {n : ℕ} {a : Fin n → ℤ} :
    PairwiseCoprime (-a) ↔ PairwiseCoprime a := by
  simp only [pairwiseCoprime_def, Pairwise, Pi.neg_apply, IsCoprime.neg_neg_iff]

/-- Permuting or reindexing coordinates along an equivalence preserves pairwise coprimality. -/
@[simp]
theorem pairwiseCoprime_comp_equiv_iff {n m : ℕ} (e : Fin m ≃ Fin n) {a : Fin n → ℤ} :
    PairwiseCoprime (a ∘ e) ↔ PairwiseCoprime a := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h (e.injective.ne hij)⟩
  simpa using @h (e.symm i) (e.symm j) (e.symm.injective.ne hij)

/-! ### 2. Subsum Blocks and the Strong Subsum Condition -/

/-- A subset `s : Finset (Fin n)` is a *subsum block* for an integer $n$-tuple `a` if every
$\{-1, 0, 1\}$-valued sign vector `b : Fin n → SignType` satisfying `∑ i, (b i : ℤ) * a i = 0` is
constant on `s`. -/
def IsSubsumBlock {n : ℕ} (a : Fin n → ℤ) (s : Finset (Fin n)) : Prop :=
  ∀ b : Fin n → SignType, ∑ i, (b i : ℤ) * a i = 0 → ∃ c, ∀ i ∈ s, b i = c

/-- Definitional unfolding of `DiophantineQuality.IsSubsumBlock`. -/
theorem isSubsumBlock_def {n : ℕ} (a : Fin n → ℤ) (s : Finset (Fin n)) :
    IsSubsumBlock a s ↔
      ∀ b : Fin n → SignType, ∑ i, (b i : ℤ) * a i = 0 → ∃ c, ∀ i ∈ s, b i = c :=
  Iff.rfl

/-- Decidability of `DiophantineQuality.IsSubsumBlock` over finite index sets. -/
instance instDecidableIsSubsumBlock {n : ℕ} (a : Fin n → ℤ) (s : Finset (Fin n)) :
    Decidable (IsSubsumBlock a s) :=
  decidable_of_iff' _ (isSubsumBlock_def a s)

/-- The empty index set is always a subsum block. -/
@[simp]
theorem isSubsumBlock_empty {n : ℕ} (a : Fin n → ℤ) : IsSubsumBlock a ∅ :=
  fun _ _ ↦ ⟨0, by simp⟩

/-- Every singleton index set `{i}` is a subsum block. -/
@[simp]
theorem isSubsumBlock_singleton {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : IsSubsumBlock a {i} :=
  fun b _ ↦ ⟨b i, by simp⟩

/-- Every index subset of cardinality at most $1$ is a subsum block. -/
theorem isSubsumBlock_of_card_le_one {n : ℕ} {a : Fin n → ℤ} {s : Finset (Fin n)}
    (hs : s.card ≤ 1) : IsSubsumBlock a s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact isSubsumBlock_empty a
  · have hsub : s = {i} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj ↦ Finset.card_le_one.mp hs j hj i hi⟩
    exact hsub ▸ isSubsumBlock_singleton a i

/-- Any subset of a subsum block is again a subsum block. -/
theorem IsSubsumBlock.subset {n : ℕ} {a : Fin n → ℤ} {s s' : Finset (Fin n)}
    (h : IsSubsumBlock a s) (hsub : s' ⊆ s) : IsSubsumBlock a s' :=
  fun b hb ↦ let ⟨c, hc⟩ := h b hb; ⟨c, fun i hi ↦ hc i (hsub hi)⟩

/-- Reindexing an integer tuple along an equivalence `e : Fin m ≃ Fin n` maps subsum blocks `s` to
`s.map e.toEmbedding`. -/
@[simp]
theorem isSubsumBlock_comp_equiv_iff {n m : ℕ} (e : Fin m ≃ Fin n) {a : Fin n → ℤ}
    {s : Finset (Fin m)} :
    IsSubsumBlock (a ∘ e) s ↔ IsSubsumBlock a (s.map e.toEmbedding) := by
  rw [isSubsumBlock_def, isSubsumBlock_def]
  refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · have hb' : ∑ i, ((b (e i) : SignType) : ℤ) * (a ∘ e) i = 0 := by
      simpa [Function.comp_apply] using
        (Equiv.sum_comp e (fun j ↦ (b j : ℤ) * a j)).trans hb
    obtain ⟨c, hc⟩ := h (b ∘ e) hb'
    refine ⟨c, fun j hj ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact hc i hi
  · have hb' : ∑ j, ((b (e.symm j) : SignType) : ℤ) * a j = 0 := by
      rw [← Equiv.sum_comp e (fun j ↦ ((b (e.symm j) : SignType) : ℤ) * a j)]
      simpa [Function.comp_apply] using hb
    obtain ⟨c, hc⟩ := h (b ∘ e.symm) hb'
    refine ⟨c, fun i hi ↦ ?_⟩
    simpa using hc (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)

/-- An integer $n$-tuple `a` satisfies the *strong subsum condition* (`StrongSSC`) if the full
index set `Finset.univ` is a subsum block for `a`, meaning every $\{-1, 0, 1\}$-valued sign vector
orthogonal to `a` is constant across all coordinates. -/
def StrongSSC {n : ℕ} (a : Fin n → ℤ) : Prop :=
  IsSubsumBlock a Finset.univ

/-- Definitional unfolding of `DiophantineQuality.StrongSSC` in terms of
`DiophantineQuality.IsSubsumBlock`. -/
theorem strongSSC_def {n : ℕ} (a : Fin n → ℤ) :
    StrongSSC a ↔ IsSubsumBlock a Finset.univ :=
  Iff.rfl

/-- Decidability of `DiophantineQuality.StrongSSC` over finite index sets. -/
instance instDecidableStrongSSC {n : ℕ} (a : Fin n → ℤ) : Decidable (StrongSSC a) :=
  decidable_of_iff' _ (strongSSC_def a)

/-- Explicit quantifier characterization of `DiophantineQuality.StrongSSC`: every sign vector
`b : Fin n → SignType` with `∑ i, (b i : ℤ) * a i = 0` is constant. -/
theorem strongSSC_iff {n : ℕ} {a : Fin n → ℤ} :
    StrongSSC a ↔ ∀ b : Fin n → SignType, ∑ i, (b i : ℤ) * a i = 0 → ∃ c, ∀ i, b i = c := by
  simp [strongSSC_def, isSubsumBlock_def]

/-- Permuting or reindexing coordinates along an equivalence preserves the strong subsum
condition. -/
@[simp]
theorem strongSSC_comp_equiv_iff {n m : ℕ} (e : Fin m ≃ Fin n) {a : Fin n → ℤ} :
    StrongSSC (a ∘ e) ↔ StrongSSC a := by
  simp [strongSSC_def]

/-- Negating all coordinates of an integer tuple preserves the strong subsum condition. -/
@[simp]
theorem strongSSC_neg_iff {n : ℕ} {a : Fin n → ℤ} : StrongSSC (-a) ↔ StrongSSC a := by
  simp only [strongSSC_iff, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]

/-- Every integer $n$-tuple satisfying the strong subsum condition satisfies the subsum
condition. -/
theorem StrongSSC.ssc {n : ℕ} {a : Fin n → ℤ} (h : StrongSSC a) : SSC a := by
  rw [strongSSC_iff] at h
  rw [ssc_def]
  intro I hI hIc hsum
  let b : Fin n → SignType := fun i ↦ if i ∈ I then 1 else 0
  have hb : ∑ i, (b i : ℤ) * a i = 0 := by
    have hterm : ∀ i : Fin n, (b i : ℤ) * a i = if i ∈ I then a i else 0 := fun i ↦ by
      by_cases hi : i ∈ I <;> simp [b, hi]
    simp [hterm, hsum]
  obtain ⟨c, hc⟩ := h b hb
  obtain ⟨i₁, hi₁⟩ := hI
  obtain ⟨i₂, hi₂⟩ := hIc
  have h1 : b i₁ = 1 := by simp [b, hi₁]
  have h0 : b i₂ = 0 := by simp [b, Finset.mem_compl.mp hi₂]
  have heq : (1 : SignType) = 0 := h1.symm.trans ((hc i₁).trans ((hc i₂).symm.trans h0))
  exact one_ne_zero heq

private lemma signType_intCast_injective : Function.Injective (SignType.cast (α := ℤ)) := by
  intro x y h
  cases x <;> cases y <;> simp_all

/-- For any nonzero integer `x`, the opposite-sign pair `![x, -x]` satisfies the strong subsum
condition. -/
theorem strongSSC_pair_neg {x : ℤ} (hx : x ≠ 0) : StrongSSC ![x, -x] := by
  rw [strongSSC_iff]
  intro b hb
  rw [Fin.sum_univ_two] at hb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb
  have hsub : ((b 0 : ℤ) - (b 1 : ℤ)) * x = 0 := by linarith
  have hcast : (b 0 : ℤ) = (b 1 : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx)
  have h01 : b 0 = b 1 := signType_intCast_injective hcast
  refine ⟨b 0, fun i ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rfl
  · exact h01.symm

private lemma pairwiseCoprime_of_gcd_eq_one {n : ℕ} {a : Fin n → ℤ}
    (h : ∀ i j : Fin n, i ≠ j → Int.gcd (a i) (a j) = 1) : PairwiseCoprime a :=
  fun _ _ hij ↦ Int.isCoprime_iff_gcd_eq_one.mpr (h _ _ hij)

/-- Strictness witness at arity $3$: the zero-sum triple `(1, 1, -2)` is pairwise coprime and
satisfies the subsum condition, but fails the strong subsum condition. -/
theorem ssc_and_not_strongSSC_triple :
    ∑ i, (![1, 1, -2] : Fin 3 → ℤ) i = 0 ∧
      PairwiseCoprime ![1, 1, -2] ∧
      SSC ![1, 1, -2] ∧
      ¬StrongSSC ![1, 1, -2] := by
  refine ⟨by decide, pairwiseCoprime_of_gcd_eq_one (by decide), by decide, ?_⟩
  rw [strongSSC_iff]
  intro h
  obtain ⟨c, hc⟩ := h ![1, -1, 0] (by decide)
  have h0 : (1 : SignType) = c := by simpa using hc 0
  have h2 : (0 : SignType) = c := by simpa using hc 2
  exact one_ne_zero (h0.trans h2.symm)

/-- Strictness witness at arity $5$ with distinct prime magnitudes: the zero-sum quintuple
`(2, 5, -3, 7, -11)` is pairwise coprime and satisfies the subsum condition, but fails the strong
subsum condition. -/
theorem ssc_and_not_strongSSC_quintuple :
    ∑ i, (![2, 5, -3, 7, -11] : Fin 5 → ℤ) i = 0 ∧
      PairwiseCoprime ![2, 5, -3, 7, -11] ∧
      SSC ![2, 5, -3, 7, -11] ∧
      ¬StrongSSC ![2, 5, -3, 7, -11] := by
  refine ⟨by decide, pairwiseCoprime_of_gcd_eq_one (by decide), by decide, ?_⟩
  rw [strongSSC_iff]
  intro h
  obtain ⟨c, hc⟩ := h ![1, -1, -1, 0, 0] (by decide)
  have h0 : (1 : SignType) = c := by simpa using hc 0
  have h3 : (0 : SignType) = c := by simpa using hc 3
  exact one_ne_zero (h0.trans h3.symm)

/-! ### 3. Subsum-Block Contraction and Magnitude Dominance -/

/-- Contraction of an integer $n$-tuple `a` along an index subset `s : Finset (Fin n)`, listing the
coordinates outside `s` in increasing index order followed by the block sum `∑ i ∈ s, a i`. -/
def tupReduce {n : ℕ} (a : Fin n → ℤ) (s : Finset (Fin n)) : Fin (sᶜ.card + 1) → ℤ :=
  Fin.snoc (fun j : Fin sᶜ.card ↦ a (sᶜ.orderEmbOfFin rfl j)) (∑ i ∈ s, a i)

/-- Definitional unfolding of `DiophantineQuality.tupReduce`. -/
theorem tupReduce_def {n : ℕ} (a : Fin n → ℤ) (s : Finset (Fin n)) :
    tupReduce a s =
      Fin.snoc (fun j : Fin sᶜ.card ↦ a (sᶜ.orderEmbOfFin rfl j)) (∑ i ∈ s, a i) := by
  rfl

/-- The final coordinate of `DiophantineQuality.tupReduce a s` equals the block sum
`∑ i ∈ s, a i`. -/
@[simp]
theorem tupReduce_last {n : ℕ} (a : Fin n → ℤ) (s : Finset (Fin n)) :
    tupReduce a s (Fin.last sᶜ.card) = ∑ i ∈ s, a i := by
  simp [tupReduce_def]

/-- On initial indices `j.castSucc`, `DiophantineQuality.tupReduce a s` enumerates the coordinates
of `a` indexed by `sᶜ` in increasing order. -/
@[simp]
theorem tupReduce_castSucc {n : ℕ} (a : Fin n → ℤ) (s : Finset (Fin n)) (j : Fin sᶜ.card) :
    tupReduce a s j.castSucc = a (sᶜ.orderEmbOfFin rfl j) := by
  simp [tupReduce_def]

private lemma sum_comp_orderEmbOfFin {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M)
    (t : Finset (Fin n)) :
    ∑ j : Fin t.card, f (t.orderEmbOfFin rfl j) = ∑ i ∈ t, f i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ t rfl, Finset.sum_map]
  rfl

/-- Contracting an integer tuple along any subset `s` preserves the total coordinate sum. -/
@[simp]
theorem sum_tupReduce {n : ℕ} (a : Fin n → ℤ) (s : Finset (Fin n)) :
    ∑ k, tupReduce a s k = ∑ i, a i := by
  rw [tupReduce_def, Fin.sum_snoc, sum_comp_orderEmbOfFin, add_comm, Finset.sum_add_sum_compl]

/-- Subsum-block contraction: if `s` is a subsum block for `a` and the contracted tuple
`tupReduce a s` satisfies the strong subsum condition, then `a` satisfies the strong subsum
condition. -/
theorem strongSSC_tupReduce {n : ℕ} {a : Fin n → ℤ} {s : Finset (Fin n)}
    (hs : IsSubsumBlock a s) (hr : StrongSSC (tupReduce a s)) : StrongSSC a := by
  rw [strongSSC_iff] at hr ⊢
  intro b hb
  obtain ⟨c, hc⟩ := hs b hb
  let b' : Fin (sᶜ.card + 1) → SignType :=
    Fin.snoc (fun j : Fin sᶜ.card ↦ b (sᶜ.orderEmbOfFin rfl j)) c
  have hb' : ∑ k, (b' k : ℤ) * tupReduce a s k = 0 := by
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ j : Fin sᶜ.card, (b' j.castSucc : ℤ) * tupReduce a s j.castSucc =
        ∑ i ∈ sᶜ, (b i : ℤ) * a i := by
      simp only [b', Fin.snoc_castSucc, tupReduce_castSucc]
      exact sum_comp_orderEmbOfFin (fun i ↦ (b i : ℤ) * a i) sᶜ
    have hlast : (b' (Fin.last sᶜ.card) : ℤ) * tupReduce a s (Fin.last sᶜ.card) =
        ∑ i ∈ s, (b i : ℤ) * a i := by
      simp only [b', Fin.snoc_last, tupReduce_last, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hc i hi]
    rw [hinit, hlast, add_comm, Finset.sum_add_sum_compl, hb]
  obtain ⟨d, hd⟩ := hr b' hb'
  have hdc : c = d := by simpa [b'] using hd (Fin.last sᶜ.card)
  refine ⟨c, fun i ↦ ?_⟩
  by_cases hi : i ∈ s
  · exact hc i hi
  · have hic : i ∈ ((sᶜ : Finset (Fin n)) : Set (Fin n)) :=
      Finset.mem_coe.mpr (Finset.mem_compl.mpr hi)
    rw [← Finset.range_orderEmbOfFin sᶜ rfl] at hic
    obtain ⟨j, rfl⟩ := hic
    have hj : b (sᶜ.orderEmbOfFin rfl j) = d := by simpa [b'] using hd j.castSucc
    exact hj.trans hdc.symm

/-- Tail subsum-block contraction for `Fin.addCases`: if the tail indices
`Finset.univ.map (Fin.natAddEmb n)` form a subsum block for `Fin.addCases a c` and the contracted
$(n + 1)$-tuple `Fin.snoc a (∑ j, c j)` satisfies the strong subsum condition, then
`Fin.addCases a c` satisfies the strong subsum condition. -/
theorem strongSSC_addCases_of_isSubsumBlock {n m : ℕ} {a : Fin n → ℤ} {c : Fin m → ℤ}
    (hs : IsSubsumBlock (Fin.addCases a c) (Finset.univ.map (Fin.natAddEmb n)))
    (hr : StrongSSC (Fin.snoc a (∑ j, c j))) : StrongSSC (Fin.addCases a c) := by
  let s : Finset (Fin (n + m)) := Finset.univ.map (Fin.natAddEmb n)
  have hs_compl : sᶜ = Finset.univ.map (Fin.castAddEmb m) := by
    ext k
    simp only [s, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.natAddEmb_apply, Fin.castAddEmb_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · refine ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ⟨j, hj⟩ ↦ ?_⟩
      have hval := congrArg Fin.val hj
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    · refine ⟨fun h ↦ (h ⟨j, rfl⟩).elim, fun ⟨i, hi⟩ ↦ ?_⟩
      have hval := congrArg Fin.val hi
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
  have hcard : sᶜ.card = n := by
    rw [hs_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hemb : (Fin.castAdd m : Fin n → Fin (n + m)) = sᶜ.orderEmbOfFin hcard := by
    refine Finset.orderEmbOfFin_unique hcard (fun i ↦ ?_) (fun i₁ i₂ hlt ↦ hlt)
    rw [hs_compl]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let e : Fin (n + 1) ≃ Fin (sᶜ.card + 1) := finCongr (congrArg (· + 1) hcard.symm)
  have hcomp : tupReduce (Fin.addCases a c) s ∘ e = Fin.snoc a (∑ j, c j) := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [e, s, Finset.sum_map]
    · have hcast : e i.castSucc = (i.cast hcard.symm).castSucc := by
        ext
        rfl
      have hord : sᶜ.orderEmbOfFin rfl (i.cast hcard.symm) = Fin.castAdd m i := by
        rw [hemb]
        simp [Finset.orderEmbOfFin_apply]
      simp [Function.comp_apply, hcast, tupReduce_castSucc, hord]
  apply strongSSC_tupReduce hs
  rwa [← strongSSC_comp_equiv_iff e, hcomp]

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_signType_mul_le (s : SignType) (z : ℤ) :
    ((s : ℤ) * z).natAbs ≤ z.natAbs := by
  cases s <;> simp

/-- Magnitude dominance criterion for subsum blocks: if every non-constant sign vector on the tail
coordinates `c : Fin m → ℤ` produces a signed combination strictly dominating `∑ i, |a i|`, then
the tail index set `Finset.univ.map (Fin.natAddEmb n)` is a subsum block for `Fin.addCases a c`. -/
theorem IsSubsumBlock.of_sum_natAbs_lt {n m : ℕ} {a : Fin n → ℤ} {c : Fin m → ℤ}
    (h : ∀ b : Fin m → SignType, (¬∃ d, ∀ j, b j = d) →
      ∑ i, (a i).natAbs < (∑ j, (b j : ℤ) * c j).natAbs) :
    IsSubsumBlock (Fin.addCases a c) (Finset.univ.map (Fin.natAddEmb n)) := by
  rw [isSubsumBlock_def]
  intro w hw
  rw [Fin.sum_univ_add] at hw
  simp only [Fin.addCases_left, Fin.addCases_right] at hw
  let b : Fin m → SignType := fun j ↦ w (Fin.natAdd n j)
  have hconst : ∃ d, ∀ j, b j = d := by
    by_contra hnb
    have hlt := h b hnb
    have heq : ∑ j, (b j : ℤ) * c j = -∑ i, (w (Fin.castAdd m i) : ℤ) * a i :=
      eq_neg_of_add_eq_zero_right hw
    have hle : (∑ j, (b j : ℤ) * c j).natAbs ≤ ∑ i, (a i).natAbs := by
      rw [heq, Int.natAbs_neg]
      exact (natAbs_sum_le Finset.univ _).trans
        (Finset.sum_le_sum fun i _ ↦ natAbs_signType_mul_le _ _)
    omega
  obtain ⟨d, hd⟩ := hconst
  refine ⟨d, fun k hk ↦ ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hk
  exact hd j

/-- Opposite-sign pair dominance criterion: if `x` and `y` have opposite signs (`x * y ≤ 0`) and
each strictly dominates `∑ i, |a i|` in absolute value, then the final two indices form a subsum
block for `Fin.addCases a ![x, y]`. -/
theorem IsSubsumBlock.pair_of_sum_natAbs_lt {n : ℕ} {a : Fin n → ℤ} {x y : ℤ}
    (hx : ∑ i, (a i).natAbs < x.natAbs) (hy : ∑ i, (a i).natAbs < y.natAbs) (hxy : x * y ≤ 0) :
    IsSubsumBlock (Fin.addCases a ![x, y]) (Finset.univ.map (Fin.natAddEmb n)) := by
  have hsub : (x - y).natAbs = x.natAbs + y.natAbs := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rcases eq_or_lt_of_le hx0 with rfl | hxpos
      · simp
      · have hy0 : y ≤ 0 := by
          by_contra! hypos
          have hpos := mul_pos hxpos hypos
          omega
        omega
    · have hy0 : 0 ≤ y := by
        by_contra! hyneg
        have hpos := mul_pos_of_neg_of_neg hx0 hyneg
        omega
      omega
  refine IsSubsumBlock.of_sum_natAbs_lt fun b hnb ↦ ?_
  have hne : b 0 ≠ b 1 := fun h01 ↦ hnb ⟨b 0, fun j ↦ by
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rfl
    · exact h01.symm⟩
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  cases h0 : b 0 <;> cases h1 : b 1
  · exact (hne (h0.trans h1.symm)).elim
  · simpa [h0, h1] using hy
  · simpa [h0, h1] using hy
  · simpa [h0, h1] using hx
  · exact (hne (h0.trans h1.symm)).elim
  · have hval : ((-1 : ℤ) * x + 1 * y).natAbs = (x - y).natAbs := by omega
    rw [SignType.neg_eq_neg_one, SignType.pos_eq_one, SignType.coe_neg_one, SignType.coe_one,
      hval, hsub]
    omega
  · simpa [h0, h1] using hx
  · have hval : ((1 : ℤ) * x + (-1 : ℤ) * y).natAbs = (x - y).natAbs := by omega
    rw [SignType.pos_eq_one, SignType.neg_eq_neg_one, SignType.coe_one, SignType.coe_neg_one,
      hval, hsub]
    omega
  · exact (hne (h0.trans h1.symm)).elim

end DiophantineQuality
