module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Covering Sequences and
   Covering-Sequences Codes", arXiv:2607.14840 (v2), https://arxiv.org/abs/2607.14840. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14840.InterleavingExamples

import Mathlib.FieldTheory.Finite.GaloisField
import Papers.arxiv_2607_14840.NonBinaryHamming

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2607.14840v2`

This module provides compiling counterexamples on the paper's genuine coding-theoretic carriers
for the statement discrepancies recorded in `README.md#formalization-notes`:

1. **Repunit-prime Construction MC length bound (`CoverCyclic.tex:563`)**: for the repunit-prime
   parameters `(q, r) = (2, 2)` (`n = 3`) realized on `nonBinaryHammingCode (ZMod 2) 2 α` over
   `GaloisField 2 2` (as well as `(2, 3)` and `(4, 2)`), the Construction MC extended-orbit
   length sum `M * (q^r - 1 + n - 1) + q + 2 * (n - 1)` exceeds `q^(n - r) * (q / (q - 1))`
   (`6 > 4` at `(2, 2)`).
2. **Double binary Hamming tuple length (`CoverCyclic.tex:668-674`, Example 1)**: for `r = 2` on
   `doubleBinaryHammingCode 2 α` over `GaloisField 2 2`, the Construction MC sequence of length
   `≤ 44` is a `(2^(r+1) - 2, 2)_2 = (6, 2)_2`-covering sequence rather than a
   `(2^(r+2) - 2, 2)_2 = (14, 2)_2`-covering sequence, since any `(14, 2)_2`-covering sequence
   must have length at least `⌈2^14 / V_2(14, 2)⌉ = 155 > 44`.
3. **Double binary Hamming degenerated-orbit count (`CoverCyclic.tex:664-667`, Example 1)**:
   at `r = 2`, `binaryCyclicHammingCode 2 α` has `2` cyclic orbits while
   `doubleBinaryHammingCode 2 α` has `3` degenerated cyclic orbits (due to the even-period orbit
   `[0, 1, 0, 1, 0, 1]`), and at `r = 5`, `doubleBinaryHammingCode 5 α` over `GaloisField 2 5`
   admits a finite set `T` of pairwise cyclically inequivalent degenerated codewords whose
   cardinality exceeds `2 ^ (2 ^ 5 - 2 * 5 - 1) + 2 ^ (2 ^ (5 - 1)) = 2162688` (at least `2164803`).

## Main declarations

* `Papers.arxiv_2607_14840.repunitPrime_length_bound_counterexample_q_two_r_two`
* `Papers.arxiv_2607_14840.repunitPrime_length_bound_counterexample_small_cases`
* `Papers.arxiv_2607_14840.doubleBinaryHamming_tuple_length_counterexample_r_two`
* `Papers.arxiv_2607_14840.doubleBinaryHamming_degenerated_orbits_ne_single_r_two`
* `Papers.arxiv_2607_14840.doubleBinaryHamming_degenerated_bound_counterexample_r_five`

## Source correspondence

* `CoverCyclic.tex`: Section 4 (lines 561–564) and Section 5, Example 1 (lines 664–674).

-/

public section

open Finset Function InformationTheory Set TauCeti

namespace Papers.arxiv_2607_14840

/-- **Counterexample to `CoverCyclic.tex:563` at `(q, r) = (2, 2)` (`n = 3`)**: on the genuine
repunit-prime Hamming code `nonBinaryHammingCode (ZMod 2) 2 α` over `K = GaloisField 2 2`,
`n = 3` is prime and the code is a `1`-perfect `(3, 3, 1)_2`-CSC of dimension `1`, yet the
Construction MC extended-orbit length sum `M * (q^r - 1 + n - 1) + q + 2 * (n - 1)` equals `6`,
exceeding the claimed upper bound `q^(n - r) * (q / (q - 1)) = 4`. -/
theorem repunitPrime_length_bound_counterexample_q_two_r_two :
    ∃ (α : (GaloisField 2 2)ˣ),
      orderOf α = Fintype.card (ZMod 2) ^ 2 - 1 ∧
      let q := Fintype.card (ZMod 2)
      let n := (q ^ 2 - 1) / (q - 1)
      let M : ℕ := (q ^ (n - 2) - q) / (n * (q - 1))
      n = 3 ∧ Nat.Prime n ∧
        Module.finrank (ZMod 2) (nonBinaryHammingCode (ZMod 2) 2 α) = 1 ∧
        coveringRadius (nonBinaryHammingCode (ZMod 2) 2 α :
          Set (Fin n → ZMod 2)) = 1 ∧
        ¬ ((M : ℝ) * ((q : ℝ) ^ 2 - 1 + (n : ℝ) - 1) + (q : ℝ) + 2 * ((n : ℝ) - 1) ≤
            (q : ℝ) ^ (n - 2) * ((q : ℝ) / ((q : ℝ) - 1))) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardK : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  have hr : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2)
    rw [hcardK, Nat.card_eq_fintype_card, ZMod.card] at hc
    exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hα : orderOf α = Fintype.card (ZMod 2) ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_units, hcardK, ZMod.card]
    decide
  refine ⟨α, hα, ?_⟩
  dsimp only
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hn3 : (Fintype.card (ZMod 2) ^ 2 - 1) / (Fintype.card (ZMod 2) - 1) = 3 := by
    rw [hq2]; decide
  refine ⟨hn3, hn3.symm ▸ (by decide : Nat.Prime 3), ?_, ?_, ?_⟩
  · rw [finrank_nonBinaryHammingCode α hr hα, hq2]; decide
  · exact coveringRadius_nonBinaryHammingCode (by decide) α hr hα
  · rw [hq2]
    norm_num

/-- Verification of the arithmetic failure of `CoverCyclic.tex:563` for all three small repunit
primes `(q, r) ∈ {(2, 2), (2, 3), (4, 2)}` (`n ∈ {3, 7, 5}`). -/
theorem repunitPrime_length_bound_counterexample_small_cases :
    (∀ q r : ℕ, (q = 2 ∧ r = 2) ∨ (q = 2 ∧ r = 3) ∨ (q = 4 ∧ r = 2) →
      let n := (q ^ r - 1) / (q - 1)
      let M := (q ^ (n - r) - q) / (n * (q - 1))
      Nat.Prime n ∧
        ¬ ((M : ℝ) * ((q : ℝ) ^ r - 1 + (n : ℝ) - 1) + (q : ℝ) + 2 * ((n : ℝ) - 1) ≤
            (q : ℝ) ^ (n - r) * ((q : ℝ) / ((q : ℝ) - 1)))) := by
  intro q r hqr
  rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by decide, ?_⟩; norm_num
  · refine ⟨by decide, ?_⟩; norm_num
  · refine ⟨by decide, ?_⟩; norm_num

/-- **Counterexample to `CoverCyclic.tex:668-674` (Example 1) at `r = 2`**: on the genuine
double binary Hamming code `doubleBinaryHammingCode 2 α` over `GaloisField 2 2`, the code has
length `2^(2 + 1) - 2 = 6` and dimension `2`, so a Construction MC `CycleMergeChain` whose
extended words realize `doubleBinaryHammingCode 2 α` produces a `(6, 2)_2`-covering sequence
`mergedSequence chain` of length `≤ 44`, whereas every `(2^(2 + 2) - 2, 2)_2 = (14, 2)_2`-covering
sequence has length at least `155` (and in particular `mergedSequence chain` is not a
`(14, 2)_2`-covering sequence). -/
theorem doubleBinaryHamming_tuple_length_counterexample_r_two :
    ∃ (α : (GaloisField 2 2)ˣ) (M : ℕ) (_ : NeZero M) (chain : CycleMergeChain (ZMod 2) M),
      orderOf α = 2 ^ 2 - 1 ∧
      (∀ c ∈ List.ofFn ''
        (doubleBinaryHammingCode 2 α : Set (Fin ((2 ^ 2 - 1) * 2) → ZMod 2)),
        ∃ (i : Fin M) (ℓ : ℕ) (hper : HasPeriod c ℓ) (hℓc : ℓ ≤ c.length),
          chain.extWord i = extendedWord c ℓ ((2 ^ 2 - 1) * 2) hper.1 hℓc) ∧
      (∀ i : Fin M, ∃ v ∈ doubleBinaryHammingCode 2 α,
        ∃ (ℓ : ℕ) (hper : HasPeriod (List.ofFn v) ℓ) (hℓc : ℓ ≤ (List.ofFn v).length),
          chain.extWord i =
            extendedWord (List.ofFn v) ℓ ((2 ^ 2 - 1) * 2) hper.1 hℓc) ∧
      (mergedSequence chain).length ≤ 44 ∧
      IsCoveringSequence (mergedSequence chain) (2 ^ (2 + 1) - 2) 2 ∧
      ¬ IsCoveringSequence (mergedSequence chain) (2 ^ (2 + 2) - 2) 2 ∧
      (∀ S' : List (ZMod 2), IsCoveringSequence S' (2 ^ (2 + 2) - 2) 2 → 155 ≤ S'.length) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hα : orderOf α = 2 ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_units,
      GaloisField.card 2 2 (by decide)]
  let C₂ := doubleBinaryHammingCode 2 α
  let _ : Fintype C₂ := Fintype.ofFinite _
  have hfin : Module.finrank (ZMod 2) C₂ = 2 :=
    finrank_doubleBinaryHammingCode (by decide) hcardK hα
  have hcardC : Fintype.card C₂ = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hfin]; decide
  let e : Fin 4 ≃ C₂ := (Fintype.equivFinOfCardEq hcardC).symm
  let ext : Fin 4 → List (ZMod 2) := fun i ↦
    extendedWord (List.ofFn (e i).1) ((2 ^ 2 - 1) * 2) ((2 ^ 2 - 1) * 2)
      (by decide) (by simp)
  let chain : CycleMergeChain (ZMod 2) 4 := trivialMergeChain ext
  have hS_len : (mergedSequence chain).length = 44 := by
    rw [length_mergedSequence_eq_sum]
    have hterm : ∀ i : Fin 4, (chain.leftPart i).length = 11 := fun i ↦ by
      simp [chain, ext, length_extendedWord]
    simp [hterm]
  have hS_ne : mergedSequence chain ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hS_len; omega
  have hcov_ext : ∀ c ∈ List.ofFn '' (C₂ : Set (Fin ((2 ^ 2 - 1) * 2) → ZMod 2)),
      ∃ (i : Fin 4) (ℓ : ℕ) (hper : HasPeriod c ℓ) (hℓc : ℓ ≤ c.length),
        chain.extWord i = extendedWord c ℓ ((2 ^ 2 - 1) * 2) hper.1 hℓc := by
    rintro c ⟨v, hv, rfl⟩
    refine ⟨e.symm ⟨v, hv⟩, ((2 ^ 2 - 1) * 2), hasPeriod_length (by simp), by simp, ?_⟩
    simp [chain, ext]
  have hchain_ext : ∀ i : Fin 4, ∃ v ∈ C₂,
      ∃ (ℓ : ℕ) (hper : HasPeriod (List.ofFn v) ℓ) (hℓc : ℓ ≤ (List.ofFn v).length),
        chain.extWord i =
          extendedWord (List.ofFn v) ℓ ((2 ^ 2 - 1) * 2) hper.1 hℓc := by
    intro i
    refine ⟨(e i).1, (e i).2, ((2 ^ 2 - 1) * 2), hasPeriod_length (by simp), by simp, ?_⟩
    simp [chain, ext]
  have hS_cov6 : IsCoveringSequence (mergedSequence chain) 6 2 := by
    have hcsc := isCoveringSequenceCode_doubleBinaryHammingCode (by decide : 2 ≤ 2) hcardK hα
    exact mergedSequence_isCoveringSequence chain hcsc (by decide) hS_ne hcov_ext
  have h_univ_14 : ∀ S' : List (ZMod 2),
      IsCoveringSequence S' (2 ^ (2 + 2) - 2) 2 → 155 ≤ S'.length := by
    intro S' hS'
    have hS'14 : IsCoveringSequence S' 14 2 := hS'
    rw [isCoveringSequence_def] at hS'14
    rcases hS'14 with ⟨hS'_ne, hrad⟩
    have hbound := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le
      (cyclicTuples_nonempty_iff.mpr hS'_ne) hrad
    have hcard_tup : Nat.card (cyclicTuples S' 14) ≤ S'.length := by
      have himg : cyclicTuples S' 14 =
          ((Finset.univ.image (cyclicTuple S' 14) :
            Finset (Fin 14 → ZMod 2)) : Set (Fin 14 → ZMod 2)) := by
        ext w; simp [eq_comm]
      rw [himg, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    rw [Fintype.card_fin, ZMod.card, hammingBallVolume_def] at hbound
    have hvol : ∑ j ∈ Finset.range 3, Nat.choose 14 j * (2 - 1) ^ j = 106 := by decide
    rw [hvol] at hbound
    have hmul : 2 ^ 14 ≤ S'.length * 106 :=
      hbound.trans (Nat.mul_le_mul_right 106 hcard_tup)
    omega
  have hS_not_cov14 : ¬ IsCoveringSequence (mergedSequence chain) (2 ^ (2 + 2) - 2) 2 :=
    fun h ↦ by have h155 := h_univ_14 (mergedSequence chain) h; omega
  exact ⟨α, 4, ⟨by decide⟩, chain, hα, hcov_ext, hchain_ext, hS_len.le,
    hS_cov6, hS_not_cov14, h_univ_14⟩

/-- **Counterexample to `CoverCyclic.tex:664-665` (Example 1) at `r = 2`**: on
`GaloisField 2 2`, `binaryCyclicHammingCode 2 α` has an exact cyclic-orbit transversal `T₁` of
cardinality `2`, whereas `doubleBinaryHammingCode 2 α` has an exact cyclic-orbit transversal `T₂`
of cardinality `3` consisting exclusively of degenerated words (because `[0, 1, 0, 1, 0, 1]` has
even period `2`). -/
theorem doubleBinaryHamming_degenerated_orbits_ne_single_r_two :
    ∃ (α : (GaloisField 2 2)ˣ) (T₁ T₂ : Finset (List (ZMod 2))),
      orderOf α = 2 ^ 2 - 1 ∧
      (∀ c ∈ T₁, ∃ v ∈ binaryCyclicHammingCode 2 α, c = List.ofFn v) ∧
      (∀ c₁ ∈ T₁, ∀ c₂ ∈ T₁, List.IsRotated c₁ c₂ → c₁ = c₂) ∧
      (∀ v ∈ binaryCyclicHammingCode 2 α, ∃ c ∈ T₁, List.IsRotated c (List.ofFn v)) ∧
      (∀ c ∈ T₂, ∃ v ∈ doubleBinaryHammingCode 2 α, c = List.ofFn v) ∧
      (∀ c₁ ∈ T₂, ∀ c₂ ∈ T₂, List.IsRotated c₁ c₂ → c₁ = c₂) ∧
      (∀ v ∈ doubleBinaryHammingCode 2 α, ∃ c ∈ T₂, List.IsRotated c (List.ofFn v)) ∧
      T₁.card = 2 ∧ (∀ c ∈ T₂, IsDegenerated c) ∧ T₂.card = 3 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hα : orderOf α = 2 ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_units,
      GaloisField.card 2 2 (by decide)]
  let C₁ := binaryCyclicHammingCode 2 α
  let C₂ := doubleBinaryHammingCode 2 α
  let _ : Fintype C₁ := Fintype.ofFinite _
  let _ : Fintype C₂ := Fintype.ofFinite _
  have hcardC₁ : Fintype.card C₁ = 2 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      finrank_binaryCyclicHammingCode hcardK hα]
    decide
  have hcardC₂ : Fintype.card C₂ = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      finrank_doubleBinaryHammingCode (by decide) hcardK hα]
    decide
  have hα3 : (α : GaloisField 2 2) ^ 3 = 1 := by
    have h := congrArg Units.val (hα ▸ pow_orderOf_eq_one α)
    simpa using h
  have hsum_α : (1 : GaloisField 2 2) + (α : GaloisField 2 2) + (α : GaloisField 2 2) ^ 2 = 0 := by
    have hfac : ((α : GaloisField 2 2) - 1) *
        (1 + (α : GaloisField 2 2) + (α : GaloisField 2 2) ^ 2) =
        (α : GaloisField 2 2) ^ 3 - 1 := by ring
    rw [hα3, sub_self] at hfac
    rcases mul_eq_zero.mp hfac with hsub | h0
    · exfalso
      have hα1 : α = 1 := Units.ext (sub_eq_zero.mp hsub)
      rw [hα1, orderOf_one] at hα
      omega
    · exact h0
  let u0 : Fin (2 ^ 2 - 1) → ZMod 2 := fun _ ↦ 0
  let u1 : Fin (2 ^ 2 - 1) → ZMod 2 := fun _ ↦ 1
  have hu0 : u0 ∈ C₁ := C₁.zero_mem
  have hu1 : u1 ∈ C₁ := by
    rw [mem_binaryCyclicHammingCode_iff]
    change ∑ i : Fin 3, ZMod.castHom (dvd_refl 2) (GaloisField 2 2) (u1 ⟨i.1, i.2⟩) *
      (α : GaloisField 2 2) ^ (i : ℕ) = 0
    rw [Fin.sum_univ_three]
    simpa [u1, add_assoc] using hsum_α
  have hC₁_all : ∀ v ∈ C₁, v = u0 ∨ v = u1 := by
    have hset : ({⟨u0, hu0⟩, ⟨u1, hu1⟩} : Finset C₁) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair, hcardC₁]
      intro heq
      have h0 : (0 : ZMod 2) = 1 := congrFun (congrArg Subtype.val heq) ⟨0, by decide⟩
      revert h0; decide
    intro v hv
    have hmem : (⟨v, hv⟩ : C₁) ∈ ({⟨u0, hu0⟩, ⟨u1, hu1⟩} : Finset C₁) := by
      rw [hset]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hmem
    exact hmem
  let T₁ : Finset (List (ZMod 2)) := {List.ofFn u0, List.ofFn u1}
  let v00 : Fin ((2 ^ 2 - 1) * 2) → ZMod 2 := fun _ ↦ 0
  let v11 : Fin ((2 ^ 2 - 1) * 2) → ZMod 2 := fun _ ↦ 1
  let v01 : Fin ((2 ^ 2 - 1) * 2) → ZMod 2 := fun i ↦ if i.1 % 2 = 0 then 0 else 1
  let v10 : Fin ((2 ^ 2 - 1) * 2) → ZMod 2 := fun i ↦ if i.1 % 2 = 0 then 1 else 0
  have hv00 : v00 ∈ C₂ := C₂.zero_mem
  have hv11 : v11 ∈ C₂ := by
    intro t
    have hslice : deinterleaveSlice 2 v11 t = u1 := by ext j; rfl
    rw [hslice]; exact hu1
  have hv01 : v01 ∈ C₂ := by
    intro t
    fin_cases t
    · have hslice : deinterleaveSlice 2 v01 ⟨0, by decide⟩ = u0 := by
        ext j; simp [deinterleaveSlice, v01, finProdFinEquiv, u0]
      rw [hslice]; exact hu0
    · have hslice : deinterleaveSlice 2 v01 ⟨1, by decide⟩ = u1 := by
        ext j; simp [deinterleaveSlice, v01, finProdFinEquiv, u1]
      rw [hslice]; exact hu1
  have hv10 : v10 ∈ C₂ := by
    intro t
    fin_cases t
    · have hslice : deinterleaveSlice 2 v10 ⟨0, by decide⟩ = u1 := by
        ext j; simp [deinterleaveSlice, v10, finProdFinEquiv, u1]
      rw [hslice]; exact hu1
    · have hslice : deinterleaveSlice 2 v10 ⟨1, by decide⟩ = u0 := by
        ext j; simp [deinterleaveSlice, v10, finProdFinEquiv, u0]
      rw [hslice]; exact hu0
  have hC₂_all : ∀ v ∈ C₂, v = v00 ∨ v = v11 ∨ v = v01 ∨ v = v10 := by
    have hset : ({⟨v00, hv00⟩, ⟨v11, hv11⟩, ⟨v01, hv01⟩, ⟨v10, hv10⟩} : Finset C₂) =
        Finset.univ := by
      apply Finset.eq_univ_of_card
      have hne01 : (⟨v00, hv00⟩ : C₂) ≠ ⟨v11, hv11⟩ := by
        intro h
        have h0 : (0 : ZMod 2) = 1 := congrFun (congrArg Subtype.val h) 0
        revert h0; decide
      have hne02 : (⟨v00, hv00⟩ : C₂) ≠ ⟨v01, hv01⟩ := by
        intro h
        have h0 : (0 : ZMod 2) = 1 := congrFun (congrArg Subtype.val h) 1
        revert h0; decide
      have hne03 : (⟨v00, hv00⟩ : C₂) ≠ ⟨v10, hv10⟩ := by
        intro h
        have h0 : (0 : ZMod 2) = 1 := congrFun (congrArg Subtype.val h) 0
        revert h0; decide
      have hne12 : (⟨v11, hv11⟩ : C₂) ≠ ⟨v01, hv01⟩ := by
        intro h
        have h0 : (1 : ZMod 2) = 0 := congrFun (congrArg Subtype.val h) 0
        revert h0; decide
      have hne13 : (⟨v11, hv11⟩ : C₂) ≠ ⟨v10, hv10⟩ := by
        intro h
        have h0 : (1 : ZMod 2) = 0 := congrFun (congrArg Subtype.val h) 1
        revert h0; decide
      have hne23 : (⟨v01, hv01⟩ : C₂) ≠ ⟨v10, hv10⟩ := by
        intro h
        have h0 : (0 : ZMod 2) = 1 := congrFun (congrArg Subtype.val h) 0
        revert h0; decide
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton, hcardC₂]
      · simp [hne23]
      · simp [hne12, hne13]
      · simp [hne01, hne02, hne03]
    intro v hv
    have hmem : (⟨v, hv⟩ : C₂) ∈
        ({⟨v00, hv00⟩, ⟨v11, hv11⟩, ⟨v01, hv01⟩, ⟨v10, hv10⟩} : Finset C₂) := by
      rw [hset]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hmem
    exact hmem
  let T₂ : Finset (List (ZMod 2)) := {List.ofFn v00, List.ofFn v11, List.ofFn v01}
  have hu0_list : List.ofFn u0 = [0, 0, 0] := by decide
  have hu1_list : List.ofFn u1 = [1, 1, 1] := by decide
  have hv00_list : List.ofFn v00 = [0, 0, 0, 0, 0, 0] := by decide
  have hv11_list : List.ofFn v11 = [1, 1, 1, 1, 1, 1] := by decide
  have hv01_list : List.ofFn v01 = [0, 1, 0, 1, 0, 1] := by decide
  have hv10_list : List.ofFn v10 = [1, 0, 1, 0, 1, 0] := by decide
  refine ⟨α, T₁, T₂, hα, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨u0, hu0, rfl⟩
    · exact ⟨u1, hu1, rfl⟩
  · intro c₁ hc₁ c₂ hc₂ hrot
    simp only [T₁, Finset.mem_insert, Finset.mem_singleton, hu0_list, hu1_list] at hc₁ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;>
      first | rfl | exact absurd hrot (by decide)
  · intro v hv
    rcases hC₁_all v hv with rfl | rfl
    · exact ⟨List.ofFn u0, by simp [T₁], List.IsRotated.refl _⟩
    · exact ⟨List.ofFn u1, by simp [T₁], List.IsRotated.refl _⟩
  · intro c hc
    simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨v00, hv00, rfl⟩
    · exact ⟨v11, hv11, rfl⟩
    · exact ⟨v01, hv01, rfl⟩
  · intro c₁ hc₁ c₂ hc₂ hrot
    simp only [T₂, Finset.mem_insert, Finset.mem_singleton,
      hv00_list, hv11_list, hv01_list] at hc₁ hc₂
    rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
      first | rfl | exact absurd hrot (by decide)
  · intro v hv
    rcases hC₂_all v hv with rfl | rfl | rfl | rfl
    · exact ⟨List.ofFn v00, by simp [T₂], List.IsRotated.refl _⟩
    · exact ⟨List.ofFn v11, by simp [T₂], List.IsRotated.refl _⟩
    · exact ⟨List.ofFn v01, by simp [T₂], List.IsRotated.refl _⟩
    · refine ⟨List.ofFn v01, by simp [T₂], ?_⟩
      rw [hv01_list, hv10_list]
      decide
  · dsimp only [T₁]
    rw [hu0_list, hu1_list]
    decide
  · have hdeg00 : IsDegenerated ([0, 0, 0, 0, 0, 0] : List (ZMod 2)) :=
      ⟨1, by decide, Nat.one_pos, one_dvd _, [0], rfl, by decide⟩
    have hdeg11 : IsDegenerated ([1, 1, 1, 1, 1, 1] : List (ZMod 2)) :=
      ⟨1, by decide, Nat.one_pos, one_dvd _, [1], rfl, by decide⟩
    have hdeg01 : IsDegenerated ([0, 1, 0, 1, 0, 1] : List (ZMod 2)) :=
      ⟨2, by decide, by decide, by decide, [0, 1], rfl, by decide⟩
    intro c hc
    simp only [T₂, Finset.mem_insert, Finset.mem_singleton, hv00_list, hv11_list, hv01_list] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  · dsimp only [T₂]
    rw [hv00_list, hv11_list, hv01_list]
    decide

/-- **Counterexample to `CoverCyclic.tex:665-667` (Example 1) at `r = 5`**: on
`doubleBinaryHammingCode 5 α` over `GaloisField 2 5` (`n = 31`), doubling every cyclic-orbit
representative `p` of `binaryCyclicHammingCode 5 α` as `p ++ p` yields a finite set `T` of
pairwise cyclically inequivalent degenerated codewords of `doubleBinaryHammingCode 5 α` with
`T.card ≥ 2164803 > 2162688 = 2 ^ (2 ^ 5 - 2 * 5 - 1) + 2 ^ (2 ^ (5 - 1))`. -/
theorem doubleBinaryHamming_degenerated_bound_counterexample_r_five :
    ∃ (α : (GaloisField 2 5)ˣ) (T : Finset (List (ZMod 2))),
      orderOf α = 2 ^ 5 - 1 ∧
      (∀ c ∈ T, ∃ v ∈ doubleBinaryHammingCode 5 α, c = List.ofFn v) ∧
      (∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂) ∧
      (∀ c ∈ T, IsDegenerated c) ∧
      2 ^ (2 ^ 5 - 2 * 5 - 1) + 2 ^ (2 ^ (5 - 1)) < T.card := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 5) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField 2 5) = 2 ^ 5 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 5 (by decide)]
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 5)ˣ)
  have hα : orderOf α = 2 ^ 5 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_units,
      GaloisField.card 2 5 (by decide)]
  have hα31 : (α : GaloisField 2 5) ^ 31 = 1 := by
    have h := congrArg Units.val (hα ▸ pow_orderOf_eq_one α)
    simpa using h
  let C₁ := binaryCyclicHammingCode 5 α
  let _ : Fintype C₁ := Fintype.ofFinite _
  have hcardC₁ : Fintype.card C₁ = 2 ^ 26 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      finrank_binaryCyclicHammingCode hcardK hα]
    norm_num
  let S₁ : Setoid C₁ :=
    { r := fun u₁ u₂ ↦ List.IsRotated (List.ofFn u₁.1) (List.ofFn u₂.1)
      iseqv := ⟨fun _ ↦ List.IsRotated.refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  let T₁ : Finset (List (ZMod 2)) := Finset.univ.image fun q : Quotient S₁ ↦ List.ofFn q.out.1
  let rep : C₁ → T₁ := fun u ↦
    ⟨List.ofFn (Quotient.mk S₁ u).out.1,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hT₁_sub : ∀ p ∈ T₁, ∃ u ∈ C₁, p = List.ofFn u := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q.out.1, q.out.2, rfl⟩
  have hT₁_inj : ∀ p₁ ∈ T₁, ∀ p₂ ∈ T₁, List.IsRotated p₁ p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hrot
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hp₂
    have hq : Quotient.mk S₁ q₁.out = Quotient.mk S₁ q₂.out := Quotient.sound hrot
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    subst hq; rfl
  have hrep_rot : ∀ u : C₁, List.IsRotated (rep u).1 (List.ofFn u.1) := fun u ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk S₁ u))
  have hfib_le : ∀ p : T₁, (Finset.univ.filter (fun u : C₁ ↦ rep u = p)).card ≤ 31 := by
    intro p
    let fib := Finset.univ.filter (fun u : C₁ ↦ rep u = p)
    have hsub_rot : ∀ u ∈ fib, ∃ k : Fin 31, List.ofFn u.1 = p.1.rotate k.1 := by
      intro u hu
      have hru : rep u = p := (Finset.mem_filter.mp hu).2
      have hrot : List.IsRotated p.1 (List.ofFn u.1) := hru ▸ hrep_rot u
      obtain ⟨k, hk, hrot_eq⟩ := List.isRotated_iff_mod.mp hrot
      obtain ⟨u₀, _, hp_eq⟩ := hT₁_sub p.1 p.2
      have hplen : p.1.length = 31 := by rw [hp_eq, List.length_ofFn]; rfl
      have hrot_mod : p.1.rotate (k % 31) = p.1.rotate k := by
        rcases Nat.lt_or_ge k 31 with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]
        · have hk31 : k = 31 := by omega
          subst hk31
          rw [Nat.mod_self, List.rotate_zero, ← hplen, List.rotate_length]
      exact ⟨⟨k % 31, Nat.mod_lt _ (by decide)⟩, hrot_eq.symm.trans hrot_mod.symm⟩
    let φ : fib → Fin 31 := fun u ↦ Classical.choose (hsub_rot u.1 u.2)
    have hφ_inj : Function.Injective φ := by
      intro u₁ u₂ hu
      have h1 := Classical.choose_spec (hsub_rot u₁.1 u₁.2)
      have h2 := Classical.choose_spec (hsub_rot u₂.1 u₂.2)
      have hval : (φ u₁ : ℕ) = (φ u₂ : ℕ) := congrArg Fin.val hu
      have hlist : List.ofFn u₁.1.1 = List.ofFn u₂.1.1 := h1.trans (hval ▸ h2.symm)
      exact Subtype.ext (Subtype.ext (List.ofFn_inj.mp hlist))
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  have hcard_T₁ : 2164803 ≤ T₁.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := rep)
      (s := (Finset.univ : Finset C₁)) (t := (Finset.univ : Finset T₁))
      fun u _ ↦ Finset.mem_univ (rep u)
    rw [Finset.card_univ, hcardC₁] at hsum
    have hle_sum : 2 ^ 26 ≤ ∑ _p : T₁, 31 :=
      hsum ▸ Finset.sum_le_sum fun p _ ↦ hfib_le p
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hle_sum
    omega
  let T : Finset (List (ZMod 2)) := T₁.image fun p ↦ p ++ p
  refine ⟨α, T, hα, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨u, hu, rfl⟩ := hT₁_sub p hp
    let v : Fin ((2 ^ 5 - 1) * 2) → ZMod 2 := fun i ↦ u ⟨i.1 % 31, Nat.mod_lt i.1 (by decide)⟩
    have hv_mem : v ∈ doubleBinaryHammingCode 5 α := by
      intro t
      rw [mem_binaryCyclicHammingCode_iff]
      let φ := ZMod.castHom (dvd_refl 2) (GaloisField 2 5)
      let g : Fin 31 → ZMod 2 := deinterleaveSlice 2 v t
      have hg_eq : ∀ j : Fin 31, g j = u ⟨(t.1 + 2 * j.1) % 31, Nat.mod_lt _ (by decide)⟩ :=
        fun j ↦ by simp [g, v, finProdFinEquiv]
      let Sval : GaloisField 2 5 := ∑ j : Fin (2 ^ 5 - 1), φ (g j) * (α : GaloisField 2 5) ^ j.1
      have hsum_sq : ∀ (s : Finset (Fin 31)) (f : Fin 31 → GaloisField 2 5),
          (∑ j ∈ s, f j) ^ 2 = ∑ j ∈ s, (f j) ^ 2 := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          have h2 : (2 : GaloisField 2 5) = 0 := by exact_mod_cast CharP.cast_eq_zero _ 2
          calc (f a + ∑ j ∈ s, f j) ^ 2
              = (f a) ^ 2 + (∑ j ∈ s, f j) ^ 2 + 2 * f a * (∑ j ∈ s, f j) := by ring
            _ = (f a) ^ 2 + (∑ j ∈ s, f j) ^ 2 := by rw [h2]; ring
      let e2 : Fin 31 ≃ Fin 31 :=
        { toFun := fun j ↦ ⟨(t.1 + 2 * j.1) % 31, Nat.mod_lt _ (by decide)⟩
          invFun := fun k ↦ ⟨(16 * (k.1 + 31 - t.1)) % 31, Nat.mod_lt _ (by decide)⟩
          left_inv := fun j ↦ by
            ext; dsimp only
            have ht2 : t.1 < 2 := t.2
            have hj31 : j.1 < 31 := j.2
            omega
          right_inv := fun k ↦ by
            ext; dsimp only
            have ht2 : t.1 < 2 := t.2
            have hk31 : k.1 < 31 := k.2
            omega }
      have hS_sq : (α : GaloisField 2 5) ^ t.1 * Sval ^ 2 = 0 := by
        have hS_sq' : Sval ^ 2 =
            ∑ j : Fin 31, φ (g j) * (α : GaloisField 2 5) ^ (2 * j.1) := by
          change (∑ j : Fin 31, φ (g j) * (α : GaloisField 2 5) ^ j.1) ^ 2 = _
          rw [hsum_sq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, ← pow_mul, mul_comm j.1 2]
          have hφ_sq : φ (g j) ^ 2 = φ (g j) := by
            rcases eq_or_ne (g j) 0 with h0 | hne
            · rw [h0, map_zero, zero_pow (by decide)]
            · have h1 : g j = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (g j) hne
              rw [h1, map_one, one_pow]
          rw [hφ_sq]
        rw [hS_sq', Finset.mul_sum]
        have hterm : ∑ j : Fin 31, (α : GaloisField 2 5) ^ t.1 *
            (φ (g j) * (α : GaloisField 2 5) ^ (2 * j.1)) =
            ∑ j : Fin 31, φ (u (e2 j)) * (α : GaloisField 2 5) ^ ((e2 j : Fin 31) : ℕ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hg_eq j]
          have hpow : (α : GaloisField 2 5) ^ t.1 * (α : GaloisField 2 5) ^ (2 * j.1) =
              (α : GaloisField 2 5) ^ ((t.1 + 2 * j.1) % 31) := by
            rw [← pow_add]
            have hdiv := Nat.div_add_mod (t.1 + 2 * j.1) 31
            conv_lhs => rw [← hdiv, pow_add, pow_mul, hα31, one_pow, one_mul]
          calc
            (α : GaloisField 2 5) ^ t.1 * (φ (u (e2 j)) * (α : GaloisField 2 5) ^ (2 * j.1))
                = φ (u (e2 j)) * ((α : GaloisField 2 5) ^ t.1 *
                    (α : GaloisField 2 5) ^ (2 * j.1)) := by ring
            _ = φ (u (e2 j)) * (α : GaloisField 2 5) ^ ((e2 j : Fin 31) : ℕ) := by
                  rw [hpow]; rfl
        rw [hterm, e2.sum_comp (fun k : Fin 31 ↦ φ (u k) * (α : GaloisField 2 5) ^ (k : ℕ))]
        exact (mem_binaryCyclicHammingCode_iff.mp hu)
      have hα_ne : (α : GaloisField 2 5) ^ t.1 ≠ 0 := pow_ne_zero _ α.ne_zero
      have hsq0 : Sval ^ 2 = 0 := (mul_eq_zero.mp hS_sq).resolve_left hα_ne
      exact eq_zero_of_pow_eq_zero hsq0
    refine ⟨v, hv_mem, ?_⟩
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi62 : i < 62 := by simpa using hi₁
    rw [List.getElem_ofFn]
    rcases lt_or_ge i 31 with hlt | hge
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (by simp [hge]), List.getElem_ofFn]
      congr 1; exact Fin.ext (by simp; omega)
  · intro c₁ hc₁ c₂ hc₂ hrot
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hc₂
    have hlen1 : p₁.length = 31 := by obtain ⟨u₁, _, rfl⟩ := hT₁_sub p₁ hp₁; simp
    have hlen2 : p₂.length = 31 := by obtain ⟨u₂, _, rfl⟩ := hT₁_sub p₂ hp₂; simp
    obtain ⟨k, _, hrot_eq⟩ := List.isRotated_iff_mod.mp hrot
    have hrot_31 : (p₁ ++ p₁).rotate k = p₁.rotate (k % 31) ++ p₁.rotate (k % 31) := by
      have hrot31 : (p₁ ++ p₁).rotate 31 = p₁ ++ p₁ := by
        rw [← hlen1, List.rotate_append_length_eq]
      have hmod_step : ∀ m : ℕ, (p₁ ++ p₁).rotate (m + 31) = (p₁ ++ p₁).rotate m := by
        intro m
        rw [add_comm m 31, ← List.rotate_rotate, hrot31]
      have hdiv : k = 31 * (k / 31) + k % 31 := (Nat.div_add_mod k 31).symm
      have hred : (p₁ ++ p₁).rotate k = (p₁ ++ p₁).rotate (k % 31) := by
        conv_lhs => rw [hdiv]
        induction (k / 31) with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_assoc, add_comm 31 (k % 31), ← add_assoc, hmod_step, ih]
      rw [hred]
      refine List.ext_getElem (by simp [List.length_rotate]) fun i hi₁ hi₂ ↦ ?_
      have hi62 : i < 62 := by simpa [hlen1] using hi₁
      have hget_pp : ∀ (m : ℕ) (hm : m < 62),
          (p₁ ++ p₁)[m]'(by simp [hlen1, hm]) =
            p₁[m % 31]'(by rw [hlen1]; exact Nat.mod_lt m (by decide)) := by
        intro m hm
        rcases lt_or_ge m 31 with hm31 | hm31
        · rw [List.getElem_append_left (by simpa [hlen1] using hm31)]
          congr 1; exact (Nat.mod_eq_of_lt hm31).symm
        · rw [List.getElem_append_right (by simpa [hlen1] using hm31)]
          congr 1; simp only [hlen1]; omega
      rw [List.getElem_rotate]
      have hlen_pp : (p₁ ++ p₁).length = 62 := by simp [hlen1]
      simp only [hlen_pp]
      rw [hget_pp ((i + k % 31) % 62) (Nat.mod_lt _ (by decide))]
      rcases lt_or_ge i 31 with hi31 | hi31
      · rw [List.getElem_append_left (by simpa [List.length_rotate, hlen1] using hi31),
          List.getElem_rotate]
        congr 1; simp only [hlen1]; omega
      · rw [List.getElem_append_right (by simpa [List.length_rotate, hlen1] using hi31),
          List.getElem_rotate]
        congr 1; simp only [hlen1, List.length_rotate]; omega
    rw [hrot_31] at hrot_eq
    have htake := congrArg (List.take 31) hrot_eq
    rw [List.take_left' (by simp [List.length_rotate, hlen1]), List.take_left' hlen2] at htake
    have hrot_12 : List.IsRotated p₁ p₂ := ⟨k % 31, htake⟩
    rw [hT₁_inj p₁ hp₁ p₂ hp₂ hrot_12]
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    have hlen : p.length = 31 := by obtain ⟨u, _, rfl⟩ := hT₁_sub p hp; simp
    refine ⟨31, by simp [hlen], by decide, by simp [hlen], p, hlen, ?_⟩
    simp [hlen]
  · have hinj : Set.InjOn (fun p : List (ZMod 2) ↦ p ++ p) (T₁ : Set (List (ZMod 2))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hlen1 : p₁.length = 31 := by obtain ⟨u₁, _, rfl⟩ := hT₁_sub p₁ hp₁; simp
      have hlen2 : p₂.length = 31 := by obtain ⟨u₂, _, rfl⟩ := hT₁_sub p₂ hp₂; simp
      have htake := congrArg (List.take 31) heq
      simpa [List.take_left', hlen1, hlen2] using htake
    rw [Finset.card_image_of_injOn hinj]
    have hnum : 2 ^ (2 ^ 5 - 2 * 5 - 1) + 2 ^ (2 ^ (5 - 1)) = 2162688 := by decide
    omega

end Papers.arxiv_2607_14840

