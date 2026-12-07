module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, Ferruh
   Özbudak, "Some structural properties of mixed orthogonal arrays and their irredundancy",
   arXiv:2603.18568 (v1), https://arxiv.org/abs/2603.18568. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18568.LinearMOACorrespondence

/-!
# Irredundant Mixed Orthogonal Arrays and Constructions from Error-Block Codes

This module formalizes Section 6 of Maryam Bajalan, Peter Boyvalenkov, and Ferruh Özbudak,
*Some structural properties of mixed orthogonal arrays and their irredundancy*
(`arXiv:2603.18568v1`), under standard Lean axioms. Concrete Section 6 worked examples are
formalized in `IrredundantMOAExample`.

## Main declarations

* `IsIrredundantMOA`, `IsLinearIrMOA`, `IsIrredundantMOA.nonempty`, `IsIrredundantMOA.injective`:
  irredundant mixed orthogonal arrays (IrMOAs) of strength `t` whose `(s - t)`-column subarrays
  have pairwise distinct rows, their `F`-linear specialization, and basic structural properties.
* `isIrredundantMOA_iff_succ_le_minHammingDist`, `isLinearIrMOA_iff_succ_le_minHammingDist`:
  characterization of irredundancy by `t + 1 ≤ d_H`.
* `irMOA_head_prod_le_tail_prod`, `two_mul_le_of_isIrredundantMOA`: necessary product inequality
  `∏_{i < t} q^{n_i} ≤ ∏_{t ≤ i} q^{n_i}` and strength bound `2 * t ≤ s`.
* `isIrMOAMDS_iff_minIndex_eq_one_of_half_strength`,
  `isErrorBlockMDS_rho_map_iff_minIndex_eq_one`: characterization of MDS IrMOAs (and their
  corresponding error-block codes under `rho`) at extremal strength `t = ⌊s / 2⌋` via
  `minIndex = 1`.
* `two_mul_min_strength_le_blockLength`, `isLinearIrMOA_rho_symm_map_iff`,
  `isLinearIrMOA_rho_symm_map_euclideanDual_iff`, `both_isLinearIrMOA_iff`: construction of
  `F`-linear IrMOAs as preimages `(rho b).symm` of linear error-block codes and their Euclidean
  duals.

## Source correspondence

* Definition 6.1 (`\cite{GBZ2016}`): `IsIrredundantMOA`, `IsLinearIrMOA`.
* Lemma 6.2 (`\cite[Lemma 3]{SSCZ2022}`):
  `isIrredundantMOA_iff_succ_le_minHammingDist`, `isLinearIrMOA_iff_succ_le_minHammingDist`.
* Theorem 6.4: `irMOA_head_prod_le_tail_prod`.
* Corollary 6.5: `two_mul_le_of_isIrredundantMOA`.
* Theorem 6.6 and Corollary 6.7 (Section 6.1):
  `isIrMOAMDS_iff_minIndex_eq_one_of_half_strength`, `isErrorBlockMDS_rho_map_iff_minIndex_eq_one`.
* Theorem 6.9 (Section 6.2): `two_mul_min_strength_le_blockLength`,
  `isLinearIrMOA_rho_symm_map_iff`, `isLinearIrMOA_rho_symm_map_euclideanDual_iff`,
  `both_isLinearIrMOA_iff`.

## Formalization Notes

* Lemma 6.2 (`isIrredundantMOA_iff_succ_le_minHammingDist`) includes the non-degeneracy
  guard `2 ≤ Fintype.card ι` (automatically satisfied for `t ≥ 1` over nontrivial alphabets or
  for `C ≠ ⊥`) because `Set.hammingMinDist` totalizes the minimum Hamming distance of a `1`-row
  array to `0`.
* Theorem 6.6 (`isIrMOAMDS_iff_minIndex_eq_one_of_half_strength` and
  `isErrorBlockMDS_rho_map_iff_minIndex_eq_one`) conditions the exponent-sum hypothesis on
  `s = 2 * t + 1` to avoid the out-of-bounds index `n_{2t+1}` when `s = 2 * t`.
* In Theorem 6.9 (items 2(a) and 2(b)), applying Theorem 5.5 directly to the
  Euclidean dual `C^\perp` establishes both equivalences unconditionally for all finite fields and
  block sizes without requiring the trace-duality parity condition on `q` and `n`.
-/

public section

namespace Papers.arxiv_2603_18568

open Finset Submodule TauCeti

/-! ### Definition of Irredundant Mixed Orthogonal Arrays -/

/-- A mixed orthogonal array `A` of strength `t` is *irredundant* (`IrMOA`) if every
`(s - t)`-column subarray has pairwise distinct rows. -/
@[expose] def IsIrredundantMOA {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] (A : ι → ∀ j : Fin s, α j) (t : ℕ) : Prop :=
  IsMixedOrthogonalArray A t ∧
    ∀ (cols : Fin (s - t) ↪ Fin s),
      Function.Injective (fun r : ι ↦ fun k : Fin (s - t) ↦ A r (cols k))

/-- Unfolding equivalence for `IsIrredundantMOA`. -/
theorem isIrredundantMOA_iff {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] (A : ι → ∀ j : Fin s, α j) (t : ℕ) :
    IsIrredundantMOA A t ↔
      IsMixedOrthogonalArray A t ∧
        ∀ (cols : Fin (s - t) ↪ Fin s),
          Function.Injective (fun r : ι ↦ fun k : Fin (s - t) ↦ A r (cols k)) :=
  Iff.rfl

/-- An irredundant MOA of strength `t` is a mixed orthogonal array of strength `t`. -/
theorem IsIrredundantMOA.isMixedOrthogonalArray {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] {A : ι → ∀ j : Fin s, α j} {t : ℕ}
    (hA : IsIrredundantMOA A t) : IsMixedOrthogonalArray A t :=
  hA.1

/-- An irredundant MOA of positive strength `1 ≤ t ≤ s` over alphabets of cardinality at least `2`
has at least `2` rows. -/
theorem IsIrredundantMOA.two_le_card {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] {A : ι → ∀ j : Fin s, α j} {t : ℕ}
    (hA : IsIrredundantMOA A t) (ht : 1 ≤ t) (hts : t ≤ s)
    (hα : ∀ j : Fin s, 2 ≤ Fintype.card (α j)) : 2 ≤ Fintype.card ι := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hA.1.1
  let cols : Fin t ↪ Fin s := Fin.castLEEmb hts
  have hprod := hA.1.prod_card_le_card cols
  let k₀ : Fin t := ⟨0, ht⟩
  have h2 : 2 ≤ ∏ k : Fin t, Fintype.card (α (cols k)) :=
    (hα (cols k₀)).trans
      (Finset.single_le_prod (fun k _ ↦ Nat.one_le_of_lt (hA.1.2.1 (cols k)))
        (Finset.mem_univ k₀))
  exact h2.trans hprod

/-- An irredundant MOA has a nonempty row index set. -/
theorem IsIrredundantMOA.nonempty {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] {A : ι → ∀ j : Fin s, α j} {t : ℕ}
    (hA : IsIrredundantMOA A t) : Nonempty ι :=
  Fintype.card_pos_iff.mp hA.1.1

/-- An irredundant MOA has pairwise distinct rows (`Function.Injective A`). -/
theorem IsIrredundantMOA.injective {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] {A : ι → ∀ j : Fin s, α j} {t : ℕ}
    (hA : IsIrredundantMOA A t) : Function.Injective A :=
  fun _ _ h ↦ hA.2 (Fin.castLEEmb (Nat.sub_le s t)) (funext fun _ ↦ congrFun h _)

/-- An `F`-subspace `C` of `∀ j : Fin s, E j` is an `F`-linear irredundant mixed orthogonal array
of strength `t` if its row inclusion `C → ∀ j : Fin s, E j` is an irredundant MOA of strength `t`.
-/
@[expose] def IsLinearIrMOA (F : Type*) [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module F (E j)] [∀ j, Fintype (E j)]
    (C : Submodule F (∀ j : Fin s, E j)) (t : ℕ) : Prop :=
  @IsIrredundantMOA C (Fintype.ofFinite C) s E _
    (fun c : C ↦ (c : ∀ j : Fin s, E j)) t

/-- Unfolding equivalence for `IsLinearIrMOA`. -/
theorem isLinearIrMOA_iff (F : Type*) [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module F (E j)] [∀ j, Fintype (E j)]
    (C : Submodule F (∀ j : Fin s, E j)) (t : ℕ) :
    IsLinearIrMOA F C t ↔
      @IsIrredundantMOA C (Fintype.ofFinite C) s E _
        (fun c : C ↦ (c : ∀ j : Fin s, E j)) t :=
  Iff.rfl

/-- Every `F`-linear irredundant MOA of strength `t` is an `F`-linear MOA of strength `t`. -/
theorem IsLinearIrMOA.isLinearMOA {F : Type*} [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module F (E j)] [∀ j, Fintype (E j)]
    {C : Submodule F (∀ j : Fin s, E j)} {t : ℕ}
    (hC : IsLinearIrMOA F C t) : IsLinearMOA F C t :=
  hC.1

/-! ### Minimum Hamming Distance Characterization (`Lemma m88`) -/

/-- **Lemma `m88` (`\cite[Lemma 3]{SSCZ2022}`)**: an MOA `A` of strength `t ≤ s` with distinct rows
(`2 ≤ |ι|` and `Function.Injective A`) is irredundant if and only if its minimum Hamming distance
satisfies `t + 1 ≤ arrayMinHammingDist A`. -/
theorem isIrredundantMOA_iff_succ_le_minHammingDist {ι : Type*} [Fintype ι]
    {s : ℕ} {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {A : ι → ∀ j : Fin s, α j} (hA_inj : Function.Injective A)
    (hcard : 2 ≤ Fintype.card ι) {t : ℕ} (hA : IsMixedOrthogonalArray A t) (ht : t ≤ s) :
    IsIrredundantMOA A t ↔ t + 1 ≤ arrayMinHammingDist A := by
  constructor
  · intro hIrr
    by_contra! hlt
    have hle : arrayMinHammingDist A ≤ t := Nat.lt_succ_iff.mp hlt
    obtain ⟨r₀, r₁, hr01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    have hrange_nt : (Set.range A).Nontrivial :=
      ⟨A r₀, Set.mem_range_self r₀, A r₁, Set.mem_range_self r₁, fun h ↦ hr01 (hA_inj h)⟩
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab_ne, hab_dist⟩ :=
      Set.exists_hammingDist_eq_hammingMinDist hrange_nt
    have hab : a ≠ b := fun h ↦ hab_ne (congrArg A h)
    let diff : Finset (Fin s) := Finset.univ.filter (fun j : Fin s ↦ A a j ≠ A b j)
    have hdiff_card : diff.card ≤ t := by
      change hammingDist (A a) (A b) ≤ t
      rw [hab_dist]
      exact hle
    obtain ⟨D, hdiffD, hDcard⟩ := Finset.exists_superset_card_eq hdiff_card (by simpa using ht)
    let rem : Finset (Fin s) := Finset.univ \ D
    have hrem_card : rem.card = s - t := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin,
        hDcard]
    let cols : Fin (s - t) ↪ Fin s :=
      ⟨fun k ↦ ((rem.equivFinOfCardEq hrem_card).symm k).1,
        fun k₁ k₂ hk ↦ (rem.equivFinOfCardEq hrem_card).symm.injective (Subtype.ext hk)⟩
    have hproj_eq :
        (fun k : Fin (s - t) ↦ A a (cols k)) = (fun k : Fin (s - t) ↦ A b (cols k)) := by
      ext k
      have hk_rem : cols k ∈ rem := ((rem.equivFinOfCardEq hrem_card).symm k).2
      have hk_notD : cols k ∉ D := (Finset.mem_sdiff.mp hk_rem).2
      have hk_notDiff : cols k ∉ diff := fun hmem ↦ hk_notD (hdiffD hmem)
      simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk_notDiff
      exact hk_notDiff
    exact hab (hIrr.2 cols hproj_eq)
  · intro hd
    refine ⟨hA, fun cols a b hab ↦ ?_⟩
    by_contra hne
    have hAne : A a ≠ A b := fun h ↦ hne (hA_inj h)
    have hd_le : t + 1 ≤ hammingDist (A a) (A b) :=
      hd.trans (Set.hammingMinDist_le (Set.mem_range_self a) (Set.mem_range_self b) hAne)
    have hsub :
        Finset.univ.filter (fun j : Fin s ↦ A a j ≠ A b j) ⊆
          Finset.univ \ Finset.univ.image cols := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_image, not_exists] at hj ⊢
      intro k hkj
      apply hj
      rw [← hkj]
      exact congrFun hab k
    have hcomp_card : (Finset.univ \ Finset.univ.image cols).card = t := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ cols.injective, Finset.card_univ, Fintype.card_fin]
      omega
    have hdist_le : hammingDist (A a) (A b) ≤ t := by
      rw [hammingDist, ← hcomp_card]
      exact Finset.card_le_card hsub
    omega

/-- Specialization of Lemma `m88` to `F`-linear mixed orthogonal arrays: a nonzero `F`-linear MOA
`C` of strength `t ≤ s` is irredundant if and only if `t + 1 ≤ arrayMinHammingDist`. -/
theorem isLinearIrMOA_iff_succ_le_minHammingDist {F : Type*} [Field F] {s : ℕ}
    {E : Fin s → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module F (E j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    {C : Submodule F (∀ j : Fin s, E j)} {t : ℕ}
    (hC : IsLinearMOA F C t) (hC_ne : C ≠ ⊥) (ht : t ≤ s) :
    IsLinearIrMOA F C t ↔
      t + 1 ≤ arrayMinHammingDist (fun c : C ↦ (c : ∀ j : Fin s, E j)) := by
  classical
  let instFinC : Fintype C := Fintype.ofFinite C
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := (Submodule.ne_bot_iff C).mp hC_ne
  have hcard : 2 ≤ @Fintype.card C instFinC := by
    have h01 : (0 : C) ≠ ⟨c₀, hc₀⟩ := fun h ↦ hc₀_ne (congrArg Subtype.val h).symm
    have h1 : 1 < @Fintype.card C instFinC :=
      (@Fintype.one_lt_card_iff C instFinC).mpr ⟨0, ⟨c₀, hc₀⟩, h01⟩
    omega
  have hmoa : @IsMixedOrthogonalArray C instFinC s E _
      (fun c : C ↦ (c : ∀ j : Fin s, E j)) t := hC
  simpa only [IsLinearIrMOA] using
    @isIrredundantMOA_iff_succ_le_minHammingDist C instFinC s E _ _
      (fun c : C ↦ (c : ∀ j : Fin s, E j)) Subtype.val_injective hcard t hmoa ht

/-! ### Necessary Condition on Alphabet Sizes and Strength (`Theorem m66` & `Corollary m87`) -/

/-- **Theorem `m66` (Section 6)**: in any irredundant MOA `A` of strength `t ≤ s` with
non-increasing alphabet exponents `n_0 ≥ n_1 ≥ ... ≥ n_{s-1} ≥ 1`, the product of the first `t`
alphabet sizes is at most the product of the remaining `s - t` alphabet sizes. -/
theorem irMOA_head_prod_le_tail_prod {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)]
    {A : ι → ∀ j : Fin s, α j} {t : ℕ}
    (hA : IsIrredundantMOA A t) (ht : t ≤ s) (q : ℕ) (n : Fin s → ℕ)
    (hn_anti : Antitone n) (hn_pos : ∀ j, 1 ≤ n j)
    (hcard : ∀ j, Fintype.card (α j) = q ^ n j) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), q ^ n i ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ t ≤ i.1), q ^ n i := by
  classical
  have : Nonempty ι := hA.nonempty
  obtain ⟨h1, h2, _⟩ := moa_singleton_bound hA.injective hA.1 ht q n hn_anti hn_pos hcard
  have hone_le_all : ∀ i : Fin s, 1 ≤ q ^ n i := fun i ↦ by
    have hpos : 0 < Fintype.card (α i) := hA.1.2.1 i
    rw [hcard i] at hpos
    exact hpos
  by_cases hcard2 : 2 ≤ Fintype.card ι
  · have hd : t + 1 ≤ arrayMinHammingDist A :=
      (isIrredundantMOA_iff_succ_le_minHammingDist hA.injective hcard2 hA.1 ht).mp hA
    have hsub :
        Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1) ⊆
          Finset.univ.filter (fun i : Fin s ↦ t ≤ i.1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    exact h1.trans (h2.trans (Finset.prod_le_prod_of_subset_of_one_le hsub
      fun i _ _ ↦ hone_le_all i))
  · have hcard1 : Fintype.card ι ≤ 1 := by omega
    have hprod1 : 1 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ t ≤ i.1), q ^ n i :=
      Finset.one_le_prod fun i _ ↦ hone_le_all i
    exact h1.trans (hcard1.trans hprod1)

/-- **Corollary `m87` (Section 6)**: the strength `t` of any irredundant MOA over an alphabet base
`q ≥ 2` satisfies `2 * t ≤ s`. -/
theorem two_mul_le_of_isIrredundantMOA {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)]
    {A : ι → ∀ j : Fin s, α j} {t : ℕ}
    (hA : IsIrredundantMOA A t) (ht : t ≤ s) {q : ℕ} (hq : 2 ≤ q) (n : Fin s → ℕ)
    (hn_anti : Antitone n) (hn_pos : ∀ j, 1 ≤ n j)
    (hcard : ∀ j, Fintype.card (α j) = q ^ n j) :
    2 * t ≤ s := by
  have hprod := irMOA_head_prod_le_tail_prod hA ht q n hn_anti hn_pos hcard
  by_cases hts : t = s
  · subst hts
    have htail_empty : Finset.univ.filter (fun i : Fin t ↦ t ≤ i.1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact i.2
    have hhead_univ : Finset.univ.filter (fun i : Fin t ↦ i.1 < t) = Finset.univ := by
      ext i
      simp
    rw [htail_empty, Finset.prod_empty, hhead_univ] at hprod
    by_cases ht0 : t = 0
    · omega
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      let i₀ : Fin t := ⟨0, ht_pos⟩
      have hge2 : 2 ≤ ∏ i : Fin t, q ^ n i := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ q ^ n i₀ :=
              (Nat.pow_le_pow_left hq 1).trans
                (Nat.pow_le_pow_right (by omega : 0 < q) (hn_pos i₀))
          _ ≤ ∏ i : Fin t, q ^ n i :=
              Finset.single_le_prod (fun i _ ↦ Nat.one_le_pow (n i) q (by omega))
                (Finset.mem_univ i₀)
      omega
  · have ht_lt : t < s := Nat.lt_of_le_of_ne ht hts
    let idx : Fin s := ⟨t, ht_lt⟩
    let B := q ^ n idx
    have hB_gt : 1 < B := by
      have hpow : 2 ^ 1 ≤ B :=
        (Nat.pow_le_pow_left hq 1).trans (Nat.pow_le_pow_right (by omega : 0 < q) (hn_pos idx))
      omega
    have hhead_card : (Finset.univ.filter (fun i : Fin s ↦ i.1 < t)).card = t := by
      have himg :
          (Finset.univ.filter (fun i : Fin s ↦ i.1 < t)).image Fin.val = Finset.range t := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hm
          exact ⟨⟨m, hm.trans ht_lt⟩, hm, rfl⟩
      calc
        (Finset.univ.filter (fun i : Fin s ↦ i.1 < t)).card
          = ((Finset.univ.filter (fun i : Fin s ↦ i.1 < t)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ = (Finset.range t).card := congrArg Finset.card himg
        _ = t := Finset.card_range t
    have htail_card : (Finset.univ.filter (fun i : Fin s ↦ t ≤ i.1)).card = s - t := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin s ↦ i.1 < t))
          (Finset.univ.filter (fun i : Fin s ↦ t ≤ i.1)) := by
        rw [Finset.disjoint_filter]
        intro i _ hlt hge
        omega
      have hunion :
          Finset.univ.filter (fun i : Fin s ↦ i.1 < t) ∪
            Finset.univ.filter (fun i : Fin s ↦ t ≤ i.1) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      have hsum := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hhead_card, Finset.card_univ, Fintype.card_fin]
        at hsum
      omega
    have hB_head : B ^ t ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), q ^ n i := by
      calc
        B ^ t = ∏ _i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), B := by
            rw [Finset.prod_const, hhead_card]
        _ ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), q ^ n i := by
            refine Finset.prod_le_prod fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Nat.pow_le_pow_right (by omega : 0 < q)
              (hn_anti (Fin.mk_le_mk.mpr (by omega)))
    have htail_B : ∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ t ≤ j.1), q ^ n j ≤ B ^ (s - t) := by
      calc
        ∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ t ≤ j.1), q ^ n j
          ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin s ↦ t ≤ j.1), B := by
              refine Finset.prod_le_prod fun j hj ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Nat.pow_le_pow_right (by omega : 0 < q) (hn_anti (Fin.mk_le_mk.mpr hj))
        _ = B ^ (s - t) := by rw [Finset.prod_const, htail_card]
    have hpow_le : B ^ t ≤ B ^ (s - t) := hB_head.trans (hprod.trans htail_B)
    have hts_le : t ≤ s - t := (Nat.pow_le_pow_iff_right hB_gt).mp hpow_le
    omega

/-! ### MDS Irredundant Mixed Orthogonal Arrays (`Theorem cor:extreme_cases`) -/

private lemma prod_init_pred_lt_prod_init {s t q : ℕ} (hq : 2 ≤ q) (ht1 : 1 ≤ t) (hts : t ≤ s)
    {n : Fin s → ℕ} (hn_pos : ∀ j, 1 ≤ n j) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1), q ^ n i <
      ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), q ^ n i := by
  let lastIdx : Fin s := ⟨t - 1, by omega⟩
  have hlast_mem : lastIdx ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t) := by
    simp [lastIdx]; omega
  have hlast_not : lastIdx ∉ Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1) := by
    simp [lastIdx]
  have hsub_lt :
      Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1) ⊂
        Finset.univ.filter (fun i : Fin s ↦ i.1 < t) := by
    refine ⟨fun i hi ↦ ?_, fun hnot ↦ hlast_not (hnot hlast_mem)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hq_last : 2 ≤ q ^ n lastIdx :=
    (Nat.pow_le_pow_left hq 1).trans (Nat.pow_le_pow_right (by omega : 0 < q) (hn_pos lastIdx))
  have hge2 : 2 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t) \
      Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1), q ^ n i :=
    hq_last.trans (Finset.single_le_prod (fun i _ ↦ Nat.one_le_pow (n i) q (by omega))
      (Finset.mem_sdiff.mpr ⟨hlast_mem, hlast_not⟩))
  have hpos_left : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1), q ^ n i :=
    Finset.prod_pos fun i _ ↦ Nat.pow_pos (by omega : 0 < q)
  calc
    ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1), q ^ n i
      < (∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1), q ^ n i) * 2 := by omega
    _ ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1), q ^ n i) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t) \
            Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1), q ^ n i :=
        Nat.mul_le_mul_left _ hge2
    _ = ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), q ^ n i :=
        (mul_comm _ _).trans (Finset.prod_sdiff hsub_lt.le)

/-- **Theorem `cor:extreme_cases` (Section 6.1)**: for an irredundant MOA `A` of extremal strength
`t = s / 2` with non-increasing alphabet exponents `n_0 ≥ ... ≥ n_{s-1} ≥ 1` (satisfying
`∑_{j ≥ t} n_j = ∑_{i < t} n_i` in the odd case `s = 2 * t + 1`), `A` is MDS if and only if
`minIndex A t = 1`. -/
theorem isIrMOAMDS_iff_minIndex_eq_one_of_half_strength {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {A : ι → ∀ j : Fin s, α j} {t : ℕ}
    (hA : IsIrredundantMOA A t) {q : ℕ} (hq : 2 ≤ q) (n : Fin s → ℕ)
    (hn_anti : Antitone n) (hn_pos : ∀ j, 1 ≤ n j)
    (hcard : ∀ j, Fintype.card (α j) = q ^ n j) (ht_half : t = s / 2)
    (hs_odd : s = 2 * t + 1 →
      ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ t ≤ j.1), n j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), n i) :
    IsMOAMDS A ↔ minIndex A t = 1 := by
  have : Nonempty ι := hA.nonempty
  have ht_le : t ≤ s := by omega
  have hd_le_s : arrayMinHammingDist A ≤ s := by
    calc
      arrayMinHammingDist A = Set.hammingMinDist (Set.range A) := rfl
      _ ≤ Fintype.card (Fin s) := Set.hammingMinDist_le_card
      _ = s := Fintype.card_fin s
  obtain ⟨h1, h2, h3⟩ := moa_singleton_bound hA.injective hA.1 ht_le q n hn_anti hn_pos hcard
  have hs_cases : s = 2 * t ∨ s = 2 * t + 1 := by omega
  by_cases ht0 : t = 0
  · subst ht0
    rcases hs_cases with hs_even | hs_odd_eq
    · have hs0 : s = 0 := by omega
      subst hs0
      rw [isMOAMDS_iff, minIndex_eq_one_iff hA.1 (fun a _ _ ↦ Fin.elim0 a) le_rfl]
      have he1 : Finset.univ.filter (fun i : Fin 0 ↦ arrayMinHammingDist A ≤ i.1 + 1) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i
      have he2 : Finset.univ.filter (fun i : Fin 0 ↦ i.1 < 0) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i
      rw [he1, he2, Finset.prod_empty]
    · exfalso
      have hs1 : s = 1 := by omega
      have hsum0 := hs_odd hs_odd_eq
      have hi0 : Finset.univ.filter (fun i : Fin s ↦ i.1 < 0) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
      have hj0 : Finset.univ.filter (fun j : Fin s ↦ 0 ≤ j.1) = Finset.univ := by
        ext j; simp
      rw [hi0, hj0, Finset.sum_empty] at hsum0
      have hmem : (⟨0, by omega⟩ : Fin s) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) hmem
      have hpos0 := hn_pos ⟨0, by omega⟩
      omega
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have hcard2 : 2 ≤ Fintype.card ι := by
    let i₀ : Fin s := ⟨0, by omega⟩
    have hi₀ : i₀ ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht_pos
    have hq_le : 2 ≤ q ^ n i₀ :=
      (Nat.pow_le_pow_left hq 1).trans (Nat.pow_le_pow_right (by omega : 0 < q) (hn_pos i₀))
    have hprod_ge : 2 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), q ^ n i :=
      hq_le.trans (Finset.single_le_prod (fun i _ ↦ Nat.one_le_pow (n i) q (by omega)) hi₀)
    exact hprod_ge.trans h1
  have hd_ge : t + 1 ≤ arrayMinHammingDist A :=
    (isIrredundantMOA_iff_succ_le_minHammingDist hA.injective hcard2 hA.1 ht_le).mp hA
  rcases hs_cases with hs_even | hs_odd_eq
  · have hd_eq : arrayMinHammingDist A = s - t + 1 := by
      by_contra hd_ne
      have hd_ge2 : t + 2 ≤ arrayMinHammingDist A := by omega
      have hsub :
          Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - arrayMinHammingDist A + 1) ⊆
            Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      have hle_tail :
          ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - arrayMinHammingDist A + 1),
              q ^ n i ≤
            ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1), q ^ n i :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          fun i _ _ ↦ Nat.one_le_pow (n i) q (by omega)
      have hcontra := h1.trans (h2.trans (h3.trans hle_tail))
      exact not_lt_of_ge hcontra (prod_init_pred_lt_prod_init hq ht_pos ht_le hn_pos)
    exact isMOAMDS_iff_minIndex_eq_one_of_dist_eq hA.injective hA.1 ht_le q n hn_anti hn_pos
      hcard hd_eq
  · have hd_le2 : arrayMinHammingDist A ≤ t + 2 := by
      by_contra hgt
      have hd_ge3 : t + 3 ≤ arrayMinHammingDist A := by omega
      have hsub :
          Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - arrayMinHammingDist A + 1) ⊆
            Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      have hle_tail :
          ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - arrayMinHammingDist A + 1),
              q ^ n i ≤
            ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t - 1), q ^ n i :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          fun i _ _ ↦ Nat.one_le_pow (n i) q (by omega)
      have hcontra := h1.trans (h2.trans (h3.trans hle_tail))
      exact not_lt_of_ge hcontra (prod_init_pred_lt_prod_init hq ht_pos ht_le hn_pos)
    have hd_cases : arrayMinHammingDist A = t + 1 ∨ arrayMinHammingDist A = t + 2 := by omega
    rcases hd_cases with hd1 | hd2
    · have hfilt :
          Finset.univ.filter (fun j : Fin s ↦ arrayMinHammingDist A ≤ j.1 + 1) =
            Finset.univ.filter (fun j : Fin s ↦ t ≤ j.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd1]
        omega
      have hsum_eq :
          ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ arrayMinHammingDist A ≤ j.1 + 1), n j =
            ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), n i := by
        rw [hfilt]
        exact hs_odd hs_odd_eq
      exact isMOAMDS_iff_minIndex_eq_one_of_sum_eq hA.1 ht_le q n hn_anti hcard hsum_eq
    · have hd_s : arrayMinHammingDist A = s - t + 1 := by omega
      exact isMOAMDS_iff_minIndex_eq_one_of_dist_eq hA.injective hA.1 ht_le q n hn_anti hn_pos
        hcard hd_s

/-- **Corollary (Section 6.1)**: under the hypotheses of Theorem `cor:extreme_cases`, for an
`F`-linear irredundant MOA `C` of strength `t = s / 2`, the image error-block code
`C.map (rho b).toLinearMap` is error-block MDS if and only if `minIndex = 1`. -/
theorem isErrorBlockMDS_rho_map_iff_minIndex_eq_one {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {s : ℕ} {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    {C : Submodule F (∀ i : Fin s, E i)} {t : ℕ}
    (hC : IsLinearIrMOA F C t) (ht_half : t = s / 2)
    (hn_anti : Antitone n) (hn_pos : ∀ i, 1 ≤ n i)
    (hs_odd : s = 2 * t + 1 →
      ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ t ≤ j.1), n j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), n i) :
    IsErrorBlockMDS n (C.map (rho b).toLinearMap) ↔
      @minIndex C (Fintype.ofFinite C) s E _ (fun c : C ↦ (c : ∀ i, E i)) t = 1 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  let instFinC : Fintype C := Fintype.ofFinite C
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcard : ∀ i : Fin s, Fintype.card (E i) = q ^ n i := by
    intro i
    rw [Module.card_eq_pow_finrank (K := F) (V := E i),
      Module.finrank_eq_card_basis (b i), Fintype.card_fin]
  have hmds_iff :
      IsErrorBlockMDS n (C.map (rho b).toLinearMap) ↔
        @IsMOAMDS C instFinC s E _ _ (fun c : C ↦ (c : ∀ i, E i)) := by
    rw [isErrorBlockMDS_iff_finrank_eq, isMOAMDS_iff]
    have hfin_eq : Module.finrank F (C.map (rho b).toLinearMap) = Module.finrank F C :=
      (isLinearMOAEquivCode b C).finrank_eq.symm
    have hdist_eq :
        piMinDist n (C.map (rho b).toLinearMap) =
          arrayMinHammingDist (fun c : C ↦ (c : ∀ i, E i)) :=
      piMinDist_rho_map_eq_arrayMinHammingDist b C
    rw [hfin_eq, hdist_eq]
    simp_rw [hcard]
    rw [Finset.prod_pow_eq_pow_sum, @Module.card_eq_pow_finrank F C _ _ _ _ instFinC]
    exact ⟨fun h ↦ congrArg (q ^ ·) h, fun h ↦ Nat.pow_right_injective (by omega : 1 < q) h⟩
  have hIrr : @IsIrredundantMOA C instFinC s E _ (fun c : C ↦ (c : ∀ i, E i)) t := hC
  rw [hmds_iff]
  exact @isIrMOAMDS_iff_minIndex_eq_one_of_half_strength C instFinC s E _ _
    (fun c : C ↦ (c : ∀ i, E i)) t hIrr q hq n hn_anti hn_pos hcard
    ht_half hs_odd

/-! ### Construction of `𝔽_q`-Linear Irredundant MOAs (`Theorem latest`) -/

/-- **Theorem `latest` (length bound, Section 6.2)**: for any `F`-linear error-block code `C` with
positive block sizes, `2 * min (d_π(C⊥) - 1) (d_π(C) - 1) ≤ blockLength n`. -/
theorem two_mul_min_strength_le_blockLength {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    {n : Fin s → ℕ} (hn_pos : ∀ i, 1 ≤ n i) (C : LinearCode F (BlockCoord n)) :
    2 * min (piMinDist n C.euclideanDual - 1) (piMinDist n C - 1) ≤ blockLength n := by
  have hsum := piMinDist_add_piMinDist_euclideanDual_le n hn_pos C
  omega

/-- **Theorem `latest` (item 1, Section 6.2)**: for a nontrivial proper `F`-linear error-block
code `C`, its preimage `C.map (rho b).symm.toLinearMap` is an `F`-linear irredundant MOA of
strength `piMinDist n C.euclideanDual - 1` if and only if
`piMinDist n C.euclideanDual ≤ piMinDist n C`. -/
theorem isLinearIrMOA_rho_symm_map_iff {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    {C : LinearCode F (BlockCoord n)} (hC_ne : C ≠ ⊥) (hC_top : C ≠ ⊤) :
    IsLinearIrMOA F (C.map (rho b).symm.toLinearMap) (piMinDist n C.euclideanDual - 1) ↔
      piMinDist n C.euclideanDual ≤ piMinDist n C := by
  classical
  let C_E := C.map (rho b).symm.toLinearMap
  have hC_E_ne : C_E ≠ ⊥ := by
    intro hbot
    apply hC_ne
    obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff C).mp hC_ne
    have hmem : (rho b).symm c ∈ C_E := Submodule.mem_map_of_mem hc
    rw [hbot, Submodule.mem_bot] at hmem
    exact absurd ((rho b).symm.injective (hmem.trans (map_zero _).symm)) hc0
  have hdual_ne : C.euclideanDual ≠ ⊥ := by
    intro hbot
    apply hC_top
    rw [← Submodule.euclideanDual_euclideanDual C, hbot, Submodule.euclideanDual_bot_eq_top]
  have hd_dual_pos : 0 < piMinDist n C.euclideanDual :=
    (piMinDist_pos_iff n C.euclideanDual).mpr hdual_ne
  have ht_le : piMinDist n C.euclideanDual - 1 ≤ s :=
    (Nat.sub_le _ 1).trans (piMinDist_le_card n C.euclideanDual)
  have hmap_eq : C_E.map (rho b).toLinearMap = C := by
    dsimp [C_E]
    rw [← Submodule.map_comp]
    have hcomp : (rho b).toLinearMap.comp (rho b).symm.toLinearMap = LinearMap.id := by
      ext u
      simp
    rw [hcomp, Submodule.map_id]
  rw [isLinearIrMOA_iff_succ_le_minHammingDist (isLinearMOA_rho_symm_map b C) hC_E_ne ht_le,
    ← piMinDist_rho_map_eq_arrayMinHammingDist b C_E, hmap_eq]
  omega

/-- **Theorem `latest` (item 2(a), Section 6.2)**: for a nontrivial proper `F`-linear error-block
code `C`, the preimage `C.euclideanDual.map (rho b).symm.toLinearMap` of its Euclidean dual is an
`F`-linear irredundant MOA of strength `piMinDist n C - 1` if and only if
`piMinDist n C ≤ piMinDist n C.euclideanDual`. -/
theorem isLinearIrMOA_rho_symm_map_euclideanDual_iff {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    {C : LinearCode F (BlockCoord n)} (hC_ne : C ≠ ⊥) (hC_top : C ≠ ⊤) :
    IsLinearIrMOA F (C.euclideanDual.map (rho b).symm.toLinearMap) (piMinDist n C - 1) ↔
      piMinDist n C ≤ piMinDist n C.euclideanDual := by
  have hdual_ne : C.euclideanDual ≠ ⊥ := by
    intro hbot
    apply hC_top
    rw [← Submodule.euclideanDual_euclideanDual C, hbot, Submodule.euclideanDual_bot_eq_top]
  have hdual_top : C.euclideanDual ≠ ⊤ := by
    intro htop
    apply hC_ne
    rw [← Submodule.euclideanDual_euclideanDual C, htop, Submodule.euclideanDual_top_eq_bot]
  have hiff := isLinearIrMOA_rho_symm_map_iff b hdual_ne hdual_top
  simpa only [Submodule.euclideanDual_euclideanDual] using hiff

/-- **Theorem `latest` (item 2(b), Section 6.2)**: both preimages `C.map (rho b).symm.toLinearMap`
and `C.euclideanDual.map (rho b).symm.toLinearMap` are `F`-linear irredundant MOAs (of strengths
`d_π(C⊥) - 1` and `d_π(C) - 1`, respectively) if and only if
`piMinDist n C = piMinDist n C.euclideanDual`. -/
theorem both_isLinearIrMOA_iff {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    {C : LinearCode F (BlockCoord n)} (hC_ne : C ≠ ⊥) (hC_top : C ≠ ⊤) :
    IsLinearIrMOA F (C.map (rho b).symm.toLinearMap) (piMinDist n C.euclideanDual - 1) ∧
      IsLinearIrMOA F (C.euclideanDual.map (rho b).symm.toLinearMap) (piMinDist n C - 1) ↔
        piMinDist n C = piMinDist n C.euclideanDual := by
  rw [isLinearIrMOA_rho_symm_map_iff b hC_ne hC_top,
    isLinearIrMOA_rho_symm_map_euclideanDual_iff b hC_ne hC_top]
  omega

end Papers.arxiv_2603_18568
