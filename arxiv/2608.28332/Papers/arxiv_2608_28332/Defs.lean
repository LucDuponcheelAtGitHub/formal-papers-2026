module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Core Hypertorus, Grid, and Transfer-Matrix Definitions

Foundational combinatorial, spectral, and arithmetic definitions and identities for hard-core
entropy constants on discrete hypertori (`arXiv:2608.28332v2`), verified under standard Lean axioms.

## Main declarations

- **Discrete hypertori and independent set counts**: `torusGenSet`, `torusGraph`,
  `indepCountTorus`, boundary identities `indepCountTorus_zero_left` (`a_0(n) = 2`) and
  `indepCountTorus_one_right` (`a_d(1) = 2`), universal bounds `two_le_indepCountTorus` and
  `indepCountTorus_le_two_pow`, vertex-degree regularity `isRegularOfDegree_torusGraph_two` and
  `isRegularOfDegree_torusGraph_of_three_le`, and even-side parity bounds
  `two_pow_le_indepCountTorus_of_even` and `indepCountTorus_le_three_pow_of_even`.
- **Grid graphs and hard-core entropy constants**: `gridGraph`, `indepCountGrid`,
  `torusRoot`, and `hardCoreConst`.
- **Transfer matrices, trace formula, and one-dimensional Lucas numbers**: `transferMatrix`,
  `gridTransferMatrix`, `transferSpectralRadius`, `gridSpectralRadius`,
  `indepCountTorus_eq_trace_transferMatrix_pow`, `indepCountTorus_one_eq_lucas`, and
  `lucas_eq_goldenRatio_pow_add_goldenConj_pow`.
- **Tame primes and exceptional side-length sets**: `IsTamePrime`, `tamePrimes`,
  `padicValInt_indepCountTorus_sub_one_eq_padicValNat`, and `exceptionalSet`.

## Source correspondence

Corresponds to `v6.tex`:
- `\label{def:torus}`: `torusGenSet`, `torusGraph`, `indepCountTorus`, `torusRoot`,
  `hardCoreConst`, `indepCountTorus_zero_left`, `indepCountTorus_one_right`.
- Unlabelled remark (`v6.tex:352–354`): `isRegularOfDegree_torusGraph_of_three_le`,
  `isRegularOfDegree_torusGraph_two`.
- `\label{ex:lucas}`: `indepCountTorus_one_eq_lucas`,
  `lucas_eq_goldenRatio_pow_add_goldenConj_pow`.
- Unlabelled grid definition (`v6.tex:363–365`): `gridGraph`, `indepCountGrid`.
- `\label{lem:naive_bound}` (combinatorial half): `two_pow_le_indepCountTorus_of_even`,
  `indepCountTorus_le_three_pow_of_even`.
- `\label{def:transfer}` and strip spectral radius (`v6.tex:481–486, 1071–1075`):
  `transferMatrix`, `gridTransferMatrix`, `transferSpectralRadius`, `gridSpectralRadius`.
- `\label{prop:trace}`: `indepCountTorus_eq_trace_transferMatrix_pow`.
- `\label{def:tame}`: `IsTamePrime`, `tamePrimes`.
- `\label{def:Ed}`: `exceptionalSet`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_28332

open Filter Matrix SimpleGraph

/-! ### 1. Finite Graph and Modular Arithmetic Helpers -/

private theorem card_indepSets_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).indepSets.card = 2 ^ Fintype.card V := by
  have huniv : (⊥ : SimpleGraph V).indepSets = Finset.univ := by
    ext S
    simp only [SimpleGraph.mem_indepSets_iff, SimpleGraph.IsIndepSet, SimpleGraph.bot_adj,
      not_false_eq_true, Finset.mem_univ, iff_true]
    exact fun _ _ _ _ _ ↦ trivial
  rw [huniv, Finset.card_univ, Fintype.card_finset]

private theorem card_indepSets_le_two_pow {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepSets.card ≤ 2 ^ Fintype.card V := by
  calc G.indepSets.card
      ≤ (Finset.univ : Finset (Finset V)).card := Finset.card_le_univ _
    _ = 2 ^ Fintype.card V := by rw [Finset.card_univ, Fintype.card_finset]

private theorem two_le_card_indepSets {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    2 ≤ G.indepSets.card := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have hsub : ({∅, {v}} : Finset (Finset V)) ⊆ G.indepSets := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact G.empty_mem_indepSets
    · exact G.singleton_mem_indepSets v
  have hne : (∅ : Finset V) ≠ {v} := (Finset.singleton_ne_empty v).symm
  exact Finset.card_pair hne ▸ Finset.card_le_card hsub

private theorem one_ne_zero_zmod {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h0
  have hval : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  rw [h0, ZMod.val_zero] at hval
  omega

/-! ### 2. Discrete Hypertorus and Independent Set Counts -/

/-- The standard symmetric generating set `({±e_1, ..., ±e_d}) \ {0}` of `(ℤ/nℤ)^d`. -/
def torusGenSet (d n : ℕ) : Set (Fin d → ZMod n) :=
  {x | ∃ i : Fin d, x = Pi.single i 1 ∨ x = -Pi.single i 1} \ {0}

theorem torusGenSet_def (d n : ℕ) :
    torusGenSet d n = {x | ∃ i : Fin d, x = Pi.single i 1 ∨ x = -Pi.single i 1} \ {0} :=
  rfl

theorem mem_torusGenSet_iff {d n : ℕ} {x : Fin d → ZMod n} :
    x ∈ torusGenSet d n ↔
      (∃ i : Fin d, x = Pi.single i 1 ∨ x = -Pi.single i 1) ∧ x ≠ 0 := by
  simp [torusGenSet]

@[simp]
theorem zero_notMem_torusGenSet (d n : ℕ) : (0 : Fin d → ZMod n) ∉ torusGenSet d n := by
  simp [torusGenSet]

@[simp]
theorem neg_mem_torusGenSet_iff {d n : ℕ} {x : Fin d → ZMod n} :
    -x ∈ torusGenSet d n ↔ x ∈ torusGenSet d n := by
  rw [mem_torusGenSet_iff, mem_torusGenSet_iff, neg_ne_zero]
  refine and_congr_left' ⟨?_, ?_⟩ <;> rintro ⟨i, h | h⟩
  · exact ⟨i, Or.inr (by linear_combination -h)⟩
  · exact ⟨i, Or.inl (by linear_combination -h)⟩
  · exact ⟨i, Or.inr (by linear_combination -h)⟩
  · exact ⟨i, Or.inl (by linear_combination -h)⟩

/-- Computable membership decidability for `torusGenSet d n`. -/
instance instDecidableMemTorusGenSet (d n : ℕ) : DecidablePred (· ∈ torusGenSet d n) :=
  fun x ↦ decidable_of_iff
    ((∃ i : Fin d, x = Pi.single i 1 ∨ x = -Pi.single i 1) ∧ x ≠ 0)
    mem_torusGenSet_iff.symm

/-- The `d`-dimensional discrete torus graph `T_d(n)` on `(ℤ/nℤ)^d`, defined as the additive
Cayley graph of `torusGenSet d n`. -/
def torusGraph (d n : ℕ) : SimpleGraph (Fin d → ZMod n) :=
  SimpleGraph.addCayley (torusGenSet d n)

theorem torusGraph_def (d n : ℕ) :
    torusGraph d n = SimpleGraph.addCayley (torusGenSet d n) :=
  rfl

/-- Computable adjacency decidability on `torusGraph d n`. -/
instance instDecidableRelTorusGraphAdj (d n : ℕ) : DecidableRel (torusGraph d n).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.addCayley (torusGenSet d n)).Adj)

theorem torusGraph_adj_iff_sub_mem {d n : ℕ} {x y : Fin d → ZMod n} :
    (torusGraph d n).Adj x y ↔ x - y ∈ torusGenSet d n := by
  rw [torusGraph_def, SimpleGraph.addCayley_adj]
  have h1 : -x + y = -(x - y) := by abel
  have h2 : -y + x = x - y := by abel
  rw [h1, h2, neg_mem_torusGenSet_iff, or_self]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨sub_ne_zero.mp (mem_torusGenSet_iff.mp h).2, h⟩⟩

/-- Two vertices `x, y` of `torusGraph d n` are adjacent if and only if `x ≠ y` and `x - y` is a
signed standard basis vector `±e_i`. -/
theorem torusGraph_adj_iff {d n : ℕ} {x y : Fin d → ZMod n} :
    (torusGraph d n).Adj x y ↔
      x ≠ y ∧ ∃ i : Fin d, x - y = Pi.single i 1 ∨ x - y = -Pi.single i 1 := by
  rw [torusGraph_adj_iff_sub_mem, mem_torusGenSet_iff, sub_ne_zero, and_comm]

@[simp]
theorem torusGraph_adj_add_left {d n : ℕ} (z x y : Fin d → ZMod n) :
    (torusGraph d n).Adj (z + x) (z + y) ↔ (torusGraph d n).Adj x y := by
  simp [torusGraph_adj_iff_sub_mem]

@[simp]
theorem torusGraph_adj_add_right {d n : ℕ} (z x y : Fin d → ZMod n) :
    (torusGraph d n).Adj (x + z) (y + z) ↔ (torusGraph d n).Adj x y := by
  simp [torusGraph_adj_iff_sub_mem]

@[simp]
theorem torusGraph_zero_left (n : ℕ) : torusGraph 0 n = ⊥ := by
  ext x y
  simp [torusGraph_adj_iff]

@[simp]
theorem torusGraph_one_right (d : ℕ) : torusGraph d 1 = ⊥ := by
  ext x y
  simp [Subsingleton.elim x y]

/-- The number `a_d(n) = i(T_d(n))` of independent vertex subsets of `torusGraph d n` for
`n ≥ 1`, defaulting to `0` when `n = 0`. -/
noncomputable def indepCountTorus (d n : ℕ) : ℕ :=
  if h : n = 0 then 0 else
    let _ : NeZero n := ⟨h⟩
    (torusGraph d n).indepSets.card

theorem indepCountTorus_def (d n : ℕ) :
    indepCountTorus d n =
      if h : n = 0 then 0 else
        let _ : NeZero n := ⟨h⟩
        (torusGraph d n).indepSets.card :=
  rfl

@[simp, grind =]
theorem indepCountTorus_zero (d : ℕ) : indepCountTorus d 0 = 0 := by
  simp [indepCountTorus]

theorem indepCountTorus_eq_card_indepSets (d n : ℕ) [NeZero n] :
    indepCountTorus d n = (torusGraph d n).indepSets.card := by
  rw [indepCountTorus_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne n))]

theorem indepCountTorus_of_pos {d n : ℕ} (hn : 1 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    indepCountTorus d n = (torusGraph d n).indepSets.card := by
  have : NeZero n := ⟨by omega⟩
  exact indepCountTorus_eq_card_indepSets d n

/-- Convention `a_0(n) = 2` on the single-vertex edgeless `0`-dimensional torus for `n ≥ 1`. -/
@[simp, grind =]
theorem indepCountTorus_zero_left {n : ℕ} (hn : 1 ≤ n) : indepCountTorus 0 n = 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [indepCountTorus_eq_card_indepSets, torusGraph_zero_left, card_indepSets_bot]
  simp

/-- Convention `a_d(1) = 2` on the single-vertex edgeless torus of side length `1`. -/
@[simp, grind =]
theorem indepCountTorus_one_right (d : ℕ) : indepCountTorus d 1 = 2 := by
  rw [indepCountTorus_eq_card_indepSets, torusGraph_one_right, card_indepSets_bot]
  simp

/-- Every nonempty discrete torus `T_d(n)` (`n ≥ 1`) has at least two independent sets (`∅` and
`{0}`). -/
theorem two_le_indepCountTorus {d n : ℕ} (hn : 1 ≤ n) : 2 ≤ indepCountTorus d n := by
  have : NeZero n := ⟨by omega⟩
  rw [indepCountTorus_eq_card_indepSets]
  exact two_le_card_indepSets (torusGraph d n)

theorem indepCountTorus_pos {d n : ℕ} (hn : 1 ≤ n) : 0 < indepCountTorus d n :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_indepCountTorus hn)

/-- The number of independent sets of `T_d(n)` never exceeds the total subset count `2^{n^d}`. -/
theorem indepCountTorus_le_two_pow (d n : ℕ) : indepCountTorus d n ≤ 2 ^ (n ^ d) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    rw [indepCountTorus_eq_card_indepSets]
    simpa [ZMod.card] using card_indepSets_le_two_pow (torusGraph d n)

/-! ### 3. Vertex-Degree Regularity of Discrete Hypertori -/

private theorem degree_torusGraph_eq_card_torusGenSet (d n : ℕ) [NeZero n]
    (v : Fin d → ZMod n) :
    (torusGraph d n).degree v = (Set.toFinset (torusGenSet d n)).card := by
  rw [SimpleGraph.degree]
  have himg : (torusGraph d n).neighborFinset v =
      (Set.toFinset (torusGenSet d n)).map ⟨fun g ↦ v + g, add_right_injective v⟩ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
      Set.mem_toFinset, torusGraph_adj_iff_sub_mem]
    constructor
    · intro h
      refine ⟨w - v, ?_, add_sub_cancel v w⟩
      have hsub : w - v = -(v - w) := by abel
      rwa [hsub, neg_mem_torusGenSet_iff]
    · rintro ⟨g, hg, rfl⟩
      have hsub : v - (v + g) = -g := by abel
      rwa [hsub, neg_mem_torusGenSet_iff]
  rw [himg, Finset.card_map]

/-- At side length `n = 2`, the discrete torus `T_d(2)` is the `d`-dimensional hypercube graph and
is `d`-regular. -/
theorem isRegularOfDegree_torusGraph_two (d : ℕ) :
    (torusGraph d 2).IsRegularOfDegree d := by
  intro v
  rw [degree_torusGraph_eq_card_torusGenSet]
  have hneg_one : (-1 : ZMod 2) = 1 := rfl
  have hone_ne : (1 : ZMod 2) ≠ 0 := by decide
  have hset : Set.toFinset (torusGenSet d 2) =
      Finset.univ.image (fun i : Fin d ↦ Pi.single i (1 : ZMod 2)) := by
    ext x
    simp only [Set.mem_toFinset, mem_torusGenSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl | rfl⟩, _⟩
      · exact ⟨i, rfl⟩
      · refine ⟨i, ?_⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp [hneg_one]
        · simp [hj]
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i, Or.inl rfl⟩, fun h0 ↦ hone_ne ?_⟩
      simpa using congr_fun h0 i
  have hinj : Function.Injective (fun i : Fin d ↦ Pi.single i (1 : ZMod 2)) := by
    intro i j hij
    by_contra hne
    have hval := congr_fun hij i
    simp [hne] at hval
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- For every side length `n ≥ 3`, the discrete torus `T_d(n)` is `2d`-regular. -/
theorem isRegularOfDegree_torusGraph_of_three_le {d n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (torusGraph d n).IsRegularOfDegree (2 * d) := by
  intro v
  rw [degree_torusGraph_eq_card_torusGenSet]
  have hone_ne : (1 : ZMod n) ≠ 0 := one_ne_zero_zmod (by omega)
  have hneg_one_ne_one : (-1 : ZMod n) ≠ 1 := by
    intro hEq
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      calc ((2 : ℕ) : ZMod n) = 1 + 1 := by norm_num
        _ = -1 + 1 := by rw [hEq]
        _ = 0 := neg_add_cancel 1
    have hle : n ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h2)
    omega
  let f : Fin d ⊕ Fin d → (Fin d → ZMod n) :=
    Sum.elim (fun i ↦ Pi.single i 1) (fun i ↦ -Pi.single i 1)
  have hset : Set.toFinset (torusGenSet d n) = Finset.univ.image f := by
    ext x
    simp only [Set.mem_toFinset, mem_torusGenSet_iff, Finset.mem_image, Finset.mem_univ, true_and,
      Sum.exists, f, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨i, rfl | rfl⟩, _⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨⟨i, Or.inl rfl⟩, fun h0 ↦ hone_ne ?_⟩
        simpa using congr_fun h0 i
      · refine ⟨⟨i, Or.inr rfl⟩, fun h0 ↦ hone_ne ?_⟩
        have hval := congr_fun h0 i
        rw [Pi.neg_apply, Pi.single_eq_same, Pi.zero_apply, neg_eq_zero] at hval
        exact hval
  have hinj : Function.Injective f := by
    rintro (i | i) (j | j) hij
    · congr
      by_contra hne
      have hval := congr_fun hij i
      dsimp only [f] at hval
      rw [Sum.elim_inl, Sum.elim_inl, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
      exact hone_ne hval
    · exfalso
      have hval := congr_fun hij i
      dsimp only [f] at hval
      by_cases hne : i = j
      · subst hne
        rw [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.single_eq_same] at hval
        exact hneg_one_ne_one hval.symm
      · rw [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hne, neg_zero] at hval
        exact hone_ne hval
    · exfalso
      have hval := congr_fun hij i
      dsimp only [f] at hval
      by_cases hne : i = j
      · subst hne
        rw [Sum.elim_inr, Sum.elim_inl, Pi.neg_apply, Pi.single_eq_same] at hval
        exact hneg_one_ne_one hval
      · rw [Sum.elim_inr, Sum.elim_inl, Pi.neg_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hne, neg_eq_zero] at hval
        exact hone_ne hval
    · congr
      by_contra hne
      have hval := congr_fun hij i
      dsimp only [f] at hval
      rw [Sum.elim_inr, Sum.elim_inr, Pi.neg_apply, Pi.neg_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hne, neg_zero, neg_eq_zero] at hval
      exact hone_ne hval
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, two_mul]

/-! ### 4. Combinatorial Even-Side Bounds on `a_d(n)` -/

private theorem val_add_one_mod_two_of_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n)
    (a : ZMod n) : (a + 1).val % 2 = (a.val + 1) % 2 := by
  have hone : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  rw [ZMod.val_add, hone, Nat.mod_mod_of_dvd _ heven.two_dvd]

private theorem even_sum_val_add_single_iff {d n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n)
    (x : Fin d → ZMod n) (i : Fin d) :
    Even (∑ j : Fin d, ((x + (Pi.single i 1 : Fin d → ZMod n)) j).val) ↔
      ¬ Even (∑ j : Fin d, (x j).val) := by
  classical
  let e : Fin d → ZMod n := Pi.single i 1
  have hsum : (∑ j : Fin d, ((x + e) j).val) % 2 = ((∑ j : Fin d, (x j).val) + 1) % 2 := by
    rw [← Finset.sum_erase_add Finset.univ (fun j : Fin d ↦ ((x + e) j).val) (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun j : Fin d ↦ (x j).val) (Finset.mem_univ i)]
    have herase : ∑ j ∈ Finset.univ.erase i, ((x + e) j).val =
        ∑ j ∈ Finset.univ.erase i, (x j).val := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [e, Finset.ne_of_mem_erase hj]
    rw [herase, Pi.add_apply]
    have hei : e i = 1 := Pi.single_eq_same i 1
    rw [hei]
    have hmod := val_add_one_mod_two_of_even hn heven (x i)
    omega
  rw [Nat.even_iff, Nat.even_iff]
  change (∑ j : Fin d, ((x + e) j).val) % 2 = 0 ↔ ¬ (∑ j : Fin d, (x j).val) % 2 = 0
  omega

private theorem card_filter_eq_half_of_add_flip {d n : ℕ} [NeZero n]
    {P : (Fin d → ZMod n) → Prop} [DecidablePred P] (e : Fin d → ZMod n)
    (hflip : ∀ x, P (x + e) ↔ ¬ P x) :
    (Finset.univ.filter P).card = n ^ d / 2 := by
  have himg : Finset.univ.filter (fun x ↦ ¬ P x) =
      (Finset.univ.filter P).map ⟨fun x ↦ x + e, add_left_injective e⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨fun hy ↦ ⟨y - e, ?_, sub_add_cancel y e⟩, ?_⟩
    · have hf := hflip (y - e)
      rw [sub_add_cancel] at hf
      tauto
    · rintro ⟨x, hx, hyx⟩
      rw [← hyx]
      exact fun h ↦ (hflip x).mp h hx
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d → ZMod n))) P
  have hcard_eq : (Finset.univ.filter (fun x ↦ ¬ P x)).card = (Finset.univ.filter P).card := by
    rw [himg, Finset.card_map]
  have huniv : (Finset.univ : Finset (Fin d → ZMod n)).card = n ^ d := by simp [ZMod.card]
  omega

/-- For `d ≥ 1` and positive even `n`, subsets of the even coordinate-sum parity class yield at
least `2^{n^d / 2}` independent sets in `T_d(n)`. -/
theorem two_pow_le_indepCountTorus_of_even {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (heven : Even n) : 2 ^ (n ^ d / 2) ≤ indepCountTorus d n := by
  have hn2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
  have : NeZero n := ⟨by omega⟩
  rw [indepCountTorus_eq_card_indepSets]
  let E : Finset (Fin d → ZMod n) :=
    Finset.univ.filter (fun x : Fin d → ZMod n ↦ Even (∑ j : Fin d, (x j).val))
  have hE_card : E.card = n ^ d / 2 :=
    card_filter_eq_half_of_add_flip (Pi.single ⟨0, hd⟩ 1) fun x ↦
      even_sum_val_add_single_iff hn2 heven x ⟨0, hd⟩
  have hE_indep : (torusGraph d n).IsIndepSet (E : Set (Fin d → ZMod n)) := by
    intro x hx y hy _ hadj
    simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [torusGraph_adj_iff] at hadj
    rcases hadj with ⟨_, i, hsub | hsub⟩
    · rw [eq_add_of_sub_eq' hsub, even_sum_val_add_single_iff hn2 heven] at hx
      exact hx hy
    · have hyx : y = x + Pi.single i 1 := by linear_combination -hsub
      rw [hyx, even_sum_val_add_single_iff hn2 heven] at hy
      exact hy hx
  have hsub : E.powerset ⊆ (torusGraph d n).indepSets := fun S hS ↦
    SimpleGraph.mem_indepSets_iff.mpr
      (hE_indep.mono (Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)))
  calc 2 ^ (n ^ d / 2) = 2 ^ E.card := by rw [hE_card]
    _ = E.powerset.card := (Finset.card_powerset E).symm
    _ ≤ (torusGraph d n).indepSets.card := Finset.card_le_card hsub

/-- For `d ≥ 1` and positive even `n`, partitioning `T_d(n)` into `n^d / 2` disjoint edges along
the first coordinate bounds `a_d(n)` above by `3^{n^d / 2}`. -/
theorem indepCountTorus_le_three_pow_of_even {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (heven : Even n) : indepCountTorus d n ≤ 3 ^ (n ^ d / 2) := by
  classical
  have hn2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
  have : NeZero n := ⟨by omega⟩
  rw [indepCountTorus_eq_card_indepSets]
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : Fin d → ZMod n := Pi.single i₀ 1
  have hflip : ∀ z : Fin d → ZMod n, Even ((z + e₀) i₀).val ↔ ¬ Even (z i₀).val := by
    intro z
    simp only [e₀, Pi.add_apply, Pi.single_eq_same, Nat.even_iff,
      val_add_one_mod_two_of_even hn2 heven]
    omega
  let B : Finset (Fin d → ZMod n) := Finset.univ.filter fun x ↦ Even (x i₀).val
  have hB_card : B.card = n ^ d / 2 := card_filter_eq_half_of_add_flip e₀ hflip
  have hadj_pair : ∀ x : Fin d → ZMod n, (torusGraph d n).Adj x (x + e₀) := by
    intro x
    rw [torusGraph_adj_iff]
    refine ⟨?_, i₀, Or.inr (by abel)⟩
    intro heq
    have h0 : e₀ = 0 := by linear_combination -heq
    exact one_ne_zero_zmod hn2 (by simpa [e₀] using congr_fun h0 i₀)
  let φ : (torusGraph d n).indepSets → (B → Fin 3) :=
    fun S x ↦ if x.1 ∈ S.1 then 1 else if x.1 + e₀ ∈ S.1 then 2 else 0
  have hinj : Function.Injective φ := by
    intro S T hST
    ext z
    by_cases hz : Even (z i₀).val
    · have hval := congr_fun hST ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
      simp only [φ] at hval
      constructor <;> intro hmem <;> by_contra hnot <;>
        (simp only [hmem, ↓reduceIte, hnot] at hval; split_ifs at hval <;> contradiction)
    · have hy_even : Even ((z - e₀) i₀).val := by
        have hf := hflip (z - e₀); rw [sub_add_cancel] at hf; tauto
      have hval := congr_fun hST ⟨z - e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_even⟩⟩
      simp only [φ, sub_add_cancel] at hval
      have hadj_z : (torusGraph d n).Adj (z - e₀) z := by
        simpa [sub_add_cancel] using hadj_pair (z - e₀)
      have hS_indep : ¬ (z - e₀ ∈ S.1 ∧ z ∈ S.1) := fun ⟨h1, h2⟩ ↦
        (SimpleGraph.mem_indepSets_iff.mp S.2) h1 h2 hadj_z.ne hadj_z
      have hT_indep : ¬ (z - e₀ ∈ T.1 ∧ z ∈ T.1) := fun ⟨h1, h2⟩ ↦
        (SimpleGraph.mem_indepSets_iff.mp T.2) h1 h2 hadj_z.ne hadj_z
      constructor <;> intro hmem
      · have hnotS : z - e₀ ∉ S.1 := fun h1 ↦ hS_indep ⟨h1, hmem⟩
        by_contra hnotT
        simp only [hnotS, ↓reduceIte, hmem, hnotT] at hval
        split_ifs at hval <;> contradiction
      · have hnotT : z - e₀ ∉ T.1 := fun h1 ↦ hT_indep ⟨h1, hmem⟩
        by_contra hnotS
        simp only [hnotT, ↓reduceIte, hmem, hnotS] at hval
        split_ifs at hval <;> contradiction
  calc (torusGraph d n).indepSets.card
      = Fintype.card (torusGraph d n).indepSets := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (B → Fin 3) := Fintype.card_le_of_injective φ hinj
    _ = 3 ^ (n ^ d / 2) := by simp [hB_card]

/-! ### 5. Grid Graphs and Hard-Core Entropy Constants -/

/-- The `d`-dimensional grid graph `B_d(n)` on `{0, ..., n - 1}^d`, in which two vertices are
adjacent when they agree in every coordinate except one, where their integer values differ by `1`.
-/
def gridGraph (d n : ℕ) : SimpleGraph (Fin d → Fin n) where
  Adj u v := ∃ i : Fin d, (∀ j : Fin d, j ≠ i → u j = v j) ∧
    ((u i : ℕ) + 1 = (v i : ℕ) ∨ (v i : ℕ) + 1 = (u i : ℕ))
  symm := ⟨fun _ _ ⟨i, hcoord, hstep⟩ ↦ ⟨i, fun j hj ↦ (hcoord j hj).symm, hstep.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hstep⟩ ↦ by omega⟩

theorem gridGraph_adj_iff {d n : ℕ} {u v : Fin d → Fin n} :
    (gridGraph d n).Adj u v ↔
      ∃ i : Fin d, (∀ j : Fin d, j ≠ i → u j = v j) ∧
        ((u i : ℕ) + 1 = (v i : ℕ) ∨ (v i : ℕ) + 1 = (u i : ℕ)) :=
  Iff.rfl

/-- Computable adjacency decidability on `gridGraph d n`. -/
instance instDecidableRelGridGraphAdj (d n : ℕ) : DecidableRel (gridGraph d n).Adj :=
  fun u v ↦ decidable_of_iff
    (∃ i : Fin d, (∀ j : Fin d, j ≠ i → u j = v j) ∧
      ((u i : ℕ) + 1 = (v i : ℕ) ∨ (v i : ℕ) + 1 = (u i : ℕ)))
    gridGraph_adj_iff.symm

@[simp]
theorem gridGraph_zero_left (n : ℕ) : gridGraph 0 n = ⊥ := by
  ext u v
  simp [gridGraph_adj_iff]

@[simp]
theorem gridGraph_one_right (d : ℕ) : gridGraph d 1 = ⊥ := by
  ext u v
  simp [gridGraph_adj_iff]

/-- The number `b_d(n) = i(B_d(n))` of independent vertex subsets of the grid graph `B_d(n)`. -/
noncomputable def indepCountGrid (d n : ℕ) : ℕ :=
  (gridGraph d n).indepSets.card

theorem indepCountGrid_def (d n : ℕ) :
    indepCountGrid d n = (gridGraph d n).indepSets.card :=
  rfl

@[simp, grind =]
theorem indepCountGrid_zero_left (n : ℕ) : indepCountGrid 0 n = 2 := by
  rw [indepCountGrid_def, gridGraph_zero_left, card_indepSets_bot]
  simp

@[simp, grind =]
theorem indepCountGrid_one_right (d : ℕ) : indepCountGrid d 1 = 2 := by
  rw [indepCountGrid_def, gridGraph_one_right, card_indepSets_bot]
  simp

/-- Every grid graph `B_d(n)` contains at least the empty independent set. -/
theorem one_le_indepCountGrid (d n : ℕ) : 1 ≤ indepCountGrid d n :=
  Finset.card_pos.mpr ⟨∅, (gridGraph d n).empty_mem_indepSets⟩

theorem indepCountGrid_pos (d n : ℕ) : 0 < indepCountGrid d n :=
  one_le_indepCountGrid d n

/-- For `n ≥ 1`, `B_d(n)` has at least two independent sets. -/
theorem two_le_indepCountGrid {d n : ℕ} (hn : 1 ≤ n) : 2 ≤ indepCountGrid d n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact two_le_card_indepSets (gridGraph d n)

/-- The number of independent sets of `B_d(n)` never exceeds `2^{n^d}`. -/
theorem indepCountGrid_le_two_pow (d n : ℕ) : indepCountGrid d n ≤ 2 ^ (n ^ d) := by
  rw [indepCountGrid_def]
  simpa using card_indepSets_le_two_pow (gridGraph d n)

/-- Normalized root sequence `γ_n = a_d(n)^{1 / n^d}` of torus independent-set counts. -/
noncomputable def torusRoot (d n : ℕ) : ℝ :=
  (indepCountTorus d n : ℝ) ^ (1 / ((n : ℝ) ^ d))

theorem torusRoot_def (d n : ℕ) :
    torusRoot d n = (indepCountTorus d n : ℝ) ^ (1 / ((n : ℝ) ^ d)) :=
  rfl

theorem torusRoot_nonneg (d n : ℕ) : 0 ≤ torusRoot d n :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The `d`-dimensional hard-core entropy constant `κ_d = lim_{n → ∞} a_d(n)^{1 / n^d}`. -/
noncomputable def hardCoreConst (d : ℕ) : ℝ :=
  limUnder atTop (torusRoot d)

theorem hardCoreConst_def (d : ℕ) :
    hardCoreConst d = limUnder atTop (torusRoot d) :=
  rfl

/-! ### 6. Transfer Matrices, Trace Formula, and Lucas Numbers -/

/-- The integer transfer matrix `M_d(n)` indexed by independent sets of `T_{d-1}(n)`, with entry
`1` on disjoint pairs and `0` otherwise. -/
noncomputable def transferMatrix (d n : ℕ) [NeZero n] :
    Matrix (torusGraph (d - 1) n).indepSets (torusGraph (d - 1) n).indepSets ℤ :=
  Matrix.of fun I J ↦ if Disjoint I.1 J.1 then 1 else 0

theorem transferMatrix_def (d n : ℕ) [NeZero n] :
    transferMatrix d n = Matrix.of fun I J ↦ if Disjoint I.1 J.1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem transferMatrix_apply (d n : ℕ) [NeZero n]
    (I J : (torusGraph (d - 1) n).indepSets) :
    transferMatrix d n I J = if Disjoint I.1 J.1 then 1 else 0 :=
  rfl

theorem isSymm_transferMatrix (d n : ℕ) [NeZero n] : (transferMatrix d n).IsSymm := by
  ext I J
  simp [Matrix.transpose_apply, disjoint_comm]

theorem transferMatrix_apply_nonneg (d n : ℕ) [NeZero n]
    (I J : (torusGraph (d - 1) n).indepSets) : 0 ≤ transferMatrix d n I J := by
  simp only [transferMatrix_apply]
  split_ifs <;> norm_num

/-- The strip/grid integer transfer matrix `M̂_d(n)` indexed by independent sets of `B_{d-1}(n)`,
with entry `1` on disjoint pairs and `0` otherwise. -/
noncomputable def gridTransferMatrix (d n : ℕ) :
    Matrix (gridGraph (d - 1) n).indepSets (gridGraph (d - 1) n).indepSets ℤ :=
  Matrix.of fun I J ↦ if Disjoint I.1 J.1 then 1 else 0

theorem gridTransferMatrix_def (d n : ℕ) :
    gridTransferMatrix d n = Matrix.of fun I J ↦ if Disjoint I.1 J.1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem gridTransferMatrix_apply (d n : ℕ)
    (I J : (gridGraph (d - 1) n).indepSets) :
    gridTransferMatrix d n I J = if Disjoint I.1 J.1 then 1 else 0 :=
  rfl

theorem isSymm_gridTransferMatrix (d n : ℕ) : (gridTransferMatrix d n).IsSymm := by
  ext I J
  simp [Matrix.transpose_apply, disjoint_comm]

theorem gridTransferMatrix_apply_nonneg (d n : ℕ)
    (I J : (gridGraph (d - 1) n).indepSets) : 0 ≤ gridTransferMatrix d n I J := by
  simp only [gridTransferMatrix_apply]
  split_ifs <;> norm_num

/-- The spectral radius `λ_d(n) = ρ(M_d(n))` of the torus transfer matrix `M_d(n)` (defaulting to
`0` at `n = 0`). -/
noncomputable def transferSpectralRadius (d n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    let _ : NeZero n := ⟨h⟩
    Matrix.perronRoot ((transferMatrix d n).map (Int.castRingHom ℝ))

theorem transferSpectralRadius_def (d n : ℕ) :
    transferSpectralRadius d n =
      if h : n = 0 then 0 else
        let _ : NeZero n := ⟨h⟩
        Matrix.perronRoot ((transferMatrix d n).map (Int.castRingHom ℝ)) :=
  rfl

@[simp, grind =]
theorem transferSpectralRadius_zero (d : ℕ) : transferSpectralRadius d 0 = 0 := by
  simp [transferSpectralRadius]

@[simp, grind =]
theorem transferSpectralRadius_eq_perronRoot (d n : ℕ) [NeZero n] :
    transferSpectralRadius d n =
      Matrix.perronRoot ((transferMatrix d n).map (Int.castRingHom ℝ)) := by
  rw [transferSpectralRadius_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne n))]

theorem transferSpectralRadius_nonneg (d n : ℕ) : 0 ≤ transferSpectralRadius d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    rw [transferSpectralRadius_eq_perronRoot]
    exact Matrix.perronRoot_nonneg _

/-- The spectral radius `η_d(n) = ρ(M̂_d(n))` of the grid transfer matrix `M̂_d(n)`. -/
noncomputable def gridSpectralRadius (d n : ℕ) : ℝ :=
  Matrix.perronRoot ((gridTransferMatrix d n).map (Int.castRingHom ℝ))

theorem gridSpectralRadius_def (d n : ℕ) :
    gridSpectralRadius d n =
      Matrix.perronRoot ((gridTransferMatrix d n).map (Int.castRingHom ℝ)) :=
  rfl

theorem gridSpectralRadius_nonneg (d n : ℕ) : 0 ≤ gridSpectralRadius d n :=
  Matrix.perronRoot_nonneg _

private theorem natCast_val_add_one {n : ℕ} [NeZero n] (t : Fin n) :
    (((t + 1 : Fin n).val : ZMod n)) = (t.val : ZMod n) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [Fin.val_add_one]
  split_ifs with hlast
  · subst hlast
    simp only [Fin.val_last, Nat.cast_zero]
    symm
    rw [← Nat.cast_add_one, ZMod.natCast_self]
  · push_cast
    rfl

private def torusLayerSlice {m n : ℕ} [NeZero n]
    (S : Finset (Fin (m + 1) → ZMod n)) (t : Fin n) : Finset (Fin m → ZMod n) :=
  Finset.univ.filter fun x ↦ Fin.snoc x (t.val : ZMod n) ∈ S

private def torusLayerUnslice {m n : ℕ} [NeZero n]
    (W : Fin n → Finset (Fin m → ZMod n)) : Finset (Fin (m + 1) → ZMod n) :=
  Finset.univ.filter fun z ↦ Fin.init z ∈ W ⟨(z (Fin.last m)).val, (z (Fin.last m)).val_lt⟩

private theorem torusLayerSlice_unslice {m n : ℕ} [NeZero n]
    (W : Fin n → Finset (Fin m → ZMod n)) (t : Fin n) :
    torusLayerSlice (torusLayerUnslice W) t = W t := by
  ext x
  have hval : ((t.val : ZMod n)).val = t.val := ZMod.val_natCast_of_lt t.isLt
  simp [torusLayerSlice, torusLayerUnslice, Fin.init_snoc, Fin.snoc_last, hval]

private theorem torusLayerUnslice_slice {m n : ℕ} [NeZero n]
    (S : Finset (Fin (m + 1) → ZMod n)) :
    torusLayerUnslice (torusLayerSlice S) = S := by
  ext z
  simp [torusLayerSlice, torusLayerUnslice, Fin.snoc_init_self]

private theorem isIndepSet_torusLayerSlice {m n : ℕ} [NeZero n]
    {S : Finset (Fin (m + 1) → ZMod n)} (hS : S ∈ (torusGraph (m + 1) n).indepSets)
    (t : Fin n) : torusLayerSlice S t ∈ (torusGraph m n).indepSets := by
  rw [SimpleGraph.mem_indepSets_iff] at hS ⊢
  intro x hx y hy hne hadj
  simp only [Finset.mem_coe, torusLayerSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  rw [torusGraph_adj_iff] at hadj
  rcases hadj with ⟨_, i, hsub⟩
  let u : Fin (m + 1) → ZMod n := Fin.snoc x (t.val : ZMod n)
  let v : Fin (m + 1) → ZMod n := Fin.snoc y (t.val : ZMod n)
  have huv_ne : u ≠ v := fun heq ↦ hne (by simpa [u, v, Fin.init_snoc] using congr_arg Fin.init heq)
  have huv_adj : (torusGraph (m + 1) n).Adj u v := by
    rw [torusGraph_adj_iff]
    refine ⟨huv_ne, i.castSucc, ?_⟩
    rcases hsub with h | h
    · left
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp [u, v, Fin.snoc_last]
      · have hk := congr_fun h k
        simp only [Pi.sub_apply, Pi.single_apply] at hk
        simp [u, v, Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_inj, hk]
    · right
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp [u, v, Fin.snoc_last]
      · have hk := congr_fun h k
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.single_apply] at hk
        simp [u, v, Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_inj, hk]
  exact hS hx hy huv_ne huv_adj

private theorem disjoint_torusLayerSlice_finRotate {m n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {S : Finset (Fin (m + 1) → ZMod n)} (hS : S ∈ (torusGraph (m + 1) n).indepSets)
    (t : Fin n) : Disjoint (torusLayerSlice S t) (torusLayerSlice S (finRotate n t)) := by
  rw [SimpleGraph.mem_indepSets_iff] at hS
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [torusLayerSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  let u : Fin (m + 1) → ZMod n := Fin.snoc x (t.val : ZMod n)
  let v : Fin (m + 1) → ZMod n := Fin.snoc x ((finRotate n t).val : ZMod n)
  have huv_sub : u - v = -Pi.single (Fin.last m) 1 := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [u, v, Pi.sub_apply, Fin.snoc_last, finRotate_apply, natCast_val_add_one,
        Pi.neg_apply, Pi.single_eq_same]
      abel
    · simp [u, v, Fin.snoc_castSucc]
  have huv_ne : u ≠ v := by
    intro heq
    have h0 := congr_fun huv_sub (Fin.last m)
    rw [heq, sub_self, Pi.zero_apply, Pi.neg_apply, Pi.single_eq_same] at h0
    exact one_ne_zero_zmod hn (neg_eq_zero.mp h0.symm)
  exact hS hx1 hx2 huv_ne (torusGraph_adj_iff.mpr ⟨huv_ne, Fin.last m, Or.inr huv_sub⟩)

private theorem mem_indepSets_torusLayerUnslice {m n : ℕ} [NeZero n]
    (w : Fin n → (torusGraph m n).indepSets)
    (hw : ∀ t : Fin n, Disjoint (w t).1 (w (finRotate n t)).1) :
    torusLayerUnslice (fun t ↦ (w t).1) ∈ (torusGraph (m + 1) n).indepSets := by
  rw [SimpleGraph.mem_indepSets_iff]
  intro u hu v hv hne hadj
  simp only [Finset.mem_coe, torusLayerUnslice, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu hv
  rw [torusGraph_adj_iff] at hadj
  rcases hadj with ⟨_, j, hsub⟩
  refine Fin.lastCases (fun hlast ↦ ?_) (fun i hi ↦ ?_) (motive := fun j₀ ↦ j = j₀ → False) j rfl
  · subst hlast
    have hinit : Fin.init u = Fin.init v := by
      ext k
      rcases hsub with h | h
      · have hc := congr_fun h k.castSucc
        rw [Pi.sub_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)] at hc
        exact sub_eq_zero.mp hc
      · have hc := congr_fun h k.castSucc
        rw [Pi.sub_apply, Pi.neg_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last k), neg_zero] at hc
        exact sub_eq_zero.mp hc
    rcases hsub with h | h
    · have hl := congr_fun h (Fin.last m)
      rw [Pi.sub_apply, Pi.single_eq_same] at hl
      let t : Fin n := ⟨(v (Fin.last m)).val, (v (Fin.last m)).val_lt⟩
      have hut : ⟨(u (Fin.last m)).val, (u (Fin.last m)).val_lt⟩ = finRotate n t := by
        ext
        rw [finRotate_apply]
        have hu_eq : u (Fin.last m) = (((t + 1 : Fin n).val : ZMod n)) := by
          rw [natCast_val_add_one, ZMod.natCast_zmod_val]
          exact eq_add_of_sub_eq' hl
        have hval := congr_arg ZMod.val hu_eq
        rwa [ZMod.val_natCast_of_lt (t + 1).isLt] at hval
      rw [hut, hinit] at hu
      exact Finset.disjoint_left.mp (hw t) hv hu
    · have hl := congr_fun h (Fin.last m)
      rw [Pi.sub_apply, Pi.neg_apply, Pi.single_eq_same] at hl
      let t : Fin n := ⟨(u (Fin.last m)).val, (u (Fin.last m)).val_lt⟩
      have hvt : ⟨(v (Fin.last m)).val, (v (Fin.last m)).val_lt⟩ = finRotate n t := by
        ext
        rw [finRotate_apply]
        have hv_eq : v (Fin.last m) = (((t + 1 : Fin n).val : ZMod n)) := by
          rw [natCast_val_add_one, ZMod.natCast_zmod_val]
          linear_combination -hl
        have hval := congr_arg ZMod.val hv_eq
        rwa [ZMod.val_natCast_of_lt (t + 1).isLt] at hval
      rw [hvt, ← hinit] at hv
      exact Finset.disjoint_left.mp (hw t) hu hv
  · subst hi
    have hlast_eq : u (Fin.last m) = v (Fin.last m) := by
      rcases hsub with h | h
      · have hl := congr_fun h (Fin.last m)
        rw [Pi.sub_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm] at hl
        exact sub_eq_zero.mp hl
      · have hl := congr_fun h (Fin.last m)
        rw [Pi.sub_apply, Pi.neg_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm,
          neg_zero] at hl
        exact sub_eq_zero.mp hl
    have hinit_ne : Fin.init u ≠ Fin.init v := fun heq ↦ hne (by
      rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, heq, hlast_eq])
    have hinit_adj : (torusGraph m n).Adj (Fin.init u) (Fin.init v) := by
      rw [torusGraph_adj_iff]
      refine ⟨hinit_ne, i, ?_⟩
      rcases hsub with h | h
      · left
        ext k
        have hk := congr_fun h k.castSucc
        simp only [Pi.sub_apply, Pi.single_apply, Fin.castSucc_inj] at hk
        simpa [Fin.init, Pi.single_apply] using hk
      · right
        ext k
        have hk := congr_fun h k.castSucc
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.single_apply, Fin.castSucc_inj] at hk
        simpa [Fin.init, Pi.single_apply] using hk
    let t : Fin n := ⟨(u (Fin.last m)).val, (u (Fin.last m)).val_lt⟩
    have hvt : ⟨(v (Fin.last m)).val, (v (Fin.last m)).val_lt⟩ = t := by
      ext; simp [t, hlast_eq]
    rw [hvt] at hv
    exact (SimpleGraph.mem_indepSets_iff.mp (w t).2) hu hv hinit_ne hinit_adj

/-- For every dimension `d ≥ 1` and side length `n ≥ 2`, the independent-set count `a_d(n)` equals
the trace of the `n`-th power of the transfer matrix `M_d(n)`. -/
theorem indepCountTorus_eq_trace_transferMatrix_pow {d n : ℕ} [NeZero n] (hd : 1 ≤ d)
    (hn : 2 ≤ n) : (indepCountTorus d n : ℤ) = (transferMatrix d n ^ n).trace := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [indepCountTorus_eq_card_indepSets, Matrix.trace_pow_eq_sum_prod _ (by omega)]
  have hprod : ∀ w : Fin n → (torusGraph (m + 1 - 1) n).indepSets,
      (∏ t : Fin n, transferMatrix (m + 1) n (w t) (w (finRotate n t))) =
        if ∀ t : Fin n, Disjoint (w t).1 (w (finRotate n t)).1 then 1 else 0 := by
    intro w
    by_cases hw : ∀ t : Fin n, Disjoint (w t).1 (w (finRotate n t)).1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      refine Finset.prod_eq_one fun t _ ↦ ?_
      rw [transferMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hw t) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      push Not at hw
      rcases hw with ⟨t₀, ht₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      rw [transferMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht₀]
  simp_rw [hprod]
  rw [Finset.sum_boole]
  congr 1
  let validWalks : Finset (Fin n → (torusGraph m n).indepSets) :=
    Finset.univ.filter fun w ↦ ∀ t : Fin n, Disjoint (w t).1 (w (finRotate n t)).1
  have hcard_congr :
      (Finset.univ.filter fun w : Fin n → (torusGraph (m + 1 - 1) n).indepSets ↦
        ∀ t : Fin n, Disjoint (w t).1 (w (finRotate n t)).1).card = validWalks.card := by
    cases hsub
    rfl
  rw [hcard_congr]
  refine Finset.card_bij
    (fun S hS ↦ fun t ↦ ⟨torusLayerSlice S t, isIndepSet_torusLayerSlice hS t⟩)
    (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦
      disjoint_torusLayerSlice_finRotate hn hS t⟩)
    (fun S₁ _ S₂ _ hEq ↦ ?_)
    (fun w hw ↦ ?_)
  · rw [← torusLayerUnslice_slice S₁, ← torusLayerUnslice_slice S₂]
    congr 1
    funext t
    exact congr_arg Subtype.val (congr_fun hEq t)
  · have hw' : ∀ t : Fin n, Disjoint (w t).1 (w (finRotate n t)).1 :=
      (Finset.mem_filter.mp hw).2
    refine ⟨torusLayerUnslice (fun t ↦ (w t).1), mem_indepSets_torusLayerUnslice w hw', ?_⟩
    funext t
    exact Subtype.ext (torusLayerSlice_unslice (fun s ↦ (w s).1) t)

private theorem submatrix_equiv_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℤ) (e : κ ≃ ι) (k : ℕ) :
    (A.submatrix e e) ^ k = (A ^ k).submatrix e e := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact e.sum_comp (fun l ↦ (A ^ k) (e i) l * A l (e j))

private theorem trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℤ) (e : κ ≃ ι) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.sum_comp (fun i ↦ A i i)

/-- In dimension `d = 1` and for every `n ≥ 2`, the independent-set count `a_1(n)` on the `n`-cycle
equals the `n`-th Lucas number `L_n`. -/
theorem indepCountTorus_one_eq_lucas {n : ℕ} (hn : 2 ≤ n) :
    indepCountTorus 1 n = Nat.lucas n := by
  classical
  have : NeZero n := ⟨by omega⟩
  apply Nat.cast_injective (R := ℤ)
  rw [indepCountTorus_eq_trace_transferMatrix_pow (le_refl 1) hn]
  let pt : Fin 0 → ZMod n := Fin.elim0
  let e : Fin 2 ≃ (torusGraph 0 n).indepSets :=
    { toFun := fun i ↦ if i = 0 then
          ⟨∅, (torusGraph 0 n).empty_mem_indepSets⟩
        else
          ⟨{pt}, (torusGraph 0 n).singleton_mem_indepSets pt⟩
      invFun := fun I ↦ if pt ∈ I.1 then 1 else 0
      left_inv := fun i ↦ by fin_cases i <;> simp
      right_inv := fun I ↦ by
        ext x
        have hx : x = pt := Subsingleton.elim x pt
        subst hx
        by_cases hmem : pt ∈ I.1 <;> simp [hmem] }
  let F : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(1 : ℤ), 1], ![1, 0]]
  have hsub_eq : (transferMatrix 1 n).submatrix e e = F := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, F, transferMatrix_apply]
  have htrace : (transferMatrix 1 n ^ n).trace = (F ^ n).trace := by
    rw [← trace_submatrix_equiv _ e, ← submatrix_equiv_pow, hsub_eq]
  rw [htrace]
  have hF_sq : F ^ 2 = F + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hlucas : ∀ k : ℕ, (F ^ k).trace = (Nat.lucas k : ℤ) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => rw [Nat.lucas_zero]; decide
    | one => rw [Nat.lucas_one]; decide
    | more k ih0 ih1 =>
      have hpow : F ^ (k + 2) = F ^ k + F ^ (k + 1) := by
        calc F ^ (k + 2) = F ^ k * F ^ 2 := pow_add F k 2
          _ = F ^ k * (F + 1) := by rw [hF_sq]
          _ = F ^ (k + 1) + F ^ k := by rw [mul_add, mul_one, ← pow_succ]
          _ = F ^ k + F ^ (k + 1) := add_comm _ _
      rw [hpow, Matrix.trace_add, ih0, ih1, Nat.lucas_add_two, Nat.cast_add]
  exact hlucas n

/-- Closed-form Binet identity `L_n = φ^n + ψ^n` expressing the `n`-th Lucas number in terms of
the golden ratio `φ` and its conjugate `ψ`. -/
theorem lucas_eq_goldenRatio_pow_add_goldenConj_pow (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp
  | more n ih0 ih1 =>
    rw [Nat.lucas_add_two, Nat.cast_add, ih0, ih1]
    calc (Real.goldenRatio ^ n + Real.goldenConj ^ n) +
          (Real.goldenRatio ^ (n + 1) + Real.goldenConj ^ (n + 1))
        = Real.goldenRatio ^ n * (Real.goldenRatio + 1) +
            Real.goldenConj ^ n * (Real.goldenConj + 1) := by ring
      _ = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 +
            Real.goldenConj ^ n * Real.goldenConj ^ 2 := by
            rw [← Real.goldenRatio_sq, ← Real.goldenConj_sq]
      _ = Real.goldenRatio ^ (n + 2) + Real.goldenConj ^ (n + 2) := by ring

/-! ### 7. Tame Primes and the Exceptional Side-Length Set -/

/-- A prime `p` is tame with respect to dimension `d` if `ν_p(a_d(p^k) - 1) = ν_p(a_d(p) - 1)` for
every `k ≥ 1`. -/
def IsTamePrime (d p : ℕ) : Prop :=
  p.Prime ∧ ∀ k : ℕ, 1 ≤ k →
    padicValInt p ((indepCountTorus d (p ^ k) : ℤ) - 1) =
      padicValInt p ((indepCountTorus d p : ℤ) - 1)

theorem isTamePrime_def (d p : ℕ) :
    IsTamePrime d p ↔
      p.Prime ∧ ∀ k : ℕ, 1 ≤ k →
        padicValInt p ((indepCountTorus d (p ^ k) : ℤ) - 1) =
          padicValInt p ((indepCountTorus d p : ℤ) - 1) :=
  Iff.rfl

@[simp, grind =]
theorem isTamePrime_iff {d p : ℕ} :
    IsTamePrime d p ↔
      p.Prime ∧ ∀ k : ℕ, 1 ≤ k →
        padicValInt p ((indepCountTorus d (p ^ k) : ℤ) - 1) =
          padicValInt p ((indepCountTorus d p : ℤ) - 1) :=
  Iff.rfl

theorem IsTamePrime.prime {d p : ℕ} (h : IsTamePrime d p) : p.Prime :=
  h.1

/-- For `n ≥ 1`, `a_d(n) ≥ 2`, so the integer `p`-adic valuation `padicValInt p (a_d(n) - 1)`
coincides with `padicValNat p (a_d(n) - 1)`. -/
theorem padicValInt_indepCountTorus_sub_one_eq_padicValNat {d n : ℕ} (p : ℕ) (hn : 1 ≤ n) :
    padicValInt p ((indepCountTorus d n : ℤ) - 1) =
      padicValNat p (indepCountTorus d n - 1) := by
  have h2 : 2 ≤ indepCountTorus d n := two_le_indepCountTorus hn
  have hcast : ((indepCountTorus d n : ℤ) - 1) = ((indepCountTorus d n - 1 : ℕ) : ℤ) := by omega
  rw [hcast, padicValInt.of_nat, Nat.padicValNat_def]

/-- Characterization of `IsTamePrime d p` in terms of `padicValNat`. -/
theorem isTamePrime_iff_padicValNat {d p : ℕ} :
    IsTamePrime d p ↔
      p.Prime ∧ ∀ k : ℕ, 1 ≤ k →
        padicValNat p (indepCountTorus d (p ^ k) - 1) =
          padicValNat p (indepCountTorus d p - 1) := by
  refine and_congr_right fun hp ↦ forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  have hp1 : 1 ≤ p := hp.pos
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  rw [padicValInt_indepCountTorus_sub_one_eq_padicValNat p hpk1,
    padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp1]

/-- The set `Tame_d` of primes that are tame with respect to dimension `d`. -/
def tamePrimes (d : ℕ) : Set ℕ :=
  {p : ℕ | IsTamePrime d p}

theorem tamePrimes_def (d : ℕ) : tamePrimes d = {p : ℕ | IsTamePrime d p} :=
  rfl

@[simp, grind =]
theorem mem_tamePrimes_iff {d p : ℕ} : p ∈ tamePrimes d ↔ IsTamePrime d p :=
  Iff.rfl

/-- The exceptional set `E_d = {n ≥ 1 | a_d(n) = κ_d^{n^d}}` of side lengths where the discrete
torus independent-set count equals the exact `n^d`-th power of `κ_d`. -/
def exceptionalSet (d : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (indepCountTorus d n : ℝ) = hardCoreConst d ^ (n ^ d)}

theorem exceptionalSet_def (d : ℕ) :
    exceptionalSet d = {n : ℕ | 1 ≤ n ∧ (indepCountTorus d n : ℝ) = hardCoreConst d ^ (n ^ d)} :=
  rfl

@[simp, grind =]
theorem mem_exceptionalSet_iff {d n : ℕ} :
    n ∈ exceptionalSet d ↔ 1 ≤ n ∧ (indepCountTorus d n : ℝ) = hardCoreConst d ^ (n ^ d) :=
  Iff.rfl

theorem zero_notMem_exceptionalSet (d : ℕ) : 0 ∉ exceptionalSet d := by
  simp

/-- When `0 ≤ κ_d`, a positive side length `n` lies in `E_d` if and only if `γ_n = κ_d`. -/
theorem mem_exceptionalSet_iff_torusRoot_eq_of_nonneg {d n : ℕ} (hκ : 0 ≤ hardCoreConst d) :
    n ∈ exceptionalSet d ↔ 1 ≤ n ∧ torusRoot d n = hardCoreConst d := by
  rw [mem_exceptionalSet_iff]
  refine and_congr_right fun hn ↦ ?_
  have hnd_ne : n ^ d ≠ 0 := Nat.pos_iff_ne_zero.mp (pow_pos hn d)
  have hcast : (1 : ℝ) / ((n : ℝ) ^ d) = ((n ^ d : ℕ) : ℝ)⁻¹ := by
    rw [one_div, Nat.cast_pow]
  rw [torusRoot_def, hcast]
  constructor
  · intro heq
    rw [heq, Real.pow_rpow_inv_natCast hκ hnd_ne]
  · intro hroot
    rw [← hroot]
    have hnn : 0 ≤ (indepCountTorus d n : ℝ) := Nat.cast_nonneg _
    exact (Real.rpow_inv_natCast_pow hnn hnd_ne).symm

end Papers.arxiv_2608_28332
