module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Papers.arxiv_2608_03687.Defs
public import Papers.arxiv_2608_03687.HypergraphMatchings
public import Papers.arxiv_2608_03687.PartitionApproximation
public import Papers.arxiv_2608_03687.SpinSystem

import PaperLib.Combinatorics.Hypergraph.Defs
import Papers.arxiv_2608_03687.TaylorApproximation
import Papers.arxiv_2608_03687.ZeroFree

/-!
# Intended-Domain Non-Vacuity Witnesses

Concrete non-degenerate witnesses establishing joint satisfiability of all hypotheses in the
sub-Gaussian (`theorem_1_2`), sparse-field (`theorem_1_3`), polynomial-approximation
(`approxWithinRelError_partitionScaleFun_of_subgaussian`,
`approxWithinRelError_partitionScaleFun_of_sparse`), spin-system logarithmic-field
(`spinPartitionFunction_ne_zero_of_subgaussian_logField`), and hypergraph-matching
(`hypergraphMatchingSoftPartition_ne_zero_of_sparse`,
`hypergraphMatchingSoftPartition_ne_zero_of_subgaussian`) theorems.

## Main declarations

* `Papers.arxiv_2608_03687.witness_subgaussian_theorem_1_2_and_approx`: joint witness on
  `Fin 24` with overlapping nontrivial potentials and `p = 1/2`.
* `Papers.arxiv_2608_03687.witness_sparse_theorem_1_3_and_approx`: joint witness on `Fin 3`
  with `p = exp(-6) / 2`.
* `Papers.arxiv_2608_03687.witness_spin_system_logField`: joint witness on `Fin 25` with
  strictly positive external field `α = 1/100` and non-constant pair Ising-type interactions.
* `Papers.arxiv_2608_03687.triangleHypergraph`,
  `Papers.arxiv_2608_03687.witness_hypergraph_matching_triangle`: non-vacuity witness on `K₃`
  exhibiting both a matching with zero penalty and a non-matching with positive penalty.
* `Papers.arxiv_2608_03687.starHypergraph24`,
  `Papers.arxiv_2608_03687.witness_hypergraph_matching_star_subgaussian`: non-vacuity witness on
  the `24`-petal star hypergraph.

## Source correspondence

* Non-vacuity and sanity checks for Theorems `(1.2)`, `(1.3)`, and Sections `(1.4)–(1.6)`, `(2.2)`
  of `fields.tex` (`arXiv:2608.03687v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open MeasureTheory ProbabilityTheory Hypergraph
open scoped BigOperators unitInterval

section NonVacuityWitnesses

private lemma isHammingLipschitz_bool_step {ι : Type*} [Fintype ι] (P : (ι → Bool) → Prop)
    [DecidablePred P] (c : ℂ) {L : ℝ} (hc : ‖c‖ ≤ L) :
    IsHammingLipschitz L (fun x : ι → Bool ↦ if P x then c else 0) := by
  rw [isHammingLipschitz_iff]
  refine ⟨(norm_nonneg c).trans hc, fun x y ↦ ?_⟩
  by_cases hxy : P x ↔ P y
  · have hl : 0 ≤ L * (hammingDist x y : ℝ) :=
      mul_nonneg ((norm_nonneg c).trans hc) (Nat.cast_nonneg _)
    by_cases hx : P x
    · simp [hx, hxy.mp hx, hl]
    · have hy : ¬ P y := fun h ↦ hx (hxy.mpr h)
      simp [hx, hy, hl]
  · have hdr : (1 : ℝ) ≤ (hammingDist x y : ℝ) :=
      by exact_mod_cast hammingDist_pos.mpr fun h ↦ hxy (by subst h; exact Iff.rfl)
    have hnorm : ‖(if P x then c else 0) - (if P y then c else 0)‖ ≤ L := by
      by_cases hx : P x <;> by_cases hy : P y <;> simp [hx, hy] <;> linarith [norm_nonneg c]
    exact hnorm.trans (le_mul_of_one_le_right ((norm_nonneg c).trans hc) hdr)

private def twoCoordPhi (n : ℕ) (hn : 2 ≤ n) (c : ℝ) : Fin 2 → (Fin n → Bool) → ℂ :=
  fun i x ↦
    if i = 0 then (if x ⟨0, by omega⟩ = true then (c : ℂ) else 0)
    else (if x ⟨0, by omega⟩ = true ∧ x ⟨1, by omega⟩ = true then (Complex.I * c : ℂ) else 0)

private def twoCoordJ (n : ℕ) (hn : 2 ≤ n) : Fin 2 → Finset (Fin n) :=
  fun i ↦ if i = 0 then {⟨0, by omega⟩} else {⟨0, by omega⟩, ⟨1, by omega⟩}

private lemma witness_twoCoord_system {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    (∀ i, twoCoordPhi n hn c i (fun _ ↦ false) = 0) ∧
    (∀ i, twoCoordPhi n hn c i (fun _ ↦ true) ≠ twoCoordPhi n hn c i (fun _ ↦ false)) ∧
    (twoCoordJ n hn 0 ∩ twoCoordJ n hn 1).Nonempty ∧
    (∀ i, IsHammingLipschitz c (twoCoordPhi n hn c i)) ∧
    (∀ i, DependsOnlyOn (twoCoordPhi n hn c i) (twoCoordJ n hn i : Set (Fin n))) ∧
    (∀ i, (twoCoordJ n hn i).card ≤ 2) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [twoCoordPhi],
    fun i ↦ by fin_cases i <;> simp [twoCoordPhi, hc.ne'],
    ⟨⟨0, by omega⟩, by simp [twoCoordJ]⟩,
    fun i ↦ by
      fin_cases i
      · exact isHammingLipschitz_bool_step (fun x : Fin n → Bool ↦ x ⟨0, by omega⟩ = true)
          (c : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hc.le])
      · exact isHammingLipschitz_bool_step
          (fun x : Fin n → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨1, by omega⟩ = true)
          (Complex.I * c : ℂ)
          (by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]),
    fun i ↦ dependsOnlyOn_iff.mpr fun x y hxy ↦ by
      fin_cases i
      · simp [twoCoordPhi, hxy ⟨0, by omega⟩ (by simp [twoCoordJ])]
      · simp [twoCoordPhi, hxy ⟨0, by omega⟩ (by simp [twoCoordJ]),
          hxy ⟨1, by omega⟩ (by simp [twoCoordJ])],
    fun i ↦ by
      fin_cases i
      · simp [twoCoordJ]
      · simp [twoCoordJ]⟩

/-- Non-vacuity witness for `theorem_1_2` and
`approxWithinRelError_partitionScaleFun_of_subgaussian` at `m = 2`, `r = 24`, `p = 1/2`, with
nontrivial non-constant `φ₀, φ₁` on overlapping supports `J₀ ∩ J₁ ≠ ∅`. -/
theorem witness_subgaussian_theorem_1_2_and_approx :
    let pHalf : unitInterval :=
      probParam (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    ∃ (φ : Fin 2 → (Fin 24 → Bool) → ℂ) (L : Fin 2 → ℝ) (J : Fin 2 → Finset (Fin 24)),
      (∀ i, φ i (fun _ ↦ false) = 0) ∧
      (∀ i, φ i (fun _ ↦ true) ≠ φ i (fun _ ↦ false)) ∧
      (J 0 ∩ J 1).Nonempty ∧
      (∀ i, IsHammingLipschitz (L i) (φ i)) ∧
      (∀ i, DependsOnlyOn (φ i) (J i : Set (Fin 24))) ∧
      (∀ i, (J i).card ≤ 24) ∧
      (∀ j : Fin 24,
        (1 + 2 * (1 / 2 : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), L i ≤
          1 / (10 * Real.sqrt ((24 : ℝ) * (1 / 2 : ℝ)))) ∧
      (∫ x, Complex.exp (∑ i : Fin 2, φ i x) ∂bernoulliHomMeasure (Fin 24) pHalf ≠ 0) ∧
      (∃ k : ℕ, 1 ≤ k ∧ ApproxWithinRelError (1 / 10) (partitionScaleFun φ pHalf 1)
        (Complex.exp (logDerivTaylorPoly (partitionScaleMoment φ pHalf) k 1))) := by
  intro pHalf
  have hn : 2 ≤ 24 := by norm_num
  obtain ⟨hφ0, hnc, hne, hlip, hdep, hJ2⟩ :=
    witness_twoCoord_system hn (c := 1 / 200) (by norm_num)
  have hJ_card : ∀ i, (twoCoordJ 24 hn i).card ≤ 24 := fun i ↦ (hJ2 i).trans (by norm_num)
  have hinf : ∀ j : Fin 24, (1 + 2 * (1 / 2 : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ twoCoordJ 24 hn i), (1 / 200 : ℝ) ≤
        1 / (10 * Real.sqrt ((24 : ℝ) * (1 / 2 : ℝ))) := by
    intro j
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ twoCoordJ 24 hn i),
        (1 / 200 : ℝ) ≤ 1 / 100 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by norm_num).trans_eq (by norm_num)
    have hsqrt : Real.sqrt ((24 : ℝ) * (1 / 2 : ℝ)) ≤ 5 := by
      rw [show (24 : ℝ) * (1 / 2 : ℝ) = 12 by norm_num]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    refine (by linarith : (1 + 2 * (1 / 2 : ℝ)) * _ ≤ 1 / 50).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hinf0 : ∀ j : Fin 24,
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ twoCoordJ 24 hn i), (1 / 200 : ℝ) ≤
        1 / (10 * Real.sqrt ((24 : ℝ) * (1 / 2 : ℝ))) := fun j ↦ by
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ twoCoordJ 24 hn i),
        (1 / 200 : ℝ) := Finset.sum_nonneg fun _ _ ↦ by norm_num
    linarith [hinf j]
  obtain ⟨k, hk1, -, happrox, -⟩ := approxWithinRelError_partitionScaleFun_of_subgaussian
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) (δ := (1 / 2 : ℝ)) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : (12 : ℝ) ≤ (24 : ℝ) * (1 / 2 : ℝ))
    hφ0 hlip hdep hJ_card hinf
  exact ⟨twoCoordPhi 24 hn (1 / 200), fun _ ↦ 1 / 200, twoCoordJ 24 hn,
    hφ0, hnc, hne, hlip, hdep, hJ_card, hinf,
    theorem_1_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlip hdep hJ_card hinf0,
    ⟨k, hk1, happrox⟩⟩

/-- Non-vacuity witness for `theorem_1_3` and `approxWithinRelError_partitionScaleFun_of_sparse`
at `m = 2`, `r = 2`, `L = 1`, `p = exp (-6) / 2`, with nontrivial non-constant `φ₀, φ₁` on
overlapping supports `J₀ ∩ J₁ ≠ ∅`. -/
theorem witness_sparse_theorem_1_3_and_approx :
    let p : ℝ := Real.exp (-6) / 2
    let q : ℝ := 1 - p
    ∃ (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
      (φ : Fin 2 → (Fin 3 → Bool) → ℂ) (L_fn : Fin 2 → ℝ) (J : Fin 2 → Finset (Fin 3)),
      (∀ i, φ i (fun _ ↦ false) = 0) ∧
      (∀ i, φ i (fun _ ↦ true) ≠ φ i (fun _ ↦ false)) ∧
      (J 0 ∩ J 1).Nonempty ∧
      (∀ i, IsHammingLipschitz (L_fn i) (φ i)) ∧
      (∀ i, DependsOnlyOn (φ i) (J i : Set (Fin 3))) ∧
      (∀ i, (J i).card ≤ 2) ∧
      (∀ j : Fin 3,
        (1 + 2 * (1 / 2 : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), L_fn i ≤
          (1 / 5 : ℝ) * 1) ∧
      (∫ x, Complex.exp (∑ i : Fin 2, φ i x)
        ∂bernoulliHomMeasure (Fin 3) (probParam hp hpq hsum) ≠ 0) ∧
      (∃ k : ℕ, 1 ≤ k ∧
        ApproxWithinRelError (1 / 10)
          (partitionScaleFun φ (probParam hp hpq hsum) 1)
          (Complex.exp (logDerivTaylorPoly
            (partitionScaleMoment φ (probParam hp hpq hsum)) k 1))) := by
  intro p q
  have hn : 2 ≤ 3 := by norm_num
  have hp : 0 < p := div_pos (Real.exp_pos _) (by norm_num)
  have hpq : p ≤ q := by
    have : Real.exp (-6 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [p, q]
    linarith
  have hsum : p + q = 1 := by dsimp only [q]; ring
  obtain ⟨hφ0, hnc, hne, hlip, hdep, hJ_card⟩ :=
    witness_twoCoord_system hn (c := 1 / 20) (by norm_num)
  have hinf : ∀ j : Fin 3, (1 + 2 * (1 / 2 : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ twoCoordJ 3 hn i), (1 / 20 : ℝ) ≤
        (1 / 5 : ℝ) * 1 := fun j ↦ by
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ twoCoordJ 3 hn i),
        (1 / 20 : ℝ) ≤ 1 / 10 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by norm_num).trans_eq (by norm_num)
    linarith
  have hinf0 : ∀ j : Fin 3,
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ twoCoordJ 3 hn i), (1 / 20 : ℝ) ≤
        (1 / 5 : ℝ) * 1 := fun j ↦ by
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ twoCoordJ 3 hn i),
        (1 / 20 : ℝ) := Finset.sum_nonneg fun _ _ ↦ by norm_num
    linarith [hinf j]
  have hp_eq : p = Real.exp (-6 * 1) / (2 : ℕ) := by norm_num [p]
  obtain ⟨k, hk1, -, happrox, -⟩ := approxWithinRelError_partitionScaleFun_of_sparse
    hp hpq hsum zero_lt_one (by norm_num) (δ := (1 / 2 : ℝ)) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hφ0 hlip hdep hJ_card hinf hp_eq
  exact ⟨hp, hpq, hsum, twoCoordPhi 3 hn (1 / 20), fun _ ↦ 1 / 20, twoCoordJ 3 hn,
    hφ0, hnc, hne, hlip, hdep, hJ_card, hinf,
    theorem_1_3 hp hpq hsum zero_lt_one (by norm_num) hlip hdep hJ_card hinf0 hp_eq,
    ⟨k, hk1, happrox⟩⟩

/-- Non-vacuity witness for `spinPartitionFunction_ne_zero_of_subgaussian_logField` on `Fin 25`
with strictly positive external field `α = 1/100 > 0`, `β = 1 > 0`, and non-constant pair
Ising-type interactions. -/
theorem witness_spin_system_logField :
    ∃ φ : Fin 2 → (Fin 25 → ℝ) → ℂ,
      (φ 0 (fun _ ↦ 1) ≠ φ 0 (fun j ↦ if j = 0 then -1 else 1)) ∧
      (φ 1 (fun _ ↦ 1) ≠ φ 1 (fun j ↦ if j = 0 then -1 else 1)) ∧
      spinPartitionFunction φ ((1 / 100 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ≠ 0 := by
  let φ : Fin 2 → (Fin 25 → ℝ) → ℂ := fun i x ↦
    if i = 0 then (1 / 400 : ℂ) * (x 0 : ℂ) * (x 1 : ℂ)
    else (Complex.I / 400 : ℂ) * (x 0 : ℂ) * (x 2 : ℂ)
  let L : Fin 2 → ℝ := fun _ ↦ 1 / 200
  let J : Fin 2 → Finset (Fin 25) := fun i ↦ if i = 0 then {0, 1} else {0, 2}
  have hnc0 : φ 0 (fun _ ↦ 1) ≠ φ 0 (fun j ↦ if j = 0 then -1 else 1) := by
    simp [φ]
    norm_num
  have hnc1 : φ 1 (fun _ ↦ 1) ≠ φ 1 (fun j ↦ if j = 0 then -1 else 1) := by
    simp only [φ, Fin.one_eq_zero_iff, ↓reduceIte, Complex.ofReal_one, mul_one, Fin.isValue,
      Fin.reduceEq, Complex.ofReal_neg, mul_neg]
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  have hrexp : 24 * Real.exp (2 * (1 : ℝ) * (1 / 100 : ℝ)) ≤ (25 : ℕ) := by
    have hadd := Real.add_one_le_exp (-(1 / 50 : ℝ))
    have hexp_inv : (49 / 50 : ℝ) ≤ (Real.exp (2 * (1 : ℝ) * (1 / 100 : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]
      linarith
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 49 / 50) hexp_inv
    rw [inv_inv] at this
    norm_num
    linarith
  have hspin_norm : ∀ x : Fin 25 → ℝ, (∀ j, x j = 1 ∨ x j = -1) → ∀ j, ‖(x j : ℂ)‖ = 1 :=
    fun x hx j ↦ by rcases hx j with h | h <;> simp [h]
  have hlip : ∀ (i : Fin 2) (x y : Fin 25 → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → ‖φ i x - φ i y‖ ≤ L i * (hammingDist x y : ℝ) := by
    intro i x y hx hy
    fin_cases i
    · dsimp only [φ, L]
      by_cases hxy : x 0 = y 0 ∧ x 1 = y 1
      · simp [hxy.1, hxy.2]
      · have hdr : (1 : ℝ) ≤ (hammingDist x y : ℝ) :=
          by exact_mod_cast hammingDist_pos.mpr fun h ↦ hxy (by subst h; exact ⟨rfl, rfl⟩)
        have hb : ‖(1 / 400 : ℂ) * (x 0 : ℂ) * (x 1 : ℂ) -
            (1 / 400 : ℂ) * (y 0 : ℂ) * (y 1 : ℂ)‖ ≤ 1 / 200 :=
          (norm_sub_le _ _).trans <| by
            simp only [norm_mul, hspin_norm x hx, hspin_norm y hy, mul_one]
            norm_num
        exact hb.trans (by linarith)
    · dsimp only [φ, L]
      by_cases hxy : x 0 = y 0 ∧ x 2 = y 2
      · simp [hxy.1, hxy.2]
      · have hdr : (1 : ℝ) ≤ (hammingDist x y : ℝ) :=
          by exact_mod_cast hammingDist_pos.mpr fun h ↦ hxy (by subst h; exact ⟨rfl, rfl⟩)
        have hb : ‖(Complex.I / 400 : ℂ) * (x 0 : ℂ) * (x 2 : ℂ) -
            (Complex.I / 400 : ℂ) * (y 0 : ℂ) * (y 2 : ℂ)‖ ≤ 1 / 200 :=
          (norm_sub_le _ _).trans <| by
            simp only [norm_mul, hspin_norm x hx, hspin_norm y hy, mul_one, norm_div,
              Complex.norm_I]
            norm_num
        exact hb.trans (by linarith)
  have hdep : ∀ (i : Fin 2) (x y : Fin 25 → ℝ), (∀ j, x j = 1 ∨ x j = -1) →
      (∀ j, y j = 1 ∨ y j = -1) → (∀ j ∈ J i, x j = y j) → φ i x = φ i y := by
    intro i x y _ _ hxy
    fin_cases i
    · simp [φ, hxy 0 (by simp [J]), hxy 1 (by simp [J])]
    · simp [φ, hxy 0 (by simp [J]), hxy 2 (by simp [J])]
  have hinf : ∀ j : Fin 25,
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), (1 : ℝ) * L i ≤
        Real.exp ((1 : ℝ) * (1 / 100 : ℝ)) / (10 * Real.sqrt (25 : ℝ)) := by
    intro j
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), (1 : ℝ) * L i ≤ 1 / 100 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by norm_num [L]).trans_eq (by norm_num [L])
    have h1 : (1 / 100 : ℝ) ≤ 1 / (10 * Real.sqrt (25 : ℝ)) := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    exact hsum_le.trans (h1.trans (div_le_div_of_nonneg_right (Real.one_le_exp (by norm_num))
      (by positivity)))
  exact ⟨φ, hnc0, hnc1, spinPartitionFunction_ne_zero_of_subgaussian_logField (r := 25)
    (by norm_num) zero_lt_one (by norm_num) hrexp (fun _ ↦ by norm_num [L])
    hlip hdep (fun i ↦ by fin_cases i <;> decide) hinf⟩

/-- Concrete triangle hypergraph `K₃` on `Fin 3` (`V = Fin 3`, `E = {{0, 1}, {1, 2}, {0, 2}}`). -/
def triangleHypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {0, 2}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

noncomputable instance instFintypeTriangleHypergraphEdgeSet :
    Fintype triangleHypergraph.edgeSet :=
  Fintype.ofFinite _

/-- Non-vacuity witness for hypergraph matchings on `K₃` in the sparse regime (`p = exp(-6)/2`):
exhibits both a matching with zero penalty and a non-matching with positive penalty, and proves
`hypergraphMatchingSoftPartition triangleHypergraph p (1 / 10) ≠ 0`. -/
theorem witness_hypergraph_matching_triangle :
    let H : Hypergraph (Fin 3) := triangleHypergraph
    let p : ℝ := Real.exp (-6) / 2
    ∃ (hp : 0 < p) (hpq : p ≤ 1 - p) (hsum : p + (1 - p) = 1)
      (xMatch xBad : H.edgeSet → Bool),
      H.IsMatching (hypergraphSelectedEdges H xMatch) ∧
      (∀ v : Fin 3, hypergraphVertexPenalty H v xMatch = 0) ∧
      ¬ H.IsMatching (hypergraphSelectedEdges H xBad) ∧
      1 ≤ ∑ v : Fin 3, hypergraphVertexPenalty H v xBad ∧
      hypergraphMatchingSoftPartition H (probParam hp hpq hsum) (1 / 10 : ℂ) ≠ 0 := by
  classical
  let H : Hypergraph (Fin 3) := triangleHypergraph
  let p : ℝ := Real.exp (-6) / 2
  have hp : 0 < p := div_pos (Real.exp_pos _) (by norm_num)
  have hpq : p ≤ 1 - p := by
    have : Real.exp (-6 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [p]
    linarith
  have hsum : p + (1 - p) = 1 := by ring
  let e01 : H.edgeSet := ⟨{0, 1}, by simp [H, triangleHypergraph]⟩
  let e12 : H.edgeSet := ⟨{1, 2}, by simp [H, triangleHypergraph]⟩
  let xMatch : H.edgeSet → Bool := fun e ↦ decide (e = e01)
  let xBad : H.edgeSet → Bool := fun e ↦ decide (e = e01 ∨ e = e12)
  have hMatch : H.IsMatching (hypergraphSelectedEdges H xMatch) := by
    refine ⟨hypergraphSelectedEdges_subset_edgeSet H xMatch, fun a ha b hb hab ↦ ?_⟩
    rcases mem_hypergraphSelectedEdges_iff.mp ha with ⟨haE, hxa⟩
    rcases mem_hypergraphSelectedEdges_iff.mp hb with ⟨hbE, hxb⟩
    exact absurd (congrArg Subtype.val
      ((by simpa [xMatch] using hxa : (⟨a, haE⟩ : H.edgeSet) = e01).trans
        (by simpa [xMatch] using hxb : (⟨b, hbE⟩ : H.edgeSet) = e01).symm)) hab
  have hBad : ¬ H.IsMatching (hypergraphSelectedEdges H xBad) := by
    intro hm
    have ha : ({0, 1} : Set (Fin 3)) ∈ hypergraphSelectedEdges H xBad :=
      mem_hypergraphSelectedEdges_iff.mpr ⟨e01.2, by simp [xBad, e01]⟩
    have hb : ({1, 2} : Set (Fin 3)) ∈ hypergraphSelectedEdges H xBad :=
      mem_hypergraphSelectedEdges_iff.mpr ⟨e12.2, by simp [xBad, e12]⟩
    have hne : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := by
      intro h
      have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ by simp
      simp at h0
    exact Set.disjoint_left.mp (hm.2 ha hb hne)
      (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _)
  have hpair_ncard : ∀ (v : Fin 3) {a b : Set (Fin 3)},
      H.incEdges v ⊆ {a, b} → H.degree v ≤ 2 := fun v _ _ hsub ↦ by
    calc H.degree v = (H.incEdges v).ncard := Hypergraph.degree_def _ _
      _ ≤ ({_, _} : Set (Set (Fin 3))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  have hdeg : ∀ v : Fin 3, H.degree v ≤ 2 := fun v ↦ by
    fin_cases v
    · exact hpair_ncard 0 (a := {0, 1}) (b := {0, 2}) fun e he ↦ by
        rcases Hypergraph.mem_incEdges_iff.mp he with ⟨heE, hv⟩
        rcases heE with rfl | rfl | rfl <;> simp_all
    · exact hpair_ncard 1 (a := {0, 1}) (b := {1, 2}) fun e he ↦ by
        rcases Hypergraph.mem_incEdges_iff.mp he with ⟨heE, hv⟩
        rcases heE with rfl | rfl | rfl <;> simp_all
    · exact hpair_ncard 2 (a := {1, 2}) (b := {0, 2}) fun e he ↦ by
        rcases Hypergraph.mem_incEdges_iff.mp he with ⟨heE, hv⟩
        rcases heE with rfl | rfl | rfl <;> simp_all
  have hrank : ∀ e ∈ H.edgeSet, e.ncard ≤ 2 := fun e he ↦ by
    rcases he with rfl | rfl | rfl <;> exact (Set.ncard_insert_le _ _).trans (by simp)
  have hlam : (2 : ℝ) * ‖(1 / 10 : ℂ)‖ ≤ (1 / 5 : ℝ) * 1 := by
    rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  exact ⟨hp, hpq, hsum, xMatch, xBad, hMatch,
    (hypergraphVertexPenalty_eq_zero_iff H xMatch).mpr hMatch,
    hBad, one_le_sum_hypergraphVertexPenalty_of_not_isMatching H hBad,
    hypergraphMatchingSoftPartition_ne_zero_of_sparse H hp hpq hsum zero_lt_one
      (by norm_num) hdeg hrank (by norm_num [p]) hlam⟩

/-- Concrete `24`-petal star hypergraph on `Fin 25` (`V = Fin 25`, edges `{0, j.succ}` for
`j : Fin 24`). -/
def starHypergraph24 : Hypergraph (Fin 25) where
  vertexSet := Set.univ
  edgeSet := Set.range fun j : Fin 24 ↦ ({0, j.succ} : Set (Fin 25))
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

noncomputable instance instFintypeStarHypergraph24EdgeSet :
    Fintype starHypergraph24.edgeSet :=
  Fintype.ofFinite _

/-- Non-vacuity witness for `hypergraphMatchingSoftPartition_ne_zero_of_subgaussian` on the
`24`-petal star hypergraph (`r = 24`, `k = 2`, `p = 1/2`, `λ = 1/80`). -/
theorem witness_hypergraph_matching_star_subgaussian :
    hypergraphMatchingSoftPartition starHypergraph24
      (probParam (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1))
      (1 / 80 : ℂ) ≠ 0 := by
  have hdeg : ∀ v : Fin 25, starHypergraph24.degree v ≤ 24 := fun v ↦
    calc starHypergraph24.degree v
        = (starHypergraph24.incEdges v).ncard := Hypergraph.degree_def _ _
      _ ≤ starHypergraph24.edgeSet.ncard :=
          Set.ncard_le_ncard (starHypergraph24.incEdges_subset_edgeSet v) (Set.toFinite _)
      _ ≤ 24 := by
          have himg : starHypergraph24.edgeSet =
              (fun j : Fin 24 ↦ ({0, j.succ} : Set (Fin 25))) '' Set.univ := by
            simp [starHypergraph24]
          rw [himg]
          exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have hrank : ∀ e ∈ starHypergraph24.edgeSet, e.ncard ≤ 2 := by
    rintro e ⟨j, rfl⟩
    exact (Set.ncard_insert_le _ _).trans (by simp)
  have hlam : (2 : ℝ) * ‖(1 / 80 : ℂ)‖ ≤ 1 / (10 * Real.sqrt ((24 : ℝ) * (1 / 2 : ℝ))) := by
    rw [show (1 / 80 : ℂ) = ((1 / 80 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    have hsqrt : Real.sqrt ((24 : ℝ) * (1 / 2 : ℝ)) ≤ 4 := by
      rw [show (24 : ℝ) * (1 / 2 : ℝ) = 12 by norm_num]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact hypergraphMatchingSoftPartition_ne_zero_of_subgaussian starHypergraph24
    (by norm_num) (by norm_num) (by norm_num) hdeg hrank (by norm_num) hlam

end NonVacuityWitnesses

end Papers.arxiv_2608_03687
