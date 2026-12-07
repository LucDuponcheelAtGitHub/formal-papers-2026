module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sinclair, "An operator-theory
   construction on geometric lattices", arXiv:2603.24949 (v2), https://arxiv.org/abs/2603.24949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24949.RadialJacobi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff

import Mathlib.Data.Finset.Grade
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Determinant

/-!
# Boolean Lattices and the Krawtchouk Jacobi Matrix

This module formalizes Section 5.2 ("Boolean lattices and the Krawtchouk Jacobi matrix") of
Thomas Sinclair, "An operator-theory construction on geometric lattices" (`arXiv:2603.24949v2`)
under standard Lean axioms:

1. **Boolean lattice combinatorics and Jacobi coefficients**: rank and atom-count identification
   on $\mathrm{B}_n = \mathrm{Finset}\,(\mathrm{Fin}\,n)$, binomial layer cardinalities, the
   explicit centered Krawtchouk off-diagonal Jacobi formula
   $\beta_k = \frac{1}{2}\sqrt{(k+1)(n-k)}$, palindromic symmetry $\beta_{n-1-k} = \beta_k$,
   and $S_n$-equivariant radial subspace invariance.
2. **Small Boolean examples and continuant resolvent**: explicit $2 \times 2$ Jacobi matrix for
   $\mathrm{B}_1$, determinant polynomials and evaluations for $\mathrm{B}_1, \mathrm{B}_2,
   \mathrm{B}_3$, the Boolean continuant recurrence, and exact leading-minor $(0,0)$-resolvent
   $D_{n-1}(t)/D_n(t)$ via palindromic symmetry.
3. **Hypercube adjacency, Walsh–Hadamard eigenbasis, and spectral-sum resolvent**: bit-flip
   action of `hamiltonian (Finset (Fin n))`, orthonormal Walsh–Hadamard basis `walshBasis n` with
   eigenvalues $n/2 - |T|$, binomial vacuum power moments, radial Walsh eigenbasis
   `walshRadialBasis n`, factored determinant polynomial, and closed spectral-sum resolvent
   formula.

## Main declarations

- `instIsAtomisticFinset`, `rk_finset`, `latticeRank_finset`, `rankLayer_finset`,
  `layerCard_finset`, `isAtom_finset_iff`, `atomsFinset_finset`, `atomCount_finset`
- `jacobiBeta_finset`, `jacobiBeta_finset_ge`, `jacobiBeta_finset_sq`, `jacobiBeta_finset_symm`,
  `finsetOrderIso`, `exists_perm_finset_map_eq`, `radialSubspace_invariant_finset`
- `jacobiBeta_finset_one_zero`, `jacobiMatrixOf_finset_one`, `latticeJacobiMatrix_finset_one_apply`,
  `jacobiDetPoly_finset_one`, `jacobiDetEval_finset_one`, `jacobiBeta_finset_two_zero`,
  `jacobiBeta_finset_two_one`, `jacobiDetPoly_finset_two`, `jacobiDetEval_finset_two`,
  `jacobiBeta_finset_three_zero`, `jacobiBeta_finset_three_one`, `jacobiBeta_finset_three_two`,
  `jacobiDetPoly_finset_three`, `jacobiDetEval_finset_three`
- `jacobiDetPoly_finset_succ`, `jacobiDetEval_finset_succ`,
  `boolean_resolvent_eq_leading_div_det`, `boolean_resolvent_eq_radialCompression`
- `hamiltonian_finset_basisVec`, `walshVec`, `orthonormal_walshVec`, `walshBasis`,
  `hamiltonian_finset_walshVec`, `boolean_vacuum_pow_moment`, `boolean_jacobi_pow_moment`
- `walshRadialVec`, `normalizedWalshRadial`, `orthonormal_normalizedWalshRadial`,
  `walshRadialBasis`, `jacobiDetEval_finset_eq_prod`, `jacobiDetPoly_finset_eq_prod`,
  `boolean_resolvent_eq_spectral_sum`, `boolean_resolvent_eq_spectral_sum_of_det_ne_zero`

## Source correspondence

- Prop. 5.2 (`\label{prop:boolean-beta}`, `jacobi-v1.tex`, lines 572-605): `rk_finset`,
  `latticeRank_finset`, `layerCard_finset`, `atomCount_finset`, `jacobiBeta_finset`,
  `jacobiBeta_finset_symm`, `radialSubspace_invariant_finset`.
- Ex. 5.4 (`jacobi-v1.tex`, lines 614-639): `jacobiBeta_finset_one_zero`,
  `jacobiMatrixOf_finset_one`, `jacobiDetEval_finset_one`, `jacobiDetEval_finset_two`,
  `jacobiDetEval_finset_three`.
- Continuant recurrence & resolvent (`jacobi-v1.tex`, lines 648-661):
  `jacobiDetPoly_finset_succ`, `jacobiDetEval_finset_succ`, `boolean_resolvent_eq_leading_div_det`.
- Spectral-sum formula (`jacobi-v1.tex`, lines 663-675): `hamiltonian_finset_basisVec`,
  `walshVec`, `orthonormal_walshVec`, `walshBasis`, `hamiltonian_finset_walshVec`,
  `boolean_vacuum_pow_moment`, `walshRadialBasis`, `jacobiDetEval_finset_eq_prod`,
  `boolean_resolvent_eq_spectral_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24949

/-! ### 1. Boolean Lattice Combinatorics and Jacobi Coefficients -/

section BooleanCombinatorics

/-- Scoped `IsAtomistic` instance on `Finset α`. -/
scoped instance instIsAtomisticFinset {α : Type*} :
    IsAtomistic (Finset α) where
  isLUB_atoms b := by
    refine ⟨(fun a ↦ ({a} : Finset α)) '' (b : Set α), ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; exact Finset.singleton_subset_iff.mpr ha
    · intro u hu a ha; exact Finset.singleton_subset_iff.mp (hu ⟨a, ha, rfl⟩)
    · rintro _ ⟨a, _, rfl⟩; exact Finset.isAtom_singleton a

/-- Rank of a subset `S : Finset (Fin n)` equals its cardinality. -/
theorem rk_finset (n : ℕ) (S : Finset (Fin n)) : rk S = S.card := by
  rw [rk_eq_grade, Finset.grade_eq]

/-- Total rank of the Boolean lattice `Finset (Fin n)` equals `n`. -/
theorem latticeRank_finset (n : ℕ) : latticeRank (Finset (Fin n)) = n := by
  rw [latticeRank_def, rk_finset, Finset.top_eq_univ, Finset.card_univ, Fintype.card_fin]

/-- The rank-`k` layer of `Finset (Fin n)` consists of all `k`-element subsets of `Fin n`. -/
theorem rankLayer_finset (n k : ℕ) :
    rankLayer (Finset (Fin n)) k = (Finset.univ : Finset (Fin n)).powersetCard k := by
  ext S; simp [mem_rankLayer, Finset.mem_powersetCard, rk_finset]

/-- Cardinality of the rank-`k` layer of `Finset (Fin n)` is `n.choose k`. -/
theorem layerCard_finset (n k : ℕ) : layerCard (Finset (Fin n)) k = n.choose k := by
  rw [layerCard_def, rankLayer_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Atoms in `Finset (Fin n)` are precisely singletons `{i}`. -/
theorem isAtom_finset_iff {n : ℕ} {S : Finset (Fin n)} : IsAtom S ↔ ∃ i : Fin n, S = {i} :=
  Finset.isAtom_iff

/-- Explicit description of `atomsFinset (Finset (Fin n))` as the image of `Fin n` under
singleton insertion. -/
theorem atomsFinset_finset (n : ℕ) :
    atomsFinset (Finset (Fin n)) = Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))) := by
  ext S; simp [mem_atomsFinset, isAtom_finset_iff, eq_comm]

/-- Number of atoms below `S : Finset (Fin n)` equals `S.card`. -/
theorem atomCount_finset (n : ℕ) (S : Finset (Fin n)) : atomCount S = S.card := by
  classical
  have hfilt : @Finset.filter (Finset (Fin n)) (fun P ↦ IsAtom P ∧ P ≤ S)
      (Classical.decPred _) Finset.univ =
      S.image (fun i : Fin n ↦ ({i} : Finset (Fin n))) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, isAtom_finset_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hiS⟩; exact ⟨i, Finset.singleton_subset_iff.mp hiS, rfl⟩
    · rintro ⟨i, hiS, rfl⟩; exact ⟨⟨i, rfl⟩, Finset.singleton_subset_iff.mpr hiS⟩
  rw [atomCount_def, hfilt, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- Jacobi coefficient formula on the Boolean lattice `Finset (Fin n)`:
$\beta_k = \frac{1}{2}\sqrt{(k+1)(n-k)}$ for $0 \le k < n$. -/
theorem jacobiBeta_finset {n k : ℕ} (hk : k < n) :
    jacobiBeta (Finset (Fin n)) k =
      (1 / 2 : ℝ) * Real.sqrt (((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by
  classical
  have hk_rank : k < latticeRank (Finset (Fin n)) := (latticeRank_finset n).symm ▸ hk
  rw [jacobiBeta_eq_sum_covBy hk_rank, layerCard_finset, layerCard_finset]
  let S : Finset (Finset (Fin n) × Finset (Fin n)) :=
    @Finset.filter (Finset (Fin n) × Finset (Fin n))
      (fun xy ↦ rk xy.1 = k ∧ xy.1 ⋖ xy.2) (Classical.decPred _) Finset.univ
  have hsum_one : (∑ xy ∈ S, ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ))) = (S.card : ℝ) := by
    have hterm : ∀ xy ∈ S, ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ)) = 1 := by
      intro xy hxy
      have hxy' : rk xy.1 = k ∧ xy.1 ⋖ xy.2 := by simpa [S] using hxy
      have hrk2 : rk xy.2 = k + 1 := (rk_covBy hxy'.2).trans (congrArg (· + 1) hxy'.1)
      rw [atomCount_finset, atomCount_finset, ← rk_finset n xy.1, ← rk_finset n xy.2,
        hxy'.1, hrk2]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  let P : Finset ((_ : Finset (Fin n)) × Fin n) :=
    (rankLayer (Finset (Fin n)) k).sigma (fun A ↦ Aᶜ)
  have hcard_eq : P.card = S.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, insert p.2 p.1)) ?_ ?_ ?_
    · intro ⟨A, i⟩ hp
      simp only [P, Finset.mem_sigma, mem_rankLayer, Finset.mem_compl] at hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.1, Finset.covBy_insert hp.2⟩
    · intro ⟨A₁, i₁⟩ hp₁ ⟨A₂, i₂⟩ hp₂ heq
      simp only [P, Finset.mem_sigma, mem_rankLayer, Finset.mem_compl] at hp₁ hp₂
      have hA : A₁ = A₂ := (Prod.ext_iff.mp heq).1
      subst hA
      have hins : insert i₁ A₁ = insert i₂ A₁ := (Prod.ext_iff.mp heq).2
      have hi₁ : i₁ ∈ insert i₂ A₁ := hins ▸ Finset.mem_insert_self i₁ A₁
      rcases Finset.mem_insert.mp hi₁ with rfl | hmem
      · rfl
      · exact (hp₁.2 hmem).elim
    · intro ⟨A, B⟩ hAB
      have hAB' : rk A = k ∧ A ⋖ B := by simpa [S] using hAB
      obtain ⟨i, hiA, rfl⟩ := Finset.covBy_iff_exists_insert.mp hAB'.2
      exact ⟨⟨A, i⟩, by simp [P, mem_rankLayer, hAB'.1, hiA], rfl⟩
  have hcardP : P.card = n.choose k * (n - k) := by
    rw [Finset.card_sigma]
    have hconst : ∀ A ∈ rankLayer (Finset (Fin n)) k, Aᶜ.card = n - k := by
      intro A hA
      have hAk : A.card = k := by rw [← rk_finset n A]; exact mem_rankLayer.mp hA
      rw [Finset.card_compl, Fintype.card_fin, hAk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ← layerCard_def,
      layerCard_finset]
  have hsum_val : (∑ xy ∈ S, ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ))) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    rw [hsum_one, ← hcard_eq, hcardP, Nat.cast_mul]
  rw [hsum_val]
  have hchoose : ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have ha_pos : (0 : ℝ) < (n.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk.le)
  have hb_pos : (0 : ℝ) < (n.choose (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hden : 2 * Real.sqrt ((n.choose k : ℝ) * (n.choose (k + 1) : ℝ)) ≠ 0 := by positivity
  rw [one_div_mul_eq_div, div_eq_iff hden]
  have hsq : Real.sqrt (((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
      Real.sqrt ((n.choose k : ℝ) * (n.choose (k + 1) : ℝ)) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
        ((n.choose k : ℝ) * (n.choose (k + 1) : ℝ)) =
        ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) ^ 2 := by
      calc ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
            ((n.choose k : ℝ) * (n.choose (k + 1) : ℝ))
          = ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) *
            ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
        _ = ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) ^ 2 := by rw [hchoose]; ring
    rw [hmul, Real.sqrt_sq (by positivity)]
  linarith

/-- Above or at `n`, the Boolean Jacobi coefficient `jacobiBeta (Finset (Fin n)) k` vanishes. -/
theorem jacobiBeta_finset_ge {n k : ℕ} (hk : n ≤ k) :
    jacobiBeta (Finset (Fin n)) k = 0 :=
  jacobiBeta_eq_zero_of_ge (Finset (Fin n)) ((latticeRank_finset n).symm ▸ hk)

/-- Squared Boolean Jacobi coefficient: $\beta_k^2 = (k+1)(n-k)/4$ for $k < n$. -/
theorem jacobiBeta_finset_sq {n k : ℕ} (hk : k < n) :
    jacobiBeta (Finset (Fin n)) k ^ 2 = ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) / 4 := by
  rw [jacobiBeta_finset hk, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Palindromic symmetry of Boolean Jacobi coefficients: $\beta_{n-1-k} = \beta_k$. -/
theorem jacobiBeta_finset_symm {n k : ℕ} (hk : k < n) :
    jacobiBeta (Finset (Fin n)) (n - 1 - k) = jacobiBeta (Finset (Fin n)) k := by
  have hk' : n - 1 - k < n := by omega
  rw [jacobiBeta_finset hk', jacobiBeta_finset hk]
  have h1 : n - 1 - k + 1 = n - k := by omega
  have h2 : n - (n - 1 - k) = k + 1 := by omega
  rw [h1, h2, mul_comm ((n - k : ℕ) : ℝ)]

/-- Permutation of `Fin n` lifted to an order automorphism of `Finset (Fin n)`. -/
def finsetOrderIso (n : ℕ) (π : Equiv.Perm (Fin n)) : Finset (Fin n) ≃o Finset (Fin n) where
  toFun S := S.map π.toEmbedding
  invFun S := S.map π.symm.toEmbedding
  left_inv S := by ext x; simp
  right_inv S := by ext x; simp
  map_rel_iff' {S T} := by
    change S.map π.toEmbedding ⊆ T.map π.toEmbedding ↔ S ⊆ T
    exact Finset.map_subset_map

/-- Application formula for `finsetOrderIso`. -/
@[simp, grind =]
lemma finsetOrderIso_apply (n : ℕ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    finsetOrderIso n π S = S.map π.toEmbedding := rfl

/-- The symmetric group `Equiv.Perm (Fin n)` acts transitively on subsets of equal cardinality. -/
theorem exists_perm_finset_map_eq {n : ℕ} {S T : Finset (Fin n)} (h : S.card = T.card) :
    ∃ π : Equiv.Perm (Fin n), S.map π.toEmbedding = T := by
  have e₁ : {x : Fin n // x ∈ S} ≃ {y : Fin n // y ∈ T} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, h])
  have e₂ : {x : Fin n // x ∈ Sᶜ} ≃ {y : Fin n // y ∈ Tᶜ} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, h])
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ if hx : x ∈ S then (e₁ ⟨x, hx⟩).1
        else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y ↦ if hy : y ∈ T then (e₁.symm ⟨y, hy⟩).1
        else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ S
        · have hy : (e₁ ⟨x, hx⟩).1 ∈ T := (e₁ ⟨x, hx⟩).2
          simp [hx, hy]
        · have hy : (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ T :=
            Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
          simp [hx, hy]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ T
        · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ S := (e₁.symm ⟨y, hy⟩).2
          simp [hy, hx]
        · have hx : (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ S :=
            Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          simp [hy, hx] }
  refine ⟨π, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (if hx' : x ∈ S then (e₁ ⟨x, hx'⟩).1
      else (e₂ ⟨x, Finset.mem_compl.mpr hx'⟩).1) ∈ T
    simp only [hx, ↓reduceDIte]
    exact (e₁ ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    change (if hx' : (e₁.symm ⟨y, hy⟩).1 ∈ S then (e₁ ⟨_, hx'⟩).1 else _) = y
    simp only [(e₁.symm ⟨y, hy⟩).2, ↓reduceDIte]
    exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)

/-- The radial subspace of `Finset (Fin n)` is invariant under `hamiltonian (Finset (Fin n))`. -/
theorem radialSubspace_invariant_finset (n : ℕ) :
    ∀ v ∈ radialSubspace (Finset (Fin n)),
      hamiltonian (Finset (Fin n)) v ∈ radialSubspace (Finset (Fin n)) := by
  refine radialSubspace_invariant_of_rank_transitive fun S T hrk ↦ ?_
  rw [rk_finset, rk_finset] at hrk
  obtain ⟨π, hπ⟩ := exists_perm_finset_map_eq hrk
  exact ⟨finsetOrderIso n π, hπ⟩

end BooleanCombinatorics

/-! ### 2. Small Boolean Examples and Continuant Resolvent -/

section ExamplesAndContinuants

/-- On $\mathrm{B}_1$, $\beta_0 = 1/2$. -/
theorem jacobiBeta_finset_one_zero : jacobiBeta (Finset (Fin 1)) 0 = 1 / 2 := by
  rw [jacobiBeta_finset (by omega : 0 < 1)]
  norm_num

/-- Explicit $2 \times 2$ Jacobi matrix `jacobiMatrixOf 1 (jacobiBeta (Finset (Fin 1)))`. -/
theorem jacobiMatrixOf_finset_one :
    jacobiMatrixOf 1 (jacobiBeta (Finset (Fin 1))) =
      Matrix.of (fun i j : Fin 2 ↦
        if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 / 2 : ℝ) else 0) := by
  ext i j
  rw [jacobiMatrixOf_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [jacobiBeta_finset_one_zero]

/-- Explicit entry formula for `latticeJacobiMatrix (Finset (Fin 1))`. -/
theorem latticeJacobiMatrix_finset_one_apply
    (i j : Fin (latticeRank (Finset (Fin 1)) + 1)) :
    latticeJacobiMatrix (Finset (Fin 1)) i j =
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 / 2 : ℝ) else 0 := by
  have hi : i.val < 2 := lt_of_lt_of_eq i.isLt (congrArg (· + 1) (latticeRank_finset 1))
  have hj : j.val < 2 := lt_of_lt_of_eq j.isLt (congrArg (· + 1) (latticeRank_finset 1))
  change jacobiMatrixOf (latticeRank (Finset (Fin 1))) (jacobiBeta (Finset (Fin 1))) i j = _
  rw [jacobiMatrixOf_apply]
  interval_cases h1 : i.val <;> interval_cases h2 : j.val <;> simp [jacobiBeta_finset_one_zero]

/-- Determinant evaluation $\det(I - t J_{\mathrm{B}_1}) = 1 - \frac{1}{4} t^2$. -/
theorem jacobiDetEval_finset_one (t : ℝ) :
    jacobiDetEval (jacobiBeta (Finset (Fin 1))) 1 t = 1 - (1 / 4 : ℝ) * t ^ 2 := by
  have h := jacobiDetEval_succ (jacobiBeta (Finset (Fin 1))) 0 t
  simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one,
    mul_one, jacobiBeta_finset_one_zero] at h
  rw [h]; ring

/-- Determinant polynomial $\det(I - X J_{\mathrm{B}_1}) = 1 - \frac{1}{4} X^2$. -/
theorem jacobiDetPoly_finset_one :
    jacobiDetPoly (jacobiBeta (Finset (Fin 1))) 1 =
      1 - Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 2 := by
  refine Polynomial.funext fun t ↦ ?_
  rw [jacobiDetPoly_eval, jacobiDetEval_finset_one]; simp

/-- On $\mathrm{B}_2$, $\beta_0 = \sqrt{2}/2$. -/
theorem jacobiBeta_finset_two_zero :
    jacobiBeta (Finset (Fin 2)) 0 = Real.sqrt 2 / 2 := by
  rw [jacobiBeta_finset (by omega : 0 < 2)]
  norm_num; ring

/-- On $\mathrm{B}_2$, $\beta_1 = \sqrt{2}/2$. -/
theorem jacobiBeta_finset_two_one :
    jacobiBeta (Finset (Fin 2)) 1 = Real.sqrt 2 / 2 := by
  rw [jacobiBeta_finset (by omega : 1 < 2)]
  norm_num; ring

/-- Determinant evaluation $\det(I - t J_{\mathrm{B}_2}) = 1 - t^2$. -/
theorem jacobiDetEval_finset_two (t : ℝ) :
    jacobiDetEval (jacobiBeta (Finset (Fin 2))) 2 t = 1 - t ^ 2 := by
  have h1 := jacobiDetEval_succ (jacobiBeta (Finset (Fin 2))) 0 t
  have h2 := jacobiDetEval_succ (jacobiBeta (Finset (Fin 2))) 1 t
  have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one,
    mul_one, jacobiBeta_finset_two_zero, hsq] at h1
  simp only [Nat.cast_one, show (1 : ℤ) + 1 = 2 by rfl, sub_self, jacobiDetEval_zero,
    mul_one, jacobiBeta_finset_two_one, hsq] at h2
  rw [h2, h1]; ring

/-- Determinant polynomial $\det(I - X J_{\mathrm{B}_2}) = 1 - X^2$. -/
theorem jacobiDetPoly_finset_two :
    jacobiDetPoly (jacobiBeta (Finset (Fin 2))) 2 = 1 - Polynomial.X ^ 2 := by
  refine Polynomial.funext fun t ↦ ?_
  rw [jacobiDetPoly_eval, jacobiDetEval_finset_two]; simp

/-- On $\mathrm{B}_3$, $\beta_0 = \sqrt{3}/2$. -/
theorem jacobiBeta_finset_three_zero :
    jacobiBeta (Finset (Fin 3)) 0 = Real.sqrt 3 / 2 := by
  rw [jacobiBeta_finset (by omega : 0 < 3)]
  norm_num; ring

/-- On $\mathrm{B}_3$, $\beta_1 = 1$. -/
theorem jacobiBeta_finset_three_one :
    jacobiBeta (Finset (Fin 3)) 1 = 1 := by
  rw [jacobiBeta_finset (by omega : 1 < 3)]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- On $\mathrm{B}_3$, $\beta_2 = \sqrt{3}/2$. -/
theorem jacobiBeta_finset_three_two :
    jacobiBeta (Finset (Fin 3)) 2 = Real.sqrt 3 / 2 := by
  rw [jacobiBeta_finset (by omega : 2 < 3)]
  norm_num; ring

/-- Determinant evaluation $\det(I - t J_{\mathrm{B}_3}) = 1 - \frac{5}{2}t^2 +
\frac{9}{16}t^4$. -/
theorem jacobiDetEval_finset_three (t : ℝ) :
    jacobiDetEval (jacobiBeta (Finset (Fin 3))) 3 t =
      1 - (5 / 2 : ℝ) * t ^ 2 + (9 / 16 : ℝ) * t ^ 4 := by
  have h1 := jacobiDetEval_succ (jacobiBeta (Finset (Fin 3))) 0 t
  have h2 := jacobiDetEval_succ (jacobiBeta (Finset (Fin 3))) 1 t
  have h3 := jacobiDetEval_succ (jacobiBeta (Finset (Fin 3))) 2 t
  have hsq : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one,
    mul_one, jacobiBeta_finset_three_zero, hsq] at h1
  simp only [Nat.cast_one, show (1 : ℤ) + 1 = 2 by rfl, sub_self, jacobiDetEval_zero,
    mul_one, jacobiBeta_finset_three_one, one_pow] at h2
  simp only [Nat.cast_ofNat, show (2 : ℤ) + 1 = 3 by rfl, show (2 : ℤ) - 1 = 1 by rfl,
    jacobiBeta_finset_three_two, hsq] at h3
  rw [h3, h2, h1]; ring

/-- Determinant polynomial $\det(I - X J_{\mathrm{B}_3}) = 1 - \frac{5}{2}X^2 +
\frac{9}{16}X^4$. -/
theorem jacobiDetPoly_finset_three :
    jacobiDetPoly (jacobiBeta (Finset (Fin 3))) 3 =
      1 - Polynomial.C (5 / 2 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (9 / 16 : ℝ) * Polynomial.X ^ 4 := by
  refine Polynomial.funext fun t ↦ ?_
  rw [jacobiDetPoly_eval, jacobiDetEval_finset_three]; simp

/-- Boolean continuant determinant polynomial recurrence:
$D^{(n)}_{k+1} = D^{(n)}_k - \frac{(k+1)(n-k)}{4} X^2 D^{(n)}_{k-1}$. -/
theorem jacobiDetPoly_finset_succ {n k : ℕ} (hk : k < n) :
    jacobiDetPoly (jacobiBeta (Finset (Fin n))) (k + 1) =
      jacobiDetPoly (jacobiBeta (Finset (Fin n))) k -
        Polynomial.C (((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) / 4) * Polynomial.X ^ 2 *
          jacobiDetPoly (jacobiBeta (Finset (Fin n))) ((k : ℤ) - 1) := by
  rw [jacobiDetPoly_succ, jacobiBeta_finset_sq hk]

/-- Boolean continuant determinant recurrence in $\mathbb{R}$:
$D^{(n)}_{k+1}(t) = D^{(n)}_k(t) - \frac{(k+1)(n-k)}{4} t^2 D^{(n)}_{k-1}(t)$. -/
theorem jacobiDetEval_finset_succ {n k : ℕ} (hk : k < n) (t : ℝ) :
    jacobiDetEval (jacobiBeta (Finset (Fin n))) (k + 1) t =
      jacobiDetEval (jacobiBeta (Finset (Fin n))) k t -
        (((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) / 4) * t ^ 2 *
          jacobiDetEval (jacobiBeta (Finset (Fin n))) ((k : ℤ) - 1) t := by
  rw [jacobiDetEval_succ, jacobiBeta_finset_sq hk]

private lemma jacobiMatrixOf_inv_zero_zero_congr {r₁ r₂ : ℕ} (h : r₁ = r₂) (β : ℕ → ℝ)
    (t : ℝ) :
    (1 - t • jacobiMatrixOf r₁ β)⁻¹ 0 0 = (1 - t • jacobiMatrixOf r₂ β)⁻¹ 0 0 := by
  subst h; rfl

/-- Exact leading-minor $(0,0)$-resolvent on $\mathrm{B}_n$:
$((I - t J_{\mathrm{B}_n})^{-1})_{0,0} = D^{(n)}_{n-1}(t) / D^{(n)}_n(t)$, deduced from
palindromic symmetry $\beta_{n-1-k} = \beta_k$. -/
theorem boolean_resolvent_eq_leading_div_det (n : ℕ) (t : ℝ)
    (hdet : jacobiDetEval (jacobiBeta (Finset (Fin n))) n t ≠ 0) :
    (1 - t • latticeJacobiMatrix (Finset (Fin n)))⁻¹ 0 0 =
      jacobiDetEval (jacobiBeta (Finset (Fin n))) ((n : ℤ) - 1) t /
        jacobiDetEval (jacobiBeta (Finset (Fin n))) n t := by
  change (1 - t • jacobiMatrixOf (latticeRank (Finset (Fin n)))
    (jacobiBeta (Finset (Fin n))))⁻¹ 0 0 = _
  rw [jacobiMatrixOf_inv_zero_zero_congr (latticeRank_finset n) (jacobiBeta (Finset (Fin n))) t]
  exact jacobiResolvent_zero_eq_leading_div_det_of_symm n (jacobiBeta (Finset (Fin n))) t hdet
    fun k hk ↦ jacobiBeta_finset_symm hk

/-- Operator-theoretic equality between the Jacobi $(0,0)$-resolvent and the radial-compression
vacuum resolvent on $\mathrm{B}_n$. -/
theorem boolean_resolvent_eq_radialCompression (n : ℕ) (t : ℝ)
    (hdet : jacobiDetEval (jacobiBeta (Finset (Fin n))) n t ≠ 0) :
    (1 - t • latticeJacobiMatrix (Finset (Fin n)))⁻¹ 0 0 =
      inner ℝ (radialVec (Finset (Fin n)) 0)
        (Ring.inverse ((1 : EuclideanSpace ℝ (Finset (Fin n)) →ₗ[ℝ]
            EuclideanSpace ℝ (Finset (Fin n))) - t • radialCompression (Finset (Fin n)))
          (radialVec (Finset (Fin n)) 0)) := by
  have hdet' : jacobiDetEval (jacobiBeta (Finset (Fin n)))
      (latticeRank (Finset (Fin n))) t ≠ 0 := by
    simpa [latticeRank_finset] using hdet
  exact (inner_radialVec_zero_inverse_radialCompression (Finset (Fin n)) t hdet').symm

end ExamplesAndContinuants

/-! ### 3. Hypercube Adjacency, Walsh–Hadamard Eigenbasis, and Spectral-Sum Resolvent -/

section SpectralSum

private lemma symmDiff_singleton_of_mem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    symmDiff S {i} = S.erase i := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (⟨hx, hxi⟩ | ⟨rfl, hx⟩)
    · exact ⟨hxi, hx⟩
    · exact (hx hi).elim
  · rintro ⟨hxi, hx⟩; left; exact ⟨hx, hxi⟩

private lemma symmDiff_singleton_of_notMem {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) : symmDiff S {i} = {i} ⊔ S := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro (⟨hx, _⟩ | ⟨rfl, _⟩)
    · right; exact hx
    · left; rfl
  · rintro (rfl | hx)
    · right; exact ⟨rfl, hi⟩
    · left; exact ⟨hx, fun h ↦ hi (h ▸ hx)⟩

/-- Bit-flip hypercube adjacency action of `hamiltonian (Finset (Fin n))` on standard basis
vectors: $H e_S = \frac{1}{2} \sum_{i=1}^n e_{S \triangle \{i\}}$. -/
theorem hamiltonian_finset_basisVec (n : ℕ) (S : Finset (Fin n)) :
    hamiltonian (Finset (Fin n)) (basisVec S) =
      (1 / 2 : ℝ) • ∑ i : Fin n, basisVec (symmDiff S {i}) := by
  classical
  have hatom : ∀ i : Fin n,
      atomHamiltonian ({i} : Finset (Fin n)) (basisVec S) =
        (1 / 2 : ℝ) • basisVec (symmDiff S {i}) := by
    intro i
    rw [atomHamiltonian_def, LinearMap.smul_apply, LinearMap.add_apply]
    congr 1
    by_cases hi : i ∈ S
    · have hinf : ({i} : Finset (Fin n)) ⊓ S ≠ ⊥ := by
        intro h
        have hmem : i ∈ ({i} : Finset (Fin n)) ∩ S := Finset.mem_inter.mpr ⟨by simp, hi⟩
        change ({i} : Finset (Fin n)) ∩ S = ∅ at h
        rw [h] at hmem; exact Finset.notMem_empty i hmem
      have hcre : creationOp ({i} : Finset (Fin n)) (basisVec S) = 0 := by
        rw [creationOp_basisVec]
        split_ifs with h
        · exact (hinf h).elim
        · rfl
      have hfilt : @Finset.filter (Finset (Fin n))
          (fun T ↦ T ⊔ {i} = S ∧ {i} ⊓ T = ⊥) (Classical.decPred _) Finset.univ =
          {S.erase i} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.bot_eq_empty]
        constructor
        · rintro ⟨rfl, hinter⟩
          have hiT : i ∉ T := fun h ↦
            Finset.notMem_empty i (hinter ▸ Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, h⟩)
          ext x
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
          exact ⟨fun hx ↦ ⟨fun h ↦ hiT (h ▸ hx), Or.inl hx⟩,
            fun ⟨hx1, hx2⟩ ↦ hx2.resolve_right hx1⟩
        · rintro rfl
          refine ⟨?_, ?_⟩
          · ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
            refine ⟨?_, fun hx ↦ if h : x = i then Or.inr h else Or.inl ⟨h, hx⟩⟩
            rintro (⟨_, hx⟩ | rfl)
            · exact hx
            · exact hi
          · ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_erase,
              Finset.notMem_empty, iff_false, not_and]
            rintro rfl h _; exact h rfl
      rw [hcre, zero_add, adjoint_creationOp_basisVec, hfilt, Finset.sum_singleton,
        symmDiff_singleton_of_mem hi]
    · have hinf : ({i} : Finset (Fin n)) ⊓ S = ⊥ := by
        change ({i} : Finset (Fin n)) ∩ S = ∅
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl; exact hi
      have hcre : creationOp ({i} : Finset (Fin n)) (basisVec S) =
          basisVec (symmDiff S {i}) := by
        simp only [creationOp_basisVec, hinf, ↓reduceIte, symmDiff_singleton_of_notMem hi]
      have hfilt : @Finset.filter (Finset (Fin n))
          (fun T ↦ T ⊔ {i} = S ∧ {i} ⊓ T = ⊥) (Classical.decPred _) Finset.univ = ∅ := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hsup _; apply hi; rw [← hsup]; exact Finset.mem_union_right T (by simp)
      rw [hcre, adjoint_creationOp_basisVec, hfilt, Finset.sum_empty, add_zero]
  rw [hamiltonian_def, LinearMap.sum_apply, atomsFinset_finset,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  simp_rw [hatom, ← Finset.smul_sum]

/-- Normalized Walsh–Hadamard character vector $\chi_T = 2^{-n/2} \sum_{S} (-1)^{|S \cap T|} e_S$
on `EuclideanSpace ℝ (Finset (Fin n))`. -/
noncomputable def walshVec (n : ℕ) (T : Finset (Fin n)) :
    EuclideanSpace ℝ (Finset (Fin n)) :=
  ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) •
    ∑ S : Finset (Fin n), ((-1 : ℝ) ^ (S ∩ T).card) • basisVec S

/-- Definitional formula for `walshVec`. -/
lemma walshVec_def (n : ℕ) (T : Finset (Fin n)) :
    walshVec n T = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) •
      ∑ S : Finset (Fin n), ((-1 : ℝ) ^ (S ∩ T).card) • basisVec S := rfl

private lemma neg_one_pow_card_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((-1 : ℝ) ^ (symmDiff A B).card) = ((-1 : ℝ) ^ A.card) * ((-1 : ℝ) ^ B.card) := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  have h3 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h4 : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
  have hcard : A.card + B.card = (symmDiff A B).card + 2 * (A ∩ B).card := by omega
  rw [← pow_add, hcard, pow_add, pow_mul]
  norm_num

private lemma inter_symmDiff_right {α : Type*} [DecidableEq α] (S T₁ T₂ : Finset α) :
    S ∩ symmDiff T₁ T₂ = symmDiff (S ∩ T₁) (S ∩ T₂) := by
  ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto

private lemma symmDiff_inter_right {α : Type*} [DecidableEq α] (S₁ S₂ T : Finset α) :
    symmDiff S₁ S₂ ∩ T = symmDiff (S₁ ∩ T) (S₂ ∩ T) := by
  ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto

private lemma symmDiff_singleton_invol {α : Type*} [DecidableEq α] (S : Finset α) (a : α) :
    symmDiff (symmDiff S {a}) {a} = S := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto

private lemma sum_neg_one_pow_inter_card (n : ℕ) (T : Finset (Fin n)) :
    (∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card) =
      if T = ∅ then (2 : ℝ) ^ n else 0 := by
  by_cases hT : T = ∅
  · subst hT
    simp only [Finset.inter_empty, Finset.card_empty, pow_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
    push_cast; rfl
  · simp only [hT, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    let e : Finset (Fin n) ≃ Finset (Fin n) :=
      { toFun := fun S ↦ symmDiff S {i₀}
        invFun := fun S ↦ symmDiff S {i₀}
        left_inv := fun S ↦ symmDiff_singleton_invol S i₀
        right_inv := fun S ↦ symmDiff_singleton_invol S i₀ }
    have hflip : ∀ S : Finset (Fin n),
        (-1 : ℝ) ^ ((symmDiff S {i₀}) ∩ T).card = - ((-1 : ℝ) ^ (S ∩ T).card) := by
      intro S
      rw [symmDiff_inter_right, neg_one_pow_card_symmDiff]
      have hinter : ({i₀} : Finset (Fin n)) ∩ T = {i₀} := Finset.singleton_inter_of_mem hi₀
      rw [hinter, Finset.card_singleton, pow_one, mul_neg_one]
    have hsum : (∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card) =
        ∑ S : Finset (Fin n), - ((-1 : ℝ) ^ (S ∩ T).card) := by
      calc (∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card)
          = ∑ S : Finset (Fin n), (-1 : ℝ) ^ (e S ∩ T).card :=
            (Equiv.sum_comp e (fun S ↦ (-1 : ℝ) ^ (S ∩ T).card)).symm
        _ = ∑ S : Finset (Fin n), - ((-1 : ℝ) ^ (S ∩ T).card) :=
            Finset.sum_congr rfl fun S _ ↦ hflip S
    rw [Finset.sum_neg_distrib] at hsum
    linarith

/-- Inner product of two Walsh–Hadamard vectors: $\langle \chi_{T_1}, \chi_{T_2} \rangle =
\delta_{T_1, T_2}$. -/
theorem inner_walshVec (n : ℕ) (T₁ T₂ : Finset (Fin n)) :
    inner ℝ (walshVec n T₁) (walshVec n T₂) = if T₁ = T₂ then 1 else 0 := by
  classical
  rw [walshVec_def, walshVec_def, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, sum_inner]
  have hterm : ∀ S : Finset (Fin n),
      inner ℝ (((-1 : ℝ) ^ (S ∩ T₁).card) • basisVec S)
        (∑ U : Finset (Fin n), ((-1 : ℝ) ^ (U ∩ T₂).card) • basisVec U) =
      (-1 : ℝ) ^ (S ∩ symmDiff T₁ T₂).card := by
    intro S
    rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sum, Finset.sum_eq_single S]
    · rw [inner_smul_right, inner_basisVec, ite_eq_left rfl, mul_one,
        inter_symmDiff_right, neg_one_pow_card_symmDiff]
    · intro U _ hUS
      rw [inner_smul_right, inner_basisVec, ite_eq_right hUS.symm, mul_zero]
    · simp
  simp_rw [hterm, sum_neg_one_pow_inter_card, Finset.symmDiff_eq_empty]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  by_cases hT : T₁ = T₂
  · subst hT; simp only [↓reduceIte]
    have hs : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hs]
    exact (Real.sq_sqrt hpos.le).symm
  · simp [hT]

/-- The Walsh–Hadamard characters `{walshVec n T}` form an orthonormal family. -/
theorem orthonormal_walshVec (n : ℕ) : Orthonormal ℝ (walshVec n) :=
  orthonormal_iff_ite.mpr (inner_walshVec n)

/-- Inner product of a Walsh–Hadamard character with a lattice basis vector. -/
theorem inner_walshVec_basisVec (n : ℕ) (T S : Finset (Fin n)) :
    inner ℝ (walshVec n T) (basisVec S) =
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (-1 : ℝ) ^ (S ∩ T).card := by
  classical
  rw [walshVec_def, inner_smul_left, starRingEnd_apply, star_trivial, sum_inner,
    Finset.sum_eq_single S]
  · rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_basisVec, ite_eq_left rfl, mul_one]
  · intro U _ hUS
    rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_basisVec, ite_eq_right hUS,
      mul_zero]
  · simp

/-- Inner product of every Walsh–Hadamard character with the vacuum vector $e_\bot$ equals
$2^{-n/2}$. -/
theorem inner_walshVec_bot (n : ℕ) (T : Finset (Fin n)) :
    inner ℝ (walshVec n T) (basisVec (⊥ : Finset (Fin n))) = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
  rw [inner_walshVec_basisVec, Finset.bot_eq_empty, Finset.empty_inter, Finset.card_empty,
    pow_zero, mul_one]

private lemma basisVec_eq_walshSum (n : ℕ) (S : Finset (Fin n)) :
    basisVec S = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) •
      ∑ T : Finset (Fin n), ((-1 : ℝ) ^ (S ∩ T).card) • walshVec n T := by
  classical
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [← sum_inner_basisVec u]
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  rw [inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial, inner_smul_right,
    inner_sum]
  congr 1
  have hterm : ∀ T : Finset (Fin n),
      inner ℝ (basisVec S') (((-1 : ℝ) ^ (S ∩ T).card) • walshVec n T) =
        (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (-1 : ℝ) ^ (T ∩ symmDiff S S').card := by
    intro T
    rw [inner_smul_right, real_inner_comm, inner_walshVec_basisVec]
    rw [mul_left_comm, Finset.inter_comm S T, Finset.inter_comm S' T,
      inter_symmDiff_right, neg_one_pow_card_symmDiff]
  simp_rw [hterm, ← Finset.mul_sum, sum_neg_one_pow_inter_card, Finset.symmDiff_eq_empty]
  rw [inner_basisVec]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  by_cases hS : S' = S
  · subst hS; simp only [↓reduceIte]
    have hs : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hs]; exact Real.sq_sqrt hpos.le
  · have hne : S ≠ S' := fun h ↦ hS h.symm
    simp [hS, hne]

/-- Orthonormal Walsh–Hadamard basis of `EuclideanSpace ℝ (Finset (Fin n))`. -/
noncomputable def walshBasis (n : ℕ) :
    OrthonormalBasis (Finset (Fin n)) ℝ (EuclideanSpace ℝ (Finset (Fin n))) :=
  OrthonormalBasis.mk (orthonormal_walshVec n) <| by
    intro v _
    rw [← sum_inner_basisVec v]
    refine Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ ?_
    rw [basisVec_eq_walshSum n S]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩))

/-- Coercion of `walshBasis n` agrees with `walshVec n`. -/
@[simp]
lemma coe_walshBasis (n : ℕ) : ⇑(walshBasis n) = walshVec n :=
  OrthonormalBasis.coe_mk _ _

/-- Eigenvalue equation for the Boolean lattice Hamiltonian on Walsh–Hadamard vectors:
$H \chi_T = \left(\frac{n}{2} - |T|\right) \chi_T$. -/
theorem hamiltonian_finset_walshVec (n : ℕ) (T : Finset (Fin n)) :
    hamiltonian (Finset (Fin n)) (walshVec n T) =
      ((n : ℝ) / 2 - (T.card : ℝ)) • walshVec n T := by
  rw [walshVec_def, map_smul, map_sum]
  have h1 : (∑ S : Finset (Fin n),
      hamiltonian (Finset (Fin n)) (((-1 : ℝ) ^ (S ∩ T).card) • basisVec S)) =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ S : Finset (Fin n),
        ((-1 : ℝ) ^ (S ∩ T).card) • basisVec (symmDiff S {i}) := by
    simp_rw [map_smul, hamiltonian_finset_basisVec, smul_smul, mul_comm _ (1 / 2 : ℝ),
      ← smul_smul, ← Finset.smul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
  have h2 : ∀ i : Fin n,
      (∑ S : Finset (Fin n), ((-1 : ℝ) ^ (S ∩ T).card) • basisVec (symmDiff S {i})) =
        (if i ∈ T then (-1 : ℝ) else 1) •
          ∑ S : Finset (Fin n), ((-1 : ℝ) ^ (S ∩ T).card) • basisVec S := by
    intro i
    let e : Finset (Fin n) ≃ Finset (Fin n) :=
      { toFun := fun S ↦ symmDiff S {i}
        invFun := fun S ↦ symmDiff S {i}
        left_inv := fun S ↦ symmDiff_singleton_invol S i
        right_inv := fun S ↦ symmDiff_singleton_invol S i }
    have hcomp : (∑ S : Finset (Fin n), ((-1 : ℝ) ^ (S ∩ T).card) • basisVec (symmDiff S {i})) =
        ∑ S : Finset (Fin n), ((-1 : ℝ) ^ ((symmDiff S {i}) ∩ T).card) • basisVec S := by
      have heq : (fun S : Finset (Fin n) ↦
            ((-1 : ℝ) ^ (S ∩ T).card) • basisVec (symmDiff S {i})) =
          fun S ↦ ((-1 : ℝ) ^ ((symmDiff (e S) {i}) ∩ T).card) • basisVec (e S) := by
        funext S; simp [e]
      rw [heq]
      exact Equiv.sum_comp e (fun S ↦ ((-1 : ℝ) ^ ((symmDiff S {i}) ∩ T).card) • basisVec S)
    rw [hcomp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [symmDiff_inter_right, neg_one_pow_card_symmDiff, smul_smul]
    congr 1
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi, Finset.singleton_inter_of_mem hi, Finset.card_singleton, pow_one,
        mul_comm]
    · have hinter : ({i} : Finset (Fin n)) ∩ T = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hi)
      rw [ite_eq_right hi, hinter, Finset.card_empty, pow_zero, mul_one, one_mul]
  simp_rw [h2] at h1
  have hsum_coeff : (∑ i : Fin n, (if i ∈ T then (-1 : ℝ) else 1)) =
      (n : ℝ) - 2 * (T.card : ℝ) := by
    have hsplit : (∑ i : Fin n, (if i ∈ T then (-1 : ℝ) else 1)) =
        (∑ i ∈ T, (-1 : ℝ)) + ∑ i ∈ Tᶜ, (1 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· ∈ T)]
      congr 1
      · have hflt : Finset.univ.filter (· ∈ T) = T := Finset.filter_univ_mem T
        rw [hflt]; exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
      · have hflt : Finset.univ.filter (fun x ↦ x ∉ T) = Tᶜ := by ext x; simp
        rw [hflt]; exact Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_compl.mp hi)
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using Finset.card_le_univ T)]
    ring
  rw [h1, ← Finset.sum_smul, hsum_coeff, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Powers of `hamiltonian (Finset (Fin n))` act diagonally on Walsh–Hadamard vectors. -/
theorem hamiltonian_finset_pow_walshVec (n k : ℕ) (T : Finset (Fin n)) :
    (hamiltonian (Finset (Fin n)) ^ k) (walshVec n T) =
      ((n : ℝ) / 2 - (T.card : ℝ)) ^ k • walshVec n T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change hamiltonian (Finset (Fin n)) ((hamiltonian (Finset (Fin n)) ^ k) (walshVec n T)) = _
    rw [ih, map_smul, hamiltonian_finset_walshVec, smul_smul, pow_succ]

/-- Explicit binomial-moment formula for vacuum power moments on the Boolean lattice
$\mathrm{B}_n$:
$\langle e_\bot, H^k e_\bot \rangle = \sum_{j=0}^n 2^{-n}\binom{n}{j}(n/2 - j)^k$. -/
theorem boolean_vacuum_pow_moment (n k : ℕ) :
    inner ℝ (basisVec (⊥ : Finset (Fin n)))
        ((hamiltonian (Finset (Fin n)) ^ k) (basisVec (⊥ : Finset (Fin n)))) =
      ∑ j ∈ Finset.range (n + 1),
        (2 : ℝ) ^ (-(n : ℤ)) * (n.choose j : ℝ) * ((n : ℝ) / 2 - (j : ℝ)) ^ k := by
  have hrepr : basisVec (⊥ : Finset (Fin n)) =
      ∑ T : Finset (Fin n), ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) • walshVec n T := by
    nth_rw 1 [← (walshBasis n).sum_repr' (basisVec ⊥)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [coe_walshBasis, inner_walshVec_bot]
  have hstep1 : inner ℝ (basisVec (⊥ : Finset (Fin n)))
        ((hamiltonian (Finset (Fin n)) ^ k) (basisVec (⊥ : Finset (Fin n)))) =
      ∑ T₁ : Finset (Fin n), ∑ T₂ : Finset (Fin n),
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
          ((n : ℝ) / 2 - (T₂.card : ℝ)) ^ k) *
          inner ℝ (walshVec n T₁) (walshVec n T₂) := by
    nth_rw 1 [hrepr]; rw [hrepr, map_sum]
    simp_rw [map_smul, hamiltonian_finset_pow_walshVec]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_smul_right, starRingEnd_apply, star_trivial]
    ring
  have hstep2 : (∑ T₁ : Finset (Fin n), ∑ T₂ : Finset (Fin n),
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
          ((n : ℝ) / 2 - (T₂.card : ℝ)) ^ k) *
          inner ℝ (walshVec n T₁) (walshVec n T₂)) =
      ∑ T : Finset (Fin n),
        (2 : ℝ) ^ (-(n : ℤ)) * ((n : ℝ) / 2 - (T.card : ℝ)) ^ k := by
    refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
    rw [Finset.sum_eq_single T₁]
    · rw [inner_walshVec, ite_eq_left rfl, mul_one]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hsq : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ =
          (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← mul_inv, Real.mul_self_sqrt hpos.le]
      rw [hsq]
    · intro T₂ _ hne; rw [inner_walshVec, ite_eq_right hne.symm, mul_zero]
    · simp
  rw [hstep1, hstep2]
  have hpow := Finset.sum_powerset_apply_card
    (fun j ↦ (2 : ℝ) ^ (-(n : ℤ)) * ((n : ℝ) / 2 - (j : ℝ)) ^ k)
    (x := (Finset.univ : Finset (Fin n)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul]; ring

/-- Equivalent $(0,0)$-power moment formula for the Krawtchouk Jacobi matrix
`latticeJacobiMatrix (Finset (Fin n))`. -/
theorem boolean_jacobi_pow_moment (n k : ℕ) :
    inner ℝ (EuclideanSpace.single (0 : Fin (latticeRank (Finset (Fin n)) + 1)) 1)
        (((Matrix.toEuclideanLin (latticeJacobiMatrix (Finset (Fin n)))) ^ k)
          (EuclideanSpace.single (0 : Fin (latticeRank (Finset (Fin n)) + 1)) 1)) =
      ∑ j ∈ Finset.range (n + 1),
        (2 : ℝ) ^ (-(n : ℤ)) * (n.choose j : ℝ) * ((n : ℝ) / 2 - (j : ℝ)) ^ k := by
  rw [← vacuum_pow_moment_eq_jacobi_of_invariant (radialSubspace_invariant_finset n) k]
  exact boolean_vacuum_pow_moment n k

/-- Unnormalized radial Walsh eigenvector $w_j = \sum_{|T| = j} \chi_T$ of weight $j$. -/
noncomputable def walshRadialVec (n j : ℕ) : EuclideanSpace ℝ (Finset (Fin n)) :=
  ∑ T ∈ rankLayer (Finset (Fin n)) j, walshVec n T

/-- Definitional formula for `walshRadialVec`. -/
lemma walshRadialVec_def (n j : ℕ) :
    walshRadialVec n j = ∑ T ∈ rankLayer (Finset (Fin n)) j, walshVec n T := rfl

private lemma mem_radialSubspace_finset_of_rank_constant (n : ℕ)
    {w : EuclideanSpace ℝ (Finset (Fin n))}
    (hconst : ∀ S₁ S₂ : Finset (Fin n),
      S₁.card = S₂.card → inner ℝ (basisVec S₁) w = inner ℝ (basisVec S₂) w) :
    w ∈ radialSubspace (Finset (Fin n)) := by
  classical
  have hw_decomp : w = ∑ j : Fin (latticeRank (Finset (Fin n)) + 1),
      ∑ S ∈ rankLayer (Finset (Fin n)) j.val, inner ℝ (basisVec S) w • basisVec S := by
    nth_rw 1 [← sum_inner_basisVec w]
    have hpart : (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.univ : Finset (Fin (latticeRank (Finset (Fin n)) + 1))).biUnion
          (fun j ↦ rankLayer (Finset (Fin n)) j.val) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, mem_rankLayer, true_and, true_iff]
      exact ⟨⟨rk S, Nat.lt_succ_of_le (rk_le_latticeRank S)⟩, rfl⟩
    conv_lhs => rw [hpart]
    exact Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun S hSi hSj ↦
      hij (Fin.ext ((mem_rankLayer.mp hSi).symm.trans (mem_rankLayer.mp hSj)))
  rw [hw_decomp]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hne : (rankLayer (Finset (Fin n)) j.val).Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne
    have hcongr : (∑ S ∈ rankLayer (Finset (Fin n)) j.val, inner ℝ (basisVec S) w • basisVec S) =
        inner ℝ (basisVec S₀) w • ∑ S ∈ rankLayer (Finset (Fin n)) j.val, basisVec S := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [hconst S S₀ (by rw [← rk_finset n S, ← rk_finset n S₀, mem_rankLayer.mp hS,
        mem_rankLayer.mp hS₀])]
    have hpos : (0 : ℝ) < layerCard (Finset (Fin n)) j.val :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨S₀, hS₀⟩)
    have hsqrt : Real.sqrt (layerCard (Finset (Fin n)) j.val) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    rw [hcongr, show inner ℝ (basisVec S₀) w •
          ∑ S ∈ rankLayer (Finset (Fin n)) j.val, basisVec S =
        (inner ℝ (basisVec S₀) w * Real.sqrt (layerCard (Finset (Fin n)) j.val)) •
          radialVec (Finset (Fin n)) j.val by
      rw [radialVec_def, smul_smul]; congr 1; field_simp [hsqrt]]
    exact Submodule.smul_mem _ _
      (radialVec_mem_radialSubspace (Finset (Fin n)) (Nat.lt_succ_iff.mp j.isLt))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact Submodule.zero_mem _

/-- Every radial Walsh vector `walshRadialVec n j` belongs to `radialSubspace (Finset (Fin n))`. -/
theorem walshRadialVec_mem_radialSubspace (n j : ℕ) :
    walshRadialVec n j ∈ radialSubspace (Finset (Fin n)) := by
  refine mem_radialSubspace_finset_of_rank_constant n fun S₁ S₂ hcard ↦ ?_
  obtain ⟨π, hπ⟩ := exists_perm_finset_map_eq hcard
  simp only [walshRadialVec_def, inner_sum]
  refine Finset.sum_bij (fun T _ ↦ T.map π.toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_rankLayer, rk_finset, Finset.card_map, ← rk_finset]
    exact mem_rankLayer.mp hT
  · intro T₁ _ T₂ _ heq
    exact Finset.map_injective π.toEmbedding heq
  · intro T hT
    refine ⟨T.map π.symm.toEmbedding, ?_, ?_⟩
    · rw [mem_rankLayer, rk_finset, Finset.card_map, ← rk_finset]; exact mem_rankLayer.mp hT
    · ext x; simp
  · intro T _
    conv_lhs => rw [real_inner_comm]
    conv_rhs => rw [real_inner_comm]
    rw [inner_walshVec_basisVec, inner_walshVec_basisVec, ← hπ]
    congr 2
    rw [← Finset.card_map π.toEmbedding (s := S₁ ∩ T), Finset.map_inter]

/-- Orthogonality and squared norm of `walshRadialVec`:
$\langle w_i, w_j \rangle = \delta_{i, j}\binom{n}{i}$. -/
theorem inner_walshRadialVec (n i j : ℕ) :
    inner ℝ (walshRadialVec n i) (walshRadialVec n j) =
      if i = j then (n.choose i : ℝ) else 0 := by
  classical
  rw [walshRadialVec_def, walshRadialVec_def, sum_inner]
  have hterm : ∀ T ∈ rankLayer (Finset (Fin n)) i,
      inner ℝ (walshVec n T) (∑ U ∈ rankLayer (Finset (Fin n)) j, walshVec n U) =
        if i = j then 1 else 0 := by
    intro T hT
    rw [inner_sum]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, Finset.sum_eq_single T]
      · rw [inner_walshVec, ite_eq_left rfl]
      · intro U _ hUT; rw [inner_walshVec, ite_eq_right hUT.symm]
      · intro h; exact (h hT).elim
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      rw [inner_walshVec, ite_eq_right]
      intro hTU; subst hTU
      exact hij ((mem_rankLayer.mp hT).symm.trans (mem_rankLayer.mp hU))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← layerCard_def, layerCard_finset,
    nsmul_eq_mul]
  split_ifs <;> simp

/-- Eigenvalue equation for the unnormalized radial Walsh vector:
$H w_j = \left(\frac{n}{2} - j\right) w_j$. -/
theorem hamiltonian_finset_walshRadialVec (n j : ℕ) :
    hamiltonian (Finset (Fin n)) (walshRadialVec n j) =
      ((n : ℝ) / 2 - (j : ℝ)) • walshRadialVec n j := by
  rw [walshRadialVec_def, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTj : T.card = j := by rw [← rk_finset]; exact mem_rankLayer.mp hT
  rw [hamiltonian_finset_walshVec, hTj]

/-- Normalized radial Walsh eigenvector in `radialSubspace (Finset (Fin n))` for
`j : Fin (n + 1)`. -/
noncomputable def normalizedWalshRadial (n : ℕ) (j : Fin (n + 1)) :
    radialSubspace (Finset (Fin n)) :=
  ⟨((Real.sqrt (n.choose j.val : ℝ))⁻¹ : ℝ) • walshRadialVec n j.val,
    Submodule.smul_mem _ _ (walshRadialVec_mem_radialSubspace n j.val)⟩

/-- Definitional formula for `normalizedWalshRadial`. -/
lemma normalizedWalshRadial_def (n : ℕ) (j : Fin (n + 1)) :
    (normalizedWalshRadial n j : EuclideanSpace ℝ (Finset (Fin n))) =
      ((Real.sqrt (n.choose j.val : ℝ))⁻¹ : ℝ) • walshRadialVec n j.val := rfl

/-- The normalized radial Walsh vectors form an orthonormal family in
`radialSubspace (Finset (Fin n))`. -/
theorem orthonormal_normalizedWalshRadial (n : ℕ) :
    Orthonormal ℝ (normalizedWalshRadial n) := by
  rw [orthonormal_iff_ite]
  intro i j
  change inner ℝ (normalizedWalshRadial n i : EuclideanSpace ℝ (Finset (Fin n)))
    (normalizedWalshRadial n j : EuclideanSpace ℝ (Finset (Fin n))) = _
  rw [normalizedWalshRadial_def, normalizedWalshRadial_def, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, inner_walshRadialVec]
  by_cases hij : i = j
  · subst hij
    have hpos : (0 : ℝ) < (n.choose i.val : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt))
    have hsqrt : Real.sqrt (n.choose i.val : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [↓reduceIte]
    field_simp [hsqrt]
    exact (Real.sq_sqrt hpos.le).symm
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp [hij, hne]

/-- Orthonormal eigenbasis `walshRadialBasis n` of `radialSubspace (Finset (Fin n))`. -/
noncomputable def walshRadialBasis (n : ℕ) :
    OrthonormalBasis (Fin (n + 1)) ℝ (radialSubspace (Finset (Fin n))) :=
  OrthonormalBasis.mk (orthonormal_normalizedWalshRadial n) <| by
    have hfin : Module.finrank ℝ (radialSubspace (Finset (Fin n))) = n + 1 := by
      have hcard := Module.finrank_eq_card_basis (radialBasis (Finset (Fin n))).toBasis
      rwa [Fintype.card_fin, latticeRank_finset] at hcard
    have hcard : Fintype.card (Fin (n + 1)) =
        Module.finrank ℝ (radialSubspace (Finset (Fin n))) := by
      rw [Fintype.card_fin, hfin]
    exact ((orthonormal_normalizedWalshRadial n).linearIndependent.span_eq_top_of_card_eq_finrank
      hcard).ge

/-- Coercion of `walshRadialBasis n` agrees with `normalizedWalshRadial n`. -/
@[simp]
lemma coe_walshRadialBasis (n : ℕ) : ⇑(walshRadialBasis n) = normalizedWalshRadial n :=
  OrthonormalBasis.coe_mk _ _

/-- Eigenvalue equation for `radialRestriction (Finset (Fin n))` on `normalizedWalshRadial n j`. -/
theorem radialRestriction_finset_normalizedWalshRadial (n : ℕ) (j : Fin (n + 1)) :
    radialRestriction (Finset (Fin n)) (normalizedWalshRadial n j) =
      ((n : ℝ) / 2 - (j.val : ℝ)) • normalizedWalshRadial n j := by
  ext1
  rw [coe_radialRestriction_apply, SetLike.val_smul]
  have hmem : (normalizedWalshRadial n j : EuclideanSpace ℝ (Finset (Fin n))) ∈
      radialSubspace (Finset (Fin n)) := (normalizedWalshRadial n j).2
  have hproj : radialProj (Finset (Fin n))
      (normalizedWalshRadial n j : EuclideanSpace ℝ (Finset (Fin n))) =
      normalizedWalshRadial n j :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have hmem2 : (((n : ℝ) / 2 - (j.val : ℝ)) •
      (normalizedWalshRadial n j : EuclideanSpace ℝ (Finset (Fin n)))) ∈
      radialSubspace (Finset (Fin n)) := Submodule.smul_mem _ _ hmem
  change (radialSubspace (Finset (Fin n))).starProjection
    (hamiltonian (Finset (Fin n)) (radialProj (Finset (Fin n))
      (normalizedWalshRadial n j : EuclideanSpace ℝ (Finset (Fin n))))) = _
  rw [hproj, normalizedWalshRadial_def, map_smul, hamiltonian_finset_walshRadialVec,
    smul_comm, ← normalizedWalshRadial_def]
  exact Submodule.starProjection_eq_self_iff.mpr hmem2

/-- In `walshRadialBasis n`, the matrix of `radialRestriction (Finset (Fin n))` is diagonal with
entries `n / 2 - j`. -/
theorem toMatrix_radialRestriction_walshRadialBasis (n : ℕ) :
    LinearMap.toMatrix (walshRadialBasis n).toBasis (walshRadialBasis n).toBasis
        (radialRestriction (Finset (Fin n))) =
      Matrix.diagonal (fun j : Fin (n + 1) ↦ (n : ℝ) / 2 - (j.val : ℝ)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, coe_walshRadialBasis,
    radialRestriction_finset_normalizedWalshRadial, inner_smul_right,
    (orthonormal_iff_ite.mp (orthonormal_normalizedWalshRadial n)) i j, Matrix.diagonal_apply]
  split_ifs with hij
  · simp [hij]
  · simp

private lemma det_one_sub_smul_jacobiMatrixOf (r : ℕ) (β : ℕ → ℝ) (t : ℝ) :
    (1 - t • jacobiMatrixOf r β).det = jacobiDetEval β r t := by
  let β' : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | k + 1 => β k
  have hβ : (fun k ↦ β' (k + 1)) = β := rfl
  rw [← hβ, ← trailingJacobiMinor_succ r β', det_one_sub_smul_trailingJacobiMinor_succ]

/-- Factored determinant evaluation formula on $\mathrm{B}_n$:
$D^{(n)}_n(t) = \prod_{j=0}^n \left(1 - \left(\frac{n}{2} - j\right) t\right)$. -/
theorem jacobiDetEval_finset_eq_prod (n : ℕ) (t : ℝ) :
    jacobiDetEval (jacobiBeta (Finset (Fin n))) n t =
      ∏ j ∈ Finset.range (n + 1), (1 - ((n : ℝ) / 2 - (j : ℝ)) * t) := by
  let M := radialSubspace (Finset (Fin n))
  let R := radialRestriction (Finset (Fin n))
  let T : M →ₗ[ℝ] M := 1 - t • R
  have h1 : LinearMap.toMatrix (radialBasis (Finset (Fin n))).toBasis
      (radialBasis (Finset (Fin n))).toBasis T =
      1 - t • latticeJacobiMatrix (Finset (Fin n)) := by
    simp only [T, R, map_sub, map_smul, LinearMap.toMatrix_one, toMatrix_radialRestriction]
  have h2 : LinearMap.toMatrix (walshRadialBasis n).toBasis (walshRadialBasis n).toBasis T =
      Matrix.diagonal (fun j : Fin (n + 1) ↦ 1 - ((n : ℝ) / 2 - (j.val : ℝ)) * t) := by
    simp only [T, R, map_sub, map_smul, LinearMap.toMatrix_one,
      toMatrix_radialRestriction_walshRadialBasis]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; ring
    · ring
  have hdet := LinearMap.det_toMatrix_eq_det_toMatrix
    (radialBasis (Finset (Fin n))).toBasis (walshRadialBasis n).toBasis T
  rw [h1, h2, Matrix.det_diagonal] at hdet
  have hL : (1 - t • latticeJacobiMatrix (Finset (Fin n))).det =
      jacobiDetEval (jacobiBeta (Finset (Fin n))) (latticeRank (Finset (Fin n))) t := by
    change (1 - t • jacobiMatrixOf (latticeRank (Finset (Fin n)))
      (jacobiBeta (Finset (Fin n)))).det = _
    exact det_one_sub_smul_jacobiMatrixOf (latticeRank (Finset (Fin n)))
      (jacobiBeta (Finset (Fin n))) t
  rw [show (latticeRank (Finset (Fin n)) : ℤ) = n from
    congrArg Nat.cast (latticeRank_finset n)] at hL
  rw [hL] at hdet
  rw [hdet]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ 1 - ((n : ℝ) / 2 - (j : ℝ)) * t) (n + 1)

/-- Factored determinant polynomial on $\mathrm{B}_n$:
$D^{(n)}_n(X) = \prod_{j=0}^n \left(1 - \left(\frac{n}{2} - j\right) X\right)$. -/
theorem jacobiDetPoly_finset_eq_prod (n : ℕ) :
    jacobiDetPoly (jacobiBeta (Finset (Fin n))) n =
      ∏ j ∈ Finset.range (n + 1), (1 - Polynomial.C ((n : ℝ) / 2 - (j : ℝ)) * Polynomial.X) := by
  refine Polynomial.funext fun t ↦ ?_
  rw [jacobiDetPoly_eval, jacobiDetEval_finset_eq_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Nonvanishing equivalence for $D^{(n)}_n(t)$:
$D^{(n)}_n(t) \neq 0 \iff \forall j \le n,\, 1 - \left(\frac{n}{2} - j\right)t \neq 0$. -/
theorem jacobiDetEval_finset_ne_zero_iff (n : ℕ) (t : ℝ) :
    jacobiDetEval (jacobiBeta (Finset (Fin n))) n t ≠ 0 ↔
      ∀ j ≤ n, 1 - ((n : ℝ) / 2 - (j : ℝ)) * t ≠ 0 := by
  rw [jacobiDetEval_finset_eq_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Closed spectral-sum formula for the Boolean $(0,0)$-resolvent:
$((I - t J_{\mathrm{B}_n})^{-1})_{0,0} = \sum_{j=0}^n \frac{2^{-n}\binom{n}{j}}{1 - (n/2 - j)t}$. -/
theorem boolean_resolvent_eq_spectral_sum (n : ℕ) (t : ℝ)
    (ht : ∀ j ≤ n, 1 - ((n : ℝ) / 2 - (j : ℝ)) * t ≠ 0) :
    (1 - t • latticeJacobiMatrix (Finset (Fin n)))⁻¹ 0 0 =
      ∑ j ∈ Finset.range (n + 1),
        ((2 : ℝ) ^ (-(n : ℤ)) * (n.choose j : ℝ)) /
          (1 - ((n : ℝ) / 2 - (j : ℝ)) * t) := by
  have hdet_n : jacobiDetEval (jacobiBeta (Finset (Fin n))) n t ≠ 0 :=
    (jacobiDetEval_finset_ne_zero_iff n t).mpr ht
  have hdet_rk : jacobiDetEval (jacobiBeta (Finset (Fin n)))
      (latticeRank (Finset (Fin n))) t ≠ 0 := by
    simpa [latticeRank_finset] using hdet_n
  rw [← inner_radialVec_zero_inverse_radialRestriction (Finset (Fin n)) t hdet_rk]
  let u₀ : radialSubspace (Finset (Fin n)) := radialBasis (Finset (Fin n)) 0
  let B := walshRadialBasis n
  let R := radialRestriction (Finset (Fin n))
  let T : radialSubspace (Finset (Fin n)) →ₗ[ℝ] radialSubspace (Finset (Fin n)) := 1 - t • R
  have hB_orth : ∀ i j : Fin (n + 1), inner ℝ (B i) (B j) = if i = j then 1 else 0 :=
    fun i j ↦ by simpa [B] using (orthonormal_iff_ite.mp (orthonormal_normalizedWalshRadial n)) i j
  have hTB : ∀ j : Fin (n + 1), T (B j) = (1 - ((n : ℝ) / 2 - (j.val : ℝ)) * t) • B j := by
    intro j
    change B j - t • radialRestriction (Finset (Fin n)) (B j) = _
    have hRB : radialRestriction (Finset (Fin n)) (B j) =
        ((n : ℝ) / 2 - (j.val : ℝ)) • B j := by
      simpa [B] using radialRestriction_finset_normalizedWalshRadial n j
    rw [hRB, smul_smul, sub_smul, one_smul, mul_comm]
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [← B.sum_repr' v]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hinner : inner ℝ (B j) (T v) = 0 := by rw [hv, inner_zero_right]
    have hTv : inner ℝ (B j) (T v) =
        (1 - ((n : ℝ) / 2 - (j.val : ℝ)) * t) * inner ℝ (B j) v := by
      nth_rw 1 [← B.sum_repr' v]
      rw [map_sum]
      simp_rw [map_smul, hTB]
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, inner_smul_right, hB_orth j j, ite_eq_left rfl, mul_one]; ring
      · intro i _ hij
        rw [inner_smul_right, inner_smul_right, hB_orth j i, ite_eq_right hij.symm,
          mul_zero, mul_zero]
      · simp
    rw [hTv] at hinner
    have hc : inner ℝ (B j) v = 0 :=
      (mul_eq_zero.mp hinner).resolve_left (ht j.val (Nat.lt_succ_iff.mp j.isLt))
    simp [hc]
  let eT := LinearEquiv.ofBijective T ⟨hT_inj, LinearMap.surjective_of_injective hT_inj⟩
  let uT : (radialSubspace (Finset (Fin n)) →ₗ[ℝ] radialSubspace (Finset (Fin n)))ˣ :=
    ⟨T, eT.symm.toLinearMap, LinearMap.ext eT.apply_symm_apply, LinearMap.ext eT.symm_apply_apply⟩
  let w : radialSubspace (Finset (Fin n)) :=
    ∑ j : Fin (n + 1),
      ((1 - ((n : ℝ) / 2 - (j.val : ℝ)) * t)⁻¹ * inner ℝ (B j) u₀) • B j
  have hTw : T w = u₀ := by
    have hterm : ∀ j : Fin (n + 1),
        T (((1 - ((n : ℝ) / 2 - (j.val : ℝ)) * t)⁻¹ * inner ℝ (B j) u₀) • B j) =
          inner ℝ (B j) u₀ • B j := fun j ↦ by
      have hne : 1 - ((n : ℝ) / 2 - (j.val : ℝ)) * t ≠ 0 :=
        ht j.val (Nat.lt_succ_iff.mp j.isLt)
      rw [map_smul, hTB j, smul_smul]
      congr 1
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    change T (∑ j : Fin (n + 1), _) = u₀
    rw [map_sum, Finset.sum_congr rfl fun j _ ↦ hterm j, B.sum_repr' u₀]
  have hinv : Ring.inverse T u₀ = w := by
    change Ring.inverse (uT : radialSubspace (Finset (Fin n)) →ₗ[ℝ] _) u₀ = w
    rw [Ring.inverse_unit, ← hTw]
    exact eT.symm_apply_apply w
  have hinner_u0 : ∀ j : Fin (n + 1),
      (inner ℝ (B j) u₀) ^ 2 = (2 : ℝ) ^ (-(n : ℤ)) * (n.choose j.val : ℝ) := by
    intro j
    have hBj : (B j : EuclideanSpace ℝ (Finset (Fin n))) = normalizedWalshRadial n j := by
      simp [B]
    have hu0_val : (u₀ : EuclideanSpace ℝ (Finset (Fin n))) = basisVec (⊥ : Finset (Fin n)) := by
      simp [u₀]
    change (inner ℝ (B j : EuclideanSpace ℝ (Finset (Fin n)))
      (u₀ : EuclideanSpace ℝ (Finset (Fin n)))) ^ 2 = _
    rw [hBj, hu0_val, normalizedWalshRadial_def, inner_smul_left, starRingEnd_apply, star_trivial,
      walshRadialVec_def, sum_inner]
    have hsum_bot : (∑ T ∈ rankLayer (Finset (Fin n)) j.val,
        inner ℝ (walshVec n T) (basisVec (⊥ : Finset (Fin n)))) =
        (n.choose j.val : ℝ) * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
      rw [Finset.sum_congr rfl fun T _ ↦ inner_walshVec_bot n T, Finset.sum_const,
        ← layerCard_def, layerCard_finset, nsmul_eq_mul]
    rw [hsum_bot]
    have hpos1 : (0 : ℝ) < (n.choose j.val : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt))
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpos1.le, inv_pow, Real.sq_sqrt hpos2.le]
    have hc : (n.choose j.val : ℝ) ≠ 0 := hpos1.ne'
    rw [zpow_neg, zpow_natCast]
    field_simp [hc]
  change inner ℝ u₀ (Ring.inverse T u₀) = _
  rw [hinv, inner_sum]
  have hsummand : ∀ j : Fin (n + 1),
      inner ℝ u₀ (((1 - ((n : ℝ) / 2 - (j.val : ℝ)) * t)⁻¹ * inner ℝ (B j) u₀) • B j) =
        ((2 : ℝ) ^ (-(n : ℤ)) * (n.choose j.val : ℝ)) /
          (1 - ((n : ℝ) / 2 - (j.val : ℝ)) * t) := fun j ↦ by
    rw [inner_smul_right]
    conv_lhs => rhs; rw [real_inner_comm]
    have h := hinner_u0 j
    rw [sq] at h
    rw [mul_assoc, h, mul_comm, ← div_eq_mul_inv]
  rw [Finset.sum_congr rfl fun j _ ↦ hsummand j]
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ ((2 : ℝ) ^ (-(n : ℤ)) * (n.choose j : ℝ)) / (1 - ((n : ℝ) / 2 - (j : ℝ)) * t))
    (n + 1)

/-- Closed spectral-sum formula for the Boolean $(0,0)$-resolvent under `jacobiDetEval ≠ 0`. -/
theorem boolean_resolvent_eq_spectral_sum_of_det_ne_zero (n : ℕ) (t : ℝ)
    (hdet : jacobiDetEval (jacobiBeta (Finset (Fin n))) n t ≠ 0) :
    (1 - t • latticeJacobiMatrix (Finset (Fin n)))⁻¹ 0 0 =
      ∑ j ∈ Finset.range (n + 1),
        ((2 : ℝ) ^ (-(n : ℤ)) * (n.choose j : ℝ)) /
          (1 - ((n : ℝ) / 2 - (j : ℝ)) * t) :=
  boolean_resolvent_eq_spectral_sum n t ((jacobiDetEval_finset_ne_zero_iff n t).mp hdet)

end SpectralSum

end Papers.arxiv_2603_24949
