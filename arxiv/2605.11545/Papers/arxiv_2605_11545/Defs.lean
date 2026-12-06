module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Pseudo-Moment Matrices, and Promise Rank Problems

This module introduces the foundational objects for the formalization of Guruswami, Ren, and Tang,
*Strong Inapproximability for a Promise Rank Problem* (`arXiv:2605.11545`):

* the Boolean monomial index families $\mathcal{U}_{n, d}$ (`nonemptySubsetsLE`) and
  $\mathcal{V}_{n, d}$ (`subsetsLE`),
* Boolean monomials `boolMonomial`, pseudo-moment matrices `pseudoMomentMatrix`, equal-union
  matrices `IsEqualUnion`, and honest rank-one moment matrices,
* the structural rank lower bound (`rank_ge_choose_of_min_nonzero`, Lemma 1.3),
* the minimum nonzero matrix rank `minRank` of a matrix subspace,
* finite-field linear matrix subspace instances `MatrixSubspaceInstance`, their canonical binary
  encodings, and the gap promise problem `gapMinRank`,
* squarefree quadratic polynomial systems `SquarefreeQuadPoly` / `BoolQuadSystem` and the Boolean
  `QuadEq` decision problem over an arbitrary finite field.

## Main definitions

* `Papers.arxiv_2605_11545.nonemptySubsetsLE`: $\mathcal{U}_{n, d}$.
* `Papers.arxiv_2605_11545.subsetsLE`: $\mathcal{V}_{n, d}$.
* `Papers.arxiv_2605_11545.boolMonomial`: squarefree monomial $a^S = \prod_{i \in S} a_i$.
* `Papers.arxiv_2605_11545.pseudoMomentMatrix`: $H_d(y)_{S, T} = y_{S \cup T}$.
* `Papers.arxiv_2605_11545.IsEqualUnion`: equal-union constraint $A_{S, T} = A_{S', T'}$.
* `Papers.arxiv_2605_11545.minRank`: minimum rank over nonzero matrices in a subspace.
* `Papers.arxiv_2605_11545.MatrixSubspaceInstance`: matrix subspace specified by linear
  equations, together with its canonical bit encoding `encMatrixSubspaceInstance`.
* `Papers.arxiv_2605_11545.gapMinRank`: the $1$ vs. $> \gamma$ promise rank problem.
* `Papers.arxiv_2605_11545.SquarefreeQuadPoly`, `BoolQuadSystem`, `BoolQuadEq`: Boolean
  quadratic equation systems over an arbitrary field.

## Main results

* `Papers.arxiv_2605_11545.rank_pseudoMomentMatrix_honest`: an honest moment matrix of a
  Boolean vector has rank $1$ whenever its moment vector is nonzero.
* `Papers.arxiv_2605_11545.rank_ge_choose_of_min_nonzero`: Lemma 1.3 — a minimum-size nonzero
  pseudo-moment $y_R \ne 0$ forces
  $\mathrm{rank}(H_d(y)) \ge \binom{|R|}{\lfloor |R|/2 \rfloor}$.
* `Papers.arxiv_2605_11545.minRank_eq_one_iff` and `lt_minRank_iff`: characterizations of the
  YES and NO conditions for `minRank`.
-/

public section

namespace Papers.arxiv_2605_11545

open Finset Matrix
open scoped BigOperators

/-! ### 1. Monomial index families and Boolean monomials -/

/-- The family $\mathcal{U}_{n, d} = \{ S \subseteq \{0, 1, \dots, n\} : 1 \le |S| \le d \}$ of
nonempty subsets of `Fin (n + 1)` of cardinality at most `d`. -/
@[expose] def nonemptySubsetsLE (n d : ℕ) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter fun S => 1 ≤ S.card ∧ S.card ≤ d

/-- The family $\mathcal{V}_{n, d} = \{ S \subseteq \{1, \dots, n\} : |S| \le d \}$ of subsets of
`Fin n` of cardinality at most `d`. -/
@[expose] def subsetsLE (n d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => S.card ≤ d

theorem mem_nonemptySubsetsLE {n d : ℕ} {S : Finset (Fin (n + 1))} :
    S ∈ nonemptySubsetsLE n d ↔ 1 ≤ S.card ∧ S.card ≤ d := by
  simp [nonemptySubsetsLE]

theorem subsetsLE_eq_filter (n d : ℕ) :
    subsetsLE n d = Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ d :=
  rfl

theorem mem_subsetsLE {n d : ℕ} {S : Finset (Fin n)} :
    S ∈ subsetsLE n d ↔ S.card ≤ d := by
  simp [subsetsLE]

theorem empty_mem_subsetsLE (n d : ℕ) : (∅ : Finset (Fin n)) ∈ subsetsLE n d := by
  simp [subsetsLE]

theorem singleton_zero_mem_nonemptySubsetsLE {n d : ℕ} (hd : 1 ≤ d) :
    ({0} : Finset (Fin (n + 1))) ∈ nonemptySubsetsLE n d := by
  simp [nonemptySubsetsLE, hd]

theorem subsetsLE_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : subsetsLE n d₁ ⊆ subsetsLE n d₂ := by
  intro S hS
  exact mem_subsetsLE.2 ((mem_subsetsLE.1 hS).trans h)

/-- The squarefree monomial evaluation $a^S = \prod_{i \in S} a_i$. -/
@[expose] def boolMonomial {K : Type*} [CommSemiring K] {ι : Type*}
    (S : Finset ι) (a : ι → K) : K :=
  ∏ i ∈ S, a i

theorem boolMonomial_eq_prod {K : Type*} [CommSemiring K] {ι : Type*}
    (S : Finset ι) (a : ι → K) :
    boolMonomial S a = ∏ i ∈ S, a i :=
  rfl

@[simp]
theorem boolMonomial_empty {K : Type*} [CommSemiring K] {ι : Type*} (a : ι → K) :
    boolMonomial (∅ : Finset ι) a = 1 := by
  simp [boolMonomial]

@[simp]
theorem boolMonomial_singleton {K : Type*} [CommSemiring K] {ι : Type*} (i : ι) (a : ι → K) :
    boolMonomial ({i} : Finset ι) a = a i := by
  simp [boolMonomial]

/-- A vector `a : ι → K` is Boolean if every entry is `0` or `1`. -/
@[expose] def IsBoolVec {K : Type*} [Zero K] [One K] {ι : Type*} (a : ι → K) : Prop :=
  ∀ i, a i = 0 ∨ a i = 1

theorem IsBoolVec.mul_self {K : Type*} [CommSemiring K] {ι : Type*} {a : ι → K}
    (ha : IsBoolVec a) (i : ι) : a i * a i = a i := by
  rcases ha i with h | h <;> simp [h]

theorem IsBoolVec.boolMonomial_mul {K : Type*} [CommSemiring K] {ι : Type*} [DecidableEq ι]
    {a : ι → K} (ha : IsBoolVec a) (S T : Finset ι) :
    boolMonomial S a * boolMonomial T a = boolMonomial (S ∪ T) a := by
  classical
  have h1 : boolMonomial S a * boolMonomial T a =
      boolMonomial (S ∪ T) a * boolMonomial (S ∩ T) a := by
    simpa [boolMonomial] using (Finset.prod_union_inter (s₁ := S) (s₂ := T) (f := a)).symm
  rw [h1]
  have h2 : ∀ U V : Finset ι, U ⊆ V →
      boolMonomial V a * boolMonomial U a = boolMonomial V a := by
    intro U V hUV
    have hsplit : boolMonomial V a = boolMonomial (V \ U) a * boolMonomial U a := by
      simpa [boolMonomial] using (Finset.prod_sdiff hUV).symm
    have hsq : boolMonomial U a * boolMonomial U a = boolMonomial U a := by
      simp only [boolMonomial, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => ha.mul_self i
    calc boolMonomial V a * boolMonomial U a
        = boolMonomial (V \ U) a * (boolMonomial U a * boolMonomial U a) := by
          rw [hsplit, mul_assoc]
      _ = boolMonomial (V \ U) a * boolMonomial U a := by rw [hsq]
      _ = boolMonomial V a := hsplit.symm
  exact h2 (S ∩ T) (S ∪ T) (Finset.inter_subset_left.trans Finset.subset_union_left)

theorem IsBoolVec.boolMonomial_eq_zero_or_one {K : Type*} [CommSemiring K] {ι : Type*}
    {a : ι → K} (ha : IsBoolVec a) (S : Finset ι) :
    boolMonomial S a = 0 ∨ boolMonomial S a = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Or.inr (boolMonomial_empty a)
  | insert i s hi ih =>
    simp only [boolMonomial, Finset.prod_insert hi]
    rcases ha i with h | h <;> rcases ih with hs | hs
    · exact Or.inl (by simp [h])
    · exact Or.inl (by simp [h])
    · exact Or.inl (by simp [boolMonomial] at hs; simp [hs])
    · exact Or.inr (by simp [boolMonomial] at hs; simp [h, hs])

theorem isBoolVec_zmod2 {ι : Type*} (a : ι → ZMod 2) : IsBoolVec a := by
  intro i
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h (a i)

/-! ### 2. Pseudo-moment matrices and equal-union constraints -/

/-- The pseudo-moment matrix $H_W(y) = (y_{S \cup T})_{S, T \in W}$. -/
@[expose] def pseudoMomentMatrix {K : Type*} {ι : Type*} [DecidableEq ι]
    (W : Finset (Finset ι)) (y : Finset ι → K) : Matrix W W K :=
  Matrix.of fun S T => y (S.1 ∪ T.1)

@[simp]
theorem pseudoMomentMatrix_apply {K : Type*} {ι : Type*} [DecidableEq ι]
    (W : Finset (Finset ι)) (y : Finset ι → K) (S T : W) :
    pseudoMomentMatrix W y S T = y (S.1 ∪ T.1) :=
  rfl

/-- Equal-union constraints: $A_{S, T} = A_{S', T'}$ whenever $S \cup T = S' \cup T'$. -/
@[expose] def IsEqualUnion {K : Type*} {ι : Type*} [DecidableEq ι]
    {W : Finset (Finset ι)} (A : Matrix W W K) : Prop :=
  ∀ S T S' T' : W, S.1 ∪ T.1 = S'.1 ∪ T'.1 → A S T = A S' T'

theorem isEqualUnion_pseudoMomentMatrix {K : Type*} {ι : Type*} [DecidableEq ι]
    (W : Finset (Finset ι)) (y : Finset ι → K) :
    IsEqualUnion (pseudoMomentMatrix W y) := by
  intro S T S' T' h
  simp [pseudoMomentMatrix, h]

theorem IsEqualUnion.isSymm {K : Type*} {ι : Type*} [DecidableEq ι]
    {W : Finset (Finset ι)} {A : Matrix W W K} (hA : IsEqualUnion A) :
    A.IsSymm := by
  ext S T
  exact hA T S S T (Finset.union_comm T.1 S.1)

/-- Every matrix satisfying the equal-union constraints is a pseudo-moment matrix for a
pseudo-moment vector `y` vanishing outside unions of pairs in `W`. -/
theorem exists_pseudoMomentVector_of_isEqualUnion {K : Type*} [Zero K] {ι : Type*} [DecidableEq ι]
    {W : Finset (Finset ι)} {A : Matrix W W K} (hA : IsEqualUnion A) :
    ∃ y : Finset ι → K,
      A = pseudoMomentMatrix W y ∧
      (∀ R, (¬ ∃ S T : W, S.1 ∪ T.1 = R) → y R = 0) := by
  classical
  refine ⟨fun R => if h : ∃ S T : W, S.1 ∪ T.1 = R then A h.choose h.choose_spec.choose else 0,
    ?_, ?_⟩
  · ext S T
    have hST : ∃ S' T' : W, S'.1 ∪ T'.1 = S.1 ∪ T.1 := ⟨S, T, rfl⟩
    simp only [pseudoMomentMatrix_apply, dite_eq_left hST]
    exact hA S T hST.choose hST.choose_spec.choose hST.choose_spec.choose_spec.symm
  · intro R hR
    exact dite_eq_right hR

/-- The honest moment vector $v_W(a) = (a^S)_{S \in W}$ of a point `a`. -/
@[expose] def honestMomentVec {K : Type*} [CommSemiring K] {ι : Type*}
    (W : Finset (Finset ι)) (a : ι → K) : W → K :=
  fun S => boolMonomial S.1 a

theorem honestMomentVec_apply {K : Type*} [CommSemiring K] {ι : Type*}
    (W : Finset (Finset ι)) (a : ι → K) (S : W) :
    honestMomentVec W a S = boolMonomial S.1 a :=
  rfl

theorem pseudoMomentMatrix_honest {K : Type*} [CommSemiring K] {ι : Type*} [DecidableEq ι]
    (W : Finset (Finset ι)) {a : ι → K} (ha : IsBoolVec a) :
    pseudoMomentMatrix W (fun R => boolMonomial R a) =
      Matrix.vecMulVec (honestMomentVec W a) (honestMomentVec W a) := by
  ext S T
  simp [pseudoMomentMatrix_apply, Matrix.vecMulVec_apply, honestMomentVec, ha.boolMonomial_mul]

/-- A nonzero rank-one outer product `vecMulVec v v` over a field has matrix rank `1`. -/
theorem rank_vecMulVec_self_of_ne_zero {K : Type*} [Field K] {α : Type*} [Fintype α]
    {v : α → K} (hv : v ≠ 0) :
    (Matrix.vecMulVec v v).rank = 1 := by
  have hle : (Matrix.vecMulVec v v).rank ≤ 1 := Matrix.rank_vecMulVec_le v v
  have hne : Matrix.vecMulVec v v ≠ 0 := Matrix.vecMulVec_ne_zero hv hv
  have hpos : 0 < (Matrix.vecMulVec v v).rank := by
    by_contra h0
    have hr0 : (Matrix.vecMulVec v v).rank = 0 := by omega
    rw [Matrix.rank_eq_finrank_span_cols] at hr0
    have hbot : Submodule.span K (Set.range (Matrix.vecMulVec v v).col) = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    apply hne
    ext i j
    have hcol : (Matrix.vecMulVec v v).col j ∈ (⊥ : Submodule K (α → K)) := by
      rw [← hbot]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hcol0 : (Matrix.vecMulVec v v).col j = 0 := by simpa using hcol
    simpa [Matrix.col] using congrFun hcol0 i
  omega

/-- An honest moment matrix of a Boolean point has rank `1` whenever its moment vector is
nonzero. -/
theorem rank_pseudoMomentMatrix_honest {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (W : Finset (Finset ι)) {a : ι → K} (ha : IsBoolVec a) (hv : honestMomentVec W a ≠ 0) :
    (pseudoMomentMatrix W (fun R => boolMonomial R a)).rank = 1 := by
  rw [pseudoMomentMatrix_honest W ha]
  exact rank_vecMulVec_self_of_ne_zero hv

/-! ### 3. Structural rank lower bound (Lemma 1.3) -/

/-- **Lemma 1.3 (Structural rank lower bound for pseudo-moment matrices)**: if `y R ≠ 0`, `y`
vanishes on every proper subset of `R`, and `W` contains all `⌊|R|/2⌋`-subsets and
`⌈|R|/2⌉`-subsets of `R`, then `rank (pseudoMomentMatrix W y) ≥ Nat.choose R.card (R.card / 2)`. -/
theorem rank_ge_choose_of_min_nonzero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    {W : Finset (Finset ι)} {y : Finset ι → K} {R : Finset ι}
    (hyR : y R ≠ 0)
    (hmin : ∀ U : Finset ι, U ⊂ R → y U = 0)
    (hF : ∀ F ∈ R.powersetCard (R.card / 2), F ∈ W)
    (hG : ∀ G ∈ R.powersetCard (R.card - R.card / 2), G ∈ W) :
    Nat.choose R.card (R.card / 2) ≤ (pseudoMomentMatrix W y).rank := by
  classical
  let Fcal := R.powersetCard (R.card / 2)
  let rowMap : Fcal → W := fun F => ⟨F.1, hF F.1 F.2⟩
  let colMap : Fcal → W := fun F => ⟨R \ F.1, hG (R \ F.1) (by
    rw [Finset.mem_powersetCard]
    have hFR : F.1 ⊆ R := (Finset.mem_powersetCard.1 F.2).1
    have hFc : F.1.card = R.card / 2 := (Finset.mem_powersetCard.1 F.2).2
    exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hFR, hFc]⟩)⟩
  let M : Matrix Fcal Fcal K := (pseudoMomentMatrix W y).submatrix rowMap colMap
  have hM : M = Matrix.diagonal (fun _ : Fcal => y R) := by
    ext F F'
    simp only [M, Matrix.submatrix_apply, pseudoMomentMatrix_apply, rowMap, colMap,
      Matrix.diagonal_apply]
    have hFR : F.1 ⊆ R := (Finset.mem_powersetCard.1 F.2).1
    have hF'R : F'.1 ⊆ R := (Finset.mem_powersetCard.1 F'.2).1
    have hFc : F.1.card = R.card / 2 := (Finset.mem_powersetCard.1 F.2).2
    have hF'c : F'.1.card = R.card / 2 := (Finset.mem_powersetCard.1 F'.2).2
    by_cases hEq : F = F'
    · subst hEq
      simp [Finset.union_sdiff_of_subset hFR]
    · simp only [ite_eq_right hEq]
      apply hmin
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.union_subset hFR Finset.sdiff_subset, ?_⟩
      intro hU
      have hsub : F'.1 ⊆ F.1 := by
        intro x hx
        have hxR : x ∈ R := hF'R hx
        rw [← hU, Finset.mem_union, Finset.mem_sdiff] at hxR
        rcases hxR with hxF | ⟨_, hnx⟩
        · exact hxF
        · exact False.elim (hnx hx)
      have hEq1 : F'.1 = F.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hEq (Subtype.ext hEq1.symm)
  have hM_rank : M.rank = Nat.choose R.card (R.card / 2) := by
    rw [hM, Matrix.rank_diagonal]
    simp [hyR, Fcal, Finset.card_powersetCard]
  rw [← hM_rank]
  exact Matrix.rank_submatrix_le (pseudoMomentMatrix W y) rowMap colMap

/-! ### 4. Minimum rank of a matrix subspace and promise problem `gapMinRank` -/

/-- The minimum rank of a nonzero matrix in a linear matrix subspace $\mathcal{L}$, valued in
`WithTop ℕ` (`⊤` when $\mathcal{L} = \{0\}$). -/
noncomputable def minRank {K : Type*} [Field K] {n : Type*} [Fintype n]
    (L : Submodule K (Matrix n n K)) : WithTop ℕ :=
  ⨅ (A : L) (_ : (A : Matrix n n K) ≠ 0), (A.1.rank : WithTop ℕ)

theorem minRank_le_rank {K : Type*} [Field K] {n : Type*} [Fintype n]
    {L : Submodule K (Matrix n n K)} {A : Matrix n n K} (hA : A ∈ L) (hA0 : A ≠ 0) :
    minRank L ≤ (A.rank : WithTop ℕ) := by
  exact iInf₂_le (⟨A, hA⟩ : L) hA0

theorem le_minRank_iff {K : Type*} [Field K] {n : Type*} [Fintype n]
    {L : Submodule K (Matrix n n K)} {k : ℕ} :
    (k : WithTop ℕ) ≤ minRank L ↔ ∀ A ∈ L, A ≠ 0 → k ≤ A.rank := by
  simp only [minRank, le_iInf_iff, Subtype.forall, Nat.cast_le]

theorem lt_minRank_iff {K : Type*} [Field K] {n : Type*} [Fintype n]
    {L : Submodule K (Matrix n n K)} {k : ℕ} :
    (k : WithTop ℕ) < minRank L ↔ ∀ A ∈ L, A ≠ 0 → k < A.rank := by
  constructor
  · intro h A hA hA0
    have hlt : (k : WithTop ℕ) < (A.rank : WithTop ℕ) := lt_of_lt_of_le h (minRank_le_rank hA hA0)
    exact Nat.cast_lt.1 hlt
  · intro h
    have hle : ((k + 1 : ℕ) : WithTop ℕ) ≤ minRank L :=
      le_minRank_iff.2 fun A hA hA0 => Nat.succ_le_of_lt (h A hA hA0)
    exact lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_self k)) hle

theorem rank_pos_of_ne_zero {K : Type*} [Field K] {n : Type*} [Fintype n]
    {A : Matrix n n K} (hA0 : A ≠ 0) : 0 < A.rank := by
  by_contra h0
  have hr0 : A.rank = 0 := by omega
  rw [Matrix.rank_eq_finrank_span_cols] at hr0
  have hbot : Submodule.span K (Set.range A.col) = ⊥ := Submodule.finrank_eq_zero.mp hr0
  apply hA0
  ext i j
  have hcol : A.col j ∈ (⊥ : Submodule K (n → K)) := by
    rw [← hbot]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hcol0 : A.col j = 0 := by simpa using hcol
  simpa [Matrix.col] using congrFun hcol0 i

/-- `minRank L = 1` if and only if `L` contains a nonzero matrix of rank `1`. -/
theorem minRank_eq_one_iff {K : Type*} [Field K] {n : Type*} [Fintype n]
    {L : Submodule K (Matrix n n K)} :
    minRank L = 1 ↔ ∃ A ∈ L, A ≠ 0 ∧ A.rank = 1 := by
  constructor
  · intro h1
    by_contra hno
    push Not at hno
    have hgt : ((1 : ℕ) : WithTop ℕ) < minRank L := by
      refine lt_minRank_iff.2 fun A hA hA0 => ?_
      have hpos : 1 ≤ A.rank := rank_pos_of_ne_zero hA0
      have hne1 : A.rank ≠ 1 := hno A hA hA0
      omega
    rw [h1] at hgt
    exact lt_irrefl _ hgt
  · rintro ⟨A, hA, hA0, hr1⟩
    apply le_antisymm
    · simpa [hr1] using minRank_le_rank hA hA0
    · exact le_minRank_iff.2 fun B _ hB0 => rank_pos_of_ne_zero hB0

/-- A linear matrix subspace over `K` specified as the solution space of a list of sparse
homogeneous linear equations on `dim × dim` matrices. -/
@[ext]
structure MatrixSubspaceInstance (K : Type*) where
  /-- Matrix dimension $N$ (the ambient space is $K^{N \times N}$). -/
  dim : ℕ
  /-- Homogeneous linear constraints: each constraint is a list of `(row, col, coeff)` triples. -/
  constraints : List (List (ℕ × ℕ × K))

namespace MatrixSubspaceInstance

/-- Evaluate a single sparse linear constraint on a `dim × dim` matrix `A`. -/
@[expose] def evalConstraint {K : Type*} [Semiring K] (dim : ℕ)
    (c : List (ℕ × ℕ × K)) (A : Matrix (Fin dim) (Fin dim) K) : K :=
  (c.map fun t =>
    if h : t.1 < dim ∧ t.2.1 < dim then
      t.2.2 * A ⟨t.1, h.1⟩ ⟨t.2.1, h.2⟩
    else 0).sum

theorem evalConstraint_eq_sum {K : Type*} [Semiring K] (dim : ℕ)
    (c : List (ℕ × ℕ × K)) (A : Matrix (Fin dim) (Fin dim) K) :
    evalConstraint dim c A = (c.map fun t =>
      if h : t.1 < dim ∧ t.2.1 < dim then
        t.2.2 * A ⟨t.1, h.1⟩ ⟨t.2.1, h.2⟩
      else 0).sum :=
  rfl

theorem evalConstraint_zero {K : Type*} [Semiring K] (dim : ℕ) (c : List (ℕ × ℕ × K)) :
    evalConstraint dim c 0 = 0 := by
  induction c with
  | nil => simp [evalConstraint]
  | cons t cs ih =>
    simp only [evalConstraint, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_zero]
    split_ifs <;> simp

theorem evalConstraint_add {K : Type*} [Semiring K] (dim : ℕ) (c : List (ℕ × ℕ × K))
    (A B : Matrix (Fin dim) (Fin dim) K) :
    evalConstraint dim c (A + B) = evalConstraint dim c A + evalConstraint dim c B := by
  induction c with
  | nil => simp [evalConstraint]
  | cons t cs ih =>
    simp only [evalConstraint, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs
    · simp only [Matrix.add_apply, mul_add]
      ac_rfl
    · simp

theorem evalConstraint_smul {K : Type*} [CommSemiring K] (dim : ℕ) (c : List (ℕ × ℕ × K))
    (r : K) (A : Matrix (Fin dim) (Fin dim) K) :
    evalConstraint dim c (r • A) = r * evalConstraint dim c A := by
  induction c with
  | nil => simp [evalConstraint]
  | cons t cs ih =>
    simp only [evalConstraint, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs
    · simp only [Matrix.smul_apply, smul_eq_mul, mul_add]
      ring
    · simp

/-- The linear matrix subspace $\mathcal{L}(I) \subseteq K^{N \times N}$ defined by the
homogeneous linear equations of `I`. -/
def subspace {K : Type*} [Field K] (I : MatrixSubspaceInstance K) :
    Submodule K (Matrix (Fin I.dim) (Fin I.dim) K) where
  carrier := {A | ∀ c ∈ I.constraints, evalConstraint I.dim c A = 0}
  zero_mem' := fun c _ => evalConstraint_zero I.dim c
  add_mem' := fun hA hB c hc => by rw [evalConstraint_add, hA c hc, hB c hc, add_zero]
  smul_mem' := fun r _ hA c hc => by rw [evalConstraint_smul, hA c hc, mul_zero]

theorem mem_subspace {K : Type*} [Field K] {I : MatrixSubspaceInstance K}
    {A : Matrix (Fin I.dim) (Fin I.dim) K} :
    A ∈ I.subspace ↔ ∀ c ∈ I.constraints, evalConstraint I.dim c A = 0 :=
  Iff.rfl

end MatrixSubspaceInstance

/-- Canonical binary encoding of a finite field element via `Fintype.equivFin`. -/
noncomputable def encFinField (K : Type) [Fintype K] : K ↪ List Bool :=
  ⟨fun x => Turing.MultiTapeTM.encNat (Fintype.equivFin K x).val,
    fun _ _ h => (Fintype.equivFin K).injective
      (Fin.ext (Turing.MultiTapeTM.encNat.injective h))⟩

/-- Canonical binary encoding of a `MatrixSubspaceInstance K` given an encoding of `K`. -/
@[expose] def encMatrixSubspaceInstance {K : Type} (encK : K ↪ List Bool) :
    MatrixSubspaceInstance K ↪ List Bool :=
  let encBody := Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat encK))))
  ⟨fun I => encBody (I.dim, I.constraints), fun I J h => by
    have hpair := encBody.injective h
    exact MatrixSubspaceInstance.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)⟩

/-- The promise problem **GapMinRank** over a field `K` with gap function `γ : ℕ → ℝ`:
* YES: $\mathrm{minrank}(\mathcal{L}) = 1$,
* NO: $\mathrm{minrank}(\mathcal{L}) > \gamma(N)$ (and $1 \le \gamma(N)$, ensuring
  disjointness for all `γ`). -/
@[expose] def gapMinRank (K : Type) [Field K] (γ : ℕ → ℝ) :
    Cslib.Complexity.PromiseProblem (MatrixSubspaceInstance K) where
  yes := {I | minRank I.subspace = 1}
  no := {I | 1 ≤ γ I.dim ∧ ∀ A ∈ I.subspace, A ≠ 0 → γ I.dim < (A.rank : ℝ)}
  disjoint := by
    rw [Set.disjoint_left]
    rintro I hyes ⟨hγ1, hno⟩
    obtain ⟨A, hA, hA0, hr1⟩ := minRank_eq_one_iff.1 hyes
    have hlt := hno A hA hA0
    rw [hr1, Nat.cast_one] at hlt
    linarith

theorem mem_yes_gapMinRank {K : Type} [Field K] {γ : ℕ → ℝ} {I : MatrixSubspaceInstance K} :
    I ∈ (gapMinRank K γ).yes ↔ minRank I.subspace = 1 :=
  Iff.rfl

theorem mem_no_gapMinRank {K : Type} [Field K] {γ : ℕ → ℝ} {I : MatrixSubspaceInstance K} :
    I ∈ (gapMinRank K γ).no ↔
      1 ≤ γ I.dim ∧ ∀ A ∈ I.subspace, A ≠ 0 → γ I.dim < (A.rank : ℝ) :=
  Iff.rfl

/-! ### 5. Squarefree quadratic polynomials and Boolean `QuadEq` over any field -/

/-- A quadratic polynomial over `K` in `ℕ`-indexed variables, written as a constant term, a list
of linear terms `(i, c)`, and a list of quadratic terms `(i, j, c)`. On Boolean assignments
$a \in \{0, 1\}^{\mathbb{N}}$, $a_i^2 = a_i$, so every such polynomial is squarefree on the Boolean
cube. -/
@[ext]
structure SquarefreeQuadPoly (K : Type*) where
  /-- Constant coefficient $c_\emptyset$. -/
  constCoeff : K
  /-- Linear terms `(i, c)` representing $c x_i$. -/
  linTerms : List (ℕ × K)
  /-- Quadratic terms `(i, j, c)` representing $c x_i x_j$. -/
  quadTerms : List (ℕ × ℕ × K)

namespace SquarefreeQuadPoly

/-- Evaluate a `SquarefreeQuadPoly K` at an assignment `a : ℕ → K`. -/
@[expose] def eval {K : Type*} [Semiring K] (f : SquarefreeQuadPoly K) (a : ℕ → K) : K :=
  f.constCoeff +
    (f.linTerms.map fun p => p.2 * a p.1).sum +
    (f.quadTerms.map fun t => t.2.2 * a t.1 * a t.2.1).sum

theorem eval_eq_sum {K : Type*} [Semiring K] (f : SquarefreeQuadPoly K) (a : ℕ → K) :
    f.eval a = f.constCoeff +
      (f.linTerms.map fun p => p.2 * a p.1).sum +
      (f.quadTerms.map fun t => t.2.2 * a t.1 * a t.2.1).sum :=
  rfl

/-- The list of variable indices appearing in `f`. -/
@[expose] def vars {K : Type*} (f : SquarefreeQuadPoly K) : List ℕ :=
  (f.linTerms.map Prod.fst) ++ (f.quadTerms.flatMap fun t => [t.1, t.2.1])

theorem vars_eq_append {K : Type*} (f : SquarefreeQuadPoly K) :
    f.vars = (f.linTerms.map Prod.fst) ++ (f.quadTerms.flatMap fun t => [t.1, t.2.1]) :=
  rfl

/-- Whether every quadratic term `(i, j, c)` has distinct variables `i ≠ j` (strictly
squarefree). -/
@[expose] def IsSquarefree {K : Type*} (f : SquarefreeQuadPoly K) : Prop :=
  ∀ t ∈ f.quadTerms, t.1 ≠ t.2.1

theorem isSquarefree_iff {K : Type*} (f : SquarefreeQuadPoly K) :
    f.IsSquarefree ↔ ∀ t ∈ f.quadTerms, t.1 ≠ t.2.1 :=
  Iff.rfl

/-- The coefficient of a subset `U : Finset ℕ` (with `|U| ≤ 2`) in the squarefree reduction of
`f` modulo $x_i^2 = x_i$. -/
def coeff {K : Type*} [Semiring K] (f : SquarefreeQuadPoly K) (U : Finset ℕ) : K :=
  if U = ∅ then f.constCoeff
  else
    (f.linTerms.map fun p => if ({p.1} : Finset ℕ) = U then p.2 else 0).sum +
    (f.quadTerms.map fun t => if ({t.1, t.2.1} : Finset ℕ) = U then t.2.2 else 0).sum

theorem coeff_empty {K : Type*} [Semiring K] (f : SquarefreeQuadPoly K) :
    f.coeff ∅ = f.constCoeff := by
  simp [coeff]

theorem coeff_of_ne_empty {K : Type*} [Semiring K] (f : SquarefreeQuadPoly K)
    {U : Finset ℕ} (hU : U ≠ ∅) :
    f.coeff U =
      (f.linTerms.map fun p => if ({p.1} : Finset ℕ) = U then p.2 else 0).sum +
      (f.quadTerms.map fun t => if ({t.1, t.2.1} : Finset ℕ) = U then t.2.2 else 0).sum := by
  simp [coeff, hU]

theorem eval_eq_sum_coeff {K : Type*} [CommSemiring K] (f : SquarefreeQuadPoly K)
    {n : ℕ} (hn : ∀ v ∈ f.vars, v < n) {a : ℕ → K} (ha : IsBoolVec a) :
    f.eval a =
      ∑ U ∈ subsetsLE n 2, f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) *
        boolMonomial U (fun i : Fin n => a i.val) := by
  classical
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hsum_single : ∀ (S : Finset (Fin n)) (c : K), S ∈ subsetsLE n 2 →
      ∑ U ∈ subsetsLE n 2, (if S.map emb = U.map emb then c else 0) *
        boolMonomial U (fun i : Fin n => a i.val) =
      c * boolMonomial S (fun i : Fin n => a i.val) := by
    intro S c hS
    rw [Finset.sum_eq_single S]
    · simp
    · intro U _ hUS
      have hne : S.map emb ≠ U.map emb := fun h => hUS ((Finset.map_injective emb h).symm)
      simp [hne]
    · intro hnot; exact False.elim (hnot hS)
  have hconst : ∑ U ∈ subsetsLE n 2, (if U.map emb = ∅ then f.constCoeff else 0) *
      boolMonomial U (fun i : Fin n => a i.val) = f.constCoeff := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp
    · intro U _ hU0
      have hne : U.map emb ≠ ∅ := by simpa using hU0
      simp [hne]
    · intro hnot; exact False.elim (hnot (empty_mem_subsetsLE n 2))
  have hlin : ∀ l : List (ℕ × K), (∀ p ∈ l, p.1 < n) →
      ∑ U ∈ subsetsLE n 2,
        (l.map fun p => if ({p.1} : Finset ℕ) = U.map emb then p.2 else 0).sum *
          boolMonomial U (fun i : Fin n => a i.val) =
      (l.map fun p => p.2 * a p.1).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
      congr 1
      have hp : p.1 < n := hl p (List.mem_cons_self ..)
      let S : Finset (Fin n) := {⟨p.1, hp⟩}
      have hSm : S.map emb = {p.1} := by simp [S, emb]
      have hSmem : S ∈ subsetsLE n 2 := by simp [subsetsLE, S]
      simpa [hSm, S] using hsum_single S p.2 hSmem
  have hquad : ∀ l : List (ℕ × ℕ × K), (∀ t ∈ l, t.1 < n ∧ t.2.1 < n) →
      ∑ U ∈ subsetsLE n 2,
        (l.map fun t => if ({t.1, t.2.1} : Finset ℕ) = U.map emb then t.2.2 else 0).sum *
          boolMonomial U (fun i : Fin n => a i.val) =
      (l.map fun t => t.2.2 * a t.1 * a t.2.1).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
      congr 1
      obtain ⟨h1, h2⟩ := hl t (List.mem_cons_self ..)
      let S : Finset (Fin n) := {⟨t.1, h1⟩, ⟨t.2.1, h2⟩}
      have hSm : S.map emb = {t.1, t.2.1} := by simp [S, emb]
      have hSmem : S ∈ subsetsLE n 2 := by
        rw [mem_subsetsLE]
        exact Finset.card_le_two
      have hmon : boolMonomial S (fun i : Fin n => a i.val) = a t.1 * a t.2.1 := by
        by_cases h12 : t.1 = t.2.1
        · have hS1 : S = {⟨t.1, h1⟩} := by
            ext x; simp [S, Fin.ext_iff, h12]
          rw [hS1, boolMonomial_singleton, ← h12, ha.mul_self t.1]
        · have hne : (⟨t.1, h1⟩ : Fin n) ≠ ⟨t.2.1, h2⟩ := fun h => h12 (congrArg Fin.val h)
          simp [S, boolMonomial, Finset.prod_pair hne]
      simpa [hSm, hmon, mul_assoc] using hsum_single S t.2.2 hSmem
  have hlin_b : ∀ p ∈ f.linTerms, p.1 < n := fun p hp =>
    hn p.1 (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
  have hquad_b : ∀ t ∈ f.quadTerms, t.1 < n ∧ t.2.1 < n := fun t ht =>
    ⟨hn t.1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)),
     hn t.2.1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩))⟩
  have hsplit : ∀ U ∈ subsetsLE n 2,
      f.coeff (U.map emb) * boolMonomial U (fun i : Fin n => a i.val) =
      (if U.map emb = ∅ then f.constCoeff else 0) * boolMonomial U (fun i : Fin n => a i.val) +
      ((f.linTerms.map fun p => if ({p.1} : Finset ℕ) = U.map emb then p.2 else 0).sum *
          boolMonomial U (fun i : Fin n => a i.val) +
       (f.quadTerms.map fun t => if ({t.1, t.2.1} : Finset ℕ) = U.map emb then t.2.2 else 0).sum *
          boolMonomial U (fun i : Fin n => a i.val)) := by
    intro U _
    by_cases hU0 : U.map emb = ∅
    · simp [coeff, hU0]
    · simp only [coeff, ite_eq_right hU0, zero_mul, zero_add, add_mul]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hconst, hlin f.linTerms hlin_b, hquad f.quadTerms hquad_b, eval, add_assoc]

end SquarefreeQuadPoly

/-- A system of squarefree quadratic polynomials over `K`. -/
abbrev BoolQuadSystem (K : Type*) := List (SquarefreeQuadPoly K)

namespace BoolQuadSystem

/-- A Boolean assignment satisfies `F` if every polynomial in `F` evaluates to `0` on it. -/
@[expose] def Holds {K : Type*} [Semiring K] (F : BoolQuadSystem K) (a : ℕ → K) : Prop :=
  IsBoolVec a ∧ ∀ f ∈ F, f.eval a = 0

/-- A Boolean `QuadEq` system is satisfiable if it has a Boolean satisfying assignment and every
equation is squarefree. -/
@[expose] def Satisfiable {K : Type*} [Semiring K] (F : BoolQuadSystem K) : Prop :=
  (∀ f ∈ F, f.IsSquarefree) ∧ ∃ a : ℕ → K, F.Holds a

/-- The variable bound `1 + max var` of a `BoolQuadSystem K` (guaranteed strictly larger than
every variable index occurring in `F`). -/
@[expose] def varBound {K : Type*} (F : BoolQuadSystem K) : ℕ :=
  ((F.flatMap SquarefreeQuadPoly.vars).foldr max 0) + 1

theorem lt_varBound_of_mem {K : Type*} {F : BoolQuadSystem K} {f : SquarefreeQuadPoly K}
    (hf : f ∈ F) {v : ℕ} (hv : v ∈ f.vars) : v < F.varBound := by
  have hmem : v ∈ F.flatMap SquarefreeQuadPoly.vars := List.mem_flatMap.2 ⟨f, hf, hv⟩
  have hle : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro _ hx; simp at hx
    | cons a ls ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih x hx).trans (le_max_right _ _)
  exact Nat.lt_succ_of_le (hle _ v hmem)

end BoolQuadSystem

/-- The decision problem **Boolean QuadEq** over a field `K`: satisfiable squarefree quadratic
systems over `K`. -/
@[expose] def BoolQuadEq (K : Type*) [Semiring K] : Set (BoolQuadSystem K) :=
  {F | F.Satisfiable}

/-- Binary encoding of a `SquarefreeQuadPoly K`. -/
@[expose] def encSquarefreeQuadPoly {K : Type} (encK : K ↪ List Bool) :
    SquarefreeQuadPoly K ↪ List Bool :=
  let encBody := Turing.MultiTapeTM.encPair encK
    (Turing.MultiTapeTM.encPair
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat encK))
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat encK))))
  ⟨fun f => encBody (f.constCoeff, (f.linTerms, f.quadTerms)), fun f g h => by
    have hp := encBody.injective h
    exact SquarefreeQuadPoly.ext (congrArg Prod.fst hp)
      (congrArg (fun x => x.2.1) hp) (congrArg (fun x => x.2.2) hp)⟩

/-- Binary encoding of a `BoolQuadSystem K`. -/
@[expose] def encBoolQuadSystem {K : Type} (encK : K ↪ List Bool) :
    BoolQuadSystem K ↪ List Bool :=
  Turing.MultiTapeTM.encList (encSquarefreeQuadPoly encK)

theorem encBoolQuadSystem_eq_encList {K : Type} (encK : K ↪ List Bool) (F : BoolQuadSystem K) :
    encBoolQuadSystem encK F = Turing.MultiTapeTM.encList (encSquarefreeQuadPoly encK) F :=
  rfl

end Papers.arxiv_2605_11545
