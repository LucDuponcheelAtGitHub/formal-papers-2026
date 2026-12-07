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

public import PaperLib.Order.Lattice.ModularHeightTwo
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Atoms
public import Mathlib.Order.Grade
public import Mathlib.Order.JordanHolder
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.ModularLattice
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span

import PaperLib.Order.Lattice.ModularIntervalLength
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Diamond Product, Creation Operators, and Lattice Hamiltonian

This module formalizes Sections 2 and 3 of Thomas Sinclair,
"An operator-theory construction on geometric lattices" (`arXiv:2603.24949v2`) in Lean with
standard axioms:

1. **Rank grading on finite bounded upper-modular lattices**: height finiteness, Jordan-Hoelder
   invariance of covering chains, strict monotonicity, covering characterization, atom rank, and
   agreement with any `GradeMinOrder Nat L`.
2. **Lattice Hilbert space and the diamond product**: orthonormal basis `basisVec` in
   `EuclideanSpace R L`, commutative unital bilinear diamond product `diamondProd`,
   associativity on finite distributive and modular lattices, the squarefree polynomial algebra
   equivalence on Boolean lattices `Finset (Fin n)`, the diamond product table on $M_3$, and
   nonassociativity on general finite geometric lattices witnessed by the rank-3 uniform matroid
   lattice $U_{3,4}$.
3. **Creation operators, lattice Hamiltonian, and rank grading**: creation operators
   `creationOp a`, explicit adjoint formula, self-adjoint Hamiltonian `hamiltonian L`, rank
   subspaces $V_k$ forming an orthogonal internal direct sum, rank-raising and rank-lowering
   bounds, step/parity vanishing for powers of $H$, and vanishing of odd vacuum moments.

## Main declarations

- `rk`, `latticeRank`, `rk_covBy`, `covBy_iff_lt_and_rk_eq`, `rk_of_isAtom`, `rk_eq_grade`
- `basisVec`, `diamondProd`, `diamondProd_basisVec`, `diamondProd_comm`,
  `diamondProd_bot_left`, `diamondProd_bot_right`
- `diamondProd_assoc_of_distrib`, `squarefreeIdeal`, `booleanSquarefreeEquiv`,
  `diamondProd_assoc_of_isModularLattice`, `UniformMatroid34`, `diamondProd_not_assoc`
- `atomsFinset`, `creationOp`, `adjoint_creationOp_basisVec`, `atomHamiltonian`, `hamiltonian`,
  `isSymmetric_hamiltonian`, `hamiltonian_eq_half_sum_creationOp`
- `rankLayer`, `rankSubspace`, `intRankSubspace`, `orthogonalFamily_rankSubspace`,
  `directSum_isInternal_rankSubspace`, `mem_rankSubspace_iff`
- `creationOp_basisVec_eq_zero_or_rk_eq`, `map_creationOp_rankSubspace_le`,
  `map_adjoint_creationOp_intRankSubspace_le`, `map_hamiltonian_intRankSubspace_le`,
  `inner_hamiltonian_pow_eq_zero_of_natAbs_gt`, `inner_hamiltonian_pow_eq_zero_of_odd_sub`,
  `vacuum_odd_moment_eq_zero`

## Source correspondence

- Notation & rank grading (`jacobi-v1.tex`, lines 132-136): `rk`, `latticeRank`, `rk_covBy`,
  `rk_of_isAtom`, `exists_rk_eq`, `rk_eq_grade`.
- Definition 2.2 & Remark 2.3 (`jacobi-v1.tex`, lines 139-158): `basisVec`, `diamondProd`,
  `diamondProd_basisVec`, `diamondProd_comm`, `diamondProd_bot_left`, `diamondProd_bot_right`.
- Example 2.4 (`jacobi-v1.tex`, lines 160-166): `diamondProd_assoc_of_distrib`, `squarefreeIdeal`,
  `booleanSquarefreeEquiv`, `booleanSquarefreeEquiv_diamondProd`.
- Example 2.5 (`jacobi-v1.tex`, lines 168-185): `instFintypeModularM`, `instIsAtomisticModularM`,
  `diamondProd_table_modularM_three`.
- Proposition 2.6 (`jacobi-v1.tex`, lines 187-201): `diamondProd_assoc_modularM`,
  `diamondProd_assoc_of_isModularLattice`, `UniformMatroid34`, `diamondProd_not_assoc`.
- Definitions 3.1-3.4 (`jacobi-v1.tex`, lines 211-256): `atomsFinset`, `creationOp`,
  `adjoint_creationOp_basisVec`, `atomHamiltonian`, `hamiltonian`, `isSymmetric_hamiltonian`,
  `rankLayer`, `rankSubspace`, `intRankSubspace`, `directSum_isInternal_rankSubspace`.
- Lemma 3.5, Corollary 3.6 & Remark 3.7 (`jacobi-v1.tex`, lines 258-294):
  `creationOp_basisVec_eq_zero_or_rk_eq`, `map_creationOp_rankSubspace_le`,
  `map_adjoint_creationOp_intRankSubspace_le`, `map_hamiltonian_intRankSubspace_le`,
  `inner_hamiltonian_pow_eq_zero_of_natAbs_gt`, `inner_hamiltonian_pow_eq_zero_of_odd_sub`,
  `vacuum_odd_moment_eq_zero`.

## Formalization Notes

- **Proposition 2.6 proof (`jacobi-v1.tex`, `arXiv:2603.24949v2`, lines 191-201)**: The source
  proof computes $(a \diamond a) \diamond b = 0 \diamond b = b$ in $M_3$ (`ModularM (Fin 3)`),
  conflating the zero vector $0 \in \mathbb{R}[M_3]$ produced by $e_a \diamond e_a = 0$ with the
  basis vector $e_{\bot}$ of the lattice bottom $\bot \in M_3$. By bilinearity of $\diamond$,
  $(e_a \diamond e_a) \diamond e_b = 0 \diamond e_b = 0 = e_a \diamond (e_a \diamond e_b)$. More
  generally, `diamondProd` is associative on $\mathbb{R}[M_3]$ (`diamondProd_assoc_modularM`) and
  on $\mathbb{R}[L]$ for every finite modular lattice $L$ (`diamondProd_assoc_of_isModularLattice`).
  The statement of Proposition 2.6 ("The diamond product is generally nonassociative") remains
  true on non-modular finite geometric lattices of rank $\ge 3$, formalized here via
  `diamondProd_not_assoc` on the rank-$3$ uniform matroid lattice `UniformMatroid34` ($U_{3,4}$).
-/

@[expose] public section

namespace Papers.arxiv_2603_24949

/-! ### 1. Rank Grading on Finite Bounded Upper-Modular Lattices -/

section RankGrading

/-- Rank of an element `x` in a preorder, defined as the `Nat` value of `Order.height x`. -/
noncomputable def rk {L : Type*} [Preorder L] (x : L) : ℕ :=
  (Order.height x).toNat

/-- Rank of a finite-height preorder with top element, defined as `rk (⊤ : L)`. -/
noncomputable def latticeRank (L : Type*) [Preorder L] [OrderTop L] : ℕ :=
  rk (⊤ : L)

/-- Definitional formula for `rk`. -/
lemma rk_def {L : Type*} [Preorder L] (x : L) : rk x = (Order.height x).toNat :=
  rfl

/-- Definitional formula for `latticeRank`. -/
lemma latticeRank_def (L : Type*) [Preorder L] [OrderTop L] : latticeRank L = rk (⊤ : L) :=
  rfl

/-- In a finite preorder, every element has finite `Order.height`. -/
theorem height_ne_top {L : Type*} [Preorder L] [Finite L] (x : L) : Order.height x ≠ ⊤ := by
  have _ := Fintype.ofFinite L
  have hle : Order.height x ≤ (Fintype.card L : ℕ∞) := by
    rw [Order.height_le_iff]
    intro p _
    have hcard := Fintype.card_le_of_injective p p.strictMono.injective
    simp only [Fintype.card_fin] at hcard
    exact_mod_cast Nat.le_of_succ_le hcard
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- Coercing `rk x` to `ℕ∞` recovers `Order.height x` when `L` is finite. -/
lemma coe_rk {L : Type*} [Preorder L] [Finite L] (x : L) : (rk x : ℕ∞) = Order.height x :=
  ENat.natCast_toNat (height_ne_top x)

/-- The bottom element has rank `0`. -/
@[simp, grind =]
theorem rk_bot {L : Type*} [Preorder L] [OrderBot L] : rk (⊥ : L) = 0 := by
  simp [rk_def]

/-- In a finite preorder, `rk` is strictly monotone. -/
theorem rk_strictMono {L : Type*} [Preorder L] [Finite L] : StrictMono (rk : L → ℕ) := by
  intro x y hxy
  rw [← ENat.natCast_lt_natCast, coe_rk, coe_rk]
  exact Order.height_strictMono hxy (lt_top_iff_ne_top.mpr (height_ne_top x))

/-- In a finite preorder, `rk` is monotone. -/
theorem rk_mono {L : Type*} [Preorder L] [Finite L] : Monotone (rk : L → ℕ) := by
  intro x y hxy
  rw [← Nat.cast_le (α := ℕ∞), coe_rk, coe_rk]
  exact Order.height_mono hxy

/-- In a finite partial order with bottom, `rk x = 0 ↔ x = ⊥`. -/
@[simp, grind =]
theorem rk_eq_zero_iff {L : Type*} [PartialOrder L] [OrderBot L] [Finite L] {x : L} :
    rk x = 0 ↔ x = ⊥ := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ rk_bot⟩
  by_contra hne
  have hrk : 0 < rk x := rk_bot (L := L) ▸ rk_strictMono (bot_lt_iff_ne_bot.mpr hne)
  omega

private theorem exists_covBy_chain_of_eq_rk {L : Type*} [PartialOrder L] [OrderBot L] [Finite L]
    (x : L) :
    ∃ t : RelSeries {(a, b) : L × L | a ⋖ b}, t.head = ⊥ ∧ t.last = x ∧ t.length = rk x := by
  obtain ⟨p, hp_last, hp_len⟩ := Order.exists_series_of_height_eq_coe x (coe_rk x).symm
  obtain ⟨t, i, hti, _, hi_last⟩ := p.exists_relSeries_covBy
  have ht_last : t.last = x := by
    calc
      t.last = t (i (.last _)) := by rw [hi_last]; rfl
      _ = p.last := congr_fun hti (.last _)
      _ = x := hp_last
  have ht_le : t.length ≤ rk x := by
    have hlt := Order.length_le_height (p := t.map ⟨id, fun h ↦ h.lt⟩) ht_last.le
    rw [← coe_rk] at hlt
    exact_mod_cast hlt
  have hp_le : p.length ≤ t.length := by
    have hcard := Fintype.card_le_of_embedding i
    simp only [Fintype.card_fin] at hcard
    omega
  have ht_len : t.length = rk x := le_antisymm ht_le (hp_len ▸ hp_le)
  have ht_head : t.head = ⊥ := by
    by_contra hne
    let t' : LTSeries L := (t.map ⟨id, fun h ↦ h.lt⟩).cons ⊥ (bot_lt_iff_ne_bot.mpr hne)
    have hle := Order.length_le_height (p := t') (by simpa [t'] using ht_last.le)
    rw [← coe_rk] at hle
    have hle' : t.length + 1 ≤ rk x := by
      exact_mod_cast (by simpa [t'] using hle : ((t.length + 1 : ℕ) : ℕ∞) ≤ (rk x : ℕ∞))
    omega
  exact ⟨t, ht_head, ht_last, ht_len⟩

private theorem covBy_chain_length_eq_rk {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [IsUpperModularLattice L] (x : L) (r : RelSeries {(a, b) : L × L | a ⋖ b})
    (hhead : r.head = ⊥) (hlast : r.last = x) : r.length = rk x := by
  obtain ⟨t, ht_head, ht_last, ht_len⟩ := exists_covBy_chain_of_eq_rk x
  let f : SetRel.Hom (SetRel.inv {(a, b) : L × L | a ⋖ b}) {(a, b) : Lᵒᵈ × Lᵒᵈ | a ⋖ b} :=
    ⟨OrderDual.toDual, fun h ↦ toDual_covBy_toDual_iff.mpr h⟩
  let rDual : CompositionSeries Lᵒᵈ := r.reverse.map f
  let tDual : CompositionSeries Lᵒᵈ := t.reverse.map f
  have h_hd : rDual.head = tDual.head := by simp [rDual, tDual, hlast, ht_last]
  have h_lt : rDual.last = tDual.last := by simp [rDual, tDual, hhead, ht_head]
  have heq := (CompositionSeries.jordan_holder rDual tDual h_hd h_lt).length_eq
  simpa [rDual, tDual, ht_len] using heq

/-- In a finite bounded upper-modular lattice, covering increases rank by `1`. -/
theorem rk_covBy {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] [IsUpperModularLattice L]
    {x y : L} (h : x ⋖ y) : rk y = rk x + 1 := by
  obtain ⟨t, ht_head, ht_last, ht_len⟩ := exists_covBy_chain_of_eq_rk x
  let t' : RelSeries {(a, b) : L × L | a ⋖ b} := t.snoc y (by simpa [ht_last] using h)
  have hlen := covBy_chain_length_eq_rk y t' (by simpa [t'] using ht_head) (by simp [t'])
  simpa [t', ht_len] using hlen.symm

/-- Covering characterization in a finite bounded upper-modular lattice via rank increment `1`. -/
theorem covBy_iff_lt_and_rk_eq {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [IsUpperModularLattice L] {x y : L} : x ⋖ y ↔ x < y ∧ rk y = rk x + 1 := by
  refine ⟨fun h ↦ ⟨h.lt, rk_covBy h⟩, fun ⟨hxy, hrk⟩ ↦ ⟨hxy, fun z hxz hzy ↦ ?_⟩⟩
  have h1 : rk x < rk z := rk_strictMono hxz
  have h2 : rk z < rk y := rk_strictMono hzy
  omega

/-- Every atom in a finite bounded upper-modular lattice has rank `1`. -/
@[simp, grind =]
theorem rk_of_isAtom {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] [IsUpperModularLattice L]
    {a : L} (ha : IsAtom a) : rk a = 1 := by
  simpa using rk_covBy ha.bot_covBy

/-- Every element has rank at most `latticeRank L`. -/
theorem rk_le_latticeRank {L : Type*} [PartialOrder L] [OrderTop L] [Finite L] (x : L) :
    rk x ≤ latticeRank L :=
  rk_mono (le_top : x ≤ ⊤)

/-- In a finite bounded lattice, `rk x = latticeRank L ↔ x = ⊤`. -/
@[simp, grind =]
theorem rk_eq_latticeRank_iff {L : Type*} [PartialOrder L] [OrderTop L] [Finite L] {x : L} :
    rk x = latticeRank L ↔ x = ⊤ := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ rfl⟩
  by_contra hne
  have hrk : rk x < latticeRank L := rk_strictMono (lt_top_iff_ne_top.mpr hne)
  omega

/-- Every rank `k ≤ latticeRank L` is attained by some element of a finite bounded
upper-modular lattice. -/
theorem exists_rk_eq {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] [IsUpperModularLattice L]
    {k : ℕ} (hk : k ≤ latticeRank L) : ∃ x : L, rk x = k := by
  rw [latticeRank_def] at hk
  obtain ⟨t, ht_head, _, ht_len⟩ := exists_covBy_chain_of_eq_rk (⊤ : L)
  let idx : Fin (t.length + 1) := ⟨k, by omega⟩
  refine ⟨t idx, ?_⟩
  let s : RelSeries {(a, b) : L × L | a ⋖ b} := t.take idx
  have hs_len := covBy_chain_length_eq_rk (t idx) s (by simpa [s] using ht_head) (by simp [s])
  simpa [s, idx] using hs_len.symm

/-- On any finite bounded lattice equipped with a `GradeMinOrder ℕ L`, `rk` agrees with
`grade ℕ`. -/
theorem rk_eq_grade {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [GradeMinOrder ℕ L] (x : L) : rk x = grade ℕ x := by
  obtain ⟨t, ht_head, ht_last, ht_len⟩ := exists_covBy_chain_of_eq_rk x
  have h_idx : ∀ i : Fin (t.length + 1), grade ℕ (t i) = i.val := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      change grade ℕ t.head = 0
      rw [ht_head, grade_bot]
      rfl
    | succ j ih =>
      have hj : j < t.length + 1 := Nat.lt_of_succ_lt hi
      have hcov_nat : grade ℕ (t ⟨j, hj⟩) ⋖ grade ℕ (t ⟨j + 1, hi⟩) :=
        CovBy.grade ℕ (t.step ⟨j, by omega⟩)
      have hsucc : grade ℕ (t ⟨j + 1, hi⟩) = grade ℕ (t ⟨j, hj⟩) + 1 := by
        by_contra hne
        have hlt := hcov_nat.lt
        exact hcov_nat.2 (by omega : grade ℕ (t ⟨j, hj⟩) < grade ℕ (t ⟨j, hj⟩) + 1)
          (by omega : grade ℕ (t ⟨j, hj⟩) + 1 < grade ℕ (t ⟨j + 1, hi⟩))
      rw [hsucc, ih hj]
  have hlast := h_idx (Fin.last t.length)
  change grade ℕ t.last = t.length at hlast
  rw [ht_last, ht_len] at hlast
  exact hlast.symm

end RankGrading

/-! ### 2. Lattice Hilbert Space and the Diamond Product -/

section DiamondProduct

/-- Standard basis vector $e_x \in \mathbb{R}[L]$ corresponding to $x \in L$. -/
noncomputable def basisVec {L : Type*} [Fintype L] (x : L) : EuclideanSpace ℝ L :=
  EuclideanSpace.basisFun L ℝ x

/-- Definitional formula for `basisVec` as `EuclideanSpace.single x 1`. -/
lemma basisVec_def {L : Type*} [Fintype L] (x : L) :
    basisVec x = let _ := Classical.decEq L; EuclideanSpace.single x 1 := by
  classical
  exact EuclideanSpace.basisFun_apply L ℝ x

/-- Coordinate formula for `basisVec x` at `y`. -/
lemma basisVec_apply {L : Type*} [Fintype L] (x y : L) :
    (basisVec x).ofLp y = @ite _ (y = x) (Classical.propDecidable _) 1 0 := by
  classical
  rw [basisVec_def]
  simp

/-- The lattice basis vectors are orthonormal: $\langle e_x, e_y \rangle = \delta_{x,y}$. -/
@[simp, grind =]
theorem inner_basisVec {L : Type*} [Fintype L] (x y : L) :
    inner ℝ (basisVec x) (basisVec y) = @ite _ (x = y) (Classical.propDecidable _) 1 0 := by
  classical
  simpa [basisVec] using (orthonormal_iff_ite.mp (EuclideanSpace.basisFun L ℝ).orthonormal) x y

/-- Every basis vector `basisVec x` has unit norm. -/
@[simp]
theorem norm_basisVec {L : Type*} [Fintype L] (x : L) : ‖basisVec x‖ = 1 :=
  (EuclideanSpace.basisFun L ℝ).orthonormal.1 x

/-- Every basis vector `basisVec x` is nonzero. -/
theorem basisVec_ne_zero {L : Type*} [Fintype L] (x : L) : basisVec x ≠ 0 := by
  intro h
  have hnorm := norm_basisVec x
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The map `x ↦ basisVec x` is injective. -/
theorem basisVec_injective {L : Type*} [Fintype L] : Function.Injective (basisVec (L := L)) := by
  intro x y h
  have hinner := congrArg (fun v ↦ inner ℝ (basisVec x) v) h
  classical
  simpa [inner_basisVec] using hinner

/-- Coordinate of `v` at `x` equals the inner product $\langle e_x, v \rangle$. -/
lemma ofLp_eq_inner_basisVec {L : Type*} [Fintype L] (v : EuclideanSpace ℝ L) (x : L) :
    v.ofLp x = inner ℝ (basisVec x) v :=
  (EuclideanSpace.basisFun_inner L ℝ v x).symm

/-- Every vector in $\mathbb{R}[L]$ expands in the orthonormal basis `{basisVec x}`. -/
theorem sum_inner_basisVec {L : Type*} [Fintype L] (v : EuclideanSpace ℝ L) :
    ∑ x : L, inner ℝ (basisVec x) v • basisVec x = v := by
  simpa [basisVec] using (EuclideanSpace.basisFun L ℝ).sum_repr' v

private lemma linearMap_ext_basisVec {L E : Type*} [Fintype L] [AddCommGroup E] [Module ℝ E]
    {f g : EuclideanSpace ℝ L →ₗ[ℝ] E} (h : ∀ x : L, f (basisVec x) = g (basisVec x)) :
    f = g := by
  ext v
  rw [← sum_inner_basisVec v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, h x]

/-- The diamond product $\diamond : \mathbb{R}[L] \times \mathbb{R}[L] \to \mathbb{R}[L]$ on a
finite bounded lattice, sending $(e_x, e_y)$ to $e_{x \vee y}$ if $x \wedge y = \bot$ and $0$
otherwise. -/
noncomputable def diamondProd {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] :
    EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L := by
  classical
  refine LinearMap.mk₂ ℝ (fun u v ↦ ∑ x : L, ∑ y : L,
    (u.ofLp x * v.ofLp y) • if x ⊓ y = ⊥ then basisVec (x ⊔ y) else 0) ?_ ?_ ?_ ?_
  · intro u₁ u₂ v; simp only [PiLp.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  · intro c u v; simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← smul_smul, ← Finset.smul_sum]
  · intro u v₁ v₂; simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  · intro c u v
    simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm, ← smul_smul, ← Finset.smul_sum]

/-- Definitional expansion of `diamondProd`. -/
lemma diamondProd_def {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (u v : EuclideanSpace ℝ L) :
    diamondProd u v = ∑ x : L, ∑ y : L,
      (u.ofLp x * v.ofLp y) • @ite _ (x ⊓ y = ⊥) (Classical.propDecidable _) (basisVec (x ⊔ y)) 0 :=
  by
  classical
  rfl

/-- Evaluation of `diamondProd` on basis vectors. -/
@[simp, grind =]
theorem diamondProd_basisVec {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] (x y : L) :
    diamondProd (basisVec x) (basisVec y) =
      @ite _ (x ⊓ y = ⊥) (Classical.propDecidable _) (basisVec (x ⊔ y)) 0 := by
  classical
  rw [diamondProd_def, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · simp [basisVec_apply]
  · intro y' _ hy'; simp [basisVec_apply, hy']
  · simp
  · intro x' _ hx'; simp [basisVec_apply, hx']
  · simp

/-- Coordinate formula for `diamondProd u v`. -/
theorem ofLp_diamondProd {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (u v : EuclideanSpace ℝ L) (z : L) :
    (diamondProd u v).ofLp z = ∑ x : L, ∑ y : L,
      @ite _ (x ⊓ y = ⊥ ∧ x ⊔ y = z) (Classical.propDecidable _) (u.ofLp x * v.ofLp y) 0 := by
  classical
  rw [ofLp_eq_inner_basisVec, diamondProd_def, inner_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [inner_smul_right]
  split_ifs with hxy hsup <;> simp_all [inner_basisVec, eq_comm]

/-- The diamond product is commutative. -/
theorem diamondProd_comm {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (u v : EuclideanSpace ℝ L) : diamondProd u v = diamondProd v u := by
  have h1 : ∀ x : L, diamondProd (basisVec x) = diamondProd.flip (basisVec x) := by
    intro x
    refine linearMap_ext_basisVec fun y ↦ ?_
    simp only [diamondProd_basisVec, LinearMap.flip_apply]
    rw [inf_comm x y, sup_comm x y]
  exact congrArg (fun F ↦ F u v) (linearMap_ext_basisVec h1)

/-- The bottom basis vector `basisVec ⊥` is a left multiplicative unit for `diamondProd`. -/
@[simp, grind =]
theorem diamondProd_bot_left {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (u : EuclideanSpace ℝ L) : diamondProd (basisVec (⊥ : L)) u = u := by
  have h : diamondProd (basisVec (⊥ : L)) = LinearMap.id :=
    linearMap_ext_basisVec fun x ↦ by simp [diamondProd_basisVec]
  exact congrArg (fun f ↦ f u) h

/-- The bottom basis vector `basisVec ⊥` is a right multiplicative unit for `diamondProd`. -/
@[simp, grind =]
theorem diamondProd_bot_right {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (u : EuclideanSpace ℝ L) : diamondProd u (basisVec (⊥ : L)) = u := by
  rw [diamondProd_comm, diamondProd_bot_left]

private lemma diamondProd_assoc_of_basisVec {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (hxyz : ∀ x y z : L,
      diamondProd (diamondProd (basisVec x) (basisVec y)) (basisVec z) =
        diamondProd (basisVec x) (diamondProd (basisVec y) (basisVec z)))
    (u v w : EuclideanSpace ℝ L) :
    diamondProd (diamondProd u v) w = diamondProd u (diamondProd v w) := by
  have h1 : ∀ x y : L, diamondProd (diamondProd (basisVec x) (basisVec y)) w =
      diamondProd (basisVec x) (diamondProd (basisVec y) w) := by
    intro x y
    have hf : (diamondProd (diamondProd (basisVec x) (basisVec y))) =
        (diamondProd (basisVec x)).comp (diamondProd (basisVec y)) :=
      linearMap_ext_basisVec (hxyz x y)
    exact congrArg (fun f ↦ f w) hf
  have h2 : ∀ x : L, diamondProd (diamondProd (basisVec x) v) w =
      diamondProd (basisVec x) (diamondProd v w) := by
    intro x
    have hf : (diamondProd.flip w).comp (diamondProd (basisVec x)) =
        (diamondProd (basisVec x)).comp (diamondProd.flip w) :=
      linearMap_ext_basisVec (h1 x)
    exact congrArg (fun f ↦ f v) hf
  have hf : (diamondProd.flip w).comp (diamondProd.flip v) =
      diamondProd.flip (diamondProd v w) :=
    linearMap_ext_basisVec fun x ↦ by simpa [diamondProd_comm] using h2 x
  simpa [diamondProd_comm] using congrArg (fun f ↦ f u) hf

private lemma diamondProd_assoc_of_cond_iff {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (heqv : ∀ x y z : L,
      (x ⊓ y = ⊥ ∧ (x ⊔ y) ⊓ z = ⊥) ↔ (y ⊓ z = ⊥ ∧ x ⊓ (y ⊔ z) = ⊥))
    (u v w : EuclideanSpace ℝ L) :
    diamondProd (diamondProd u v) w = diamondProd u (diamondProd v w) := by
  refine diamondProd_assoc_of_basisVec (fun x y z ↦ ?_) u v w
  classical
  by_cases h1 : x ⊓ y = ⊥ ∧ (x ⊔ y) ⊓ z = ⊥
  · have h2 := (heqv x y z).mp h1
    simp [diamondProd_basisVec, h1.1, h1.2, h2.1, h2.2, sup_assoc]
  · have h2 : ¬ (y ⊓ z = ⊥ ∧ x ⊓ (y ⊔ z) = ⊥) := fun h ↦ h1 ((heqv x y z).mpr h)
    simp only [diamondProd_basisVec]
    split_ifs <;> simp_all [diamondProd_basisVec]

/-- On any finite bounded distributive lattice, `diamondProd` is associative. -/
theorem diamondProd_assoc_of_distrib {L : Type*} [DistribLattice L] [BoundedOrder L] [Fintype L]
    (u v w : EuclideanSpace ℝ L) :
    diamondProd (diamondProd u v) w = diamondProd u (diamondProd v w) := by
  refine diamondProd_assoc_of_cond_iff (fun x y z ↦ ?_) u v w
  rw [inf_sup_right, inf_sup_left, sup_eq_bot_iff, sup_eq_bot_iff]
  tauto

/-- Ideal $(x_1^2, \dots, x_n^2)$ in $\mathbb{R}[x_1, \dots, x_n]$. -/
noncomputable def squarefreeIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n) ℝ) :=
  Ideal.span (Set.range fun i : Fin n ↦ (MvPolynomial.X i) ^ 2)

private structure BooleanDiamond (n : ℕ) where
  val : EuclideanSpace ℝ (Finset (Fin n))

private noncomputable instance instAddCommGroupBooleanDiamond (n : ℕ) :
    AddCommGroup (BooleanDiamond n) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := congrArg BooleanDiamond.mk (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := congrArg BooleanDiamond.mk (zero_add a.val)
  add_zero a := congrArg BooleanDiamond.mk (add_zero a.val)
  nsmul k a := ⟨k • a.val⟩
  nsmul_zero a := congrArg BooleanDiamond.mk (zero_nsmul a.val)
  nsmul_succ k a := congrArg BooleanDiamond.mk (succ_nsmul a.val k)
  neg a := ⟨-a.val⟩
  zsmul k a := ⟨k • a.val⟩
  zsmul_zero' a := congrArg BooleanDiamond.mk (zero_zsmul a.val)
  zsmul_succ' k a := by
    change BooleanDiamond.mk (((k.succ : ℕ) : ℤ) • a.val) =
      BooleanDiamond.mk (((k : ℕ) : ℤ) • a.val + a.val)
    congr 1
  zsmul_neg' k a := by
    change BooleanDiamond.mk ((Int.negSucc k) • a.val) =
      BooleanDiamond.mk (-(((k.succ : ℕ) : ℤ) • a.val))
    congr 1
  neg_add_cancel a := congrArg BooleanDiamond.mk (neg_add_cancel a.val)
  add_comm a b := congrArg BooleanDiamond.mk (add_comm a.val b.val)

private noncomputable instance instModuleBooleanDiamond (n : ℕ) :
    Module ℝ (BooleanDiamond n) where
  smul c a := ⟨c • a.val⟩
  one_smul a := congrArg BooleanDiamond.mk (one_smul ℝ a.val)
  mul_smul c d a := congrArg BooleanDiamond.mk (mul_smul c d a.val)
  smul_zero c := congrArg BooleanDiamond.mk (smul_zero c)
  smul_add c a b := congrArg BooleanDiamond.mk (smul_add c a.val b.val)
  add_smul c d a := congrArg BooleanDiamond.mk (add_smul c d a.val)
  zero_smul a := congrArg BooleanDiamond.mk (zero_smul ℝ a.val)

private noncomputable instance instCommRingBooleanDiamond (n : ℕ) :
    CommRing (BooleanDiamond n) where
  mul a b := ⟨diamondProd a.val b.val⟩
  mul_assoc a b c := congrArg BooleanDiamond.mk (diamondProd_assoc_of_distrib a.val b.val c.val)
  one := ⟨basisVec (∅ : Finset (Fin n))⟩
  one_mul a := congrArg BooleanDiamond.mk (diamondProd_bot_left a.val)
  mul_one a := congrArg BooleanDiamond.mk (diamondProd_bot_right a.val)
  zero_mul a := congrArg BooleanDiamond.mk (by change diamondProd 0 a.val = 0; simp)
  mul_zero a := congrArg BooleanDiamond.mk (by change diamondProd a.val 0 = 0; simp)
  left_distrib a b c := congrArg BooleanDiamond.mk (map_add (diamondProd a.val) b.val c.val)
  right_distrib a b c := congrArg BooleanDiamond.mk (by
    change diamondProd (a.val + b.val) c.val = diamondProd a.val c.val + diamondProd b.val c.val
    simp [map_add])
  mul_comm a b := congrArg BooleanDiamond.mk (diamondProd_comm a.val b.val)

private noncomputable instance instAlgebraBooleanDiamond (n : ℕ) :
    Algebra ℝ (BooleanDiamond n) :=
  Algebra.ofModule
    (fun r a b ↦ congrArg BooleanDiamond.mk (by
      change diamondProd (r • a.val) b.val = r • diamondProd a.val b.val
      simp [map_smul]))
    (fun r a b ↦ congrArg BooleanDiamond.mk (map_smul (diamondProd a.val) r b.val))

private noncomputable def booleanToSquarefree (n : ℕ) :
    EuclideanSpace ℝ (Finset (Fin n)) →ₗ[ℝ] (MvPolynomial (Fin n) ℝ ⧸ squarefreeIdeal n) where
  toFun v := ∑ S : Finset (Fin n),
    v.ofLp S • ∏ i ∈ S, Ideal.Quotient.mk (squarefreeIdeal n) (MvPolynomial.X i)
  map_add' u v := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma booleanToSquarefree_basisVec (n : ℕ) (S : Finset (Fin n)) :
    booleanToSquarefree n (basisVec S) =
      ∏ i ∈ S, Ideal.Quotient.mk (squarefreeIdeal n) (MvPolynomial.X i) := by
  classical
  change (∑ T : Finset (Fin n),
    (basisVec S).ofLp T • ∏ i ∈ T, Ideal.Quotient.mk (squarefreeIdeal n) (MvPolynomial.X i)) = _
  rw [Finset.sum_eq_single S]
  · simp [basisVec_apply]
  · intro T _ hT; simp [basisVec_apply, hT]
  · simp

private lemma booleanToSquarefree_diamondProd (n : ℕ)
    (u v : EuclideanSpace ℝ (Finset (Fin n))) :
    booleanToSquarefree n (diamondProd u v) =
      booleanToSquarefree n u * booleanToSquarefree n v := by
  have hbasis : ∀ S T : Finset (Fin n),
      booleanToSquarefree n (diamondProd (basisVec S) (basisVec T)) =
        booleanToSquarefree n (basisVec S) * booleanToSquarefree n (basisVec T) := by
    intro S T
    classical
    rw [diamondProd_basisVec]
    split_ifs with hST
    · rw [booleanToSquarefree_basisVec, booleanToSquarefree_basisVec, booleanToSquarefree_basisVec]
      exact Finset.prod_union (Finset.disjoint_iff_inter_eq_empty.mpr hST)
    · rw [map_zero, booleanToSquarefree_basisVec, booleanToSquarefree_basisVec]
      have hnd : ¬ Disjoint S T := by
        simpa [Finset.disjoint_iff_inter_eq_empty] using hST
      obtain ⟨k, hkS, hkT⟩ := Finset.not_disjoint_iff.mp hnd
      let q : Fin n → MvPolynomial (Fin n) ℝ ⧸ squarefreeIdeal n :=
        fun i ↦ Ideal.Quotient.mk (squarefreeIdeal n) (MvPolynomial.X i)
      change 0 = (∏ i ∈ S, q i) * ∏ i ∈ T, q i
      rw [← Finset.mul_prod_erase S q hkS, ← Finset.mul_prod_erase T q hkT, mul_mul_mul_comm]
      have hsq : q k * q k = 0 := by
        simp only [q]
        rw [← sq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨k, rfl⟩
      rw [hsq, zero_mul]
  have huv : ∀ S : Finset (Fin n),
      booleanToSquarefree n (diamondProd (basisVec S) v) =
        booleanToSquarefree n (basisVec S) * booleanToSquarefree n v := fun S ↦
    congrArg (fun g ↦ g v) (linearMap_ext_basisVec (f := (booleanToSquarefree n).comp
      (diamondProd (basisVec S))) (g := LinearMap.mulLeft ℝ (booleanToSquarefree n (basisVec S)) ∘ₗ
      booleanToSquarefree n) fun T ↦ by simpa using hbasis S T)
  have hu : (booleanToSquarefree n).comp (diamondProd.flip v) =
      LinearMap.mulRight ℝ (booleanToSquarefree n v) ∘ₗ booleanToSquarefree n :=
    linearMap_ext_basisVec fun S ↦ by simpa [diamondProd_comm] using huv S
  simpa [diamondProd_comm] using congrArg (fun g ↦ g u) hu

private theorem booleanToSquarefree_bijective (n : ℕ) :
    Function.Bijective (booleanToSquarefree n) := by
  let Φ : BooleanDiamond n →ₐ[ℝ] (MvPolynomial (Fin n) ℝ ⧸ squarefreeIdeal n) :=
    { toFun := fun a ↦ booleanToSquarefree n a.val
      map_one' := by
        change booleanToSquarefree n (basisVec ∅) = 1
        rw [booleanToSquarefree_basisVec, Finset.prod_empty]
      map_mul' := fun a b ↦ booleanToSquarefree_diamondProd n a.val b.val
      map_zero' := map_zero (booleanToSquarefree n)
      map_add' := fun a b ↦ map_add (booleanToSquarefree n) a.val b.val
      commutes' := fun r ↦ by
        change booleanToSquarefree n (r • basisVec (∅ : Finset (Fin n))) = _
        rw [map_smul, booleanToSquarefree_basisVec, Finset.prod_empty, Algebra.smul_def, mul_one] }
  let ψ₀ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] BooleanDiamond n :=
    MvPolynomial.aeval (fun i ↦ ⟨basisVec ({i} : Finset (Fin n))⟩)
  have hker : ∀ p ∈ squarefreeIdeal n, ψ₀ p = 0 := by
    intro p hp
    change p ∈ RingHom.ker ψ₀
    refine (Ideal.span_le.mpr ?_) hp
    rintro _ ⟨i, rfl⟩
    change ψ₀ ((MvPolynomial.X i) ^ 2) = 0
    rw [map_pow, MvPolynomial.aeval_X, sq]
    change (⟨diamondProd (basisVec ({i} : Finset (Fin n)))
      (basisVec ({i} : Finset (Fin n)))⟩ : BooleanDiamond n) = ⟨0⟩
    simp [diamondProd_basisVec]
  let ψ : (MvPolynomial (Fin n) ℝ ⧸ squarefreeIdeal n) →ₐ[ℝ] BooleanDiamond n :=
    Ideal.Quotient.liftₐ (squarefreeIdeal n) ψ₀ hker
  have hψ_mk : ∀ p, ψ (Ideal.Quotient.mk (squarefreeIdeal n) p) = ψ₀ p := fun p ↦
    AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (squarefreeIdeal n) ψ₀ hker) p
  have hright : ∀ y, booleanToSquarefree n (ψ y).val = y := by
    have hcomp : (Φ.comp ψ).comp (Ideal.Quotient.mkₐ ℝ (squarefreeIdeal n)) =
        Ideal.Quotient.mkₐ ℝ (squarefreeIdeal n) := by
      apply MvPolynomial.algHom_ext
      intro i
      change Φ (ψ (Ideal.Quotient.mk (squarefreeIdeal n) (MvPolynomial.X i))) = _
      rw [hψ_mk]
      simp [Φ, ψ₀, booleanToSquarefree_basisVec]
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg (fun f : MvPolynomial (Fin n) ℝ →ₐ[ℝ] _ ↦ f p) hcomp
  have hprod : ∀ S : Finset (Fin n),
      (∏ i ∈ S, (⟨basisVec ({i} : Finset (Fin n))⟩ : BooleanDiamond n)) = ⟨basisVec S⟩ := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert i s his ih =>
      rw [Finset.prod_insert his, ih]
      apply congrArg BooleanDiamond.mk
      have hdisj : ({i} : Finset (Fin n)) ⊓ s = ⊥ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr his)
      simp [diamondProd_basisVec, hdisj, Finset.singleton_union]
  have hleft_basis : ∀ S : Finset (Fin n),
      (ψ (booleanToSquarefree n (basisVec S))).val = basisVec S := by
    intro S
    rw [booleanToSquarefree_basisVec, map_prod]
    have hterm : ∀ i : Fin n,
        ψ (Ideal.Quotient.mk (squarefreeIdeal n) (MvPolynomial.X i)) = ⟨basisVec {i}⟩ := fun i ↦ by
      rw [hψ_mk]
      simp [ψ₀]
    simp_rw [hterm, hprod S]
  have hleft : ∀ v : EuclideanSpace ℝ (Finset (Fin n)),
      (ψ (booleanToSquarefree n v)).val = v := by
    let toVal : BooleanDiamond n →ₗ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
      { toFun := BooleanDiamond.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    intro v
    rw [← sum_inner_basisVec v, map_sum]
    have hsum : (ψ (∑ x : Finset (Fin n),
        booleanToSquarefree n (inner ℝ (basisVec x) v • basisVec x))).val =
        ∑ x : Finset (Fin n),
          inner ℝ (basisVec x) v • (ψ (booleanToSquarefree n (basisVec x))).val := by
      change toVal (ψ _) = _
      simp only [map_sum, map_smul, toVal, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsum]
    exact Finset.sum_congr rfl fun x _ ↦ congrArg (inner ℝ (basisVec x) v • ·) (hleft_basis x)
  refine ⟨fun u v huv ↦ ?_, fun y ↦ ⟨(ψ y).val, hright y⟩⟩
  rw [← hleft u, ← hleft v, huv]

/-- Explicit $\mathbb{R}$-linear equivalence identifying $\mathbb{R}[\mathcal{P}(\mathrm{Fin}\,n)]$
with the squarefree algebra $\mathbb{R}[x_1,\dots,x_n]/(x_1^2,\dots,x_n^2)$. -/
@[no_expose]
noncomputable def booleanSquarefreeEquiv (n : ℕ) :
    EuclideanSpace ℝ (Finset (Fin n)) ≃ₗ[ℝ] (MvPolynomial (Fin n) ℝ ⧸ squarefreeIdeal n) :=
  LinearEquiv.ofBijective (booleanToSquarefree n) (booleanToSquarefree_bijective n)

/-- On basis vectors $e_S$, `booleanSquarefreeEquiv n` returns $\prod_{i \in S} [X_i]$. -/
@[simp, grind =]
theorem booleanSquarefreeEquiv_basisVec (n : ℕ) (S : Finset (Fin n)) :
    booleanSquarefreeEquiv n (basisVec S) =
      ∏ i ∈ S, Ideal.Quotient.mk (squarefreeIdeal n) (MvPolynomial.X i) := by
  simpa [booleanSquarefreeEquiv] using booleanToSquarefree_basisVec n S

/-- The empty-set basis vector maps to `1` under `booleanSquarefreeEquiv n`. -/
@[grind =]
theorem booleanSquarefreeEquiv_empty (n : ℕ) :
    booleanSquarefreeEquiv n (basisVec ∅) = 1 := by
  simp [booleanSquarefreeEquiv_basisVec]

/-- `booleanSquarefreeEquiv n` sends the diamond product to ring multiplication. -/
theorem booleanSquarefreeEquiv_diamondProd (n : ℕ)
    (u v : EuclideanSpace ℝ (Finset (Fin n))) :
    booleanSquarefreeEquiv n (diamondProd u v) =
      booleanSquarefreeEquiv n u * booleanSquarefreeEquiv n v :=
  booleanToSquarefree_diamondProd n u v

/-! ### 2a. Height-Two Modular Lattices $M_3$ and Modular Associativity -/

/-- Scoped `Fintype` instance on `ModularM I` when `I` is finite. -/
scoped instance instFintypeModularM {I : Type*} [Fintype I] : Fintype (ModularM I) :=
  Fintype.ofEquiv (Unit ⊕ I ⊕ Unit)
    { toFun := fun
        | Sum.inl () => .bot
        | Sum.inr (Sum.inl i) => .atom i
        | Sum.inr (Sum.inr ()) => .top
      invFun := fun
        | .bot => Sum.inl ()
        | .atom i => Sum.inr (Sum.inl i)
        | .top => Sum.inr (Sum.inr ())
      left_inv := fun y ↦ by rcases y with ⟨⟩ | (i | ⟨⟩) <;> rfl
      right_inv := fun x ↦ by rcases x with _ | i | _ <;> rfl }

/-- Every `ModularM.atom i` is an atom in `ModularM I`. -/
theorem isAtom_modularM_atom {I : Type*} (i : I) : IsAtom (ModularM.atom i) := by
  refine ⟨(fun h ↦ by cases h), fun x hx ↦ ?_⟩
  rcases ModularM.le_def.mp hx.le with h | h | h
  · exact h
  · cases h
  · exact (hx.ne h).elim

/-- Characterization of atoms in `ModularM I` when `I` is nontrivial. -/
theorem isAtom_modularM_iff {I : Type*} [Nontrivial I] {x : ModularM I} :
    IsAtom x ↔ ∃ i : I, x = ModularM.atom i := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isAtom_modularM_atom i⟩
  rcases x with _ | i | _
  · exact (hx.1 rfl).elim
  · exact ⟨i, rfl⟩
  · obtain ⟨i, _, _⟩ := exists_pair_ne I
    have hbot : ModularM.atom i < (⊤ : ModularM I) := lt_of_le_of_ne le_top (fun h ↦ by cases h)
    have h := hx.2 (ModularM.atom i) hbot
    cases h

/-- Scoped `IsAtomistic` instance on `ModularM I` when `I` is nontrivial (so $M_3$ is a finite
geometric lattice). -/
scoped instance instIsAtomisticModularM {I : Type*} [Nontrivial I] :
    IsAtomistic (ModularM I) where
  isLUB_atoms b := by
    rcases b with _ | i | _
    · exact ⟨∅, isLUB_empty_iff.mpr (fun _ ↦ bot_le), by simp⟩
    · refine ⟨{ModularM.atom i}, isLUB_singleton, fun a ha ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp ha]
      exact isAtom_modularM_atom i
    · obtain ⟨i, j, hij⟩ := exists_pair_ne I
      refine ⟨{ModularM.atom i, ModularM.atom j}, ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩, ?_⟩
      · rw [← ModularM.atom_sup_atom_of_ne hij]
        exact sup_le (hu (by simp)) (hu (by simp))
      · intro a ha
        rcases ha with rfl | rfl <;> exact isAtom_modularM_atom _

/-- In `ModularM I`, any atom has zero diamond square. -/
theorem diamondProd_atom_self_modularM {I : Type*} [Fintype I] (i : I) :
    diamondProd (basisVec (ModularM.atom i)) (basisVec (ModularM.atom i)) = 0 := by
  classical
  simp [diamondProd_basisVec]

/-- In `ModularM I`, distinct atoms multiply to `basisVec ⊤`. -/
theorem diamondProd_atom_ne_modularM {I : Type*} [Fintype I] {i j : I} (hij : i ≠ j) :
    diamondProd (basisVec (ModularM.atom i)) (basisVec (ModularM.atom j)) =
      basisVec (⊤ : ModularM I) := by
  classical
  simp [diamondProd_basisVec, ModularM.atom_inf_atom_of_ne hij, ModularM.atom_sup_atom_of_ne hij]

/-- In `ModularM I`, `basisVec ⊤` annihilates every atom. -/
theorem diamondProd_top_atom_modularM {I : Type*} [Fintype I] (i : I) :
    diamondProd (basisVec (⊤ : ModularM I)) (basisVec (ModularM.atom i)) = 0 := by
  classical
  simp [diamondProd_basisVec]

/-- In `ModularM I`, `basisVec ⊤` annihilates itself. -/
theorem diamondProd_top_top_modularM {I : Type*} [Fintype I] :
    diamondProd (basisVec (⊤ : ModularM I)) (basisVec (⊤ : ModularM I)) = 0 := by
  classical
  simp [diamondProd_basisVec]

/-- Complete diamond product table on $M_3 = \mathrm{ModularM}\,(\mathrm{Fin}\,3)$. -/
theorem diamondProd_table_modularM_three (i j : Fin 3) :
    diamondProd (basisVec (⊥ : ModularM (Fin 3))) (basisVec (ModularM.atom i)) =
      basisVec (ModularM.atom i) ∧
    diamondProd (basisVec (ModularM.atom i)) (basisVec (ModularM.atom i)) = 0 ∧
    (i ≠ j → diamondProd (basisVec (ModularM.atom i)) (basisVec (ModularM.atom j)) =
      basisVec (⊤ : ModularM (Fin 3))) ∧
    diamondProd (basisVec (⊤ : ModularM (Fin 3))) (basisVec (ModularM.atom i)) = 0 ∧
    diamondProd (basisVec (⊤ : ModularM (Fin 3))) (basisVec (⊤ : ModularM (Fin 3))) = 0 :=
  ⟨diamondProd_bot_left _, diamondProd_atom_self_modularM i,
    fun hij ↦ diamondProd_atom_ne_modularM hij,
    diamondProd_top_atom_modularM i, diamondProd_top_top_modularM⟩

private theorem rk_sup_add_rk_inf {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [IsModularLattice L] (x y : L) :
    rk (x ⊔ y) + rk (x ⊓ y) = rk x + rk y := by
  have h := Order.height_sup_add_height_inf x y
  rw [← coe_rk, ← coe_rk, ← coe_rk, ← coe_rk] at h
  exact_mod_cast h

/-- On every finite bounded modular lattice, the diamond product is associative. -/
theorem diamondProd_assoc_of_isModularLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsModularLattice L] (u v w : EuclideanSpace ℝ L) :
    diamondProd (diamondProd u v) w = diamondProd u (diamondProd v w) := by
  have h_eq_iff : ∀ a b : L, a ⊓ b = ⊥ ↔ rk (a ⊔ b) = rk a + rk b := by
    intro a b
    have hg := rk_sup_add_rk_inf a b
    exact ⟨fun hab ↦ by rw [hab, rk_bot, add_zero] at hg; exact hg,
      fun hsup ↦ rk_eq_zero_iff.mp (by omega)⟩
  have h_le : ∀ a b : L, rk (a ⊔ b) ≤ rk a + rk b := by
    intro a b; have := rk_sup_add_rk_inf a b; omega
  refine diamondProd_assoc_of_cond_iff (fun x y z ↦ ?_) u v w
  have hlhs : (x ⊓ y = ⊥ ∧ (x ⊔ y) ⊓ z = ⊥) ↔ rk ((x ⊔ y) ⊔ z) = rk x + rk y + rk z := by
    rw [h_eq_iff x y, h_eq_iff (x ⊔ y) z]
    have h1 := h_le x y; have h2 := h_le (x ⊔ y) z; omega
  have hrhs : (y ⊓ z = ⊥ ∧ x ⊓ (y ⊔ z) = ⊥) ↔ rk (x ⊔ (y ⊔ z)) = rk x + rk y + rk z := by
    rw [h_eq_iff y z, h_eq_iff x (y ⊔ z)]
    have h1 := h_le y z; have h2 := h_le x (y ⊔ z); omega
  rw [hlhs, hrhs, sup_assoc]

/-- On $M_I$ (including $M_3$), `diamondProd` is associative. -/
theorem diamondProd_assoc_modularM {I : Type*} [Fintype I]
    (u v w : EuclideanSpace ℝ (ModularM I)) :
    diamondProd (diamondProd u v) w = diamondProd u (diamondProd v w) :=
  diamondProd_assoc_of_isModularLattice u v w

/-- Explicit evaluation on $M_3 = \mathrm{ModularM}\,(\mathrm{Fin}\,3)$: both parenthesizations of
$(a \diamond a) \diamond b$ and $a \diamond (a \diamond b)$ vanish. -/
theorem modularM_three_double_diamond :
    let a : ModularM (Fin 3) := ModularM.atom 0
    let b : ModularM (Fin 3) := ModularM.atom 1
    diamondProd (diamondProd (basisVec a) (basisVec a)) (basisVec b) = 0 ∧
      diamondProd (basisVec a) (diamondProd (basisVec a) (basisVec b)) = 0 := by
  have hab : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_⟩
  · rw [diamondProd_atom_self_modularM, map_zero, LinearMap.zero_apply]
  · rw [diamondProd_atom_ne_modularM hab, diamondProd_comm]
    exact diamondProd_top_atom_modularM 0

/-! ### 2b. Nonassociativity on General Finite Geometric Lattices ($U_{3,4}$) -/

/-- The rank-$3$ uniform matroid lattice $U_{3,4}$ consisting of subsets of `Fin 4` of cardinality
different from `3`. It is a $12$-element non-modular finite geometric lattice. -/
@[ext]
structure UniformMatroid34 where
  /-- Underlying subset of `Fin 4`. -/
  carrier : Finset (Fin 4)
  /-- Subsets of cardinality `3` are closed up to `Finset.univ`. -/
  card_ne_three : carrier.card ≠ 3
  deriving DecidableEq

/-- Scoped `PartialOrder` instance on `UniformMatroid34`. -/
scoped instance instPartialOrderUniformMatroid34 : PartialOrder UniformMatroid34 where
  le x y := x.carrier ⊆ y.carrier
  le_refl x := Finset.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := UniformMatroid34.ext (Finset.Subset.antisymm h₁ h₂)

/-- Scoped `Fintype` instance on `UniformMatroid34`. -/
scoped instance instFintypeUniformMatroid34 : Fintype UniformMatroid34 :=
  Fintype.ofEquiv { s : Finset (Fin 4) // s.card ≠ 3 }
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun x ↦ ⟨x.carrier, x.card_ne_three⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Scoped `BoundedOrder` instance on `UniformMatroid34`. -/
scoped instance instBoundedOrderUniformMatroid34 : BoundedOrder UniformMatroid34 where
  bot := ⟨∅, by decide⟩
  top := ⟨Finset.univ, by decide⟩
  bot_le x := Finset.empty_subset x.carrier
  le_top x := Finset.subset_univ x.carrier

private lemma eq_univ_of_three_le (x : UniformMatroid34) (hx : 3 ≤ x.carrier.card) :
    x.carrier = Finset.univ := by
  have hle := x.carrier.card_le_univ
  rw [Fintype.card_fin] at hle
  exact Finset.eq_univ_of_card x.carrier (by rw [Fintype.card_fin]; have := x.card_ne_three; omega)

/-- Scoped `Lattice` instance on `UniformMatroid34`. -/
scoped instance instLatticeUniformMatroid34 : Lattice UniformMatroid34 where
  sup x y :=
    ⟨if (x.carrier ∪ y.carrier).card = 3 then Finset.univ else x.carrier ∪ y.carrier,
      by split_ifs with h <;> simp [h]⟩
  le_sup_left x y := by
    change x.carrier ⊆ _
    split_ifs <;> [exact Finset.subset_univ _; exact Finset.subset_union_left]
  le_sup_right x y := by
    change y.carrier ⊆ _
    split_ifs <;> [exact Finset.subset_univ _; exact Finset.subset_union_right]
  sup_le x y z hx hy := by
    change _ ⊆ z.carrier
    split_ifs with hcard
    · rw [eq_univ_of_three_le z (hcard ▸ Finset.card_le_card (Finset.union_subset hx hy))]
    · exact Finset.union_subset hx hy
  inf x y := ⟨x.carrier ∩ y.carrier, by
    intro hcard
    have hx := eq_univ_of_three_le x (hcard ▸ Finset.card_le_card Finset.inter_subset_left)
    have hy := eq_univ_of_three_le y (hcard ▸ Finset.card_le_card Finset.inter_subset_right)
    rw [hx, hy, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hcard
    omega⟩
  inf_le_left x y := Finset.inter_subset_left
  inf_le_right x y := Finset.inter_subset_right
  le_inf x y z hxy hxz := Finset.subset_inter hxy hxz

namespace UniformMatroid34

private lemma lt_def {x y : UniformMatroid34} : x < y ↔ x.carrier ⊂ y.carrier := Iff.rfl

/-- Singleton element `{i}` in `UniformMatroid34`. -/
def atomElem (i : Fin 4) : UniformMatroid34 := ⟨{i}, by simp⟩

/-- Every `atomElem i` is an atom of `UniformMatroid34`. -/
theorem isAtom_atomElem (i : Fin 4) : IsAtom (atomElem i) := by
  refine ⟨fun h ↦ ?_, fun z hz ↦ ?_⟩
  · have hc := congrArg (fun u ↦ u.carrier.card) h
    change (1 : ℕ) = (∅ : Finset (Fin 4)).card at hc
    simp at hc
  · change z.carrier ⊂ {i} at hz
    rw [Finset.ssubset_singleton_iff] at hz
    exact UniformMatroid34.ext hz

end UniformMatroid34

/-- Scoped `IsAtomistic` instance on `UniformMatroid34`. -/
scoped instance instIsAtomisticUniformMatroid34 : IsAtomistic UniformMatroid34 where
  isLUB_atoms b := by
    refine ⟨(fun i ↦ UniformMatroid34.atomElem i) '' (b.carrier : Set (Fin 4)), ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact Finset.singleton_subset_iff.mpr hi
    · intro u hu
      change b.carrier ⊆ u.carrier
      intro i hi
      exact Finset.singleton_subset_iff.mp (hu ⟨i, hi, rfl⟩)
    · rintro _ ⟨i, _, rfl⟩
      exact UniformMatroid34.isAtom_atomElem i

/-- Scoped `IsUpperModularLattice` instance on `UniformMatroid34`. -/
scoped instance instIsUpperModularLatticeUniformMatroid34 :
    IsUpperModularLattice UniformMatroid34 where
  covBy_sup_of_inf_covBy {a b} hcov := by
    have hlt : a ⊓ b < a := hcov.lt
    have hab_not_le : ¬ a ≤ b := fun h ↦ hlt.ne (inf_eq_left.mpr h)
    by_cases ha4 : a.carrier.card = 4
    · have ha_top : a = ⊤ := UniformMatroid34.ext (Finset.eq_univ_of_card a.carrier ha4)
      rw [ha_top, top_inf_eq] at hcov
      rw [ha_top, top_sup_eq]
      exact hcov
    · have ha_le2 : a.carrier.card ≤ 2 := by
        have := a.carrier.card_le_univ; rw [Fintype.card_fin] at this
        have := a.card_ne_three; omega
      have ha_pos : 0 < a.carrier.card := by
        rw [Finset.card_pos]
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have ha_bot : a = ⊥ := UniformMatroid34.ext (by exact hempty)
        exact hab_not_le (ha_bot ▸ bot_le)
      have hinf_lt : (a ⊓ b).carrier.card < a.carrier.card := Finset.card_lt_card hlt
      have hcard_eq : a.carrier.card = (a ⊓ b).carrier.card + 1 := by
        by_contra hne
        have hinf0 : (a ⊓ b).carrier = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨i, hi⟩ := Finset.card_pos.mp ha_pos
        have hbot_lt : a ⊓ b < UniformMatroid34.atomElem i := by
          rw [UniformMatroid34.lt_def, hinf0]
          exact Finset.empty_ssubset.mpr ⟨i, by simp [UniformMatroid34.atomElem]⟩
        have hat_lt : UniformMatroid34.atomElem i < a := by
          rw [UniformMatroid34.lt_def, Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.singleton_subset_iff.mpr hi, fun heq ↦ ?_⟩
          have hc := congrArg Finset.card heq
          simp only [UniformMatroid34.atomElem, Finset.card_singleton] at hc
          omega
        exact hcov.2 hbot_lt hat_lt
      have hunion_card : (a.carrier ∪ b.carrier).card = b.carrier.card + 1 := by
        have := Finset.card_union_add_card_inter a.carrier b.carrier
        change (a.carrier ∪ b.carrier).card + (a ⊓ b).carrier.card =
          a.carrier.card + b.carrier.card at this
        omega
      by_cases h3 : (a.carrier ∪ b.carrier).card = 3
      · have hsup_top : a ⊔ b = ⊤ := UniformMatroid34.ext (by
          change (if (a.carrier ∪ b.carrier).card = 3 then
            Finset.univ else a.carrier ∪ b.carrier) = Finset.univ
          simp [h3])
        rw [hsup_top]
        refine ⟨lt_of_le_of_ne le_top (fun heq ↦ ?_), fun z hbz hzt ↦ ?_⟩
        · have hc := congrArg (fun x ↦ x.carrier.card) heq
          change b.carrier.card = (Finset.univ : Finset (Fin 4)).card at hc
          rw [Finset.card_univ, Fintype.card_fin] at hc
          omega
        · have hz1 : b.carrier.card < z.carrier.card := Finset.card_lt_card hbz
          have hz2 : z.carrier.card < (⊤ : UniformMatroid34).carrier.card := Finset.card_lt_card hzt
          have htop4 : (⊤ : UniformMatroid34).carrier.card = 4 :=
            Finset.card_univ.trans (Fintype.card_fin 4)
          exact z.card_ne_three (by omega)
      · have hsup_eq : (a ⊔ b).carrier = a.carrier ∪ b.carrier := by
          change (if (a.carrier ∪ b.carrier).card = 3 then
            Finset.univ else a.carrier ∪ b.carrier) = a.carrier ∪ b.carrier
          simp [h3]
        have hsup_card : (a ⊔ b).carrier.card = b.carrier.card + 1 := by rw [hsup_eq, hunion_card]
        refine ⟨?_, fun z hbz hzsup ↦ ?_⟩
        · rw [UniformMatroid34.lt_def, Finset.ssubset_iff_subset_ne]
          refine ⟨(le_sup_right : b ≤ a ⊔ b), fun heq ↦ ?_⟩
          have hc := congrArg Finset.card heq
          omega
        · have hz1 : b.carrier.card < z.carrier.card := Finset.card_lt_card hbz
          have hz2 : z.carrier.card < (a ⊔ b).carrier.card := Finset.card_lt_card hzsup
          omega

/-- Explicit counterexample to associativity of `diamondProd` on the rank-$3$ uniform matroid
lattice `UniformMatroid34`. -/
theorem diamondProd_not_assoc_uniformMatroid34 :
    let x : UniformMatroid34 := ⟨{0}, by decide⟩
    let y : UniformMatroid34 := ⟨{1}, by decide⟩
    let z : UniformMatroid34 := ⟨{2, 3}, by decide⟩
    diamondProd (diamondProd (basisVec x) (basisVec y)) (basisVec z) =
      basisVec (⊤ : UniformMatroid34) ∧
    diamondProd (basisVec x) (diamondProd (basisVec y) (basisVec z)) = 0 ∧
    diamondProd (diamondProd (basisVec x) (basisVec y)) (basisVec z) ≠
      diamondProd (basisVec x) (diamondProd (basisVec y) (basisVec z)) := by
  let x : UniformMatroid34 := ⟨{0}, by decide⟩
  let y : UniformMatroid34 := ⟨{1}, by decide⟩
  let z : UniformMatroid34 := ⟨{2, 3}, by decide⟩
  let w : UniformMatroid34 := ⟨{0, 1}, by decide⟩
  have hxy_inf : x ⊓ y = ⊥ := UniformMatroid34.ext (by decide)
  have hxy_sup : x ⊔ y = w := UniformMatroid34.ext (by decide)
  have hwz_inf : w ⊓ z = ⊥ := UniformMatroid34.ext (by decide)
  have hwz_sup : w ⊔ z = ⊤ := UniformMatroid34.ext (by decide)
  have hyz_inf : y ⊓ z = ⊥ := UniformMatroid34.ext (by decide)
  have hyz_sup : y ⊔ z = ⊤ := UniformMatroid34.ext (by decide)
  have hx_ne : x ≠ ⊥ := fun h ↦ by
    have hc := congrArg (fun u ↦ u.carrier.card) h
    change (1 : ℕ) = (∅ : Finset (Fin 4)).card at hc
    simp at hc
  have hlhs : diamondProd (diamondProd (basisVec x) (basisVec y)) (basisVec z) =
      basisVec (⊤ : UniformMatroid34) := by
    simp [diamondProd_basisVec, hxy_inf, hxy_sup, hwz_inf, hwz_sup]
  have hrhs : diamondProd (basisVec x) (diamondProd (basisVec y) (basisVec z)) = 0 := by
    simp [diamondProd_basisVec, hyz_inf, hyz_sup, hx_ne]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact basisVec_ne_zero _

/-- There exists a finite geometric lattice (`IsUpperModularLattice`, `IsAtomistic`) on which
`diamondProd` is nonassociative. -/
theorem diamondProd_not_assoc :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Fintype L)
      (_ : IsUpperModularLattice L) (_ : IsAtomistic L) (u v w : EuclideanSpace ℝ L),
      diamondProd (diamondProd u v) w ≠ diamondProd u (diamondProd v w) :=
  ⟨UniformMatroid34, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    basisVec ⟨{0}, by decide⟩, basisVec ⟨{1}, by decide⟩, basisVec ⟨{2, 3}, by decide⟩,
    diamondProd_not_assoc_uniformMatroid34.2.2⟩

end DiamondProduct

/-! ### 3. Creation Operators, Lattice Hamiltonian, and Rank Grading -/

section Hamiltonian

/-- Finite set of atoms $\mathcal{A}(L)$ of a finite poset with bottom. -/
noncomputable def atomsFinset (L : Type*) [PartialOrder L] [OrderBot L] [Fintype L] : Finset L := by
  classical
  exact Finset.univ.filter IsAtom

/-- Membership characterization for `atomsFinset`. -/
@[simp, grind =]
lemma mem_atomsFinset {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L] {a : L} :
    a ∈ atomsFinset L ↔ IsAtom a := by
  classical
  simp [atomsFinset]

/-- Creation operator $L_a(v) = e_a \diamond v$ attached to $a \in L$. -/
noncomputable def creationOp {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] (a : L) :
    EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L :=
  diamondProd (basisVec a)

/-- Definitional formula for `creationOp`. -/
lemma creationOp_def {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] (a : L) :
    creationOp a = diamondProd (basisVec a) :=
  rfl

/-- Application formula for `creationOp`. -/
@[simp, grind =]
lemma creationOp_apply {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (a : L) (v : EuclideanSpace ℝ L) :
    creationOp a v = diamondProd (basisVec a) v :=
  rfl

/-- Action of `creationOp a` on a basis vector `basisVec x`. -/
@[grind =]
theorem creationOp_basisVec {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] (a x : L) :
    creationOp a (basisVec x) =
      @ite _ (a ⊓ x = ⊥) (Classical.propDecidable _) (basisVec (a ⊔ x)) 0 := by
  rw [creationOp_apply, diamondProd_basisVec]

/-- Inner product matrix entry of `LinearMap.adjoint (creationOp a)` on basis vectors. -/
theorem inner_basisVec_adjoint_creationOp_basisVec {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] (a y z : L) :
    inner ℝ (basisVec z) (LinearMap.adjoint (creationOp a) (basisVec y)) =
      @ite _ (z ⊔ a = y ∧ a ⊓ z = ⊥) (Classical.propDecidable _) 1 0 := by
  classical
  rw [LinearMap.adjoint_inner_right, creationOp_basisVec]
  by_cases hinf : a ⊓ z = ⊥
  · simp [hinf, inner_basisVec, sup_comm a z]
  · simp [hinf]

/-- Explicit adjoint formula for the creation operator on basis vectors:
$L_a^t(e_y) = \sum_{x : x \vee a = y,\, a \wedge x = \bot} e_x$. -/
theorem adjoint_creationOp_basisVec {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (a y : L) :
    LinearMap.adjoint (creationOp a) (basisVec y) =
      ∑ x ∈ @Finset.filter L (fun x ↦ x ⊔ a = y ∧ a ⊓ x = ⊥) (Classical.decPred _) Finset.univ,
        basisVec x := by
  classical
  ext z
  rw [ofLp_eq_inner_basisVec, ofLp_eq_inner_basisVec,
    inner_basisVec_adjoint_creationOp_basisVec, inner_sum]
  simp only [inner_basisVec, eq_comm (a := z)]
  rw [Finset.sum_ite_eq']
  simp

/-- Self-adjoint atom Hamiltonian $H_a = \frac{1}{2}(L_a + L_a^t)$. -/
noncomputable def atomHamiltonian {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] (a : L) :
    EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L :=
  (1 / 2 : ℝ) • (creationOp a + LinearMap.adjoint (creationOp a))

/-- Lattice Hamiltonian $H = \sum_{a \in \mathcal{A}(L)} H_a$. -/
noncomputable def hamiltonian (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L :=
  ∑ a ∈ atomsFinset L, atomHamiltonian a

/-- Definitional formula for `atomHamiltonian`. -/
lemma atomHamiltonian_def {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] (a : L) :
    atomHamiltonian a = (1 / 2 : ℝ) • (creationOp a + LinearMap.adjoint (creationOp a)) :=
  rfl

/-- Definitional formula for `hamiltonian`. -/
lemma hamiltonian_def (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    hamiltonian L = ∑ a ∈ atomsFinset L, atomHamiltonian a :=
  rfl

/-- Each `atomHamiltonian a` is symmetric (self-adjoint). -/
theorem isSymmetric_atomHamiltonian {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (a : L) : (atomHamiltonian a).IsSymmetric := by
  intro u v
  simp only [atomHamiltonian_def, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, starRingEnd_apply, star_trivial]
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  ring

/-- The lattice Hamiltonian `hamiltonian L` is symmetric (self-adjoint). -/
theorem isSymmetric_hamiltonian (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    (hamiltonian L).IsSymmetric := by
  rw [hamiltonian_def]
  exact LinearMap.isSymmetric_sum (atomsFinset L) fun a _ ↦ isSymmetric_atomHamiltonian a

/-- The lattice Hamiltonian satisfies $H = \frac{1}{2}(A + A^t)$ where
$A = \sum_{a \in \mathcal{A}(L)} L_a$. -/
theorem hamiltonian_eq_half_sum_creationOp (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    let A := ∑ a ∈ atomsFinset L, creationOp a
    hamiltonian L = (1 / 2 : ℝ) • (A + LinearMap.adjoint A) := by
  intro A
  rw [hamiltonian_def]
  simp_rw [atomHamiltonian_def]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, map_sum]

/-- The rank-$k$ level set $L_k = \{x \in L : \mathrm{rk}(x) = k\}$. -/
noncomputable def rankLayer (L : Type*) [Preorder L] [Fintype L] (k : ℕ) : Finset L := by
  classical
  exact Finset.univ.filter fun x ↦ rk x = k

/-- Membership characterization for `rankLayer`. -/
@[simp, grind =]
lemma mem_rankLayer {L : Type*} [Preorder L] [Fintype L] {k : ℕ} {x : L} :
    x ∈ rankLayer L k ↔ rk x = k := by
  classical
  simp [rankLayer]

/-- The rank-$k$ subspace $V_k = \mathrm{span}\{e_x : \mathrm{rk}(x) = k\}$. -/
noncomputable def rankSubspace (L : Type*) [Preorder L] [Fintype L] (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ L) :=
  Submodule.span ℝ (basisVec '' (rankLayer L k : Set L))

/-- Definitional formula for `rankSubspace`. -/
lemma rankSubspace_def (L : Type*) [Preorder L] [Fintype L] (k : ℕ) :
    rankSubspace L k = Submodule.span ℝ (basisVec '' (rankLayer L k : Set L)) :=
  rfl

/-- Every basis vector `basisVec x` belongs to `rankSubspace L (rk x)`. -/
lemma basisVec_mem_rankSubspace {L : Type*} [Preorder L] [Fintype L] {x : L} {k : ℕ}
    (hx : rk x = k) : basisVec x ∈ rankSubspace L k :=
  Submodule.subset_span ⟨x, mem_rankLayer.mpr hx, rfl⟩

/-- Integer-indexed rank subspace $V_k$, equal to `rankSubspace L k.toNat` for $k \ge 0$ and $\bot$
for $k < 0$. -/
noncomputable def intRankSubspace (L : Type*) [Preorder L] [Fintype L] (k : ℤ) :
    Submodule ℝ (EuclideanSpace ℝ L) :=
  if 0 ≤ k then rankSubspace L k.toNat else ⊥

/-- On nonnegative integers `k : ℕ`, `intRankSubspace L k` equals `rankSubspace L k`. -/
@[simp, grind =]
lemma intRankSubspace_natCast (L : Type*) [Preorder L] [Fintype L] (k : ℕ) :
    intRankSubspace L k = rankSubspace L k := by
  simp [intRankSubspace]

/-- At `0 : ℤ`, `intRankSubspace L 0` equals `rankSubspace L 0`. -/
@[simp]
lemma intRankSubspace_zero (L : Type*) [Preorder L] [Fintype L] :
    intRankSubspace L 0 = rankSubspace L 0 := by
  simp [intRankSubspace]

/-- At `1 : ℤ`, `intRankSubspace L 1` equals `rankSubspace L 1`. -/
@[simp]
lemma intRankSubspace_one (L : Type*) [Preorder L] [Fintype L] :
    intRankSubspace L 1 = rankSubspace L 1 := by
  simp [intRankSubspace]

/-- On negative integers `k < 0`, `intRankSubspace L k` equals `⊥`. -/
@[simp, grind =]
lemma intRankSubspace_of_neg {L : Type*} [Preorder L] [Fintype L] {k : ℤ} (hk : k < 0) :
    intRankSubspace L k = ⊥ := by
  simp [intRankSubspace, hk.not_ge]

/-- Membership characterization for `rankSubspace L k` via vanishing off-rank inner products. -/
theorem mem_rankSubspace_iff {L : Type*} [Preorder L] [Fintype L] {k : ℕ}
    {v : EuclideanSpace ℝ L} :
    v ∈ rankSubspace L k ↔ ∀ x : L, rk x ≠ k → inner ℝ (basisVec x) v = 0 := by
  constructor
  · intro hv x hx
    induction hv using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      have hne : x ≠ z := fun h ↦ hx (h ▸ mem_rankLayer.mp (Finset.mem_coe.mp hz))
      classical
      simp [inner_basisVec, hne]
    | zero => simp
    | add _ _ _ _ hu hw => simp [inner_add_right, hu, hw]
    | smul _ _ _ hu => simp [inner_smul_right, hu]
  · intro h
    rw [← sum_inner_basisVec v]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    by_cases hxk : rk x = k
    · exact Submodule.smul_mem _ _ (basisVec_mem_rankSubspace hxk)
    · rw [h x hxk, zero_smul]
      exact Submodule.zero_mem _

/-- The rank subspaces `rankSubspace L k` ($k \in \mathbb{N}$) form an orthogonal family. -/
theorem orthogonalFamily_rankSubspace (L : Type*) [Preorder L] [Fintype L] :
    OrthogonalFamily ℝ (fun k : ℕ ↦ rankSubspace L k)
      (fun k : ℕ ↦ (rankSubspace L k).subtypeₗᵢ) := by
  rw [orthogonalFamily_iff_pairwise]
  intro i j hij u hu v hv
  induction hu using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    have hxj : rk x ≠ j :=
      fun h ↦ hij ((mem_rankLayer.mp (Finset.mem_coe.mp hx)).symm.trans h)
    rw [real_inner_comm]
    exact mem_rankSubspace_iff.mp hv x hxj
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]

/-- The rank subspaces $V_0, \dots, V_r$ ($r = \mathrm{latticeRank}\,L$) form an internal direct
sum decomposition $\mathbb{R}[L] = \bigoplus_{k=0}^r V_k$. -/
theorem directSum_isInternal_rankSubspace (L : Type*) [PartialOrder L] [OrderTop L] [Fintype L] :
    DirectSum.IsInternal (fun k : Fin (latticeRank L + 1) ↦ rankSubspace L k.val) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(orthogonalFamily_rankSubspace L |>.comp Fin.val_injective).independent,
    eq_top_iff.mpr ?_⟩
  intro v _
  rw [← sum_inner_basisVec v]
  refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem ⟨rk x, Nat.lt_succ_of_le (rk_le_latticeRank x)⟩
    (basisVec_mem_rankSubspace rfl)

/-- For an atom `a` and any `x`, either $L_a(e_x) = 0$ or $a \wedge x = \bot$,
$L_a(e_x) = e_{a \vee x}$, and $\mathrm{rk}(a \vee x) = \mathrm{rk}(x) + 1$. -/
theorem creationOp_basisVec_eq_zero_or_rk_eq {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] {a : L} (ha : IsAtom a) (x : L) :
    creationOp a (basisVec x) = 0 ∨
      (a ⊓ x = ⊥ ∧ creationOp a (basisVec x) = basisVec (a ⊔ x) ∧ rk (a ⊔ x) = rk x + 1) := by
  classical
  by_cases hinf : a ⊓ x = ⊥
  · right
    exact ⟨hinf, by simp [hinf],
      rk_covBy (IsUpperModularLattice.covBy_sup_of_inf_covBy (hinf.symm ▸ ha.bot_covBy))⟩
  · left; simp [hinf]

/-- For every atom `a` and $k \in \mathbb{N}$, $L_a(V_k) \subseteq V_{k+1}$. -/
theorem map_creationOp_rankSubspace_le {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] {a : L} (ha : IsAtom a) (k : ℕ) :
    Submodule.map (creationOp a) (rankSubspace L k) ≤ rankSubspace L (k + 1) := by
  rw [rankSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hxk : rk x = k := mem_rankLayer.mp (Finset.mem_coe.mp hx)
  rcases creationOp_basisVec_eq_zero_or_rk_eq ha x with h0 | ⟨_, hvec, hrk⟩
  · rw [h0]; exact Submodule.zero_mem _
  · rw [hvec]; exact basisVec_mem_rankSubspace (hrk.trans (congrArg (· + 1) hxk))

/-- Integer-indexed version: for every atom `a` and $k \in \mathbb{Z}$,
$L_a(V_k) \subseteq V_{k+1}$. -/
theorem map_creationOp_intRankSubspace_le {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] {a : L} (ha : IsAtom a) (k : ℤ) :
    Submodule.map (creationOp a) (intRankSubspace L k) ≤ intRankSubspace L (k + 1) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hkn : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [intRankSubspace_natCast, hkn, intRankSubspace_natCast]
    exact map_creationOp_rankSubspace_le ha n
  · rw [intRankSubspace_of_neg (not_le.mp hk), Submodule.map_bot]; exact bot_le

/-- For every atom `a` and $k \in \mathbb{Z}$, $L_a^t(V_k) \subseteq V_{k-1}$. -/
theorem map_adjoint_creationOp_intRankSubspace_le {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] {a : L} (ha : IsAtom a) (k : ℤ) :
    Submodule.map (LinearMap.adjoint (creationOp a)) (intRankSubspace L k) ≤
      intRankSubspace L (k - 1) := by
  rintro _ ⟨v, hv, rfl⟩
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [intRankSubspace_of_neg hk, SetLike.mem_coe, Submodule.mem_bot] at hv
    rw [hv, map_zero]; exact Submodule.zero_mem _
  · rw [intRankSubspace_zero] at hv
    rw [intRankSubspace_of_neg (by omega), Submodule.mem_bot]
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [← sum_inner_basisVec u, inner_zero_right]
    simp only [sum_inner, inner_smul_left]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [LinearMap.adjoint_inner_right]
    rcases creationOp_basisVec_eq_zero_or_rk_eq ha x with h0 | ⟨_, hvec, hrk⟩
    · simp [h0]
    · rw [hvec, mem_rankSubspace_iff.mp hv (a ⊔ x) (by omega), mul_zero]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
    have hk_eq : k = ((n + 1 : ℕ) : ℤ) := by omega
    have hk1_eq : k - 1 = (n : ℤ) := by omega
    rw [hk_eq, intRankSubspace_natCast] at hv
    rw [hk1_eq, intRankSubspace_natCast, mem_rankSubspace_iff]
    intro x hxn
    rw [LinearMap.adjoint_inner_right]
    rcases creationOp_basisVec_eq_zero_or_rk_eq ha x with h0 | ⟨_, hvec, hrk⟩
    · simp [h0]
    · rw [hvec]; exact mem_rankSubspace_iff.mp hv (a ⊔ x) (by omega)

/-- For every atom `a`, $L_a^t(V_0) = \{0\}$. -/
theorem map_adjoint_creationOp_rankSubspace_zero {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] {a : L} (ha : IsAtom a) :
    Submodule.map (LinearMap.adjoint (creationOp a)) (rankSubspace L 0) = ⊥ := by
  have h := map_adjoint_creationOp_intRankSubspace_le ha 0
  rw [intRankSubspace_zero, intRankSubspace_of_neg (by omega)] at h
  exact le_bot_iff.mp h

/-- For every atom `a` and $k \in \mathbb{N}$, $L_a^t(V_{k+1}) \subseteq V_k$. -/
theorem map_adjoint_creationOp_rankSubspace_succ {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] {a : L} (ha : IsAtom a) (k : ℕ) :
    Submodule.map (LinearMap.adjoint (creationOp a)) (rankSubspace L (k + 1)) ≤
      rankSubspace L k := by
  have h := map_adjoint_creationOp_intRankSubspace_le ha ((k + 1 : ℕ) : ℤ)
  have h1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
  rw [h1, intRankSubspace_natCast, intRankSubspace_natCast] at h
  exact h

/-- For every $k \in \mathbb{Z}$, $H(V_k) \subseteq V_{k-1} \oplus V_{k+1}$. -/
theorem map_hamiltonian_intRankSubspace_le {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] (k : ℤ) :
    Submodule.map (hamiltonian L) (intRankSubspace L k) ≤
      intRankSubspace L (k - 1) ⊔ intRankSubspace L (k + 1) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [hamiltonian_def, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  have ha_atom : IsAtom a := mem_atomsFinset.mp ha
  rw [atomHamiltonian_def, LinearMap.smul_apply, LinearMap.add_apply]
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
  · exact Submodule.mem_sup_right (map_creationOp_intRankSubspace_le ha_atom k ⟨v, hv, rfl⟩)
  · exact Submodule.mem_sup_left
      (map_adjoint_creationOp_intRankSubspace_le ha_atom k ⟨v, hv, rfl⟩)

/-- At rank $0$, $H(V_0) \subseteq V_1$. -/
theorem map_hamiltonian_rankSubspace_zero {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] :
    Submodule.map (hamiltonian L) (rankSubspace L 0) ≤ rankSubspace L 1 := by
  have h := map_hamiltonian_intRankSubspace_le (L := L) 0
  simpa [intRankSubspace_of_neg (by omega : (-1 : ℤ) < 0), bot_sup_eq] using h

/-- For every $k \in \mathbb{N}$, $H(V_{k+1}) \subseteq V_k \oplus V_{k+2}$. -/
theorem map_hamiltonian_rankSubspace_succ {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] (k : ℕ) :
    Submodule.map (hamiltonian L) (rankSubspace L (k + 1)) ≤
      rankSubspace L k ⊔ rankSubspace L (k + 2) := by
  have h := map_hamiltonian_intRankSubspace_le (L := L) ((k + 1 : ℕ) : ℤ)
  have h1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
  have h2 : (((k + 1 : ℕ) : ℤ) + 1) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, intRankSubspace_natCast, intRankSubspace_natCast, intRankSubspace_natCast] at h
  exact h

private theorem hamiltonian_pow_mem_iSup_intRankSubspace {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] (k₀ : ℤ) (m : ℕ) {v : EuclideanSpace ℝ L}
    (hv : v ∈ intRankSubspace L k₀) :
    (hamiltonian L ^ m) v ∈
      ⨆ (j : ℤ) (_ : (j - k₀).natAbs ≤ m ∧ Even ((m : ℤ) - (j - k₀))), intRankSubspace L j := by
  induction m with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact Submodule.mem_iSup_of_mem k₀ (Submodule.mem_iSup_of_mem ⟨by simp, by simp⟩ hv)
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hmap : Submodule.map (hamiltonian L)
        (⨆ (j : ℤ) (_ : (j - k₀).natAbs ≤ m ∧ Even ((m : ℤ) - (j - k₀))),
          intRankSubspace L j) ≤
        ⨆ (j : ℤ) (_ : (j - k₀).natAbs ≤ (m + 1 : ℕ) ∧ Even (((m + 1 : ℕ) : ℤ) - (j - k₀))),
          intRankSubspace L j := by
      simp only [Submodule.map_iSup, iSup_le_iff]
      intro j ⟨hj_abs, hj_even⟩
      refine (map_hamiltonian_intRankSubspace_le j).trans (sup_le ?_ ?_)
      · refine le_iSup_of_le (j - 1) (le_iSup_of_le ⟨by omega, ?_⟩ le_rfl)
        have heq : ((m + 1 : ℕ) : ℤ) - (j - 1 - k₀) = ((m : ℤ) - (j - k₀)) + 2 := by
          push_cast; ring
        rw [heq]; exact hj_even.add (by decide)
      · refine le_iSup_of_le (j + 1) (le_iSup_of_le ⟨by omega, ?_⟩ le_rfl)
        have heq : ((m + 1 : ℕ) : ℤ) - (j + 1 - k₀) = (m : ℤ) - (j - k₀) := by
          push_cast; ring
        rw [heq]; exact hj_even
    exact hmap (Submodule.mem_map_of_mem ih)

private theorem inner_basisVec_eq_zero_of_mem_iSup_intRankSubspace {L : Type*} [Preorder L]
    [Fintype L] {P : ℤ → Prop} {x : L} (hx : ¬ P (rk x)) {w : EuclideanSpace ℝ L}
    (hw : w ∈ ⨆ (j : ℤ) (_ : P j), intRankSubspace L j) :
    inner ℝ (basisVec x) w = 0 := by
  have hle : (⨆ (j : ℤ) (_ : P j), intRankSubspace L j) ≤
      (Submodule.span ℝ {basisVec x})ᗮ := by
    rw [iSup_le_iff]
    intro j
    rw [iSup_le_iff]
    intro hj u hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    by_cases hj0 : 0 ≤ j
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      rw [intRankSubspace_natCast] at hu
      rw [real_inner_comm]
      exact mem_rankSubspace_iff.mp hu x (fun h ↦ hx (h ▸ hj))
    · rw [intRankSubspace_of_neg (not_le.mp hj0), Submodule.mem_bot] at hu
      rw [hu, inner_zero_left]
  have hmem := hle hw
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
  exact hmem

/-- Step-bound vanishing: if $m < |\mathrm{rk}(y) - \mathrm{rk}(x)|$, then
$\langle e_x, H^m e_y \rangle = 0$. -/
theorem inner_hamiltonian_pow_eq_zero_of_natAbs_gt {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] {x y : L} {m : ℕ}
    (hm : m < ((rk y : ℤ) - (rk x : ℤ)).natAbs) :
    inner ℝ (basisVec x) ((hamiltonian L ^ m) (basisVec y)) = 0 := by
  have hy : basisVec y ∈ intRankSubspace L (rk y) := by
    rw [intRankSubspace_natCast]
    exact basisVec_mem_rankSubspace rfl
  refine inner_basisVec_eq_zero_of_mem_iSup_intRankSubspace ?_
    (hamiltonian_pow_mem_iSup_intRankSubspace (rk y) m hy)
  rintro ⟨habs, _⟩
  omega

/-- Parity vanishing: if $m - (\mathrm{rk}(y) - \mathrm{rk}(x))$ is odd, then
$\langle e_x, H^m e_y \rangle = 0$. -/
theorem inner_hamiltonian_pow_eq_zero_of_odd_sub {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [IsUpperModularLattice L] {x y : L} {m : ℕ}
    (hodd : ¬ Even ((m : ℤ) - ((rk y : ℤ) - (rk x : ℤ)))) :
    inner ℝ (basisVec x) ((hamiltonian L ^ m) (basisVec y)) = 0 := by
  have hy : basisVec y ∈ intRankSubspace L (rk y) := by
    rw [intRankSubspace_natCast]
    exact basisVec_mem_rankSubspace rfl
  refine inner_basisVec_eq_zero_of_mem_iSup_intRankSubspace ?_
    (hamiltonian_pow_mem_iSup_intRankSubspace (rk y) m hy)
  rintro ⟨_, heven⟩
  apply hodd
  have heq : (m : ℤ) - ((rk y : ℤ) - (rk x : ℤ)) =
      ((m : ℤ) - ((rk x : ℤ) - (rk y : ℤ))) + 2 * ((rk x : ℤ) - (rk y : ℤ)) := by ring
  rw [heq]
  exact heven.add (even_two_mul _)

/-- All odd vacuum moments $\langle e_\bot, H^{2m+1} e_\bot \rangle$ vanish. -/
theorem vacuum_odd_moment_eq_zero {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    [IsUpperModularLattice L] (m : ℕ) :
    inner ℝ (basisVec (⊥ : L)) ((hamiltonian L ^ (2 * m + 1)) (basisVec (⊥ : L))) = 0 := by
  refine inner_hamiltonian_pow_eq_zero_of_odd_sub ?_
  rw [rk_bot]
  simp only [Nat.cast_zero, sub_self, sub_zero]
  intro ⟨k, hk⟩
  omega

end Hamiltonian

end Papers.arxiv_2603_24949
