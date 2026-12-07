module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10351.GEReduction
public import Papers.arxiv_2607_10351.LeafSets

/-!
# Leaf-Matrix Presentations and Corner Transvections

This module formalizes leaf-matrix presentations $u(A, M, B)$, the leaf-matrix unit set
$\mathrm{LM}_d(R)$ and generated subgroup $\mathrm{LGL}_d(R)$, scalar leaf transvections,
orthogonal sums, corner transvections, the single-leaf counterexample showing that
$\mathrm{LM}_2(K)$ is not closed under multiplication, and the inclusion
$\Theta_C(E_n(L_K(1, d))) \le \mathrm{LGL}_d(K)$ from Huynh Viet Khanh and Vo Hoang Thanh,
*Matrix generators for the unit groups of $L_K(1,d)$* (`arXiv:2607.10351v1`).

## Main declarations

* `Papers.arxiv_2607_10351.leafMatrix`, `Papers.arxiv_2607_10351.leafMatrix_mul`,
  `Papers.arxiv_2607_10351.leafMatrixUnit`, `Papers.arxiv_2607_10351.leafMatrixUnit_inv`:
  leaf-matrix presentations $u(A, M, B)$, multiplication (`lem:leaf-matrix-multiplication`), and
  invertibility (`prop:leaf-matrix-inverse`).
* `Papers.arxiv_2607_10351.leafMatrixSet`, `Papers.arxiv_2607_10351.leavittGL`: the set
  $\mathrm{LM}_d(R)$ of leaf-matrix units and the Leavitt general linear group
  $\mathrm{LGL}_d(R) = \langle \mathrm{LM}_d(R) \rangle$.
* `Papers.arxiv_2607_10351.exists_leafMatrixSet_eq_one_add_smul_realWord_mul_ghostWord`:
  membership of scalar leaf transvections in $\mathrm{LM}_d(R)$ (`prop:scalar-leaf-transvection`).
* `Papers.arxiv_2607_10351.one_add_sum_realWord_mul_ghostWord_mem_leavittGL`: orthogonal sum
  lemma (`lem:orthogonal-sum`).
* `Papers.arxiv_2607_10351.cornerTransvectionUnit`,
  `Papers.arxiv_2607_10351.cornerTransvectionUnit_mem_leavittGL`: nilpotence and membership of
  corner transvections $1 + \rho a \sigma^*$ in $\mathrm{LGL}_d(K)$ (`thm:corner-transvections`).
* `Papers.arxiv_2607_10351.singleLeafCounterexampleUnit_eq_mul`,
  `Papers.arxiv_2607_10351.singleLeafCounterexampleUnit_notMem_leafMatrixSet`: proof that
  $1 + (e + e^2) f^* \in \mathrm{LGL}_2(K) \setminus \mathrm{LM}_2(K)$
  (`prop:single-leaf-not-exhaustive`).
* `Papers.arxiv_2607_10351.thetaAlgEquiv_one_add_single`,
  `Papers.arxiv_2607_10351.map_elementarySubgroup_thetaUnitsEquiv_le_leavittGL`: image of
  $E_n(L_K(1, d))$ under $\Theta_C$ (`cor:elementary-image`, `prop:d-ary-elementary`).
* `Papers.arxiv_2607_10351.witness_leafMatrix_and_orthogonalSum`: non-vacuity witness
  instantiating `lem:orthogonal-sum` and `prop:single-leaf-not-exhaustive` over $\mathbb{Q}$.

## Source correspondence

* `lem:leaf-matrix-multiplication`, `prop:leaf-matrix-inverse`, `prop:scalar-leaf-transvection`,
  `lem:orthogonal-sum`, `thm:corner-transvections`, `prop:single-leaf-not-exhaustive`,
  `cor:elementary-image`, and `prop:d-ary-elementary` of `arXiv:2607.10351v1`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open TauCeti TauCeti.LeavittPathAlgebra

namespace Papers.arxiv_2607_10351

/-! ### Leaf-matrix presentations $u(A, M, B)$, multiplication, and inverses -/

/-- The leaf-matrix element $u(A, M, B) = \sum_{i, j} m_{ij} \alpha_i \beta_j^* \in L_R(1, d)$
associated to ordered $d$-ary leaf sets $A, B$ of cardinality $n$ and $M \in M_n(R)$. -/
noncomputable def leafMatrix (R : Type*) [CommRing R] {d n : ℕ}
    (A : OrderedLeafSet d n) (M : Matrix (Fin n) (Fin n) R) (B : OrderedLeafSet d n) :
    leavittAlgebra R d :=
  ∑ i : Fin n, ∑ j : Fin n,
    algebraMap R (leavittAlgebra R d) (M i j) * realWord R d (A.word i) * ghostWord R d (B.word j)

/-- Definitional expansion of `leafMatrix`. -/
theorem leafMatrix_def (R : Type*) [CommRing R] {d n : ℕ}
    (A : OrderedLeafSet d n) (M : Matrix (Fin n) (Fin n) R) (B : OrderedLeafSet d n) :
    leafMatrix R A M B =
      ∑ i : Fin n, ∑ j : Fin n,
        algebraMap R (leavittAlgebra R d) (M i j) *
          realWord R d (A.word i) * ghostWord R d (B.word j) := by
  rw [leafMatrix]

/-- Additivity of `leafMatrix` in the matrix argument. -/
theorem leafMatrix_add (R : Type*) [CommRing R] {d n : ℕ}
    (A : OrderedLeafSet d n) (M N : Matrix (Fin n) (Fin n) R) (B : OrderedLeafSet d n) :
    leafMatrix R A (M + N) B = leafMatrix R A M B + leafMatrix R A N B := by
  simp [leafMatrix_def, add_mul, Finset.sum_add_distrib]

/-- Evaluation of `leafMatrix` on a single-entry matrix `Matrix.single p q r`. -/
theorem leafMatrix_single (R : Type*) [CommRing R] {d n : ℕ}
    (A : OrderedLeafSet d n) (p q : Fin n) (r : R) (B : OrderedLeafSet d n) :
    leafMatrix R A (Matrix.single p q r) B =
      algebraMap R (leavittAlgebra R d) r * realWord R d (A.word p) * ghostWord R d (B.word q) := by
  rw [leafMatrix_def, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hjq; simp [hjq.symm]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · intro i _ hip
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hip.symm]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- The identity matrix with matching ordered leaf sets gives $u(A, I_n, A) = 1$. -/
@[simp]
theorem leafMatrix_one (R : Type*) [CommRing R] {d n : ℕ} [NeZero d] (A : OrderedLeafSet d n) :
    leafMatrix R A 1 A = 1 := by
  rw [leafMatrix_def]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, algebraMap R (leavittAlgebra R d) ((1 : Matrix (Fin n) (Fin n) R) i j) *
        realWord R d (A.word i) * ghostWord R d (A.word j)) =
      realWord R d (A.word i) * ghostWord R d (A.word i) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow]
  exact A.sum_realWord_mul_ghostWord R

/-- When $A = B$, $u(A, M, A)$ coincides with the image of $M$ under `thetaAlgEquiv`. -/
theorem leafMatrix_eq_thetaAlgEquiv (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (A : OrderedLeafSet d n) (M : Matrix (Fin n) (Fin n) R) :
    leafMatrix R A M A = thetaAlgEquiv R A (M.map (algebraMap R (leavittAlgebra R d))) := by
  rw [leafMatrix_def, thetaAlgEquiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.map_apply, Algebra.commutes]

/-- Leaf-matrix multiplication law (`lem:leaf-matrix-multiplication`):
$u(A, M, B) u(B, N, C) = u(A, MN, C)$. -/
theorem leafMatrix_mul (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (A B C : OrderedLeafSet d n) (M N : Matrix (Fin n) (Fin n) R) :
    leafMatrix R A M B * leafMatrix R B N C = leafMatrix R A (M * N) C := by
  rw [leafMatrix_def, leafMatrix_def, leafMatrix_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  have hterm : ∀ j k l : Fin n,
      algebraMap R (leavittAlgebra R d) (M i j) * realWord R d (A.word i) *
        ghostWord R d (B.word j) *
        (algebraMap R (leavittAlgebra R d) (N k l) * realWord R d (B.word k) *
          ghostWord R d (C.word l)) =
      algebraMap R (leavittAlgebra R d) (M i j * N k l) * realWord R d (A.word i) *
        (ghostWord R d (B.word j) * realWord R d (B.word k)) * ghostWord R d (C.word l) := by
    intro j k l
    calc
      algebraMap R (leavittAlgebra R d) (M i j) * realWord R d (A.word i) *
          ghostWord R d (B.word j) *
          (algebraMap R (leavittAlgebra R d) (N k l) * realWord R d (B.word k) *
            ghostWord R d (C.word l))
          = algebraMap R (leavittAlgebra R d) (M i j) *
              (realWord R d (A.word i) *
                (ghostWord R d (B.word j) * algebraMap R (leavittAlgebra R d) (N k l))) *
              (realWord R d (B.word k) * ghostWord R d (C.word l)) := by
            simp only [mul_assoc]
      _ = algebraMap R (leavittAlgebra R d) (M i j) *
              ((realWord R d (A.word i) * algebraMap R (leavittAlgebra R d) (N k l)) *
                ghostWord R d (B.word j)) *
              (realWord R d (B.word k) * ghostWord R d (C.word l)) := by
            rw [← Algebra.commutes (N k l) (ghostWord R d (B.word j))]
            simp only [mul_assoc]
      _ = algebraMap R (leavittAlgebra R d) (M i j * N k l) * realWord R d (A.word i) *
              (ghostWord R d (B.word j) * realWord R d (B.word k)) *
              ghostWord R d (C.word l) := by
            rw [← Algebra.commutes (N k l) (realWord R d (A.word i)), map_mul]
            simp only [mul_assoc]
  have hcollapse : ∀ j : Fin n,
      (∑ k : Fin n, ∑ l : Fin n,
        algebraMap R (leavittAlgebra R d) (M i j) * realWord R d (A.word i) *
          ghostWord R d (B.word j) *
          (algebraMap R (leavittAlgebra R d) (N k l) * realWord R d (B.word k) *
            ghostWord R d (C.word l))) =
      ∑ l : Fin n,
        algebraMap R (leavittAlgebra R d) (M i j * N j l) *
          realWord R d (A.word i) * ghostWord R d (C.word l) := by
    intro j
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hterm, OrderedLeafSet.ghostWord_mul_realWord, ite_eq_left rfl, mul_one]
    · intro k _ hkj
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hterm, OrderedLeafSet.ghostWord_mul_realWord,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkj.symm, mul_zero, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ hcollapse j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.sum_mul]

/-- Invertibility of leaf-matrix presentations (`prop:leaf-matrix-inverse`): for $U \in \GL_n(R)$,
$u(A, U, B)$ is a unit of $L_R(1, d)$ with inverse $u(B, U^{-1}, A)$. -/
noncomputable def leafMatrixUnit (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (A : OrderedLeafSet d n) (U : GL (Fin n) R) (B : OrderedLeafSet d n) :
    (leavittAlgebra R d)ˣ where
  val := leafMatrix R A (U : Matrix (Fin n) (Fin n) R) B
  inv := leafMatrix R B (↑U⁻¹ : Matrix (Fin n) (Fin n) R) A
  val_inv := by
    rw [leafMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, leafMatrix_one]
  inv_val := by
    rw [leafMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, leafMatrix_one]

/-- Underlying algebra element of `leafMatrixUnit`. -/
@[simp]
theorem coe_leafMatrixUnit (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (A : OrderedLeafSet d n) (U : GL (Fin n) R) (B : OrderedLeafSet d n) :
    ((leafMatrixUnit R A U B : (leavittAlgebra R d)ˣ) : leavittAlgebra R d) =
      leafMatrix R A (U : Matrix (Fin n) (Fin n) R) B := by
  rw [leafMatrixUnit]

/-- Inverse of a leaf-matrix unit (`prop:leaf-matrix-inverse`):
$u(A, U, B)^{-1} = u(B, U^{-1}, A)$. -/
theorem leafMatrixUnit_inv (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (A : OrderedLeafSet d n) (U : GL (Fin n) R) (B : OrderedLeafSet d n) :
    (leafMatrixUnit R A U B)⁻¹ = leafMatrixUnit R B U⁻¹ A := by
  ext
  simp [leafMatrixUnit]

/-- Multiplication of compatible leaf-matrix units. -/
theorem leafMatrixUnit_mul (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (A B C : OrderedLeafSet d n) (U V : GL (Fin n) R) :
    leafMatrixUnit R A U B * leafMatrixUnit R B V C = leafMatrixUnit R A (U * V) C := by
  ext
  simp [leafMatrix_mul]

/-- Factorization $u(A, U, B) = u(A, U, A) u(A, I_n, B)$ separating the $\GL_n(R)$ factor from
the leaf-change factor. -/
theorem leafMatrixUnit_eq_mul (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (A : OrderedLeafSet d n) (U : GL (Fin n) R) (B : OrderedLeafSet d n) :
    leafMatrixUnit R A U B = leafMatrixUnit R A U A * leafMatrixUnit R A 1 B := by
  rw [leafMatrixUnit_mul, mul_one]

/-! ### The leaf-matrix unit set $\mathrm{LM}_d(R)$ and group $\mathrm{LGL}_d(R)$ -/

/-- The set $\mathrm{LM}_d(R) \subseteq L_R(1, d)^\times$ of units admitting a leaf-matrix
presentation $u(A, U, B)$ for some $n \ge 0$, ordered $d$-ary leaf sets $A, B$, and
$U \in \GL_n(R)$. -/
noncomputable def leafMatrixSet (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    Set (leavittAlgebra R d)ˣ :=
  {u | ∃ (n : ℕ) (A B : OrderedLeafSet d n) (U : GL (Fin n) R), leafMatrixUnit R A U B = u}

/-- Definitional expansion of `leafMatrixSet`. -/
theorem leafMatrixSet_def (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    leafMatrixSet R d =
      {u | ∃ (n : ℕ) (A B : OrderedLeafSet d n) (U : GL (Fin n) R),
        leafMatrixUnit R A U B = u} := by
  rw [leafMatrixSet]

/-- Membership characterization for `leafMatrixSet`. -/
@[simp]
theorem mem_leafMatrixSet_iff (R : Type*) [CommRing R] {d : ℕ} [NeZero d]
    {u : (leavittAlgebra R d)ˣ} :
    u ∈ leafMatrixSet R d ↔
      ∃ (n : ℕ) (A B : OrderedLeafSet d n) (U : GL (Fin n) R), leafMatrixUnit R A U B = u :=
  Iff.rfl

/-- Every `leafMatrixUnit` belongs to `leafMatrixSet`. -/
theorem leafMatrixUnit_mem_leafMatrixSet (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (A : OrderedLeafSet d n) (U : GL (Fin n) R) (B : OrderedLeafSet d n) :
    leafMatrixUnit R A U B ∈ leafMatrixSet R d :=
  ⟨n, A, B, U, rfl⟩

/-- `leafMatrixSet` is closed under inversion. -/
theorem inv_mem_leafMatrixSet (R : Type*) [CommRing R] {d : ℕ} [NeZero d]
    {u : (leavittAlgebra R d)ˣ} (hu : u ∈ leafMatrixSet R d) :
    u⁻¹ ∈ leafMatrixSet R d := by
  obtain ⟨n, A, B, U, rfl⟩ := hu
  rw [leafMatrixUnit_inv]
  exact leafMatrixUnit_mem_leafMatrixSet R B U⁻¹ A

/-- The Leavitt general linear group $\mathrm{LGL}_d(R) = \langle \mathrm{LM}_d(R) \rangle \le
L_R(1, d)^\times$. -/
noncomputable def leavittGL (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    Subgroup (leavittAlgebra R d)ˣ :=
  Subgroup.closure (leafMatrixSet R d)

/-- Definitional expansion of `leavittGL`. -/
theorem leavittGL_def (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    leavittGL R d = Subgroup.closure (leafMatrixSet R d) := by
  rw [leavittGL]

/-- Every leaf-matrix unit belongs to `leavittGL`. -/
theorem leafMatrixSet_subset_leavittGL (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    leafMatrixSet R d ⊆ leavittGL R d :=
  Subgroup.subset_closure

/-- Every `leafMatrixUnit` lies in `leavittGL`. -/
theorem leafMatrixUnit_mem_leavittGL (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (A : OrderedLeafSet d n) (U : GL (Fin n) R) (B : OrderedLeafSet d n) :
    leafMatrixUnit R A U B ∈ leavittGL R d :=
  Subgroup.subset_closure (leafMatrixUnit_mem_leafMatrixSet R A U B)

/-! ### Scalar leaf transvections and orthogonal sums -/

/-- `prop:scalar-leaf-transvection`: for prefix-incomparable $\alpha, \beta$ and $r \in R$, there
exists a unit $u \in \mathrm{LM}_d(R)$ with underlying value $1 + r \alpha \beta^*$. -/
theorem exists_leafMatrixSet_eq_one_add_smul_realWord_mul_ghostWord (R : Type*) [CommRing R]
    {d : ℕ} [NeZero d] {α β : Word d} (h : PrefixIncomparable α β) (r : R) :
    ∃ u ∈ leafMatrixSet R d,
      (u : leavittAlgebra R d) =
        1 + algebraMap R (leavittAlgebra R d) r * realWord R d α * ghostWord R d β := by
  let f : Fin 2 → Word d := ![α, β]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, h.ne, h.ne.symm]
  have hf_incomp : ∀ i j : Fin 2, i ≠ j → PrefixIncomparable (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  obtain ⟨n, C, ι, hι⟩ := OrderedLeafSet.exists_extension f hf_inj hf_incomp
  have h01 : ι 0 ≠ ι 1 := ι.injective.ne (by decide)
  let U : GL (Fin n) R := TauCeti.transvectionUnit h01 r
  refine ⟨leafMatrixUnit R C U C, leafMatrixUnit_mem_leafMatrixSet R C U C, ?_⟩
  rw [coe_leafMatrixUnit, TauCeti.coe_transvectionUnit_eq_one_add_single, leafMatrix_add,
    leafMatrix_one, leafMatrix_single, hι 0, hι 1]
  rfl

/-- Scalar leaf transvections $1 + r \alpha \beta^*$ are units for prefix-incomparable
$\alpha, \beta$. -/
theorem isUnit_one_add_smul_realWord_mul_ghostWord (R : Type*) [CommRing R] {d : ℕ} [NeZero d]
    {α β : Word d} (h : PrefixIncomparable α β) (r : R) :
    IsUnit (1 + algebraMap R (leavittAlgebra R d) r * realWord R d α * ghostWord R d β) := by
  obtain ⟨u, _, hu⟩ := exists_leafMatrixSet_eq_one_add_smul_realWord_mul_ghostWord R h r
  exact hu ▸ u.isUnit

/-- The unit associated to $1 + r \alpha \beta^*$ belongs to $\mathrm{LM}_d(R)$. -/
theorem one_add_smul_realWord_mul_ghostWord_mem_leafMatrixSet (R : Type*) [CommRing R]
    {d : ℕ} [NeZero d] {α β : Word d} (h : PrefixIncomparable α β) (r : R)
    (hu : IsUnit (1 + algebraMap R (leavittAlgebra R d) r *
      realWord R d α * ghostWord R d β)) :
    hu.unit ∈ leafMatrixSet R d := by
  obtain ⟨u, hu_mem, hu_val⟩ :=
    exists_leafMatrixSet_eq_one_add_smul_realWord_mul_ghostWord R h r
  have heq : hu.unit = u := Units.ext (hu.unit_spec.trans hu_val.symm)
  rwa [heq]

/-- Over a nontrivial ring $R$, $\beta^* \alpha = 0$ implies $\alpha$ and $\beta$ are
prefix-incomparable. -/
theorem prefixIncomparable_of_ghostWord_mul_realWord_eq_zero (R : Type*) [CommRing R]
    [Nontrivial R] {d : ℕ} [NeZero d] {u v : Word d}
    (h : ghostWord R d v * realWord R d u = 0) : PrefixIncomparable u v := by
  rw [prefixIncomparable_iff]
  refine ⟨fun hpref ↦ ?_, fun hpref ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hpref
    rw [ghostWord_mul_realWord_of_prefix_right] at h
    exact one_ne_zero (show (1 : leavittAlgebra R d) = 0 by
      rw [← ghostWord_mul_realWord_self R d w, h, zero_mul])
  · obtain ⟨w, rfl⟩ := hpref
    rw [ghostWord_mul_realWord_of_prefix_left] at h
    exact one_ne_zero (show (1 : leavittAlgebra R d) = 0 by
      rw [← ghostWord_mul_realWord_self R d w, h, mul_zero])

private theorem mul_list_sum_eq_zero {ι A : Type*} [Ring A]
    (x : A) (l : List ι) (t : ι → A) (ht : ∀ b ∈ l, x * t b = 0) :
    x * (l.map t).sum = 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, mul_add, ht b List.mem_cons_self,
      ih fun c hc ↦ ht c (List.mem_cons_of_mem b hc), add_zero]

private theorem list_prod_one_add_eq_one_add_sum {ι A : Type*} [Ring A]
    (l : List ι) (t : ι → A) (ht : l.Pairwise fun a b ↦ t a * t b = 0) :
    (l.map fun a ↦ 1 + t a).prod = 1 + (l.map t).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at ht
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih ht.2]
    have hmul : t a * (l.map t).sum = 0 := mul_list_sum_eq_zero (t a) l t ht.1
    calc
      (1 + t a) * (1 + (l.map t).sum)
          = 1 + (l.map t).sum + t a + t a * (l.map t).sum := by noncomm_ring
      _ = 1 + (t a + (l.map t).sum) := by
          rw [hmul, add_zero]; abel

private theorem coe_units_list_prod {M : Type*} [Monoid M] (l : List Mˣ) :
    ((l.prod : Mˣ) : M) = (l.map fun u : Mˣ ↦ (u : M)).prod := by
  induction l with
  | nil => simp
  | cons u l ih => simp [ih]

/-- `lem:orthogonal-sum`: if $\beta_s^* \alpha_r = 0$ for all $1 \le r, s \le m$, then
$1 + \sum_{r=1}^m c_r \alpha_r \beta_r^*$ is a unit belonging to $\mathrm{LGL}_d(R)$. -/
theorem one_add_sum_realWord_mul_ghostWord_mem_leavittGL (R : Type*) [CommRing R]
    {d m : ℕ} [NeZero d] (α β : Fin m → Word d) (c : Fin m → R)
    (hortho : ∀ r s : Fin m, ghostWord R d (β s) * realWord R d (α r) = 0) :
    ∃ u ∈ leavittGL R d,
      (u : leavittAlgebra R d) =
        1 + ∑ r : Fin m,
          algebraMap R (leavittAlgebra R d) (c r) * realWord R d (α r) * ghostWord R d (β r) := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · refine ⟨1, one_mem _, ?_⟩
    have h01' : (0 : leavittAlgebra R d) = 1 := by
      rw [← map_zero (algebraMap R (leavittAlgebra R d)), Subsingleton.elim (0 : R) 1, map_one]
    have hsubL : Subsingleton (leavittAlgebra R d) := subsingleton_of_forall_eq 0 fun x ↦ by
      rw [← zero_mul x, h01', one_mul]
    exact Subsingleton.elim _ _
  · have hunit : ∀ r : Fin m, ∃ u ∈ leavittGL R d,
        (u : leavittAlgebra R d) =
          1 + algebraMap R (leavittAlgebra R d) (c r) * realWord R d (α r) *
            ghostWord R d (β r) := by
      intro r
      have hincomp := prefixIncomparable_of_ghostWord_mul_realWord_eq_zero R (hortho r r)
      obtain ⟨u, hu_mem, hu_val⟩ :=
        exists_leafMatrixSet_eq_one_add_smul_realWord_mul_ghostWord R hincomp (c r)
      exact ⟨u, leafMatrixSet_subset_leavittGL R d hu_mem, hu_val⟩
    choose u hu_mem hu_val using hunit
    refine ⟨((List.finRange m).map u).prod, Subgroup.list_prod_mem _ fun x hx ↦ ?_, ?_⟩
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      exact hu_mem r
    · rw [coe_units_list_prod, List.map_map]
      simp_rw [Function.comp_def, hu_val]
      rw [list_prod_one_add_eq_one_add_sum]
      · congr 1
      · refine List.Pairwise.imp (fun {r s} _ ↦ ?_) (List.nodup_finRange m)
        calc
          (algebraMap R (leavittAlgebra R d) (c r) * realWord R d (α r) * ghostWord R d (β r)) *
              (algebraMap R (leavittAlgebra R d) (c s) * realWord R d (α s) *
                ghostWord R d (β s))
              = algebraMap R (leavittAlgebra R d) (c r) * realWord R d (α r) *
                  algebraMap R (leavittAlgebra R d) (c s) *
                  (ghostWord R d (β r) * realWord R d (α s)) * ghostWord R d (β s) := by
                simp only [mul_assoc]
                rw [← mul_assoc (ghostWord R d (β r)) (algebraMap R _ (c s)),
                  ← Algebra.commutes (c s) (ghostWord R d (β r))]
                simp only [mul_assoc]
          _ = 0 := by rw [hortho s r, mul_zero, zero_mul]

/-! ### Corner transvections $1 + \rho a \sigma^*$ -/

/-- Nilpotence $(\rho a \sigma^*)^2 = 0$ for prefix-incomparable $\rho, \sigma$
(`thm:corner-transvections`). -/
theorem realWord_mul_mul_ghostWord_sq (R : Type*) [CommRing R] {d : ℕ}
    {ρ σ : Word d} (h : PrefixIncomparable ρ σ) (a : leavittAlgebra R d) :
    (realWord R d ρ * a * ghostWord R d σ) ^ 2 = 0 := by
  calc
    (realWord R d ρ * a * ghostWord R d σ) ^ 2
        = (realWord R d ρ * a * ghostWord R d σ) *
            (realWord R d ρ * a * ghostWord R d σ) := sq _
    _ = realWord R d ρ * a * (ghostWord R d σ * realWord R d ρ) * a * ghostWord R d σ := by
          simp only [mul_assoc]
    _ = 0 := by
          rw [ghostWord_mul_realWord_of_incomparable h.symm, mul_zero, zero_mul, zero_mul]

/-- The corner transvection $1 + \rho a \sigma^* \in L_R(1, d)^\times$ for prefix-incomparable
$\rho, \sigma$, with inverse $1 - \rho a \sigma^*$ (`thm:corner-transvections`). -/
noncomputable def cornerTransvectionUnit (R : Type*) [CommRing R] {d : ℕ}
    {ρ σ : Word d} (h : PrefixIncomparable ρ σ) (a : leavittAlgebra R d) :
    (leavittAlgebra R d)ˣ where
  val := 1 + realWord R d ρ * a * ghostWord R d σ
  inv := 1 - realWord R d ρ * a * ghostWord R d σ
  val_inv := by
    calc
      (1 + realWord R d ρ * a * ghostWord R d σ) *
          (1 - realWord R d ρ * a * ghostWord R d σ)
          = 1 - (realWord R d ρ * a * ghostWord R d σ) ^ 2 := by rw [sq]; noncomm_ring
      _ = 1 := by rw [realWord_mul_mul_ghostWord_sq R h a, sub_zero]
  inv_val := by
    calc
      (1 - realWord R d ρ * a * ghostWord R d σ) *
          (1 + realWord R d ρ * a * ghostWord R d σ)
          = 1 - (realWord R d ρ * a * ghostWord R d σ) ^ 2 := by rw [sq]; noncomm_ring
      _ = 1 := by rw [realWord_mul_mul_ghostWord_sq R h a, sub_zero]

/-- Underlying algebra element of `cornerTransvectionUnit`. -/
@[simp]
theorem coe_cornerTransvectionUnit (R : Type*) [CommRing R] {d : ℕ}
    {ρ σ : Word d} (h : PrefixIncomparable ρ σ) (a : leavittAlgebra R d) :
    ((cornerTransvectionUnit R h a : (leavittAlgebra R d)ˣ) : leavittAlgebra R d) =
      1 + realWord R d ρ * a * ghostWord R d σ := by
  rw [cornerTransvectionUnit]

/-- Inverse of a corner transvection: $(1 + \rho a \sigma^*)^{-1} = 1 + \rho (-a) \sigma^*$. -/
theorem cornerTransvectionUnit_inv (R : Type*) [CommRing R] {d : ℕ}
    {ρ σ : Word d} (h : PrefixIncomparable ρ σ) (a : leavittAlgebra R d) :
    (cornerTransvectionUnit R h a)⁻¹ = cornerTransvectionUnit R h (-a) := by
  ext
  rw [coe_cornerTransvectionUnit]
  change 1 - realWord R d ρ * a * ghostWord R d σ = 1 + realWord R d ρ * -a * ghostWord R d σ
  noncomm_ring

/-- Zero argument gives the identity corner transvection. -/
@[simp]
theorem cornerTransvectionUnit_zero (R : Type*) [CommRing R] {d : ℕ}
    {ρ σ : Word d} (h : PrefixIncomparable ρ σ) :
    cornerTransvectionUnit R h 0 = 1 := by
  ext
  simp

/-- Homomorphism property of corner transvections:
$(1 + \rho (a + b) \sigma^*) = (1 + \rho a \sigma^*)(1 + \rho b \sigma^*)$. -/
@[simp]
theorem cornerTransvectionUnit_add (R : Type*) [CommRing R] {d : ℕ}
    {ρ σ : Word d} (h : PrefixIncomparable ρ σ) (a b : leavittAlgebra R d) :
    cornerTransvectionUnit R h (a + b) =
      cornerTransvectionUnit R h a * cornerTransvectionUnit R h b := by
  ext
  simp only [Units.val_mul, coe_cornerTransvectionUnit]
  have hzero : (realWord R d ρ * a * ghostWord R d σ) *
      (realWord R d ρ * b * ghostWord R d σ) = 0 := by
    calc
      (realWord R d ρ * a * ghostWord R d σ) * (realWord R d ρ * b * ghostWord R d σ)
          = realWord R d ρ * a * (ghostWord R d σ * realWord R d ρ) * b * ghostWord R d σ := by
            simp only [mul_assoc]
      _ = 0 := by rw [ghostWord_mul_realWord_of_incomparable h.symm, mul_zero, zero_mul, zero_mul]
  calc
    1 + realWord R d ρ * (a + b) * ghostWord R d σ
        = (1 + realWord R d ρ * a * ghostWord R d σ) *
            (1 + realWord R d ρ * b * ghostWord R d σ) -
            (realWord R d ρ * a * ghostWord R d σ) *
              (realWord R d ρ * b * ghostWord R d σ) := by noncomm_ring
    _ = (1 + realWord R d ρ * a * ghostWord R d σ) *
          (1 + realWord R d ρ * b * ghostWord R d σ) := by rw [hzero, sub_zero]

private def wordOfRosePath {d : ℕ} :
    {u v : RoseQuiver d} → _root_.Quiver.Path u v → Word d
  | _, _, .nil => []
  | _, _, .cons p e => wordOfRosePath p ++ [e]

private theorem ghostPath_roseQuiver_eq_realWord (R : Type*) [CommRing R] {d : ℕ}
    {u v : RoseQuiver d} (p : _root_.Quiver.Path u v) :
    ghostPath R p = realWord R d (wordOfRosePath p) := by
  induction p with
  | nil => cases u; simp [wordOfRosePath]
  | cons p e ih =>
    rw [ghostPath_cons, ih, wordOfRosePath, realWord_append, realWord_singleton,
      RoseQuiver.petal_def e]

private theorem realPath_roseQuiver_eq_ghostWord (R : Type*) [CommRing R] {d : ℕ}
    {u v : RoseQuiver d} (p : _root_.Quiver.Path u v) :
    realPath R p = ghostWord R d (wordOfRosePath p) := by
  induction p with
  | nil => cases u; simp [wordOfRosePath]
  | cons p e ih =>
    rw [realPath_cons, ih, wordOfRosePath, ghostWord_append, ghostWord_singleton,
      RoseQuiver.petal_def e]

/-- `thm:corner-transvections`: for prefix-incomparable $\rho, \sigma$ and any
$a \in L_K(1, d)$, the corner transvection $1 + \rho a \sigma^*$ belongs to $\mathrm{LGL}_d(K)$. -/
theorem cornerTransvectionUnit_mem_leavittGL (K : Type*) [CommRing K] {d : ℕ} [NeZero d]
    {ρ σ : Word d} (h : PrefixIncomparable ρ σ) (a : leavittAlgebra K d) :
    cornerTransvectionUnit K h a ∈ leavittGL K d := by
  have ha : a ∈ Submodule.span K (ghostMonomialSet K (RoseQuiver d)) := by
    rw [span_ghostMonomialSet]
    exact Submodule.mem_top
  have hgen : ∀ z ∈ Submodule.span K (ghostMonomialSet K (RoseQuiver d)),
      ∀ r : K, cornerTransvectionUnit K h (r • z) ∈ leavittGL K d := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro x hx r
      obtain ⟨_, _, _, μ, ν, rfl⟩ := (mem_ghostMonomialSet_iff K (RoseQuiver d)).mp hx
      rw [ghostPath_roseQuiver_eq_realWord, realPath_roseQuiver_eq_ghostWord]
      have hincomp := prefixIncomparable_append_left h (wordOfRosePath μ) (wordOfRosePath ν)
      obtain ⟨u, hu_mem, hu_val⟩ :=
        exists_leafMatrixSet_eq_one_add_smul_realWord_mul_ghostWord K hincomp r
      have heq : cornerTransvectionUnit K h
          (r • (realWord K d (wordOfRosePath μ) * ghostWord K d (wordOfRosePath ν))) = u := by
        ext
        rw [coe_cornerTransvectionUnit, hu_val, Algebra.smul_def, realWord_append,
          ghostWord_append]
        have hassoc :
            realWord K d ρ * (algebraMap K (leavittAlgebra K d) r *
              (realWord K d (wordOfRosePath μ) * ghostWord K d (wordOfRosePath ν))) *
              ghostWord K d σ =
            (realWord K d ρ * algebraMap K (leavittAlgebra K d) r) *
              realWord K d (wordOfRosePath μ) *
              (ghostWord K d (wordOfRosePath ν) * ghostWord K d σ) := by
          simp only [mul_assoc]
        rw [hassoc, ← Algebra.commutes]
        simp only [mul_assoc]
      rw [heq]
      exact leafMatrixSet_subset_leavittGL K d hu_mem
    · intro r; simp
    · intro x y _ _ hx hy r
      rw [smul_add, cornerTransvectionUnit_add]
      exact mul_mem (hx r) (hy r)
    · intro c x _ hx r
      rw [smul_smul]
      exact hx (r * c)
  simpa using hgen a ha 1

/-! ### Non-closure of $\mathrm{LM}_2(K)$ under multiplication -/

/-- The counterexample element $x = 1 + (e + e^2) f^* \in L_K(1, 2)$ where $e = [0]$ and
$f = [1]$. -/
noncomputable def singleLeafCounterexample (K : Type*) [CommRing K] : leavittAlgebra K 2 :=
  1 + (realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1]

/-- Definitional expansion of `singleLeafCounterexample`. -/
theorem singleLeafCounterexample_def (K : Type*) [CommRing K] :
    singleLeafCounterexample K =
      1 + (realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1] := by
  rw [singleLeafCounterexample]

private theorem singleLeafCounterexample_nilpotent_sq (K : Type*) [CommRing K] :
    ((realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1]) ^ 2 = 0 := by
  have h01 : PrefixIncomparable ([0] : Word 2) [1] := by simp
  have h001 : PrefixIncomparable ([0] ++ [0] : Word 2) [1] := by simp
  rw [sq]
  calc
    ((realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1]) *
        ((realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1])
        = (realWord K 2 [0] + realWord K 2 ([0] ++ [0])) *
            (ghostWord K 2 [1] * realWord K 2 [0] +
              ghostWord K 2 [1] * realWord K 2 ([0] ++ [0])) *
            ghostWord K 2 [1] := by noncomm_ring
    _ = 0 := by
        rw [ghostWord_mul_realWord_of_incomparable h01.symm,
          ghostWord_mul_realWord_of_incomparable h001.symm, add_zero, mul_zero, zero_mul]

/-- The element $x = 1 + (e + e^2) f^*$ packaged as a unit of $L_K(1, 2)$. -/
noncomputable def singleLeafCounterexampleUnit (K : Type*) [CommRing K] :
    (leavittAlgebra K 2)ˣ where
  val := singleLeafCounterexample K
  inv := 1 - (realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1]
  val_inv := by
    rw [singleLeafCounterexample_def]
    calc
      (1 + (realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1]) *
          (1 - (realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1])
          = 1 - ((realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1]) ^ 2 := by
            rw [sq]; noncomm_ring
      _ = 1 := by rw [singleLeafCounterexample_nilpotent_sq K, sub_zero]
  inv_val := by
    rw [singleLeafCounterexample_def]
    calc
      (1 - (realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1]) *
          (1 + (realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1])
          = 1 - ((realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1]) ^ 2 := by
            rw [sq]; noncomm_ring
      _ = 1 := by rw [singleLeafCounterexample_nilpotent_sq K, sub_zero]

/-- Underlying algebra element of `singleLeafCounterexampleUnit`. -/
@[simp]
theorem coe_singleLeafCounterexampleUnit (K : Type*) [CommRing K] :
    ((singleLeafCounterexampleUnit K : (leavittAlgebra K 2)ˣ) : leavittAlgebra K 2) =
      singleLeafCounterexample K := by
  rw [singleLeafCounterexampleUnit]

/-- `prop:single-leaf-not-exhaustive` (explicit factorization in $\mathrm{LM}_2(K)$):
$1 + (e + e^2) f^* = (1 + e^2 f^*)(1 + e f^*)$ with both factors in $\mathrm{LM}_2(K)$. -/
theorem singleLeafCounterexampleUnit_eq_mul (K : Type*) [CommRing K] :
    ∃ u₁ ∈ leafMatrixSet K 2, ∃ u₂ ∈ leafMatrixSet K 2,
      (u₁ : leavittAlgebra K 2) = 1 + realWord K 2 ([0] ++ [0]) * ghostWord K 2 [1] ∧
        (u₂ : leavittAlgebra K 2) = 1 + realWord K 2 [0] * ghostWord K 2 [1] ∧
        singleLeafCounterexampleUnit K = u₁ * u₂ := by
  have h01 : PrefixIncomparable ([0] : Word 2) [1] := by simp
  have h001 : PrefixIncomparable ([0] ++ [0] : Word 2) [1] := by simp
  obtain ⟨u₁, hu₁_mem, hu₁_val⟩ :=
    exists_leafMatrixSet_eq_one_add_smul_realWord_mul_ghostWord K h001 1
  obtain ⟨u₂, hu₂_mem, hu₂_val⟩ :=
    exists_leafMatrixSet_eq_one_add_smul_realWord_mul_ghostWord K h01 1
  simp only [map_one, one_mul] at hu₁_val hu₂_val
  refine ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁_val, hu₂_val, ?_⟩
  ext
  rw [coe_singleLeafCounterexampleUnit, singleLeafCounterexample_def, Units.val_mul,
    hu₁_val, hu₂_val]
  calc
    1 + (realWord K 2 [0] + realWord K 2 ([0] ++ [0])) * ghostWord K 2 [1]
        = (1 + realWord K 2 ([0] ++ [0]) * ghostWord K 2 [1]) *
            (1 + realWord K 2 [0] * ghostWord K 2 [1]) -
            realWord K 2 ([0] ++ [0]) * (ghostWord K 2 [1] * realWord K 2 [0]) *
              ghostWord K 2 [1] := by noncomm_ring
    _ = (1 + realWord K 2 ([0] ++ [0]) * ghostWord K 2 [1]) *
          (1 + realWord K 2 [0] * ghostWord K 2 [1]) := by
        rw [ghostWord_mul_realWord_of_incomparable h01.symm, mul_zero, zero_mul, sub_zero]

/-- `prop:single-leaf-not-exhaustive` (membership in $\mathrm{LGL}_2(K)$):
$1 + (e + e^2) f^* = (1 + e^2 f^*)(1 + e f^*) \in \mathrm{LGL}_2(K)$. -/
theorem singleLeafCounterexampleUnit_mem_leavittGL (K : Type*) [CommRing K] :
    singleLeafCounterexampleUnit K ∈ leavittGL K 2 := by
  obtain ⟨u₁, hu₁_mem, u₂, hu₂_mem, _, _, heq⟩ := singleLeafCounterexampleUnit_eq_mul K
  rw [heq]
  exact mul_mem (leafMatrixSet_subset_leavittGL K 2 hu₁_mem)
    (leafMatrixSet_subset_leavittGL K 2 hu₂_mem)

private theorem mem_range_of_sum_smul_eq_add_three (K : Type*) [CommRing K] [Nontrivial K]
    {m : ℕ} (a : Fin m → K) (u : Fin m → Word 2)
    (w₁ w₂ w₃ : Word 2) (h₁₂ : w₁ ≠ w₂) (h₂₃ : w₂ ≠ w₃)
    (heq : ∑ i : Fin m, a i • realWord K 2 (u i) =
      realWord K 2 w₁ + realWord K 2 w₂ + realWord K 2 w₃) :
    w₂ ∈ Set.range u := by
  by_contra hw₂
  let s : Finset (Word 2) := (Finset.univ.image u) ∪ {w₁, w₂, w₃}
  let c : Word 2 → K := fun w ↦
    (∑ i : Fin m, if u i = w then a i else 0) +
      (if w = w₁ then -1 else 0) + (if w = w₂ then -1 else 0) + (if w = w₃ then -1 else 0)
  have h_wk : ∀ w₀ ∈ s,
      (∑ w ∈ s, (if w = w₀ then (-1 : K) else 0) • realWord K 2 w) = -realWord K 2 w₀ := by
    intro w₀ hw₀
    rw [Finset.sum_eq_single w₀]
    · simp
    · intro w _ hne; simp [hne]
    · intro h; exact absurd hw₀ h
  have hsum : ∑ w ∈ s, c w • realWord K 2 w = 0 := by
    simp only [c, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
    have h_u : ∑ w ∈ s, ∑ i : Fin m, (if u i = w then a i else 0) • realWord K 2 w =
        ∑ i : Fin m, a i • realWord K 2 (u i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (u i)]
      · simp
      · intro w _ hwu; simp [hwu.symm]
      · intro hui
        exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hui
    rw [h_u, h_wk w₁ (Finset.mem_union_right _ (by simp)),
      h_wk w₂ (Finset.mem_union_right _ (by simp)),
      h_wk w₃ (Finset.mem_union_right _ (by simp)), heq]
    abel
  have hcoeff := linearIndependent_iff'.mp (linearIndependent_realWord K (by decide : 2 ≤ 2))
    s c hsum w₂ (Finset.mem_union_right _ (by simp))
  have h_no_u : ∀ i : Fin m, u i ≠ w₂ := fun i h ↦ hw₂ ⟨i, h⟩
  simp only [c, h_no_u, ↓reduceIte, Finset.sum_const_zero, h₁₂.symm, h₂₃, zero_add,
    add_zero] at hcoeff
  exact one_ne_zero (neg_eq_zero.mp hcoeff)

/-- `prop:single-leaf-not-exhaustive` (non-membership in $\mathrm{LM}_2(K)$):
$1 + (e + e^2) f^* \notin \mathrm{LM}_2(K)$ over any nontrivial commutative ring $K$, so
$\mathrm{LM}_2(K)$ is not closed under multiplication. -/
theorem singleLeafCounterexampleUnit_notMem_leafMatrixSet (K : Type*) [CommRing K] [Nontrivial K] :
    singleLeafCounterexampleUnit K ∉ leafMatrixSet K 2 := by
  rintro ⟨n, A, B, M, hM⟩
  have hx : leafMatrix K A (M : Matrix (Fin n) (Fin n) K) B = singleLeafCounterexample K := by
    simpa [coe_leafMatrixUnit, coe_singleLeafCounterexampleUnit] using congrArg Units.val hM
  let ξ : CantorSpace 2 := fun k ↦ if k = 0 then 1 else 0
  obtain ⟨w, ⟨hwB, hξw⟩, _⟩ := isLeafSet_iff.mp B.isLeafSet ξ
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hwB
  by_cases hBj : B.word j = []
  · have hsub : Subsingleton (Fin n) := by
      refine ⟨fun j₁ j₂ ↦ ?_⟩
      by_contra hne
      have hincomp := prefixIncomparable_iff.mp (B.prefixIncomparable hne)
      rcases eq_or_ne j₁ j with rfl | hj₁
      · exact hincomp.1 (hBj ▸ List.nil_prefix)
      · rcases eq_or_ne j₂ j with rfl | hj₂
        · exact hincomp.2 (hBj ▸ List.nil_prefix)
        · have hincomp₁ := prefixIncomparable_iff.mp (B.prefixIncomparable (Ne.symm hj₁))
          exact hincomp₁.1 (hBj ▸ List.nil_prefix)
    have hAj : A.word j = [] := by
      by_contra hne
      have hpos : 0 < (A.word j).length := List.length_pos_iff.mpr hne
      obtain ⟨w₀, ⟨hw₀A, hξ₀w₀⟩, _⟩ := isLeafSet_iff.mp A.isLeafSet (fun _ ↦ 0)
      obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hw₀A
      obtain ⟨w₁, ⟨hw₁A, hξ₁w₁⟩, _⟩ := isLeafSet_iff.mp A.isLeafSet (fun _ ↦ 1)
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hw₁A
      rw [Subsingleton.elim i₀ j] at hξ₀w₀
      rw [Subsingleton.elim i₁ j] at hξ₁w₁
      have h0 := mem_cylinder_iff.mp hξ₀w₀ ⟨0, hpos⟩
      have h1 := mem_cylinder_iff.mp hξ₁w₁ ⟨0, hpos⟩
      simp [← h0] at h1
    have hx_scalar : singleLeafCounterexample K = algebraMap K (leavittAlgebra K 2) (M j j) := by
      rw [← hx, leafMatrix_def]
      rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
      · simp [hAj, hBj]
      · intro k _ hkj; exact absurd (Subsingleton.elim k j) hkj
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
      · intro k _ hkj; exact absurd (Subsingleton.elim k j) hkj
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hmul := congrArg (· * realWord K 2 [1]) hx_scalar
    simp only [singleLeafCounterexample_def, add_mul, one_mul, mul_assoc,
      ghostWord_mul_realWord_self, mul_one] at hmul
    have hlin : ∑ _ : Fin 1, M j j • realWord K 2 (([1] : Word 2)) =
        realWord K 2 [1] + realWord K 2 [0] + realWord K 2 ([0] ++ [0]) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Algebra.smul_def]
      rw [← hmul]; abel
    have hmem := mem_range_of_sum_smul_eq_add_three K (fun _ : Fin 1 ↦ M j j)
      (fun _ : Fin 1 ↦ [1]) [1] [0] ([0] ++ [0]) (by decide) (by decide) hlin
    obtain ⟨_, h01⟩ := hmem
    simp at h01
  · let r : ℕ := (B.word j).length - 1
    have hlen : (B.word j).length = r + 1 := by
      have hpos : 0 < (B.word j).length := List.length_pos_iff.mpr hBj
      omega
    have hBj_eq : B.word j = [1] ++ List.replicate r 0 := by
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk₁ _
        have hξk := mem_cylinder_iff.mp hξw ⟨k, hk₁⟩
        cases k with
        | zero =>
          simp only [ξ, ↓reduceIte] at hξk
          exact hξk.symm
        | succ k' =>
          simp only [ξ, Nat.succ_ne_zero, ↓reduceIte] at hξk
          simp [hξk]
    have hmul := congrArg (· * realWord K 2 (B.word j)) hx
    have hlhs : leafMatrix K A (M : Matrix (Fin n) (Fin n) K) B * realWord K 2 (B.word j) =
        ∑ i : Fin n, M i j • realWord K 2 (A.word i) := by
      rw [leafMatrix_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_eq_single j]
      · simp [Algebra.smul_def, mul_assoc]
      · intro k _ hkj
        simp [mul_assoc, B.ghostWord_mul_realWord K k j, hkj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hrhs : singleLeafCounterexample K * realWord K 2 (B.word j) =
        realWord K 2 ([1] ++ List.replicate r 0) +
          realWord K 2 ([0] ++ List.replicate r 0) +
          realWord K 2 (([0] ++ [0]) ++ List.replicate r 0) := by
      simp only [singleLeafCounterexample_def, add_mul, one_mul, mul_assoc]
      rw [hBj_eq, ghostWord_mul_realWord_of_prefix_left, ← realWord_append, ← realWord_append]
      abel
    have hlin : ∑ i : Fin n, M i j • realWord K 2 (A.word i) =
        realWord K 2 ([1] ++ List.replicate r 0) +
          realWord K 2 ([0] ++ List.replicate r 0) +
          realWord K 2 (([0] ++ [0]) ++ List.replicate r 0) :=
      hlhs.symm.trans (hmul.trans hrhs)
    have hmem₁ : [0] ++ List.replicate r 0 ∈ Set.range A.word :=
      mem_range_of_sum_smul_eq_add_three K (fun i ↦ M i j) A.word
        ([1] ++ List.replicate r 0) ([0] ++ List.replicate r 0)
        (([0] ++ [0]) ++ List.replicate r 0)
        (by intro h; have := congrArg List.head? h; simp at this)
        (by intro h; have := congrArg List.length h; simp at this)
        hlin
    have hlin' : ∑ i : Fin n, M i j • realWord K 2 (A.word i) =
        realWord K 2 ([1] ++ List.replicate r 0) +
          realWord K 2 (([0] ++ [0]) ++ List.replicate r 0) +
          realWord K 2 ([0] ++ List.replicate r 0) := by
      rw [hlin]; abel
    have hmem₂ : ([0] ++ [0]) ++ List.replicate r 0 ∈ Set.range A.word :=
      mem_range_of_sum_smul_eq_add_three K (fun i ↦ M i j) A.word
        ([1] ++ List.replicate r 0) (([0] ++ [0]) ++ List.replicate r 0)
        ([0] ++ List.replicate r 0)
        (by intro h; have := congrArg List.head? h; simp at this)
        (by intro h; have := congrArg List.length h; simp at this)
        hlin'
    obtain ⟨i₁, hi₁⟩ := hmem₁
    obtain ⟨i₂, hi₂⟩ := hmem₂
    have hi12 : i₁ ≠ i₂ := by
      rintro rfl
      have hlen12 := congrArg List.length (hi₁.symm.trans hi₂)
      simp at hlen12
    have hpref : A.word i₁ <+: A.word i₂ := by
      rw [hi₁, hi₂]
      refine ⟨[0], ?_⟩
      simp only [List.cons_append, List.nil_append]
      congr 1
      exact List.replicate_succ'.symm.trans List.replicate_succ
    exact (prefixIncomparable_iff.mp (A.prefixIncomparable hi12)).1 hpref

/-! ### Image of $E_n(L_K(1, d))$ under $\Theta_C$ -/

/-- `cor:elementary-image` (matrix formula):
$\Theta_C(I_n + a E_{ij}) = 1 + \gamma_i a \gamma_j^*$. -/
theorem thetaAlgEquiv_one_add_single (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (C : OrderedLeafSet d n) (i j : Fin n) (a : leavittAlgebra R d) :
    thetaAlgEquiv R C (1 + Matrix.single i j a) =
      1 + realWord R d (C.word i) * a * ghostWord R d (C.word j) := by
  rw [map_add, map_one, thetaAlgEquiv_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hqj; simp [hqj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro p _ hpi
    exact Finset.sum_eq_zero fun q _ ↦ by simp [hpi.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `cor:elementary-image` (unit formula): $\Theta_C(E_{ij}(a)) = 1 + \gamma_i a \gamma_j^*$
for $i \ne j$. -/
theorem thetaUnitsEquiv_transvectionUnit (R : Type*) [CommRing R] {d n : ℕ} [NeZero d]
    (C : OrderedLeafSet d n) {i j : Fin n} (hij : i ≠ j) (a : leavittAlgebra R d) :
    thetaUnitsEquiv R C (TauCeti.transvectionUnit hij a) =
      cornerTransvectionUnit R (C.prefixIncomparable hij) a := by
  ext
  rw [coe_thetaUnitsEquiv_apply, TauCeti.coe_transvectionUnit_eq_one_add_single,
    thetaAlgEquiv_one_add_single R C i j a, coe_cornerTransvectionUnit]

/-- `cor:elementary-image` and `prop:d-ary-elementary`: for every ordered $d$-ary leaf set $C$ of
cardinality $n$, $\Theta_C(E_n(L_K(1, d))) \le \mathrm{LGL}_d(K)$. -/
theorem map_elementarySubgroup_thetaUnitsEquiv_le_leavittGL (K : Type*) [CommRing K]
    {d n : ℕ} [NeZero d] (C : OrderedLeafSet d n) :
    (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)).map
      (thetaUnitsEquiv K C).toMonoidHom ≤ leavittGL K d := by
  rw [Subgroup.map_le_iff_le_comap, TauCeti.elementarySubgroup_le_iff]
  intro i j hij a
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, thetaUnitsEquiv_transvectionUnit]
  exact cornerTransvectionUnit_mem_leavittGL K (C.prefixIncomparable hij) a

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness instantiating `one_add_sum_realWord_mul_ghostWord_mem_leavittGL`
(`lem:orthogonal-sum`) on $\mathbb{Q}$ with $d = 2$, $m = 2$,
$\alpha = ([0, 0], [0, 1])$, $\beta = ([1, 0], [1, 1])$, together with
`singleLeafCounterexampleUnit_notMem_leafMatrixSet` (`prop:single-leaf-not-exhaustive`). -/
theorem witness_leafMatrix_and_orthogonalSum :
    (∃ u ∈ leavittGL ℚ 2,
      (u : leavittAlgebra ℚ 2) =
        1 + ∑ r : Fin 2,
          algebraMap ℚ (leavittAlgebra ℚ 2) ((![1, 2] : Fin 2 → ℚ) r) *
            realWord ℚ 2 ((![[0, 0], [0, 1]] : Fin 2 → Word 2) r) *
            ghostWord ℚ 2 ((![[1, 0], [1, 1]] : Fin 2 → Word 2) r)) ∧
      singleLeafCounterexampleUnit ℚ ∈ leavittGL ℚ 2 ∧
      singleLeafCounterexampleUnit ℚ ∉ leafMatrixSet ℚ 2 := by
  refine ⟨one_add_sum_realWord_mul_ghostWord_mem_leavittGL ℚ
      (![[0, 0], [0, 1]]) (![[1, 0], [1, 1]]) ![1, 2] ?_,
    singleLeafCounterexampleUnit_mem_leavittGL ℚ,
    singleLeafCounterexampleUnit_notMem_leafMatrixSet ℚ⟩
  intro r s
  apply ghostWord_mul_realWord_of_incomparable
  rw [prefixIncomparable_iff]
  fin_cases r <;> fin_cases s <;> decide

end Papers.arxiv_2607_10351

end
