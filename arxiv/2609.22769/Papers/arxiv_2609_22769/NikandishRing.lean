module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Nikandish,
   "Annihilating-Ideal Graphs and Orthogonality Graphs over F_2", arXiv:2609.22769 (v2),
   https://arxiv.org/abs/2609.22769. Original paper copyright (c) 2026 R. Nikandish,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# The Nikandish Local Ring over $\mathbb{F}_2$ and Its Ideal Lattice

We formalize the finite commutative local ring
$$R_n = \frac{\mathbb{F}_2[x_1, \ldots, x_n, z]}
  {(z^2,\, z x_i,\, x_i x_j\ (i \neq j),\, x_i^2 - z)}$$
and the structure of its ideal lattice from Section 2 (`lines 176–288` and `317–348`) of
R. Nikandish, *"Annihilating-Ideal Graphs and Orthogonality Graphs over $\mathbb{F}_2$"*
(`arXiv:2609.22769v2`, `counter_example.tex`, proved in
`namespace Papers.arxiv_2609_22769` under standard Lean axioms).

1. **Multivariate polynomial quotient presentation**: `nikandishRelSet`, `nikandishRelIdeal`, and
   `NikandishRing` construct $R_n$ genuinely as a quotient of
   `MvPolynomial (Fin n ⊕ Unit) (ZMod 2)`, equipped with generators `NikandishRing.x`,
   `NikandishRing.z`, the $\mathbb{F}_2$-linear coordinate embedding `NikandishRing.vecEmb`, the
   defining relations, and the dot-product multiplication identity
   `vecEmb n u * vecEmb n v = dotProductBilin (ZMod 2) (ZMod 2) u v • z n`.
2. **Normal-form linear equivalence and cardinality**: `NikandishRing.reprLinearEquiv` establishes
   the $\mathbb{F}_2$-linear isomorphism
   `NikandishRing n ≃ₗ[ZMod 2] ZMod 2 × (Fin n → ZMod 2) × ZMod 2`, yielding unique coordinate
   expressions (`existsUnique_repr`), finiteness and exact cardinality $|R_n| = 2^{n+2}$
   (`card_eq`, `natCard_eq`), `z n ≠ 0`, injectivity of `vecEmb n`, and non-reducedness
   (`not_isReduced`).
3. **Local ring structure and maximal-ideal powers**: `NikandishRing.instIsLocalRing` shows that
   $R_n$ is a local ring with maximal ideal `maxIdeal n = Ideal.span ({z n} ∪ Set.range (x n))`,
   satisfying `maxIdeal n ^ 2 = Ideal.span {z n}` for $n \ge 1$ (`maxIdeal 0 ^ 2 = ⊥` at $n = 0$)
   and `maxIdeal n ^ 3 = ⊥` for all $n$.
4. **Subspace-to-ideal bijection and Euclidean-dual multiplication**: Every nonzero proper ideal of
   $R_n$ contains $z$ (`z_mem_of_ne_bot_of_ne_top`), the map $U \mapsto I_U = (z) + U$
   (`idealOfSubspace`) gives bijections onto both nonzero proper ideals (`idealOfSubspaceEquiv`)
   and nonzero annihilating ideals (`idealOfSubspaceAnnEquiv`), and $I_U I_W = 0$ holds if and only
   if $U \le W^\perp$ (`idealOfSubspace_mul_eq_bot_iff`).

## Main declarations

* `nikandishRelSet`, `nikandishRelIdeal`, `NikandishRing`: defining polynomial relations, relation
  ideal, and quotient ring $R_n$.
* `NikandishRing.x`, `NikandishRing.z`, `NikandishRing.vecEmb`: coordinate generators $x_i$, socle
  generator $z$, and $\mathbb{F}_2$-linear embedding of $\mathbb{F}_2^n$.
* `NikandishRing.x_sq`, `NikandishRing.x_mul_x_of_ne`, `NikandishRing.z_mul_x`,
  `NikandishRing.z_sq`, `NikandishRing.vecEmb_mul_vecEmb`: defining relations and bilinear
  multiplication law in $R_n$.
* `NikandishRing.reprLinearEquiv`, `NikandishRing.existsUnique_repr`, `NikandishRing.card_eq`,
  `NikandishRing.natCard_eq`, `NikandishRing.z_ne_zero`, `NikandishRing.vecEmb_injective`,
  `NikandishRing.not_isReduced`: normal-form equivalence, cardinality $|R_n| = 2^{n+2}$, and
  non-reducedness.
* `NikandishRing.maxIdeal`, `NikandishRing.instIsLocalRing`,
  `NikandishRing.maxIdeal_eq_maximalIdeal`, `NikandishRing.maxIdeal_sq_eq_span_z`,
  `NikandishRing.maxIdeal_sq_zero`, `NikandishRing.maxIdeal_cube_eq_bot`: maximal ideal, local
  ring instance, and powers $\mathfrak{m}^2$ and $\mathfrak{m}^3$.
* `NikandishRing.z_mem_of_ne_bot_of_ne_top`, `NikandishRing.idealOfSubspace`,
  `NikandishRing.idealOfSubspaceEquiv`, `NikandishRing.idealOfSubspaceAnnEquiv`,
  `NikandishRing.idealOfSubspace_mul_eq_bot_iff`,
  `NikandishRing.idealOfSubspace_mul_eq_bot_iff_forall`: containment of $z$, subspace-ideal
  bijections, and orthogonality criterion for ideal annihilation.

## Source correspondence

* `counter_example.tex` (`arXiv:2609.22769v2`, Section 2):
  - Quotient presentation and defining relations (`lines 187–199`): `nikandishRelSet`,
    `nikandishRelIdeal`, `NikandishRing`, `NikandishRing.x`, `NikandishRing.z`,
    `NikandishRing.x_sq`, `NikandishRing.x_mul_x_of_ne`, `NikandishRing.z_mul_x`,
    `NikandishRing.z_sq`.
  - Unique normal form and cardinality $|R_n| = 2^{n+2}$ (`lines 200–209`):
    `NikandishRing.reprLinearEquiv`, `NikandishRing.existsUnique_repr`, `NikandishRing.card_eq`,
    `NikandishRing.natCard_eq`.
  - Maximal ideal $\mathfrak{m} = (x_1, \ldots, x_n, z)$ and its powers (`lines 211–220`):
    `NikandishRing.maxIdeal`, `NikandishRing.instIsLocalRing`,
    `NikandishRing.maxIdeal_eq_maximalIdeal`, `NikandishRing.maxIdeal_sq_eq_span_z`,
    `NikandishRing.maxIdeal_sq_zero`, `NikandishRing.maxIdeal_cube_eq_bot`.
  - Multiplication formula  (`lines 222–240`): `NikandishRing.vecEmb`,
    `NikandishRing.vecEmb_mul_vecEmb`, `NikandishRing.vecEmb_mul_vecEmb_eq_dotProduct`.
  - Containment of $z$ in nonzero proper ideals (`lines 242–258`):
    `NikandishRing.z_mem_of_ne_bot_of_ne_top`.
  - Bijection $U \mapsto I_U = (z) + U$ (`lines 260–288`): `NikandishRing.idealOfSubspace`,
    `NikandishRing.idealOfSubspaceEquiv`, `NikandishRing.idealOfSubspaceAnnEquiv`.
  - Ideal-product orthogonality $I_U I_W = 0 \iff U \perp W$ (`lines 317–323`, `330–348`):
    `NikandishRing.idealOfSubspace_mul_eq_bot_iff`,
    `NikandishRing.idealOfSubspace_mul_eq_bot_iff_forall`.
-/

public noncomputable section

namespace Papers.arxiv_2609_22769

/-! ### 1. Defining Multivariate Polynomial Quotient Ring -/

/-- The set of defining polynomial relations
$\{z^2\} \cup \{z x_i\} \cup \{x_i x_j \mid i \neq j\} \cup \{x_i^2 - z\}$ in
$\mathbb{F}_2[x_1, \ldots, x_n, z]$, where `.inl i` indexes $x_i$ and `.inr ()` indexes $z$. -/
@[expose]
def nikandishRelSet (n : ℕ) : Set (MvPolynomial (Fin n ⊕ Unit) (ZMod 2)) :=
  {MvPolynomial.X (.inr ()) ^ 2} ∪
    (Set.range fun i : Fin n ↦ MvPolynomial.X (.inr ()) * MvPolynomial.X (.inl i)) ∪
    {p | ∃ i j : Fin n, i ≠ j ∧ p = MvPolynomial.X (.inl i) * MvPolynomial.X (.inl j)} ∪
    (Set.range fun i : Fin n ↦ MvPolynomial.X (.inl i) ^ 2 - MvPolynomial.X (.inr ()))

/-- Unfolding equation for `nikandishRelSet`. -/
theorem nikandishRelSet_def (n : ℕ) :
    nikandishRelSet n =
      {MvPolynomial.X (.inr ()) ^ 2} ∪
        (Set.range fun i : Fin n ↦ MvPolynomial.X (.inr ()) * MvPolynomial.X (.inl i)) ∪
        {p | ∃ i j : Fin n, i ≠ j ∧ p = MvPolynomial.X (.inl i) * MvPolynomial.X (.inl j)} ∪
        (Set.range fun i : Fin n ↦ MvPolynomial.X (.inl i) ^ 2 - MvPolynomial.X (.inr ())) :=
  rfl

/-- The ideal of $\mathbb{F}_2[x_1, \ldots, x_n, z]$ generated by `nikandishRelSet n`. -/
@[expose]
def nikandishRelIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n ⊕ Unit) (ZMod 2)) :=
  Ideal.span (nikandishRelSet n)

/-- Unfolding equation for `nikandishRelIdeal`. -/
theorem nikandishRelIdeal_def (n : ℕ) :
    nikandishRelIdeal n = Ideal.span (nikandishRelSet n) :=
  rfl

/-- The finite commutative local ring
$R_n = \mathbb{F}_2[x_1, \ldots, x_n, z] / (z^2, z x_i, x_i x_j\ (i \neq j), x_i^2 - z)$. -/
abbrev NikandishRing (n : ℕ) : Type :=
  MvPolynomial (Fin n ⊕ Unit) (ZMod 2) ⧸ nikandishRelIdeal n

namespace NikandishRing

/-- The $i$-th coordinate generator $x_i$ in `NikandishRing n`. -/
@[expose]
def x (n : ℕ) (i : Fin n) : NikandishRing n :=
  Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X (.inl i))

/-- Unfolding equation for `x`. -/
theorem x_def (n : ℕ) (i : Fin n) :
    x n i = Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X (.inl i)) :=
  rfl

/-- The nilpotent socle generator $z$ in `NikandishRing n`. -/
@[expose]
def z (n : ℕ) : NikandishRing n :=
  Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X (.inr ()))

/-- Unfolding equation for `z`. -/
theorem z_def (n : ℕ) :
    z n = Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X (.inr ())) :=
  rfl

/-- The $\mathbb{F}_2$-linear embedding $\mathbb{F}_2^n \to R_n$ sending a vector $u$ to
$\sum_{i=1}^n u_i x_i$. -/
@[expose]
def vecEmb (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] NikandishRing n where
  toFun u := ∑ i : Fin n, u i • x n i
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Unfolding equation for `vecEmb`. -/
theorem vecEmb_def (n : ℕ) :
    (vecEmb n : (Fin n → ZMod 2) → NikandishRing n) = fun u ↦ ∑ i : Fin n, u i • x n i :=
  rfl

/-- Evaluation equation for `vecEmb` applied to a vector. -/
theorem vecEmb_apply {n : ℕ} (u : Fin n → ZMod 2) :
    vecEmb n u = ∑ i : Fin n, u i • x n i :=
  rfl

/-- Unfolding equation for `vecEmb` applied to a standard basis vector `Pi.single i 1`. -/
@[simp, grind =]
theorem vecEmb_single_one {n : ℕ} (i : Fin n) :
    vecEmb n (Pi.single i 1) = x n i := by
  classical
  rw [vecEmb_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma mk_eq_zero_of_mem_relSet {n : ℕ} {p : MvPolynomial (Fin n ⊕ Unit) (ZMod 2)}
    (hp : p ∈ nikandishRelSet n) :
    Ideal.Quotient.mk (nikandishRelIdeal n) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

/-- Every coordinate generator squares to $z$: $x_i^2 = z$. -/
@[simp, grind =]
theorem x_sq (n : ℕ) (i : Fin n) : x n i ^ 2 = z n := by
  have hrel : MvPolynomial.X (.inl i) ^ 2 - MvPolynomial.X (.inr ()) ∈ nikandishRelSet n :=
    Or.inr ⟨i, rfl⟩
  have h0 := mk_eq_zero_of_mem_relSet hrel
  rw [map_sub, map_pow, sub_eq_zero] at h0
  exact h0

/-- Self-product form of `x_sq`: $x_i \cdot x_i = z$. -/
@[simp, grind =]
theorem x_mul_self (n : ℕ) (i : Fin n) : x n i * x n i = z n := by
  rw [← sq, x_sq]

/-- Distinct coordinate generators annihilate one another: $x_i x_j = 0$ for $i \neq j$. -/
theorem x_mul_x_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) : x n i * x n j = 0 := by
  have hrel : MvPolynomial.X (.inl i) * MvPolynomial.X (.inl j) ∈ nikandishRelSet n :=
    Or.inl (Or.inr ⟨i, j, h, rfl⟩)
  simpa only [map_mul, x_def] using mk_eq_zero_of_mem_relSet hrel

/-- The generator $z$ annihilates every coordinate generator on the left: $z x_i = 0$. -/
@[simp, grind =]
theorem z_mul_x (n : ℕ) (i : Fin n) : z n * x n i = 0 := by
  have hrel : MvPolynomial.X (.inr ()) * MvPolynomial.X (.inl i) ∈ nikandishRelSet n :=
    Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  simpa only [map_mul, x_def, z_def] using mk_eq_zero_of_mem_relSet hrel

/-- The generator $z$ annihilates every coordinate generator on the right: $x_i z = 0$. -/
@[simp, grind =]
theorem x_mul_z (n : ℕ) (i : Fin n) : x n i * z n = 0 := by
  rw [mul_comm, z_mul_x]

/-- The generator $z$ squares to zero: $z^2 = 0$. -/
@[simp, grind =]
theorem z_sq (n : ℕ) : z n ^ 2 = 0 := by
  have hrel : MvPolynomial.X (.inr ()) ^ 2 ∈ nikandishRelSet n :=
    Or.inl (Or.inl (Or.inl rfl))
  simpa only [map_pow, z_def] using mk_eq_zero_of_mem_relSet hrel

/-- Self-product form of `z_sq`: $z \cdot z = 0$. -/
@[simp, grind =]
theorem z_mul_self (n : ℕ) : z n * z n = 0 := by
  rw [← sq, z_sq]

/-- Multiplying any embedded vector on the left by $z$ gives zero. -/
@[simp, grind =]
theorem z_mul_vecEmb {n : ℕ} (u : Fin n → ZMod 2) : z n * vecEmb n u = 0 := by
  rw [vecEmb_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_smul_comm, z_mul_x, smul_zero]

/-- Multiplying any embedded vector on the right by $z$ gives zero. -/
@[simp, grind =]
theorem vecEmb_mul_z {n : ℕ} (u : Fin n → ZMod 2) : vecEmb n u * z n = 0 := by
  rw [mul_comm, z_mul_vecEmb]

/-- In `NikandishRing n`, multiplying two embedded vectors yields `u ⬝ᵥ v` times `z n`. -/
theorem vecEmb_mul_vecEmb_eq_dotProduct {n : ℕ} (u v : Fin n → ZMod 2) :
    vecEmb n u * vecEmb n v = (u ⬝ᵥ v) • z n := by
  classical
  rw [vecEmb_apply, vecEmb_apply, Finset.sum_mul]
  have hinner (i : Fin n) :
      u i • x n i * ∑ j : Fin n, v j • x n j = (u i * v i) • z n := by
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, x_mul_self]
    · intro j _ hji
      rw [smul_mul_smul_comm, x_mul_x_of_ne hji.symm, smul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  simp_rw [hinner, ← Finset.sum_smul]
  rfl

/-- Bilinear-form version of the vector multiplication law in `NikandishRing n`:
`vecEmb n u * vecEmb n v = dotProductBilin (ZMod 2) (ZMod 2) u v • z n`. -/
@[simp, grind =]
theorem vecEmb_mul_vecEmb {n : ℕ} (u v : Fin n → ZMod 2) :
    vecEmb n u * vecEmb n v = dotProductBilin (ZMod 2) (ZMod 2) u v • z n := by
  rw [dotProductBilin_apply_apply, vecEmb_mul_vecEmb_eq_dotProduct]

/-! ### 2. Unique Normal Form, Finiteness, and Cardinality $|R_n| = 2^{n+2}$ -/

private structure ModelCarrier (n : ℕ) where
  val : ZMod 2 × (Fin n → ZMod 2) × ZMod 2

@[ext]
private lemma ModelCarrier.ext {n : ℕ} {x y : ModelCarrier n} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

private instance instZeroModelCarrier (n : ℕ) : Zero (ModelCarrier n) := ⟨⟨0⟩⟩
private instance instOneModelCarrier (n : ℕ) : One (ModelCarrier n) := ⟨⟨(1, 0, 0)⟩⟩
private instance instAddModelCarrier (n : ℕ) : Add (ModelCarrier n) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private instance instNegModelCarrier (n : ℕ) : Neg (ModelCarrier n) :=
  ⟨fun x ↦ ⟨-x.val⟩⟩
private instance instSubModelCarrier (n : ℕ) : Sub (ModelCarrier n) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
private instance instSMulNatModelCarrier (n : ℕ) : SMul ℕ (ModelCarrier n) :=
  ⟨fun k x ↦ ⟨k • x.val⟩⟩
private instance instSMulIntModelCarrier (n : ℕ) : SMul ℤ (ModelCarrier n) :=
  ⟨fun k x ↦ ⟨k • x.val⟩⟩
private instance instMulModelCarrier (n : ℕ) : Mul (ModelCarrier n) :=
  ⟨fun x y ↦ ⟨(x.val.1 * y.val.1,
    x.val.1 • y.val.2.1 + y.val.1 • x.val.2.1,
    x.val.1 * y.val.2.2 + y.val.1 * x.val.2.2 + x.val.2.1 ⬝ᵥ y.val.2.1)⟩⟩
private instance instNatCastModelCarrier (n : ℕ) : NatCast (ModelCarrier n) :=
  ⟨fun k ↦ ⟨((k : ZMod 2), 0, 0)⟩⟩
private instance instIntCastModelCarrier (n : ℕ) : IntCast (ModelCarrier n) :=
  ⟨fun k ↦ ⟨((k : ZMod 2), 0, 0)⟩⟩

@[simp] private lemma ModelCarrier.val_zero (n : ℕ) : (0 : ModelCarrier n).val = 0 := rfl
@[simp] private lemma ModelCarrier.val_one (n : ℕ) : (1 : ModelCarrier n).val = (1, 0, 0) := rfl
@[simp] private lemma ModelCarrier.val_add {n : ℕ} (x y : ModelCarrier n) :
    (x + y).val = x.val + y.val := rfl
@[simp] private lemma ModelCarrier.val_neg {n : ℕ} (x : ModelCarrier n) :
    (-x).val = -x.val := rfl
@[simp] private lemma ModelCarrier.val_sub {n : ℕ} (x y : ModelCarrier n) :
    (x - y).val = x.val - y.val := rfl
@[simp] private lemma ModelCarrier.val_nsmul {n : ℕ} (k : ℕ) (x : ModelCarrier n) :
    (k • x).val = k • x.val := rfl
@[simp] private lemma ModelCarrier.val_zsmul {n : ℕ} (k : ℤ) (x : ModelCarrier n) :
    (k • x).val = k • x.val := rfl
@[simp] private lemma ModelCarrier.val_natCast {n : ℕ} (k : ℕ) :
    (k : ModelCarrier n).val = ((k : ZMod 2), 0, 0) := rfl
@[simp] private lemma ModelCarrier.val_intCast {n : ℕ} (k : ℤ) :
    (k : ModelCarrier n).val = ((k : ZMod 2), 0, 0) := rfl
@[simp] private lemma ModelCarrier.val_mul {n : ℕ} (x y : ModelCarrier n) :
    (x * y).val = (x.val.1 * y.val.1,
      x.val.1 • y.val.2.1 + y.val.1 • x.val.2.1,
      x.val.1 * y.val.2.2 + y.val.1 * x.val.2.2 + x.val.2.1 ⬝ᵥ y.val.2.1) := rfl

private instance instAddCommGroupModelCarrier (n : ℕ) : AddCommGroup (ModelCarrier n) :=
  Function.Injective.addCommGroup ModelCarrier.val
    (fun _ _ ↦ ModelCarrier.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instCommRingModelCarrier (n : ℕ) : CommRing (ModelCarrier n) where
  toAddCommGroup := instAddCommGroupModelCarrier n
  one := 1
  mul := (· * ·)
  natCast := Nat.cast
  intCast := Int.cast
  natCast_zero := ModelCarrier.ext (by ext <;> simp)
  natCast_succ k := ModelCarrier.ext (by ext <;> simp)
  intCast_ofNat k := ModelCarrier.ext (by ext <;> simp)
  intCast_negSucc k := ModelCarrier.ext (by ext <;> simp [Int.negSucc_eq])
  one_mul x := ModelCarrier.ext (by rcases x with ⟨⟨a, u, c⟩⟩; ext <;> simp)
  mul_one x := ModelCarrier.ext (by rcases x with ⟨⟨a, u, c⟩⟩; ext <;> simp)
  zero_mul x := ModelCarrier.ext (by rcases x with ⟨⟨a, u, c⟩⟩; ext <;> simp)
  mul_zero x := ModelCarrier.ext (by rcases x with ⟨⟨a, u, c⟩⟩; ext <;> simp)
  mul_comm x y := ModelCarrier.ext (by
    rcases x with ⟨⟨a₁, u₁, c₁⟩⟩
    rcases y with ⟨⟨a₂, u₂, c₂⟩⟩
    simp only [ModelCarrier.val_mul]
    refine Prod.ext (mul_comm _ _) (Prod.ext (add_comm _ _) ?_)
    rw [dotProduct_comm u₁ u₂]
    ring)
  left_distrib x y w := ModelCarrier.ext (by
    rcases x with ⟨⟨a₁, u₁, c₁⟩⟩
    rcases y with ⟨⟨a₂, u₂, c₂⟩⟩
    rcases w with ⟨⟨a₃, u₃, c₃⟩⟩
    ext
    · exact mul_add _ _ _
    · simp only [ModelCarrier.val_mul, ModelCarrier.val_add, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [ModelCarrier.val_mul, ModelCarrier.val_add, Prod.fst_add, Prod.snd_add,
        dotProduct_add]
      ring)
  right_distrib x y w := ModelCarrier.ext (by
    rcases x with ⟨⟨a₁, u₁, c₁⟩⟩
    rcases y with ⟨⟨a₂, u₂, c₂⟩⟩
    rcases w with ⟨⟨a₃, u₃, c₃⟩⟩
    ext
    · exact add_mul _ _ _
    · simp only [ModelCarrier.val_mul, ModelCarrier.val_add, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [ModelCarrier.val_mul, ModelCarrier.val_add, Prod.fst_add, Prod.snd_add,
        add_dotProduct]
      ring)
  mul_assoc x y w := ModelCarrier.ext (by
    rcases x with ⟨⟨a₁, u₁, c₁⟩⟩
    rcases y with ⟨⟨a₂, u₂, c₂⟩⟩
    rcases w with ⟨⟨a₃, u₃, c₃⟩⟩
    simp only [ModelCarrier.val_mul]
    refine Prod.ext (mul_assoc _ _ _) (Prod.ext ?_ ?_)
    · ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)

private def modelValAddHom (n : ℕ) : ModelCarrier n →+ ZMod 2 × (Fin n → ZMod 2) × ZMod 2 where
  toFun := ModelCarrier.val
  map_zero' := rfl
  map_add' _ _ := rfl

private def modelScalarHom (n : ℕ) : ZMod 2 →+* ModelCarrier n where
  toFun a := ⟨(a, 0, 0)⟩
  map_one' := rfl
  map_mul' a b := ModelCarrier.ext (by ext <;> simp)
  map_zero' := ModelCarrier.ext (by ext <;> simp)
  map_add' a b := ModelCarrier.ext (by ext <;> simp)

private def modelGen (n : ℕ) : Fin n ⊕ Unit → ModelCarrier n
  | .inl i => ⟨(0, Pi.single i 1, 0)⟩
  | .inr () => ⟨(0, 0, 1)⟩

private def modelEvalHom (n : ℕ) : MvPolynomial (Fin n ⊕ Unit) (ZMod 2) →+* ModelCarrier n :=
  MvPolynomial.eval₂Hom (modelScalarHom n) (modelGen n)

private lemma modelEvalHom_eq_zero_of_mem_relSet {n : ℕ}
    {p : MvPolynomial (Fin n ⊕ Unit) (ZMod 2)} (hp : p ∈ nikandishRelSet n) :
    modelEvalHom n p = 0 := by
  rcases hp with ((hp | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) | ⟨i, rfl⟩
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [map_pow, sq, modelEvalHom, MvPolynomial.eval₂Hom_X', modelGen]
    exact ModelCarrier.ext (by ext <;> simp)
  · rw [map_mul, modelEvalHom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', modelGen,
      modelGen]
    exact ModelCarrier.ext (by ext <;> simp)
  · rw [map_mul, modelEvalHom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', modelGen,
      modelGen]
    refine ModelCarrier.ext ?_
    ext
    · simp
    · simp
    · simp [Pi.single_eq_of_ne hij.symm]
  · rw [map_sub, map_pow, sq, modelEvalHom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
      modelGen, modelGen]
    exact ModelCarrier.ext (by ext <;> simp)

private def toModelRingHom (n : ℕ) : NikandishRing n →+* ModelCarrier n :=
  Ideal.Quotient.lift (nikandishRelIdeal n) (modelEvalHom n) fun p hp ↦ by
    rw [← RingHom.mem_ker]
    refine Ideal.span_le.mpr ?_ hp
    intro q hq
    exact RingHom.mem_ker.mpr (modelEvalHom_eq_zero_of_mem_relSet hq)

private lemma toModelRingHom_algebraMap (n : ℕ) (a : ZMod 2) :
    (toModelRingHom n (algebraMap (ZMod 2) (NikandishRing n) a)).val = (a, 0, 0) := by
  have h : algebraMap (ZMod 2) (NikandishRing n) a =
      Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.C a) := rfl
  rw [h, toModelRingHom, Ideal.Quotient.lift_mk, modelEvalHom, MvPolynomial.eval₂Hom_C,
    modelScalarHom]
  rfl

private lemma toModelRingHom_x (n : ℕ) (i : Fin n) :
    (toModelRingHom n (x n i)).val = (0, Pi.single i 1, 0) := by
  rw [x_def, toModelRingHom, Ideal.Quotient.lift_mk, modelEvalHom, MvPolynomial.eval₂Hom_X',
    modelGen]

private lemma toModelRingHom_z (n : ℕ) :
    (toModelRingHom n (z n)).val = (0, 0, 1) := by
  rw [z_def, toModelRingHom, Ideal.Quotient.lift_mk, modelEvalHom, MvPolynomial.eval₂Hom_X',
    modelGen]

private lemma toModelRingHom_smul_val (n : ℕ) (a : ZMod 2) (r : NikandishRing n) :
    (toModelRingHom n (a • r)).val = a • (toModelRingHom n r).val := by
  rw [Algebra.smul_def, map_mul]
  have ha : toModelRingHom n (algebraMap (ZMod 2) (NikandishRing n) a) = ⟨(a, 0, 0)⟩ :=
    ModelCarrier.ext (toModelRingHom_algebraMap n a)
  rw [ha]
  rcases toModelRingHom n r with ⟨⟨b, u, c⟩⟩
  ext <;> simp [smul_eq_mul]

private lemma toModelRingHom_vecEmb (n : ℕ) (u : Fin n → ZMod 2) :
    (toModelRingHom n (vecEmb n u)).val = (0, u, 0) := by
  have hmap : ∀ r : NikandishRing n,
      (toModelRingHom n r).val = modelValAddHom n (toModelRingHom n r) := fun _ ↦ rfl
  rw [hmap, vecEmb_apply, map_sum, map_sum]
  have hterm (i : Fin n) :
      modelValAddHom n (toModelRingHom n (u i • x n i)) = (0, Pi.single i (u i), 0) := by
    rw [← hmap, toModelRingHom_smul_val, toModelRingHom_x]
    ext j
    · simp
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    · simp
  simp_rw [hterm]
  ext j
  · rw [Prod.fst_sum]
    simp
  · rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · rw [Prod.snd_sum, Prod.snd_sum]
    simp

private def toReprLinearMap (n : ℕ) :
    NikandishRing n →ₗ[ZMod 2] ZMod 2 × (Fin n → ZMod 2) × ZMod 2 where
  toFun r := (toModelRingHom n r).val
  map_add' r s := by
    rw [map_add, ModelCarrier.val_add]
  map_smul' c r := toModelRingHom_smul_val n c r

private def ofReprLinearMap (n : ℕ) :
    (ZMod 2 × (Fin n → ZMod 2) × ZMod 2) →ₗ[ZMod 2] NikandishRing n where
  toFun p := algebraMap (ZMod 2) (NikandishRing n) p.1 + vecEmb n p.2.1 + p.2.2 • z n
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  map_smul' c p := by
    rcases p with ⟨a, b, d⟩
    change algebraMap (ZMod 2) (NikandishRing n) (c * a) + vecEmb n (c • b) + (c * d) • z n =
      c • (algebraMap (ZMod 2) (NikandishRing n) a + vecEmb n b + d • z n)
    rw [map_mul, map_smul, mul_smul, smul_add, smul_add, ← Algebra.smul_def]

private lemma toReprLinearMap_ofReprLinearMap {n : ℕ}
    (p : ZMod 2 × (Fin n → ZMod 2) × ZMod 2) :
    toReprLinearMap n (ofReprLinearMap n p) = p := by
  rcases p with ⟨a, b, c⟩
  simp only [toReprLinearMap, ofReprLinearMap, LinearMap.coe_mk, AddHom.coe_mk, map_add,
    toModelRingHom_algebraMap, toModelRingHom_vecEmb, toModelRingHom_smul_val, toModelRingHom_z]
  ext <;> simp

private lemma ofReprLinearMap_toReprLinearMap {n : ℕ} (q : NikandishRing n) :
    ofReprLinearMap n (toReprLinearMap n q) = q := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hc : Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.C a) =
        algebraMap (ZMod 2) (NikandishRing n) a := rfl
    rw [hc]
    simp [toReprLinearMap, ofReprLinearMap, toModelRingHom_algebraMap]
  | add P Q ihP ihQ =>
    rw [map_add, map_add, map_add, ihP, ihQ]
  | mul_X P idx ihP =>
    rw [map_mul]
    set r₁ := (Ideal.Quotient.mk (nikandishRelIdeal n)) P
    have hmul : ∀ (m : ModelCarrier n) (s : Fin n ⊕ Unit),
        ofReprLinearMap n m.val * Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X s) =
          ofReprLinearMap n
            (m * toModelRingHom n
              (Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X s))).val := by
      rintro ⟨⟨a, b, c⟩⟩ s
      cases s with
      | inl i =>
        rw [← x_def]
        have hx : toModelRingHom n (x n i) = ⟨(0, Pi.single i 1, 0)⟩ :=
          ModelCarrier.ext (toModelRingHom_x n i)
        rw [hx]
        simp only [ofReprLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        have hbx : vecEmb n b * x n i = (b ⬝ᵥ Pi.single i 1) • z n := by
          rw [← vecEmb_single_one i, vecEmb_mul_vecEmb_eq_dotProduct]
        have hax : algebraMap (ZMod 2) (NikandishRing n) a * x n i =
            vecEmb n (a • Pi.single i 1) := by
          rw [map_smul, vecEmb_single_one, Algebra.smul_def]
        rw [add_mul, add_mul, hax, hbx, smul_mul_assoc, z_mul_x, smul_zero, add_zero]
        simp [ModelCarrier.val_mul]
      | inr u =>
        cases u
        rw [← z_def]
        have hz : toModelRingHom n (z n) = ⟨(0, 0, 1)⟩ :=
          ModelCarrier.ext (toModelRingHom_z n)
        rw [hz]
        simp only [ofReprLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [add_mul, add_mul, ← Algebra.smul_def, vecEmb_mul_z, smul_mul_assoc, z_mul_self,
          smul_zero, add_zero, add_zero]
        simp [ModelCarrier.val_mul]
    calc
      ofReprLinearMap n
          (toReprLinearMap n
            (r₁ * Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X idx)))
        = ofReprLinearMap n
            (toModelRingHom n r₁ * toModelRingHom n
              (Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X idx))).val := by
        simp only [toReprLinearMap, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      _ = ofReprLinearMap n (toReprLinearMap n r₁) *
            Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X idx) :=
        (hmul (toModelRingHom n r₁) idx).symm
      _ = r₁ * Ideal.Quotient.mk (nikandishRelIdeal n) (MvPolynomial.X idx) := by
        rw [ihP]

/-- The $\mathbb{F}_2$-linear normal-form equivalence
`NikandishRing n ≃ₗ[ZMod 2] ZMod 2 × (Fin n → ZMod 2) × ZMod 2` sending
$a + \sum_{i=1}^n b_i x_i + c z$ to $(a, b, c)$. -/
def reprLinearEquiv (n : ℕ) :
    NikandishRing n ≃ₗ[ZMod 2] ZMod 2 × (Fin n → ZMod 2) × ZMod 2 :=
  LinearEquiv.ofLinearMap (toReprLinearMap n) (ofReprLinearMap n)
    (LinearMap.ext toReprLinearMap_ofReprLinearMap)
    (LinearMap.ext ofReprLinearMap_toReprLinearMap)

/-- Inverse of `reprLinearEquiv` applied to `(a, b, c)`. -/
@[simp, grind =]
theorem reprLinearEquiv_symm_apply {n : ℕ} (p : ZMod 2 × (Fin n → ZMod 2) × ZMod 2) :
    (reprLinearEquiv n).symm p =
      algebraMap (ZMod 2) (NikandishRing n) p.1 + vecEmb n p.2.1 + p.2.2 • z n := by
  apply (reprLinearEquiv n).injective
  rw [(reprLinearEquiv n).apply_symm_apply]
  exact (toReprLinearMap_ofReprLinearMap p).symm

/-- Evaluation of `reprLinearEquiv` on scalars `algebraMap (ZMod 2) (NikandishRing n) a`. -/
@[simp, grind =]
theorem reprLinearEquiv_algebraMap {n : ℕ} (a : ZMod 2) :
    reprLinearEquiv n (algebraMap (ZMod 2) (NikandishRing n) a) = (a, 0, 0) := by
  apply (reprLinearEquiv n).symm.injective
  simp

/-- Evaluation of `reprLinearEquiv` at `1`. -/
@[simp, grind =]
theorem reprLinearEquiv_one (n : ℕ) :
    reprLinearEquiv n 1 = (1, 0, 0) := by
  simpa using reprLinearEquiv_algebraMap (n := n) 1

/-- Evaluation of `reprLinearEquiv` on an embedded vector `vecEmb n u`. -/
@[simp, grind =]
theorem reprLinearEquiv_vecEmb {n : ℕ} (u : Fin n → ZMod 2) :
    reprLinearEquiv n (vecEmb n u) = (0, u, 0) := by
  apply (reprLinearEquiv n).symm.injective
  simp

/-- Evaluation of `reprLinearEquiv` on a coordinate generator `x n i`. -/
@[simp, grind =]
theorem reprLinearEquiv_x (n : ℕ) (i : Fin n) :
    reprLinearEquiv n (x n i) = (0, Pi.single i 1, 0) := by
  rw [← vecEmb_single_one, reprLinearEquiv_vecEmb]

/-- Evaluation of `reprLinearEquiv` on the socle generator `z n`. -/
@[simp, grind =]
theorem reprLinearEquiv_z (n : ℕ) :
    reprLinearEquiv n (z n) = (0, 0, 1) := by
  apply (reprLinearEquiv n).symm.injective
  simp

/-- First component (`fst`) of `reprLinearEquiv` is multiplicative (the constant-term map). -/
@[simp, grind =]
theorem reprLinearEquiv_fst_mul {n : ℕ} (r s : NikandishRing n) :
    (reprLinearEquiv n (r * s)).1 = (reprLinearEquiv n r).1 * (reprLinearEquiv n s).1 := by
  change (toModelRingHom n (r * s)).val.1 =
    (toModelRingHom n r).val.1 * (toModelRingHom n s).val.1
  rw [map_mul]
  rfl

/-- Every element $r \in R_n$ decomposes canonically from `reprLinearEquiv n r`. -/
theorem eq_repr {n : ℕ} (r : NikandishRing n) :
    r = algebraMap (ZMod 2) (NikandishRing n) (reprLinearEquiv n r).1 +
      vecEmb n (reprLinearEquiv n r).2.1 + (reprLinearEquiv n r).2.2 • z n := by
  simpa only [reprLinearEquiv_symm_apply] using ((reprLinearEquiv n).symm_apply_apply r).symm

/-- Every element of `NikandishRing n` has a unique expression
$a + \sum_{i=1}^n b_i x_i + c z$ with $a, b_i, c \in \mathbb{F}_2$. -/
theorem existsUnique_repr {n : ℕ} (r : NikandishRing n) :
    ∃! p : ZMod 2 × (Fin n → ZMod 2) × ZMod 2,
      r = algebraMap (ZMod 2) (NikandishRing n) p.1 + ∑ i : Fin n, p.2.1 i • x n i +
        p.2.2 • z n := by
  refine ⟨reprLinearEquiv n r, ?_, ?_⟩
  · simpa only [vecEmb_apply] using eq_repr r
  · intro p hp
    apply (reprLinearEquiv n).symm.injective
    rw [reprLinearEquiv_symm_apply, vecEmb_apply, ← hp, (reprLinearEquiv n).symm_apply_apply]

/-- Classical decidable equality on `NikandishRing n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (NikandishRing n) :=
  (reprLinearEquiv n).toEquiv.decidableEq

/-- Finite-type structure on `NikandishRing n` induced via `reprLinearEquiv n`. -/
instance instFintype (n : ℕ) : Fintype (NikandishRing n) :=
  Fintype.ofEquiv _ (reprLinearEquiv n).symm.toEquiv

/-- Finiteness of `NikandishRing n`. -/
instance instFinite (n : ℕ) : Finite (NikandishRing n) :=
  Finite.of_fintype (NikandishRing n)

/-- The cardinality of `NikandishRing n` is $2^{n+2}$. -/
theorem card_eq (n : ℕ) : Fintype.card (NikandishRing n) = 2 ^ (n + 2) := by
  rw [Fintype.card_congr (reprLinearEquiv n).toEquiv]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- `Nat.card` version of $|R_n| = 2^{n+2}$. -/
theorem natCard_eq (n : ℕ) : Nat.card (NikandishRing n) = 2 ^ (n + 2) := by
  rw [Nat.card_eq_fintype_card, card_eq]

/-- The socle generator $z$ is nonzero in `NikandishRing n`. -/
@[simp]
theorem z_ne_zero (n : ℕ) : z n ≠ 0 := by
  intro hz
  have h := congrArg (fun r ↦ (reprLinearEquiv n r).2.2) hz
  simp only [reprLinearEquiv_z, map_zero, Prod.snd_zero, one_ne_zero] at h

/-- Scalar multiple `c • z n` vanishes if and only if `c = 0`. -/
@[grind =]
theorem smul_z_eq_zero_iff {n : ℕ} {c : ZMod 2} : c • z n = 0 ↔ c = 0 := by
  constructor
  · intro hc
    have h := congrArg (fun r ↦ (reprLinearEquiv n r).2.2) hc
    simpa only [map_smul, reprLinearEquiv_z, Prod.smul_snd, smul_eq_mul, mul_one, map_zero,
      Prod.snd_zero] using h
  · rintro rfl
    exact zero_smul _ _

/-- The linear embedding `vecEmb n : (Fin n → ZMod 2) →ₗ[ZMod 2] NikandishRing n` is injective. -/
theorem vecEmb_injective (n : ℕ) : Function.Injective (vecEmb n) := by
  intro u v huv
  have h := congrArg (fun r ↦ (reprLinearEquiv n r).2.1) huv
  simpa only [reprLinearEquiv_vecEmb] using h

/-- For every $n$, `NikandishRing n` is non-reduced because $z \neq 0$ and $z^2 = 0$. -/
theorem not_isReduced (n : ℕ) : ¬ IsReduced (NikandishRing n) := by
  intro hred
  exact z_ne_zero n (IsReduced.eq_zero (z n) ⟨2, z_sq n⟩)

/-! ### 3. Maximal Ideal and Local Ring Structure -/

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Characteristic-two identity in `NikandishRing n`: `r + r = 0`. -/
private lemma add_self_eq_zero {n : ℕ} (r : NikandishRing n) : r + r = 0 :=
  ZModModule.add_self r

/-- Any element with zero constant term satisfies `(u + c z)^2 = (u ⬝ᵥ u) z`. -/
private lemma vecEmb_add_smul_z_sq {n : ℕ} (u : Fin n → ZMod 2) (c : ZMod 2) :
    (vecEmb n u + c • z n) ^ 2 = (u ⬝ᵥ u) • z n := by
  rw [sq, add_mul, mul_add, mul_add, vecEmb_mul_vecEmb_eq_dotProduct]
  have h1 : vecEmb n u * (c • z n) = 0 := by rw [mul_smul_comm, vecEmb_mul_z, smul_zero]
  have h2 : c • z n * vecEmb n u = 0 := by rw [smul_mul_assoc, z_mul_vecEmb, smul_zero]
  have h3 : c • z n * (c • z n) = 0 := by rw [smul_mul_smul_comm, z_mul_self, smul_zero]
  rw [h1, h2, h3, add_zero, add_zero, add_zero]

/-- Every element of `NikandishRing n` with constant term `1` satisfies `r ^ 4 = 1`. -/
theorem pow_four_eq_one_of_fst_eq_one {n : ℕ} {r : NikandishRing n}
    (hr : (reprLinearEquiv n r).1 = 1) : r ^ 4 = 1 := by
  let u := (reprLinearEquiv n r).2.1
  let c := (reprLinearEquiv n r).2.2
  let m := vecEmb n u + c • z n
  have hdecomp : r = 1 + m := by
    have heq := eq_repr r
    rw [hr, map_one, add_assoc] at heq
    exact heq
  have hm2 : m ^ 2 = (u ⬝ᵥ u) • z n := vecEmb_add_smul_z_sq u c
  have hm4 : m ^ 4 = 0 := by
    calc
      m ^ 4 = m ^ 2 * m ^ 2 := by ring
      _ = ((u ⬝ᵥ u) • z n) * ((u ⬝ᵥ u) • z n) := by rw [hm2]
      _ = 0 := by rw [smul_mul_smul_comm, z_mul_self, smul_zero]
  have hr2 : r ^ 2 = 1 + m ^ 2 := by
    calc
      r ^ 2 = (1 + m) ^ 2 := by rw [hdecomp]
      _ = 1 + (m + m) + m ^ 2 := by ring
      _ = 1 + m ^ 2 := by rw [add_self_eq_zero, add_zero]
  calc
    r ^ 4 = (r ^ 2) ^ 2 := by ring
    _ = (1 + m ^ 2) ^ 2 := by rw [hr2]
    _ = 1 + (m ^ 2 + m ^ 2) + m ^ 4 := by ring
    _ = 1 := by rw [add_self_eq_zero, hm4, add_zero, add_zero]

/-- An element of `NikandishRing n` is a unit if and only if its constant term is `1`. -/
theorem isUnit_iff_fst_eq_one {n : ℕ} {r : NikandishRing n} :
    IsUnit r ↔ (reprLinearEquiv n r).1 = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : (reprLinearEquiv n (↑u * ↑u⁻¹)).1 = 1 := by
      rw [Units.mul_inv, reprLinearEquiv_one]
    rw [reprLinearEquiv_fst_mul] at hmul
    rcases zmod_two_eq_zero_or_one (reprLinearEquiv n (u : NikandishRing n)).1 with h0 | h1
    · rw [h0, zero_mul] at hmul
      exact False.elim (zero_ne_one hmul)
    · exact h1
  · intro hr
    exact IsUnit.of_mul_eq_one (r ^ 3) (by rw [← pow_succ', pow_four_eq_one_of_fst_eq_one hr])

/-- Nontriviality of `NikandishRing n` ($0 \neq 1$). -/
instance instNontrivial (n : ℕ) : Nontrivial (NikandishRing n) where
  exists_pair_ne := ⟨z n, 0, z_ne_zero n⟩

/-- `NikandishRing n` is a commutative local ring: for any $r, s$ with $r + s = 1$, one of their
constant terms in $\mathbb{F}_2$ equals $1$, so $r^4 = 1$ or $s^4 = 1$. -/
instance instIsLocalRing (n : ℕ) : IsLocalRing (NikandishRing n) :=
  IsLocalRing.of_is_unit_or_is_unit_of_add_one fun {r s} hrs ↦ by
    rw [isUnit_iff_fst_eq_one, isUnit_iff_fst_eq_one]
    have hsum : (reprLinearEquiv n r).1 + (reprLinearEquiv n s).1 = 1 := by
      have h := congrArg (fun q ↦ (reprLinearEquiv n q).1) hrs
      simpa only [map_add, Prod.fst_add, reprLinearEquiv_one] using h
    rcases zmod_two_eq_zero_or_one (reprLinearEquiv n r).1 with hr0 | hr1
    · right
      simpa only [hr0, zero_add] using hsum
    · exact Or.inl hr1

/-- The maximal ideal $\mathfrak{m} = (x_1, \ldots, x_n, z)$ of `NikandishRing n`. -/
@[expose]
def maxIdeal (n : ℕ) : Ideal (NikandishRing n) :=
  Ideal.span ({z n} ∪ Set.range (x n))

/-- Unfolding equation for `maxIdeal`. -/
theorem maxIdeal_def (n : ℕ) :
    maxIdeal n = Ideal.span ({z n} ∪ Set.range (x n)) :=
  rfl

/-- The socle generator $z$ belongs to `maxIdeal n`. -/
theorem z_mem_maxIdeal (n : ℕ) : z n ∈ maxIdeal n :=
  Ideal.subset_span (Or.inl rfl)

/-- Every coordinate generator $x_i$ belongs to `maxIdeal n`. -/
theorem x_mem_maxIdeal (n : ℕ) (i : Fin n) : x n i ∈ maxIdeal n :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)

/-- Every embedded vector `vecEmb n u` belongs to `maxIdeal n`. -/
theorem vecEmb_mem_maxIdeal {n : ℕ} (u : Fin n → ZMod 2) : vecEmb n u ∈ maxIdeal n := by
  rw [vecEmb_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (x_mem_maxIdeal n i)

/-- Membership in `maxIdeal n` is equivalent to having zero constant term under
`reprLinearEquiv n`. -/
@[simp, grind =]
theorem mem_maxIdeal_iff {n : ℕ} {r : NikandishRing n} :
    r ∈ maxIdeal n ↔ (reprLinearEquiv n r).1 = 0 := by
  constructor
  · intro hr
    refine Submodule.span_induction (hx := hr) ?_ ?_ ?_ ?_
    · rintro y (hy | ⟨i, rfl⟩)
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        simp
      · simp
    · simp
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro a b _ hb
      rw [smul_eq_mul, reprLinearEquiv_fst_mul, hb, mul_zero]
  · intro hr0
    rw [eq_repr r, hr0, map_zero, zero_add, Algebra.smul_def]
    exact Ideal.add_mem _ (vecEmb_mem_maxIdeal _) (Ideal.mul_mem_left _ _ (z_mem_maxIdeal n))

/-- The ideal `maxIdeal n` coincides with `IsLocalRing.maximalIdeal (NikandishRing n)`. -/
theorem maxIdeal_eq_maximalIdeal (n : ℕ) :
    maxIdeal n = IsLocalRing.maximalIdeal (NikandishRing n) := by
  ext r
  rw [mem_maxIdeal_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_fst_eq_one]
  rcases zmod_two_eq_zero_or_one (reprLinearEquiv n r).1 with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma maxIdeal_mul_le_span_z (n : ℕ) :
    maxIdeal n * maxIdeal n ≤ Ideal.span {z n} := by
  rw [Ideal.mul_le]
  intro r hr s hs
  have hr0 : (reprLinearEquiv n r).1 = 0 := mem_maxIdeal_iff.mp hr
  have hs0 : (reprLinearEquiv n s).1 = 0 := mem_maxIdeal_iff.mp hs
  have hr_eq : r = vecEmb n (reprLinearEquiv n r).2.1 + (reprLinearEquiv n r).2.2 • z n := by
    simpa only [hr0, map_zero, zero_add] using eq_repr r
  have hs_eq : s = vecEmb n (reprLinearEquiv n s).2.1 + (reprLinearEquiv n s).2.2 • z n := by
    simpa only [hs0, map_zero, zero_add] using eq_repr s
  rw [hr_eq, hs_eq, add_mul, mul_add, mul_add, vecEmb_mul_vecEmb_eq_dotProduct]
  have h1 : vecEmb n (reprLinearEquiv n r).2.1 * ((reprLinearEquiv n s).2.2 • z n) = 0 := by
    rw [mul_smul_comm, vecEmb_mul_z, smul_zero]
  have h2 : (reprLinearEquiv n r).2.2 • z n * vecEmb n (reprLinearEquiv n s).2.1 = 0 := by
    rw [smul_mul_assoc, z_mul_vecEmb, smul_zero]
  have h3 : (reprLinearEquiv n r).2.2 • z n * ((reprLinearEquiv n s).2.2 • z n) = 0 := by
    rw [smul_mul_smul_comm, z_mul_self, smul_zero]
  rw [h1, h2, h3, add_zero, add_zero, add_zero, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- For $n \ge 1$, the square of the maximal ideal is generated by $z$: $\mathfrak{m}^2 = (z)$. -/
theorem maxIdeal_sq_eq_span_z {n : ℕ} (hn : 1 ≤ n) :
    maxIdeal n ^ 2 = Ideal.span {z n} := by
  rw [sq]
  refine le_antisymm (maxIdeal_mul_le_span_z n) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  let i₀ : Fin n := ⟨0, hn⟩
  rw [← x_mul_self n i₀]
  exact Ideal.mul_mem_mul (x_mem_maxIdeal n i₀) (x_mem_maxIdeal n i₀)

/-- At $n = 0$, the maximal ideal is $(z)$ and its square vanishes: $\mathfrak{m}^2 = 0$. -/
@[simp, grind =]
theorem maxIdeal_sq_zero : maxIdeal 0 ^ 2 = ⊥ := by
  have hempty : Set.range (x 0) = ∅ := by
    ext y
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact Fin.elim0 i
  rw [maxIdeal_def, hempty, Set.union_empty, sq, Ideal.span_singleton_mul_span_singleton,
    z_mul_self, Ideal.span_singleton_eq_bot]

/-- The cube of the maximal ideal vanishes for every $n$: $\mathfrak{m}^3 = 0$. -/
@[simp, grind =]
theorem maxIdeal_cube_eq_bot (n : ℕ) : maxIdeal n ^ 3 = ⊥ := by
  have hpow : maxIdeal n ^ 3 = (maxIdeal n * maxIdeal n) * maxIdeal n := by ring
  rw [hpow, eq_bot_iff]
  refine le_trans (Ideal.mul_mono_left (maxIdeal_mul_le_span_z n)) ?_
  rw [Ideal.mul_le]
  intro r hr s hs
  rw [Ideal.mem_span_singleton] at hr
  rcases hr with ⟨a, rfl⟩
  have hs0 : (reprLinearEquiv n s).1 = 0 := mem_maxIdeal_iff.mp hs
  have hs_eq : s = vecEmb n (reprLinearEquiv n s).2.1 + (reprLinearEquiv n s).2.2 • z n := by
    simpa only [hs0, map_zero, zero_add] using eq_repr s
  rw [Ideal.mem_bot, mul_comm (z n) a, mul_assoc, hs_eq, mul_add, z_mul_vecEmb, mul_smul_comm,
    z_mul_self, smul_zero, add_zero, mul_zero]

/-! ### 4. Subspace-to-Ideal Bijection and Ideal-Product Orthogonality -/

/-- Membership in `Ideal.span {z n}` is equivalent to having zero constant and vector parts. -/
@[simp, grind =]
theorem mem_span_z_iff {n : ℕ} {r : NikandishRing n} :
    r ∈ Ideal.span {z n} ↔ (reprLinearEquiv n r).1 = 0 ∧ (reprLinearEquiv n r).2.1 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨s, rfl⟩
    have hs_eq := eq_repr s
    have hmul : z n * s = (reprLinearEquiv n s).1 • z n := by
      conv_lhs => rw [hs_eq]
      rw [mul_add, mul_add, mul_comm (z n) (algebraMap _ _ _), ← Algebra.smul_def, z_mul_vecEmb,
        mul_smul_comm, z_mul_self, smul_zero, add_zero, add_zero]
    rw [hmul]
    simp
  · rintro ⟨hr1, hr2⟩
    refine ⟨algebraMap (ZMod 2) (NikandishRing n) (reprLinearEquiv n r).2.2, ?_⟩
    conv_lhs => rw [eq_repr r]
    rw [hr1, hr2, map_zero, map_zero, zero_add, zero_add, Algebra.smul_def, mul_comm]

/-- Every nonzero proper ideal of `NikandishRing n` contains the socle generator $z$. -/
theorem z_mem_of_ne_bot_of_ne_top {n : ℕ} {I : Ideal (NikandishRing n)}
    (hbot : I ≠ ⊥) (htop : I ≠ ⊤) : z n ∈ I := by
  have hle_max : I ≤ maxIdeal n := by
    rw [maxIdeal_eq_maximalIdeal]
    exact IsLocalRing.le_maximalIdeal htop
  obtain ⟨r, hrI, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hr_fst : (reprLinearEquiv n r).1 = 0 := mem_maxIdeal_iff.mp (hle_max hrI)
  let u := (reprLinearEquiv n r).2.1
  let c := (reprLinearEquiv n r).2.2
  have hr_eq : r = vecEmb n u + c • z n := by
    simpa only [hr_fst, map_zero, zero_add] using eq_repr r
  by_cases hu : u = 0
  · have hc0 : c ≠ 0 := by
      intro hc
      apply hr0
      rw [hr_eq, hu, hc, map_zero, zero_smul, add_zero]
    have hc1 : c = 1 := by
      rcases zmod_two_eq_zero_or_one c with hc | hc
      · exact False.elim (hc0 hc)
      · exact hc
    rw [hr_eq, hu, hc1, map_zero, zero_add, one_smul] at hrI
    exact hrI
  · have hex : ∃ i : Fin n, u i ≠ 0 := by
      by_contra! hall
      exact hu (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hui : u i = 1 := by
      rcases zmod_two_eq_zero_or_one (u i) with h0 | h1
      · exact False.elim (hi h0)
      · exact h1
    have hprod : vecEmb n (Pi.single i 1) * r = z n := by
      rw [hr_eq, mul_add, vecEmb_mul_vecEmb_eq_dotProduct, mul_smul_comm, vecEmb_mul_z, smul_zero,
        add_zero, single_dotProduct, one_mul, hui, one_smul]
    rw [← hprod]
    exact Ideal.mul_mem_left _ _ hrI

/-- The ideal $I_U = (z) + U$ of `NikandishRing n` associated with a subspace
$U \le \mathbb{F}_2^n$. -/
@[expose]
def idealOfSubspace {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Ideal (NikandishRing n) :=
  Ideal.span ({z n} ∪ vecEmb n '' (U : Set (Fin n → ZMod 2)))

/-- Unfolding equation for `idealOfSubspace`. -/
theorem idealOfSubspace_def {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    idealOfSubspace U = Ideal.span ({z n} ∪ vecEmb n '' (U : Set (Fin n → ZMod 2))) :=
  rfl

/-- The socle generator $z$ belongs to `idealOfSubspace U` for every subspace $U$. -/
theorem z_mem_idealOfSubspace {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    z n ∈ idealOfSubspace U :=
  Ideal.subset_span (Or.inl rfl)

/-- For every $u \in U$, `vecEmb n u` belongs to `idealOfSubspace U`. -/
theorem vecEmb_mem_idealOfSubspace {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {u : Fin n → ZMod 2} (hu : u ∈ U) :
    vecEmb n u ∈ idealOfSubspace U :=
  Ideal.subset_span (Or.inr ⟨u, hu, rfl⟩)

/-- Membership in `idealOfSubspace U` is equivalent to having zero constant term and vector part in
$U$. -/
@[simp, grind =]
theorem mem_idealOfSubspace_iff {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {r : NikandishRing n} :
    r ∈ idealOfSubspace U ↔
      (reprLinearEquiv n r).1 = 0 ∧ (reprLinearEquiv n r).2.1 ∈ U := by
  constructor
  · intro hr
    refine Submodule.span_induction (hx := hr) ?_ ?_ ?_ ?_
    · rintro y (hy | ⟨u, hu, rfl⟩)
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        simp [U.zero_mem]
      · rw [reprLinearEquiv_vecEmb]
        exact ⟨rfl, hu⟩
    · simp [U.zero_mem]
    · intro a b _ _ ha hb
      rw [map_add, Prod.fst_add, Prod.snd_add, Prod.fst_add, ha.1, hb.1, add_zero]
      exact ⟨rfl, U.add_mem ha.2 hb.2⟩
    · intro s b _ hb
      have hb_eq : b = vecEmb n (reprLinearEquiv n b).2.1 + (reprLinearEquiv n b).2.2 • z n := by
        simpa only [hb.1, map_zero, zero_add] using eq_repr b
      have hprod : s * b =
          vecEmb n ((reprLinearEquiv n s).1 • (reprLinearEquiv n b).2.1) +
            (((reprLinearEquiv n s).2.1 ⬝ᵥ (reprLinearEquiv n b).2.1) +
              (reprLinearEquiv n s).1 * (reprLinearEquiv n b).2.2) • z n := by
        conv_lhs => rw [eq_repr s, hb_eq]
        rw [add_mul, add_mul, mul_add, mul_add, mul_add]
        have t1 : algebraMap (ZMod 2) (NikandishRing n) (reprLinearEquiv n s).1 *
            vecEmb n (reprLinearEquiv n b).2.1 =
            vecEmb n ((reprLinearEquiv n s).1 • (reprLinearEquiv n b).2.1) := by
          rw [map_smul, Algebra.smul_def]
        have t2 : algebraMap (ZMod 2) (NikandishRing n) (reprLinearEquiv n s).1 *
            ((reprLinearEquiv n b).2.2 • z n) =
            ((reprLinearEquiv n s).1 * (reprLinearEquiv n b).2.2) • z n := by
          rw [← Algebra.smul_def, mul_smul]
        have t3 : vecEmb n (reprLinearEquiv n s).2.1 *
            ((reprLinearEquiv n b).2.2 • z n) = 0 := by
          rw [mul_smul_comm, vecEmb_mul_z, smul_zero]
        have t4 : (reprLinearEquiv n s).2.2 • z n *
            vecEmb n (reprLinearEquiv n b).2.1 = 0 := by
          rw [smul_mul_assoc, z_mul_vecEmb, smul_zero]
        have t5 : (reprLinearEquiv n s).2.2 • z n *
            ((reprLinearEquiv n b).2.2 • z n) = 0 := by
          rw [smul_mul_smul_comm, z_mul_self, smul_zero]
        rw [t1, t2, vecEmb_mul_vecEmb_eq_dotProduct, t3, t4, t5, add_zero, add_zero, add_smul]
        abel
      rw [smul_eq_mul, hprod, map_add, reprLinearEquiv_vecEmb, map_smul, reprLinearEquiv_z]
      refine ⟨by simp, ?_⟩
      simpa using U.smul_mem (reprLinearEquiv n s).1 hb.2
  · rintro ⟨hr1, hr2⟩
    rw [eq_repr r, hr1, map_zero, zero_add, Algebra.smul_def]
    exact Ideal.add_mem _ (vecEmb_mem_idealOfSubspace hr2)
      (Ideal.mul_mem_left _ _ (z_mem_idealOfSubspace U))

/-- An embedded vector `vecEmb n u` lies in `idealOfSubspace U` if and only if `u ∈ U`. -/
@[grind =]
theorem vecEmb_mem_idealOfSubspace_iff {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {u : Fin n → ZMod 2} :
    vecEmb n u ∈ idealOfSubspace U ↔ u ∈ U := by
  simp [mem_idealOfSubspace_iff]

/-- The zero subspace corresponds to the principal ideal $(z)$. -/
@[simp, grind =]
theorem idealOfSubspace_bot (n : ℕ) :
    idealOfSubspace (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) = Ideal.span {z n} := by
  ext r
  simp [mem_idealOfSubspace_iff, mem_span_z_iff]

/-- The whole coordinate space $\mathbb{F}_2^n$ corresponds to `maxIdeal n`. -/
@[simp, grind =]
theorem idealOfSubspace_top (n : ℕ) :
    idealOfSubspace (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = maxIdeal n := by
  ext r
  simp [mem_idealOfSubspace_iff, mem_maxIdeal_iff]

/-- `idealOfSubspace` is monotone with respect to subspace and ideal inclusion. -/
theorem idealOfSubspace_le_iff {n : ℕ} {U W : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    idealOfSubspace U ≤ idealOfSubspace W ↔ U ≤ W := by
  constructor
  · intro h u hu
    exact vecEmb_mem_idealOfSubspace_iff.mp (h (vecEmb_mem_idealOfSubspace hu))
  · intro h r hr
    rw [mem_idealOfSubspace_iff] at hr ⊢
    exact ⟨hr.1, h hr.2⟩

/-- Distinct subspaces of $\mathbb{F}_2^n$ generate distinct ideals of `NikandishRing n`. -/
theorem idealOfSubspace_injective (n : ℕ) :
    Function.Injective (idealOfSubspace (n := n)) := by
  intro U W hUW
  exact le_antisymm (idealOfSubspace_le_iff.mp hUW.le) (idealOfSubspace_le_iff.mp hUW.ge)

/-- For every subspace $U \le \mathbb{F}_2^n$, the ideal $I_U = (z) + U$ is nonzero. -/
theorem idealOfSubspace_ne_bot {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    idealOfSubspace U ≠ ⊥ := by
  intro hbot
  have hz : z n ∈ (⊥ : Ideal (NikandishRing n)) := hbot ▸ z_mem_idealOfSubspace U
  exact z_ne_zero n (Ideal.mem_bot.mp hz)

/-- For every subspace $U \le \mathbb{F}_2^n$, the ideal $I_U = (z) + U$ is proper. -/
theorem idealOfSubspace_ne_top {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    idealOfSubspace U ≠ ⊤ := by
  intro htop
  have h1 : (1 : NikandishRing n) ∈ idealOfSubspace U := htop ▸ Submodule.mem_top
  rw [mem_idealOfSubspace_iff, reprLinearEquiv_one] at h1
  exact one_ne_zero h1.1

/-- For every proper ideal $I$ of `NikandishRing n`, $z$ annihilates $I$, so `I.annihilator ≠ ⊥`. -/
theorem annihilator_ne_bot_of_ne_top {n : ℕ} {I : Ideal (NikandishRing n)} (htop : I ≠ ⊤) :
    I.annihilator ≠ ⊥ := by
  have hle : I ≤ maxIdeal n := by
    rw [maxIdeal_eq_maximalIdeal]
    exact IsLocalRing.le_maximalIdeal htop
  have hz_ann : z n ∈ I.annihilator := by
    rw [Submodule.mem_annihilator]
    intro r hr
    have hr0 : (reprLinearEquiv n r).1 = 0 := mem_maxIdeal_iff.mp (hle hr)
    have hr_eq : r = vecEmb n (reprLinearEquiv n r).2.1 + (reprLinearEquiv n r).2.2 • z n := by
      simpa only [hr0, map_zero, zero_add] using eq_repr r
    calc
      z n • r = z n * r := smul_eq_mul _ _
      _ = z n * (vecEmb n (reprLinearEquiv n r).2.1 + (reprLinearEquiv n r).2.2 • z n) := by
        rw [← hr_eq]
      _ = 0 := by
        rw [mul_add, z_mul_vecEmb, mul_smul_comm, z_mul_self, smul_zero, add_zero]
  intro hann
  exact z_ne_zero n (Ideal.mem_bot.mp (hann ▸ hz_ann))

/-- Every `idealOfSubspace U` has nonzero annihilator. -/
theorem annihilator_idealOfSubspace_ne_bot {n : ℕ}
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (idealOfSubspace U).annihilator ≠ ⊥ :=
  annihilator_ne_bot_of_ne_top (idealOfSubspace_ne_top U)

/-- In `NikandishRing n`, an ideal is nonzero with nonzero annihilator if and only if it is
nonzero and proper. -/
theorem ne_bot_and_annihilator_ne_bot_iff_ne_bot_and_ne_top {n : ℕ}
    {I : Ideal (NikandishRing n)} :
    (I ≠ ⊥ ∧ I.annihilator ≠ ⊥) ↔ (I ≠ ⊥ ∧ I ≠ ⊤) := by
  refine and_congr_right fun _ ↦ ⟨?_, annihilator_ne_bot_of_ne_top⟩
  rintro hann rfl
  apply hann
  rw [eq_bot_iff]
  intro r hr
  have h1 : r • (1 : NikandishRing n) = 0 :=
    Submodule.mem_annihilator.mp hr 1 Submodule.mem_top
  simpa only [smul_eq_mul, mul_one, Ideal.mem_bot] using h1

/-- Preimage subspace $I \cap V_n = \{u \in \mathbb{F}_2^n \mid \mathrm{vecEmb}(u) \in I\}$ of an
ideal $I$ of `NikandishRing n`. -/
@[expose]
def subspaceOfIdeal {n : ℕ} (I : Ideal (NikandishRing n)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  (I.restrictScalars (ZMod 2)).comap (vecEmb n)

/-- Membership in `subspaceOfIdeal I`. -/
@[simp, grind =]
theorem mem_subspaceOfIdeal_iff {n : ℕ} {I : Ideal (NikandishRing n)} {u : Fin n → ZMod 2} :
    u ∈ subspaceOfIdeal I ↔ vecEmb n u ∈ I :=
  Iff.rfl

/-- Recovering `U` from `idealOfSubspace U` via `subspaceOfIdeal`. -/
@[simp, grind =]
theorem subspaceOfIdeal_idealOfSubspace {n : ℕ}
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    subspaceOfIdeal (idealOfSubspace U) = U := by
  ext u
  simp

/-- Every nonzero proper ideal $I$ of `NikandishRing n` equals
`idealOfSubspace (subspaceOfIdeal I)`. -/
theorem idealOfSubspace_subspaceOfIdeal {n : ℕ} {I : Ideal (NikandishRing n)}
    (hbot : I ≠ ⊥) (htop : I ≠ ⊤) :
    idealOfSubspace (subspaceOfIdeal I) = I := by
  have hzI : z n ∈ I := z_mem_of_ne_bot_of_ne_top hbot htop
  have hle_max : I ≤ maxIdeal n := by
    rw [maxIdeal_eq_maximalIdeal]
    exact IsLocalRing.le_maximalIdeal htop
  ext r
  rw [mem_idealOfSubspace_iff, mem_subspaceOfIdeal_iff]
  constructor
  · rintro ⟨hr1, hr2⟩
    rw [eq_repr r, hr1, map_zero, zero_add, Algebra.smul_def]
    exact Ideal.add_mem _ hr2 (Ideal.mul_mem_left _ _ hzI)
  · intro hrI
    have hr1 : (reprLinearEquiv n r).1 = 0 := mem_maxIdeal_iff.mp (hle_max hrI)
    refine ⟨hr1, ?_⟩
    have hr_eq : r = vecEmb n (reprLinearEquiv n r).2.1 + (reprLinearEquiv n r).2.2 • z n := by
      simpa only [hr1, map_zero, zero_add] using eq_repr r
    have hvec : vecEmb n (reprLinearEquiv n r).2.1 = r - (reprLinearEquiv n r).2.2 • z n := by
      exact eq_sub_of_add_eq hr_eq.symm
    rw [hvec, Algebra.smul_def]
    exact Ideal.sub_mem _ hrI (Ideal.mul_mem_left _ _ hzI)

/-- Bijection $U \mapsto I_U = (z) + U$ between subspaces of $\mathbb{F}_2^n$ and nonzero proper
ideals of `NikandishRing n`. -/
@[expose]
def idealOfSubspaceEquiv (n : ℕ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) ≃
      {I : Ideal (NikandishRing n) // I ≠ ⊥ ∧ I ≠ ⊤} where
  toFun U := ⟨idealOfSubspace U, idealOfSubspace_ne_bot U, idealOfSubspace_ne_top U⟩
  invFun I := subspaceOfIdeal I.1
  left_inv U := subspaceOfIdeal_idealOfSubspace U
  right_inv I := Subtype.ext (idealOfSubspace_subspaceOfIdeal I.2.1 I.2.2)

/-- Forward application of `idealOfSubspaceEquiv`. -/
@[simp, grind =]
theorem idealOfSubspaceEquiv_apply {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (idealOfSubspaceEquiv n U : Ideal (NikandishRing n)) = idealOfSubspace U :=
  rfl

/-- Inverse application of `idealOfSubspaceEquiv`. -/
@[simp, grind =]
theorem idealOfSubspaceEquiv_symm_apply {n : ℕ}
    (I : {I : Ideal (NikandishRing n) // I ≠ ⊥ ∧ I ≠ ⊤}) :
    (idealOfSubspaceEquiv n).symm I = subspaceOfIdeal I.1 :=
  rfl

/-- Bijection $U \mapsto I_U = (z) + U$ between subspaces of $\mathbb{F}_2^n$ and nonzero ideals
of `NikandishRing n` having nonzero annihilator (the vertex set of the annihilating-ideal graph). -/
@[expose]
def idealOfSubspaceAnnEquiv (n : ℕ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) ≃
      {I : Ideal (NikandishRing n) // I ≠ ⊥ ∧ I.annihilator ≠ ⊥} :=
  (idealOfSubspaceEquiv n).trans
    (Equiv.subtypeEquivRight fun _ ↦ ne_bot_and_annihilator_ne_bot_iff_ne_bot_and_ne_top.symm)

/-- Forward application of `idealOfSubspaceAnnEquiv`. -/
@[simp, grind =]
theorem idealOfSubspaceAnnEquiv_apply {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (idealOfSubspaceAnnEquiv n U : Ideal (NikandishRing n)) = idealOfSubspace U :=
  rfl

/-- Inverse application of `idealOfSubspaceAnnEquiv`. -/
@[simp, grind =]
theorem idealOfSubspaceAnnEquiv_symm_apply {n : ℕ}
    (I : {I : Ideal (NikandishRing n) // I ≠ ⊥ ∧ I.annihilator ≠ ⊥}) :
    (idealOfSubspaceAnnEquiv n).symm I = subspaceOfIdeal I.1 :=
  rfl

/-- Bilinear vanishing characterization of $I_U I_W = 0$ in `NikandishRing n`: the product of
`idealOfSubspace U` and `idealOfSubspace W` is zero if and only if every $u \in U$ and $w \in W$
satisfy `dotProductBilin (ZMod 2) (ZMod 2) u w = 0`. -/
theorem idealOfSubspace_mul_eq_bot_iff_forall {n : ℕ}
    (U W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    idealOfSubspace U * idealOfSubspace W = ⊥ ↔
      ∀ u ∈ U, ∀ w ∈ W, dotProductBilin (ZMod 2) (ZMod 2) u w = 0 := by
  rw [eq_bot_iff, Ideal.mul_le]
  constructor
  · intro h u hu w hw
    have hprod : vecEmb n u * vecEmb n w = 0 :=
      Ideal.mem_bot.mp (h _ (vecEmb_mem_idealOfSubspace hu) _ (vecEmb_mem_idealOfSubspace hw))
    rw [vecEmb_mul_vecEmb, smul_z_eq_zero_iff] at hprod
    exact hprod
  · intro h r hr s hs
    obtain ⟨hr1, hr2⟩ := mem_idealOfSubspace_iff.mp hr
    obtain ⟨hs1, hs2⟩ := mem_idealOfSubspace_iff.mp hs
    have hr_eq : r = vecEmb n (reprLinearEquiv n r).2.1 + (reprLinearEquiv n r).2.2 • z n := by
      simpa only [hr1, map_zero, zero_add] using eq_repr r
    have hs_eq : s = vecEmb n (reprLinearEquiv n s).2.1 + (reprLinearEquiv n s).2.2 • z n := by
      simpa only [hs1, map_zero, zero_add] using eq_repr s
    rw [Ideal.mem_bot]
    calc
      r * s = (vecEmb n (reprLinearEquiv n r).2.1 + (reprLinearEquiv n r).2.2 • z n) *
          (vecEmb n (reprLinearEquiv n s).2.1 + (reprLinearEquiv n s).2.2 • z n) := by
        rw [← hr_eq, ← hs_eq]
      _ = 0 := by
        rw [add_mul, mul_add, mul_add, vecEmb_mul_vecEmb, h _ hr2 _ hs2, zero_smul]
        have h1 : vecEmb n (reprLinearEquiv n r).2.1 * ((reprLinearEquiv n s).2.2 • z n) = 0 := by
          rw [mul_smul_comm, vecEmb_mul_z, smul_zero]
        have h2 : (reprLinearEquiv n r).2.2 • z n * vecEmb n (reprLinearEquiv n s).2.1 = 0 := by
          rw [smul_mul_assoc, z_mul_vecEmb, smul_zero]
        have h3 : (reprLinearEquiv n r).2.2 • z n * ((reprLinearEquiv n s).2.2 • z n) = 0 := by
          rw [smul_mul_smul_comm, z_mul_self, smul_zero]
        rw [h1, h2, h3, add_zero, add_zero]

/-- For all subspaces $U, W \le \mathbb{F}_2^n$, the product of their associated ideals in
`NikandishRing n` vanishes if and only if $U$ is contained in the Euclidean dual $W^\perp$:
`idealOfSubspace U * idealOfSubspace W = ⊥ ↔ U ≤ W.euclideanDual`. -/
@[simp, grind =]
theorem idealOfSubspace_mul_eq_bot_iff {n : ℕ}
    (U W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    idealOfSubspace U * idealOfSubspace W = ⊥ ↔ U ≤ W.euclideanDual := by
  rw [idealOfSubspace_mul_eq_bot_iff_forall]
  constructor
  · intro h u hu
    rw [Submodule.mem_euclideanDual]
    intro w hw
    have h0 := h u hu w hw
    rw [dotProductBilin_apply_apply, dotProduct_comm] at h0
    exact h0
  · intro h u hu w hw
    rw [dotProductBilin_apply_apply, dotProduct_comm]
    exact Submodule.mem_euclideanDual.mp (h hu) w hw

end NikandishRing

end Papers.arxiv_2609_22769

end
