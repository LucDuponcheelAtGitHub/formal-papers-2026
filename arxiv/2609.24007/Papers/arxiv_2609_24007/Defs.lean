module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiheng Xia, "The Auslander--Reiten
   conjecture for quantum complete intersections", arXiv:2609.24007 (v1),
   https://arxiv.org/abs/2609.24007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.NoncommutativeGeometry.QuasiFree
public import Mathlib.Algebra.FreeAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Quantum Complete Intersections: Presentation and Ordered Monomial Product

This module formalizes Section 1 (`eq:QCI`) and the PBW product formula (`eq:PBWproduct` in
Section 2.1, `lem:structure`) of Weiheng Xia, *"The Auslander--Reiten conjecture for quantum
complete intersections"*, `arXiv:2609.24007v1`:

Given a field `k`, a number of generators `c : ℕ`, truncation exponents `a : Fin c → ℕ`, and
commutation parameters `q : Fin c → Fin c → kˣ`, the quantum complete intersection `QCIAlg k a q`
(`A(a, q)`) is defined as the quotient of `FreeAlgebra k (Fin c)` by the two-sided ideal generated
by `x_i^{a_i}` (`1 ≤ i ≤ c`) and `x_i x_j - q_{ij} x_j x_i` (`1 ≤ i < j ≤ c`).

## Main declarations

* `Papers.arxiv_2609_24007.qciRelSet`, `Papers.arxiv_2609_24007.qciIdeal`,
  `Papers.arxiv_2609_24007.QCIAlg`: defining relation set, two-sided ideal, and quotient
  `k`-algebra `A(a, q)` (`eq:QCI`).
* `Papers.arxiv_2609_24007.qciGen`, `Papers.arxiv_2609_24007.qciLift`,
  `Papers.arxiv_2609_24007.qciLift_gen`, `Papers.arxiv_2609_24007.qciAlgHom_ext`: canonical
  generators `x_i`, universal lifting property of `QCIAlg k a q`, and algebra-homomorphism
  extensionality.
* `Papers.arxiv_2609_24007.QCIExp`, `Papers.arxiv_2609_24007.card_qciExp`,
  `Papers.arxiv_2609_24007.qciKappa`, `Papers.arxiv_2609_24007.qciMonomial`,
  `Papers.arxiv_2609_24007.qciMonomial_mul`: bounded exponent multi-indices
  `I = {α : Fin c → ℕ // ∀ i, α i < a i}`, cardinality, structure factor
  `κ(α, β) = ∏_{u < v} q_{uv}^{-α_v β_u}`, ordered monomials `x^α = x_1^{α_1} ⋯ x_c^{α_c}`, and
  the PBW product formula (`eq:PBWproduct`).

## Source correspondence

* Section 1 (`\label{eq:QCI}`, L94--102): `qciRelSet`, `qciIdeal`, `QCIAlg`, `qciMkAlgHom`,
  `qciGen`, `qciGen_pow_eq_zero`, `qciGen_mul_of_lt`, `qciGen_mul_of_gt`, `qciLift`, `qciLift_gen`,
  `qciAlgHom_ext`.
* Section 2.1 (`\label{lem:structure}` & `\label{eq:PBWproduct}`, L140--159): `QCIExp`,
  `qciExpEquivPiFin`, `card_qciExp`, `qciKappa`, `qciKappa_cocycle`, `qciMonomial`,
  `qciMonomial_mul`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_24007

universe u

/-! ### 1. Presentation of Quantum Complete Intersections (`eq:QCI`) -/

section Presentation

variable (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ)

/-- Defining relation set in `FreeAlgebra k (Fin c)` for the quantum complete intersection
`A(a, q)` (`eq:QCI`): power relations `x_i^{a_i}` for all `i : Fin c` and commutation relations
`x_i x_j - q_{ij} x_j x_i` for all `i < j`. -/
def qciRelSet : Set (FreeAlgebra k (Fin c)) :=
  (Set.range fun i : Fin c ↦ (FreeAlgebra.ι k i) ^ a i) ∪
    {r | ∃ i j : Fin c, i < j ∧
      r = FreeAlgebra.ι k i * FreeAlgebra.ι k j -
        (q i j : k) • (FreeAlgebra.ι k j * FreeAlgebra.ι k i)}

/-- Defining two-sided ideal in `FreeAlgebra k (Fin c)` for `A(a, q)` (`eq:QCI`). -/
def qciIdeal : TwoSidedIdeal (FreeAlgebra k (Fin c)) :=
  TwoSidedIdeal.span (qciRelSet k a q)

/-- The quantum complete intersection `A(a, q)` (`eq:QCI`), defined as the quotient of
`FreeAlgebra k (Fin c)` by `qciIdeal k a q`. -/
abbrev QCIAlg : Type u :=
  FreeAlgebra k (Fin c) ⧸ qciIdeal k a q

/-- Canonical surjective `k`-algebra quotient map `FreeAlgebra k (Fin c) →ₐ[k] QCIAlg k a q`. -/
def qciMkAlgHom : FreeAlgebra k (Fin c) →ₐ[k] QCIAlg k a q :=
  TwoSidedIdeal.Quotient.mkAlgHom k (qciIdeal k a q)

/-- The `i`-th canonical generator `x_i` of `QCIAlg k a q`. -/
def qciGen (i : Fin c) : QCIAlg k a q :=
  qciMkAlgHom k a q (FreeAlgebra.ι k i)

variable {k a q}

@[simp]
theorem qciMkAlgHom_ι (i : Fin c) :
    qciMkAlgHom k a q (FreeAlgebra.ι k i) = qciGen k a q i := by
  rfl

theorem qciMkAlgHom_surjective : Function.Surjective (qciMkAlgHom k a q) := by
  exact TwoSidedIdeal.Quotient.mkAlgHom_surjective (qciIdeal k a q)

/-- Power relation `x_i^{a_i} = 0` in `QCIAlg k a q`. -/
@[simp]
theorem qciGen_pow_eq_zero (i : Fin c) : (qciGen k a q i) ^ a i = 0 := by
  rw [qciGen, ← map_pow, qciMkAlgHom, TwoSidedIdeal.Quotient.coe_mkAlgHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (Or.inl ⟨i, rfl⟩)

/-- Defining skew-commutation relation `x_i x_j = q_{ij} x_j x_i` for `i < j` in `QCIAlg k a q`. -/
theorem qciGen_mul_of_lt {i j : Fin c} (hij : i < j) :
    qciGen k a q i * qciGen k a q j = (q i j : k) • (qciGen k a q j * qciGen k a q i) := by
  rw [← sub_eq_zero, qciGen, qciGen, ← map_mul, ← map_mul, ← map_smul, ← map_sub,
    qciMkAlgHom, TwoSidedIdeal.Quotient.coe_mkAlgHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (Or.inr ⟨i, j, hij, rfl⟩)

/-- Reordering relation `x_v x_u = q_{uv}^{-1} x_u x_v` for `u < v` in `QCIAlg k a q`. -/
theorem qciGen_mul_of_gt {u v : Fin c} (huv : u < v) :
    qciGen k a q v * qciGen k a q u =
      ((q u v)⁻¹ : kˣ) • (qciGen k a q u * qciGen k a q v) := by
  rw [qciGen_mul_of_lt huv, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

/-- Universal property of `QCIAlg k a q`: any `k`-algebra `B` with images `g : Fin c → B`
satisfying `g i ^ a i = 0` and `g i * g j = q i j • (g j * g i)` (`i < j`) induces a unique
`k`-algebra homomorphism `QCIAlg k a q →ₐ[k] B`. -/
noncomputable def qciLift {B : Type*} [Ring B] [Algebra k B] (g : Fin c → B)
    (hpow : ∀ i : Fin c, g i ^ a i = 0)
    (hcomm : ∀ ⦃i j : Fin c⦄, i < j → g i * g j = (q i j : k) • (g j * g i)) :
    QCIAlg k a q →ₐ[k] B :=
  TwoSidedIdeal.Quotient.liftAlgHom (qciIdeal k a q) (FreeAlgebra.lift k g) fun r hr ↦ by
    refine TwoSidedIdeal.span_induction
      (p := fun x _ ↦ FreeAlgebra.lift k g x = 0) ?_
      (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun x _ hx ↦ by rw [map_neg, hx, neg_zero])
      (fun x y _ hy ↦ by rw [map_mul, hy, mul_zero])
      (fun x y _ hx ↦ by rw [map_mul, hx, zero_mul]) hr
    rintro x (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · rw [map_pow, FreeAlgebra.lift_ι_apply, hpow i]
    · rw [map_sub, map_mul, map_smul, map_mul, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply, hcomm hij, sub_self]

/-- Evaluation of `qciLift` on the canonical generator `qciGen k a q i`. -/
@[simp]
theorem qciLift_gen {B : Type*} [Ring B] [Algebra k B] (g : Fin c → B)
    (hpow : ∀ i : Fin c, g i ^ a i = 0)
    (hcomm : ∀ ⦃i j : Fin c⦄, i < j → g i * g j = (q i j : k) • (g j * g i)) (i : Fin c) :
    qciLift g hpow hcomm (qciGen k a q i) = g i := by
  rw [qciLift, qciGen, qciMkAlgHom, ← AlgHom.comp_apply,
    TwoSidedIdeal.Quotient.liftAlgHom_comp_mkAlgHom, FreeAlgebra.lift_ι_apply]

/-- Extensionality for `k`-algebra homomorphisms out of `QCIAlg k a q`: agreement on all canonical
generators `qciGen k a q i` suffices. -/
@[ext]
theorem qciAlgHom_ext {B : Type*} [Ring B] [Algebra k B]
    {f₁ f₂ : QCIAlg k a q →ₐ[k] B}
    (h : ∀ i : Fin c, f₁ (qciGen k a q i) = f₂ (qciGen k a q i)) : f₁ = f₂ := by
  apply TwoSidedIdeal.Quotient.algHom_ext
  apply FreeAlgebra.hom_ext
  ext i
  exact h i

end Presentation

/-! ### 2. Exponent Vectors, Structure Factor `κ`, and Ordered Monomials -/

section Monomials

/-- Predicate `∀ i, α i < a i` characterizing multi-indices in `I`. -/
abbrev IsBoundedExp {c : ℕ} (a : Fin c → ℕ) (α : Fin c → ℕ) : Prop :=
  ∀ i : Fin c, α i < a i

/-- Bounded exponent multi-indices `I = {α : Fin c → ℕ // ∀ i, α i < a i}` indexing the PBW basis
of `QCIAlg k a q`. -/
abbrev QCIExp {c : ℕ} (a : Fin c → ℕ) : Type :=
  {α : Fin c → ℕ // IsBoundedExp a α}

/-- Equivalence between `QCIExp a` and `(i : Fin c) → Fin (a i)`. -/
def qciExpEquivPiFin {c : ℕ} (a : Fin c → ℕ) : QCIExp a ≃ ((i : Fin c) → Fin (a i)) where
  toFun α i := ⟨α.1 i, α.2 i⟩
  invFun f := ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scoped `Fintype` instance on `QCIExp a` transported along `qciExpEquivPiFin a`. -/
scoped instance instFintypeQCIExp {c : ℕ} (a : Fin c → ℕ) : Fintype (QCIExp a) :=
  Fintype.ofEquiv ((i : Fin c) → Fin (a i)) (qciExpEquivPiFin a).symm

/-- Cardinality `|I| = ∏_{i=1}^c a_i` of the bounded exponent multi-index set `QCIExp a`. -/
@[scoped simp]
theorem card_qciExp {c : ℕ} (a : Fin c → ℕ) : Fintype.card (QCIExp a) = ∏ i : Fin c, a i := by
  rw [Fintype.card_congr (qciExpEquivPiFin a), Fintype.card_pi]
  simp

/-- Zero multi-index `0 ∈ I` when `∀ i, 0 < a i`. -/
def qciZeroExp {c : ℕ} (a : Fin c → ℕ) (ha : ∀ i : Fin c, 0 < a i) : QCIExp a :=
  ⟨0, fun i ↦ ha i⟩

@[simp]
theorem coe_qciZeroExp {c : ℕ} (a : Fin c → ℕ) (ha : ∀ i : Fin c, 0 < a i) :
    (qciZeroExp a ha).1 = 0 := by
  rfl

/-- Single generator multi-index `e_i ∈ I` when `∀ j, 2 ≤ a j`. -/
def qciSingleExp {c : ℕ} (a : Fin c → ℕ) (ha : ∀ j : Fin c, 2 ≤ a j) (i : Fin c) : QCIExp a :=
  ⟨Pi.single i 1, fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using lt_of_lt_of_le one_lt_two (ha j)
    · simp [Pi.single_eq_of_ne hji, lt_of_lt_of_le zero_lt_two (ha j)]⟩

@[simp]
theorem coe_qciSingleExp {c : ℕ} (a : Fin c → ℕ) (ha : ∀ j : Fin c, 2 ≤ a j) (i : Fin c) :
    (qciSingleExp a ha i).1 = Pi.single i 1 := by
  rfl

/-- Top multi-index `ω = (a_1 - 1, …, a_c - 1) ∈ I` when `∀ i, 0 < a i`. -/
def qciTopExp {c : ℕ} (a : Fin c → ℕ) (ha : ∀ i : Fin c, 0 < a i) : QCIExp a :=
  ⟨fun i ↦ a i - 1, fun i ↦ Nat.sub_lt (ha i) zero_lt_one⟩

@[simp]
theorem coe_qciTopExp {c : ℕ} (a : Fin c → ℕ) (ha : ∀ i : Fin c, 0 < a i) (i : Fin c) :
    (qciTopExp a ha).1 i = a i - 1 := by
  rfl

/-- Pairs `(u, v)` in `Fin c × Fin c` with `u < v`. -/
def qciLtPairs (c : ℕ) : Finset (Fin c × Fin c) :=
  Finset.univ.filter fun p : Fin c × Fin c ↦ p.1 < p.2

@[simp]
theorem mem_qciLtPairs {c : ℕ} {p : Fin c × Fin c} :
    p ∈ qciLtPairs c ↔ p.1 < p.2 := by
  simp [qciLtPairs]

/-- PBW commutation factor `κ(α, β) = ∏_{u < v} q_{uv}^{-α_v β_u} ∈ kˣ` from Section 2.1. -/
def qciKappa {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ) (α β : Fin c → ℕ) : kˣ :=
  ∏ p ∈ qciLtPairs c, (q p.1 p.2) ^ (-((α p.2 : ℤ) * (β p.1 : ℤ)))

theorem qciKappa_def {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ) (α β : Fin c → ℕ) :
    qciKappa q α β = ∏ p ∈ qciLtPairs c, (q p.1 p.2) ^ (-((α p.2 : ℤ) * (β p.1 : ℤ))) := by
  rfl

@[simp]
theorem qciKappa_zero_left {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (β : Fin c → ℕ) :
    qciKappa q 0 β = 1 := by
  simp [qciKappa]

@[simp]
theorem qciKappa_zero_right {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (α : Fin c → ℕ) :
    qciKappa q α 0 = 1 := by
  simp [qciKappa]

theorem qciKappa_add_left {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (α β γ : Fin c → ℕ) :
    qciKappa q (α + β) γ = qciKappa q α γ * qciKappa q β γ := by
  rw [qciKappa, qciKappa, qciKappa, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← zpow_add]
  congr 1
  simp [Pi.add_apply]
  ring

theorem qciKappa_add_right {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (α β γ : Fin c → ℕ) :
    qciKappa q α (β + γ) = qciKappa q α β * qciKappa q α γ := by
  rw [qciKappa, qciKappa, qciKappa, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← zpow_add]
  congr 1
  simp [Pi.add_apply]
  ring

/-- 2-cocycle associativity identity `κ(α, β) κ(α + β, γ) = κ(β, γ) κ(α, β + γ)` used in the proof
of `lem:structure`. -/
theorem qciKappa_cocycle {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (α β γ : Fin c → ℕ) :
    qciKappa q α β * qciKappa q (α + β) γ = qciKappa q β γ * qciKappa q α (β + γ) := by
  rw [qciKappa_add_left, qciKappa_add_right]
  ac_rfl

variable (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ)

/-- Ordered monomial `x^α = x_1^{α_1} ⋯ x_c^{α_c}` in `QCIAlg k a q`. -/
def qciMonomial (α : Fin c → ℕ) : QCIAlg k a q :=
  ((List.finRange c).map fun i ↦ (qciGen k a q i) ^ (α i)).prod

theorem qciMonomial_def (α : Fin c → ℕ) :
    qciMonomial k a q α = ((List.finRange c).map fun i ↦ (qciGen k a q i) ^ (α i)).prod := by
  rfl

@[simp]
theorem qciMonomial_zero : qciMonomial k a q 0 = 1 := by
  unfold qciMonomial
  have hones : ((List.finRange c).map fun i : Fin c ↦ (qciGen k a q i) ^ ((0 : Fin c → ℕ) i)) =
      List.replicate c (1 : QCIAlg k a q) := by
    simp [List.map_const']
  rw [hones, List.prod_replicate, one_pow]

private lemma list_prod_map_single {M : Type*} [Monoid M] {ι : Type*} (L : List ι)
    (hnd : L.Nodup) {i : ι} (hmem : i ∈ L) (f : ι → M) (hf : ∀ j, j ≠ i → f j = 1) :
    (L.map f).prod = f i := by
  induction L with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · rw [List.map_cons, List.prod_cons]
      have hxs : (xs.map f).prod = 1 := by
        refine List.prod_eq_one fun y hy ↦ ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        exact hf j fun hji ↦ hnd.1 (hji ▸ hj)
      rw [hxs, mul_one]
    · rw [List.map_cons, List.prod_cons, hf x (fun hxi ↦ hnd.1 (hxi ▸ hmem')), one_mul]
      exact ih hnd.2 hmem'

theorem qciMonomial_single (i : Fin c) (m : ℕ) :
    qciMonomial k a q (Pi.single i m) = (qciGen k a q i) ^ m := by
  classical
  unfold qciMonomial
  let f : Fin c → QCIAlg k a q := fun j ↦ (qciGen k a q j) ^ ((Pi.single i m : Fin c → ℕ) j)
  have hf_ne : ∀ j : Fin c, j ≠ i → f j = 1 := fun j hj ↦ by simp [f, Pi.single_eq_of_ne hj]
  have hprod := list_prod_map_single (List.finRange c) (List.nodup_finRange c)
    (List.mem_finRange i) f hf_ne
  simpa [f] using hprod

@[simp]
theorem qciMonomial_single_one (i : Fin c) :
    qciMonomial k a q (Pi.single i 1) = qciGen k a q i := by
  rw [qciMonomial_single, pow_one]

private lemma qciGen_pow_comm_of_lt {i j : Fin c} (hij : i < j) (m n : ℕ) :
    (qciGen k a q j) ^ n * (qciGen k a q i) ^ m =
      ((q i j) ^ (-((n : ℤ) * (m : ℤ))) : kˣ) •
        ((qciGen k a q i) ^ m * (qciGen k a q j) ^ n) := by
  have h1 : ∀ r : ℕ, qciGen k a q j * (qciGen k a q i) ^ r =
      ((q i j) ^ (-(r : ℤ)) : kˣ) • ((qciGen k a q i) ^ r * qciGen k a q j) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        qciGen k a q j * (qciGen k a q i) ^ (r + 1)
            = (qciGen k a q j * (qciGen k a q i) ^ r) * qciGen k a q i := by
              rw [pow_succ, mul_assoc]
        _ = ((q i j) ^ (-(r : ℤ)) : kˣ) •
              ((qciGen k a q i) ^ r * (qciGen k a q j * qciGen k a q i)) := by
              rw [ih, smul_mul_assoc, mul_assoc]
        _ = ((q i j) ^ (-((r + 1 : ℕ) : ℤ)) : kˣ) •
              ((qciGen k a q i) ^ (r + 1) * qciGen k a q j) := by
              rw [qciGen_mul_of_gt hij, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ,
                ← zpow_neg_one, ← zpow_add]
              congr 2
              push_cast
              ring
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (qciGen k a q j) ^ (n + 1) * (qciGen k a q i) ^ m
          = (qciGen k a q j) ^ n * (qciGen k a q j * (qciGen k a q i) ^ m) := by
            rw [pow_succ, mul_assoc]
      _ = ((q i j) ^ (-(m : ℤ)) : kˣ) •
            (((qciGen k a q j) ^ n * (qciGen k a q i) ^ m) * qciGen k a q j) := by
            rw [h1 m, mul_smul_comm, mul_assoc]
      _ = ((q i j) ^ (-(((n + 1 : ℕ) : ℤ) * (m : ℤ))) : kˣ) •
            ((qciGen k a q i) ^ m * (qciGen k a q j) ^ (n + 1)) := by
            rw [ih, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, ← zpow_add]
            congr 2
            push_cast
            ring

/-- Unconditional product identity `x^α x^β = κ(α, β) x^{α + β}` in `QCIAlg k a q` before checking
whether `α + β` exceeds `a`. -/
theorem qciMonomial_mul_unbounded (α β : Fin c → ℕ) :
    qciMonomial k a q α * qciMonomial k a q β =
      (qciKappa q α β : kˣ) • qciMonomial k a q (α + β) := by
  classical
  suffices h : ∀ s : ℕ,
      let L := (List.finRange c).drop s
      ((L.map fun i ↦ (qciGen k a q i) ^ (α i)).prod) *
        ((L.map fun i ↦ (qciGen k a q i) ^ (β i)).prod) =
      (∏ p ∈ (qciLtPairs c).filter (fun p ↦ s ≤ p.1.1),
        (q p.1 p.2) ^ (-((α p.2 : ℤ) * (β p.1 : ℤ)))) •
        ((L.map fun i ↦ (qciGen k a q i) ^ (α i + β i)).prod) by
    simpa [qciMonomial, qciKappa, Pi.add_apply] using h 0
  intro s
  induction hlen : c - s generalizing s with
  | zero =>
    have hs : c ≤ s := Nat.le_of_sub_eq_zero hlen
    have hdrop : (List.finRange c).drop s = [] :=
      List.drop_eq_nil_of_le (by simpa using hs)
    have hfilt : (qciLtPairs c).filter (fun p ↦ s ≤ p.1.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      exact absurd (lt_of_le_of_lt hs (lt_of_le_of_lt hp p.1.2)) (lt_irrefl _)
    simp [hdrop, hfilt]
  | succ d ih =>
    have hs_lt : s < c := Nat.lt_of_sub_eq_succ hlen
    let i0 : Fin c := ⟨s, hs_lt⟩
    have hdrop : (List.finRange c).drop s = i0 :: (List.finRange c).drop (s + 1) := by
      have hlen : s < (List.finRange c).length := by simpa using hs_lt
      rw [← List.cons_getElem_drop_succ (h := hlen)]
      simp [i0]
    let L' := (List.finRange c).drop (s + 1)
    have hcomm_L' :
        ((L'.map fun j ↦ (qciGen k a q j) ^ (α j)).prod) * (qciGen k a q i0) ^ (β i0) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin c ↦ i0 < j),
            (q i0 j) ^ (-((α j : ℤ) * (β i0 : ℤ)))) •
            ((qciGen k a q i0) ^ (β i0) * (L'.map fun j ↦ (qciGen k a q j) ^ (α j)).prod) := by
      have hmem_gt : ∀ j ∈ L', i0 < j := by
        intro j hj
        have hdrop_mem : j ∈ (List.finRange c).drop (s + 1) := hj
        rw [List.mem_iff_getElem] at hdrop_mem
        obtain ⟨idx, hidx, hj_eq⟩ := hdrop_mem
        rw [List.getElem_drop, List.getElem_finRange] at hj_eq
        subst hj_eq
        exact Fin.mk_lt_mk.mpr (by dsimp [i0]; omega)
      have hnodup : ((List.finRange c).drop (s + 1)).Nodup :=
        (List.nodup_finRange c).sublist (List.drop_sublist _ _)
      have hfilt_eq : Finset.univ.filter (fun j : Fin c ↦ i0 < j) = L'.toFinset := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        refine ⟨fun hj ↦ ?_, fun hj ↦ hmem_gt j hj⟩
        have hlt_val : s < j.1 := hj
        have hjc : j.1 < c := j.2
        have hidx : j.1 - (s + 1) < L'.length := by
          simp only [L', List.length_drop, List.length_finRange]
          omega
        have hget : L'[j.1 - (s + 1)] = j := by
          simp only [L', List.getElem_drop, List.getElem_finRange]
          ext
          dsimp
          omega
        exact hget ▸ List.getElem_mem hidx
      rw [hfilt_eq]
      have hndL : L'.Nodup := hnodup
      generalize (L' : List (Fin c)) = L at hmem_gt hndL ⊢
      clear L' hfilt_eq hnodup hdrop ih hlen
      induction L with
      | nil => simp
      | cons j js ihL =>
        rw [List.nodup_cons] at hndL
        have hj_gt : i0 < j := hmem_gt j List.mem_cons_self
        have hjs_gt : ∀ x ∈ js, i0 < x := fun x hx ↦ hmem_gt x (List.mem_cons_of_mem j hx)
        rw [List.toFinset_cons, Finset.prod_insert (mt List.mem_toFinset.mp hndL.1),
          List.map_cons, List.prod_cons, mul_assoc, ihL hjs_gt hndL.2, mul_smul_comm,
          ← mul_assoc, qciGen_pow_comm_of_lt k a q hj_gt (β i0) (α j), smul_mul_assoc, smul_smul,
          mul_comm ((q i0 j) ^ _) _, mul_assoc]
    have ih_step := ih (s + 1) (by omega)
    dsimp only at ih_step ⊢
    rw [hdrop, List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      List.prod_cons]
    calc
      ((qciGen k a q i0) ^ (α i0) * (L'.map fun i ↦ (qciGen k a q i) ^ (α i)).prod) *
          ((qciGen k a q i0) ^ (β i0) * (L'.map fun i ↦ (qciGen k a q i) ^ (β i)).prod)
          = (qciGen k a q i0) ^ (α i0) *
              (((L'.map fun i ↦ (qciGen k a q i) ^ (α i)).prod * (qciGen k a q i0) ^ (β i0)) *
                (L'.map fun i ↦ (qciGen k a q i) ^ (β i)).prod) := by
            simp only [mul_assoc]
      _ = (∏ j ∈ Finset.univ.filter (fun j : Fin c ↦ i0 < j),
            (q i0 j) ^ (-((α j : ℤ) * (β i0 : ℤ)))) •
            (((qciGen k a q i0) ^ (α i0) * (qciGen k a q i0) ^ (β i0)) *
              ((L'.map fun i ↦ (qciGen k a q i) ^ (α i)).prod *
                (L'.map fun i ↦ (qciGen k a q i) ^ (β i)).prod)) := by
            rw [hcomm_L', smul_mul_assoc, mul_smul_comm]
            simp only [mul_assoc]
      _ = ((∏ j ∈ Finset.univ.filter (fun j : Fin c ↦ i0 < j),
              (q i0 j) ^ (-((α j : ℤ) * (β i0 : ℤ)))) *
            (∏ p ∈ (qciLtPairs c).filter (fun p ↦ s + 1 ≤ p.1.1),
              (q p.1 p.2) ^ (-((α p.2 : ℤ) * (β p.1 : ℤ))))) •
            ((qciGen k a q i0) ^ (α i0 + β i0) *
              (L'.map fun i ↦ (qciGen k a q i) ^ (α i + β i)).prod) := by
            rw [← pow_add, ih_step, mul_smul_comm, smul_smul]
      _ = (∏ p ∈ (qciLtPairs c).filter (fun p ↦ s ≤ p.1.1),
            (q p.1 p.2) ^ (-((α p.2 : ℤ) * (β p.1 : ℤ)))) •
            ((qciGen k a q i0) ^ (α i0 + β i0) *
              (L'.map fun i ↦ (qciGen k a q i) ^ (α i + β i)).prod) := by
            congr 2
            let S_eq := (qciLtPairs c).filter (fun p ↦ p.1 = i0)
            let S_gt := (qciLtPairs c).filter (fun p ↦ s + 1 ≤ p.1.1)
            have hdisj : Disjoint S_eq S_gt := by
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              have h1 : p.1 = i0 := (Finset.mem_filter.mp hp1).2
              have h2 : s + 1 ≤ p.1.1 := (Finset.mem_filter.mp hp2).2
              rw [h1] at h2
              exact absurd h2 (by simp [i0])
            have hunion : (qciLtPairs c).filter (fun p ↦ s ≤ p.1.1) = S_eq ∪ S_gt := by
              ext p
              simp only [S_eq, S_gt, Finset.mem_union, Finset.mem_filter]
              refine ⟨fun ⟨hp, hle⟩ ↦ ?_, fun h ↦ ?_⟩
              · rcases eq_or_lt_of_le hle with heq | hlt
                · exact Or.inl ⟨hp, Fin.ext heq.symm⟩
                · exact Or.inr ⟨hp, hlt⟩
              · rcases h with ⟨hp, hp1⟩ | ⟨hp, hlt⟩
                · rw [hp1]
                  exact ⟨hp, le_rfl⟩
                · exact ⟨hp, Nat.le_of_succ_le hlt⟩
            rw [hunion, Finset.prod_union hdisj]
            congr 1
            refine Finset.prod_bij (fun j _ ↦ (i0, j)) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              simp [S_eq, qciLtPairs, hj]
            · intro j₁ _ j₂ _ h
              exact (Prod.mk.inj h).2
            · rintro ⟨u, v⟩ hp
              simp only [S_eq, qciLtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp.2 ▸ hp.1⟩,
                Prod.ext hp.2.symm rfl⟩
            · intro j _
              rfl

private lemma list_prod_eq_zero_of_zero_mem {R : Type*} [MulZeroOneClass R] {L : List R}
    (h : (0 : R) ∈ L) : L.prod = 0 := by
  induction L with
  | nil => cases h
  | cons x xs ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | hxs
    · rw [List.prod_cons, zero_mul]
    · rw [List.prod_cons, ih hxs, mul_zero]

/-- Any ordered monomial `x^γ` with `a i ≤ γ i` for some `i` vanishes in `QCIAlg k a q`. -/
theorem qciMonomial_eq_zero_of_not_isBoundedExp {γ : Fin c → ℕ} (h : ¬ IsBoundedExp a γ) :
    qciMonomial k a q γ = 0 := by
  unfold IsBoundedExp at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hpow0 : (qciGen k a q i) ^ (γ i) = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd, pow_add, qciGen_pow_eq_zero, zero_mul]
  unfold qciMonomial
  exact list_prod_eq_zero_of_zero_mem (List.mem_map.mpr ⟨i, List.mem_finRange i, hpow0⟩)

/-- **PBW Product Formula** (`eq:PBWproduct` in `lem:structure`): for any `α, β`,
`x^α * x^β = κ(α, β) • x^{α + β}` if `α + β ∈ I`, and `0` otherwise. -/
theorem qciMonomial_mul (α β : Fin c → ℕ) :
    qciMonomial k a q α * qciMonomial k a q β =
      if IsBoundedExp a (α + β) then (qciKappa q α β : kˣ) • qciMonomial k a q (α + β) else 0 := by
  rw [qciMonomial_mul_unbounded]
  split_ifs with h
  · rfl
  · rw [qciMonomial_eq_zero_of_not_isBoundedExp k a q h, smul_zero]

end Monomials

end Papers.arxiv_2609_24007
