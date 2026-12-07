module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "Matrix Multiplication from
   Polynomial Packings: A Constructive and Elementary Proof of $ω\le9/4$", arXiv:2610.28627 (v2),
   https://arxiv.org/abs/2610.28627. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Polynomial
import Batteries.Tactic.Lint
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Inline Section 3 Constructions: Primal Packing and Left-Input Separation

Direct in-package formalization of Rafael Pass, *"Matrix Multiplication from Polynomial Packings:
A Constructive Proof of $\omega \le 9/4$"* (`arXiv:2610.28627v2`), Section 3.1 (Theorem 3.1,
`lem:primal`, `MM-rewritten-updated.tex:970–1063`) and Section 3.3 (Lemma 3.4, `lem:sl-to-pp`,
`MM-rewritten-updated.tex:1183–1268`), under standard Lean axioms.

## Main results

* `Papers.arxiv_2610_28627.primal_isSLDegen`: Pass's `(c + 2)`-for-`c` telescoping-sum
  construction (`E_j = P_j - z^t P_{j+1} + ε z^b Q^{(j)}`) proving Theorem 3.1 directly.
* `Papers.arxiv_2610_28627.isSLDegen_separate`: Pass's Lagrange-interpolation construction at
  nodes `0, …, 2 w - 2` and `i + ε j` proving Lemma 3.4 directly.
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Polynomial

/-! ### Section 3.1: Explicit Telescoping Primal Packing (`lem:primal`) -/

section Primal

variable {K : Type*} [CommRing K]

/-- The `c + 2` target tensors of Theorem 3.1: `c + 1` copies of `full a b` followed by
`mid a b`. -/
def primalTargetsTensor (a b c : ℕ) (j : Fin (c + 2)) :
    Cslib.Tensor K (Fin (a + b - 1)) (Fin (a + b - 1)) (Fin (a + b - 1)) :=
  if j.val ≤ c then Cslib.Tensor.full a b else Cslib.Tensor.mid a b

theorem primalTargetsTensor_of_le {a b c : ℕ} {j : Fin (c + 2)} (hj : j.val ≤ c) :
    (primalTargetsTensor a b c j : Cslib.Tensor K _ _ _) = Cslib.Tensor.full a b :=
  ite_eq_left hj

theorem primalTargetsTensor_of_gt {a b c : ℕ} {j : Fin (c + 2)} (hj : ¬j.val ≤ c) :
    (primalTargetsTensor a b c j : Cslib.Tensor K _ _ _) = Cslib.Tensor.mid a b :=
  ite_eq_right hj

/-- The `ε`-free part of the primal right encoder: `P_ν - z^t P_{ν+1}`. -/
def primalBeta₀ (b t ν y' j y : ℕ) : K :=
  (if j = ν ∧ y' = y ∧ y < b then 1 else 0) -
    (if j - 1 = ν ∧ 1 ≤ j ∧ y' = y + t ∧ y < b then 1 else 0)

/-- The `ε`-part of the primal right encoder: `ν`-th block of reversed `Q`, shifted by `z^b`. -/
def primalBeta₁ (b c t s ν y' j y : ℕ) : K :=
  if j = c + 1 ∧ b ≤ y' ∧ y' < b + t ∧ t * ν + y' + y + 1 = s + b then 1 else 0

/-- The `ε`-decoder of the full targets `j' ≤ c` (up to factor `ε`). -/
def primalGamma₁ (t s j' k ν ℓ : ℕ) : K :=
  if ℓ + t * ν = k + t * j' then (if k + t * j' < s then 1 else 0) - (if ν < j' then 1 else 0)
  else 0

/-- The `ε`-free decoder of the middle target `j' = c + 1`. -/
def primalGamma₀ (b t s k ν ℓ : ℕ) : K :=
  if k < b ∧ ℓ + t * ν + k + 1 = s + b then 1 else 0

/-- Explicit primal right-encoder polynomial matrix entry over `K[X]`. -/
noncomputable def primalBeta (b c t s ν y' j y : ℕ) : K[X] :=
  C (primalBeta₀ b t ν y' j y) + Polynomial.X * C (primalBeta₁ b c t s ν y' j y)

theorem primalBeta_def (b c t s ν y' j y : ℕ) :
    primalBeta (K := K) b c t s ν y' j y =
      C (primalBeta₀ b t ν y' j y) + Polynomial.X * C (primalBeta₁ b c t s ν y' j y) := by rfl

/-- Explicit primal decoder polynomial matrix entry over `K[X]`. -/
noncomputable def primalGamma (b c t s j' k ν ℓ : ℕ) : K[X] :=
  if j' ≤ c then Polynomial.X * C (primalGamma₁ t s j' k ν ℓ) else C (primalGamma₀ b t s k ν ℓ)

theorem primalGamma_def (b c t s j' k ν ℓ : ℕ) :
    primalGamma (K := K) b c t s j' k ν ℓ =
      if j' ≤ c then Polynomial.X * C (primalGamma₁ t s j' k ν ℓ)
      else C (primalGamma₀ b t s k ν ℓ) := by rfl

private theorem restrict_incl_slSum_apply {U V W U' V' W' ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype U'] [Fintype V'] [Fintype W'] [DecidableEq U'] (f : U → U')
    (β : Matrix (ι × V') (κ × V) K[X]) (γ : Matrix (κ × W) (ι × W') K[X])
    (G : ι → Cslib.Tensor K U' V' W') (x : U) (j : κ) (y : V) (j' : κ) (z : W) :
    Cslib.Tensor.restrict (Cslib.Tensor.incl f) β γ ((Cslib.Tensor.slSum G).map C) x (j, y)
        (j', z) =
      ∑ ν, ∑ y', ∑ ℓ, β (ν, y') (j, y) * γ (j', z) (ν, ℓ) * C (G ν (f x) y' ℓ) := by
  simp only [Cslib.Tensor.restrict, Cslib.Tensor.incl_apply, Cslib.Tensor.map_apply,
    Cslib.Tensor.slSum_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, apply_ite C,
    map_zero, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem sum_fin_mul_ite_eq {n : ℕ} (F : Fin n → K[X]) (P Q : Prop) [Decidable P]
    [Decidable Q] (m : ℕ) :
    ∑ ℓ : Fin n, F ℓ * C (if P ∧ Q ∧ m = ℓ.val then 1 else 0) =
      if h : P ∧ Q ∧ m < n then F ⟨m, h.2.2⟩ else 0 := by
  split_ifs with h
  · refine (Fintype.sum_eq_single ⟨m, h.2.2⟩ fun ℓ hℓ ↦ ?_).trans (by simp [h.1, h.2.1])
    simp [show m ≠ ℓ.val from fun hm ↦ hℓ (Fin.ext hm.symm)]
  · exact Finset.sum_eq_zero fun ℓ _ ↦ by
      simp [show ¬(P ∧ Q ∧ m = ℓ.val) from fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2 ▸ ℓ.isLt⟩]

private theorem primal_entry (a b c t : ℕ) (h : a + b - 1 ≤ a + (b + t) - 1)
    (x : Fin (a + b - 1)) (j j' : Fin (c + 2)) (y k : Fin (a + b - 1)) :
    Cslib.Tensor.restrict (Cslib.Tensor.incl (Fin.castLE h))
      (Matrix.of fun p q ↦ primalBeta (K := K) b c t (a + b - 1) p.1.val p.2.val q.1.val q.2.val)
      (Matrix.of fun q p ↦ primalGamma (K := K) b c t (a + b - 1) q.1.val q.2.val p.1.val p.2.val)
      ((Cslib.Tensor.slSum fun _ : Fin c ↦
        (Cslib.Tensor.full a (b + t) : Cslib.Tensor K _ _ _)).map C) x (j, y) (j', k) =
      ∑ ν ∈ range c, ∑ y' ∈ range (a + (b + t) - 1),
        primalBeta b c t (a + b - 1) ν y' j y *
          (if x < a ∧ y' < b + t ∧ x + y' < a + (b + t) - 1 then
            primalGamma b c t (a + b - 1) j' k ν (x + y') else 0) := by
  rw [restrict_incl_slSum_apply]
  simp only [Matrix.of_apply, Cslib.Tensor.full_apply, Fin.val_castLE, sum_fin_mul_ite_eq,
    dite_eq_ite]
  simp only [Finset.sum_fin_eq_sum_range, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun ν hν ↦ (dite_eq_left (mem_range.1 hν)).trans
    (Finset.sum_congr rfl fun y' hy' ↦ dite_eq_left (mem_range.1 hy'))

private theorem sum_primalBeta_mul_C (b c t s x j y : ℕ) (γ : ℕ → ℕ → K)
    (P : ℕ → Prop) [DecidablePred P] (n m : ℕ) :
    ∑ ν ∈ range n, ∑ y' ∈ range m, primalBeta (K := K) b c t s ν y' j y *
        (if P y' then C (γ ν (x + y')) else 0) =
      C (∑ ν ∈ range n, ∑ y' ∈ range m, primalBeta₀ b t ν y' j y *
          (if P y' then γ ν (x + y') else 0)) +
        Polynomial.X * C (∑ ν ∈ range n, ∑ y' ∈ range m, primalBeta₁ b c t s ν y' j y *
          (if P y' then γ ν (x + y') else 0)) := by
  simp only [primalBeta, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
  split_ifs
  · simp only [map_mul]; ring
  · simp

private theorem sum_primalBeta₀_mul {a b c t : ℕ} (ha : 1 ≤ a) (x j y : ℕ) (g : ℕ → ℕ → K) :
    ∑ ν ∈ range c, ∑ y' ∈ range (a + (b + t) - 1), primalBeta₀ (K := K) b t ν y' j y *
        (if x < a ∧ y' < b + t ∧ x + y' < a + (b + t) - 1 then g ν (x + y') else 0) =
      if x < a ∧ y < b then
        (if j < c then g j (x + y) else 0) -
          (if j - 1 < c ∧ 1 ≤ j then g (j - 1) (x + (y + t)) else 0)
      else 0 := by
  simp only [primalBeta₀, sub_mul, Finset.sum_sub_distrib, ite_and, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_range]
  by_cases hxy : x < a ∧ y < b
  · obtain ⟨hxa, hyb⟩ := hxy
    simp [hxa, hyb, (by omega : y < a + (b + t) - 1), (by omega : y < b + t),
      (by omega : x + y < a + (b + t) - 1), (by omega : y + t < a + (b + t) - 1),
      (by omega : y + t < b + t), (by omega : x + (y + t) < a + (b + t) - 1)]
  · rcases not_and_or.mp hxy with h | h <;> simp [h]

private theorem primal_key_full {a b c t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : a + b - 1 + b ≤ t * c) {x j y j' k : ℕ} (hj : j < c + 2) (hj' : j' ≤ c)
    (hk : k < a + b - 1) :
    ∑ ν ∈ range c, ∑ y' ∈ range (a + (b + t) - 1), primalBeta₀ (K := K) b t ν y' j y *
        (if x < a ∧ y' < b + t ∧ x + y' < a + (b + t) - 1 then
          primalGamma₁ t (a + b - 1) j' k ν (x + y') else 0) =
      if j = j' ∧ x < a ∧ y < b ∧ x + y = k then 1 else 0 := by
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hc; omega
  rw [sum_primalBeta₀_mul ha]
  by_cases hxy : x < a ∧ y < b
  · simp only [hxy, and_self, true_and, ite_true, primalGamma₁]
    rcases j with _ | j₁
    · have : j' = 0 → t * j' = 0 := fun h ↦ h ▸ mul_zero t
      simp only [hc0, show ¬(1 : ℕ) ≤ 0 by decide, and_false, ite_true, ite_false, mul_zero,
        add_zero, sub_zero]
      split_ifs <;> first | omega | ring
    · have hmul : x + (y + t) + t * j₁ = x + y + (t * j₁ + t) := by ring
      have hj'1 : j' = j₁ + 1 → t * j' = t * j₁ + t := fun h ↦ h ▸ mul_add_one t j₁
      have hc1 : j₁ + 1 = c → t * j₁ + t = t * c := fun h ↦ by rw [← h, mul_add_one]
      simp only [Nat.add_sub_cancel, Nat.le_add_left, and_true, mul_add_one, hmul]
      by_cases hj1 : j₁ < c
      · simp only [hj1, ite_true]
        split_ifs <;> first | omega | ring
      · simp only [hj1, ite_false, sub_zero]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hxy, ite_eq_right (by tauto)]

private theorem primal_key_mid_zero {a b c t : ℕ} (ha : 1 ≤ a)
    (hc : a + b - 1 + b ≤ t * c) {x j y k : ℕ} (hj : j < c + 2) (hk : k < a + b - 1) :
    ∑ ν ∈ range c, ∑ y' ∈ range (a + (b + t) - 1), primalBeta₀ (K := K) b t ν y' j y *
        (if x < a ∧ y' < b + t ∧ x + y' < a + (b + t) - 1 then
          primalGamma₀ b t (a + b - 1) k ν (x + y') else 0) = 0 := by
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hc; omega
  rw [sum_primalBeta₀_mul ha]
  by_cases hxy : x < a ∧ y < b
  · simp only [hxy, and_self, ite_true, primalGamma₀]
    rcases j with _ | j₁
    · simp only [hc0, show ¬(1 : ℕ) ≤ 0 by decide, and_false, ite_true, ite_false, mul_zero,
        add_zero, sub_zero]
      split_ifs <;> first | omega | ring
    · have hc1 : j₁ + 1 = c → t * j₁ + t = t * c := fun h ↦ by rw [← h, mul_add_one]
      simp only [Nat.add_sub_cancel, Nat.le_add_left, and_true, mul_add_one]
      split_ifs <;> first | omega | ring
  · simp [hxy]

private theorem primal_key_mid {a b c t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hc : a + b - 1 + b ≤ t * c) {x j y k : ℕ} :
    ∑ ν ∈ range c, ∑ y' ∈ range (a + (b + t) - 1), primalBeta₁ (K := K) b c t (a + b - 1) ν y' j y *
        (if x < a ∧ y' < b + t ∧ x + y' < a + (b + t) - 1 then
          primalGamma₀ b t (a + b - 1) k ν (x + y') else 0) =
      if j = c + 1 ∧ x < a ∧ k < b ∧ x + k = y then 1 else 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = a + b - 2 - x - k := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod m t
  have hml := Nat.mod_lt m ht
  have key : ∀ ν y', ((j = c + 1 ∧ b ≤ y' ∧ y' < b + t ∧ t * ν + y' + y + 1 = a + b - 1 + b) ∧
      (x < a ∧ y' < b + t ∧ x + y' < a + (b + t) - 1) ∧
        (k < b ∧ x + y' + t * ν + k + 1 = a + b - 1 + b)) ↔
      (m / t = ν ∧ b + m % t = y' ∧ (j = c + 1 ∧ x < a ∧ k < b ∧ x + k = y)) := by
    intro ν y'
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩⟩
      obtain ⟨hd, _⟩ := (Nat.div_mod_unique ht).2
        ⟨(by omega : (y' - b) + t * ν = m), (by omega : y' - b < t)⟩
      exact ⟨hd, by omega, h1, h5, h8, by omega⟩
    · rintro ⟨rfl, rfl, h1, h5, h8, h9⟩
      omega
  simp only [primalBeta₁, primalGamma₀, ite_mul, one_mul, zero_mul, ← ite_and]
  simp only [key, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  have h1 : m / t < c := Nat.div_lt_of_lt_mul (by omega)
  have h2 : b + m % t < a + (b + t) - 1 := by omega
  simp only [h1, h2, ite_true]

/-- The `ε^2`-remainder of a decoded entry in the primal packing. -/
noncomputable def primalRem (a b c t : ℕ) (x : ℕ) (y z : ℕ × ℕ) : K[X] :=
  if z.1 ≤ c then
    C (∑ ν ∈ range c, ∑ y' ∈ range (a + (b + t) - 1), primalBeta₁ b c t (a + b - 1) ν y' y.1 y.2 *
      (if x < a ∧ y' < b + t ∧ x + y' < a + (b + t) - 1 then
        primalGamma₁ t (a + b - 1) z.1 z.2 ν (x + y') else 0))
  else 0

private theorem slSum_primalTargets_apply (a b c : ℕ) (x : Fin (a + b - 1)) (j j' : Fin (c + 2))
    (y k : Fin (a + b - 1)) :
    Cslib.Tensor.slSum (primalTargetsTensor (K := K) a b c) x (j, y) (j', k) =
      if j'.val ≤ c then
        (if j.val = j'.val ∧ x.val < a ∧ y.val < b ∧ x.val + y.val = k.val then (1 : K) else 0)
      else
        (if j.val = c + 1 ∧ x.val < a ∧ k.val < b ∧ x.val + k.val = y.val then 1 else 0) := by
  simp only [Cslib.Tensor.slSum_apply, primalTargetsTensor, ite_apply, Cslib.Tensor.full_apply,
    Cslib.Tensor.mid_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- Entrywise telescoping identity for Pass's primal packing (`lem:primal`). -/
theorem primal_entry_eq {a b c t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hc : a + b - 1 + b ≤ t * c) (h : a + b - 1 ≤ a + (b + t) - 1) (x : Fin (a + b - 1))
    (j j' : Fin (c + 2)) (y k : Fin (a + b - 1)) :
    Cslib.Tensor.restrict (Cslib.Tensor.incl (Fin.castLE h))
      (Matrix.of fun p q ↦ primalBeta (K := K) b c t (a + b - 1) p.1.val p.2.val q.1.val q.2.val)
      (Matrix.of fun q p ↦ primalGamma (K := K) b c t (a + b - 1) q.1.val q.2.val p.1.val p.2.val)
      ((Cslib.Tensor.slSum fun _ : Fin c ↦
        (Cslib.Tensor.full a (b + t) : Cslib.Tensor K _ _ _)).map C) x (j, y) (j', k) =
      Polynomial.X * C (Cslib.Tensor.slSum (primalTargetsTensor a b c) x (j, y) (j', k)) +
        Polynomial.X ^ 2 * primalRem a b c t x.val (j.val, y.val) (j'.val, k.val) := by
  rw [primal_entry, slSum_primalTargets_apply]
  by_cases hj' : j'.val ≤ c
  · simp only [primalGamma, hj', ite_true, ← mul_ite_zero, mul_left_comm _ Polynomial.X,
      ← Finset.mul_sum, sum_primalBeta_mul_C, primal_key_full ha hb hc j.isLt hj' k.isLt,
      primalRem]
    ring
  · simp only [primalGamma, hj', ite_false, sum_primalBeta_mul_C,
      primal_key_mid_zero ha hc j.isLt k.isLt, primal_key_mid ha hb ht hc,
      primalRem, map_zero, zero_add, mul_zero, add_zero]

/-- **Theorem 3.1 (inline telescoping-sum proof)** (`MM-rewritten-updated.tex:970`,
`lem:primal`). -/
theorem primal_isSLDegen {a b c t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hc : a + 2 * b - 1 ≤ c * t) :
    Cslib.Tensor.IsSLDegen (Fin.castLE (by omega : a + b - 1 ≤ a + (b + t) - 1)) 1
      (Cslib.Tensor.slSum (primalTargetsTensor a b c : Fin (c + 2) → Cslib.Tensor K _ _ _))
      (Cslib.Tensor.slSum fun _ : Fin c ↦ Cslib.Tensor.full a (b + t)) := by
  refine ⟨Matrix.of fun p q ↦ primalBeta b c t (a + b - 1) p.1.val p.2.val q.1.val q.2.val,
    Matrix.of fun q p ↦ primalGamma b c t (a + b - 1) q.1.val q.2.val p.1.val p.2.val,
    fun x y z ↦ primalRem a b c t x.val (y.1.val, y.2.val) (z.1.val, z.2.val), ?_⟩
  funext x ⟨j, y⟩ ⟨j', k⟩
  rw [primal_entry_eq ha hb ht (by rw [mul_comm]; omega)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply, pow_one]

end Primal

/-! ### Section 3.3: Explicit Lagrange Interpolation Separation (`lem:sl-to-pp`) -/

section Separate

variable {K : Type*} [Field K] [CharZero K] {X Y Z X' Y' Z' : Type*}

omit [Field K] [CharZero K] in
private theorem map_dsum_sep {R R' : Type*} [Zero R] [Zero R'] {ι : Type*} [DecidableEq ι]
    (f : R → R') (hf : f 0 = 0) (G : ι → Cslib.Tensor R X Y Z) :
    (Cslib.Tensor.dsum G).map f = Cslib.Tensor.dsum fun i ↦ (G i).map f := by
  funext x y z
  simp only [Cslib.Tensor.map_apply, Cslib.Tensor.dsum_apply, apply_ite f, hf]

omit [Field K] [CharZero K] in
private theorem dsum_reindex_sep {R : Type*} [Zero R] {ι : Type*} [DecidableEq ι] (e₁ : X ≃ X')
    (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (G : ι → Cslib.Tensor R X Y Z) :
    Cslib.Tensor.dsum (fun i ↦ Cslib.Tensor.reindex e₁ e₂ e₃ (G i)) =
      Cslib.Tensor.reindex (Equiv.prodCongr (Equiv.refl ι) e₁)
        (Equiv.prodCongr (Equiv.refl ι) e₂) (Equiv.prodCongr (Equiv.refl ι) e₃)
        (Cslib.Tensor.dsum G) := rfl

omit [Field K] [CharZero K] in
private theorem dsum_add_smul_sep {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι] (a b : R)
    (G G' : ι → Cslib.Tensor R X Y Z) :
    Cslib.Tensor.dsum (fun i ↦ a • G i + b • G' i) =
      a • Cslib.Tensor.dsum G + b • Cslib.Tensor.dsum G' := by
  funext x y z
  simp only [Cslib.Tensor.dsum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [CharZero K] in
private theorem isSLDegen_expand [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X']
    {f : X → X'} {h : ℕ} {T : Cslib.Tensor K X Y Z} {S : Cslib.Tensor K X' Y' Z'}
    (hT : Cslib.Tensor.IsSLDegen f h T S) (w : ℕ) :
    ∃ (β : Matrix Y' Y K[X]) (γ : Matrix Z Z' K[X]) (E : Cslib.Tensor K[X] X Y Z),
      Cslib.Tensor.restrict (Cslib.Tensor.incl f) β γ (S.map C) =
        (Polynomial.X ^ (w * h) : K[X]) • T.map C +
          (Polynomial.X ^ (w * h + w) : K[X]) • E := by
  obtain ⟨β, γ, E, hE⟩ := hT
  let φ : K[X] →+* K[X] := (Polynomial.expand K w).toRingHom
  have hX : φ Polynomial.X = Polynomial.X ^ w := expand_X w
  have hC : ∀ a : K, φ (C a) = C a := fun a ↦ expand_C w a
  refine ⟨β.map φ, γ.map φ, E.map φ, ?_⟩
  have h1 : (Cslib.Tensor.restrict (Cslib.Tensor.incl f) β γ (S.map C)).map φ =
      Cslib.Tensor.restrict (Cslib.Tensor.incl f) (β.map φ) (γ.map φ) (S.map C) := by
    rw [Cslib.Tensor.map_restrict, Cslib.Tensor.map_incl]
    congr 1 with x y z : 3
    simp only [Cslib.Tensor.map_apply, hC]
  rw [← h1, hE, show w * h + w = w * (h + 1) by ring]
  funext x y z
  simp only [Cslib.Tensor.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
    map_pow, hX, hC, ← pow_mul]

private theorem sep_node_injective (m : ℕ) : Function.Injective fun k : Fin m ↦ (k.val : K) :=
  Nat.cast_injective.comp Fin.val_injective

omit [CharZero K] in
/-- Lagrange basis polynomial at node `k` among `0, …, m - 1` (`MM-rewritten-updated.tex:1214`). -/
noncomputable def sepLag (m : ℕ) (k : Fin m) : K[X] :=
  Lagrange.basis univ (fun t : Fin m ↦ (t.val : K)) k

theorem eq_sum_eval_sepLag_base {m : ℕ} (p : K[X]) (hp : p.natDegree < m) :
    p = ∑ k : Fin m, C (p.eval (k.val : K)) * sepLag (K := K) m k := by
  have hv : Set.InjOn (fun k : Fin m ↦ (k.val : K)) ↑(univ : Finset (Fin m)) :=
    fun i _ j _ hij ↦ sep_node_injective m hij
  have hd : p.degree < (univ : Finset (Fin m)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  simpa [Lagrange.interpolate_apply, sepLag] using Lagrange.eq_interpolate hv hd

theorem sepLag_natDegree {m : ℕ} (k : Fin m) : (sepLag (K := K) m k).natDegree = m - 1 := by
  rw [sepLag, Lagrange.natDegree_basis (Set.injOn_of_injective (sep_node_injective m))
    (mem_univ k), card_univ, Fintype.card_fin]

theorem sepLag_eval {m : ℕ} (k k' : Fin m) :
    (sepLag (K := K) m k).eval (k'.val : K) = if k = k' then 1 else 0 := by
  rw [sepLag]
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (Set.injOn_of_injective (sep_node_injective m)) (mem_univ k)
  · exact Lagrange.eval_basis_of_ne (s := univ) (v := fun t : Fin m ↦ (t.val : K)) h (mem_univ k')

private theorem eq_sum_eval_sepLag {m : ℕ} (p : K[X][X]) (hp : p.natDegree < m) :
    p = ∑ k : Fin m, C (p.eval (C (k.val : K))) * (sepLag (K := K) m k).map C := by
  refine eq_of_natDegree_lt_card_of_eval_eq p _
    (f := fun k : Fin m ↦ (C (k.val : K) : K[X]))
    (C_injective.comp (sep_node_injective (K := K) m)) ?_ ?_
  · intro k'
    simp [eval_finsetSum, sepLag_eval, apply_ite C, sum_ite_eq']
  · rw [Fintype.card_fin, max_lt_iff]
    refine ⟨hp, lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := m - 1) _ _ fun k _ ↦ ?_)
      (by omega)⟩
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (sepLag_natDegree k).le)

omit [CharZero K] in
private theorem X_dvd_eval_sub_sep (p : K[X]) (a b : K) :
    (Polynomial.X : K[X]) ∣ (p.map C).eval (C a + Polynomial.X * C b) - C (p.eval a) := by
  have h := sub_dvd_eval_sub (C a + Polynomial.X * C b) (C a) (p.map C)
  rw [add_sub_cancel_left, eval_map_apply] at h
  exact (dvd_mul_right _ _).trans h

omit [CharZero K] in
/-- Right-input interpolation polynomial `∏_{j' ≠ j} (ξ - (i + ε j')) / (j - j')`
(`MM-rewritten-updated.tex:1219`). -/
noncomputable def sepRightPoly {w : ℕ} (i j : Fin w) : K[X][X] :=
  ∏ j' ∈ univ.erase j, (Polynomial.X - C (C (i.val : K) + Polynomial.X * C (j'.val : K))) *
    C (C ((j.val : K) - (j'.val : K))⁻¹)

omit [CharZero K] in
theorem sepRightPoly_def {w : ℕ} (i j : Fin w) :
    sepRightPoly (K := K) i j =
      ∏ j' ∈ univ.erase j, (Polynomial.X - C (C (i.val : K) + Polynomial.X * C (j'.val : K))) *
        C (C ((j.val : K) - (j'.val : K))⁻¹) := by rfl

omit [CharZero K] in
theorem sepRightPoly_natDegree_le {w : ℕ} (i j : Fin w) :
    (sepRightPoly (K := K) i j).natDegree ≤ w - 1 := by
  refine (natDegree_prod_le _ _).trans
    ((sum_le_sum (g := fun _ ↦ 1) fun j' _ ↦ ?_).trans ?_)
  · exact (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _)
  · rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]

theorem sepRightPoly_eval {w : ℕ} (i j j' : Fin w) :
    (sepRightPoly (K := K) i j).eval (C (i.val : K) + Polynomial.X * C (j'.val : K)) =
      if j = j' then Polynomial.X ^ (w - 1) else 0 := by
  rw [sepRightPoly, eval_prod]
  split_ifs with hj
  · subst hj
    rw [show w - 1 = #(univ.erase j) by
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin], ← prod_const]
    refine prod_congr rfl fun j'' hj'' ↦ ?_
    have hne : (j.val : K) - (j''.val : K) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ (mem_erase.mp hj'').1 (sep_node_injective (K := K) w h).symm
    rw [eval_mul, eval_sub, eval_X, eval_C, eval_C, add_sub_add_left_eq_sub, ← mul_sub, ← C_sub,
      mul_assoc, ← C_mul, mul_inv_cancel₀ hne, C_1, mul_one]
  · exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj, mem_univ j'⟩) (by simp)

omit [CharZero K] in
/-- Left interpolation encoder for Lemma 3.4: evaluates `A(k) = ∑_i ℓ_i(k) A_i` at `k < 2 w - 1`. -/
noncomputable def sepLeftEnc [DecidableEq X] (w : ℕ) :
    Matrix (Fin (2 * w - 1) × X) (Fin w × (X × (Fin 1 × Fin 1))) K[X] :=
  Matrix.of fun kx ix ↦
    if kx.2 = ix.2.1 then C ((sepLag (K := K) w ix.1).eval (kx.1.val : K)) else 0

omit [CharZero K] in
@[simp]
theorem sepLeftEnc_apply [DecidableEq X] (w : ℕ)
    (kx : Fin (2 * w - 1) × X) (ix : Fin w × (X × (Fin 1 × Fin 1))) :
    sepLeftEnc (K := K) w kx ix =
      if kx.2 = ix.2.1 then C ((sepLag (K := K) w ix.1).eval (kx.1.val : K)) else 0 := by rfl

omit [CharZero K] in
/-- Right interpolation encoder for Lemma 3.4: evaluates `B'_i(k)` at `k < 2 w - 1`. -/
noncomputable def sepRightEnc [DecidableEq Y] (w : ℕ) :
    Matrix (Fin (2 * w - 1) × (Fin w × Y)) (Fin w × (Y × (Fin 1 × Fin w))) K[X] :=
  Matrix.of fun kiy iyj ↦
    if kiy.2.1 = iyj.1 ∧ kiy.2.2 = iyj.2.1 then
      (sepRightPoly (K := K) iyj.1 iyj.2.2.2).eval (C (kiy.1.val : K))
    else 0

omit [CharZero K] in
@[simp]
theorem sepRightEnc_apply [DecidableEq Y] (w : ℕ)
    (kiy : Fin (2 * w - 1) × (Fin w × Y)) (iyj : Fin w × (Y × (Fin 1 × Fin w))) :
    sepRightEnc (K := K) w kiy iyj =
      if kiy.2.1 = iyj.1 ∧ kiy.2.2 = iyj.2.1 then
        (sepRightPoly (K := K) iyj.1 iyj.2.2.2).eval (C (kiy.1.val : K))
      else 0 := by rfl

omit [CharZero K] in
/-- Interpolation decoder for Lemma 3.4: evaluates the interpolated output at `i + ε j`. -/
noncomputable def sepDec [DecidableEq Z] (w : ℕ) :
    Matrix (Fin w × (Z × (Fin 1 × Fin w))) (Fin (2 * w - 1) × (Fin w × Z)) K[X] :=
  Matrix.of fun izj kiz ↦
    if izj.1 = kiz.2.1 ∧ izj.2.1 = kiz.2.2 then
      ((sepLag (K := K) (2 * w - 1) kiz.1).map C).eval
        (C (izj.1.val : K) + Polynomial.X * C (izj.2.2.2.val : K))
    else 0

omit [CharZero K] in
@[simp]
theorem sepDec_apply [DecidableEq Z] (w : ℕ)
    (izj : Fin w × (Z × (Fin 1 × Fin w))) (kiz : Fin (2 * w - 1) × (Fin w × Z)) :
    sepDec (K := K) w izj kiz =
      if izj.1 = kiz.2.1 ∧ izj.2.1 = kiz.2.2 then
        ((sepLag (K := K) (2 * w - 1) kiz.1).map C).eval
          (C (izj.1.val : K) + Polynomial.X * C (izj.2.2.2.val : K))
      else 0 := by rfl

omit [CharZero K] in
private theorem restrict_sep_enc_apply [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] {w : ℕ}
    (F : Fin w → Cslib.Tensor K X Y Z) (i i' i'' : Fin w) (x : X) (a : Fin 1 × Fin 1) (y : Y)
    (b : Fin 1) (j : Fin w) (z : Z) (c : Fin 1) (j' : Fin w) :
    Cslib.Tensor.restrict (sepLeftEnc w) (sepRightEnc w) (sepDec w)
      ((Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ Cslib.Tensor.slSum F).map C)
      (i, (x, a)) (i', (y, (b, j))) (i'', (z, (c, j'))) =
      if i' = i'' then
        C (F i' x y z) * ∑ k : Fin (2 * w - 1), C ((sepLag (K := K) w i).eval (k.val : K)) *
          (sepRightPoly (K := K) i' j).eval (C (k.val : K)) *
          ((sepLag (K := K) (2 * w - 1) k).map C).eval
            (C (i'.val : K) + Polynomial.X * C (j'.val : K))
      else 0 := by
  simp only [Cslib.Tensor.restrict, Fintype.sum_prod_type, sepLeftEnc, sepRightEnc, sepDec,
    Matrix.of_apply, Cslib.Tensor.map_apply, Cslib.Tensor.dsum_apply, Cslib.Tensor.slSum_apply]
  simp only [apply_ite C, C_0, ite_and, mul_ite, ite_mul, zero_mul, mul_zero, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  by_cases hi : i' = i''
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi]

/-- Explicit entrywise interpolation identity for `sepLeftEnc`, `sepRightEnc`, `sepDec`
(`MM-rewritten-updated.tex:1214–1268`). -/
theorem sep_restrict_eq [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] {w : ℕ} (F : Fin w → Cslib.Tensor K X Y Z) :
    ∃ E : Cslib.Tensor K[X] (Fin w × (X × (Fin 1 × Fin 1)))
        (Fin w × (Y × (Fin 1 × Fin w))) (Fin w × (Z × (Fin 1 × Fin w))),
      Cslib.Tensor.restrict (sepLeftEnc (K := K) w) (sepRightEnc w) (sepDec w)
        ((Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ Cslib.Tensor.slSum F).map C) =
        (Polynomial.X ^ (w - 1) : K[X]) •
            (Cslib.Tensor.dsum fun i ↦ Cslib.Tensor.tprod (F i) (Cslib.Tensor.mm 1 1 w)).map C +
          (Polynomial.X ^ w : K[X]) • E := by
  suffices h : ∀ x₀ y₀ z₀, ∃ e : K[X],
      Cslib.Tensor.restrict (sepLeftEnc (K := K) w) (sepRightEnc w) (sepDec w)
        ((Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ Cslib.Tensor.slSum F).map C) x₀ y₀ z₀ =
        Polynomial.X ^ (w - 1) *
            C ((Cslib.Tensor.dsum fun i ↦
              Cslib.Tensor.tprod (F i) (Cslib.Tensor.mm 1 1 w)) x₀ y₀ z₀) +
          Polynomial.X ^ w * e by
    choose E hE using h
    exact ⟨E, funext fun x₀ ↦ funext fun y₀ ↦ funext fun z₀ ↦ hE x₀ y₀ z₀⟩
  rintro ⟨i, x, a⟩ ⟨i', y, b, j⟩ ⟨i'', z, c, j'⟩
  rw [restrict_sep_enc_apply]
  simp only [Cslib.Tensor.dsum_apply, Cslib.Tensor.tprod_apply, Cslib.Tensor.mm_apply,
    Fin.fin_one_eq_zero, true_and]
  by_cases hi : i' = i''
  · subst hi
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by have := i.pos; omega⟩
    simp only [Nat.add_sub_cancel, and_true, ite_true]
    set θ : K[X] := C (i'.val : K) + Polynomial.X * C (j'.val : K) with hθ
    have hp : ((sepLag (K := K) (w' + 1) i).map C * sepRightPoly (K := K) i' j).natDegree <
        2 * (w' + 1) - 1 := by
      refine lt_of_le_of_lt natDegree_mul_le ?_
      have h1 : ((sepLag (K := K) (w' + 1) i).map C).natDegree ≤ w' + 1 - 1 :=
        natDegree_map_le.trans (sepLag_natDegree i).le
      have h2 := sepRightPoly_natDegree_le (K := K) i' j
      omega
    have hsum : ∑ k : Fin (2 * (w' + 1) - 1),
        C ((sepLag (K := K) (w' + 1) i).eval (k.val : K)) *
        (sepRightPoly (K := K) i' j).eval (C (k.val : K)) *
        ((sepLag (K := K) (2 * (w' + 1) - 1) k).map C).eval θ =
        ((sepLag (K := K) (w' + 1) i).map C).eval θ * (sepRightPoly (K := K) i' j).eval θ := by
      rw [← eval_mul]
      conv_rhs => rw [eq_sum_eval_sepLag _ hp]
      rw [eval_finsetSum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [eval_mul, eval_C, eval_mul, eval_map_apply]
    obtain ⟨r, hr⟩ := X_dvd_eval_sub_sep (sepLag (K := K) (w' + 1) i) (i'.val : K) (j'.val : K)
    rw [sub_eq_iff_eq_add] at hr
    refine ⟨if j = j' then C (F i' x y z) * r else 0, ?_⟩
    rw [hsum, hθ, sepRightPoly_eval, ← hθ, hr, sepLag_eval, Nat.add_sub_cancel]
    split_ifs <;> subst_vars <;> simp only [C_0, C_1, mul_zero, mul_one, add_zero] <;> ring
  · exact ⟨0, by simp [hi]⟩

/-- **Lemma 3.4 (inline Lagrange-interpolation proof)** (`MM-rewritten-updated.tex:1183`,
`lem:sl-to-pp`). -/
theorem isSLDegen_separate [Finite X] [Finite Y] [Finite Z] [Fintype X'] [Fintype Y']
    [Fintype Z'] [DecidableEq X'] {w u h : ℕ}
    {f : X → X'} {F : Fin w → Cslib.Tensor K X Y Z} {S : Cslib.Tensor K X' Y' Z'}
    (hF : Cslib.Tensor.IsSLDegen f h (Cslib.Tensor.slSum F)
      (Cslib.Tensor.slSum fun _ : Fin u ↦ S)) :
    Cslib.Tensor.IsDegen (w * h + w - 1)
      (Cslib.Tensor.dsum fun i ↦ Cslib.Tensor.tprod (F i) (Cslib.Tensor.mm 1 1 w))
      (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦
        Cslib.Tensor.tprod S (Cslib.Tensor.mm 1 1 u)) := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  cases nonempty_fintype Z
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact ⟨0, 0, 0, 0, funext fun x ↦ x.1.elim0⟩
  obtain ⟨β₀, γ₀, E₀, h₀⟩ := isSLDegen_expand hF w
  obtain ⟨E₁, h₁⟩ := sep_restrict_eq (K := K) F
  have h₀' : Cslib.Tensor.restrict
      (Cslib.Tensor.blockDiag fun _ : Fin (2 * w - 1) ↦ (Cslib.Tensor.incl f : Matrix X' X K[X]))
      (Cslib.Tensor.blockDiag fun _ ↦ β₀) (Cslib.Tensor.blockDiag fun _ ↦ γ₀)
      ((Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦
        Cslib.Tensor.slSum fun _ : Fin u ↦ S).map C) =
      (Polynomial.X ^ (w * h) : K[X]) •
          (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ Cslib.Tensor.slSum F).map C +
        (Polynomial.X ^ (w * h + w) : K[X]) • Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ E₀ := by
    rw [map_dsum_sep C C_0, ← Cslib.Tensor.restrict_dsum, map_dsum_sep C C_0, ← dsum_add_smul_sep]
    simp only [h₀]
  have h₂ : Cslib.Tensor.restrict
      (Cslib.Tensor.blockDiag (fun _ : Fin (2 * w - 1) ↦
          (Cslib.Tensor.incl f : Matrix X' X K[X])) * sepLeftEnc w)
      (Cslib.Tensor.blockDiag (fun _ ↦ β₀) * sepRightEnc w)
      (sepDec w * Cslib.Tensor.blockDiag fun _ ↦ γ₀)
      ((Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦
        Cslib.Tensor.slSum fun _ : Fin u ↦ S).map C) =
      (Polynomial.X ^ (w * h + w - 1) : K[X]) •
          (Cslib.Tensor.dsum fun i ↦ Cslib.Tensor.tprod (F i) (Cslib.Tensor.mm 1 1 w)).map C +
        (Polynomial.X ^ (w * h + w - 1 + 1) : K[X]) •
          (E₁ + Cslib.Tensor.restrict (sepLeftEnc w) (sepRightEnc w) (sepDec w)
            (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ E₀)) := by
    rw [← Cslib.Tensor.restrict_restrict, h₀', Cslib.Tensor.restrict_add,
      Cslib.Tensor.restrict_smul, Cslib.Tensor.restrict_smul, h₁, smul_add, smul_smul, smul_smul,
      ← pow_add, ← pow_add, show w * h + (w - 1) = w * h + w - 1 by omega,
      show w * h + w - 1 + 1 = w * h + w by omega, smul_add, add_assoc]
  have h₃ : Cslib.Tensor.IsDegen (w * h + w - 1)
      (Cslib.Tensor.dsum fun i ↦ Cslib.Tensor.tprod (F i) (Cslib.Tensor.mm 1 1 w))
      (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ Cslib.Tensor.slSum fun _ : Fin u ↦ S) :=
    ⟨_, _, _, _, h₂⟩
  obtain ⟨e₁, e₂, e₃, hsl⟩ : ∃ e₁ e₂ e₃,
      Cslib.Tensor.slSum (fun _ : Fin u ↦ S) =
        Cslib.Tensor.reindex e₁ e₂ e₃ (Cslib.Tensor.tprod S (Cslib.Tensor.mm 1 1 u)) :=
    ⟨_, _, _, Cslib.Tensor.slSum_const u S⟩
  rw [hsl, dsum_reindex_sep] at h₃
  have h₄ := h₃.reindex_source (Equiv.prodCongr (Equiv.refl (Fin (2 * w - 1))) e₁).symm
    (Equiv.prodCongr (Equiv.refl (Fin (2 * w - 1))) e₂).symm
    (Equiv.prodCongr (Equiv.refl (Fin (2 * w - 1))) e₃).symm
  rwa [Cslib.Tensor.reindex_symm_reindex] at h₄

end Separate

attribute [nolint defsWithUnderscore]
  primalBeta primalBeta₀ primalBeta₁ primalGamma primalGamma₀ primalGamma₁ primalRem
  primalTargetsTensor sepDec sepLag sepLeftEnc sepRightEnc sepRightPoly

end Papers.arxiv_2610_28627
