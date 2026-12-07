module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina
Shermatova,
"Quasi-derivations of Block Lie algebras $\mathcal{B}(q)$",
arXiv:2610.12481 (v2), https://arxiv.org/abs/2610.12481.
Original paper copyright (c) 2026 the author(s), licensed under CC0 1.0
(https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
(see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_12481.BlockAlgebra

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Homogeneous Decomposition and Per-Shift Uniqueness for $\mathfrak{QDer}(\mathcal{B}(q))$

This module formalizes the general coordinate recurrence `\eqref{main}` (`QdBq.tex:215-218`),
Remark 1 on $\mathbb{Z}^2$-graded homogeneity of quasi-derivations (`QdBq.tex:220-222`), and the
three per-shift uniqueness engines (shifts `(0, 0)`, `(0, b)` with `b ≠ 0`, and `(a, b)` with
`a ≠ 0`) underlying the proofs of Theorems 7, 8, and 9 (`QdBq.tex:225-586`).

## Main declarations

* `Papers.arxiv_2610_12481.mapCoeff`, `Papers.arxiv_2610_12481.qder_coeff_constraint`
* `Papers.arxiv_2610_12481.shiftCoeff`, `Papers.arxiv_2610_12481.shiftCoeff_constraint`
* `Papers.arxiv_2610_12481.homogeneousComp`,
  `Papers.arxiv_2610_12481.isQuasiDerivationWith_homogeneousComp`
* `Papers.arxiv_2610_12481.shift_zero_zero_unique`,
  `Papers.arxiv_2610_12481.shift_zero_nonzero_unique`,
  `Papers.arxiv_2610_12481.shift_nonzero_unique`

## Source correspondence

* `QdBq.tex` (`arXiv:2610.12481v2`):
  - General constraint (`QdBq.tex:215-218`): `qder_coeff_constraint`.
  - Remark (`QdBq.tex:220-222`): `homogeneousComp`, `isQuasiDerivationWith_homogeneousComp`.
  - Per-shift elimination steps in Theorems 7, 8, 9 (`QdBq.tex:240-585`):
    `shift_zero_zero_unique`, `shift_zero_nonzero_unique`, `shift_nonzero_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12481

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Coordinate constraint `\eqref{main}` and $\mathbb{Z}^2$-graded homogeneity (Remark 1) -/

section HomogeneousConstraint

variable {R : Type*} [CommRing R] {q : R}

/-- Matrix coefficient $a^{d,k}_{m,i}$ of an endomorphism `f : Module.End R (BlockLie R q)`, equal
to the $L_{d,k}$-coordinate of $f(L_{m,i})$. -/
noncomputable def mapCoeff (f : Module.End R (BlockLie R q)) (m i d k : ℤ) : R :=
  coord (f (basisL R q m i)) d k

@[simp]
theorem mapCoeff_zero (m i d k : ℤ) :
    mapCoeff (0 : Module.End R (BlockLie R q)) m i d k = 0 := by
  unfold mapCoeff
  simp

@[simp]
theorem mapCoeff_add (f g : Module.End R (BlockLie R q)) (m i d k : ℤ) :
    mapCoeff (f + g) m i d k = mapCoeff f m i d k + mapCoeff g m i d k := by
  unfold mapCoeff
  simp

@[simp]
theorem mapCoeff_sub (f g : Module.End R (BlockLie R q)) (m i d k : ℤ) :
    mapCoeff (f - g) m i d k = mapCoeff f m i d k - mapCoeff g m i d k := by
  unfold mapCoeff
  simp

@[simp]
theorem mapCoeff_smul (r : R) (f : Module.End R (BlockLie R q)) (m i d k : ℤ) :
    mapCoeff (r • f) m i d k = r * mapCoeff f m i d k := by
  unfold mapCoeff
  simp

/-- General matrix-coefficient identity satisfied by any quasi-derivation `f` of `BlockLie R q`
with related map `f'`. -/
theorem qder_coeff_constraint {f f' : Module.End R (BlockLie R q)}
    (hf : IsQuasiDerivationWith f f') (m i n j d k : ℤ) :
    ((n : R) * (((k - j : ℤ) : R) + q) - ((d - n : ℤ) : R) * ((j : R) + q)) *
        mapCoeff f m i (d - n) (k - j) +
      (((d - m : ℤ) : R) * ((i : R) + q) - (m : R) * (((k - i : ℤ) : R) + q)) *
        mapCoeff f n j (d - m) (k - i) =
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) *
        mapCoeff f' (m + n) (i + j) d k := by
  have h := congr_arg (fun z ↦ coord z d k)
    ((isQuasiDerivationWith_iff.mp hf) (basisL R q m i) (basisL R q n j))
  rw [coord_add, coord_lie_basisL_right, coord_lie_basisL_left, lie_basisL, map_smul, coord_smul]
    at h
  exact h

/-- Shift-indexed coefficient $u_{a,b}(m, i) = a^{m+a, i+b}_{m,i}$ of `f` along degree shift
`(a, b) ∈ ℤ × ℤ`. -/
noncomputable def shiftCoeff (f : Module.End R (BlockLie R q)) (a b m i : ℤ) : R :=
  mapCoeff f m i (m + a) (i + b)

@[simp]
theorem shiftCoeff_zero (a b m i : ℤ) :
    shiftCoeff (0 : Module.End R (BlockLie R q)) a b m i = 0 := by
  unfold shiftCoeff
  simp

@[simp]
theorem shiftCoeff_add (f g : Module.End R (BlockLie R q)) (a b m i : ℤ) :
    shiftCoeff (f + g) a b m i = shiftCoeff f a b m i + shiftCoeff g a b m i := by
  unfold shiftCoeff
  simp

@[simp]
theorem shiftCoeff_sub (f g : Module.End R (BlockLie R q)) (a b m i : ℤ) :
    shiftCoeff (f - g) a b m i = shiftCoeff f a b m i - shiftCoeff g a b m i := by
  unfold shiftCoeff
  simp

@[simp]
theorem shiftCoeff_smul (r : R) (f : Module.End R (BlockLie R q)) (a b m i : ℤ) :
    shiftCoeff (r • f) a b m i = r * shiftCoeff f a b m i := by
  unfold shiftCoeff
  simp

/-- Homogeneous specialization of `qder_coeff_constraint` to degree shift `(a, b)`. -/
theorem shiftCoeff_constraint {f f' : Module.End R (BlockLie R q)}
    (hf : IsQuasiDerivationWith f f') (a b m i n j : ℤ) :
    ((n : R) * (((i + b : ℤ) : R) + q) - ((m + a : ℤ) : R) * ((j : R) + q)) *
        shiftCoeff f a b m i +
      (((n + a : ℤ) : R) * ((i : R) + q) - (m : R) * (((j + b : ℤ) : R) + q)) *
        shiftCoeff f a b n j =
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) *
        shiftCoeff f' a b (m + n) (i + j) := by
  have h := qder_coeff_constraint hf m i n j (m + n + a) (i + j + b)
  have hd1 : m + n + a - n = m + a := by omega
  have hk1 : i + j + b - j = i + b := by omega
  have hd2 : m + n + a - m = n + a := by omega
  have hk2 : i + j + b - i = j + b := by omega
  have hd3 : m + n + a = (m + n) + a := by omega
  have hk3 : i + j + b = (i + j) + b := by omega
  rw [hd1, hk1, hd2, hk2] at h
  rw [hd3, hk3] at h
  exact h

variable (R q) in
/-- Homogeneous `(a, b)`-component $f_{(a,b)}(L_{m,i}) = a^{m+a, i+b}_{m,i} L_{m+a, i+b}$ of a
linear map `f`. -/
noncomputable def homogeneousComp (f : Module.End R (BlockLie R q)) (a b : ℤ) :
    Module.End R (BlockLie R q) :=
  mkLinear R q fun m i ↦ shiftCoeff f a b m i • basisL R q (m + a) (i + b)

@[simp]
theorem homogeneousComp_basisL (f : Module.End R (BlockLie R q)) (a b m i : ℤ) :
    homogeneousComp R q f a b (basisL R q m i) =
      shiftCoeff f a b m i • basisL R q (m + a) (i + b) := by
  unfold homogeneousComp
  simp

/-- Every homogeneous component `homogeneousComp R q f a b` of a quasi-derivation `f` (with related
map `f'`) is again a quasi-derivation with related map `homogeneousComp R q f' a b`. -/
theorem isQuasiDerivationWith_homogeneousComp {f f' : Module.End R (BlockLie R q)}
    (hf : IsQuasiDerivationWith f f') (a b : ℤ) :
    IsQuasiDerivationWith (homogeneousComp R q f a b) (homogeneousComp R q f' a b) := by
  refine isQuasiDerivationWith_of_basisL _ _ fun m i n j ↦ ?_
  simp only [homogeneousComp_basisL, smul_lie, lie_smul, lie_basisL, map_smul, smul_smul]
  have hidx₁ : m + a + n = m + n + a := by omega
  have hidx₂ : i + b + j = i + j + b := by omega
  have hidx₃ : m + (n + a) = m + n + a := by omega
  have hidx₄ : i + (j + b) = i + j + b := by omega
  rw [hidx₁, hidx₂, hidx₃, hidx₄, ← add_smul]
  congr 1
  have hc := shiftCoeff_constraint hf a b m i n j
  linear_combination hc

/-- Shift coefficients of `ad (basisL ℂ q d k)`. -/
theorem shiftCoeff_ad_basisL (q : ℂ) (d k a b m i : ℤ) :
    shiftCoeff (LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q d k)) a b m i =
      if d = a ∧ k = b then
        (m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q)
      else 0 := by
  unfold shiftCoeff mapCoeff
  rw [LieAlgebra.ad_apply, lie_basisL, coord_smul, coord_basisL]
  by_cases h : d = a ∧ k = b
  · rcases h with ⟨hd, hk⟩
    subst hd; subst hk
    have hm : d + m = m + d := by omega
    have hi : k + i = i + k := by omega
    simp only [hm, hi, and_self, ↓reduceIte, mul_one]
  · have h' : ¬(d + m = m + a ∧ k + i = i + b) := by omega
    simp only [h, h', ↓reduceIte, mul_zero]

/-- Shift coefficients of `LinearMap.id`. -/
theorem shiftCoeff_id (q : ℂ) (a b m i : ℤ) :
    shiftCoeff (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) a b m i =
      if a = 0 ∧ b = 0 then 1 else 0 := by
  unfold shiftCoeff mapCoeff
  rw [LinearMap.id_apply, coord_basisL]
  by_cases h : a = 0 ∧ b = 0
  · rcases h with ⟨ha, hb⟩
    subst ha; subst hb
    simp
  · have h' : ¬(m = m + a ∧ i = i + b) := by omega
    simp only [h, h', ↓reduceIte]

/-- Shift coefficients of `mapP ℂ q k`. -/
theorem shiftCoeff_mapP (q : ℂ) (k a b m i : ℤ) :
    shiftCoeff (mapP ℂ q k) a b m i =
      if a = 0 ∧ k = b + 1 then (i : ℂ) + q else 0 := by
  unfold shiftCoeff mapCoeff
  rw [mapP_basisL, coord_smul, coord_basisL]
  by_cases h : a = 0 ∧ k = b + 1
  · rcases h with ⟨ha, hk⟩
    subst ha; subst hk
    have hi : b + 1 + i - 1 = i + b := by omega
    simp only [add_zero, hi, and_self, ↓reduceIte, mul_one]
  · have h' : ¬(m = m + a ∧ k + i - 1 = i + b) := by omega
    simp only [h, h', ↓reduceIte, mul_zero]

/-- Shift coefficients of `mapH ℂ q d k`. -/
theorem shiftCoeff_mapH (q : ℂ) (d k a b m i : ℤ) :
    shiftCoeff (mapH ℂ q d k) a b m i =
      if d = a + 1 ∧ k = b then (m : ℂ) else 0 := by
  unfold shiftCoeff mapCoeff
  rw [mapH_basisL, coord_smul, coord_basisL]
  by_cases h : d = a + 1 ∧ k = b
  · rcases h with ⟨hd, hk⟩
    subst hd; subst hk
    have hm : a + 1 + m - 1 = m + a := by omega
    have hi : k + i = i + k := by omega
    simp only [hm, hi, and_self, ↓reduceIte, mul_one]
  · have h' : ¬(d + m - 1 = m + a ∧ k + i = i + b) := by omega
    simp only [h, h', ↓reduceIte, mul_zero]

/-- Linearity of `shiftCoeff` over finite sums. -/
theorem shiftCoeff_finset_sum {ι : Type*} (q : ℂ) (s : Finset ι)
    (F : ι → Module.End ℂ (BlockLie ℂ q)) (a b m i : ℤ) :
    shiftCoeff (∑ x ∈ s, F x) a b m i = ∑ x ∈ s, shiftCoeff (F x) a b m i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s _ ih => rw [Finset.sum_cons, Finset.sum_cons, shiftCoeff_add, ih]

/-- Express `shiftCoeff f a b m i` directly as `coord (f (basisL R q m i)) (m + a) (i + b)`. -/
theorem shiftCoeff_eq_coord (f : Module.End R (BlockLie R q)) (a b m i : ℤ) :
    shiftCoeff f a b m i = coord (f (basisL R q m i)) (m + a) (i + b) := by
  rfl

/-- Nonvanishing of `shiftCoeff f a b m i` implies `(m + a, i + b)` lies in the `Finsupp` support
of `f (basisL R q m i)`. -/
theorem mem_support_of_shiftCoeff_ne_zero {f : Module.End R (BlockLie R q)} {a b m i : ℤ}
    (h : shiftCoeff f a b m i ≠ 0) :
    (m + a, i + b) ∈ (f (basisL R q m i)).toFinsupp.support := by
  rw [shiftCoeff_eq_coord, coord_def] at h
  exact Finsupp.mem_support_iff.mpr h

/-- Shift coefficients of `mapPPrime ℂ q k`. -/
theorem shiftCoeff_mapPPrime (q : ℂ) (k a b m i : ℤ) :
    shiftCoeff (mapPPrime ℂ q k) a b m i =
      if a = 0 ∧ k = b + 1 then (b : ℂ) + (i : ℂ) + 2 * q else 0 := by
  unfold shiftCoeff mapCoeff
  rw [mapPPrime_basisL, coord_smul, coord_basisL]
  by_cases h : a = 0 ∧ k = b + 1
  · rcases h with ⟨ha, hk⟩
    subst ha; subst hk
    have hi : b + 1 + i - 1 = i + b := by omega
    simp only [add_zero, hi, and_self, ↓reduceIte, mul_one]
    push_cast
    ring
  · have h' : ¬(m = m + a ∧ k + i - 1 = i + b) := by omega
    simp only [h, h', ↓reduceIte, mul_zero]

/-- Shift coefficients of `mapHPrime ℂ q d k`. -/
theorem shiftCoeff_mapHPrime (q : ℂ) (d k a b m i : ℤ) :
    shiftCoeff (mapHPrime ℂ q d k) a b m i =
      if d = a + 1 ∧ k = b then (m : ℂ) + (a : ℂ) else 0 := by
  unfold shiftCoeff mapCoeff
  rw [mapHPrime_basisL, coord_smul, coord_basisL]
  by_cases h : d = a + 1 ∧ k = b
  · rcases h with ⟨hd, hk⟩
    subst hd; subst hk
    have hm : a + 1 + m - 1 = m + a := by omega
    have hi : k + i = i + k := by omega
    simp only [hm, hi, and_self, ↓reduceIte, mul_one]
    push_cast
    ring
  · have h' : ¬(d + m - 1 = m + a ∧ k + i = i + b) := by omega
    simp only [h, h', ↓reduceIte, mul_zero]

end HomogeneousConstraint

/-! ### 2. Per-shift uniqueness lemmas across all $q \in \mathbb{C}$ -/

section PerShiftUniqueness

/-- Degree-`(0, 0)` uniqueness: for any `q : ℂ`, if `(u, v)` satisfies the `(0, 0)` shift constraint
and `u 1 0 = u 1 1 = u 2 0 = 0`, then `u m i = 0` whenever `m ≠ 0` or `(i : ℂ) + q ≠ 0`. -/
theorem shift_zero_zero_unique {q : ℂ} {u v : ℤ → ℤ → ℂ}
    (hrel : ∀ m i n j : ℤ,
      ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) * (u m i + u n j) =
        ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) * v (m + n) (i + j))
    (hu10 : u 1 0 = 0) (hu11 : u 1 1 = 0) (hu20 : u 2 0 = 0) :
    ∀ m i : ℤ, (m ≠ 0 ∨ (i : ℂ) + q ≠ 0) → u m i = 0 := by
  have hadd : ∀ {m i n j : ℤ},
      (n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q) ≠ 0 →
        v (m + n) (i + j) = u m i + u n j := by
    intro m i n j hne
    have h0 : ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) *
        (v (m + n) (i + j) - (u m i + u n j)) = 0 := by
      linear_combination -(hrel m i n j)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)
  have hv2_ne0 : ∀ {k : ℤ}, k ≠ 0 → v 2 k = u 1 k := by
    intro k hk
    have hne : ((1 : ℤ) : ℂ) * ((k : ℂ) + q) - ((1 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + q) ≠ 0 := by
      have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      intro h0
      apply hk'
      push_cast at h0
      linear_combination h0
    simpa [hu10] using hadd hne
  have hv2_ne2 : ∀ {k : ℤ}, k ≠ 2 → v 2 k = u 1 (k - 1) := by
    intro k hk
    have hne : ((1 : ℤ) : ℂ) * (((k - 1 : ℤ) : ℂ) + q) -
        ((1 : ℤ) : ℂ) * (((1 : ℤ) : ℂ) + q) ≠ 0 := by
      have hk' : (k : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk)
      intro h0
      apply hk'
      push_cast at h0
      linear_combination h0
    have hidx : k - 1 + 1 = k := by omega
    have h := hadd hne
    rw [show (1 : ℤ) + 1 = 2 from rfl, hidx, hu11, add_zero] at h
    exact h
  have hu1_step : ∀ {k : ℤ}, k ≠ 0 → k ≠ 2 → u 1 k = u 1 (k - 1) :=
    fun hk0 hk2 ↦ (hv2_ne0 hk0).symm.trans (hv2_ne2 hk2)
  have hu1_neg_const : ∀ n : ℕ, u 1 (-(n : ℤ) - 1) = u 1 (-1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hs := hu1_step (k := -(n : ℤ) - 1) (by omega) (by omega)
      have hidx : -(n : ℤ) - 1 - 1 = -(((n + 1 : ℕ) : ℤ)) - 1 := by omega
      rw [hidx] at hs
      exact hs.symm.trans ih
  have hu1_neg1 : u 1 (-1) = 0 := by
    have hne : ((1 : ℤ) : ℂ) * (((-1 : ℤ) : ℂ) + q) -
        ((1 : ℤ) : ℂ) * (((-2 : ℤ) : ℂ) + q) ≠ 0 := by
      push_cast; norm_num
    have h1 := hadd hne
    have h2 := hv2_ne0 (k := -3) (by omega)
    have c1 := hu1_neg_const 1
    have c2 := hu1_neg_const 2
    change u 1 (-2) = u 1 (-1) at c1
    change u 1 (-3) = u 1 (-1) at c2
    change v 2 (-3) = u 1 (-1) + u 1 (-2) at h1
    rw [h2, c1, c2] at h1
    linear_combination -h1
  have hu1_pos_const : ∀ n : ℕ, u 1 ((n : ℤ) + 2) = u 1 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hs := hu1_step (k := ((n + 1 : ℕ) : ℤ) + 2) (by omega) (by omega)
      have hidx : ((n + 1 : ℕ) : ℤ) + 2 - 1 = (n : ℤ) + 2 := by omega
      rw [hidx] at hs
      exact hs.trans ih
  have hu1_2 : u 1 2 = 0 := by
    have hne : ((1 : ℤ) : ℂ) * (((2 : ℤ) : ℂ) + q) -
        ((1 : ℤ) : ℂ) * (((3 : ℤ) : ℂ) + q) ≠ 0 := by
      push_cast; norm_num
    have h1 := hadd hne
    have h2 := hv2_ne0 (k := 5) (by omega)
    have c1 := hu1_pos_const 1
    have c2 := hu1_pos_const 3
    change u 1 3 = u 1 2 at c1
    change u 1 5 = u 1 2 at c2
    change v 2 5 = u 1 2 + u 1 3 at h1
    rw [h2, c1, c2] at h1
    linear_combination -h1
  have hu1 : ∀ k : ℤ, u 1 k = 0 := by
    intro k
    by_cases hk_neg : k ≤ -1
    · have hk_eq : k = -(((-1 - k).toNat : ℤ)) - 1 := by omega
      rw [hk_eq, hu1_neg_const, hu1_neg1]
    · by_cases hk0 : k = 0
      · subst hk0; exact hu10
      · by_cases hk1 : k = 1
        · subst hk1; exact hu11
        · have hk_eq : k = (((k - 2).toNat : ℤ)) + 2 := by omega
          rw [hk_eq, hu1_pos_const, hu1_2]
  have hv2 : ∀ k : ℤ, v 2 k = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; rw [hv2_ne2 (by omega), hu1]
    · rw [hv2_ne0 hk, hu1]
  have hu0 : ∀ k : ℤ, (k : ℂ) + q ≠ 0 → u 0 k = 0 := by
    intro k hkq
    have hne : ((2 : ℤ) : ℂ) * ((k : ℂ) + q) - ((0 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + q) ≠ 0 := by
      push_cast
      simp only [zero_mul, sub_zero]
      exact mul_ne_zero two_ne_zero hkq
    have h := hadd hne
    simpa [hv2 k, hu20] using h.symm
  let j₀ : ℤ := if q = 0 then 1 else 0
  have hj₀ : (j₀ : ℂ) + q ≠ 0 := by
    dsimp [j₀]
    split_ifs with hq
    · subst hq; norm_num
    · simpa using hq
  have hu0_j0 : u 0 j₀ = 0 := hu0 j₀ hj₀
  have hvm : ∀ {m : ℤ}, m ≠ 0 → ∀ I : ℤ, v m I = u m (I - j₀) := by
    intro m hm I
    have hne : ((0 : ℤ) : ℂ) * (((I - j₀ : ℤ) : ℂ) + q) -
        (m : ℂ) * ((j₀ : ℂ) + q) ≠ 0 := by
      push_cast
      rw [zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hm) hj₀
    have h := hadd hne
    have hidx : I - j₀ + j₀ = I := by omega
    simpa [hidx, hu0_j0] using h
  have hu_pos : ∀ n : ℕ, ∀ k : ℤ, u ((n : ℤ) + 1) k = 0 := by
    intro n
    induction n with
    | zero => exact hu1
    | succ n ih =>
      intro k
      set M : ℤ := (n : ℤ) + 1
      have hMn : (((n + 1 : ℕ) : ℤ)) + 1 = M + 1 := by omega
      have hM_ne : M + 1 ≠ 0 := by omega
      have hsub : k + j₀ - j₀ = k := by omega
      rw [hMn, ← hsub, ← hvm hM_ne (k + j₀)]
      set I := k + j₀
      let c0 : ℂ := ((1 : ℤ) : ℂ) * ((I : ℂ) + q) - (M : ℂ) * (((0 : ℤ) : ℂ) + q)
      let c1 : ℂ := ((1 : ℤ) : ℂ) * (((I - 1 : ℤ) : ℂ) + q) - (M : ℂ) * (((1 : ℤ) : ℂ) + q)
      have hdiff : c0 - c1 = ((M + 1 : ℤ) : ℂ) := by
        dsimp [c0, c1]; push_cast; ring
      have hor : c0 ≠ 0 ∨ c1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have h0 : ((M + 1 : ℤ) : ℂ) = 0 := by rw [← hdiff, hboth.1, hboth.2, sub_self]
        exact hM_ne (Int.cast_eq_zero.mp h0)
      rcases hor with hc0 | hc1
      · have h := hadd hc0
        simpa [ih I, hu1 0] using h
      · have h := hadd hc1
        have hidx : I - 1 + 1 = I := by omega
        simpa [hidx, ih (I - 1), hu1 1] using h
  intro m i hmi
  by_cases hm_pos : 1 ≤ m
  · have hm_eq : m = (((m - 1).toNat : ℤ)) + 1 := by omega
    rw [hm_eq]
    exact hu_pos _ i
  · by_cases hm0 : m = 0
    · subst hm0
      exact hu0 i (hmi.resolve_left (by decide))
    · let N : ℤ := ((-m).toNat : ℤ) + 1
      have hN_eq : m + N = 1 := by omega
      have huN : ∀ j : ℤ, u N j = 0 := hu_pos (-m).toNat
      have hv1 : ∀ I : ℤ, v 1 I = 0 := fun I ↦ by rw [hvm one_ne_zero I, hu1]
      let c0 : ℂ := (N : ℂ) * ((i : ℂ) + q) - (m : ℂ) * (((0 : ℤ) : ℂ) + q)
      let c1 : ℂ := (N : ℂ) * ((i : ℂ) + q) - (m : ℂ) * (((1 : ℤ) : ℂ) + q)
      have hdiff : c0 - c1 = (m : ℂ) := by dsimp [c0, c1]; push_cast; ring
      have hor : c0 ≠ 0 ∨ c1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have h0 : (m : ℂ) = 0 := by rw [← hdiff, hboth.1, hboth.2, sub_self]
        exact hm0 (Int.cast_eq_zero.mp h0)
      rcases hor with hc0 | hc1
      · have h := hadd hc0
        rw [hN_eq, hv1, huN 0, add_zero] at h
        exact h.symm
      · have h := hadd hc1
        rw [hN_eq, hv1, huN 1, add_zero] at h
        exact h.symm

/-- Universal $m = n = 1$ recurrence lemma for Case 2 (`a = 0, b ≠ 0`): if
`(i - j + b) f i + (i - j - b) f j = (i - j) g (i + j)` for all `i, j : ℤ` and `f 0 = f 1 = 0`,
then `f = 0` and `g = 0`. -/
private theorem m1_recurrence_unique {b : ℤ} {f g : ℤ → ℂ}
    (hrec : ∀ i j : ℤ,
      (((i - j + b : ℤ) : ℂ)) * f i + (((i - j - b : ℤ) : ℂ)) * f j =
        (((i - j : ℤ) : ℂ)) * g (i + j))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    (∀ i : ℤ, f i = 0) ∧ (∀ s : ℤ, g s = 0) := by
  have hj0 : ∀ i : ℤ, ((i : ℂ) + (b : ℂ)) * f i = (i : ℂ) * g i := by
    intro i
    have h := hrec i 0
    rw [hf0, mul_zero, add_zero, add_zero, sub_zero] at h
    push_cast at h
    exact h
  have hj1 : ∀ i : ℤ, ((i : ℂ) - 1 + (b : ℂ)) * f i = ((i : ℂ) - 1) * g (i + 1) := by
    intro i
    have h := hrec i 1
    rw [hf1, mul_zero, add_zero] at h
    push_cast at h
    exact h
  have hg1 : g 1 = 0 := by
    have h := hj0 1
    rw [hf1, mul_zero] at h
    simpa using h.symm
  have hg0_2 : 2 * g 0 = (2 - (b : ℂ)) * f (-1) := by
    have h := hj1 (-1)
    have hidx : (-1 : ℤ) + 1 = 0 := by omega
    rw [hidx] at h
    push_cast at h
    linear_combination h
  have hg3 : g 3 = (1 + (b : ℂ)) * f 2 := by
    have h := hj1 2
    have hidx : (2 : ℤ) + 1 = 3 := by omega
    rw [hidx] at h
    push_cast at h
    linear_combination -h
  have hg2_2 : 2 * g 2 = (2 + (b : ℂ)) * f 2 := by
    have h := hj0 2
    push_cast at h
    linear_combination -h
  have heq1 : (3 + (b : ℂ)) * f 2 + (3 - (b : ℂ)) * f (-1) = 0 := by
    have h := hrec 2 (-1)
    have hidx : (2 : ℤ) + (-1) = 1 := by omega
    rw [hidx, hg1, mul_zero] at h
    push_cast at h
    linear_combination h
  have heq3 : (4 + (b : ℂ)) * f 3 + (4 - (b : ℂ)) * f (-1) = 2 * (2 + (b : ℂ)) * f 2 := by
    have h := hrec 3 (-1)
    have hidx : (3 : ℤ) + (-1) = 2 := by omega
    rw [hidx] at h
    push_cast at h
    linear_combination h + 2 * hg2_2
  have heq4 : (3 + (b : ℂ)) * f 3 = 3 * (1 + (b : ℂ)) * f 2 := by
    have h := hj0 3
    push_cast at h
    linear_combination h + 3 * hg3
  have hf2 : f 2 = 0 := by
    have h36 : (36 : ℂ) * f 2 = 0 := by
      linear_combination (4 - (b : ℂ)) * (3 + (b : ℂ)) * heq1 -
        (3 - (b : ℂ)) * (3 + (b : ℂ)) * heq3 + (3 - (b : ℂ)) * (4 + (b : ℂ)) * heq4
    exact (mul_eq_zero.mp h36).resolve_left (by norm_num)
  have hf_neg1 : f (-1) = 0 := by
    rw [hf2, mul_zero, zero_add] at heq1
    rw [hf2, mul_zero] at heq3 heq4
    by_cases hb3 : b = 3
    · subst hb3
      have hf3_0 : f 3 = 0 := by
        have : (6 : ℂ) * f 3 = 0 := by push_cast at heq4; linear_combination heq4
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rw [hf3_0, mul_zero, zero_add] at heq3
      push_cast at heq3
      linear_combination heq3
    · have hne : (3 : ℂ) - (b : ℂ) ≠ 0 := by
        intro h0
        apply hb3
        exact Int.cast_injective (by linear_combination -h0)
      exact (mul_eq_zero.mp heq1).resolve_left hne
  have hf3 : f 3 = 0 := by
    simp only [hf2, hf_neg1, mul_zero, add_zero] at heq3 heq4
    linear_combination heq3 - heq4
  have hg0 : g 0 = 0 := by
    rw [hf_neg1, mul_zero] at hg0_2
    exact (mul_eq_zero.mp hg0_2).resolve_left two_ne_zero
  have hf_nat : ∀ n : ℕ, f (n : ℤ) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | _ | m
      · exact hf0
      · exact hf1
      · exact hf2
      · exact hf3
      · set k : ℕ := m + 3
        have hfk : f (k : ℤ) = 0 := ih k (by omega)
        have hgk1 : g ((k : ℤ) + 1) = 0 := by
          have h := hj1 (k : ℤ)
          rw [hfk, mul_zero] at h
          have hne : ((k : ℤ) : ℂ) - 1 ≠ 0 := by
            have : (k : ℤ) - 1 ≠ 0 := by omega
            exact_mod_cast this
          exact (mul_eq_zero.mp h.symm).resolve_left hne
        have hgk2 : g ((k : ℤ) + 2) = 0 := by
          have h := hrec (k : ℤ) 2
          rw [hfk, hf2, mul_zero, mul_zero, add_zero] at h
          have hne : (((k : ℤ) - 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          exact (mul_eq_zero.mp h.symm).resolve_left hne
        have e1 := hj0 ((k : ℤ) + 1)
        have e2 := hj1 ((k : ℤ) + 1)
        have hidx : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by omega
        rw [hgk1, mul_zero] at e1
        rw [hidx, hgk2, mul_zero] at e2
        have hfk1 : f ((k : ℤ) + 1) = 0 := by linear_combination e1 - e2
        have hm4 : (((m + 4 : ℕ) : ℤ)) = (k : ℤ) + 1 := by omega
        rw [hm4, hfk1]
  have hf_all : ∀ i : ℤ, f i = 0 := by
    intro i
    by_cases hi : 0 ≤ i
    · have hi_eq : i = ((i.toNat : ℤ)) := by omega
      rw [hi_eq]
      exact hf_nat i.toNat
    · have h1 := hrec i (-i)
      have h2 := hrec i (1 - i)
      have h_ni : f (-i) = 0 := by
        have : -i = (((-i).toNat : ℤ)) := by omega
        rw [this]; exact hf_nat _
      have h_1ni : f (1 - i) = 0 := by
        have : 1 - i = (((1 - i).toNat : ℤ)) := by omega
        rw [this]; exact hf_nat _
      have hs0 : i + -i = 0 := by omega
      have hs1 : i + (1 - i) = 1 := by omega
      rw [h_ni, hs0, hg0, mul_zero, mul_zero, add_zero] at h1
      rw [h_1ni, hs1, hg1, mul_zero, mul_zero, add_zero] at h2
      push_cast at h1 h2
      linear_combination h1 - h2
  refine ⟨hf_all, fun s ↦ ?_⟩
  by_cases hs0 : s = 0
  · subst hs0; exact hg0
  · have h := hj0 s
    rw [hf_all s, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Int.cast_ne_zero.mpr hs0)

/-- Degree-`(0, b)` uniqueness (`b ≠ 0`): for any `q : ℂ`, if `(u, v)` satisfies the `(0, b)` shift
constraint and `u 1 0 = u 1 1 = 0`, then `u m i = 0` whenever `m ≠ 0` or
`((i + b : ℤ) : ℂ) + q ≠ 0`. -/
theorem shift_zero_nonzero_unique {q : ℂ} {b : ℤ} (hb : b ≠ 0) {u v : ℤ → ℤ → ℂ}
    (hrel : ∀ m i n j : ℤ,
      ((n : ℂ) * (((i + b : ℤ) : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) * u m i +
        ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * (((j + b : ℤ) : ℂ) + q)) * u n j =
        ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) * v (m + n) (i + j))
    (hu10 : u 1 0 = 0) (hu11 : u 1 1 = 0) :
    ∀ m i : ℤ, (m ≠ 0 ∨ ((i + b : ℤ) : ℂ) + q ≠ 0) → u m i = 0 := by
  have hm1 : (∀ i : ℤ, u 1 i = 0) ∧ (∀ s : ℤ, v 2 s = 0) := by
    refine m1_recurrence_unique (b := b) (fun i j ↦ ?_) hu10 hu11
    have h := hrel 1 i 1 j
    have h1 : ((1 : ℤ) : ℂ) * (((i + b : ℤ) : ℂ) + q) - ((1 : ℤ) : ℂ) * ((j : ℂ) + q) =
        (((i - j + b : ℤ) : ℂ)) := by push_cast; ring
    have h2 : ((1 : ℤ) : ℂ) * ((i : ℂ) + q) - ((1 : ℤ) : ℂ) * (((j + b : ℤ) : ℂ) + q) =
        (((i - j - b : ℤ) : ℂ)) := by push_cast; ring
    have h3 : ((1 : ℤ) : ℂ) * ((i : ℂ) + q) - ((1 : ℤ) : ℂ) * ((j : ℂ) + q) =
        (((i - j : ℤ) : ℂ)) := by push_cast; ring
    rw [h1, h2, h3] at h
    exact h
  rcases hm1 with ⟨hu1, hv2⟩
  have h02 : ∀ i j : ℤ, (((i + b : ℤ) : ℂ) + q) * u 0 i + ((i : ℂ) + q) * u 2 j = 0 := by
    intro i j
    have h := hrel 0 i 2 j
    rw [show (0 : ℤ) + 2 = 2 from rfl, hv2 (i + j), mul_zero] at h
    push_cast at h ⊢
    linear_combination h / 2
  let i₀ : ℤ := if q = 0 then 1 else 0
  have hi₀ : (i₀ : ℂ) + q ≠ 0 := by
    dsimp [i₀]; split_ifs with hq
    · subst hq; norm_num
    · simpa using hq
  have hu2_const : ∀ j : ℤ, u 2 j = u 2 0 := by
    intro j
    have e1 := h02 i₀ j
    have e2 := h02 i₀ 0
    have hdiff : ((i₀ : ℂ) + q) * (u 2 j - u 2 0) = 0 := by linear_combination e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hi₀)
  have hu2_0 : u 2 0 = 0 := by
    have e1 := hrel 2 1 1 0
    have e2 := hrel 2 0 1 1
    rw [hu1 0, mul_zero, add_zero, hu2_const 1,
      show (2 : ℤ) + 1 = 3 from rfl, show (1 : ℤ) + 0 = 1 from rfl] at e1
    rw [hu1 1, mul_zero, add_zero,
      show (2 : ℤ) + 1 = 3 from rfl, show (0 : ℤ) + 1 = 1 from rfl] at e2
    have h3b : (-3 : ℂ) * (b : ℂ) * u 2 0 = 0 := by
      push_cast at e1 e2 ⊢
      linear_combination (-2 - q) * e1 - (1 - q) * e2
    have hne : (-3 : ℂ) * (b : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hb)
    exact (mul_eq_zero.mp h3b).resolve_left hne
  have hu2 : ∀ j : ℤ, u 2 j = 0 := fun j ↦ (hu2_const j).trans hu2_0
  have hu0 : ∀ i : ℤ, ((i + b : ℤ) : ℂ) + q ≠ 0 → u 0 i = 0 := by
    intro i hib
    have h := h02 i 0
    rw [hu2 0, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hib
  have hex_j0 : ∃ j₀ : ℤ, (j₀ : ℂ) + q ≠ 0 ∧ ((j₀ + b : ℤ) : ℂ) + q ≠ 0 := by
    by_contra hall
    push Not at hall
    have c0 := hall 0
    have c1 := hall 1
    have c2 := hall 2
    rcases Classical.em (((0 : ℤ) : ℂ) + q = 0) with h0 | h0
    · have hq0 : q = 0 := by push_cast at h0; linear_combination h0
      subst hq0
      rcases Classical.em (b = -1) with hb1 | hb1
      · subst hb1
        have h2 := c2 (by norm_num)
        norm_num at h2
      · have h1 := c1 (by norm_num)
        apply hb1
        exact Int.cast_injective (by push_cast at h1 ⊢; linear_combination h1)
    · have hb0 := c0 h0
      rcases Classical.em (((1 : ℤ) : ℂ) + q = 0) with h1 | h1
      · have h2_ne : ((2 : ℤ) : ℂ) + q ≠ 0 := by
          intro h20
          have : (1 : ℂ) = 0 := by push_cast at h1 h20; linear_combination h20 - h1
          exact one_ne_zero this
        have h2 := c2 h2_ne
        have : (2 : ℂ) = 0 := by push_cast at hb0 h2; linear_combination h2 - hb0
        exact two_ne_zero this
      · have hb1 := c1 h1
        have : (1 : ℂ) = 0 := by push_cast at hb0 hb1; linear_combination hb1 - hb0
        exact one_ne_zero this
  rcases hex_j0 with ⟨j₀, hj₀_q, hj₀_bq⟩
  have hu0_j0 : u 0 j₀ = 0 := hu0 j₀ hj₀_bq
  have hvm : ∀ {m : ℤ}, m ≠ 0 → ∀ I : ℤ, v m I = u m (I - j₀) := by
    intro m hm I
    have h := hrel m (I - j₀) 0 j₀
    have hidx : I - j₀ + j₀ = I := by omega
    rw [m.add_zero, hidx, hu0_j0, mul_zero, add_zero] at h
    have hdiff : (m : ℂ) * ((j₀ : ℂ) + q) * (v m I - u m (I - j₀)) = 0 := by
      push_cast at h ⊢
      linear_combination h
    have hne : (m : ℂ) * ((j₀ : ℂ) + q) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) hj₀_q
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
  have hu_pos : ∀ n : ℕ, ∀ k : ℤ, u ((n : ℤ) + 1) k = 0 := by
    intro n
    induction n with
    | zero => exact hu1
    | succ n ih =>
      intro k
      set M : ℤ := (n : ℤ) + 1
      have hMn : (((n + 1 : ℕ) : ℤ)) + 1 = M + 1 := by omega
      have hM_ne : M + 1 ≠ 0 := by omega
      have hsub : k + j₀ - j₀ = k := by omega
      rw [hMn, ← hsub, ← hvm hM_ne (k + j₀)]
      set I := k + j₀
      let c0 : ℂ := ((1 : ℤ) : ℂ) * ((I : ℂ) + q) - (M : ℂ) * (((0 : ℤ) : ℂ) + q)
      let c1 : ℂ := ((1 : ℤ) : ℂ) * (((I - 1 : ℤ) : ℂ) + q) - (M : ℂ) * (((1 : ℤ) : ℂ) + q)
      have hdiff : c0 - c1 = ((M + 1 : ℤ) : ℂ) := by dsimp [c0, c1]; push_cast; ring
      have hor : c0 ≠ 0 ∨ c1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have h0 : ((M + 1 : ℤ) : ℂ) = 0 := by rw [← hdiff, hboth.1, hboth.2, sub_self]
        exact hM_ne (Int.cast_eq_zero.mp h0)
      rcases hor with hc0 | hc1
      · have h := hrel M I 1 0
        rw [ih I, hu1 0, mul_zero, mul_zero, add_zero, I.add_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hc0
      · have h := hrel M (I - 1) 1 1
        have hidx : I - 1 + 1 = I := by omega
        rw [ih (I - 1), hu1 1, mul_zero, mul_zero, add_zero, hidx] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hc1
  intro m i hmi
  by_cases hm_pos : 1 ≤ m
  · have hm_eq : m = (((m - 1).toNat : ℤ)) + 1 := by omega
    rw [hm_eq]; exact hu_pos _ i
  · by_cases hm0 : m = 0
    · subst hm0
      exact hu0 i (hmi.resolve_left (by decide))
    · let N : ℤ := ((-m).toNat : ℤ) + 1
      have hN_eq : m + N = 1 := by omega
      have huN : ∀ j : ℤ, u N j = 0 := hu_pos (-m).toNat
      have hv1 : ∀ I : ℤ, v 1 I = 0 := fun I ↦ by rw [hvm one_ne_zero I, hu1]
      let c0 : ℂ := (N : ℂ) * (((i + b : ℤ) : ℂ) + q) - (m : ℂ) * (((0 : ℤ) : ℂ) + q)
      let c1 : ℂ := (N : ℂ) * (((i + b : ℤ) : ℂ) + q) - (m : ℂ) * (((1 : ℤ) : ℂ) + q)
      have hdiff : c0 - c1 = (m : ℂ) := by dsimp [c0, c1]; push_cast; ring
      have hor : c0 ≠ 0 ∨ c1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have h0 : (m : ℂ) = 0 := by rw [← hdiff, hboth.1, hboth.2, sub_self]
        exact hm0 (Int.cast_eq_zero.mp h0)
      rcases hor with hc0 | hc1
      · have h := hrel m i N 0
        rw [huN 0, mul_zero, add_zero, hN_eq, hv1, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hc0
      · have h := hrel m i N 1
        rw [huN 1, mul_zero, add_zero, hN_eq, hv1, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hc1

/-- Degree-`(a, b)` uniqueness (`a ≠ 0`): for any `q : ℂ`, given `j₀, m₁ : ℤ` with
`(j₀ : ℂ) + q ≠ 0`, `((j₀ + 1 : ℤ) : ℂ) + q ≠ 0`, `m₁ ≠ 0`, and `m₁ + a ≠ 0`, if `(u, v)` satisfies
the `(a, b)` shift constraint and `u 0 j₀ = u m₁ 0 = 0`, then `u m i = 0` whenever `m + a ≠ 0` or
`((i + b : ℤ) : ℂ) + q ≠ 0`. -/
theorem shift_nonzero_unique {q : ℂ} {a b : ℤ} (ha : a ≠ 0) {u v : ℤ → ℤ → ℂ}
    (hrel : ∀ m i n j : ℤ,
      ((n : ℂ) * (((i + b : ℤ) : ℂ) + q) - ((m + a : ℤ) : ℂ) * ((j : ℂ) + q)) * u m i +
        (((n + a : ℤ) : ℂ) * ((i : ℂ) + q) - (m : ℂ) * (((j + b : ℤ) : ℂ) + q)) * u n j =
        ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) * v (m + n) (i + j))
    {j₀ m₁ : ℤ} (hj₀_0 : (j₀ : ℂ) + q ≠ 0) (hj₀_1 : (((j₀ + 1 : ℤ) : ℂ)) + q ≠ 0)
    (hm₁_ne0 : m₁ ≠ 0) (hm₁_nea : m₁ + a ≠ 0)
    (hu0_j0 : u 0 j₀ = 0) (hum1 : u m₁ 0 = 0) :
    ∀ m i : ℤ, (m + a ≠ 0 ∨ ((i + b : ℤ) : ℂ) + q ≠ 0) → u m i = 0 := by
  have ha' : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hu0 : ∀ i : ℤ, u 0 i = 0 := by
    intro i
    have h := hrel 0 i 0 j₀
    rw [hu0_j0, mul_zero, add_zero] at h
    have hprod : (a : ℂ) * ((j₀ : ℂ) + q) * u 0 i = 0 := by
      push_cast at h ⊢
      linear_combination -h
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero ha' hj₀_0)
  have hn0 : ∀ (m i j : ℤ), (j : ℂ) + q ≠ 0 →
      (((m + a : ℤ) : ℂ)) * u m i = (m : ℂ) * v m (i + j) := by
    intro m i j hjq
    have h := hrel m i 0 j
    rw [hu0 j, mul_zero, add_zero, m.add_zero] at h
    have hdiff : ((j : ℂ) + q) * ((((m + a : ℤ) : ℂ)) * u m i - (m : ℂ) * v m (i + j)) = 0 := by
      push_cast at h ⊢
      linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hjq)
  have hva_zero : ∀ I : ℤ, v (-a) I = 0 := by
    intro I
    have h := hn0 (-a) (I - j₀) j₀ hj₀_0
    have hidx1 : -a + a = 0 := by omega
    have hidx2 : I - j₀ + j₀ = I := by omega
    rw [hidx1, Int.cast_zero, zero_mul, hidx2] at h
    have hna : ((-a : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h.symm).resolve_left hna
  have hu_step : ∀ {m : ℤ}, m + a ≠ 0 → ∀ i : ℤ, u m (i + 1) = u m i := by
    intro m hma i
    have e1 := hn0 m (i + 1) j₀ hj₀_0
    have e2 := hn0 m i (j₀ + 1) hj₀_1
    have hidx : i + 1 + j₀ = i + (j₀ + 1) := by omega
    rw [hidx] at e1
    have hdiff : (((m + a : ℤ) : ℂ)) * (u m (i + 1) - u m i) = 0 := by
      linear_combination e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr hma))
  have hu_const : ∀ {m : ℤ}, m + a ≠ 0 → ∀ i : ℤ, u m i = u m 0 := by
    intro m hma i
    by_cases hi : 0 ≤ i
    · have hnat : ∀ n : ℕ, u m (n : ℤ) = u m 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          have hs := hu_step hma (n : ℤ)
          simpa [Nat.cast_succ] using hs.trans ih
      have hi_eq : i = ((i.toNat : ℤ)) := by omega
      rw [hi_eq]; exact hnat i.toNat
    · have hnat : ∀ n : ℕ, u m (-(n : ℤ)) = u m 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          have hs := hu_step hma (-(((n + 1 : ℕ) : ℤ)))
          have hidx : -(((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) := by omega
          rw [hidx] at hs
          exact hs.symm.trans ih
      have hi_eq : i = -(((-i).toNat : ℤ)) := by omega
      rw [hi_eq]; exact hnat (-i).toNat
  let w : ℤ → ℂ := fun m ↦ if m + a = 0 then 0 else u m 0
  have hw_v : ∀ M I : ℤ, (M : ℂ) * v M I = (((M + a : ℤ) : ℂ)) * w M := by
    intro M I
    by_cases hMa : M + a = 0
    · have hM : M = -a := by omega
      subst hM
      simp [w, hMa, hva_zero I]
    · by_cases hM0 : M = 0
      · subst hM0
        simp [w, hu0 0]
      · have h := hn0 M (I - j₀) j₀ hj₀_0
        have hidx : I - j₀ + j₀ = I := by omega
        rw [hidx, hu_const hMa (I - j₀)] at h
        dsimp [w]
        simp only [hMa, ↓reduceIte]
        exact h.symm
  -- Core elimination: if n ≠ 0, n + a ≠ 0, u n ≡ 0, and m + a ≠ 0, m + n ≠ 0, then w m = 0
  have hw_kill : ∀ {m n : ℤ}, m + a ≠ 0 → n ≠ 0 → n + a ≠ 0 → m + n ≠ 0 →
      (∀ j : ℤ, u n j = 0) → w m = 0 := by
    intro m n hma hn0' hna hmn hun
    have h_ij : ∀ i j : ℤ,
        (((m + n : ℤ) : ℂ)) *
          ((n : ℂ) * (((i + b : ℤ) : ℂ) + q) - (((m + a : ℤ) : ℂ)) * ((j : ℂ) + q)) * w m =
          ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) *
            (((m + n + a : ℤ) : ℂ)) * w (m + n) := by
      intro i j
      have e := hrel m i n j
      rw [hun j, mul_zero, add_zero, hu_const hma i] at e
      have hv_eq := hw_v (m + n) (i + j)
      have hw_m : u m 0 = w m := by dsimp [w]; simp only [hma, ↓reduceIte]
      rw [hw_m] at e
      have hidx : m + n + a = (m + n) + a := by omega
      rw [hidx]
      linear_combination (((m + n : ℤ) : ℂ)) * e +
        ((n : ℂ) * ((i : ℂ) + q) - (m : ℂ) * ((j : ℂ) + q)) * hv_eq
    have e00 := h_ij 0 0
    have e10 := h_ij 1 0
    have e01 := h_ij 0 1
    have hprod : (a : ℂ) * (n : ℂ) * (((m + n : ℤ) : ℂ)) * w m = 0 := by
      push_cast at e00 e10 e01 ⊢
      linear_combination -(m : ℂ) * (e10 - e00) + (n : ℂ) * (e00 - e01)
    have hne : (a : ℂ) * (n : ℂ) * (((m + n : ℤ) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero ha' (Int.cast_ne_zero.mpr hn0')) (Int.cast_ne_zero.mpr hmn)
    exact (mul_eq_zero.mp hprod).resolve_left hne
  have hum1_all : ∀ j : ℤ, u m₁ j = 0 := fun j ↦ (hu_const hm₁_nea j).trans hum1
  have hw_almost : ∀ {m : ℤ}, m + a ≠ 0 → m + m₁ ≠ 0 → w m = 0 :=
    fun hma hmm1 ↦ hw_kill hma hm₁_ne0 hm₁_nea hmm1 hum1_all
  let m₂ : ℤ := (a.natAbs : ℤ) + (m₁.natAbs : ℤ) + 1
  have hm₂_ne0 : m₂ ≠ 0 := by omega
  have hm₂_nea : m₂ + a ≠ 0 := by omega
  have hm₂_m1_add : m₂ + m₁ ≠ 0 := by omega
  have hm₂_m1_sub : -m₁ + m₂ ≠ 0 := by omega
  have hw_m2 : w m₂ = 0 := hw_almost hm₂_nea hm₂_m1_add
  have hum2_all : ∀ j : ℤ, u m₂ j = 0 := by
    intro j
    rw [hu_const hm₂_nea j]
    dsimp [w] at hw_m2
    simpa only [hm₂_nea, ↓reduceIte] using hw_m2
  have hw_all : ∀ m : ℤ, w m = 0 := by
    intro m
    by_cases hma : m + a = 0
    · simp [w, hma]
    · by_cases hmm1 : m + m₁ = 0
      · have hm_eq : m = -m₁ := by omega
        subst hm_eq
        exact hw_kill hma hm₂_ne0 hm₂_nea hm₂_m1_sub hum2_all
      · exact hw_almost hma hmm1
  have hu_off : ∀ {m : ℤ}, m + a ≠ 0 → ∀ i : ℤ, u m i = 0 := by
    intro m hma i
    rw [hu_const hma i]
    have hwm := hw_all m
    dsimp [w] at hwm
    simpa only [hma, ↓reduceIte] using hwm
  have hv_nonzero : ∀ {M : ℤ}, M ≠ 0 → ∀ I : ℤ, v M I = 0 := by
    intro M hM I
    have h := hw_v M I
    rw [hw_all M, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hM)
  intro m i hmi
  by_cases hma : m + a = 0
  · have hib : ((i + b : ℤ) : ℂ) + q ≠ 0 := hmi.resolve_left (not_not.mpr hma)
    have hm_eq : m = -a := by omega
    subst hm_eq
    let n₃ : ℤ := (a.natAbs : ℤ) + 1
    have hn₃_ne0 : n₃ ≠ 0 := by omega
    have hn₃_nea : n₃ + a ≠ 0 := by omega
    have h_add_ne0 : -a + n₃ ≠ 0 := by omega
    have h := hrel (-a) i n₃ 0
    have hza : -a + a = 0 := by omega
    rw [hza, Int.cast_zero, zero_mul, sub_zero, hu_off hn₃_nea 0, mul_zero, add_zero,
      hv_nonzero h_add_ne0 (i + 0), mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (Int.cast_ne_zero.mpr hn₃_ne0) hib)
  · exact hu_off hma i

end PerShiftUniqueness

end Papers.arxiv_2610_12481
