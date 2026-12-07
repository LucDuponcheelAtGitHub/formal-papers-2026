module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Roxana Smarandache, David G.
   M. Mitchell, "Quantum LDPC Codes from Polynomial Minors", arXiv:2610.19459 (v1),
   https://arxiv.org/abs/2610.19459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19459.CSSMinors
public import Papers.arxiv_2610_19459.ResidueAndMultiplier

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# General and Shifted `2 × 3` Polynomial Minor Constructions, Matrix Weights, and Dimension

This module formalizes Section III (Introduction, Section III-A, and Section III-B) of Nourozi,
Smarandache, and Mitchell, *Quantum LDPC Codes from Polynomial Minors* (`arXiv:2610.19459v1`):

1. General `2 × 3` polynomial parity-check matrix `twoByThreeCheckX` and its `1 × 3` minor matrix
   `twoByThreeCheckZ`, proving CSS orthogonality for arbitrary entries in `R_N` and for
   codewords of a cyclic
   code `\langle g(x) \rangle` with `g \mid x^N + 1`.
2. Specialized shifted `2 × 3` polynomial parity-check matrices `shiftedTwoByThreeCheckX` and
   `shiftedTwoByThreeCheckZ` obtained by setting
   `d = x^t c`, `e = a`, `f = b`, together with their `t ≤ N`, `t = 0`, and `t = N - 1` forms and
   CSS orthogonality.
3. Exact Hamming row and column weights of the binary circulant expansions of the shifted
   `2 × 3` matrices and the upper bound `\sum_{i=1}^3 \mathrm{wt}(\Delta_i) \le w_a + w_b + w_c +
   w_a w_b + w_a w_c + w_b w_c` (Section III-A).
4. Exact CSS code dimension `K = \deg g + \deg h + \deg g_1` and its odd-`N` simplification `K =
\deg g + 2 \deg g_1 = 3 \deg g + 2 \deg f`
   (Eq. (13), Section III-B).

## Main declarations

* `Papers.arxiv_2610_19459.twoByThreeCheckX`, `Papers.arxiv_2610_19459.twoByThreeCheckZ`, &
  `Papers.arxiv_2610_19459.twoByThreeCheck_orthogonal`: general `2 × 3` polynomial minor
  construction and CSS orthogonality.
* `Papers.arxiv_2610_19459.shiftedTwoByThreeCheckX`,
  `Papers.arxiv_2610_19459.shiftedTwoByThreeCheckZ`, &
  `Papers.arxiv_2610_19459.shiftedTwoByThreeCheck_orthogonal`: specialized shifted `2 × 3`
  construction and CSS orthogonality.
* `Papers.arxiv_2610_19459.hammingNorm_polyTranspose`,
  `Papers.arxiv_2610_19459.shiftedTwoByThreeCheckX_row_weight`,
  `Papers.arxiv_2610_19459.shiftedTwoByThreeCheckX_col_weight`,
  `Papers.arxiv_2610_19459.shiftedTwoByThreeCheckZ_col_weight`, &
  `Papers.arxiv_2610_19459.shiftedTwoByThreeCheckZ_row_weight_and_bound`: Section III-A matrix
  weights and minor weight bound.
* `Papers.arxiv_2610_19459.shiftMinors_common_factor`,
  `Papers.arxiv_2610_19459.shiftedTwoByThree_dimension`, &
  `Papers.arxiv_2610_19459.shiftedTwoByThree_dimension_of_odd`: Section III-B common factor and
  CSS code dimension formulas.

## Source correspondence

* `Minors-Code-latest.tex` (`arXiv:2610.19459v1`), Section III:
  Eq. (9),
  Section III-A, Section III-B,
  Eq. (1).

## Formalization Notes

None.
-/

public section

open Polynomial Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2610_19459

/-! ### 1. General `2 × 3` polynomial minor construction -/

/-- The general `2 × 3` X-check polynomial matrix over `R_N` with rows `[aᵀ, bᵀ, cᵀ]` and
`[dᵀ, eᵀ, fᵀ]`. -/
@[expose] noncomputable def twoByThreeCheckX {N : ℕ}
    (a b c d e f : PolyQuotRing N) : Matrix (Fin 2) (Fin 3) (PolyQuotRing N) :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then polyTranspose N a else if j = 1 then polyTranspose N b else polyTranspose N c
    else
      if j = 0 then polyTranspose N d else if j = 1 then polyTranspose N e else polyTranspose N f

@[simp]
theorem twoByThreeCheckX_apply {N : ℕ} (a b c d e f : PolyQuotRing N)
    (i : Fin 2) (j : Fin 3) :
    twoByThreeCheckX a b c d e f i j =
      if i = 0 then
        if j = 0 then polyTranspose N a
        else if j = 1 then polyTranspose N b else polyTranspose N c
      else
        if j = 0 then polyTranspose N d
        else if j = 1 then polyTranspose N e else polyTranspose N f := rfl

/-- The `1 × 3` Z-check polynomial matrix `[b f + c e, a f + c d, a e + b d]` over `R_N` formed
from the `2 × 2` minors of `twoByThreeCheckX`. -/
@[expose] noncomputable def twoByThreeCheckZ {N : ℕ}
    (a b c d e f : PolyQuotRing N) : Matrix (Fin 1) (Fin 3) (PolyQuotRing N) :=
  Matrix.of fun _ j ↦
    if j = 0 then b * f + c * e
    else if j = 1 then a * f + c * d
    else a * e + b * d

@[simp]
theorem twoByThreeCheckZ_apply {N : ℕ} (a b c d e f : PolyQuotRing N)
    (i : Fin 1) (j : Fin 3) :
    twoByThreeCheckZ a b c d e f i j =
      if j = 0 then b * f + c * e
      else if j = 1 then a * f + c * d
      else a * e + b * d := rfl

private lemma polyQuotRing_sub_eq_add {N : ℕ} (x y : PolyQuotRing N) : x - y = x + y := by
  induction x using Quotient.inductionOn' with
  | h p =>
    induction y using Quotient.inductionOn' with
    | h q =>
      change polyQuotMk N p - polyQuotMk N q = polyQuotMk N p + polyQuotMk N q
      rw [← map_sub, ← map_add, CharTwo.sub_eq_add]

private lemma univ_fin2_orderEmb (k : Fin 2) :
    (Finset.univ : Finset (Fin 2)).orderEmbOfFin (by decide) k = k := by
  let e : Fin 2 ↪o Fin 2 := (Finset.univ : Finset (Fin 2)).orderEmbOfFin (by decide)
  have hlt : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  rcases h0 : e 0 with ⟨v0, hv0⟩
  rcases h1 : e 1 with ⟨v1, hv1⟩
  have hlt' : v0 < v1 := by simpa [e, h0, h1, Fin.lt_def] using hlt
  fin_cases k
  · simp only [Fin.zero_eta, Fin.ext_iff]; rw [h0]; simp only [Fin.val_zero]; omega
  · simp only [Fin.mk_one, Fin.ext_iff]; rw [h1]; simp only [Fin.val_one]; omega

private lemma mem_two_fin3 {S : Finset (Fin 3)} (hS : S.card = 2)
    {a b : Fin 3} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) {z : Fin 3} (hz : z ∈ S) :
    z = a ∨ z = b := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ S := by
    intro w _; fin_cases w <;> fin_cases a <;> fin_cases b <;> fin_cases z <;> simp_all
  have := Finset.card_le_card hsub
  simp [hS] at this

private lemma fin2_orderEmb_fin3_eq {S : Finset (Fin 3)} (hS : S.card = 2)
    {a b : Fin 3} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    S.orderEmbOfFin hS 0 = a ∧ S.orderEmbOfFin hS 1 = b := by
  have h0 := mem_two_fin3 hS ha hb hab (Finset.orderEmbOfFin_mem S hS 0)
  have h1 := mem_two_fin3 hS ha hb hab (Finset.orderEmbOfFin_mem S hS 1)
  have hlt := (S.orderEmbOfFin hS).strictMono (by decide : (0 : Fin 2) < 1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hlt
  · exact absurd hlt (lt_irrefl _)
  · exact ⟨h0, h1⟩
  · exact absurd hlt (lt_asymm hab)
  · exact absurd hlt (lt_irrefl _)

private lemma minorDet_fin2_fin3_erase {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 3) R) (j : Fin 3) (h : (Finset.univ.erase j).card = 2) :
    minorDet M Finset.univ (Finset.univ.erase j) (by simp) h =
      if j = 0 then M 0 1 * M 1 2 - M 0 2 * M 1 1
      else if j = 1 then M 0 0 * M 1 2 - M 0 2 * M 1 0
      else M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  change ((M.submatrix ((Finset.univ : Finset (Fin 2)).orderEmbOfFin (by simp))
    ((Finset.univ.erase j).orderEmbOfFin h)).det) = _
  rw [Matrix.det_fin_two]
  fin_cases j
  · obtain ⟨h0, h1⟩ := fin2_orderEmb_fin3_eq (S := (Finset.univ : Finset (Fin 3)).erase 0)
      h (by decide : (1 : Fin 3) ∈ _) (by decide : (2 : Fin 3) ∈ _) (by decide)
    simp [Matrix.submatrix_apply, univ_fin2_orderEmb, h0, h1]
  · obtain ⟨h0, h1⟩ := fin2_orderEmb_fin3_eq (S := (Finset.univ : Finset (Fin 3)).erase 1)
      h (by decide : (0 : Fin 3) ∈ _) (by decide : (2 : Fin 3) ∈ _) (by decide)
    simp [Matrix.submatrix_apply, univ_fin2_orderEmb, h0, h1]
  · obtain ⟨h0, h1⟩ := fin2_orderEmb_fin3_eq (S := (Finset.univ : Finset (Fin 3)).erase 2)
      h (by decide : (0 : Fin 3) ∈ _) (by decide : (1 : Fin 3) ∈ _) (by decide)
    simp [Matrix.submatrix_apply, univ_fin2_orderEmb, h0, h1]

/-- Entrywise agreement between `minorsCheckMatrix (twoByThreeCheckX a b c d e f) {0, 1} _` and
`twoByThreeCheckZ a b c d e f`. -/
theorem minorsCheckMatrix_twoByThreeCheckX_apply {N : ℕ} [NeZero N]
    (a b c d e f : PolyQuotRing N)
    (i : {i : Fin 3 // i ∉ ({0, 1} : Finset (Fin 3))}) (j : Fin 3) :
    minorsCheckMatrix (twoByThreeCheckX a b c d e f) ({0, 1} : Finset (Fin 3)) (by decide) i j =
      twoByThreeCheckZ a b c d e f 0 j := by
  rw [minorsCheckMatrix_apply_of_succ, minorDet_fin2_fin3_erase]
  fin_cases j <;>
    simp [polyQuotRing_sub_eq_add, ← map_mul, ← map_add, polyTranspose_involutive]

/-- `twoByThreeCheckZ a b c d e f` is the single-row reindexing of
`minorsCheckMatrix (twoByThreeCheckX a b c d e f) {0, 1} _`. -/
theorem twoByThreeCheckZ_eq_submatrix_minorsCheckMatrix {N : ℕ} [NeZero N]
    (a b c d e f : PolyQuotRing N) :
    ∃ e' : {i : Fin 3 // i ∉ ({0, 1} : Finset (Fin 3))} ≃ Fin 1,
      twoByThreeCheckZ a b c d e f =
        (minorsCheckMatrix (twoByThreeCheckX a b c d e f) ({0, 1} : Finset (Fin 3))
          (by decide)).submatrix e'.symm id := by
  let e' : {i : Fin 3 // i ∉ ({0, 1} : Finset (Fin 3))} ≃ Fin 1 :=
    Fintype.equivFinOfCardEq (card_compl_eq_one_of_card_eq ({0, 1} : Finset (Fin 3)) (by decide))
  refine ⟨e', ?_⟩
  ext ⟨r, hr⟩ j
  have hr0 : r = 0 := by omega
  subst hr0
  exact (minorsCheckMatrix_twoByThreeCheckX_apply a b c d e f (e'.symm 0) j).symm

/-- General `2 × 3` CSS orthogonality: for any
`a, b, c, d, e, f : PolyQuotRing N`, `H_X = twoByThreeCheckX a b c d e f` and
`H_Z = twoByThreeCheckZ a b c d e f` satisfy `(blockCirculant N H_X) * (blockCirculant N H_Z)ᵀ = 0`,
`C_Z^\perp \le C_X`, and `C_X^\perp \le C_Z`. -/
theorem twoByThreeCheck_orthogonal {N : ℕ} [NeZero N] (a b c d e f : PolyQuotRing N) :
    let H_X := twoByThreeCheckX a b c d e f
    let H_Z := twoByThreeCheckZ a b c d e f
    blockCirculant N H_X * (blockCirculant N H_Z)ᵀ = 0 ∧
      Submodule.euclideanDual (blockCirculant N H_Z).checkedBy ≤
        (blockCirculant N H_X).checkedBy ∧
      Submodule.euclideanDual (blockCirculant N H_X).checkedBy ≤
        (blockCirculant N H_Z).checkedBy := by
  obtain ⟨e', he'⟩ := twoByThreeCheckZ_eq_submatrix_minorsCheckMatrix a b c d e f
  let M_Z := minorsCheckMatrix (twoByThreeCheckX a b c d e f) ({0, 1} : Finset (Fin 3)) (by decide)
  have hM := (minorsCode_orthogonal (twoByThreeCheckX a b c d e f)
    ({0, 1} : Finset (Fin 3)) (by decide)).1
  have hsub : blockCirculant N (twoByThreeCheckZ a b c d e f) =
      (blockCirculant N M_Z).submatrix (Equiv.prodCongr e'.symm (Equiv.refl (Fin N)))
        (Equiv.refl (Fin 3 × Fin N)) := by
    rw [he']; ext r c; rfl
  have hcirc : blockCirculant N (twoByThreeCheckX a b c d e f) *
      (blockCirculant N (twoByThreeCheckZ a b c d e f))ᵀ = 0 := by
    rw [hsub]
    ext r c
    exact congrFun (congrFun hM r) (Equiv.prodCongr e'.symm (Equiv.refl (Fin N)) c)
  obtain ⟨_, hZX, hXZ⟩ :=
    (cssOrthogonal_iff N (twoByThreeCheckX a b c d e f) (twoByThreeCheckZ a b c d e f)).mp hcirc
  exact ⟨hcirc, hZX, hXZ⟩

/-- Cyclic-code specialization of general `2 × 3` CSS orthogonality:
when `a, b, c, d, e, f` are quotient images of codewords in `TauCeti.cyclicCodeOfGenPoly N g` for
`g \mid x^N + 1`, `C_Z^\perp \le C_X` and `C_X^\perp \le C_Z`, and each entry is annihilated in
`R_N` by `(x^N + 1) / g(x)`. -/
theorem twoByThreeCheck_cyclicCode_orthogonal {N : ℕ} [NeZero N] {g : (ZMod 2)[X]}
    (hg : g ∣ polyModulus N)
    {u_a u_b u_c u_d u_e u_f : Fin N → ZMod 2}
    (ha : u_a ∈ TauCeti.cyclicCodeOfGenPoly N g)
    (hb : u_b ∈ TauCeti.cyclicCodeOfGenPoly N g)
    (hc : u_c ∈ TauCeti.cyclicCodeOfGenPoly N g)
    (hd : u_d ∈ TauCeti.cyclicCodeOfGenPoly N g)
    (he : u_e ∈ TauCeti.cyclicCodeOfGenPoly N g)
    (hf : u_f ∈ TauCeti.cyclicCodeOfGenPoly N g) :
    let a := polyQuotMk N (TauCeti.codewordToPoly u_a)
    let b := polyQuotMk N (TauCeti.codewordToPoly u_b)
    let c := polyQuotMk N (TauCeti.codewordToPoly u_c)
    let d := polyQuotMk N (TauCeti.codewordToPoly u_d)
    let e := polyQuotMk N (TauCeti.codewordToPoly u_e)
    let f := polyQuotMk N (TauCeti.codewordToPoly u_f)
    let H_X := twoByThreeCheckX a b c d e f
    let H_Z := twoByThreeCheckZ a b c d e f
    let q := polyQuotMk N (polyModulus N / g)
    blockCirculant N H_X * (blockCirculant N H_Z)ᵀ = 0 ∧
      Submodule.euclideanDual (blockCirculant N H_Z).checkedBy ≤
        (blockCirculant N H_X).checkedBy ∧
      Submodule.euclideanDual (blockCirculant N H_X).checkedBy ≤
        (blockCirculant N H_Z).checkedBy ∧
      q * a = 0 ∧ q * b = 0 ∧ q * c = 0 ∧ q * d = 0 ∧ q * e = 0 ∧ q * f = 0 := by
  have hg_ne : g ≠ 0 := ne_zero_of_dvd_ne_zero (polyModulus_ne_zero N) hg
  have hAnn : ∀ {u : Fin N → ZMod 2}, u ∈ TauCeti.cyclicCodeOfGenPoly N g →
      polyQuotMk N (polyModulus N / g) * polyQuotMk N (TauCeti.codewordToPoly u) = 0 := by
    intro u hu
    rw [← map_mul, ← map_zero (polyQuotMk N), polyQuotMk_eq_iff, sub_zero]
    conv_lhs => rw [← EuclideanDomain.mul_div_cancel' hg_ne hg, mul_comm g]
    exact mul_dvd_mul_left (polyModulus N / g) (TauCeti.mem_cyclicCodeOfGenPoly.mp hu)
  obtain ⟨hcirc, hZX, hXZ⟩ := twoByThreeCheck_orthogonal
    (polyQuotMk N (TauCeti.codewordToPoly u_a)) (polyQuotMk N (TauCeti.codewordToPoly u_b))
    (polyQuotMk N (TauCeti.codewordToPoly u_c)) (polyQuotMk N (TauCeti.codewordToPoly u_d))
    (polyQuotMk N (TauCeti.codewordToPoly u_e)) (polyQuotMk N (TauCeti.codewordToPoly u_f))
  exact ⟨hcirc, hZX, hXZ, hAnn ha, hAnn hb, hAnn hc, hAnn hd, hAnn he, hAnn hf⟩

/-! ### 2. Specialized shifted `2 × 3` construction -/

/-- The shifted `2 × 3` X-check polynomial matrix over `R_N` obtained by specializing
`d = x^t c`, `e = a`, `f = b`, with rows `[aᵀ, bᵀ, cᵀ]` and
`[(x^t c)ᵀ, aᵀ, bᵀ]`. -/
@[expose] noncomputable def shiftedTwoByThreeCheckX (N : ℕ) (t : ℕ)
    (a b c : PolyQuotRing N) : Matrix (Fin 2) (Fin 3) (PolyQuotRing N) :=
  twoByThreeCheckX a b c (polyQuotMk N (X ^ t) * c) a b

@[simp]
theorem shiftedTwoByThreeCheckX_apply (N : ℕ) (t : ℕ)
    (a b c : PolyQuotRing N) (i : Fin 2) (j : Fin 3) :
    shiftedTwoByThreeCheckX N t a b c i j =
      if i = 0 then
        if j = 0 then polyTranspose N a
        else if j = 1 then polyTranspose N b else polyTranspose N c
      else
        if j = 0 then polyTranspose N (polyQuotMk N (X ^ t) * c)
        else if j = 1 then polyTranspose N a else polyTranspose N b := rfl

/-- `shiftedTwoByThreeCheckX N t a b c` is the specialization of `twoByThreeCheckX` with
`d = x^t c`, `e = a`, `f = b`. -/
theorem shiftedTwoByThreeCheckX_eq_twoByThreeCheckX (N : ℕ) (t : ℕ)
    (a b c : PolyQuotRing N) :
    shiftedTwoByThreeCheckX N t a b c =
      twoByThreeCheckX a b c (polyQuotMk N (X ^ t) * c) a b := rfl

/-- When `t ≤ N`, entry `(1, 0)` of `shiftedTwoByThreeCheckX N t a b c` equals
`x^{N - t} cᵀ`. -/
theorem shiftedTwoByThreeCheckX_apply_one_zero_of_le (N : ℕ) [NeZero N] {t : ℕ} (ht : t ≤ N)
    (a b c : PolyQuotRing N) :
    shiftedTwoByThreeCheckX N t a b c 1 0 = polyQuotMk N (X ^ (N - t)) * polyTranspose N c := by
  simp only [shiftedTwoByThreeCheckX_apply, one_ne_zero, ↓reduceIte,
    polyTranspose_X_pow_mul N ht c]

/-- For `t = 0`, entry `(1, 0)` of `shiftedTwoByThreeCheckX N 0 a b c` is `cᵀ`. -/
theorem shiftedTwoByThreeCheckX_apply_one_zero_zero (N : ℕ) (a b c : PolyQuotRing N) :
    shiftedTwoByThreeCheckX N 0 a b c 1 0 = polyTranspose N c := by
  simp

/-- For `t = N - 1`, entry `(1, 0)` of `shiftedTwoByThreeCheckX N (N - 1) a b c` is `x cᵀ`. -/
theorem shiftedTwoByThreeCheckX_apply_one_zero_sub_one (N : ℕ) [NeZero N]
    (a b c : PolyQuotRing N) :
    shiftedTwoByThreeCheckX N (N - 1) a b c 1 0 = polyQuotMk N X * polyTranspose N c := by
  rw [shiftedTwoByThreeCheckX_apply_one_zero_of_le N (Nat.sub_le N 1)]
  have h1 : N - (N - 1) = 1 := by have := NeZero.pos N; omega
  rw [h1, pow_one]

/-- The shifted `1 × 3` Z-check polynomial matrix `[b² + a c, a b + x^t c², a² + x^t b c]`
over `R_N`. -/
@[expose] noncomputable def shiftedTwoByThreeCheckZ (N : ℕ) (t : ℕ)
    (a b c : PolyQuotRing N) : Matrix (Fin 1) (Fin 3) (PolyQuotRing N) :=
  Matrix.of fun _ j ↦
    if j = 0 then b ^ 2 + a * c
    else if j = 1 then a * b + polyQuotMk N (X ^ t) * c ^ 2
    else a ^ 2 + polyQuotMk N (X ^ t) * b * c

@[simp]
theorem shiftedTwoByThreeCheckZ_apply (N : ℕ) (t : ℕ)
    (a b c : PolyQuotRing N) (i : Fin 1) (j : Fin 3) :
    shiftedTwoByThreeCheckZ N t a b c i j =
      if j = 0 then b ^ 2 + a * c
      else if j = 1 then a * b + polyQuotMk N (X ^ t) * c ^ 2
      else a ^ 2 + polyQuotMk N (X ^ t) * b * c := rfl

/-- `shiftedTwoByThreeCheckZ N t a b c` is the specialization of `twoByThreeCheckZ` with
`d = x^t c`, `e = a`, `f = b`. -/
theorem shiftedTwoByThreeCheckZ_eq_twoByThreeCheckZ (N : ℕ) (t : ℕ)
    (a b c : PolyQuotRing N) :
    shiftedTwoByThreeCheckZ N t a b c =
      twoByThreeCheckZ a b c (polyQuotMk N (X ^ t) * c) a b := by
  ext r j
  fin_cases r
  fin_cases j <;> (simp; ring)

/-- Entrywise agreement of `shiftedTwoByThreeCheckZ` on quotient lifts `(a, b, c)` with the
polynomial minors `(shiftMinor1, shiftMinor2, shiftMinor3)` in `(ZMod 2)[X]`. -/
theorem shiftedTwoByThreeCheckZ_mk (N : ℕ) (t : ℕ) (a b c : (ZMod 2)[X]) :
    shiftedTwoByThreeCheckZ N t (polyQuotMk N a) (polyQuotMk N b) (polyQuotMk N c) =
      (Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦
        if j = 0 then shiftMinor1 a b c
        else if j = 1 then shiftMinor2 t a b c
        else shiftMinor3 t a b c).map (polyQuotMk N) := by
  ext r j
  fin_cases r
  fin_cases j <;> simp [shiftMinor1_def, shiftMinor2_def, shiftMinor3_def]

/-- Shifted `2 × 3` CSS orthogonality: `H_X` and `H_Z` satisfy
`(blockCirculant N H_X) * (blockCirculant N H_Z)ᵀ = 0`, `C_Z^\perp \le C_X`, and
`C_X^\perp \le C_Z`. -/
theorem shiftedTwoByThreeCheck_orthogonal (N : ℕ) [NeZero N] (t : ℕ)
    (a b c : PolyQuotRing N) :
    let H_X := shiftedTwoByThreeCheckX N t a b c
    let H_Z := shiftedTwoByThreeCheckZ N t a b c
    blockCirculant N H_X * (blockCirculant N H_Z)ᵀ = 0 ∧
      Submodule.euclideanDual (blockCirculant N H_Z).checkedBy ≤
        (blockCirculant N H_X).checkedBy ∧
      Submodule.euclideanDual (blockCirculant N H_X).checkedBy ≤
        (blockCirculant N H_Z).checkedBy := by
  rw [shiftedTwoByThreeCheckX_eq_twoByThreeCheckX, shiftedTwoByThreeCheckZ_eq_twoByThreeCheckZ]
  exact twoByThreeCheck_orthogonal a b c (polyQuotMk N (X ^ t) * c) a b

/-! ### 3. Section III-A: Weights of the Matrices -/

/-- The Hamming weight of `polyQuotEquivCodeword N u` equals the support cardinality of the
canonical remainder representative `polyRep N u`. -/
theorem hammingNorm_polyQuotEquivCodeword_eq_card_support (N : ℕ) [NeZero N]
    (u : PolyQuotRing N) :
    hammingNorm (polyQuotEquivCodeword N u) = (polyRep N u).support.card := by
  have hcoord : ∀ i : Fin N, polyQuotEquivCodeword N u i = (polyRep N u).coeff (i : ℕ) := fun i ↦ by
    have h0 := congrFun (polyCirculant_row_zero N u) i
    rw [Matrix.row_apply, polyCirculant_apply, sub_zero] at h0
    exact h0.symm
  rw [hammingNorm]
  refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcoord] at hi
    exact Polynomial.mem_support_iff.mpr hi
  · refine ⟨⟨k, lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk)
      (natDegree_polyRep_lt N u)⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcoord]
    exact Polynomial.mem_support_iff.mp hk

/-- Every row of `polyCirculant N u` has the same Hamming weight as `polyQuotEquivCodeword N u`. -/
theorem hammingNorm_polyCirculant_row (N : ℕ) [NeZero N] (u : PolyQuotRing N) (r : Fin N) :
    hammingNorm (polyCirculant N u r) = hammingNorm (polyQuotEquivCodeword N u) := by
  have hrow : polyCirculant N u r = (polyQuotEquivCodeword N u) ∘ (Equiv.subRight r) := by
    ext c; rfl
  rw [hrow, Equiv.hammingNorm_comp]

/-- Every column of `polyCirculant N u` has the same Hamming weight as
`polyQuotEquivCodeword N u`. -/
theorem hammingNorm_polyCirculant_col (N : ℕ) [NeZero N] (u : PolyQuotRing N) (c : Fin N) :
    hammingNorm ((polyCirculant N u)ᵀ c) = hammingNorm (polyQuotEquivCodeword N u) := by
  have hcol : (polyCirculant N u)ᵀ c = (polyQuotEquivCodeword N u) ∘ (Equiv.subLeft c) := by
    ext r; rfl
  rw [hcol, Equiv.hammingNorm_comp]

/-- Polynomial transposition preserves Hamming weight: `\mathrm{wt}(u^\top) = \mathrm{wt}(u)`. -/
theorem hammingNorm_polyTranspose (N : ℕ) [NeZero N] (u : PolyQuotRing N) :
    hammingNorm (polyQuotEquivCodeword N (polyTranspose N u)) =
      hammingNorm (polyQuotEquivCodeword N u) := by
  have hrow0 : polyQuotEquivCodeword N (polyTranspose N u) =
      polyCirculant N (polyTranspose N u) 0 := by
    ext c; exact (congrFun (polyCirculant_row_zero N (polyTranspose N u)) c).symm
  rw [hrow0, polyCirculant_polyTranspose]
  exact hammingNorm_polyCirculant_col N u 0

private lemma polyQuotEquivCodeword_X_pow_mul_eq_row (N : ℕ) [NeZero N] (t : ℕ)
    (u : PolyQuotRing N) :
    polyQuotEquivCodeword N (polyQuotMk N (X ^ t) * u) =
      polyCirculant N u ⟨t % N, Nat.mod_lt t (NeZero.pos N)⟩ := by
  let s : Fin N := ⟨t % N, Nat.mod_lt t (NeZero.pos N)⟩
  have hdeg : ((X : (ZMod 2)[X]) ^ (s : ℕ)).natDegree < N := by
    rw [Polynomial.natDegree_X_pow]; exact s.isLt
  ext j
  have hrow0 : polyQuotEquivCodeword N (polyQuotMk N (X ^ (s : ℕ)) * u) j =
      polyCirculant N (polyQuotMk N (X ^ (s : ℕ)) * u) 0 j :=
    (congrFun (polyCirculant_row_zero N _) j).symm
  rw [polyQuotMk_X_pow_mod N t, hrow0, ← polyCirculantHom_apply, map_mul,
    polyCirculantHom_apply, polyCirculantHom_apply, Matrix.mul_apply, Finset.sum_eq_single s]
  · simp only [polyCirculant_apply, polyRep_mk_of_natDegree_lt hdeg, sub_zero,
      Polynomial.coeff_X_pow, ↓reduceIte, one_mul]; rfl
  · intro k _ hk
    have hne : (k : ℕ) ≠ (s : ℕ) := fun h ↦ hk (Fin.ext h)
    simp only [polyCirculant_apply, polyRep_mk_of_natDegree_lt hdeg, sub_zero,
      Polynomial.coeff_X_pow, hne, ↓reduceIte, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ s) h

/-- Multiplying by `X^t` in `PolyQuotRing N` preserves Hamming weight. -/
theorem hammingNorm_X_pow_mul (N : ℕ) [NeZero N] (t : ℕ) (u : PolyQuotRing N) :
    hammingNorm (polyQuotEquivCodeword N (polyQuotMk N (X ^ t) * u)) =
      hammingNorm (polyQuotEquivCodeword N u) := by
  rw [polyQuotEquivCodeword_X_pow_mul_eq_row]; exact hammingNorm_polyCirculant_row N u _

private lemma hammingNorm_polyQuotEquivCodeword_sum {N : ℕ} [NeZero N] {ι : Type*}
    (S : Finset ι) (f : ι → PolyQuotRing N) :
    hammingNorm (polyQuotEquivCodeword N (∑ i ∈ S, f i)) ≤
      ∑ i ∈ S, hammingNorm (polyQuotEquivCodeword N (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hammingNorm_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add]
    exact le_trans (TauCeti.hammingNorm_add_le _ _) (Nat.add_le_add_left ih _)

private lemma polyRep_eq_sum_X_pow (N : ℕ) [NeZero N] (u : PolyQuotRing N) :
    polyRep N u = ∑ k ∈ (polyRep N u).support, (X : (ZMod 2)[X]) ^ k := by
  ext m
  have hcoeff : ∀ (S : Finset ℕ),
      (∑ k ∈ S, (X : (ZMod 2)[X]) ^ k).coeff m = if m ∈ S then 1 else 0 := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Polynomial.coeff_X_pow]
      by_cases hma : m = a <;> simp [hma, ha]
  rw [hcoeff]
  by_cases hm : m ∈ (polyRep N u).support
  · have hc1 := Polynomial.mem_support_iff.mp hm
    simp only [hm, ↓reduceIte]
    generalize (polyRep N u).coeff m = c at hc1 ⊢
    fin_cases c
    · exact absurd rfl hc1
    · rfl
  · have hc0 : (polyRep N u).coeff m = 0 :=
      Classical.not_not.mp (mt Polynomial.mem_support_iff.mpr hm)
    simp [hm, hc0]

/-- Submultiplicativity of Hamming weight in `PolyQuotRing N`:
`\mathrm{wt}(u v) \le \mathrm{wt}(u) \mathrm{wt}(v)`. -/
theorem hammingNorm_mul_le (N : ℕ) [NeZero N] (u v : PolyQuotRing N) :
    hammingNorm (polyQuotEquivCodeword N (u * v)) ≤
      hammingNorm (polyQuotEquivCodeword N u) * hammingNorm (polyQuotEquivCodeword N v) := by
  have hu : u = ∑ k ∈ (polyRep N u).support, polyQuotMk N (X ^ k) := by
    conv_lhs => rw [← polyQuotMk_polyRep N u, polyRep_eq_sum_X_pow N u, map_sum]
  calc
    hammingNorm (polyQuotEquivCodeword N (u * v))
        = hammingNorm (polyQuotEquivCodeword N
            (∑ k ∈ (polyRep N u).support, polyQuotMk N (X ^ k) * v)) := by
          conv_lhs => rw [hu, Finset.sum_mul]
    _ ≤ ∑ k ∈ (polyRep N u).support,
          hammingNorm (polyQuotEquivCodeword N (polyQuotMk N (X ^ k) * v)) :=
          hammingNorm_polyQuotEquivCodeword_sum _ _
    _ = ∑ _ ∈ (polyRep N u).support, hammingNorm (polyQuotEquivCodeword N v) :=
          Finset.sum_congr rfl fun k _ ↦ hammingNorm_X_pow_mul N k v
    _ = hammingNorm (polyQuotEquivCodeword N u) * hammingNorm (polyQuotEquivCodeword N v) := by
          rw [Finset.sum_const, smul_eq_mul, ← hammingNorm_polyQuotEquivCodeword_eq_card_support]

private lemma polyQuotRing_two_mul {N : ℕ} (x : PolyQuotRing N) : (2 : PolyQuotRing N) * x = 0 := by
  have h2 : (2 : PolyQuotRing N) = polyQuotMk N ((2 : ℕ) : (ZMod 2)[X]) := rfl
  rw [h2, ← map_natCast C 2, (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl, map_zero, map_zero,
    zero_mul]

private lemma polyQuotRing_sum_sq {N : ℕ} {ι : Type*} (S : Finset ι) (f : ι → PolyQuotRing N) :
    (∑ i ∈ S, f i) ^ 2 = ∑ i ∈ S, (f i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hsq : (f a + ∑ i ∈ S, f i) ^ 2 =
        f a ^ 2 + (∑ i ∈ S, f i) ^ 2 + (2 : PolyQuotRing N) * (f a * ∑ i ∈ S, f i) := by ring
    rw [hsq, polyQuotRing_two_mul, add_zero]

/-- Squaring in `PolyQuotRing N` does not increase Hamming weight:
`\mathrm{wt}(u^2) \le \mathrm{wt}(u)`. -/
theorem hammingNorm_sq_le (N : ℕ) [NeZero N] (u : PolyQuotRing N) :
    hammingNorm (polyQuotEquivCodeword N (u ^ 2)) ≤ hammingNorm (polyQuotEquivCodeword N u) := by
  have hu : u = ∑ k ∈ (polyRep N u).support, polyQuotMk N (X ^ k) := by
    conv_lhs => rw [← polyQuotMk_polyRep N u, polyRep_eq_sum_X_pow N u, map_sum]
  have hsupp1 : (1 : (ZMod 2)[X]).support = {0} := by
    ext k; simp [Polynomial.coeff_one]
  have h1 : hammingNorm (polyQuotEquivCodeword N (1 : PolyQuotRing N)) = 1 := by
    rw [hammingNorm_polyQuotEquivCodeword_eq_card_support]
    have hdeg : (1 : (ZMod 2)[X]).natDegree < N := by
      rw [Polynomial.natDegree_one]; exact NeZero.pos N
    change (polyRep N (polyQuotMk N 1)).support.card = 1
    rw [polyRep_mk_of_natDegree_lt hdeg, hsupp1, Finset.card_singleton]
  have hxpow : ∀ m : ℕ, hammingNorm (polyQuotEquivCodeword N (polyQuotMk N (X ^ m))) = 1 :=
    fun m ↦ by rw [← mul_one (polyQuotMk N (X ^ m)), hammingNorm_X_pow_mul N m 1, h1]
  calc
    hammingNorm (polyQuotEquivCodeword N (u ^ 2))
        = hammingNorm (polyQuotEquivCodeword N
            (∑ k ∈ (polyRep N u).support, polyQuotMk N (X ^ (2 * k)))) := by
          conv_lhs => rw [hu, polyQuotRing_sum_sq]
          congr 2
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← map_pow, ← pow_mul, mul_comm k 2]
    _ ≤ ∑ k ∈ (polyRep N u).support,
          hammingNorm (polyQuotEquivCodeword N (polyQuotMk N (X ^ (2 * k)))) :=
          hammingNorm_polyQuotEquivCodeword_sum _ _
    _ = hammingNorm (polyQuotEquivCodeword N u) := by
          simp_rw [hxpow]; simp [hammingNorm_polyQuotEquivCodeword_eq_card_support]

private lemma hammingNorm_blockCirculant_row (N : ℕ) [NeZero N] {J L : ℕ}
    (H : Matrix (Fin J) (Fin L) (PolyQuotRing N)) (j : Fin J) (r : Fin N) :
    hammingNorm (blockCirculant N H (j, r)) =
      ∑ l : Fin L, hammingNorm (polyQuotEquivCodeword N (H j l)) := by
  conv_lhs => rw [hammingNorm]
  have hcard :
      (Finset.univ.filter fun c : Fin L × Fin N ↦ blockCirculant N H (j, r) c ≠ 0).card =
        ∑ l : Fin L, (Finset.univ.filter fun s : Fin N ↦ polyCirculant N (H j l) r s ≠ 0).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun c _ ↦ ⟨c.1, c.2⟩)
      (fun c hc ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ c.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ c.2, (Finset.mem_filter.mp hc).2⟩⟩)
      (fun ⟨l₁, s₁⟩ _ ⟨l₂, s₂⟩ _ h ↦ by cases h; rfl)
      (fun ⟨l, s⟩ hs ↦ ⟨(l, s), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩, rfl⟩)
  rw [hcard]
  exact Finset.sum_congr rfl fun l _ ↦ hammingNorm_polyCirculant_row N (H j l) r

private lemma hammingNorm_blockCirculant_col (N : ℕ) [NeZero N] {J L : ℕ}
    (H : Matrix (Fin J) (Fin L) (PolyQuotRing N)) (l : Fin L) (c : Fin N) :
    hammingNorm ((blockCirculant N H)ᵀ (l, c)) =
      ∑ j : Fin J, hammingNorm (polyQuotEquivCodeword N (H j l)) := by
  conv_lhs => rw [hammingNorm]
  have hcard :
      (Finset.univ.filter fun r : Fin J × Fin N ↦ (blockCirculant N H)ᵀ (l, c) r ≠ 0).card =
        ∑ j : Fin J,
          (Finset.univ.filter fun s : Fin N ↦ (polyCirculant N (H j l))ᵀ c s ≠ 0).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun r _ ↦ ⟨r.1, r.2⟩)
      (fun r hr ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ r.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r.2, (Finset.mem_filter.mp hr).2⟩⟩)
      (fun ⟨j₁, s₁⟩ _ ⟨j₂, s₂⟩ _ h ↦ by cases h; rfl)
      (fun ⟨j, s⟩ hs ↦ ⟨(j, s), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩, rfl⟩)
  rw [hcard]
  exact Finset.sum_congr rfl fun j _ ↦ hammingNorm_polyCirculant_col N (H j l) c

/-- Section III-A row weight of `H_X`: every row of
`blockCirculant N (shiftedTwoByThreeCheckX N t a b c)` has Hamming weight `w_a + w_b + w_c`. -/
theorem shiftedTwoByThreeCheckX_row_weight (N : ℕ) [NeZero N] (t : ℕ)
    (a b c : PolyQuotRing N) (r : Fin 2 × Fin N) :
    hammingNorm (blockCirculant N (shiftedTwoByThreeCheckX N t a b c) r) =
      hammingNorm (polyQuotEquivCodeword N a) +
        hammingNorm (polyQuotEquivCodeword N b) +
        hammingNorm (polyQuotEquivCodeword N c) := by
  rcases r with ⟨j, s⟩
  rw [hammingNorm_blockCirculant_row, Fin.sum_univ_three]
  fin_cases j
  · simp only [Fin.zero_eta, shiftedTwoByThreeCheckX_apply, ↓reduceIte, Fin.reduceEq,
      hammingNorm_polyTranspose]
  · simp only [Fin.mk_one, shiftedTwoByThreeCheckX_apply, one_ne_zero, ↓reduceIte, Fin.reduceEq,
      hammingNorm_polyTranspose, hammingNorm_X_pow_mul]
    ring

/-- Section III-A column weights of `H_X`: columns in block-columns `0, 1, 2` of
`blockCirculant N (shiftedTwoByThreeCheckX N t a b c)` have Hamming weights `w_a + w_c`,
`w_a + w_b`, and `w_b + w_c`, respectively. -/
theorem shiftedTwoByThreeCheckX_col_weight (N : ℕ) [NeZero N] (t : ℕ)
    (a b c : PolyQuotRing N) (col : Fin 3 × Fin N) :
    (col.1 = 0 →
      hammingNorm ((blockCirculant N (shiftedTwoByThreeCheckX N t a b c))ᵀ col) =
        hammingNorm (polyQuotEquivCodeword N a) + hammingNorm (polyQuotEquivCodeword N c)) ∧
    (col.1 = 1 →
      hammingNorm ((blockCirculant N (shiftedTwoByThreeCheckX N t a b c))ᵀ col) =
        hammingNorm (polyQuotEquivCodeword N a) + hammingNorm (polyQuotEquivCodeword N b)) ∧
    (col.1 = 2 →
      hammingNorm ((blockCirculant N (shiftedTwoByThreeCheckX N t a b c))ᵀ col) =
        hammingNorm (polyQuotEquivCodeword N b) + hammingNorm (polyQuotEquivCodeword N c)) := by
  rcases col with ⟨l, s⟩
  refine ⟨fun hl ↦ ?_, fun hl ↦ ?_, fun hl ↦ ?_⟩ <;>
    · subst hl
      rw [hammingNorm_blockCirculant_col, Fin.sum_univ_two]
      simp only [shiftedTwoByThreeCheckX_apply, ↓reduceIte, one_ne_zero, Fin.reduceEq,
        hammingNorm_polyTranspose, hammingNorm_X_pow_mul, add_comm]

/-- Section III-A column weight of `H_Z`: columns in block-column `i` of
`blockCirculant N (shiftedTwoByThreeCheckZ N t a b c)` have Hamming weight `\mathrm{wt}(\Delta_i)`.
-/
theorem shiftedTwoByThreeCheckZ_col_weight (N : ℕ) [NeZero N] (t : ℕ)
    (a b c : PolyQuotRing N) (col : Fin 3 × Fin N) :
    hammingNorm ((blockCirculant N (shiftedTwoByThreeCheckZ N t a b c))ᵀ col) =
      hammingNorm (polyQuotEquivCodeword N (shiftedTwoByThreeCheckZ N t a b c 0 col.1)) := by
  rcases col with ⟨i, s⟩
  rw [hammingNorm_blockCirculant_col, Fin.sum_univ_one]

/-- Section III-A row weight and upper bound for `H_Z`: every row of
`blockCirculant N (shiftedTwoByThreeCheckZ N t a b c)` has Hamming weight
`\sum_{i=1}^3 \mathrm{wt}(\Delta_i) \le w_a + w_b + w_c + w_a w_b + w_a w_c + w_b w_c`. -/
theorem shiftedTwoByThreeCheckZ_row_weight_and_bound (N : ℕ) [NeZero N] (t : ℕ)
    (a b c : PolyQuotRing N) (r : Fin 1 × Fin N) :
    let H_Z := shiftedTwoByThreeCheckZ N t a b c
    let w_a := hammingNorm (polyQuotEquivCodeword N a)
    let w_b := hammingNorm (polyQuotEquivCodeword N b)
    let w_c := hammingNorm (polyQuotEquivCodeword N c)
    hammingNorm (blockCirculant N H_Z r) =
        ∑ i : Fin 3, hammingNorm (polyQuotEquivCodeword N (H_Z 0 i)) ∧
      hammingNorm (blockCirculant N H_Z r) ≤
        w_a + w_b + w_c + w_a * w_b + w_a * w_c + w_b * w_c := by
  rcases r with ⟨⟨j, hj⟩, s⟩
  have hj0 : j = 0 := by omega
  subst hj0
  have hrow : hammingNorm (blockCirculant N (shiftedTwoByThreeCheckZ N t a b c) (⟨0, hj⟩, s)) =
      ∑ i : Fin 3,
        hammingNorm (polyQuotEquivCodeword N (shiftedTwoByThreeCheckZ N t a b c 0 i)) :=
    hammingNorm_blockCirculant_row N (shiftedTwoByThreeCheckZ N t a b c) ⟨0, hj⟩ s
  refine ⟨hrow, ?_⟩
  rw [hrow, Fin.sum_univ_three]
  simp only [shiftedTwoByThreeCheckZ_apply, ↓reduceIte, Fin.reduceEq]
  have h0 : hammingNorm (polyQuotEquivCodeword N (b ^ 2 + a * c)) ≤
      hammingNorm (polyQuotEquivCodeword N b) +
        hammingNorm (polyQuotEquivCodeword N a) * hammingNorm (polyQuotEquivCodeword N c) := by
    rw [map_add]
    exact le_trans (TauCeti.hammingNorm_add_le _ _)
      (Nat.add_le_add (hammingNorm_sq_le N b) (hammingNorm_mul_le N a c))
  have h1 : hammingNorm (polyQuotEquivCodeword N (a * b + polyQuotMk N (X ^ t) * c ^ 2)) ≤
      hammingNorm (polyQuotEquivCodeword N a) * hammingNorm (polyQuotEquivCodeword N b) +
        hammingNorm (polyQuotEquivCodeword N c) := by
    rw [map_add]
    refine le_trans (TauCeti.hammingNorm_add_le _ _) (Nat.add_le_add (hammingNorm_mul_le N a b) ?_)
    rw [hammingNorm_X_pow_mul]; exact hammingNorm_sq_le N c
  have h2 : hammingNorm (polyQuotEquivCodeword N (a ^ 2 + polyQuotMk N (X ^ t) * b * c)) ≤
      hammingNorm (polyQuotEquivCodeword N a) +
        hammingNorm (polyQuotEquivCodeword N b) * hammingNorm (polyQuotEquivCodeword N c) := by
    rw [map_add]
    refine le_trans (TauCeti.hammingNorm_add_le _ _) (Nat.add_le_add (hammingNorm_sq_le N a) ?_)
    rw [mul_assoc, hammingNorm_X_pow_mul]; exact hammingNorm_mul_le N b c
  omega

/-! ### 4. Section III-B: Dimension and Common Factors -/

private noncomputable def shiftedPolyMatrix (t : ℕ) (a b c : (ZMod 2)[X]) :
    Matrix (Fin 2) (Fin 3) (ZMod 2)[X] :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then a else if j = 1 then b else c
    else
      if j = 0 then X ^ t * c else if j = 1 then a else b

private lemma shiftedPolyMatrix_map_polyQuotMk (N : ℕ) [NeZero N] (t : ℕ)
    (a b c : (ZMod 2)[X]) :
    (shiftedPolyMatrix t a b c).map (polyQuotMk N) =
      (shiftedTwoByThreeCheckX N t (polyQuotMk N a) (polyQuotMk N b)
        (polyQuotMk N c)).map (polyTranspose N) := by
  have h20 : (⟨2, by decide⟩ : Fin 3) ≠ 0 := by decide
  have h21 : (⟨2, by decide⟩ : Fin 3) ≠ 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h20, h21, Matrix.map_apply, shiftedPolyMatrix,
      shiftedTwoByThreeCheckX_apply, Matrix.of_apply, ↓reduceIte, one_ne_zero,
      polyTranspose_involutive, map_mul, map_pow]

private lemma minorDet_singleton {J L : ℕ} (M : Matrix (Fin J) (Fin L) (ZMod 2)[X])
    (r : Fin J) (l : Fin L) :
    minorDet M ({r} : Finset (Fin J)) ({l} : Finset (Fin L))
      (Finset.card_singleton r) (Finset.card_singleton l) = M r l := by
  change ((M.submatrix (({r} : Finset (Fin J)).orderEmbOfFin (Finset.card_singleton r))
    (({l} : Finset (Fin L)).orderEmbOfFin (Finset.card_singleton l))).det) = M r l
  rw [Matrix.det_fin_one]
  have hr : ({r} : Finset (Fin J)).orderEmbOfFin (Finset.card_singleton r) 0 = r :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ 0)
  have hl : ({l} : Finset (Fin L)).orderEmbOfFin (Finset.card_singleton l) 0 = l :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ 0)
  simp [Matrix.submatrix_apply, hr, hl]

private lemma gammaMinor_one_eq_of_row_zero {J : ℕ} (M : Matrix (Fin J) (Fin 3) (ZMod 2)[X])
    (hJ : 0 < J) (hdiv : ∀ r : Fin J, ∀ l : Fin 3,
      EuclideanDomain.gcd (M ⟨0, hJ⟩ 0)
        (EuclideanDomain.gcd (M ⟨0, hJ⟩ 1) (M ⟨0, hJ⟩ 2)) ∣ M r l) :
    gammaMinor M 1 = EuclideanDomain.gcd (M ⟨0, hJ⟩ 0)
      (EuclideanDomain.gcd (M ⟨0, hJ⟩ 1) (M ⟨0, hJ⟩ 2)) := by
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_)
    · rw [← minorDet_singleton M ⟨0, hJ⟩ 0]; exact gammaMinor_dvd_minorDet M _ _
    · rw [← minorDet_singleton M ⟨0, hJ⟩ 1]; exact gammaMinor_dvd_minorDet M _ _
    · rw [← minorDet_singleton M ⟨0, hJ⟩ 2]; exact gammaMinor_dvd_minorDet M _ _
  · refine dvd_gammaMinor M fun I K hI hK ↦ ?_
    obtain ⟨r₀, rfl⟩ := Finset.card_eq_one.mp hI
    obtain ⟨l₀, rfl⟩ := Finset.card_eq_one.mp hK
    rw [minorDet_singleton]; exact hdiv r₀ l₀

private lemma gammaMinor_shiftedPolyMatrix_one (t : ℕ) (a b c : (ZMod 2)[X]) :
    gammaMinor (shiftedPolyMatrix t a b c) 1 =
      EuclideanDomain.gcd a (EuclideanDomain.gcd b c) := by
  refine gammaMinor_one_eq_of_row_zero (shiftedPolyMatrix t a b c) (by decide) fun r l ↦ ?_
  have ha : EuclideanDomain.gcd a (EuclideanDomain.gcd b c) ∣ a := EuclideanDomain.gcd_dvd_left _ _
  have hb : EuclideanDomain.gcd a (EuclideanDomain.gcd b c) ∣ b :=
    dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
  have hc : EuclideanDomain.gcd a (EuclideanDomain.gcd b c) ∣ c :=
    dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)
  fin_cases r <;> fin_cases l <;> simp only [shiftedPolyMatrix, Matrix.of_apply]
  · exact ha
  · exact hb
  · exact hc
  · exact dvd_mul_of_dvd_right hc _
  · exact ha
  · exact hb

private lemma minorDet_shiftedPolyMatrix_erase (t : ℕ) (a b c : (ZMod 2)[X]) (j : Fin 3)
    (h : (Finset.univ.erase j).card = 2) :
    minorDet (shiftedPolyMatrix t a b c) Finset.univ (Finset.univ.erase j) (by simp) h =
      if j = 0 then shiftMinor1 a b c
      else if j = 1 then shiftMinor2 t a b c
      else shiftMinor3 t a b c := by
  rw [minorDet_fin2_fin3_erase]
  fin_cases j <;>
    (simp [shiftedPolyMatrix, CharTwo.sub_eq_add, shiftMinor1_def, shiftMinor2_def,
      shiftMinor3_def, sq]; ring)

private lemma gammaMinor_shiftedPolyMatrix_two (t : ℕ) (a b c : (ZMod 2)[X]) :
    gammaMinor (shiftedPolyMatrix t a b c) 2 =
      EuclideanDomain.gcd (shiftMinor1 a b c)
        (EuclideanDomain.gcd (shiftMinor2 t a b c) (shiftMinor3 t a b c)) := by
  let M := shiftedPolyMatrix t a b c
  change gammaMinor M 2 = _
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_)
    · have h0 := minorDet_shiftedPolyMatrix_erase t a b c 0 (by decide)
      simp only [↓reduceIte] at h0; rw [← h0]; exact gammaMinor_dvd_minorDet M _ _
    · have h1 := minorDet_shiftedPolyMatrix_erase t a b c 1 (by decide)
      simp only [Fin.reduceEq, ↓reduceIte] at h1; rw [← h1]; exact gammaMinor_dvd_minorDet M _ _
    · have h2 := minorDet_shiftedPolyMatrix_erase t a b c 2 (by decide)
      simp only [Fin.reduceEq, ↓reduceIte] at h2; rw [← h2]; exact gammaMinor_dvd_minorDet M _ _
  · refine dvd_gammaMinor M fun I K hI hK ↦ ?_
    have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
    have hK_compl_pos : 0 < Fintype.card {j : Fin 3 // j ∉ K} := by
      rw [Fintype.card_subtype_compl (· ∈ K), Fintype.card_fin, Fintype.card_coe, hK]; omega
    obtain ⟨⟨j, hjK⟩⟩ := Fintype.card_pos_iff.mp hK_compl_pos
    have hK_eq : K = Finset.univ.erase j := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr
        ⟨fun hxj ↦ hjK (hxj ▸ hx), Finset.mem_univ x⟩) ?_
      simp [hK]
    subst hI_univ; subst hK_eq
    rw [minorDet_shiftedPolyMatrix_erase]
    fin_cases j
    · exact EuclideanDomain.gcd_dvd_left _ _
    · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
    · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)

private lemma sq_dvd_shiftMinors_gcd {d a b c : (ZMod 2)[X]} (t : ℕ)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) :
    d ^ 2 ∣ EuclideanDomain.gcd (shiftMinor1 a b c)
      (EuclideanDomain.gcd (shiftMinor2 t a b c) (shiftMinor3 t a b c)) := by
  refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_)
  · rw [shiftMinor1_def, pow_two d, pow_two b]
    exact dvd_add (mul_dvd_mul hb hb) (mul_dvd_mul ha hc)
  · rw [shiftMinor2_def, pow_two d, pow_two c]
    exact dvd_add (mul_dvd_mul ha hb) (dvd_mul_of_dvd_right (mul_dvd_mul hc hc) _)
  · rw [shiftMinor3_def, pow_two d, pow_two a, mul_assoc (X ^ t)]
    exact dvd_add (mul_dvd_mul ha ha) (dvd_mul_of_dvd_right (mul_dvd_mul hb hc) _)

/-- **Section III-B common factor**: if `g = \gcd(a, b, c, x^N + 1)` and at least one shifted minor
`\Delta_i` is nonzero, then `g^2` divides `G_{\min} = \gcd(\Delta_1, \Delta_2, \Delta_3)` and
`F = G_{\min} / g^2` is nonzero with `g^2 F = G_{\min}`. -/
theorem shiftMinors_common_factor {N : ℕ} [NeZero N] (t : ℕ) (a b c : (ZMod 2)[X])
    (hne : shiftMinor1 a b c ≠ 0 ∨ shiftMinor2 t a b c ≠ 0 ∨ shiftMinor3 t a b c ≠ 0) :
    let Δ₁ := shiftMinor1 a b c
    let Δ₂ := shiftMinor2 t a b c
    let Δ₃ := shiftMinor3 t a b c
    let g := EuclideanDomain.gcd a (EuclideanDomain.gcd b (EuclideanDomain.gcd c (polyModulus N)))
    let G_min := EuclideanDomain.gcd Δ₁ (EuclideanDomain.gcd Δ₂ Δ₃)
    let F := G_min / g ^ 2
    g ^ 2 ∣ G_min ∧ F ≠ 0 ∧ g ^ 2 * F = G_min := by
  intro Δ₁ Δ₂ Δ₃ g G_min F
  have hgP : g ∣ polyModulus N := dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (polyModulus_ne_zero N) hgP
  have hg2_G : g ^ 2 ∣ G_min := sq_dvd_shiftMinors_gcd t
    (EuclideanDomain.gcd_dvd_left _ _)
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)))
  have hG0 : G_min ≠ 0 := by
    intro h0
    have h1 : Δ₁ = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _)
    have h2 : Δ₂ = 0 := zero_dvd_iff.mp
      (h0 ▸ dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
    have h3 : Δ₃ = 0 := zero_dvd_iff.mp
      (h0 ▸ dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
    rcases hne with h | h | h <;> contradiction
  have hmul : g ^ 2 * F = G_min := EuclideanDomain.mul_div_cancel' (pow_ne_zero 2 hg0) hg2_G
  exact ⟨hg2_G, fun hF ↦ hG0 (by rw [← hmul, hF, mul_zero]), hmul⟩

private lemma exists_exact_pow_dvd_zmod2 {x p : (ZMod 2)[X]} (hx : x ≠ 0) (hp : Irreducible p) :
    ∃ r : ℕ, p ^ r ∣ x ∧ ¬ (p ^ (r + 1) ∣ x) := by
  induction hx_deg : x.natDegree using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hpx : p ∣ x
    · obtain ⟨x', rfl⟩ := hpx
      have hx'0 : x' ≠ 0 := right_ne_zero_of_mul hx
      have hdeg_lt : x'.natDegree < n := by
        rw [← hx_deg, Polynomial.natDegree_mul hp.ne_zero hx'0]
        have hp_pos : 0 < p.natDegree := Irreducible.natDegree_pos hp
        omega
      obtain ⟨r', hr'1, hr'2⟩ := ih x'.natDegree hdeg_lt hx'0 rfl
      refine ⟨r' + 1, ?_, ?_⟩
      · rw [pow_succ']; exact mul_dvd_mul_left p hr'1
      · rw [pow_succ']; exact fun h ↦ hr'2 ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
    · exact ⟨0, by simp, by simpa using hpx⟩

private lemma eq_of_irreducible_pow_dvd_iff_zmod2 {A B : (ZMod 2)[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∀ (p : (ZMod 2)[X]) (k : ℕ), Irreducible p → (p ^ k ∣ A ↔ p ^ k ∣ B)) :
    A = B := by
  induction hA_deg : A.natDegree using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    by_cases hAu : IsUnit A
    · have hBu : IsUnit B := by
        by_contra hBnu
        obtain ⟨p, hp, hpB⟩ := WfDvdMonoid.exists_irreducible_factor hBnu hB
        exact hp.not_isUnit (isUnit_of_dvd_unit
          (by simpa using (h p 1 hp).mpr (by simpa using hpB)) hAu)
      exact eq_of_dvd_of_dvd_zmod2 hAu.dvd hBu.dvd
    · obtain ⟨p, hp, hpA⟩ := WfDvdMonoid.exists_irreducible_factor hAu hA
      have hpB : p ∣ B := by simpa using (h p 1 hp).mp (by simpa using hpA)
      obtain ⟨A', rfl⟩ := hpA
      obtain ⟨B', rfl⟩ := hpB
      have hA'0 : A' ≠ 0 := right_ne_zero_of_mul hA
      have hB'0 : B' ≠ 0 := right_ne_zero_of_mul hB
      have hdeg_lt : A'.natDegree < n := by
        rw [← hA_deg, Polynomial.natDegree_mul hp.ne_zero hA'0]
        have hp_pos : 0 < p.natDegree := Irreducible.natDegree_pos hp
        omega
      have heq' : A' = B' := ih A'.natDegree hdeg_lt hA'0 hB'0 (fun q k hq ↦ ?_) rfl
      · rw [heq']
      · by_cases hqp : q = p
        · subst hqp
          have h1 := h q (k + 1) hq
          rw [pow_succ', mul_dvd_mul_iff_left hq.ne_zero, mul_dvd_mul_iff_left hq.ne_zero] at h1
          exact h1
        · have hnot_dvd : ¬ (q ∣ p) :=
            fun hdvd ↦ hqp (eq_of_dvd_of_dvd_zmod2 hdvd (hq.dvd_symm hp hdvd))
          have hcop : IsCoprime p (q ^ k) :=
            ((Irreducible.coprime_iff_not_dvd hq).mpr hnot_dvd).symm.pow_right
          have hcop_dvd : ∀ x : (ZMod 2)[X], q ^ k ∣ p * x ↔ q ^ k ∣ x :=
            fun x ↦ ⟨fun hd ↦ hcop.symm.dvd_of_dvd_mul_left hd, fun hd ↦ dvd_mul_of_dvd_right hd p⟩
          have h1 := h q k hq
          rwa [hcop_dvd, hcop_dvd] at h1

private lemma dvd_gcd_iff_zmod2 {x a b : (ZMod 2)[X]} :
    x ∣ EuclideanDomain.gcd a b ↔ x ∣ a ∧ x ∣ b :=
  ⟨fun h ↦ ⟨dvd_trans h (EuclideanDomain.gcd_dvd_left _ _),
      dvd_trans h (EuclideanDomain.gcd_dvd_right _ _)⟩,
    fun ⟨h1, h2⟩ ↦ EuclideanDomain.dvd_gcd h1 h2⟩

private lemma invariantFactor_two_eq_gcd_gF {N : ℕ} [NeZero N]
    {γ₁ G_min g F : (ZMod 2)[X]}
    (hg : g = EuclideanDomain.gcd γ₁ (polyModulus N))
    (hγ₁_sq : γ₁ ^ 2 ∣ G_min) (hmul : g ^ 2 * F = G_min) (hG0 : G_min ≠ 0) :
    EuclideanDomain.gcd (G_min / γ₁) (polyModulus N) =
      EuclideanDomain.gcd (g * F) (polyModulus N) := by
  let P := polyModulus N
  have hP0 : P ≠ 0 := polyModulus_ne_zero N
  have hγ₁_dvd_G : γ₁ ∣ G_min := dvd_trans (dvd_pow_self γ₁ (by decide : 2 ≠ 0)) hγ₁_sq
  have hγ₁0 : γ₁ ≠ 0 := fun h0 ↦ hG0 (zero_dvd_iff.mp (h0 ▸ hγ₁_dvd_G))
  have hγ₁_div : γ₁ * (G_min / γ₁) = G_min := EuclideanDomain.mul_div_cancel' hγ₁0 hγ₁_dvd_G
  have hdvd_quot : γ₁ ∣ G_min / γ₁ := by
    rw [← mul_dvd_mul_iff_left hγ₁0, hγ₁_div, ← sq]; exact hγ₁_sq
  have hgP : g ∣ P := by rw [hg]; exact EuclideanDomain.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hgP
  refine eq_of_irreducible_pow_dvd_iff_zmod2
    (ne_zero_of_dvd_ne_zero hP0 (EuclideanDomain.gcd_dvd_right _ _))
    (ne_zero_of_dvd_ne_zero hP0 (EuclideanDomain.gcd_dvd_right _ _)) fun p k hp ↦ ?_
  rw [dvd_gcd_iff_zmod2, dvd_gcd_iff_zmod2]
  refine and_congr_left fun hkP ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := exists_exact_pow_dvd_zmod2 hγ₁0 hp
  by_cases hkr : k ≤ r
  · have hpk_γ₁ : p ^ k ∣ γ₁ := dvd_trans (pow_dvd_pow p hkr) hr1
    have hpk_g : p ^ k ∣ g := by rw [hg]; exact EuclideanDomain.dvd_gcd hpk_γ₁ hkP
    exact ⟨fun _ ↦ dvd_trans hpk_g (dvd_mul_right g F), fun _ ↦ dvd_trans hpk_γ₁ hdvd_quot⟩
  · have hrg : p ^ r ∣ g := by
      rw [hg]; exact EuclideanDomain.dvd_gcd hr1 (dvd_trans (pow_dvd_pow p (by omega)) hkP)
    have hrg_not : ¬ (p ^ (r + 1) ∣ g) := fun h ↦ hr2
      (dvd_trans h (by rw [hg]; exact EuclideanDomain.gcd_dvd_left _ _))
    obtain ⟨u₁, hu₁⟩ := hr1
    obtain ⟨u₂, hu₂⟩ := hrg
    have hpu₁ : ¬ (p ∣ u₁) := fun ⟨w, hw⟩ ↦ hr2 ⟨w, by rw [hu₁, hw, pow_succ']; ring⟩
    have hpu₂ : ¬ (p ∣ u₂) := fun ⟨w, hw⟩ ↦ hrg_not ⟨w, by rw [hu₂, hw, pow_succ']; ring⟩
    have hrel : u₁ * (G_min / γ₁) = u₂ * (g * F) := by
      apply mul_left_cancel₀ (pow_ne_zero r hp.ne_zero)
      calc
        p ^ r * (u₁ * (G_min / γ₁)) = γ₁ * (G_min / γ₁) := by rw [hu₁]; ring
        _ = G_min := hγ₁_div
        _ = g * (g * F) := by rw [← hmul]; ring
        _ = p ^ r * (u₂ * (g * F)) := by rw [hu₂]; ring
    have hcop₁ : IsCoprime (p ^ k) u₁ :=
      ((Irreducible.coprime_iff_not_dvd hp).mpr hpu₁).pow_left
    have hcop₂ : IsCoprime (p ^ k) u₂ :=
      ((Irreducible.coprime_iff_not_dvd hp).mpr hpu₂).pow_left
    exact ⟨fun h1 ↦ hcop₂.dvd_of_dvd_mul_left (hrel ▸ dvd_mul_of_dvd_right h1 u₁),
      fun h2 ↦ hcop₁.dvd_of_dvd_mul_left (hrel.symm ▸ dvd_mul_of_dvd_right h2 u₂)⟩

private lemma gcd_three_assoc (a b c P : (ZMod 2)[X]) :
    EuclideanDomain.gcd (EuclideanDomain.gcd a (EuclideanDomain.gcd b c)) P =
      EuclideanDomain.gcd a (EuclideanDomain.gcd b (EuclideanDomain.gcd c P)) := by
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_))
    · exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
    · exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _)
        (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
    · exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _)
        (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
    · exact EuclideanDomain.gcd_dvd_right _ _
  · refine EuclideanDomain.dvd_gcd
      (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
        (EuclideanDomain.dvd_gcd
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
            (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)))))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
        (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))

/-- **Dimension formula**: for any
`a, b, c \in \mathbb{F}_2[x]` and `t \in \mathbb{N}` such that at least one minor `\Delta_i` is
nonzero, the CSS code dimension of the shifted `2 \times 3` construction is
`K = \deg g + \deg h + \deg g_1`. -/
theorem shiftedTwoByThree_dimension {N : ℕ} [NeZero N] (t : ℕ) (a b c : (ZMod 2)[X])
    (hne : shiftMinor1 a b c ≠ 0 ∨ shiftMinor2 t a b c ≠ 0 ∨ shiftMinor3 t a b c ≠ 0) :
    let Δ₁ := shiftMinor1 a b c
    let Δ₂ := shiftMinor2 t a b c
    let Δ₃ := shiftMinor3 t a b c
    let g := EuclideanDomain.gcd a (EuclideanDomain.gcd b (EuclideanDomain.gcd c (polyModulus N)))
    let g₁ := EuclideanDomain.gcd Δ₁
      (EuclideanDomain.gcd Δ₂ (EuclideanDomain.gcd Δ₃ (polyModulus N)))
    let G_min := EuclideanDomain.gcd Δ₁ (EuclideanDomain.gcd Δ₂ Δ₃)
    let F := G_min / g ^ 2
    let h := EuclideanDomain.gcd (g * F) (polyModulus N)
    cssDimension N
        (shiftedTwoByThreeCheckX N t (polyQuotMk N a) (polyQuotMk N b) (polyQuotMk N c))
        (shiftedTwoByThreeCheckZ N t (polyQuotMk N a) (polyQuotMk N b) (polyQuotMk N c)) =
      g.natDegree + h.natDegree + g₁.natDegree := by
  intro Δ₁ Δ₂ Δ₃ g g₁ G_min F h
  obtain ⟨_, hF0, hmul⟩ := shiftMinors_common_factor (N := N) t a b c hne
  have hgP : g ∣ polyModulus N := dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (polyModulus_ne_zero N) hgP
  have hG0 : G_min ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (hmul.trans h0) with hg2 | hF
    · exact pow_ne_zero 2 hg0 hg2
    · exact hF0 hF
  let M_X := shiftedPolyMatrix t a b c
  let γ₁ := EuclideanDomain.gcd a (EuclideanDomain.gcd b c)
  have hg_eq : g = EuclideanDomain.gcd γ₁ (polyModulus N) := (gcd_three_assoc a b c _).symm
  have hγ₁_sq : γ₁ ^ 2 ∣ G_min := sq_dvd_shiftMinors_gcd t
    (EuclideanDomain.gcd_dvd_left _ _)
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
  have hd1 : invariantFactor N M_X 1 = g := by
    rw [invariantFactor_def, Nat.sub_self, gammaMinor_zero, EuclideanDomain.div_one,
      gammaMinor_shiftedPolyMatrix_one, ← hg_eq]
  have hd2 : invariantFactor N M_X 2 = h := by
    rw [invariantFactor_def, show 2 - 1 = 1 from rfl, gammaMinor_shiftedPolyMatrix_one,
      gammaMinor_shiftedPolyMatrix_two]
    exact invariantFactor_two_eq_gcd_gF hg_eq hγ₁_sq hmul hG0
  have hrankX : (blockCirculant N
      (shiftedTwoByThreeCheckX N t (polyQuotMk N a) (polyQuotMk N b) (polyQuotMk N c))).rank =
      2 * N - (g.natDegree + h.natDegree) := by
    rw [← rank_blockCirculant_map_polyTranspose, ← shiftedPolyMatrix_map_polyQuotMk,
      rank_blockCirculant_eq N M_X, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hd1, hd2]
  let W : Matrix (Fin 1) (Fin 3) (ZMod 2)[X] :=
    Matrix.of fun _ j ↦ if j = 0 then Δ₁ else if j = 1 then Δ₂ else Δ₃
  have hW1 : gammaMinor W 1 = G_min := by
    refine (gammaMinor_one_eq_of_row_zero W (by decide) fun _ l ↦ ?_).trans rfl
    fin_cases l <;> simp only [W, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
    · exact EuclideanDomain.gcd_dvd_left _ _
    · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
    · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have hrankZ : (blockCirculant N
      (shiftedTwoByThreeCheckZ N t (polyQuotMk N a) (polyQuotMk N b) (polyQuotMk N c))).rank =
      N - g₁.natDegree := by
    rw [shiftedTwoByThreeCheckZ_mk, rank_blockCirculant_eq N W, one_mul, Finset.Icc_self,
      Finset.sum_singleton, invariantFactor_def, Nat.sub_self, gammaMinor_zero,
      EuclideanDomain.div_one, hW1, gcd_three_assoc]
  have hg_le : g.natDegree ≤ N :=
    (Polynomial.natDegree_le_of_dvd hgP (polyModulus_ne_zero N)).trans_eq (natDegree_polyModulus N)
  have hh_le : h.natDegree ≤ N :=
    (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right _ _)
      (polyModulus_ne_zero N)).trans_eq (natDegree_polyModulus N)
  have hg₁_le : g₁.natDegree ≤ N :=
    (Polynomial.natDegree_le_of_dvd (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
      (polyModulus_ne_zero N)).trans_eq (natDegree_polyModulus N)
  rw [cssDimension_eq_sub_rank, Fintype.card_fin, hrankX, hrankZ]
  omega

/-- **Odd-`N` dimension formula**: when `N` is odd
and at least one shifted minor `\Delta_i` is nonzero, `x^N + 1` is squarefree so `h = g_1`,
`g \mid g_1`, and `K = \deg g + 2 \deg g_1 = 3 \deg g + 2 \deg f` where `f = g_1 / g`. -/
theorem shiftedTwoByThree_dimension_of_odd {N : ℕ} [NeZero N] (hN : Odd N) (t : ℕ)
    (a b c : (ZMod 2)[X])
    (hne : shiftMinor1 a b c ≠ 0 ∨ shiftMinor2 t a b c ≠ 0 ∨ shiftMinor3 t a b c ≠ 0) :
    let Δ₁ := shiftMinor1 a b c
    let Δ₂ := shiftMinor2 t a b c
    let Δ₃ := shiftMinor3 t a b c
    let g := EuclideanDomain.gcd a (EuclideanDomain.gcd b (EuclideanDomain.gcd c (polyModulus N)))
    let g₁ := EuclideanDomain.gcd Δ₁
      (EuclideanDomain.gcd Δ₂ (EuclideanDomain.gcd Δ₃ (polyModulus N)))
    let G_min := EuclideanDomain.gcd Δ₁ (EuclideanDomain.gcd Δ₂ Δ₃)
    let F := G_min / g ^ 2
    let h := EuclideanDomain.gcd (g * F) (polyModulus N)
    let f := g₁ / g
    let K := cssDimension N
      (shiftedTwoByThreeCheckX N t (polyQuotMk N a) (polyQuotMk N b) (polyQuotMk N c))
      (shiftedTwoByThreeCheckZ N t (polyQuotMk N a) (polyQuotMk N b) (polyQuotMk N c))
    h = g₁ ∧ g ∣ g₁ ∧ K = g.natDegree + 2 * g₁.natDegree ∧
      K = 3 * g.natDegree + 2 * f.natDegree := by
  intro Δ₁ Δ₂ Δ₃ g g₁ G_min F h f K
  obtain ⟨hg2_G, _, hmul⟩ := shiftMinors_common_factor (N := N) t a b c hne
  have hgP : g ∣ polyModulus N := dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
    (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (polyModulus_ne_zero N) hgP
  have hg₁_eq : g₁ = EuclideanDomain.gcd G_min (polyModulus N) := (gcd_three_assoc Δ₁ Δ₂ Δ₃ _).symm
  have hg₁P : g₁ ∣ polyModulus N := by rw [hg₁_eq]; exact EuclideanDomain.gcd_dvd_right _ _
  have hg₁0 : g₁ ≠ 0 := ne_zero_of_dvd_ne_zero (polyModulus_ne_zero N) hg₁P
  have hg_dvd_g₁ : g ∣ g₁ := by
    rw [hg₁_eq]
    exact EuclideanDomain.dvd_gcd (dvd_trans (dvd_pow_self g (by decide : 2 ≠ 0)) hg2_G) hgP
  have hgf_eq : g * f = g₁ := EuclideanDomain.mul_div_cancel' hg0 hg_dvd_g₁
  have hsq : Squarefree (polyModulus N) := squarefree_polyModulus_of_odd hN
  have hh_eq : h = g₁ := by
    refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
    · rw [hg₁_eq]
      refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right (g * F) (polyModulus N))
      rw [show G_min = g ^ 2 * F from hmul.symm, sq g, mul_assoc]
      exact dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left (g * F) (polyModulus N)) g
    · refine EuclideanDomain.dvd_gcd ?_ hg₁P
      have hcop : IsCoprime g f := by
        let d := EuclideanDomain.gcd g f
        have hd1 : d = 1 := eq_of_dvd_of_dvd_zmod2
          (hsq d (dvd_trans (mul_dvd_mul (EuclideanDomain.gcd_dvd_left g f)
            (EuclideanDomain.gcd_dvd_right g f)) (hgf_eq ▸ hg₁P))).dvd (one_dvd _)
        refine ⟨EuclideanDomain.gcdA g f, EuclideanDomain.gcdB g f, ?_⟩
        calc EuclideanDomain.gcdA g f * g + EuclideanDomain.gcdB g f * f
            = g * EuclideanDomain.gcdA g f + f * EuclideanDomain.gcdB g f := by ring
          _ = d := (EuclideanDomain.gcd_eq_gcd_ab g f).symm
          _ = 1 := hd1
      have hf_dvd_gF : f ∣ g * F := by
        have h1 : g * f ∣ g * (g * F) := by
          rw [hgf_eq, ← mul_assoc, ← sq g, hmul, hg₁_eq]
          exact EuclideanDomain.gcd_dvd_left _ _
        exact (mul_dvd_mul_iff_left hg0).mp h1
      rw [← hgf_eq]
      exact hcop.mul_dvd (dvd_mul_right g F) hf_dvd_gF
  have hK : K = g.natDegree + h.natDegree + g₁.natDegree :=
    shiftedTwoByThree_dimension t a b c hne
  have hf0 : f ≠ 0 := fun hf ↦ hg₁0 (by rw [← hgf_eq, hf, mul_zero])
  have hdeg_g₁ : g₁.natDegree = g.natDegree + f.natDegree := by
    rw [← hgf_eq, Polynomial.natDegree_mul hg0 hf0]
  refine ⟨hh_eq, hg_dvd_g₁, ?_, ?_⟩
  · rw [hK, hh_eq]; omega
  · rw [hK, hh_eq, hdeg_g₁]; omega

end Papers.arxiv_2610_19459
