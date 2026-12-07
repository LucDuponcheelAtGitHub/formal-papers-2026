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

public import Papers.arxiv_2610_19459.TableExamples

import Mathlib.Algebra.Field.ZMod

/-!
# Constructed Quantum LDPC Codes in Section IV: Examples 12 and 13

This module formalizes the two large constructed quantum LDPC codes in Section IV of Nourozi,
Smarandache, and Mitchell, *Quantum LDPC Codes from Polynomial Minors* (`arXiv:2610.19459v1`):

1. **Section IV-A — Example 13 (`[[255, 80, 12]]`, `N = 85`, `t = 0`)**: defining polynomials
   `a(x), b(x), c(x)`, entry gcd `g(x)` of degree `24`, minor gcd
   `g₁(x) = g(x) f(x)` of degree `28` with `f(x) = 1 + x + x^2 + x^3 + x^4`, residue congruences
   `b = x^5 a` in `R_85` and `a ≡ b ≡ c ≡ x + x^3 (mod f)`, exact ranks
   `rank H_X = 118`, `rank H_Z = 57`, code dimension `K = 80`, row weights `w_X = 22`,
   `w_Z = 61`, the explicit weight-`12` X-type logical operator establishing `d_X ≤ 12`, the
   all-ones vector in `row(H_Z)` forcing even weights in `ker(H_Z)`, and pairwise distinctness
   of all `255` cyclic columns of `H_Z` ruling out weight-`2` codewords in `ker(H_Z)`.
2. **Section IV-B — Example 12 (`[[189, 58, 10]]`, `N = 63`, `t = 0`)**: defining polynomials
   `a(x), b(x), c(x)`, entry gcd `g(x)` of degree `18`, minor gcd
   `g₁(x) = g(x) f(x)` of degree `20` with `f(x) = 1 + x + x^2`, residue congruences
   `a ≡ 1`, `b ≡ x^2`, `c ≡ x (mod f)`, exact ranks `rank H_X = 88`, `rank H_Z = 43`, code
   dimension `K = 58`, row weights `w_X = 16`, `w_Z = 63`, the explicit weight-`10` X-type
   logical operator (`d_X ≤ 10`), the all-ones vector in `row(H_Z)`, and the explicit weight-`12`
   Z-type logical operator (`d_Z ≤ 12`).

## Main declarations

* `Papers.arxiv_2610_19459.ex13A`, `Papers.arxiv_2610_19459.ex13B`,
  `Papers.arxiv_2610_19459.ex13C`, `Papers.arxiv_2610_19459.ex13G`,
  `Papers.arxiv_2610_19459.ex13F`, `Papers.arxiv_2610_19459.ex13HX`,
  `Papers.arxiv_2610_19459.ex13HZ`, `Papers.arxiv_2610_19459.ex13L1`,
  `Papers.arxiv_2610_19459.ex13L3`, & `Papers.arxiv_2610_19459.ex13LogicalVecX`:
  polynomials, parity-check matrices, and logical operator of Example 13.
* `Papers.arxiv_2610_19459.ex13_gcds`, `Papers.arxiv_2610_19459.ex13_residues`,
  `Papers.arxiv_2610_19459.ex13_ranks_dimension_weights`,
  `Papers.arxiv_2610_19459.ex13_logicalX_spec`, &
  `Papers.arxiv_2610_19459.ex13_allOnes_and_no_weight_two`: verified algebraic and coding
  properties of Example 13 (`[[255, 80, 12]]`).
* `Papers.arxiv_2610_19459.ex12A`, `Papers.arxiv_2610_19459.ex12B`,
  `Papers.arxiv_2610_19459.ex12C`, `Papers.arxiv_2610_19459.ex12G`,
  `Papers.arxiv_2610_19459.ex12F`, `Papers.arxiv_2610_19459.ex12HX`,
  `Papers.arxiv_2610_19459.ex12HZ`, `Papers.arxiv_2610_19459.ex12LogicalVecX`, &
  `Papers.arxiv_2610_19459.ex12LogicalVecZ`: polynomials, parity-check matrices, and logical
  operators of Example 12.
* `Papers.arxiv_2610_19459.ex12_gcds`, `Papers.arxiv_2610_19459.ex12_residues`,
  `Papers.arxiv_2610_19459.ex12_ranks_dimension_weights`, &
  `Papers.arxiv_2610_19459.ex12_logical_operators_and_allOnes`: verified algebraic and coding
  properties of Example 12 (`[[189, 58, 10]]`).

## Source correspondence

* `Minors-Code-latest.tex` (`arXiv:2610.19459v1`), Section IV-A
  (Example 13, lines 397–453) and Section IV-B (Example 12, lines 512–538).

## Formalization Notes

None.
-/

public section

open Polynomial Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2610_19459

/-! ### 1. Section IV-A: Example 13 (`[[255, 80, 12]]`) -/

/-- Polynomial `a(x)` of Example 13 (`[[255, 80, 12]]`). -/
noncomputable def ex13A : (ZMod 2)[X] := bpoly 53893266538497

/-- Polynomial `b(x)` of Example 13 (`[[255, 80, 12]]`). -/
noncomputable def ex13B : (ZMod 2)[X] := bpoly 1724584529231904

/-- Polynomial `c(x)` of Example 13 (`[[255, 80, 12]]`). -/
noncomputable def ex13C : (ZMod 2)[X] := bpoly 19361739509355332459560962

/-- Common entry divisor `g(x)` of degree `24` in Example 13 (lines 404–405). -/
noncomputable def ex13G : (ZMod 2)[X] := bpoly 23315577

/-- Additional minor factor `f(x) = 1 + X + X^2 + X^3 + X^4` in Example 13 (line 408). -/
noncomputable def ex13F : (ZMod 2)[X] := bpoly 31

/-- Parity-check matrix `H_X` of Example 13 (`N = 85`, `t = 0`). -/
noncomputable def ex13HX : Matrix (Fin 2) (Fin 3) (PolyQuotRing 85) :=
  shiftedTwoByThreeHX 85 0 ex13A ex13B ex13C

/-- Parity-check matrix `H_Z` of Example 13 (`N = 85`, `t = 0`, `q = 1`). -/
noncomputable def ex13HZ : Matrix (Fin 1) (Fin 3) (PolyQuotRing 85) :=
  shiftedTwoByThreeHZ 85 0 1 ex13A ex13B ex13C

/-- First block `ℓ₁(x)` of the explicit weight-`12` X-type logical operator in Example 13
(line 431). -/
noncomputable def ex13L1 : (ZMod 2)[X] := bpoly 4631989050390102017

/-- Third block `ℓ₃(x)` of the explicit weight-`12` X-type logical operator in Example 13
(line 432). -/
noncomputable def ex13L3 : (ZMod 2)[X] := bpoly 1152921505177337856

/-- Explicit weight-`12` X-type logical operator `ℓ_X = (ℓ₁, 0, ℓ₃)` in Example 13 (line 427). -/
noncomputable def ex13LogicalVecX : Fin 3 × Fin 85 → ZMod 2 :=
  bword3 85 4631989050390102017 0 1152921505177337856

/-- Bitmask certificate data for Section IV-A Example 13 (`[[255, 80, 12]]`). -/
def ex13Spec : CodeSpec where
  N := 85; t := 0; a := 53893266538497; b := 1724584529231904; c := 19361739509355332459560962
  ct := 19361739509355332459560962; q := 1; g := 23315577; g₁ := 453589303
  d1Raw := 1042802122131829070129934876126212260866
  d2Raw := 374144775969995454315926063202481889526202457128996
  d3Raw := 33369667958962629371689930027163996651585
  qd1Raw := 33303322863920367933915139
  qd2Raw := 14592121664482173981296037
  qd3Raw := 29656618311462886462227538
  d₁ := 33303322863920367933915139; d₂ := 14592121664482173981296037
  d₃ := 29656618311462886462227538
  qd₁ := 33303322863920367933915139; qd₂ := 14592121664482173981296037
  qd₃ := 29656618311462886462227538
  γ₁ := 23315577; γ₂ := 129288257888055441; q₂ := 6937958441; QQuot := 256499291973438507
  gQuots := (3688249, 118023968, 1663128088962436722, 3324414327809263417)
  gBez := (541536550640696275, 0, 589781, 0)
  g1Quots := (2953575051850197759423472088150, 2480706630841326836225019149038266675934668,
    94514401608312441397864539899627, 256499291973438507)
  g1Bez := (27165004255149970102392575253890008774634317123801961472478417548586062176,
    27433798897710734117454269124927711801371939493929901723151168, 139005912568682924, 191622235)
  g1qQuots := (76091851256288381, 41595486999243623, 84070164161657894, 256499291973438507)
  g1qBez := (23568438871310531, 50774887984032090, 0, 0)
  γ₁Quots := (3688249, 118023968, 1663128088962436722); γ₁Bez := (541536550640696275, 0, 589781)
  γ₂Quots := (13469638239735970137890, 9066932303582241707709749736027236,
    431028424340934742132177)
  γ₂Bez := (200198056019570329693248034369264302805054273197068489992,
    556901822879687422064016586048665633434502960, 1)
  q2Quots := (19, 256499291973438507); q2Bez := (136616647616150247, 8); copBez := (1, 0)

private lemma ex13Spec_check : ex13Spec.Check :=
  (CodeSpec.checkBool_iff ex13Spec).mp (by decide +kernel)

/-- Example 13 entry gcd `g = gcd(a, b, c, X^85 + 1)` of degree `24`, minor gcd
`g₁ = gcd(Δ₁, Δ₂, Δ₃, X^85 + 1) = g * f` of degree `28`, and `deg f = 4`. -/
theorem ex13_gcds :
    EuclideanDomain.gcd ex13A
      (EuclideanDomain.gcd ex13B (EuclideanDomain.gcd ex13C (polyModulus 85))) = ex13G ∧
    ex13G.natDegree = 24 ∧
    EuclideanDomain.gcd (shiftMinor1 ex13A ex13B ex13C)
      (EuclideanDomain.gcd (shiftMinor2 0 ex13A ex13B ex13C)
        (EuclideanDomain.gcd (shiftMinor3 0 ex13A ex13B ex13C) (polyModulus 85))) =
      ex13G * ex13F ∧
    ex13F.natDegree = 4 ∧
    (ex13G * ex13F).natDegree = 28 := by
  obtain ⟨hg, hdeg_g, hg1, hdeg_g1, _, _, _, _, _, _, _⟩ := ex13Spec.holds ex13Spec_check
  have hgf : ex13G * ex13F = bpoly 453589303 := by
    rw [ex13G, ex13F, ← bpoly_mul, ← bmulAcc8_eq_bmul (k := 4) (by decide)]
    congr 1
  refine ⟨hg, ?_, ?_, ?_, ?_⟩
  · rw [ex13G]; exact hdeg_g
  · rw [hgf]; exact hg1
  · rw [ex13F, natDegree_bpoly (by decide)]; decide +kernel
  · rw [hgf, natDegree_bpoly (by decide)]; decide +kernel

/-- Example 13 residue relations: `b = X^5 a` in `R_85` and
`a ≡ b ≡ c ≡ X + X^3 (mod f)`. -/
theorem ex13_residues :
    polyQuotMk 85 ex13B = polyQuotMk 85 (X ^ 5 * ex13A) ∧
      ex13F ∣ ex13A - (X + X ^ 3) ∧
      ex13F ∣ ex13B - (X + X ^ 3) ∧
      ex13F ∣ ex13C - (X + X ^ 3) := by
  have hres : X + X ^ 3 = bpoly 10 := by
    rw [show (10 : ℕ) = (1 <<< 1) ^^^ (1 <<< 3) by decide,
      bpoly_xor, bpoly_one_shiftLeft, bpoly_one_shiftLeft, pow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex13A, ex13B, ← bpoly_shiftLeft, ← polyQuotMk_bremModN8 85 (53893266538497 <<< 5)]
    exact congrArg (fun m ↦ polyQuotMk 85 (bpoly m)) (by decide +kernel)
  · rw [hres, ex13A, ex13F, CharTwo.sub_eq_add, ← bpoly_xor]
    refine ⟨bpoly 2800320313277, ?_⟩
    rw [← bpoly_mul, ← bmulAcc8_eq_bmul (k := 1) (by decide)]; congr 1
  · rw [hres, ex13B, ex13F, CharTwo.sub_eq_add, ← bpoly_xor]
    refine ⟨bpoly 89610250024894, ?_⟩
    rw [← bpoly_mul, ← bmulAcc8_eq_bmul (k := 1) (by decide)]; congr 1
  · rw [hres, ex13C, ex13F, CharTwo.sub_eq_add, ← bpoly_xor]
    refine ⟨bpoly 1870060694073908052910872, ?_⟩
    rw [← bpoly_mul, ← bmulAcc8_eq_bmul (k := 1) (by decide)]; congr 1

/-- Example 13 exact ranks `rank H_X = 118`, `rank H_Z = 57`, code dimension `K = 80` (length
`3 * 85 = 255`), and row weights `w_X = 22` and `w_Z = 61`. -/
theorem ex13_ranks_dimension_weights :
    (blockCirculant 85 ex13HX).rank = 118 ∧
      (blockCirculant 85 ex13HZ).rank = 57 ∧
      cssDimension 85 ex13HX ex13HZ = 80 ∧
      (∀ r, hammingNorm ((blockCirculant 85 ex13HX).row r) = 22) ∧
      (∀ r, hammingNorm ((blockCirculant 85 ex13HZ).row r) = 61) := by
  obtain ⟨_, _, _, _, hrkX, hrkZ, hdim, hwtX, hwtZ, _, _⟩ := ex13Spec.holds ex13Spec_check
  simp only [ex13Spec, bpoly_one] at hrkX hrkZ hdim hwtX hwtZ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ex13HX, ex13A, ex13B, ex13C]; exact hrkX.trans (by decide)
  · rw [ex13HZ, ex13A, ex13B, ex13C]; exact hrkZ.trans (by decide)
  · rw [ex13HX, ex13HZ, ex13A, ex13B, ex13C]; exact hdim.trans (by decide)
  · intro r
    rw [ex13HX, ex13A, ex13B, ex13C]
    exact (hwtX r).trans (by
      rw [← bpopCountAcc8_eq_bpopCount (k := 11) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 11) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 11) (by decide)]
      decide +kernel)
  · intro r
    rw [ex13HZ, ex13A, ex13B, ex13C]
    exact (hwtZ r).trans (by
      rw [← bpopCountAcc8_eq_bpopCount (k := 11) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 11) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 11) (by decide)]
      decide +kernel)

private lemma ex13HZ_entry (j : Fin 3) :
    ex13HZ 0 j = polyQuotMk 85 (bpoly (match j with
      | 0 => 33303322863920367933915139
      | 1 => 14592121664482173981296037
      | 2 => 29656618311462886462227538)) := by
  fin_cases j <;>
    · simp only [ex13HZ, shiftedTwoByThreeHZ_apply, ex13A, ex13B, ex13C,
        one_mul, shiftMinor1_def, shiftMinor2_def, shiftMinor3_def, pow_zero,
        ← bpoly_mul, ← bpoly_xor, sq, map_one]
      rw [← bmulAcc8_eq_bmul (k := 11) (by decide), ← bmulAcc8_eq_bmul (k := 11) (by decide),
        ← polyQuotMk_bremModN8 85]
      exact congrArg (fun m ↦ polyQuotMk 85 (bpoly m)) (by decide +kernel)

/-- Example 13 explicit X-type logical operator `ℓ_X` has weight `12` and lies in
`ker H_Z \ row H_X`, establishing `cssDistX 85 ex13HX ex13HZ ≤ 12`. -/
theorem ex13_logicalX_spec :
    hammingNorm ex13LogicalVecX = 12 ∧
      ex13LogicalVecX ∈ (blockCirculant 85 ex13HZ).checkedBy ∧
      ex13LogicalVecX ∉ (blockCirculant 85 ex13HX).generatedBy ∧
      cssDistX 85 ex13HX ex13HZ ≤ 12 := by
  have hb0 : bpopCount 0 = 0 := by
    rw [← bpopCountAcc8_eq_bpopCount (k := 1) (by decide)]; decide
  have hwt : hammingNorm ex13LogicalVecX = 12 := by
    rw [ex13LogicalVecX, hammingNorm_bword3 (by decide) (by decide) (by decide), hb0,
      ← bpopCountAcc8_eq_bpopCount (k := 11) (by decide),
      ← bpopCountAcc8_eq_bpopCount (k := 11) (by decide)]
    decide +kernel
  have hmat : ex13HZ = Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦
      match j with
      | 0 => polyQuotMk 85 (bpoly 33303322863920367933915139)
      | 1 => polyQuotMk 85 (bpoly 14592121664482173981296037)
      | 2 => polyQuotMk 85 (bpoly 29656618311462886462227538) := by
    ext i j; fin_cases i; fin_cases j <;> exact ex13HZ_entry _
  have hinZ : ex13LogicalVecX ∈ (blockCirculant 85 ex13HZ).checkedBy := by
    rw [hmat]
    refine (mem_checkedBy_oneRow_iff 85 _ _ _ _).mpr ?_
    simp only [ex13LogicalVecX, bword3_poly,
      polyTranspose_mk_bpoly (by decide : 33303322863920367933915139 < 2 ^ 85),
      polyTranspose_mk_bpoly (by decide : 14592121664482173981296037 < 2 ^ 85),
      polyTranspose_mk_bpoly (by decide : 29656618311462886462227538 < 2 ^ 85),
      ← map_mul, ← map_add, ← bpoly_mul, ← bpoly_xor]
    rw [← bmulAcc8_eq_bmul (k := 11) (by decide), ← bmulAcc8_eq_bmul (k := 11) (by decide),
      ← bmulAcc8_eq_bmul (k := 11) (by decide),
      ← polyQuotMk_bremModN8 85, ← map_zero (polyQuotMk 85), ← bpoly_zero]
    exact congrArg (fun m ↦ polyQuotMk 85 (bpoly m)) (by decide +kernel)
  have h00 : polyTranspose 85 (ex13HX 0 0) = polyQuotMk 85 ex13A := by
    rw [ex13HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 85 _
  have h01 : polyTranspose 85 (ex13HX 0 1) = polyQuotMk 85 ex13B := by
    rw [ex13HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 85 _
  have h02 : polyTranspose 85 (ex13HX 0 2) = polyQuotMk 85 ex13C := by
    rw [ex13HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 85 _
  have h10 : polyTranspose 85 (ex13HX 1 0) = polyQuotMk 85 (X ^ 0 * ex13C) := by
    rw [ex13HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 85 _
  have h11 : polyTranspose 85 (ex13HX 1 1) = polyQuotMk 85 ex13A := by
    rw [ex13HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 85 _
  have h12 : polyTranspose 85 (ex13HX 1 2) = polyQuotMk 85 ex13B := by
    rw [ex13HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 85 _
  let wDual := bword3 85 1662273001970115115220994
    16426986319167947972542464 34052281867518213078646784
  have hwDual_ker : wDual ∈ (blockCirculant 85 ex13HX).checkedBy := by
    rw [mem_checkedBy_twoRow_iff]
    simp only [wDual, bword3_poly, h00, h01, h02, h10, h11, h12,
      ex13A, ex13B, ex13C, pow_zero, one_mul,
      ← map_mul, ← map_add, ← bpoly_mul, ← bpoly_xor]
    constructor <;>
      · rw [← bmulAcc8_eq_bmul (k := 11) (by decide), ← bmulAcc8_eq_bmul (k := 11) (by decide),
          ← bmulAcc8_eq_bmul (k := 11) (by decide),
          ← polyQuotMk_bremModN8 85, ← map_zero (polyQuotMk 85), ← bpoly_zero]
        exact congrArg (fun m ↦ polyQuotMk 85 (bpoly m)) (by decide +kernel)
  have hnotX : ex13LogicalVecX ∉ (blockCirculant 85 ex13HX).generatedBy :=
    notMem_generatedBy_of_dual _ hwDual_ker (by
      rw [ex13LogicalVecX, dotProduct_bword3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 11) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 11) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 11) (by decide)]
      decide +kernel)
  exact ⟨hwt, hinZ, hnotX, hwt ▸ cssDistX_le 85 hinZ hnotX⟩

/-- Example 13 all-ones vector lies in `row(H_Z)`, so every codeword in `ker(H_Z)` has even
Hamming weight, and no codeword in `ker(H_Z)` has Hamming weight `2` (all `255` columns of `H_Z`
are nonzero and pairwise distinct). -/
theorem ex13_allOnes_and_no_weight_two :
    (fun _ : Fin 3 × Fin 85 ↦ (1 : ZMod 2)) ∈ (blockCirculant 85 ex13HZ).generatedBy ∧
      (∀ u ∈ (blockCirculant 85 ex13HZ).checkedBy, Even (hammingNorm u)) ∧
      (∀ u ∈ (blockCirculant 85 ex13HZ).checkedBy, hammingNorm u ≠ 2) := by
  have hmat : ex13HZ = Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦
      match j with
      | 0 => polyQuotMk 85 (bpoly 33303322863920367933915139)
      | 1 => polyQuotMk 85 (bpoly 14592121664482173981296037)
      | 2 => polyQuotMk 85 (bpoly 29656618311462886462227538) := by
    ext i j; fin_cases i; fin_cases j <;> exact ex13HZ_entry _
  have hall :
      (fun _ : Fin 3 × Fin 85 ↦ (1 : ZMod 2)) ∈ (blockCirculant 85 ex13HZ).generatedBy := by
    rw [hmat, bword3_allOnes 85 (by decide : 38685626227668133590597631 = 2 ^ 85 - 1)]
    refine mem_generatedBy_oneRow_of_mul 85 _ _ _ _
      (polyQuotMk 85 (bpoly 38685626227668133590597631)) ?_ ?_ ?_ <;>
      · simp only [bword3_poly, ← map_mul, ← bpoly_mul]
        rw [← bmulAcc8_eq_bmul (k := 11) (by decide), ← polyQuotMk_bremModN8 85]
        conv_rhs => rw [← polyQuotMk_bremModN8 85]
        exact congrArg (fun m ↦ polyQuotMk 85 (bpoly m)) (by decide +kernel)
  refine ⟨hall, fun _ hu ↦ even_hammingNorm_of_allOnes_mem_generatedBy _ hall hu, ?_⟩
  let d : Fin 3 → ℕ := fun j ↦ match j with
    | 0 => 33303322863920367933915139
    | 1 => 14592121664482173981296037
    | 2 => 29656618311462886462227538
  refine notMem_checkedBy_weight_two_of_cyclic_distinct 85 ex13HZ d
    (fun j ↦ by fin_cases j <;> decide) ex13HZ_entry ?_
  intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> decide +kernel

/-! ### 2. Section IV-B: Example 12 (`[[189, 58, 10]]`) -/

/-- Polynomial `a(x)` of Example 12 (`[[189, 58, 10]]`). -/
noncomputable def ex12A : (ZMod 2)[X] := bpoly 4450659991584

/-- Polynomial `b(x)` of Example 12 (`[[189, 58, 10]]`). -/
noncomputable def ex12B : (ZMod 2)[X] := bpoly 144255925572763648

/-- Polynomial `c(x)` of Example 12 (`[[189, 58, 10]]`). -/
noncomputable def ex12C : (ZMod 2)[X] := bpoly 42784196460020240

/-- Common entry divisor `g(x)` of degree `18` in Example 12 (lines 515–516). -/
noncomputable def ex12G : (ZMod 2)[X] := bpoly 386505

/-- Additional minor factor `f(x) = 1 + X + X^2` in Example 12 (line 517). -/
noncomputable def ex12F : (ZMod 2)[X] := bpoly 7

/-- Parity-check matrix `H_X` of Example 12 (`N = 63`, `t = 0`). -/
noncomputable def ex12HX : Matrix (Fin 2) (Fin 3) (PolyQuotRing 63) :=
  shiftedTwoByThreeHX 63 0 ex12A ex12B ex12C

/-- Parity-check matrix `H_Z` of Example 12 (`N = 63`, `t = 0`, `q = 1`). -/
noncomputable def ex12HZ : Matrix (Fin 1) (Fin 3) (PolyQuotRing 63) :=
  shiftedTwoByThreeHZ 63 0 1 ex12A ex12B ex12C

/-- Explicit weight-`10` X-type logical operator with support
`{16, 78, 93, 97, 110, 115, 131, 136, 166, 185}` in Example 12 (line 531). -/
noncomputable def ex12LogicalVecX : Fin 3 × Fin 63 → ZMod 2 :=
  bword3 63 65536 4644355369369600 576461851815052320

/-- Explicit weight-`12` Z-type logical operator with support
`{126, 132, 135, 138, 147, 153, 156, 159, 168, 174, 177, 180}` in Example 12 (line 533). -/
noncomputable def ex12LogicalVecZ : Fin 3 × Fin 63 → ZMod 2 :=
  bword3 63 0 0 20552081146384961

/-- Bitmask certificate data for Section IV-B Example 12 (`[[189, 58, 10]]`). -/
def ex12Spec : CodeSpec where
  N := 63; t := 0; a := 4450659991584; b := 144255925572763648; c := 42784196460020240
  ct := 42784196460020240; q := 1; g := 386505; g₁ := 1685887
  d1Raw := 20769357812896381263841251895034368
  d2Raw := 1324069260714766816312970041360640
  d3Raw := 6171873879568368634388980957709312
  qd1Raw := 1369120967211368544
  qd2Raw := 5489364119294855430
  qd3Raw := 3533743085270376016
  d₁ := 1369120967211368544; d₂ := 5489364119294855430; d₃ := 3533743085270376016
  qd₁ := 1369120967211368544; qd₂ := 5489364119294855430; qd₃ := 3533743085270376016
  γ₁ := 6184080; γ₂ := 130483097814784; q₂ := 26974192; QQuot := 16583289248899
  gQuots := (23654688, 779542233088, 180666657424, 49938917742473)
  gBez := (1009770052183351595813618658701232, 30687880649874200179980596720, 22415758251708, 9)
  g1Quots := (37342468882503190409983411712, 2345147403994888748159501056,
    8678671619835850039583443968, 16583289248899)
  g1Bez := (16890516764158812377471736342090715607571903876860,
    272835019554341364743748655664142934122163367739738, 2775458355998, 28205951)
  g1qQuots := (1927842656416, 7696695889930, 2443938122480, 16583289248899)
  g1qBez := (537666046440375915209680694454625981, 134608363048135763515160267473305493,
    18963005285766, 1)
  γ₁Quots := (1478418, 48721389568, 11291666089)
  γ₁Bez := (72591443332519486196, 2206970708533316, 1)
  γ₂Quots := (492332079141116241654, 30855670655558802459, 112039264946959923308)
  γ₂Bez := (6603426105968903323098131636588928674,
    103698283666101849586361110358456885255, 1)
  q2Quots := (16, 16583289248899); q2Bez := (5893643006777, 15); copBez := (1, 0)

private lemma ex12Spec_check : ex12Spec.Check :=
  (CodeSpec.checkBool_iff ex12Spec).mp (by decide +kernel)

/-- Example 12 entry gcd `g = gcd(a, b, c, X^63 + 1)` of degree `18`, minor gcd
`g₁ = gcd(Δ₁, Δ₂, Δ₃, X^63 + 1) = g * f` of degree `20`, and `deg f = 2`. -/
theorem ex12_gcds :
    EuclideanDomain.gcd ex12A
      (EuclideanDomain.gcd ex12B (EuclideanDomain.gcd ex12C (polyModulus 63))) = ex12G ∧
    ex12G.natDegree = 18 ∧
    EuclideanDomain.gcd (shiftMinor1 ex12A ex12B ex12C)
      (EuclideanDomain.gcd (shiftMinor2 0 ex12A ex12B ex12C)
        (EuclideanDomain.gcd (shiftMinor3 0 ex12A ex12B ex12C) (polyModulus 63))) =
      ex12G * ex12F ∧
    ex12F.natDegree = 2 ∧
    (ex12G * ex12F).natDegree = 20 := by
  obtain ⟨hg, hdeg_g, hg1, hdeg_g1, _, _, _, _, _, _, _⟩ := ex12Spec.holds ex12Spec_check
  have hgf : ex12G * ex12F = bpoly 1685887 := by
    rw [ex12G, ex12F, ← bpoly_mul, ← bmulAcc8_eq_bmul (k := 3) (by decide)]
    congr 1
  refine ⟨hg, ?_, ?_, ?_, ?_⟩
  · rw [ex12G]; exact hdeg_g
  · rw [hgf]; exact hg1
  · rw [ex12F, natDegree_bpoly (by decide)]; decide +kernel
  · rw [hgf, natDegree_bpoly (by decide)]; decide +kernel

/-- Example 12 residue congruences (line 521): `a ≡ 1`, `b ≡ X^2`, `c ≡ X (mod f)`. -/
theorem ex12_residues :
    ex12F ∣ ex12A - 1 ∧ ex12F ∣ ex12B - X ^ 2 ∧ ex12F ∣ ex12C - X := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ex12A, ex12F, ← bpoly_one, CharTwo.sub_eq_add, ← bpoly_xor]
    refine ⟨bpoly 1873065897403, ?_⟩
    rw [← bpoly_mul, ← bmulAcc8_eq_bmul (k := 1) (by decide)]; congr 1
  · rw [ex12B, ex12F, ← bpoly_one_shiftLeft 2, CharTwo.sub_eq_add, ← bpoly_xor]
    refine ⟨bpoly 61743546678205292, ?_⟩
    rw [← bpoly_mul, ← bmulAcc8_eq_bmul (k := 1) (by decide)]; congr 1
  · rw [ex12C, ex12F, ← pow_one (X : (ZMod 2)[X]), ← bpoly_one_shiftLeft 1,
      CharTwo.sub_eq_add, ← bpoly_xor]
    refine ⟨bpoly 14475855945119238, ?_⟩
    rw [← bpoly_mul, ← bmulAcc8_eq_bmul (k := 1) (by decide)]; congr 1

/-- Example 12 exact ranks `rank H_X = 88`, `rank H_Z = 43`, code dimension `K = 58` (length
`3 * 63 = 189`), and row weights `w_X = 16` and `w_Z = 63`. -/
theorem ex12_ranks_dimension_weights :
    (blockCirculant 63 ex12HX).rank = 88 ∧
      (blockCirculant 63 ex12HZ).rank = 43 ∧
      cssDimension 63 ex12HX ex12HZ = 58 ∧
      (∀ r, hammingNorm ((blockCirculant 63 ex12HX).row r) = 16) ∧
      (∀ r, hammingNorm ((blockCirculant 63 ex12HZ).row r) = 63) := by
  obtain ⟨_, _, _, _, hrkX, hrkZ, hdim, hwtX, hwtZ, _, _⟩ := ex12Spec.holds ex12Spec_check
  simp only [ex12Spec, bpoly_one] at hrkX hrkZ hdim hwtX hwtZ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ex12HX, ex12A, ex12B, ex12C]; exact hrkX.trans (by decide)
  · rw [ex12HZ, ex12A, ex12B, ex12C]; exact hrkZ.trans (by decide)
  · rw [ex12HX, ex12HZ, ex12A, ex12B, ex12C]; exact hdim.trans (by decide)
  · intro r
    rw [ex12HX, ex12A, ex12B, ex12C]
    exact (hwtX r).trans (by
      rw [← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide)]
      decide +kernel)
  · intro r
    rw [ex12HZ, ex12A, ex12B, ex12C]
    exact (hwtZ r).trans (by
      rw [← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide)]
      decide +kernel)

private lemma ex12HZ_entry (j : Fin 3) :
    ex12HZ 0 j = polyQuotMk 63 (bpoly (match j with
      | 0 => 1369120967211368544
      | 1 => 5489364119294855430
      | 2 => 3533743085270376016)) := by
  fin_cases j <;>
    · simp only [ex12HZ, shiftedTwoByThreeHZ_apply, ex12A, ex12B, ex12C,
        one_mul, shiftMinor1_def, shiftMinor2_def, shiftMinor3_def, pow_zero,
        ← bpoly_mul, ← bpoly_xor, sq, map_one]
      rw [← bmulAcc8_eq_bmul (k := 8) (by decide), ← bmulAcc8_eq_bmul (k := 8) (by decide),
        ← polyQuotMk_bremModN8 63]
      exact congrArg (fun m ↦ polyQuotMk 63 (bpoly m)) (by decide +kernel)

/-- Example 12 explicit X-type logical operator (`cssDistX ≤ 10`), all-ones vector in `row(H_Z)`,
and explicit Z-type logical operator (`cssDistZ ≤ 12`). -/
theorem ex12_logical_operators_and_allOnes :
    hammingNorm ex12LogicalVecX = 10 ∧
      ex12LogicalVecX ∈ (blockCirculant 63 ex12HZ).checkedBy ∧
      ex12LogicalVecX ∉ (blockCirculant 63 ex12HX).generatedBy ∧
      cssDistX 63 ex12HX ex12HZ ≤ 10 ∧
      (fun _ : Fin 3 × Fin 63 ↦ (1 : ZMod 2)) ∈ (blockCirculant 63 ex12HZ).generatedBy ∧
      hammingNorm ex12LogicalVecZ = 12 ∧
      ex12LogicalVecZ ∈ (blockCirculant 63 ex12HX).checkedBy ∧
      ex12LogicalVecZ ∉ (blockCirculant 63 ex12HZ).generatedBy ∧
      cssDistZ 63 ex12HX ex12HZ ≤ 12 := by
  have hb0 : bpopCount 0 = 0 := by
    rw [← bpopCountAcc8_eq_bpopCount (k := 1) (by decide)]; decide
  have hwtX : hammingNorm ex12LogicalVecX = 10 := by
    rw [ex12LogicalVecX, hammingNorm_bword3 (by decide) (by decide) (by decide),
      ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
      ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
      ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide)]
    decide +kernel
  have hwtZ : hammingNorm ex12LogicalVecZ = 12 := by
    rw [ex12LogicalVecZ, hammingNorm_bword3 (by decide) (by decide) (by decide), hb0, zero_add,
      ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide)]
    decide +kernel
  have hmatZ : ex12HZ = Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦
      match j with
      | 0 => polyQuotMk 63 (bpoly 1369120967211368544)
      | 1 => polyQuotMk 63 (bpoly 5489364119294855430)
      | 2 => polyQuotMk 63 (bpoly 3533743085270376016) := by
    ext i j; fin_cases i; fin_cases j <;> exact ex12HZ_entry _
  have hinZ_X : ex12LogicalVecX ∈ (blockCirculant 63 ex12HZ).checkedBy := by
    rw [hmatZ]
    refine (mem_checkedBy_oneRow_iff 63 _ _ _ _).mpr ?_
    simp only [ex12LogicalVecX, bword3_poly,
      polyTranspose_mk_bpoly (by decide : 1369120967211368544 < 2 ^ 63),
      polyTranspose_mk_bpoly (by decide : 5489364119294855430 < 2 ^ 63),
      polyTranspose_mk_bpoly (by decide : 3533743085270376016 < 2 ^ 63),
      ← map_mul, ← map_add, ← bpoly_mul, ← bpoly_xor]
    rw [← bmulAcc8_eq_bmul (k := 8) (by decide), ← bmulAcc8_eq_bmul (k := 8) (by decide),
      ← bmulAcc8_eq_bmul (k := 8) (by decide),
      ← polyQuotMk_bremModN8 63, ← map_zero (polyQuotMk 63), ← bpoly_zero]
    exact congrArg (fun m ↦ polyQuotMk 63 (bpoly m)) (by decide +kernel)
  have h00 : polyTranspose 63 (ex12HX 0 0) = polyQuotMk 63 ex12A := by
    rw [ex12HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 63 _
  have h01 : polyTranspose 63 (ex12HX 0 1) = polyQuotMk 63 ex12B := by
    rw [ex12HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 63 _
  have h02 : polyTranspose 63 (ex12HX 0 2) = polyQuotMk 63 ex12C := by
    rw [ex12HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 63 _
  have h10 : polyTranspose 63 (ex12HX 1 0) = polyQuotMk 63 (X ^ 0 * ex12C) := by
    rw [ex12HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 63 _
  have h11 : polyTranspose 63 (ex12HX 1 1) = polyQuotMk 63 ex12A := by
    rw [ex12HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 63 _
  have h12 : polyTranspose 63 (ex12HX 1 2) = polyQuotMk 63 ex12B := by
    rw [ex12HX, shiftedTwoByThreeHX_apply]; exact polyTranspose_involutive 63 _
  let wDualX := bword3 63 6917529027641081858 2787636856134565888 6324561578786029568
  have hwDualX_ker : wDualX ∈ (blockCirculant 63 ex12HX).checkedBy := by
    rw [mem_checkedBy_twoRow_iff]
    simp only [wDualX, bword3_poly, h00, h01, h02, h10, h11, h12,
      ex12A, ex12B, ex12C, pow_zero, one_mul,
      ← map_mul, ← map_add, ← bpoly_mul, ← bpoly_xor]
    constructor <;>
      · rw [← bmulAcc8_eq_bmul (k := 8) (by decide), ← bmulAcc8_eq_bmul (k := 8) (by decide),
          ← bmulAcc8_eq_bmul (k := 8) (by decide),
          ← polyQuotMk_bremModN8 63, ← map_zero (polyQuotMk 63), ← bpoly_zero]
        exact congrArg (fun m ↦ polyQuotMk 63 (bpoly m)) (by decide +kernel)
  have hnotX : ex12LogicalVecX ∉ (blockCirculant 63 ex12HX).generatedBy :=
    notMem_generatedBy_of_dual _ hwDualX_ker (by
      rw [ex12LogicalVecX, dotProduct_bword3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide)]
      decide +kernel)
  have hall :
      (fun _ : Fin 3 × Fin 63 ↦ (1 : ZMod 2)) ∈ (blockCirculant 63 ex12HZ).generatedBy := by
    rw [hmatZ, bword3_allOnes 63 (by decide : 9223372036854775807 = 2 ^ 63 - 1)]
    refine mem_generatedBy_oneRow_of_mul 63 _ _ _ _
      (polyQuotMk 63 (bpoly 9223372036854775807)) ?_ ?_ ?_ <;>
      · simp only [bword3_poly, ← map_mul, ← bpoly_mul]
        rw [← bmulAcc8_eq_bmul (k := 8) (by decide), ← polyQuotMk_bremModN8 63]
        conv_rhs => rw [← polyQuotMk_bremModN8 63]
        exact congrArg (fun m ↦ polyQuotMk 63 (bpoly m)) (by decide +kernel)
  have hinX_Z : ex12LogicalVecZ ∈ (blockCirculant 63 ex12HX).checkedBy := by
    rw [mem_checkedBy_twoRow_iff]
    simp only [ex12LogicalVecZ, bword3_poly, h00, h01, h02, h10, h11, h12,
      ex12A, ex12B, ex12C, pow_zero, one_mul,
      ← map_mul, ← map_add, ← bpoly_mul, ← bpoly_xor]
    constructor <;>
      · rw [← bmulAcc8_eq_bmul (k := 8) (by decide), ← bmulAcc8_eq_bmul (k := 8) (by decide),
          ← bmulAcc8_eq_bmul (k := 8) (by decide),
          ← polyQuotMk_bremModN8 63, ← map_zero (polyQuotMk 63), ← bpoly_zero]
        exact congrArg (fun m ↦ polyQuotMk 63 (bpoly m)) (by decide +kernel)
  let wDualZ := bword3 63 1 0 2473293960031764480
  have hwDualZ_ker : wDualZ ∈ (blockCirculant 63 ex12HZ).checkedBy := by
    rw [hmatZ]
    refine (mem_checkedBy_oneRow_iff 63 _ _ _ _).mpr ?_
    simp only [wDualZ, bword3_poly,
      polyTranspose_mk_bpoly (by decide : 1369120967211368544 < 2 ^ 63),
      polyTranspose_mk_bpoly (by decide : 5489364119294855430 < 2 ^ 63),
      polyTranspose_mk_bpoly (by decide : 3533743085270376016 < 2 ^ 63),
      ← map_mul, ← map_add, ← bpoly_mul, ← bpoly_xor]
    rw [← bmulAcc8_eq_bmul (k := 8) (by decide), ← bmulAcc8_eq_bmul (k := 8) (by decide),
      ← bmulAcc8_eq_bmul (k := 8) (by decide),
      ← polyQuotMk_bremModN8 63, ← map_zero (polyQuotMk 63), ← bpoly_zero]
    exact congrArg (fun m ↦ polyQuotMk 63 (bpoly m)) (by decide +kernel)
  have hnotZ : ex12LogicalVecZ ∉ (blockCirculant 63 ex12HZ).generatedBy :=
    notMem_generatedBy_of_dual _ hwDualZ_ker (by
      rw [ex12LogicalVecZ, dotProduct_bword3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide),
        ← bpopCountAcc8_eq_bpopCount (k := 8) (by decide)]
      decide +kernel)
  exact ⟨hwtX, hinZ_X, hnotX, hwtX ▸ cssDistX_le 63 hinZ_X hnotX, hall,
    hwtZ, hinX_Z, hnotZ, hwtZ ▸ cssDistZ_le 63 hinX_Z hnotZ⟩

end Papers.arxiv_2610_19459
