module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2610_33425.NCManifolds
public import Papers.arxiv_2610_33425.RationalMapDim

/-!
# Compiled-Source Edge-Case Counterexamples for Noncommutative Zero Loci

This module formalizes concrete edge-case counterexamples on genuine matrix, affine-Zariski,
free-algebra, and finite-sequence carriers (`Matrix (Fin d) (Fin d) ℂ`,
`AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d)`, `FreeAlgebra ℂ (Fin 2)`,
`Fin k → ℕ`) documenting the sharp boundary hypotheses for four compiled statements in Jiachen Lu,
*Noncommutative algebraic sets are not generically nc manifolds* (`arXiv:2610.33425v1`):

1. **`q`-commutator zero loci at roots of unity (`q = 1` and non-primitive exponents `q^n = 1`)**:
   - At `q = 1` (`1`-st root of unity) and `d = 2`, the commutative zero locus of `X Y - q Y X` in
     `M_2(ℂ)²` is the entire `2 × 2` commuting variety, which has Zariski subspace Krull dimension
     at least `6` (hence `≠ 2² = 4`).
   - At `q = -1`, `n = 4`, and `d = 2`, `(-1)^4 = 1` holds for a non-primitive exponent `n`, while
     the noncommutative zero locus of `X Y - (-1) Y X = X Y + Y X` in `M_2(ℂ)²` has Zariski
     subspace Krull dimension at least `5` (hence `≠ 2² + ⌊2 / 4⌋ = 4`).
2. **`q`-commutator noncommutative zero locus at `q = 0`**:
   - `q = 0` is not a root of unity (`∀ n > 0, 0^n ≠ 1`), yet at `d = 2` the noncommutative zero
     locus of `X Y - 0 · Y X = X Y` in `M_2(ℂ)²` has Zariski subspace Krull dimension at least `5`
     (hence `≠ 2² = 4`).
3. **Homogeneous quadratic free polynomials (`a X² + b X Y + c Y X + d Y²`) without
   irreducibility**:
   - For `(a, b, c, d) = (1, 2, 1, 2)` (`(X + Y)(X + 2 Y)`, reducible with `a d = b c` and
     `Δ = (b + c)² - 4 a d = 1 ≠ 0`), one square-root branch `s = 1` makes the denominator
     `s - b + c` vanish, while the unique well-defined branch `s = -1` gives ratio `0` (not a root
     of unity), yet the `d = 2` noncommutative zero locus has Zariski subspace Krull dimension at
     least `5` (hence `≠ 2² = 4`).
   - For `(a, b, c, d) = (1, -1, -1, 1)` (`(X - Y)²`, all four coefficients nonzero and `Δ = 0`
     with `b = c`), `d = 2` admits non-commuting matrix solutions and its noncommutative zero locus
     has Zariski subspace Krull dimension at least `6` (hence `≠ 2² = 4`).
   - For `(a, b, c, d) = (0, 1, -1, 0)` (`X Y - Y X`, irreducible with `a d ≠ b c` and `Δ = 0`,
     `a = d = 0`), every matrix solution commutes, yet at `d = 2` its zero locus coincides with
     the `2 × 2` commuting variety and has Zariski subspace Krull dimension at least `6` (hence
     `≠ 2² = 4`).
4. **Pairwise-minimum finite-sequence equality criterion**:
   - Strictly positive sequences `![1, 2]` and `![2, 1]` of equal length `2` achieve equality in
     the pairwise-minimum inequality while differing pointwise at index `0`.
   - Zero-padded sequences `![1]` (`Fin 1 → ℕ`) and `![1, 0]` (`Fin 2 → ℕ`) achieve equality while
     having distinct lengths `1 ≠ 2`.

## Main declarations

* `qCommutatorPoly`, `homQuadFreePoly`, `ncZeroCoordsAt`,
  `commZeroCoordsAt`, `matPairEquivFun_image_ncZeroLocusAt`,
  `matPairEquivFun_image_commZeroLocusAt`: free-algebra generators `X Y - q Y X` and
  `a X² + b X Y + c Y X + d Y²` together with affine coordinate zero loci in
  `Fin 2 × Fin d × Fin d → ℂ`.
* `commZeroCoordsAt_qCommutatorPoly_one_dim_ge_six`,
  `commZeroCoordsAt_qCommutatorPoly_one_dim_ne_sq`: `q = 1`, `d = 2` commutative zero-locus
  counterexample (`dim ≥ 6`, hence `≠ 2²`).
* `ncZeroCoordsAt_qCommutatorPoly_neg_one_eq`,
  `ncZeroCoordsAt_qCommutatorPoly_neg_one_pow_four_dim_ne`: `q = -1`, `n = 4`, `d = 2`
  non-primitive exponent counterexample (`dim ≥ 5`, hence `≠ 2² + 2 / 4`).
* `ncZeroCoordsAt_qCommutatorPoly_zero_dim_ge_five`,
  `ncZeroCoordsAt_qCommutatorPoly_zero_dim_ne_sq`: `q = 0`, `d = 2` non-root-of-unity
  counterexample (`dim ≥ 5`, hence `≠ 2²`).
* `ncZeroCoordsAt_homQuadFreePoly_reducible_dim_ge_five`,
  `ncZeroCoordsAt_homQuadFreePoly_reducible_counterexample`,
  `exists_noncommuting_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero`,
  `ncZeroCoordsAt_homQuadFreePoly_disc_zero_dim_ge_six`,
  `ncZeroCoordsAt_homQuadFreePoly_disc_zero_dim_ne_sq`,
  `ncZeroCoordsAt_homQuadFreePoly_commutator_eq`,
  `ncZeroCoordsAt_homQuadFreePoly_commutator_counterexample`: reducible `Δ ≠ 0`, symmetric
  `Δ = 0` (`b = c`), and pure-commutator `Δ = 0` (`a = d = 0`) counterexamples at `d = 2`.
* `sum_min_eq_twice_cross_of_perm_pos_ne`,
  `sum_min_eq_twice_cross_of_zero_pad_length_ne`: permutation and zero-padding witnesses
  for the pairwise-minimum sequence equality condition.

## Source correspondence

* Source file `Noncommutative_algebraic_sets_are_not_generically_nc_manifolds_new.tex`
  in `arXiv:2610.33425v1`:
  * Section 1, Lemma 1.1 (`lines 103–105`) and Section 4, Theorem 4.1
    (`lines 428–435`): `commZeroCoordsAt_qCommutatorPoly_one_dim_ge_six`,
    `commZeroCoordsAt_qCommutatorPoly_one_dim_ne_sq`,
    `ncZeroCoordsAt_qCommutatorPoly_neg_one_eq`,
    `ncZeroCoordsAt_qCommutatorPoly_neg_one_pow_four_dim_ne`.
  * Section 1, Lemma 1.2 (`lines 107–109`):
    `ncZeroCoordsAt_qCommutatorPoly_zero_dim_ge_five`,
    `ncZeroCoordsAt_qCommutatorPoly_zero_dim_ne_sq`.
  * Section 1, Theorem 1.3 (`lines 111–118`) and Section 4, proof of Theorem 1.3
    (`lines 448–458`): `ncZeroCoordsAt_homQuadFreePoly_reducible_dim_ge_five`,
    `ncZeroCoordsAt_homQuadFreePoly_reducible_counterexample`,
    `exists_noncommuting_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero`,
    `ncZeroCoordsAt_homQuadFreePoly_disc_zero_dim_ge_six`,
    `ncZeroCoordsAt_homQuadFreePoly_disc_zero_dim_ne_sq`,
    `ncZeroCoordsAt_homQuadFreePoly_commutator_eq`,
    `ncZeroCoordsAt_homQuadFreePoly_commutator_counterexample`.
  * Section 3, Lemma 3.3 (`lines 195–201`):
    `sum_min_eq_twice_cross_of_perm_pos_ne`,
    `sum_min_eq_twice_cross_of_zero_pad_length_ne`.

## Formalization Notes

* Lemma 1.1 (`lines 103–105`) and Theorem 4.1 (`lines 428–430`) of
  `arXiv:2610.33425v1`: the noncommutative formula `d² + ⌊d / n⌋` requires `n` to be the primitive
  multiplicative order of `q` (`IsPrimitiveRoot q n`), and the commutative formula `d²` requires
  `q ≠ 1` (since line 432 divides `(1 - q) Y X = 0` by `1 - q`).
* Lemma 1.2 (`lines 107–109`): the noncommutative dimension `d²` for `q` not a root of
  unity requires `q ≠ 0` (at `q = 0`, `X Y = 0` has dimension exceeding `d²` for `d ≥ 2`).
* Theorem 1.3 (`lines 111–118`): as used explicitly in its proof (`line 457`), the
  homogeneous quadratic polynomial `a X² + b X Y + c Y X + d Y²` must be irreducible in
  `ℂ⟨X, Y⟩` (`a d ≠ b c`); in particular, in case (iii) (`Δ = 0`), irreducibility excludes `b = c`,
  where `(α X + β Y)² = 0` admits non-commuting nilpotent differences and dimension `> d²` for
  `d ≥ 2`, while the dimension statement `d²` additionally requires `a ≠ 0 ∨ d ≠ 0` (at `a = d = 0`,
  `X Y - Y X = 0` is the commuting variety with dimension `≥ 6` at `d = 2`).
* Lemma 3.3 (`line 200`): equality in the pairwise-minimum sum holds up to
  appending zeros and permuting positive entries (as noted at the start of the proof on `line 204`),
  characterized by `sum_min_self_add_sum_min_self_eq_iff` in `SequenceInequalities.lean`.
-/

public section

open AlgebraicGeometry Matrix Order Set TopologicalSpace Topology

namespace Papers.arxiv_2610_33425

/-! ### 1. Free Polynomials and Affine Coordinate Zero Loci -/

/-- The free `q`-commutator polynomial $X_0 X_1 - q X_1 X_0 \in \mathbb{C}\langle X_0, X_1 \rangle$.
-/
@[expose] noncomputable def qCommutatorPoly (q : ℂ) : FreeAlgebra ℂ (Fin 2) :=
  FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 - q • (FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0)

/-- Definitional expansion of `qCommutatorPoly`. -/
theorem qCommutatorPoly_def (q : ℂ) :
    qCommutatorPoly q =
      FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 - q • (FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0) :=
  rfl

@[simp, grind =]
theorem freeEval_qCommutatorPoly {d : ℕ+} (q : ℂ) (x : Fin 2 → Matrix (Fin d) (Fin d) ℂ) :
    freeEval (qCommutatorPoly q) x = x 0 * x 1 - q • (x 1 * x 0) := by
  simp [qCommutatorPoly_def]

@[simp, grind =]
theorem lift_qCommutatorPoly {d : ℕ} (q : ℂ) (x : Fin 2 → Matrix (Fin d) (Fin d) ℂ) :
    FreeAlgebra.lift ℂ x (qCommutatorPoly q) = x 0 * x 1 - q • (x 1 * x 0) := by
  simp [qCommutatorPoly_def]

/-- The general homogeneous degree-`2` free polynomial
$a X_0^2 + b X_0 X_1 + c X_1 X_0 + d X_1^2 \in \mathbb{C}\langle X_0, X_1 \rangle$. -/
@[expose] noncomputable def homQuadFreePoly (a b c d : ℂ) : FreeAlgebra ℂ (Fin 2) :=
  a • (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 0) +
    b • (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1) +
    c • (FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0) +
    d • (FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 1)

/-- Definitional expansion of `homQuadFreePoly`. -/
theorem homQuadFreePoly_def (a b c d : ℂ) :
    homQuadFreePoly a b c d =
      a • (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 0) +
        b • (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1) +
        c • (FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0) +
        d • (FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 1) :=
  rfl

@[simp, grind =]
theorem freeEval_homQuadFreePoly {n : ℕ+} (a b c d : ℂ) (x : Fin 2 → Matrix (Fin n) (Fin n) ℂ) :
    freeEval (homQuadFreePoly a b c d) x =
      a • (x 0 * x 0) + b • (x 0 * x 1) + c • (x 1 * x 0) + d • (x 1 * x 1) := by
  simp [homQuadFreePoly_def]

@[simp, grind =]
theorem lift_homQuadFreePoly {n : ℕ} (a b c d : ℂ) (x : Fin 2 → Matrix (Fin n) (Fin n) ℂ) :
    FreeAlgebra.lift ℂ x (homQuadFreePoly a b c d) =
      a • (x 0 * x 0) + b • (x 0 * x 1) + c • (x 1 * x 0) + d • (x 1 * x 1) := by
  simp [homQuadFreePoly_def]

/-- Level-`d` noncommutative zero locus of `S ⊆ FreeAlgebra ℂ (Fin 2)` (`[NeZero d]`) represented
in the affine coordinate space `Fin 2 × Fin d × Fin d → ℂ`. -/
@[expose] def ncZeroCoordsAt (d : ℕ) [NeZero d] (S : Set (FreeAlgebra ℂ (Fin 2))) :
    Set (Fin 2 × Fin d × Fin d → ℂ) :=
  {z | (fun r : Fin 2 ↦ Matrix.of fun i j : Fin d ↦ z (r, i, j)) ∈
    ncZeroLocusAt ⟨d, NeZero.pos d⟩ S}

/-- Definitional expansion of `ncZeroCoordsAt`. -/
theorem ncZeroCoordsAt_def (d : ℕ) [NeZero d] (S : Set (FreeAlgebra ℂ (Fin 2))) :
    ncZeroCoordsAt d S =
      {z | (fun r : Fin 2 ↦ Matrix.of fun i j : Fin d ↦ z (r, i, j)) ∈
        ncZeroLocusAt ⟨d, NeZero.pos d⟩ S} :=
  rfl

@[simp, grind =]
theorem mem_ncZeroCoordsAt_iff {d : ℕ} [NeZero d] {S : Set (FreeAlgebra ℂ (Fin 2))}
    {z : Fin 2 × Fin d × Fin d → ℂ} :
    z ∈ ncZeroCoordsAt d S ↔
      ∀ p ∈ S, FreeAlgebra.lift ℂ (fun r : Fin 2 ↦ Matrix.of fun i j : Fin d ↦ z (r, i, j)) p =
        0 :=
  Iff.rfl

/-- Level-`d` commutative zero locus of `S ⊆ FreeAlgebra ℂ (Fin 2)` (`[NeZero d]`) represented in
the affine coordinate space `Fin 2 × Fin d × Fin d → ℂ`. -/
@[expose] def commZeroCoordsAt (d : ℕ) [NeZero d] (S : Set (FreeAlgebra ℂ (Fin 2))) :
    Set (Fin 2 × Fin d × Fin d → ℂ) :=
  {z | (fun r : Fin 2 ↦ Matrix.of fun i j : Fin d ↦ z (r, i, j)) ∈
    commZeroLocusAt ⟨d, NeZero.pos d⟩ S}

/-- Definitional expansion of `commZeroCoordsAt`. -/
theorem commZeroCoordsAt_def (d : ℕ) [NeZero d] (S : Set (FreeAlgebra ℂ (Fin 2))) :
    commZeroCoordsAt d S =
      {z | (fun r : Fin 2 ↦ Matrix.of fun i j : Fin d ↦ z (r, i, j)) ∈
        commZeroLocusAt ⟨d, NeZero.pos d⟩ S} :=
  rfl

@[simp, grind =]
theorem mem_commZeroCoordsAt_iff {d : ℕ} [NeZero d] {S : Set (FreeAlgebra ℂ (Fin 2))}
    {z : Fin 2 × Fin d × Fin d → ℂ} :
    z ∈ commZeroCoordsAt d S ↔
      (∀ p ∈ S, FreeAlgebra.lift ℂ (fun r : Fin 2 ↦ Matrix.of fun i j : Fin d ↦ z (r, i, j)) p =
          0) ∧
        ∀ r s : Fin 2, Commute (Matrix.of fun i j : Fin d ↦ z (r, i, j))
          (Matrix.of fun i j : Fin d ↦ z (s, i, j)) :=
  Iff.rfl

private theorem tupleOfMatPairEquivFun {d : ℕ}
    (AB : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) :
    (fun r : Fin 2 ↦ Matrix.of fun i j : Fin d ↦ matPairEquivFun ℂ d AB (r, i, j))
      = ![AB.1, AB.2] := by
  ext r i j
  fin_cases r
  · simp
  · simp

/-- `ncZeroCoordsAt d S` is the exact image under `matPairEquivFun ℂ d`
of the matrix-pair zero locus `{(X, Y) ∈ M_d(ℂ)² | ![X, Y] ∈ ncZeroLocusAt ⟨d, _⟩ S}`. -/
theorem matPairEquivFun_image_ncZeroLocusAt (d : ℕ) [NeZero d]
    (S : Set (FreeAlgebra ℂ (Fin 2))) :
    matPairEquivFun ℂ d ''
        {AB : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ |
          ![AB.1, AB.2] ∈ ncZeroLocusAt ⟨d, NeZero.pos d⟩ S} =
      ncZeroCoordsAt d S := by
  ext z
  constructor
  · rintro ⟨AB, hAB, rfl⟩
    rw [ncZeroCoordsAt_def, Set.mem_ofPred_eq, tupleOfMatPairEquivFun]
    exact hAB
  · intro hz
    refine ⟨(matPairEquivFun ℂ d).symm z, ?_,
      (matPairEquivFun ℂ d).apply_symm_apply z⟩
    have htuple :
        ![((matPairEquivFun ℂ d).symm z).1,
          ((matPairEquivFun ℂ d).symm z).2] =
          (fun r : Fin 2 ↦ Matrix.of fun i j : Fin d ↦ z (r, i, j)) := by
      ext r i j
      fin_cases r <;> simp
    rw [Set.mem_ofPred_eq, htuple]
    exact hz

/-- `commZeroCoordsAt d S` is the exact image under `matPairEquivFun ℂ d`
of the commuting matrix-pair zero locus
`{(X, Y) ∈ M_d(ℂ)² | ![X, Y] ∈ commZeroLocusAt ⟨d, _⟩ S}`. -/
theorem matPairEquivFun_image_commZeroLocusAt (d : ℕ) [NeZero d]
    (S : Set (FreeAlgebra ℂ (Fin 2))) :
    matPairEquivFun ℂ d ''
        {AB : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ |
          ![AB.1, AB.2] ∈ commZeroLocusAt ⟨d, NeZero.pos d⟩ S} =
      commZeroCoordsAt d S := by
  ext z
  constructor
  · rintro ⟨AB, hAB, rfl⟩
    rw [commZeroCoordsAt_def, Set.mem_ofPred_eq, tupleOfMatPairEquivFun]
    exact hAB
  · intro hz
    refine ⟨(matPairEquivFun ℂ d).symm z, ?_,
      (matPairEquivFun ℂ d).apply_symm_apply z⟩
    have htuple :
        ![((matPairEquivFun ℂ d).symm z).1,
          ((matPairEquivFun ℂ d).symm z).2] =
          (fun r : Fin 2 ↦ Matrix.of fun i j : Fin d ↦ z (r, i, j)) := by
      ext r i j
      fin_cases r <;> simp
    rw [Set.mem_ofPred_eq, htuple]
    exact hz

/-! ### 2. `q`-Commutator Edge Cases at Roots of Unity (`q = 1` and Non-Primitive `n`) -/

private noncomputable def commPairParamPolyFinTwo :
    (Fin 2 × Fin 2 × Fin 2) → MvPolynomial (Fin 6) ℂ
  | (0, 0, 0) => MvPolynomial.X 0
  | (0, 0, 1) => MvPolynomial.X 1
  | (0, 1, 0) => MvPolynomial.X 2
  | (0, 1, 1) => MvPolynomial.X 3
  | (1, 0, 0) => MvPolynomial.X 4 * MvPolynomial.X 0 + MvPolynomial.X 5 * (1 - MvPolynomial.X 0)
  | (1, 0, 1) => (MvPolynomial.X 4 - MvPolynomial.X 5) * MvPolynomial.X 1
  | (1, 1, 0) => (MvPolynomial.X 4 - MvPolynomial.X 5) * MvPolynomial.X 2
  | (1, 1, 1) => MvPolynomial.X 4 * MvPolynomial.X 3 + MvPolynomial.X 5 * (1 - MvPolynomial.X 3)

private theorem range_commPairParamPolyFinTwo_subset :
    Set.range (fun (u : Fin 6 → ℂ) j ↦ MvPolynomial.aeval u (commPairParamPolyFinTwo j)) ⊆
      commZeroCoordsAt 2 {qCommutatorPoly 1} := by
  rintro _ ⟨u, rfl⟩
  rw [mem_commZeroCoordsAt_iff]
  have hcomm01 :
      Commute
        (Matrix.of fun i j : Fin 2 ↦ MvPolynomial.aeval u (commPairParamPolyFinTwo (0, i, j)))
        (Matrix.of fun i j : Fin 2 ↦ MvPolynomial.aeval u (commPairParamPolyFinTwo (1, i, j))) := by
    change _ * _ = _ * _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [commPairParamPolyFinTwo, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, map_add, map_sub, map_mul, map_one, MvPolynomial.aeval_X] <;>
      ring
  refine ⟨?_, fun r s ↦ ?_⟩
  · rintro p (rfl : p = qCommutatorPoly 1)
    rw [lift_qCommutatorPoly, one_smul, sub_eq_zero]
    exact hcomm01
  · fin_cases r <;> fin_cases s
    · exact Commute.refl _
    · exact hcomm01
    · exact hcomm01.symm
    · exact Commute.refl _

/-- At `q = 1` and matrix size `d = 2`, the commutative zero locus of `X Y - 1 · Y X` in
`M_2(ℂ)²` has Zariski subspace Krull dimension at least `6`. -/
theorem commZeroCoordsAt_qCommutatorPoly_one_dim_ge_six :
    (6 : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ commZeroCoordsAt 2 {qCommutatorPoly 1}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) := by
  let _ : TopologicalSpace (Fin 2 × Fin 2 × Fin 2 → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2)
  have hmono := AlgebraicGeometry.topologicalKrullDim_subspace_mono
    range_commPairParamPolyFinTwo_subset
  rw [← Set.image_univ] at hmono
  refine le_trans ?_ hmono
  let v : Fin 6 → ℂ := ![1, 0, 0, 0, 0, 0]
  let idxFun : Fin 6 → Fin 2 × Fin 2 × Fin 2 :=
    ![(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1)]
  have hidx_inj : Function.Injective idxFun := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idxFun] at hab ⊢
  let rIdx : Fin 6 ↪ Fin 2 × Fin 2 × Fin 2 := ⟨idxFun, hidx_inj⟩
  let cIdx : Fin 6 ↪ Fin 6 := Function.Embedding.refl (Fin 6)
  have hmat :
      (TauCeti.jacobiMatrixAt commPairParamPolyFinTwo v).submatrix rIdx cIdx =
        (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rIdx, cIdx, idxFun, v, commPairParamPolyFinTwo, TauCeti.jacobiMatrixAt_apply]
  have hdet :
      ((TauCeti.jacobiMatrixAt commPairParamPolyFinTwo v).submatrix rIdx cIdx).det ≠ 0 := by
    rw [hmat, Matrix.det_one]
    exact one_ne_zero
  exact AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero
    commPairParamPolyFinTwo (@isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 6)))
    (Set.mem_univ v) rIdx cIdx hdet

/-- Edge-case counterexample at `q = 1`, `d = 2`: `q = 1` is a primitive `1`-st root of unity
(`1^1 = 1`), yet the commutative zero locus of `X Y - q Y X` in `M_2(ℂ)²` does not have Zariski
Krull dimension `2² = 4`. -/
theorem commZeroCoordsAt_qCommutatorPoly_one_dim_ne_sq :
    IsPrimitiveRoot (1 : ℂ) 1 ∧ (1 : ℂ) ^ 1 = 1 ∧
      @topologicalKrullDim {z // z ∈ commZeroCoordsAt 2 {qCommutatorPoly 1}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ≠
        ((2 ^ 2 : ℕ) : WithBot ℕ∞) := by
  refine ⟨IsPrimitiveRoot.one, pow_one 1, ?_⟩
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : ((2 ^ 2 : ℕ) : WithBot ℕ∞) < 6)
    commZeroCoordsAt_qCommutatorPoly_one_dim_ge_six)

/-- At `q = -1` and `d = 2`, the coordinate noncommutative zero locus
`ncZeroCoordsAt 2 {qCommutatorPoly (-1)}` coincides with `anticommCoordsSetFinTwo`. -/
theorem ncZeroCoordsAt_qCommutatorPoly_neg_one_eq :
    ncZeroCoordsAt 2 {qCommutatorPoly (-1)} = anticommCoordsSetFinTwo := by
  ext z
  rw [mem_ncZeroCoordsAt_iff, anticommCoordsSetFinTwo_def, Set.mem_ofPred_eq]
  constructor
  · intro hz
    have h0 := hz (qCommutatorPoly (-1)) (Set.mem_singleton _)
    rw [lift_qCommutatorPoly, neg_one_smul, sub_neg_eq_add] at h0
    exact h0
  · intro hz p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    rw [lift_qCommutatorPoly, neg_one_smul, sub_neg_eq_add]
    exact hz

/-- Non-primitive exponent counterexample at `q = -1`, `n = 4`, `d = 2`: `q = -1` is a root of
unity satisfying `(-1)^4 = 1` with `0 < 4`, yet the level-`2` noncommutative zero locus of
`X Y - (-1) Y X` has Zariski Krull dimension at least `5`, so its dimension is not
`2² + 2 / 4 = 4`. -/
theorem ncZeroCoordsAt_qCommutatorPoly_neg_one_pow_four_dim_ne :
    IsPrimitiveRoot (-1 : ℂ) 2 ∧ 0 < (4 : ℕ) ∧ (-1 : ℂ) ^ 4 = 1 ∧
      (5 : WithBot ℕ∞) ≤
        @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {qCommutatorPoly (-1)}}
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ∧
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {qCommutatorPoly (-1)}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ≠
        ((2 ^ 2 + 2 / 4 : ℕ) : WithBot ℕ∞) := by
  have hge :
      (5 : WithBot ℕ∞) ≤
        @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {qCommutatorPoly (-1)}}
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) := by
    rw [ncZeroCoordsAt_qCommutatorPoly_neg_one_eq]
    exact anticomm_fin_two_dim_ge_five
  refine ⟨IsPrimitiveRoot.neg_one 0 two_ne_zero.symm, by norm_num, by norm_num, hge, ?_⟩
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : ((2 ^ 2 + 2 / 4 : ℕ) : WithBot ℕ∞) < 5) hge)

/-! ### 3. `q`-Commutator Edge Case at `q = 0` (Non-Root-of-Unity) -/

private noncomputable def zeroProdParamPolyFinTwo :
    (Fin 2 × Fin 2 × Fin 2) → MvPolynomial (Fin 5) ℂ
  | (0, 0, 0) => MvPolynomial.X 0
  | (0, 0, 1) => MvPolynomial.X 0 * MvPolynomial.X 1
  | (0, 1, 0) => MvPolynomial.X 2
  | (0, 1, 1) => MvPolynomial.X 2 * MvPolynomial.X 1
  | (1, 0, 0) => -(MvPolynomial.X 1 * MvPolynomial.X 3)
  | (1, 0, 1) => -(MvPolynomial.X 1 * MvPolynomial.X 4)
  | (1, 1, 0) => MvPolynomial.X 3
  | (1, 1, 1) => MvPolynomial.X 4

private theorem range_zeroProdParamPolyFinTwo_subset :
    Set.range (fun (u : Fin 5 → ℂ) j ↦ MvPolynomial.aeval u (zeroProdParamPolyFinTwo j)) ⊆
      ncZeroCoordsAt 2 {qCommutatorPoly 0} := by
  rintro _ ⟨u, rfl⟩
  rw [mem_ncZeroCoordsAt_iff]
  rintro p (rfl : p = qCommutatorPoly 0)
  rw [lift_qCommutatorPoly, zero_smul, sub_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [zeroProdParamPolyFinTwo, Matrix.mul_apply, Matrix.zero_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, map_neg, map_mul, MvPolynomial.aeval_X] <;>
    ring

/-- At `q = 0` and matrix size `d = 2`, the noncommutative zero locus of `X Y - 0 · Y X = X Y` in
`M_2(ℂ)²` has Zariski subspace Krull dimension at least `5`. -/
theorem ncZeroCoordsAt_qCommutatorPoly_zero_dim_ge_five :
    (5 : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {qCommutatorPoly 0}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) := by
  let _ : TopologicalSpace (Fin 2 × Fin 2 × Fin 2 → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2)
  have hmono := AlgebraicGeometry.topologicalKrullDim_subspace_mono
    range_zeroProdParamPolyFinTwo_subset
  rw [← Set.image_univ] at hmono
  refine le_trans ?_ hmono
  let v : Fin 5 → ℂ := ![1, 0, 0, 0, 0]
  let idxFun : Fin 5 → Fin 2 × Fin 2 × Fin 2 :=
    ![(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 1, 0), (1, 1, 1)]
  have hidx_inj : Function.Injective idxFun := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idxFun] at hab ⊢
  let rIdx : Fin 5 ↪ Fin 2 × Fin 2 × Fin 2 := ⟨idxFun, hidx_inj⟩
  let cIdx : Fin 5 ↪ Fin 5 := Function.Embedding.refl (Fin 5)
  have hmat :
      (TauCeti.jacobiMatrixAt zeroProdParamPolyFinTwo v).submatrix rIdx cIdx =
        (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rIdx, cIdx, idxFun, v, zeroProdParamPolyFinTwo, TauCeti.jacobiMatrixAt_apply]
  have hdet :
      ((TauCeti.jacobiMatrixAt zeroProdParamPolyFinTwo v).submatrix rIdx cIdx).det ≠ 0 := by
    rw [hmat, Matrix.det_one]
    exact one_ne_zero
  exact AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero
    zeroProdParamPolyFinTwo (@isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 5)))
    (Set.mem_univ v) rIdx cIdx hdet

/-- Edge-case counterexample at `q = 0`, `d = 2`: `q = 0` is not a root of unity
(`∀ n > 0, 0^n ≠ 1`), yet the level-`2` noncommutative zero locus of `X Y - q Y X` has Zariski
Krull dimension at least `5`, so its dimension is not `2² = 4`. -/
theorem ncZeroCoordsAt_qCommutatorPoly_zero_dim_ne_sq :
    (∀ n : ℕ, 0 < n → (0 : ℂ) ^ n ≠ 1) ∧
      (5 : WithBot ℕ∞) ≤
        @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {qCommutatorPoly 0}}
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ∧
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {qCommutatorPoly 0}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ≠
        ((2 ^ 2 : ℕ) : WithBot ℕ∞) := by
  refine ⟨fun n hn ↦ by rw [zero_pow hn.ne']; exact zero_ne_one,
    ncZeroCoordsAt_qCommutatorPoly_zero_dim_ge_five, ?_⟩
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : ((2 ^ 2 : ℕ) : WithBot ℕ∞) < 5)
    ncZeroCoordsAt_qCommutatorPoly_zero_dim_ge_five)

/-! ### 4. Homogeneous Quadratic Edge Cases (`a d = b c`, `b = c`, and `a = d = 0`) -/

private def reducibleQuadLinEquiv (d : ℕ) :
    (Fin 2 × Fin d × Fin d → ℂ) ≃ₗ[ℂ] (Fin 2 × Fin d × Fin d → ℂ) where
  toFun z p := if p.1 = 0 then 2 * z (0, p.2.1, p.2.2) - z (1, p.2.1, p.2.2)
    else z (1, p.2.1, p.2.2) - z (0, p.2.1, p.2.2)
  invFun w p := if p.1 = 0 then w (0, p.2.1, p.2.2) + w (1, p.2.1, p.2.2)
    else w (0, p.2.1, p.2.2) + 2 * w (1, p.2.1, p.2.2)
  left_inv z := by
    funext ⟨k, i, j⟩
    fin_cases k <;> simp <;> ring
  right_inv w := by
    funext ⟨k, i, j⟩
    fin_cases k <;> simp <;> ring
  map_add' z₁ z₂ := by
    funext ⟨k, i, j⟩
    fin_cases k <;> simp <;> ring
  map_smul' c z := by
    funext ⟨k, i, j⟩
    fin_cases k <;> simp <;> ring

private theorem image_reducibleQuadLinEquiv_qCommutatorPoly_zero :
    reducibleQuadLinEquiv 2 '' ncZeroCoordsAt 2 {qCommutatorPoly 0} =
      ncZeroCoordsAt 2 {homQuadFreePoly 1 2 1 2} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ncZeroCoordsAt_iff] at hz ⊢
    have hz0 := hz (qCommutatorPoly 0) (Set.mem_singleton _)
    rw [lift_qCommutatorPoly, zero_smul, sub_zero] at hz0
    rintro p (rfl : p = homQuadFreePoly 1 2 1 2)
    rw [lift_homQuadFreePoly]
    let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ z (0, i, j)
    let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ z (1, i, j)
    have hX : (Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (0, i, j)) =
        (2 : ℂ) • U - V := by
      ext i j
      simp [reducibleQuadLinEquiv, U, V, two_mul]
    have hY : (Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (1, i, j)) =
        V - U := by
      ext i j
      simp [reducibleQuadLinEquiv, U, V]
    change (1 : ℂ) • ((Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (0, i, j)) *
          (Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (0, i, j))) +
        (2 : ℂ) • ((Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (0, i, j)) *
          (Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (1, i, j))) +
        (1 : ℂ) • ((Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (1, i, j)) *
          (Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (0, i, j))) +
        (2 : ℂ) • ((Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (1, i, j)) *
          (Matrix.of fun i j : Fin 2 ↦ reducibleQuadLinEquiv 2 z (1, i, j))) = 0
    rw [hX, hY]
    have hid :
        (1 : ℂ) • (((2 : ℂ) • U - V) * ((2 : ℂ) • U - V)) +
          (2 : ℂ) • (((2 : ℂ) • U - V) * (V - U)) +
          (1 : ℂ) • ((V - U) * ((2 : ℂ) • U - V)) +
          (2 : ℂ) • ((V - U) * (V - U)) = U * V := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, smul_eq_mul]
      ring
    rw [hid]
    exact hz0
  · intro hw
    refine ⟨(reducibleQuadLinEquiv 2).symm w, ?_, (reducibleQuadLinEquiv 2).apply_symm_apply w⟩
    rw [mem_ncZeroCoordsAt_iff] at hw ⊢
    have hw0 := hw (homQuadFreePoly 1 2 1 2) (Set.mem_singleton _)
    rw [lift_homQuadFreePoly] at hw0
    rintro p (rfl : p = qCommutatorPoly 0)
    rw [lift_qCommutatorPoly, zero_smul, sub_zero]
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ w (0, i, j)
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ w (1, i, j)
    have hU : (Matrix.of fun i j : Fin 2 ↦ (reducibleQuadLinEquiv 2).symm w (0, i, j)) =
        X + Y := by
      ext i j
      simp [reducibleQuadLinEquiv, X, Y]
    have hV : (Matrix.of fun i j : Fin 2 ↦ (reducibleQuadLinEquiv 2).symm w (1, i, j)) =
        X + (2 : ℂ) • Y := by
      ext i j
      simp [reducibleQuadLinEquiv, X, Y]
    change (Matrix.of fun i j : Fin 2 ↦ (reducibleQuadLinEquiv 2).symm w (0, i, j)) *
        (Matrix.of fun i j : Fin 2 ↦ (reducibleQuadLinEquiv 2).symm w (1, i, j)) = 0
    rw [hU, hV]
    have hid :
        (X + Y) * (X + (2 : ℂ) • Y) =
          (1 : ℂ) • (X * X) + (2 : ℂ) • (X * Y) + (1 : ℂ) • (Y * X) + (2 : ℂ) • (Y * Y) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul]
      ring
    rw [hid]
    exact hw0

/-- For the reducible homogeneous quadratic polynomial
`X² + 2 X Y + Y X + 2 Y² = (X + Y)(X + 2 Y)` (`a d = b c = 2`), the level-`2` noncommutative zero
locus in `M_2(ℂ)²` has Zariski subspace Krull dimension at least `5`. -/
theorem ncZeroCoordsAt_homQuadFreePoly_reducible_dim_ge_five :
    (5 : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 1 2 1 2}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) := by
  rw [← image_reducibleQuadLinEquiv_qCommutatorPoly_zero,
    topologicalKrullDim_affineZariski_image_linearEquiv]
  exact ncZeroCoordsAt_qCommutatorPoly_zero_dim_ge_five

/-- Reducible homogeneous quadratic counterexample at `(a, b, c, d) = (1, 2, 1, 2)` and matrix
size `2`: the discriminant `Δ = (2 + 1)² - 4 · 1 · 2 = 1` is nonzero; for every complex square
root `s` of `Δ`, either the denominator `s - 2 + 1` vanishes (`s = 1`) or `s - 2 + 1 ≠ 0` and the
ratio `-(s + 2 - 1) / (s - 2 + 1) = 0` is not a root of unity (`s = -1`); yet the level-`2`
noncommutative zero locus has Zariski Krull dimension at least `5 ≠ 2²`. -/
theorem ncZeroCoordsAt_homQuadFreePoly_reducible_counterexample :
    ((2 + 1 : ℂ) ^ 2 - 4 * 1 * 2) ≠ 0 ∧
      (∃ s : ℂ, s ^ 2 = (2 + 1 : ℂ) ^ 2 - 4 * 1 * 2 ∧ s - 2 + 1 = 0) ∧
      (∃ s : ℂ, s ^ 2 = (2 + 1 : ℂ) ^ 2 - 4 * 1 * 2 ∧ s - 2 + 1 ≠ 0 ∧
        ∀ n : ℕ, 0 < n → (-(s + 2 - 1) / (s - 2 + 1)) ^ n ≠ 1) ∧
      (∀ s : ℂ, s ^ 2 = (2 + 1 : ℂ) ^ 2 - 4 * 1 * 2 →
        s - 2 + 1 = 0 ∨ ∀ n : ℕ, 0 < n → (-(s + 2 - 1) / (s - 2 + 1)) ^ n ≠ 1) ∧
      (5 : WithBot ℕ∞) ≤
        @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 1 2 1 2}}
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ∧
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 1 2 1 2}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ≠
        ((2 ^ 2 : ℕ) : WithBot ℕ∞) := by
  refine ⟨by norm_num, ⟨1, by norm_num, by norm_num⟩, ⟨-1, by norm_num, by norm_num, ?_⟩, ?_,
    ncZeroCoordsAt_homQuadFreePoly_reducible_dim_ge_five, ?_⟩
  · intro n hn
    have h0 : (-((-1 : ℂ) + 2 - 1) / ((-1 : ℂ) - 2 + 1)) = 0 := by norm_num
    rw [h0, zero_pow hn.ne']
    exact zero_ne_one
  · intro s hs
    have hs1 : s ^ 2 = 1 := by linear_combination hs
    rcases sq_eq_one_iff.mp hs1 with rfl | rfl
    · exact Or.inl (by norm_num)
    · refine Or.inr fun n hn ↦ ?_
      have h0 : (-((-1 : ℂ) + 2 - 1) / ((-1 : ℂ) - 2 + 1)) = 0 := by norm_num
      rw [h0, zero_pow hn.ne']
      exact zero_ne_one
  · exact ne_of_gt (lt_of_lt_of_le (by norm_num : ((2 ^ 2 : ℕ) : WithBot ℕ∞) < 5)
      ncZeroCoordsAt_homQuadFreePoly_reducible_dim_ge_five)

private def strictUpperTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Symmetric `Δ = 0` non-commuting counterexample at `(a, b, c, d) = (1, -1, -1, 1)` (`(X - Y)²`)
and `d = 2`: all four coefficients are nonzero and `Δ = (-1 + -1)² - 4 · 1 · 1 = 0`, yet there
exists a `2 × 2` matrix solution `x ∈ ncZeroLocusAt 2 {homQuadFreePoly 1 (-1) (-1) 1}` whose
components do not commute (`x ∉ commZeroLocusAt 2 {homQuadFreePoly 1 (-1) (-1) 1}`). -/
theorem exists_noncommuting_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero :
    ((-1 + -1 : ℂ) ^ 2 - 4 * 1 * 1) = 0 ∧
      ∃ x : Fin 2 → Matrix (Fin (2 : ℕ+)) (Fin (2 : ℕ+)) ℂ,
        x ∈ ncZeroLocusAt (2 : ℕ+) {homQuadFreePoly 1 (-1) (-1) 1} ∧
          ¬ Commute (x 0) (x 1) ∧
          x ∉ commZeroLocusAt (2 : ℕ+) {homQuadFreePoly 1 (-1) (-1) 1} := by
  have hzero :
      (1 : ℂ) • ((pauliZ + strictUpperTwo) * (pauliZ + strictUpperTwo)) +
        (-1 : ℂ) • ((pauliZ + strictUpperTwo) * pauliZ) +
        (-1 : ℂ) • (pauliZ * (pauliZ + strictUpperTwo)) +
        (1 : ℂ) • (pauliZ * pauliZ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZ_def, strictUpperTwo, Matrix.add_apply, Matrix.mul_apply, Pi.add_apply,
        Fin.sum_univ_two]
  have hne : (pauliZ + strictUpperTwo) * pauliZ ≠ pauliZ * (pauliZ + strictUpperTwo) := by
    intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    simp only [pauliZ_def, strictUpperTwo, Matrix.of_add_of, Matrix.mul_apply, Matrix.of_apply,
      Pi.add_apply, Fin.sum_univ_two, Fin.isValue] at h01
    norm_num at h01
  refine ⟨by norm_num, ![pauliZ + strictUpperTwo, pauliZ], ?_, ?_, ?_⟩
  · rw [mem_ncZeroLocusAt_iff]
    rintro p (rfl : p = homQuadFreePoly 1 (-1) (-1) 1)
    rw [freeEval_homQuadFreePoly]
    exact hzero
  · exact hne
  · intro hmem
    rw [mem_commZeroLocusAt_iff] at hmem
    exact hne (hmem.2 0 1)

private def diffPairLinEquiv (d : ℕ) :
    (Fin 2 × Fin d × Fin d → ℂ) ≃ₗ[ℂ] (Fin 2 × Fin d × Fin d → ℂ) where
  toFun z p := if p.1 = 0 then z (1, p.2.1, p.2.2) + z (0, p.2.1, p.2.2)
    else z (1, p.2.1, p.2.2)
  invFun w p := if p.1 = 0 then w (0, p.2.1, p.2.2) - w (1, p.2.1, p.2.2)
    else w (1, p.2.1, p.2.2)
  left_inv z := by
    funext ⟨k, i, j⟩
    fin_cases k <;> simp
  right_inv w := by
    funext ⟨k, i, j⟩
    fin_cases k <;> simp
  map_add' z₁ z₂ := by
    funext ⟨k, i, j⟩
    fin_cases k
    · simp
      ring
    · simp
  map_smul' c z := by
    funext ⟨k, i, j⟩
    fin_cases k
    · simp
      ring
    · simp

private noncomputable def nilpotentPairParamPolyFinTwo :
    (Fin 2 × Fin 2 × Fin 2) → MvPolynomial (Fin 6) ℂ
  | (0, 0, 0) => MvPolynomial.X 4 * MvPolynomial.X 5
  | (0, 0, 1) => MvPolynomial.X 4
  | (0, 1, 0) => -(MvPolynomial.X 4 * MvPolynomial.X 5 * MvPolynomial.X 5)
  | (0, 1, 1) => -(MvPolynomial.X 4 * MvPolynomial.X 5)
  | (1, 0, 0) => MvPolynomial.X 0
  | (1, 0, 1) => MvPolynomial.X 1
  | (1, 1, 0) => MvPolynomial.X 2
  | (1, 1, 1) => MvPolynomial.X 3

private theorem image_diffPairLinEquiv_range_subset :
    diffPairLinEquiv 2 ''
        Set.range (fun (u : Fin 6 → ℂ) j ↦
          MvPolynomial.aeval u (nilpotentPairParamPolyFinTwo j)) ⊆
      ncZeroCoordsAt 2 {homQuadFreePoly 1 (-1) (-1) 1} := by
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  rw [mem_ncZeroCoordsAt_iff]
  rintro p (rfl : p = homQuadFreePoly 1 (-1) (-1) 1)
  rw [lift_homQuadFreePoly]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [diffPairLinEquiv, nilpotentPairParamPolyFinTwo, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.zero_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, smul_eq_mul, map_neg, map_mul, MvPolynomial.aeval_X] <;>
    ring

/-- At `(a, b, c, d) = (1, -1, -1, 1)` (`Δ = 0`, `b = c`), the level-`2` noncommutative zero locus
of `X² - X Y - Y X + Y² = (X - Y)²` in `M_2(ℂ)²` has Zariski subspace Krull dimension at least `6`.
-/
theorem ncZeroCoordsAt_homQuadFreePoly_disc_zero_dim_ge_six :
    (6 : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 1 (-1) (-1) 1}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) := by
  let _ : TopologicalSpace (Fin 2 × Fin 2 × Fin 2 → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2)
  have hmono := AlgebraicGeometry.topologicalKrullDim_subspace_mono
    image_diffPairLinEquiv_range_subset
  rw [topologicalKrullDim_affineZariski_image_linearEquiv, ← Set.image_univ]
    at hmono
  refine le_trans ?_ hmono
  let v : Fin 6 → ℂ := ![0, 0, 0, 0, 1, 0]
  let idxFun : Fin 6 → Fin 2 × Fin 2 × Fin 2 :=
    ![(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (0, 0, 1), (0, 0, 0)]
  have hidx_inj : Function.Injective idxFun := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idxFun] at hab ⊢
  let rIdx : Fin 6 ↪ Fin 2 × Fin 2 × Fin 2 := ⟨idxFun, hidx_inj⟩
  let cIdx : Fin 6 ↪ Fin 6 := Function.Embedding.refl (Fin 6)
  have hmat :
      (TauCeti.jacobiMatrixAt nilpotentPairParamPolyFinTwo v).submatrix rIdx cIdx =
        (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rIdx, cIdx, idxFun, v, nilpotentPairParamPolyFinTwo, TauCeti.jacobiMatrixAt_apply]
  have hdet :
      ((TauCeti.jacobiMatrixAt nilpotentPairParamPolyFinTwo v).submatrix rIdx cIdx).det ≠ 0 := by
    rw [hmat, Matrix.det_one]
    exact one_ne_zero
  exact AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero
    nilpotentPairParamPolyFinTwo
    (@isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 6)))
    (Set.mem_univ v) rIdx cIdx hdet

/-- Symmetric `Δ = 0` dimension counterexample at `(a, b, c, d) = (1, -1, -1, 1)` and `d = 2`:
`Δ = (-1 + -1)² - 4 · 1 · 1 = 0`, yet the level-`2` noncommutative zero locus of
`X² - X Y - Y X + Y²` has Zariski Krull dimension at least `6`, so its dimension is not `2² = 4`.
-/
theorem ncZeroCoordsAt_homQuadFreePoly_disc_zero_dim_ne_sq :
    ((-1 + -1 : ℂ) ^ 2 - 4 * 1 * 1) = 0 ∧
      (6 : WithBot ℕ∞) ≤
        @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 1 (-1) (-1) 1}}
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ∧
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 1 (-1) (-1) 1}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ≠
        ((2 ^ 2 : ℕ) : WithBot ℕ∞) := by
  refine ⟨by norm_num, ncZeroCoordsAt_homQuadFreePoly_disc_zero_dim_ge_six, ?_⟩
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : ((2 ^ 2 : ℕ) : WithBot ℕ∞) < 6)
    ncZeroCoordsAt_homQuadFreePoly_disc_zero_dim_ge_six)

/-- For `(a, b, c, d) = (0, 1, -1, 0)` (`X Y - Y X`), the level-`d` noncommutative coordinate
zero locus of `homQuadFreePoly 0 1 (-1) 0` coincides with the commuting-matrix variety
`commZeroCoordsAt d {qCommutatorPoly 1}`. -/
theorem ncZeroCoordsAt_homQuadFreePoly_commutator_eq (d : ℕ) [NeZero d] :
    ncZeroCoordsAt d {homQuadFreePoly 0 1 (-1) 0} = commZeroCoordsAt d {qCommutatorPoly 1} := by
  ext z
  rw [mem_ncZeroCoordsAt_iff, mem_commZeroCoordsAt_iff]
  simp only [Set.mem_singleton_iff, forall_eq, lift_homQuadFreePoly, lift_qCommutatorPoly,
    zero_smul, one_smul, neg_smul, zero_add, add_zero, ← sub_eq_add_neg]
  constructor
  · intro h
    refine ⟨h, fun r s ↦ ?_⟩
    fin_cases r <;> fin_cases s
    · exact Commute.refl _
    · exact sub_eq_zero.mp h
    · exact (sub_eq_zero.mp h).symm
    · exact Commute.refl _
  · exact fun h ↦ h.1

/-- Irreducible `Δ = 0`, `a = d = 0` counterexample at `(a, b, c, d) = (0, 1, -1, 0)` and `d = 2`:
`0 * 0 ≠ 1 * (-1)` and `Δ = (1 + -1)² - 4 · 0 · 0 = 0`, and every matrix solution commutes, yet
the level-`2` noncommutative zero locus coincides with the `2 × 2` commuting variety and has
Zariski Krull dimension at least `6`, so its dimension is not `2² = 4`. -/
theorem ncZeroCoordsAt_homQuadFreePoly_commutator_counterexample :
    (0 : ℂ) * 0 ≠ 1 * (-1) ∧
      ((1 + (-1 : ℂ)) ^ 2 - 4 * 0 * 0 = 0) ∧
      (∀ (n : ℕ+) (x : Fin 2 → Matrix (Fin n) (Fin n) ℂ),
        x ∈ ncZeroLocusAt n {homQuadFreePoly 0 1 (-1) 0} → Commute (x 0) (x 1)) ∧
      (6 : WithBot ℕ∞) ≤
        @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 0 1 (-1) 0}}
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ∧
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 0 1 (-1) 0}}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) ≠
        ((2 ^ 2 : ℕ) : WithBot ℕ∞) := by
  have hge :
      (6 : WithBot ℕ∞) ≤
        @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 0 1 (-1) 0}}
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) := by
    rw [ncZeroCoordsAt_homQuadFreePoly_commutator_eq 2]
    exact commZeroCoordsAt_qCommutatorPoly_one_dim_ge_six
  refine ⟨by norm_num, by norm_num, fun n x hx ↦ ?_, hge, ?_⟩
  · have h0 := (mem_ncZeroLocusAt_iff.mp hx) (homQuadFreePoly 0 1 (-1) 0) (Set.mem_singleton _)
    simp only [freeEval_homQuadFreePoly, zero_smul, one_smul, neg_smul, zero_add, add_zero,
      ← sub_eq_add_neg, sub_eq_zero] at h0
    exact h0
  · exact ne_of_gt (lt_of_lt_of_le (by norm_num : ((2 ^ 2 : ℕ) : WithBot ℕ∞) < 6) hge)

/-! ### 5. Pairwise-Minimum Finite-Sequence Equality Edge Cases -/

/-- Permutation witness for pairwise-minimum sums: the strictly positive sequences
`m = ![1, 2]` and `n = ![2, 1]` of equal length `2` achieve exact equality
`∑ i, ∑ j, min (m i) (m j) + ∑ i, ∑ j, min (n i) (n j) = 2 * ∑ i, ∑ j, min (m i) (n j)`, yet do
not satisfy `∀ i, m i = n i`. -/
theorem sum_min_eq_twice_cross_of_perm_pos_ne :
    let m : Fin 2 → ℕ := ![1, 2]
    let n : Fin 2 → ℕ := ![2, 1]
    (∀ i : Fin 2, 0 < m i) ∧ (∀ j : Fin 2, 0 < n j) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, min (m i) (m j)) +
          (∑ i : Fin 2, ∑ j : Fin 2, min (n i) (n j)) =
        2 * ∑ i : Fin 2, ∑ j : Fin 2, min (m i) (n j) ∧
      m 0 ≠ n 0 ∧ ¬ ∀ i : Fin 2, m i = n i := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro j
    fin_cases j <;> decide
  · intro hall
    have h0 := hall 0
    simp at h0

/-- Zero-padding witness for pairwise-minimum sums: `m = ![1] : Fin 1 → ℕ` and
`n = ![1, 0] : Fin 2 → ℕ` achieve exact equality
`∑ i, ∑ j, min (m i) (m j) + ∑ i, ∑ j, min (n i) (n j) = 2 * ∑ i, ∑ j, min (m i) (n j)` while
having unequal sequence lengths `1 ≠ 2`. -/
theorem sum_min_eq_twice_cross_of_zero_pad_length_ne :
    let m : Fin 1 → ℕ := ![1]
    let n : Fin 2 → ℕ := ![1, 0]
    (1 : ℕ) ≠ 2 ∧
      (∑ i : Fin 1, ∑ j : Fin 1, min (m i) (m j)) +
          (∑ i : Fin 2, ∑ j : Fin 2, min (n i) (n j)) =
        2 * ∑ i : Fin 1, ∑ j : Fin 2, min (m i) (n j) := by
  dsimp only
  exact ⟨by decide, by decide⟩

attribute [nolint defsWithUnderscore]
  qCommutatorPoly homQuadFreePoly ncZeroCoordsAt commZeroCoordsAt

end Papers.arxiv_2610_33425
