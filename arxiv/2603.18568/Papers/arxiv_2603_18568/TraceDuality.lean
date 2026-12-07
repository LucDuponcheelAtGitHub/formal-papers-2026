module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, Ferruh
   Özbudak, "Some structural properties of mixed orthogonal arrays and their irredundancy",
   arXiv:2603.18568 (v1), https://arxiv.org/abs/2603.18568. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SelfDualBasis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2603_18568.ErrorBlockCode
public import Papers.arxiv_2603_18568.MixedOrthogonalArray

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Duality of `𝔽_q`-Linear Mixed Orthogonal Arrays and Self-Dual Bases

This module formalizes Section 4 of Maryam Bajalan, Peter Boyvalenkov, and Ferruh Özbudak,
*Some structural properties of mixed orthogonal arrays and their irredundancy*
(`arXiv:2603.18568v1`), under standard Lean axioms.

## Main declarations

- `coordMap`: the `F`-linear coordinate isomorphism `E ≃ₗ[F] (Fin m → F)` associated with an
  `F`-basis `b` of `E`.
- `trace_mul_eq_dotProduct_traceMatrix`: the Gram matrix formula
  `Algebra.trace F E (x * y) = coordMap b x ⬝ᵥ (Algebra.traceMatrix F b *ᵥ coordMap b y)`.
- `IsSelfDualBasis`, `isSelfDualBasis_iff`, `IsSelfDualBasis.reindex`,
  `IsSelfDualBasis.trace_mul_eq_dotProduct`: paper-level bridge to `Module.Basis.IsSelfDual` from
  `PaperLib.FieldTheory.Finite.SelfDualBasis`, asserting `Algebra.traceMatrix F b = 1` and
  the resulting dot-product identity `Algebra.trace F E (x * y) = coordMap b x ⬝ᵥ coordMap b y`.
- `exists_isSelfDualBasis_iff`, `not_exists_isSelfDualBasis_zmod3_gf9`,
  `exists_isSelfDualBasis_zmod2_gf4`: paper-level bridges to the Seroussi–Lempel theorem and
  concrete witnesses in `PaperLib.FieldTheory.Finite.SelfDualBasis`.
- `gf4SelfDualBasis`, `gf4SelfDualBasis_zero`, `gf4SelfDualBasis_one`, `trace_gf4_mul_self`,
  `trace_gf4_sq_mul_sq`, `trace_gf4_mul_sq`, `trace_gf4_sq_mul`,
  `isSelfDualBasis_gf4SelfDualBasis`: explicit Section 4 worked example showing that `![α, α ^ 2]`
  is a self-dual `𝔽_2`-basis of `𝔽_4` for any `α ∈ 𝔽_4 \ {0, 1}`.
- `exists_basis_trace_mul_eq_dotProduct`: Section 4 Corollary showing that whenever `|F|` is even
  or both `|F|` and `[E : F]` are odd, there exists an `F`-basis `b` of `E` satisfying
  `Algebra.trace F E (x * y) = coordMap b x ⬝ᵥ coordMap b y`.
- `rho`, `traceInner`, `traceDual`, `blockDiagGram`: product coordinate isomorphism from
  `∀ i : Fin s, E i` to `BlockCoord n → F`, trace inner product, trace dual, and block-diagonal
  Gram matrix.
- `traceInner_eq_sum_dotProduct_traceMatrix`, `traceInner_eq_dotProduct_blockDiagGram`: Lemma
  expressing the trace inner product via componentwise Gram matrices and the block-diagonal Gram
  matrix.
- `piMinDist_rho_map_eq_arrayMinHammingDist`, `rho_map_traceDual_eq_euclideanDual`,
  `exists_rho_dual_preserving`, `traceDual_eq_euclideanDual_of_blockSize_one`,
  `traceDual_eq_euclideanDual_self`: Theorem establishing that `rho` preserves linear structure,
  minimum distance (`d_H(C) = d_π(ρ(C))`), and trace-to-Euclidean duality.

## Source correspondence

- Equation (11): `coordMap`.
- Gram matrix Lemma (Lemma 4.1, Section 4): `trace_mul_eq_dotProduct_traceMatrix`.
- Self-dual basis definition and Seroussi–Lempel existence criterion (`\cite{Seroussi1980}`):
  `IsSelfDualBasis`, `isSelfDualBasis_iff`, `IsSelfDualBasis.reindex`,
  `IsSelfDualBasis.trace_mul_eq_dotProduct`, `exists_isSelfDualBasis_iff`,
  `not_exists_isSelfDualBasis_zmod3_gf9`, `exists_isSelfDualBasis_zmod2_gf4`.
- Section 4 worked example (`𝔽_4 = 𝔽_2[α]/⟨1 + α + α^2⟩`): `gf4SelfDualBasis`,
  `gf4SelfDualBasis_zero`, `gf4SelfDualBasis_one`, `trace_gf4_mul_self`,
  `trace_gf4_sq_mul_sq`, `trace_gf4_mul_sq`, `trace_gf4_sq_mul`,
  `isSelfDualBasis_gf4SelfDualBasis`.
- Corollary 4.2 (Section 4): `exists_basis_trace_mul_eq_dotProduct`.
- Equation (12), trace inner product, and trace dual: `rho`, `traceInner`, `traceDual`.
- Lemma 4.3: `traceInner_eq_sum_dotProduct_traceMatrix`,
  `traceInner_eq_dotProduct_blockDiagGram`.
- Theorem 4.4: `piMinDist_rho_map_eq_arrayMinHammingDist`,
  `rho_map_traceDual_eq_euclideanDual`, `exists_rho_dual_preserving`,
  `traceDual_eq_euclideanDual_of_blockSize_one`, `traceDual_eq_euclideanDual_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18568

open Finset Matrix Submodule TauCeti

/-! ### Coordinate Map and Trace Gram Matrix -/

/-- The `F`-linear coordinate isomorphism `E ≃ₗ[F] (Fin m → F)` sending an element to its
coordinate tuple with respect to an `F`-basis `b : Module.Basis (Fin m) F E`. -/
@[expose] noncomputable def coordMap {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (b : Module.Basis (Fin m) F E) : E ≃ₗ[F] (Fin m → F) :=
  b.equivFun

/-- Forward evaluation of `coordMap`. -/
@[simp]
theorem coordMap_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (b : Module.Basis (Fin m) F E) (x : E) (i : Fin m) :
    coordMap b x i = b.repr x i :=
  rfl

/-- Inverse evaluation of `coordMap`. -/
@[simp]
theorem coordMap_symm_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (b : Module.Basis (Fin m) F E) (v : Fin m → F) :
    (coordMap b).symm v = ∑ i : Fin m, v i • b i :=
  b.equivFun_symm_apply v

/-- Gram matrix representation of the field trace: `Algebra.trace F E (x * y)` equals
`coordMap b x ⬝ᵥ (Algebra.traceMatrix F b *ᵥ coordMap b y)`. -/
theorem trace_mul_eq_dotProduct_traceMatrix {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} (b : Module.Basis (Fin m) F E) (x y : E) :
    Algebra.trace F E (x * y) =
      coordMap b x ⬝ᵥ (Algebra.traceMatrix F b *ᵥ coordMap b y) := by
  have hx : x = ∑ i : Fin m, coordMap b x i • b i := (b.sum_repr x).symm
  calc
    Algebra.trace F E (x * y)
      = Algebra.trace F E ((∑ i : Fin m, coordMap b x i • b i) * y) := by
          conv_lhs => rw [hx]
    _ = ∑ i : Fin m, coordMap b x i * Algebra.trace F E (b i * y) := by
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_mul_assoc, map_smul, smul_eq_mul]
    _ = ∑ i : Fin m, coordMap b x i * Algebra.trace F E (y * b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm (b i) y]
    _ = ∑ i : Fin m, coordMap b x i * (Algebra.traceMatrix F b *ᵥ b.equivFun y) i := by
          rw [Algebra.traceMatrix_of_basis_mulVec]
    _ = coordMap b x ⬝ᵥ (Algebra.traceMatrix F b *ᵥ coordMap b y) := rfl

/-! ### Self-Dual Bases and the Seroussi–Lempel Existence Theorem -/

/-- An `F`-basis `b : Module.Basis (Fin m) F E` is self-dual if its trace Gram matrix is the
identity matrix, i.e., `Algebra.trace F E (b i * b j) = δ_{i,j}`. -/
abbrev IsSelfDualBasis (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} (b : Module.Basis (Fin m) F E) : Prop :=
  b.IsSelfDual F

/-- Unfolding equivalence for `IsSelfDualBasis`. -/
theorem isSelfDualBasis_iff (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (b : Module.Basis (Fin m) F E) :
    IsSelfDualBasis F b ↔ Algebra.traceMatrix F b = 1 :=
  Module.Basis.isSelfDual_iff F b

/-- Reindexing a self-dual basis along an index equivalence preserves self-duality. -/
theorem IsSelfDualBasis.reindex {F E : Type*} [Field F] [Field E] [Algebra F E] {m k : ℕ}
    {b : Module.Basis (Fin m) F E} (hb : IsSelfDualBasis F b) (e : Fin m ≃ Fin k) :
    IsSelfDualBasis F (b.reindex e) :=
  Module.Basis.IsSelfDual.reindex hb e

/-- With respect to a self-dual basis `b`, the field trace of a product equals the Euclidean
dot product of coordinate vectors: `Algebra.trace F E (x * y) = coordMap b x ⬝ᵥ coordMap b y`. -/
theorem IsSelfDualBasis.trace_mul_eq_dotProduct {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} {b : Module.Basis (Fin m) F E} (hb : IsSelfDualBasis F b) (x y : E) :
    Algebra.trace F E (x * y) = coordMap b x ⬝ᵥ coordMap b y :=
  Module.Basis.IsSelfDual.trace_mul_eq_dotProduct hb x y

/-- **Seroussi–Lempel (1980) Self-Dual Basis Existence Theorem**:
A finite field extension `E / F` admits a self-dual `F`-basis if and only if either `|F|` is even
or both `|F|` and `[E : F]` are odd. -/
theorem exists_isSelfDualBasis_iff (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] :
    (∃ b : Module.Basis (Fin (Module.finrank F E)) F E, IsSelfDualBasis F b) ↔
      Even (Fintype.card F) ∨ (Odd (Fintype.card F) ∧ Odd (Module.finrank F E)) :=
  FiniteField.exists_isSelfDualBasis_iff F E

/-! ### Concrete Self-Dual Basis Witnesses and Section 4 Worked Example -/

private lemma finrank_zmod2_gf4 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = Fintype.card (ZMod 2) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide), ZMod.card]
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2)] at hcard
  exact Nat.pow_right_injective (by decide : 1 < Fintype.card (ZMod 2)) hcard

private lemma gf4_alpha_sq_add_alpha_add_one {α : GaloisField 2 2} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    α ^ 2 + α + 1 = 0 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hpow4 : α ^ 4 = α := by
    simpa only [hcard] using FiniteField.pow_card α
  have hpow3 : α ^ 3 = 1 := by
    apply mul_left_cancel₀ hα0
    calc
      α * α ^ 3 = α ^ 4 := by ring
      _ = α := hpow4
      _ = α * 1 := (mul_one α).symm
  have hfac : (α - 1) * (α ^ 2 + α + 1) = 0 := by
    calc
      (α - 1) * (α ^ 2 + α + 1) = α ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [hpow3]
      _ = 0 := sub_self 1
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hα1)

private lemma gf4_alpha_cube {α : GaloisField 2 2} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    α ^ 3 = 1 := by
  have h := gf4_alpha_sq_add_alpha_add_one hα0 hα1
  calc
    α ^ 3 = (α - 1) * (α ^ 2 + α + 1) + 1 := by ring
    _ = (α - 1) * 0 + 1 := by rw [h]
    _ = 1 := by ring

private lemma gf4_alpha_add_sq {α : GaloisField 2 2} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    α + α ^ 2 = 1 := by
  have _ : CharP (GaloisField 2 2) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 2)).injective 2
  have h := gf4_alpha_sq_add_alpha_add_one hα0 hα1
  calc
    α + α ^ 2 = (α ^ 2 + α + 1) + 1 := by
        rw [add_assoc, add_assoc (α ^ 2) α (1 + 1), CharTwo.add_self_eq_zero (1 : GaloisField 2 2),
          add_zero, add_comm]
    _ = 0 + 1 := by rw [h]
    _ = 1 := zero_add 1

private lemma gf4_alpha_pow_four {α : GaloisField 2 2} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    α ^ 4 = α := by
  calc
    α ^ 4 = α ^ 3 * α := by ring
    _ = 1 * α := by rw [gf4_alpha_cube hα0 hα1]
    _ = α := one_mul α

private lemma gf4_linearIndependent_alpha_sq {α : GaloisField 2 2} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    LinearIndependent (ZMod 2) ![α, α ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have h01 := gf4_alpha_add_sq hα0 hα1
  have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hz2 (g 0) with h0 | h0 <;> rcases hz2 (g 1) with h1 | h1
  · fin_cases i <;> assumption
  · exfalso
    rw [h0, h1, zero_smul, one_smul, zero_add, sq] at hg
    exact hα0 (mul_self_eq_zero.mp hg)
  · exfalso
    rw [h0, h1, one_smul, zero_smul, add_zero] at hg
    exact hα0 hg
  · exfalso
    rw [h0, h1, one_smul, one_smul, h01] at hg
    exact one_ne_zero hg

/-- `𝔽_9` has no self-dual `𝔽_3`-basis, since `q = 3` is odd and `m = 2` is even. -/
theorem not_exists_isSelfDualBasis_zmod3_gf9 :
    ¬ ∃ b : Module.Basis (Fin 2) (ZMod 3) (GaloisField 3 2), IsSelfDualBasis (ZMod 3) b :=
  FiniteField.not_exists_isSelfDualBasis_zmod3_gf9

/-- `𝔽_4` admits a self-dual `𝔽_2`-basis, since `q = 2` is even. -/
theorem exists_isSelfDualBasis_zmod2_gf4 :
    ∃ b : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2), IsSelfDualBasis (ZMod 2) b :=
  FiniteField.exists_isSelfDualBasis_zmod2_gf4

/-- Explicit Section 4 self-dual `𝔽_2`-basis `![α, α ^ 2]` of `𝔽_4` for any `α ∈ 𝔽_4 \ {0, 1}`. -/
@[expose] noncomputable def gf4SelfDualBasis (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
  basisOfLinearIndependentOfCardEqFinrank (b := ![α, α ^ 2])
    (by exact gf4_linearIndependent_alpha_sq hα0 hα1)
    (by rw [Fintype.card_fin, finrank_zmod2_gf4])

/-- First basis vector of `gf4SelfDualBasis α hα0 hα1` is `α`. -/
@[simp]
theorem gf4SelfDualBasis_zero (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    gf4SelfDualBasis α hα0 hα1 0 = α := by
  dsimp only [gf4SelfDualBasis]
  simp [congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (b := ![α, α ^ 2])
    (gf4_linearIndependent_alpha_sq hα0 hα1) _) 0]

/-- Second basis vector of `gf4SelfDualBasis α hα0 hα1` is `α ^ 2`. -/
@[simp]
theorem gf4SelfDualBasis_one (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    gf4SelfDualBasis α hα0 hα1 1 = α ^ 2 := by
  dsimp only [gf4SelfDualBasis]
  simp [congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (b := ![α, α ^ 2])
    (gf4_linearIndependent_alpha_sq hα0 hα1) _) 1]

private lemma trace_gf4_one :
    Algebra.trace (ZMod 2) (GaloisField 2 2) 1 = 0 := by
  rw [← map_one (algebraMap (ZMod 2) (GaloisField 2 2)), Algebra.trace_algebraMap,
    finrank_zmod2_gf4]
  decide

private lemma trace_gf4_alpha (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    Algebra.trace (ZMod 2) (GaloisField 2 2) α = 1 := by
  let b := gf4SelfDualBasis α hα0 hα1
  rw [Algebra.trace_eq_matrix_trace b α]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul]
  have hb0 : α * b 0 = b 1 := by
    rw [gf4SelfDualBasis_zero, gf4SelfDualBasis_one, sq]
  have hb1 : α * b 1 = b 0 + b 1 := by
    rw [gf4SelfDualBasis_zero, gf4SelfDualBasis_one, ← pow_succ', gf4_alpha_cube hα0 hα1,
      (gf4_alpha_add_sq hα0 hα1).symm]
  rw [hb0, hb1, map_add, b.repr_self, b.repr_self]
  simp

private lemma trace_gf4_alpha_sq (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    Algebra.trace (ZMod 2) (GaloisField 2 2) (α ^ 2) = 1 := by
  have _ : CharP (GaloisField 2 2) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 2)).injective 2
  have hsq : α ^ 2 = α + 1 := by
    calc
      α ^ 2 = α + (α + α ^ 2) := by
          rw [← add_assoc, CharTwo.add_self_eq_zero α, zero_add]
      _ = α + 1 := by rw [gf4_alpha_add_sq hα0 hα1]
  rw [hsq, map_add, trace_gf4_alpha α hα0 hα1, trace_gf4_one, add_zero]

/-- Explicit Section 4 trace identity: `Tr_{𝔽_4 / 𝔽_2}(α * α) = 1`. -/
theorem trace_gf4_mul_self (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    Algebra.trace (ZMod 2) (GaloisField 2 2) (α * α) = 1 := by
  rw [← sq]
  exact trace_gf4_alpha_sq α hα0 hα1

/-- Explicit Section 4 trace identity: `Tr_{𝔽_4 / 𝔽_2}(α^2 * α^2) = 1`. -/
theorem trace_gf4_sq_mul_sq (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    Algebra.trace (ZMod 2) (GaloisField 2 2) (α ^ 2 * α ^ 2) = 1 := by
  have hpow : α ^ 2 * α ^ 2 = α := by
    calc
      α ^ 2 * α ^ 2 = α ^ 4 := by ring
      _ = α := gf4_alpha_pow_four hα0 hα1
  rw [hpow]
  exact trace_gf4_alpha α hα0 hα1

/-- Explicit Section 4 trace identity: `Tr_{𝔽_4 / 𝔽_2}(α * α^2) = 0`. -/
theorem trace_gf4_mul_sq (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    Algebra.trace (ZMod 2) (GaloisField 2 2) (α * α ^ 2) = 0 := by
  have hpow : α * α ^ 2 = 1 := by
    calc
      α * α ^ 2 = α ^ 3 := by ring
      _ = 1 := gf4_alpha_cube hα0 hα1
  rw [hpow]
  exact trace_gf4_one

/-- Explicit Section 4 trace identity: `Tr_{𝔽_4 / 𝔽_2}(α^2 * α) = 0`. -/
theorem trace_gf4_sq_mul (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    Algebra.trace (ZMod 2) (GaloisField 2 2) (α ^ 2 * α) = 0 := by
  rw [mul_comm]
  exact trace_gf4_mul_sq α hα0 hα1

/-- For any `α ∈ 𝔽_4 \ {0, 1}`, `gf4SelfDualBasis α hα0 hα1 = ![α, α ^ 2]` is a self-dual
`𝔽_2`-basis of `𝔽_4`. -/
theorem isSelfDualBasis_gf4SelfDualBasis (α : GaloisField 2 2) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    IsSelfDualBasis (ZMod 2) (gf4SelfDualBasis α hα0 hα1) := by
  rw [isSelfDualBasis_iff]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Algebra.traceMatrix_apply, Algebra.traceForm_apply] using trace_gf4_mul_self α hα0 hα1
  · simpa [Algebra.traceMatrix_apply, Algebra.traceForm_apply] using trace_gf4_mul_sq α hα0 hα1
  · simpa [Algebra.traceMatrix_apply, Algebra.traceForm_apply] using trace_gf4_sq_mul α hα0 hα1
  · simpa [Algebra.traceMatrix_apply, Algebra.traceForm_apply] using trace_gf4_sq_mul_sq α hα0 hα1

/-- **Section 4 Corollary**: whenever `|F|` is even or both `|F|` and `[E : F]` are odd, there
exists an `F`-basis `b` of `E` such that `Algebra.trace F E (x * y) = coordMap b x ⬝ᵥ coordMap b y`
for all `x, y ∈ E`. -/
theorem exists_basis_trace_mul_eq_dotProduct (F E : Type*) [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E]
    (hpar : Even (Fintype.card F) ∨ (Odd (Fintype.card F) ∧ Odd (Module.finrank F E))) :
    ∃ b : Module.Basis (Fin (Module.finrank F E)) F E,
      ∀ x y : E, Algebra.trace F E (x * y) = coordMap b x ⬝ᵥ coordMap b y := by
  obtain ⟨b, hb⟩ := (exists_isSelfDualBasis_iff F E).mpr hpar
  exact ⟨b, hb.trace_mul_eq_dotProduct⟩

/-! ### Product Isomorphism `rho`, Trace Inner Product, and Trace Dual -/

/-- The componentwise `F`-linear coordinate isomorphism
`ρ : (∀ i : Fin s, E i) ≃ₗ[F] (BlockCoord n → F)` associated with bases `b i` of `E i`. -/
@[expose] noncomputable def rho {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i)) :
    (∀ i : Fin s, E i) ≃ₗ[F] (BlockCoord n → F) where
  toFun a p := coordMap (b p.1) (a p.1) p.2
  map_add' _ _ := funext fun p ↦ by simp
  map_smul' _ _ := funext fun p ↦ by simp
  invFun u i := (coordMap (b i)).symm (fun j ↦ u ⟨i, j⟩)
  left_inv a := funext fun i ↦ (coordMap (b i)).symm_apply_apply (a i)
  right_inv u := funext fun ⟨i, j⟩ ↦
    congrFun ((coordMap (b i)).apply_symm_apply (fun k ↦ u ⟨i, k⟩)) j

/-- Forward evaluation of `rho`. -/
@[simp]
theorem rho_apply {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (a : ∀ i : Fin s, E i) (p : BlockCoord n) :
    rho b a p = coordMap (b p.1) (a p.1) p.2 :=
  rfl

/-- Inverse evaluation of `rho`. -/
@[simp]
theorem rho_symm_apply {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (u : BlockCoord n → F) (i : Fin s) :
    (rho b).symm u i = (coordMap (b i)).symm (fun j ↦ u ⟨i, j⟩) :=
  rfl

/-- The trace inner product `⟨a, c⟩_{\mathrm{Tr}} = ∑_{i} \mathrm{Tr}_{E_i / F}(a_i c_i)` on
`∀ i : Fin s, E i`. -/
@[expose] noncomputable def traceInner (F : Type*) [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (a c : ∀ i : Fin s, E i) : F :=
  ∑ i : Fin s, Algebra.trace F (E i) (a i * c i)

/-- Unfolding lemma for `traceInner`. -/
theorem traceInner_def (F : Type*) [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (a c : ∀ i : Fin s, E i) :
    traceInner F a c = ∑ i : Fin s, Algebra.trace F (E i) (a i * c i) :=
  rfl

/-- Symmetry of `traceInner`. -/
theorem traceInner_comm (F : Type*) [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (a c : ∀ i : Fin s, E i) :
    traceInner F a c = traceInner F c a := by
  simp only [traceInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

/-- The trace dual `C^{\perp_{\mathrm{Tr}}}` of an `F`-subspace `C` of `∀ i : Fin s, E i`. -/
@[expose] def traceDual (F : Type*) [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (C : Submodule F (∀ i : Fin s, E i)) : Submodule F (∀ i : Fin s, E i) where
  carrier := {y | ∀ x ∈ C, traceInner F x y = 0}
  zero_mem' x _ := by simp [traceInner_def]
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by
    simp only [Set.mem_ofPred_eq, traceInner_def, Pi.add_apply, mul_add, map_add,
      Finset.sum_add_distrib] at hy₁ hy₂ ⊢
    rw [hy₁ x hx, hy₂ x hx, add_zero]
  smul_mem' c {y} hy x hx := by
    simp only [Set.mem_ofPred_eq, traceInner_def, Pi.smul_apply, Algebra.mul_smul_comm,
      map_smul, smul_eq_mul, ← Finset.mul_sum] at hy ⊢
    rw [hy x hx, mul_zero]

/-- Membership characterization for `traceDual`. -/
@[simp]
theorem mem_traceDual (F : Type*) [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    {C : Submodule F (∀ i : Fin s, E i)} {y : ∀ i : Fin s, E i} :
    y ∈ traceDual F C ↔ ∀ x ∈ C, traceInner F x y = 0 :=
  Iff.rfl

/-- The block-diagonal Gram matrix `diag(M_0, ..., M_{s-1})` indexed by `BlockCoord n`. -/
@[expose] noncomputable def blockDiagGram {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i)) :
    Matrix (BlockCoord n) (BlockCoord n) F :=
  fun p q ↦ if h : p.1 = q.1 then Algebra.traceMatrix F (b p.1) p.2 (h ▸ q.2) else 0

/-- Componentwise Gram matrix expansion of `traceInner`. -/
theorem traceInner_eq_sum_dotProduct_traceMatrix {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (a c : ∀ i : Fin s, E i) :
    traceInner F a c =
      ∑ i : Fin s,
        coordMap (b i) (a i) ⬝ᵥ (Algebra.traceMatrix F (b i) *ᵥ coordMap (b i) (c i)) := by
  rw [traceInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact trace_mul_eq_dotProduct_traceMatrix (b i) (a i) (c i)

/-- Block-diagonal Gram matrix expansion of `traceInner`:
`traceInner F a c = rho b a ⬝ᵥ (blockDiagGram b *ᵥ rho b c)`. -/
theorem traceInner_eq_dotProduct_blockDiagGram {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (a c : ∀ i : Fin s, E i) :
    traceInner F a c = rho b a ⬝ᵥ (blockDiagGram b *ᵥ rho b c) := by
  rw [traceInner_eq_sum_dotProduct_traceMatrix b a c]
  simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, rho_apply]
  rw [Fintype.sum_sigma (fun p : BlockCoord n ↦
    coordMap (b p.1) (a p.1) p.2 *
      ∑ q : BlockCoord n, blockDiagGram b p q * coordMap (b q.1) (c q.1) q.2)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [blockDiagGram]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [blockDiagGram, Ne.symm hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Preservation of Distance and Trace-to-Euclidean Duality -/

/-- For every `a : ∀ i : Fin s, E i`, the `\pi`-weight of `rho b a` equals the Hamming norm of
`a`. -/
theorem piWeight_rho_eq_hammingNorm {F : Type*} [Field F] [DecidableEq F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ i, DecidableEq (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (a : ∀ i : Fin s, E i) :
    piWeight n (rho b a) = hammingNorm a := by
  rw [piWeight_eq_card, hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff, rho_apply]
  refine not_congr ⟨fun h ↦ (coordMap (b i)).injective (funext fun j ↦ by simp [h j]),
    fun h j ↦ by simp [h]⟩

/-- The minimum `\pi`-distance of `C.map (rho b).toLinearMap` equals the minimum Hamming distance
of `C`. -/
theorem piMinDist_rho_map_eq_arrayMinHammingDist {F : Type*} [Field F] [DecidableEq F]
    {s : ℕ} {n : Fin s → ℕ} {E : Fin s → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ i, DecidableEq (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (C : Submodule F (∀ i : Fin s, E i)) :
    piMinDist n (C.map (rho b).toLinearMap) =
      arrayMinHammingDist (fun c : C ↦ (c : ∀ i, E i)) := by
  by_cases hC : C = ⊥
  · subst hC
    rw [piMinDist_eq_zero_of_eq_bot n (Submodule.map_bot _), arrayMinHammingDist_def]
    have hrange : Set.range (fun c : (⊥ : Submodule F (∀ i : Fin s, E i)) ↦ (c : ∀ i, E i)) =
        {0} := by
      ext x
      simp only [Set.mem_range, Subtype.exists, Submodule.mem_bot, exists_prop,
        exists_eq_right, Set.mem_singleton_iff]
    rw [hrange, Set.hammingMinDist_singleton]
  · rw [piMinDist_eq_sInf_piWeight, arrayMinHammingDist_def]
    have hrange_coe :
        Set.range (fun c : C ↦ (c : ∀ i, E i)) =
          ((C.toAddSubgroup : AddSubgroup (∀ i : Fin s, E i)) : Set (∀ i : Fin s, E i)) := by
      ext x
      simp
    rw [hrange_coe, Set.hammingMinDist_eq_sInf_hammingNorm]
    congr 1
    ext d
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_toAddSubgroup,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, ha0, rfl⟩
      refine ⟨a, ha, fun h0 ↦ ha0 (by simp [h0]), (piWeight_rho_eq_hammingNorm b a).symm⟩
    · rintro ⟨a, ha, ha0, rfl⟩
      refine ⟨rho b a, ⟨a, ha, rfl⟩, fun h0 ↦ ha0 ((rho b).injective (h0.trans (map_zero _).symm)),
        piWeight_rho_eq_hammingNorm b a⟩

/-- When each basis `b i` is self-dual, `rho b` maps the trace dual `traceDual F C` onto the
Euclidean dual `(C.map (rho b).toLinearMap).euclideanDual`. -/
theorem rho_map_traceDual_eq_euclideanDual {F : Type*} [Field F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    {b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i)}
    (hb : ∀ i, IsSelfDualBasis F (b i))
    (C : Submodule F (∀ i : Fin s, E i)) :
    (traceDual F C).map (rho b).toLinearMap =
      (C.map (rho b).toLinearMap).euclideanDual := by
  have hinner : ∀ a c : ∀ i : Fin s, E i, traceInner F a c = rho b a ⬝ᵥ rho b c := by
    intro a c
    rw [traceInner_eq_sum_dotProduct_traceMatrix b a c]
    simp only [dotProduct, rho_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(isSelfDualBasis_iff F (b i)).mp (hb i), Matrix.one_mulVec]
  ext u
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_euclideanDual, mem_traceDual]
  constructor
  · rintro ⟨y, hy, rfl⟩ v ⟨x, hx, rfl⟩
    rw [← hinner x y]
    exact hy x hx
  · intro hu
    refine ⟨(rho b).symm u, fun x hx ↦ ?_, (rho b).apply_symm_apply u⟩
    rw [hinner x ((rho b).symm u), (rho b).apply_symm_apply u]
    exact hu (rho b x) ⟨x, hx, rfl⟩

/-- When either `|F|` is even or both `|F|` and every block degree `n i = [E_i : F]` are odd,
there exists a family of bases `b` such that `rho b` preserves duality for every `F`-subspace
`C`. -/
theorem exists_rho_dual_preserving (F : Type*) [Field F] [Fintype F] {s : ℕ} {n : Fin s → ℕ}
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Finite (E i)] [∀ i, Algebra F (E i)]
    (hn : ∀ i, Module.finrank F (E i) = n i)
    (hpar : Even (Fintype.card F) ∨ (Odd (Fintype.card F) ∧ ∀ i, Odd (n i))) :
    ∃ b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i),
      ∀ C : Submodule F (∀ i : Fin s, E i),
        (traceDual F C).map (rho b).toLinearMap =
          (C.map (rho b).toLinearMap).euclideanDual := by
  have hex : ∀ i : Fin s, ∃ bi : Module.Basis (Fin (n i)) F (E i), IsSelfDualBasis F bi := by
    intro i
    have hpari :
        Even (Fintype.card F) ∨ (Odd (Fintype.card F) ∧ Odd (Module.finrank F (E i))) := by
      rcases hpar with hev | ⟨hodd, hnodds⟩
      · exact Or.inl hev
      · exact Or.inr ⟨hodd, hn i ▸ hnodds i⟩
    obtain ⟨bi', hbi'⟩ := (exists_isSelfDualBasis_iff F (E i)).mpr hpari
    exact ⟨bi'.reindex (finCongr (hn i)), hbi'.reindex _⟩
  choose b hb using hex
  exact ⟨b, fun C ↦ rho_map_traceDual_eq_euclideanDual hb C⟩

/-- When all block sizes are `1` and each `b i` is the unit basis (`b i 0 = 1`), `rho b` maps the
trace dual onto the Euclidean dual. -/
theorem traceDual_eq_euclideanDual_of_blockSize_one {F : Type*} [Field F] {s : ℕ}
    {n : Fin s → ℕ} (hn : ∀ i, n i = 1)
    {E : Fin s → Type*} [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (b : ∀ i : Fin s, Module.Basis (Fin (n i)) F (E i))
    (hb1 : ∀ i, b i ⟨0, by simp [hn i]⟩ = 1)
    (C : Submodule F (∀ i : Fin s, E i)) :
    (traceDual F C).map (rho b).toLinearMap =
      (C.map (rho b).toLinearMap).euclideanDual := by
  refine rho_map_traceDual_eq_euclideanDual (fun i ↦ ?_) C
  rw [isSelfDualBasis_iff]
  ext j k
  have hj : j = ⟨0, by simp [hn i]⟩ := Fin.ext (by have := j.2; have := hn i; omega)
  have hk : k = ⟨0, by simp [hn i]⟩ := Fin.ext (by have := k.2; have := hn i; omega)
  subst hj; subst hk
  have hfin1 : Module.finrank F (E i) = 1 := by
    rw [Module.finrank_eq_card_basis (b i), Fintype.card_fin, hn i]
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb1 i, mul_one,
    ← map_one (algebraMap F (E i)), Algebra.trace_algebraMap, hfin1, one_nsmul,
    Matrix.one_apply_eq]

/-- Over `E i = F`, the trace dual coincides directly with the Euclidean dual `C.euclideanDual`. -/
theorem traceDual_eq_euclideanDual_self (F : Type*) [Field F] {s : ℕ}
    (C : Submodule F (Fin s → F)) :
    traceDual F C = C.euclideanDual := by
  ext y
  simp only [mem_traceDual, Submodule.mem_euclideanDual, traceInner_def, dotProduct]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  have hsum : ∑ i : Fin s, Algebra.trace F F (x i * y i) = ∑ i : Fin s, x i * y i :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum]

end Papers.arxiv_2603_18568
