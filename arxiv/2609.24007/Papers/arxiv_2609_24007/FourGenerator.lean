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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2609_24007.IntermediateTwist

import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Explicit Four-Generator Zhang Twist Calculation

This module formalizes Section 4.2 (`subsec:four`, *"A four-generator calculation"*,
lines 646--766) of Weiheng Xia, *"The Auslander--Reiten conjecture for quantum complete
intersections"*, `arXiv:2609.24007v1`, indexing the four generators by `0, 1, 2, 3 : Fin 4`
(corresponding to `1, 2, 3, 4` in the source text):

1. **Intermediate algebras and parameter table** (lines 648--664): explicit four-generator stage
   algebras `FourGenB4`, `FourGenB3`, `FourGenB2`, `FourGenB1`, verification of the six
   commutation parameters `(01, 02, 03, 12, 13, 23)` at every stage, and diagonal scaling tuples
   for `fourGenSigma4`, `fourGenSigma3`, `fourGenSigma2`.
2. **First step `B_4` to `B_3`** (lines 669--698): action of `fourGenSigma4` on the four
   generators, twisted commutation with `x_3`, the graded algebra isomorphism `fourGenPhi4` with
   three-factor ordered monomial scalar `q_{03}^{-α_0 α_3} q_{13}^{-α_1 α_3} q_{23}^{-α_2 α_3}`,
   and the four homogeneous generator action formulas on `M_3`.
3. **Second step `B_3` to `B_2`** (lines 700--733): action of `fourGenSigma3`, centrality of
   `x_3`, twisted commutation with `x_2`, the graded algebra isomorphism `fourGenPhi3` with
   two-factor ordered monomial scalar `q_{02}^{-α_0 α_2} q_{12}^{-α_1 α_2}`, and the four
   homogeneous generator action formulas on `M_2`.
4. **Third step `B_2` to `B_1`, three-step projectivity chain, and field descent**
   (lines 735--766): action of `fourGenSigma2`, centrality of `x_2` and `x_3`, identification of
   `B_1` with `TruncPoly k a`, the graded algebra isomorphism `fourGenPhi2` with single-factor
   ordered monomial scalar `q_{01}^{-α_0 α_1}`, the four homogeneous generator action formulas on
   `M_1`, freeness of `M_1` and the three-step projectivity chain over an algebraically closed
   field, and descent from `AlgebraicClosure k` to an arbitrary base field `k`.

All declarations are proved under standard Lean axioms together with the allowlisted
Avramov--Buchweitz pillar
`IsLocalRing.avramovBuchweitz_projectiveDimension_ne_top_of_ext_even_zero` used via
`free_of_ext_two_zero_truncPoly`.

## Main declarations

* `Papers.arxiv_2609_24007.FourGenB4`, `Papers.arxiv_2609_24007.FourGenB3`,
  `Papers.arxiv_2609_24007.FourGenB2`, `Papers.arxiv_2609_24007.FourGenB1`
* `Papers.arxiv_2609_24007.fourGen_param_B4`, `Papers.arxiv_2609_24007.fourGen_param_B3`,
  `Papers.arxiv_2609_24007.fourGen_param_B2`, `Papers.arxiv_2609_24007.fourGen_param_B1`
* `Papers.arxiv_2609_24007.fourGenSigma4`, `Papers.arxiv_2609_24007.fourGenSigma3`,
  `Papers.arxiv_2609_24007.fourGenSigma2`
* `Papers.arxiv_2609_24007.fourGenPhi4`, `Papers.arxiv_2609_24007.fourGenPhi4_monomial`,
  `Papers.arxiv_2609_24007.fourGenPhi3`, `Papers.arxiv_2609_24007.fourGenPhi3_monomial`,
  `Papers.arxiv_2609_24007.fourGenPhi2`, `Papers.arxiv_2609_24007.fourGenPhi2_monomial`
* `Papers.arxiv_2609_24007.exists_fourGen_projectivity_chain`,
  `Papers.arxiv_2609_24007.fourGenB4_projective_of_isAlgClosed`,
  `Papers.arxiv_2609_24007.fourGen_projective_of_ext_one_two_zero`

## Source correspondence

* Parameter and automorphism table (L648--664): `FourGenB4`, `FourGenB3`, `FourGenB2`,
  `FourGenB1`, `fourGen_param_B4`, `fourGen_param_B3`, `fourGen_param_B2`, `fourGen_param_B1`,
  `fourGen_diagParam_B4`, `fourGen_diagParam_B3`, `fourGen_diagParam_B2`
* First step `B_4 → B_3` (L669--698): `fourGenSigma4_gen_zero`..`three`,
  `fourGenB4_twist_comm_three`, `fourGenPhi4`, `fourGenPhi4_monomial`,
  `fourGenMod3_gen_zero_smul`..`three_smul`
* Second step `B_3 → B_2` (L700--733): `fourGenSigma3_gen_zero`..`three`,
  `fourGenB3_gen_three_central`, `fourGenB3_twist_comm_two`, `fourGenB3_twist_comm_two_three`,
  `fourGenPhi3`, `fourGenPhi3_monomial`, `fourGenMod2_gen_zero_smul`..`three_smul`
* Third step `B_2 → B_1` & chain (L735--766): `fourGenSigma2_gen_zero`..`three`,
  `fourGenB2_gen_two_central`, `fourGenB2_gen_three_central`, `fourGenB2_twist_comm_zero_one`,
  `fourGenB1EquivTruncPoly`, `fourGenPhi2`, `fourGenPhi2_monomial`,
  `fourGenMod1_gen_zero_smul`..`three_smul`, `fourGenB1_free_of_ext_two_zero`,
  `exists_fourGen_projectivity_chain`, `fourGen_projective_of_ext_one_two_zero`

## Formalization notes

None.
-/

public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2609_24007

open CategoryTheory CategoryTheory.Abelian

universe u

/-! ### 1. Intermediate Four-Generator Algebras and Parameter Table (L648--664) -/

section TableAndAlgebras

/-- Top-stage four-generator quantum complete intersection `B_4 = QCIStepAlg k a q 3`, retaining
all six skew-commutation parameters `(q 0 1, q 0 2, q 0 3, q 1 2, q 1 3, q 2 3)`. -/
abbrev FourGenB4 (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) : Type u :=
  QCIStepAlg k a q (3 : Fin 4)

/-- Third-stage four-generator intermediate algebra `B_3 = QCIStepAlg k a q 2`, in which `x_3`
has been untwisted to become central. -/
abbrev FourGenB3 (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) : Type u :=
  QCIStepAlg k a q (2 : Fin 4)

/-- Second-stage four-generator intermediate algebra `B_2 = QCIStepAlg k a q 1`, in which only
`q 0 1` remains nontrivial and `x_2, x_3` are central. -/
abbrev FourGenB2 (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) : Type u :=
  QCIStepAlg k a q (1 : Fin 4)

/-- Initial-stage four-generator intermediate algebra `B_1 = QCIStepAlg k a q 0`, in which all six
commutation parameters equal `1`. -/
abbrev FourGenB1 (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) : Type u :=
  QCIStepAlg k a q (0 : Fin 4)

/-- Canonical `k`-algebra isomorphism identifying `FourGenB4 k a q` with the original
four-generator quantum complete intersection `QCIAlg k a q`. -/
noncomputable def fourGenB4EquivQCI (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) :
    FourGenB4 k a q ≃ₐ[k] QCIAlg k a q :=
  qciStepLastEquiv k a q (by decide)

theorem fourGenB4EquivQCI_def (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) :
    fourGenB4EquivQCI k a q = qciStepLastEquiv k a q (by decide) := by
  rfl

@[simp]
theorem fourGenB4EquivQCI_gen (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (i : Fin 4) :
    fourGenB4EquivQCI k a q (qciGen k a (qciStepParam q (3 : Fin 4)) i) = qciGen k a q i := by
  exact qciStepLastEquiv_gen k a q (by decide) i

/-- Canonical `k`-algebra isomorphism identifying `FourGenB1 k a q` with the four-variable
commutative truncated polynomial algebra `TruncPoly k a`. -/
noncomputable def fourGenB1EquivTruncPoly (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) :
    FourGenB1 k a q ≃ₐ[k] TruncPoly k a :=
  qciStepZeroEquivTruncPoly k a q (by decide)

theorem fourGenB1EquivTruncPoly_def (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) :
    fourGenB1EquivTruncPoly k a q = qciStepZeroEquivTruncPoly k a q (by decide) := by
  rfl

@[simp]
theorem fourGenB1EquivTruncPoly_gen (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (i : Fin 4) :
    fourGenB1EquivTruncPoly k a q (qciGen k a (qciStepParam q (0 : Fin 4)) i) =
      truncPolyGen k a i := by
  exact qciStepZeroEquivTruncPoly_gen k a q (by decide) i

/-- Six-tuple of commutation parameters `(01, 02, 03, 12, 13, 23)` of `FourGenB4`, matching the
original parameters `(q 0 1, q 0 2, q 0 3, q 1 2, q 1 3, q 2 3)`. -/
theorem fourGen_param_B4 {k : Type u} [Field k] (q : Fin 4 → Fin 4 → kˣ) :
    (qciStepParam q (3 : Fin 4) 0 1, qciStepParam q (3 : Fin 4) 0 2,
     qciStepParam q (3 : Fin 4) 0 3, qciStepParam q (3 : Fin 4) 1 2,
     qciStepParam q (3 : Fin 4) 1 3, qciStepParam q (3 : Fin 4) 2 3) =
      (q 0 1, q 0 2, q 0 3, q 1 2, q 1 3, q 2 3) := by
  simp [qciStepParam_apply]

/-- Six-tuple of commutation parameters `(01, 02, 03, 12, 13, 23)` of `FourGenB3`, equal to
`(q 0 1, q 0 2, 1, q 1 2, 1, 1)`. -/
theorem fourGen_param_B3 {k : Type u} [Field k] (q : Fin 4 → Fin 4 → kˣ) :
    (qciStepParam q (2 : Fin 4) 0 1, qciStepParam q (2 : Fin 4) 0 2,
     qciStepParam q (2 : Fin 4) 0 3, qciStepParam q (2 : Fin 4) 1 2,
     qciStepParam q (2 : Fin 4) 1 3, qciStepParam q (2 : Fin 4) 2 3) =
      (q 0 1, q 0 2, 1, q 1 2, 1, 1) := by
  simp [qciStepParam_apply]

/-- Six-tuple of commutation parameters `(01, 02, 03, 12, 13, 23)` of `FourGenB2`, equal to
`(q 0 1, 1, 1, 1, 1, 1)`. -/
theorem fourGen_param_B2 {k : Type u} [Field k] (q : Fin 4 → Fin 4 → kˣ) :
    (qciStepParam q (1 : Fin 4) 0 1, qciStepParam q (1 : Fin 4) 0 2,
     qciStepParam q (1 : Fin 4) 0 3, qciStepParam q (1 : Fin 4) 1 2,
     qciStepParam q (1 : Fin 4) 1 3, qciStepParam q (1 : Fin 4) 2 3) =
      (q 0 1, 1, 1, 1, 1, 1) := by
  simp [qciStepParam_apply]

/-- Six-tuple of commutation parameters `(01, 02, 03, 12, 13, 23)` of `FourGenB1`, equal to
`(1, 1, 1, 1, 1, 1)`. -/
theorem fourGen_param_B1 {k : Type u} [Field k] (q : Fin 4 → Fin 4 → kˣ) :
    (qciStepParam q (0 : Fin 4) 0 1, qciStepParam q (0 : Fin 4) 0 2,
     qciStepParam q (0 : Fin 4) 0 3, qciStepParam q (0 : Fin 4) 1 2,
     qciStepParam q (0 : Fin 4) 1 3, qciStepParam q (0 : Fin 4) 2 3) =
      (1, 1, 1, 1, 1, 1) := by
  simp [qciStepParam_apply]

/-- Diagonal `k`-algebra automorphism `σ_4` on `FourGenB4` scaling `x_0, x_1, x_2` by
`(q 0 3)⁻¹, (q 1 3)⁻¹, (q 2 3)⁻¹` and fixing `x_3`. -/
noncomputable abbrev fourGenSigma4 (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) :
    FourGenB4 k a q ≃ₐ[k] FourGenB4 k a q :=
  stepDiagAut k a q (3 : Fin 4)

theorem fourGenSigma4_def (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma4 k a q = stepDiagAut k a q (3 : Fin 4) := by
  rfl

/-- Diagonal `k`-algebra automorphism `σ_3` on `FourGenB3` scaling `x_0, x_1` by
`(q 0 2)⁻¹, (q 1 2)⁻¹` and fixing `x_2, x_3`. -/
noncomputable abbrev fourGenSigma3 (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) :
    FourGenB3 k a q ≃ₐ[k] FourGenB3 k a q :=
  stepDiagAut k a q (2 : Fin 4)

theorem fourGenSigma3_def (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma3 k a q = stepDiagAut k a q (2 : Fin 4) := by
  rfl

/-- Diagonal `k`-algebra automorphism `σ_2` on `FourGenB2` scaling `x_0` by `(q 0 1)⁻¹` and
fixing `x_1, x_2, x_3`. -/
noncomputable abbrev fourGenSigma2 (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) :
    FourGenB2 k a q ≃ₐ[k] FourGenB2 k a q :=
  stepDiagAut k a q (1 : Fin 4)

theorem fourGenSigma2_def (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma2 k a q = stepDiagAut k a q (1 : Fin 4) := by
  rfl

/-- Explicit diagonal parameter vector `![(q 0 3)⁻¹, (q 1 3)⁻¹, (q 2 3)⁻¹, 1]` for `fourGenSigma4`
at stage `B_4`. -/
theorem fourGen_diagParam_B4 {k : Type u} [Field k] (q : Fin 4 → Fin 4 → kˣ) :
    stepDiagAutParam q (3 : Fin 4) = ![(q 0 3)⁻¹, (q 1 3)⁻¹, (q 2 3)⁻¹, 1] := by
  ext i
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · simp [stepDiagAutParam_apply]
  · simp [stepDiagAutParam_apply]
  · simp [stepDiagAutParam_apply]
  · simp [stepDiagAutParam_apply]
  · omega

/-- Explicit diagonal parameter vector `![(q 0 2)⁻¹, (q 1 2)⁻¹, 1, 1]` for `fourGenSigma3` at
stage `B_3`. -/
theorem fourGen_diagParam_B3 {k : Type u} [Field k] (q : Fin 4 → Fin 4 → kˣ) :
    stepDiagAutParam q (2 : Fin 4) = ![(q 0 2)⁻¹, (q 1 2)⁻¹, 1, 1] := by
  ext i
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · simp [stepDiagAutParam_apply]
  · simp [stepDiagAutParam_apply]
  · simp [stepDiagAutParam_apply]
  · simp [stepDiagAutParam_apply]
  · omega

/-- Explicit diagonal parameter vector `![(q 0 1)⁻¹, 1, 1, 1]` for `fourGenSigma2` at stage
`B_2`. -/
theorem fourGen_diagParam_B2 {k : Type u} [Field k] (q : Fin 4 → Fin 4 → kˣ) :
    stepDiagAutParam q (1 : Fin 4) = ![(q 0 1)⁻¹, 1, 1, 1] := by
  ext i
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · simp [stepDiagAutParam_apply]
  · simp [stepDiagAutParam_apply]
  · simp [stepDiagAutParam_apply]
  · simp [stepDiagAutParam_apply]
  · omega

end TableAndAlgebras

/-! ### 2. First Step: `B_4` to `B_3` (L669--698) -/

section FirstStep

/-- In the fourth coordinate grading on `FourGenB4`, generator `x_3` lies in degree `1`. -/
theorem fourGenB4_gen_three_mem_piece_one (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) :
    qciGen k a (qciStepParam q (3 : Fin 4)) 3 ∈
      qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4) 1 := by
  simpa using qciGen_mem_coordPiece k a (qciStepParam q (3 : Fin 4)) ha (3 : Fin 4) 3

/-- In the fourth coordinate grading on `FourGenB4`, every generator `x_i` with `i < 3` lies in
degree `0`. -/
theorem fourGenB4_gen_mem_piece_zero_of_lt (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) {i : Fin 4} (hi : i < (3 : Fin 4)) :
    qciGen k a (qciStepParam q (3 : Fin 4)) i ∈
      qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4) 0 := by
  have hmem := qciGen_mem_coordPiece k a (qciStepParam q (3 : Fin 4)) ha (3 : Fin 4) i
  rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne] at hmem

/-- Action of `fourGenSigma4` on `x_0`: `σ_4(x_0) = (q 0 3)⁻¹ • x_0`. -/
theorem fourGenSigma4_gen_zero (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma4 k a q (qciGen k a (qciStepParam q (3 : Fin 4)) 0) =
      ((q 0 3)⁻¹ : kˣ) • qciGen k a (qciStepParam q (3 : Fin 4)) 0 :=
  stepDiagAut_gen_of_lt k a q (by decide : (0 : Fin 4) < 3)

/-- Action of `fourGenSigma4` on `x_1`: `σ_4(x_1) = (q 1 3)⁻¹ • x_1`. -/
theorem fourGenSigma4_gen_one (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma4 k a q (qciGen k a (qciStepParam q (3 : Fin 4)) 1) =
      ((q 1 3)⁻¹ : kˣ) • qciGen k a (qciStepParam q (3 : Fin 4)) 1 :=
  stepDiagAut_gen_of_lt k a q (by decide : (1 : Fin 4) < 3)

/-- Action of `fourGenSigma4` on `x_2`: `σ_4(x_2) = (q 2 3)⁻¹ • x_2`. -/
theorem fourGenSigma4_gen_two (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma4 k a q (qciGen k a (qciStepParam q (3 : Fin 4)) 2) =
      ((q 2 3)⁻¹ : kˣ) • qciGen k a (qciStepParam q (3 : Fin 4)) 2 :=
  stepDiagAut_gen_of_lt k a q (by decide : (2 : Fin 4) < 3)

/-- Action of `fourGenSigma4` on `x_3`: `σ_4(x_3) = x_3`. -/
theorem fourGenSigma4_gen_three (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma4 k a q (qciGen k a (qciStepParam q (3 : Fin 4)) 3) =
      qciGen k a (qciStepParam q (3 : Fin 4)) 3 :=
  stepDiagAut_gen_of_le k a q (le_rfl : (3 : Fin 4) ≤ 3)

/-- Underlying untwisted value chain `x_i *_4 x_3 = (q i 3)⁻¹ x_i x_3 = x_3 x_i = x_3 *_4 x_i`
in `FourGenB4` for `i < 3`. -/
theorem fourGenB4_twist_mul_three_val (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) {i : Fin 4} (hi : i < (3 : Fin 4)) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (3 : Fin 4)) ha (3 : Fin 4)
    (stepTwistGen k a q ha (3 : Fin 4) i * stepTwistGen k a q ha (3 : Fin 4) 3).val =
        ((q i 3)⁻¹ : kˣ) •
          (qciGen k a (qciStepParam q (3 : Fin 4)) i *
            qciGen k a (qciStepParam q (3 : Fin 4)) 3) ∧
      ((q i 3)⁻¹ : kˣ) •
          (qciGen k a (qciStepParam q (3 : Fin 4)) i *
            qciGen k a (qciStepParam q (3 : Fin 4)) 3) =
        qciGen k a (qciStepParam q (3 : Fin 4)) 3 *
          qciGen k a (qciStepParam q (3 : Fin 4)) i ∧
      qciGen k a (qciStepParam q (3 : Fin 4)) 3 *
          qciGen k a (qciStepParam q (3 : Fin 4)) i =
        (stepTwistGen k a q ha (3 : Fin 4) 3 * stepTwistGen k a q ha (3 : Fin 4) i).val := by
  intro _
  have h3 := fourGenB4_gen_three_mem_piece_one k a q ha
  have hi0 := fourGenB4_gen_mem_piece_zero_of_lt k a q ha hi
  refine ⟨?_, ?_, ?_⟩
  · change (stepTwistGen k a q ha (3 : Fin 4) i *
        ⟨qciGen k a (qciStepParam q (3 : Fin 4)) 3⟩).val = _
    rw [leftZhangTwist_mul_val_of_mem _ _ _ _ h3, stepTwistGen_val, zpow_one,
      stepDiagAut_gen_of_lt k a q hi, smul_mul_assoc]
  · rw [qciGen_mul_of_lt hi, qciStepParam_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _),
      one_smul]
  · symm
    change (stepTwistGen k a q ha (3 : Fin 4) 3 *
        ⟨qciGen k a (qciStepParam q (3 : Fin 4)) i⟩).val = _
    rw [leftZhangTwist_mul_val_of_mem _ _ _ _ hi0, stepTwistGen_val, zpow_zero,
      AlgEquiv.one_apply]

/-- Twisted commutation `x_i *_4 x_3 = x_3 *_4 x_i` in the Zhang twist of `FourGenB4` for
`i = 0, 1, 2` (`i < 3`). -/
theorem fourGenB4_twist_comm_three (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) {i : Fin 4} (hi : i < (3 : Fin 4)) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (3 : Fin 4)) ha (3 : Fin 4)
    stepTwistGen k a q ha (3 : Fin 4) i * stepTwistGen k a q ha (3 : Fin 4) 3 =
      stepTwistGen k a q ha (3 : Fin 4) 3 * stepTwistGen k a q ha (3 : Fin 4) i :=
  stepTwistGen_mul_same_of_lt k a q ha hi

/-- Among the degree-zero generators `x_0, x_1, x_2`, the skew-commutation relations in the Zhang
twist of `FourGenB4` remain unchanged with parameter `q u v`. -/
theorem fourGenB4_twist_unchanged_of_lt (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) {u v : Fin 4} (huv : u < v)
    (hv : v < (3 : Fin 4)) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (3 : Fin 4)) ha (3 : Fin 4)
    stepTwistGen k a q ha (3 : Fin 4) u * stepTwistGen k a q ha (3 : Fin 4) v =
      (q u v : k) •
        (stepTwistGen k a q ha (3 : Fin 4) v * stepTwistGen k a q ha (3 : Fin 4) u) := by
  intro _
  have hrel : stepTwistGen k a q ha (3 : Fin 4) u * stepTwistGen k a q ha (3 : Fin 4) v =
      (qciStepParam q (2 : Fin 4) u v : k) •
        (stepTwistGen k a q ha (3 : Fin 4) v * stepTwistGen k a q ha (3 : Fin 4) u) :=
    stepTwistGen_mul_of_lt k a q ha (m := 2) (by decide) huv
  have hv2 : v ≤ (2 : Fin 4) := Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hv)
  rwa [qciStepParam_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv2 h] at hrel

/-- First-step `k`-algebra isomorphism `φ_4 : B_3 ≃ₐ[k] B_4^{σ_4}` with respect to the fourth
coordinate grading. -/
noncomputable def fourGenPhi4 (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (3 : Fin 4)) ha (3 : Fin 4)
    FourGenB3 k a q ≃ₐ[k]
      LeftZhangTwist (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4))
        (fourGenSigma4 k a q) (stepDiagAut_mem_coordPiece k a q (3 : Fin 4)) :=
  stepTwistAlgEquiv k a q ha (m := 2) (by decide)

theorem fourGenPhi4_def (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ)
    (ha : ∀ i : Fin 4, 2 ≤ a i) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (3 : Fin 4)) ha (3 : Fin 4)
    fourGenPhi4 k a q ha = stepTwistAlgEquiv k a q ha (m := 2) (by decide) := by
  rfl

/-- Image of the `i`-th generator under `fourGenPhi4`. -/
theorem fourGenPhi4_gen (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ)
    (ha : ∀ i : Fin 4, 2 ≤ a i) (i : Fin 4) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (3 : Fin 4)) ha (3 : Fin 4)
    fourGenPhi4 k a q ha (qciGen k a (qciStepParam q (2 : Fin 4)) i) =
      stepTwistGen k a q ha (3 : Fin 4) i := by
  intro _
  have happ : stepTwistAlgEquiv k a q ha (m := 2) (Nat.lt_succ_self 3)
        (qciGen k a (qciStepParam q (2 : Fin 4)) i) =
      stepTwistAlgHom k a q ha (m := 2) (Nat.lt_succ_self 3)
        (qciGen k a (qciStepParam q (2 : Fin 4)) i) :=
    stepTwistAlgEquiv_apply k a q ha (m := 2) (Nat.lt_succ_self 3)
      (qciGen k a (qciStepParam q (2 : Fin 4)) i)
  have hgen : stepTwistAlgHom k a q ha (m := 2) (Nat.lt_succ_self 3)
        (qciGen k a (qciStepParam q (2 : Fin 4)) i) =
      stepTwistGen k a q ha (3 : Fin 4) i :=
    stepTwistAlgHom_gen k a q ha (m := 2) (Nat.lt_succ_self 3) i
  rw [fourGenPhi4_def]
  exact happ.trans hgen

/-- Explicit three-factor ordered monomial formula for `fourGenPhi4`:
`(x^α) φ_4 = q_{03}^{-α_0 α_3} q_{13}^{-α_1 α_3} q_{23}^{-α_2 α_3} • x^α`. -/
theorem fourGenPhi4_monomial (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) (α : Fin 4 → ℕ) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (3 : Fin 4)) ha (3 : Fin 4)
    (fourGenPhi4 k a q ha (qciMonomial k a (qciStepParam q (2 : Fin 4)) α)).val =
      ((q 0 3) ^ (-((α 0 : ℤ) * (α 3 : ℤ))) *
        (q 1 3) ^ (-((α 1 : ℤ) * (α 3 : ℤ))) *
        (q 2 3) ^ (-((α 2 : ℤ) * (α 3 : ℤ)))) •
        qciMonomial k a (qciStepParam q (3 : Fin 4)) α := by
  intro _
  have hm2 : 2 + 1 < 4 := Nat.lt_succ_self 3
  let j : Fin 4 := ⟨2 + 1, hm2⟩
  let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
    qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  have happ : (stepTwistAlgEquiv k a q ha (m := 2) hm2
        (qciMonomial k a (qciStepParam q (2 : Fin 4)) α)).val =
      (stepTwistAlgHom k a q ha (m := 2) hm2
        (qciMonomial k a (qciStepParam q (2 : Fin 4)) α)).val :=
    congrArg LeftZhangTwist.val (stepTwistAlgEquiv_apply k a q ha (m := 2) hm2
      (qciMonomial k a (qciStepParam q (2 : Fin 4)) α))
  have hmon : (stepTwistAlgHom k a q ha (m := 2) hm2
        (qciMonomial k a (qciStepParam q (2 : Fin 4)) α)).val =
      (stepMonomialFactor q (3 : Fin 4) α : kˣ) •
        qciMonomial k a (qciStepParam q (3 : Fin 4)) α :=
    stepTwistAlgHom_monomial k a q ha (m := 2) hm2 α
  rw [fourGenPhi4_def, happ, hmon]
  congr 1
  have hset : Finset.univ.filter (· < (3 : Fin 4)) = ({0, 1, 2} : Finset (Fin 4)) := by decide
  rw [stepMonomialFactor_def, hset,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    mul_assoc]

/-- First-step transported `FourGenB3`-module `M_3 = R_4 F_{σ_4}(M̃_4)` attached to a fourth
coordinate graded `FourGenB4`-module `M̃_4`. -/
noncomputable abbrev fourGenTransport4To3 (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M4 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4))) :
    ModuleCat.{u} (FourGenB3 k a q) :=
  stepTransportObj k a q ha (m := 2) (by decide) M4

/-- Action of `x_0` on a homogeneous element `m` of degree `r` in `M̃_4` under the `FourGenB3`
structure: `x_0 •_3 m = (q 0 3)^{-r} • (x_0 •_4 m)`. -/
theorem fourGenMod3_gen_zero_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M4 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)))
    {r : ℤ} {m : M4} (hm : m ∈ M4.grading.piece r) :
    ((qciGen k a (qciStepParam q (2 : Fin 4)) 0 •
        (show fourGenTransport4To3 k a q ha M4 from m)) : M4) =
      ((q 0 3) ^ (-r) : kˣ) • (qciGen k a (qciStepParam q (3 : Fin 4)) 0 • m) :=
  stepMod_gen_smul_of_lt k a q ha (m := 2) (by decide) M4 hm (by decide : (0 : Fin 4) < 3)

/-- Action of `x_1` on a homogeneous element `m` of degree `r` in `M̃_4` under the `FourGenB3`
structure: `x_1 •_3 m = (q 1 3)^{-r} • (x_1 •_4 m)`. -/
theorem fourGenMod3_gen_one_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M4 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)))
    {r : ℤ} {m : M4} (hm : m ∈ M4.grading.piece r) :
    ((qciGen k a (qciStepParam q (2 : Fin 4)) 1 •
        (show fourGenTransport4To3 k a q ha M4 from m)) : M4) =
      ((q 1 3) ^ (-r) : kˣ) • (qciGen k a (qciStepParam q (3 : Fin 4)) 1 • m) :=
  stepMod_gen_smul_of_lt k a q ha (m := 2) (by decide) M4 hm (by decide : (1 : Fin 4) < 3)

/-- Action of `x_2` on a homogeneous element `m` of degree `r` in `M̃_4` under the `FourGenB3`
structure: `x_2 •_3 m = (q 2 3)^{-r} • (x_2 •_4 m)`. -/
theorem fourGenMod3_gen_two_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M4 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)))
    {r : ℤ} {m : M4} (hm : m ∈ M4.grading.piece r) :
    ((qciGen k a (qciStepParam q (2 : Fin 4)) 2 •
        (show fourGenTransport4To3 k a q ha M4 from m)) : M4) =
      ((q 2 3) ^ (-r) : kˣ) • (qciGen k a (qciStepParam q (3 : Fin 4)) 2 • m) :=
  stepMod_gen_smul_of_lt k a q ha (m := 2) (by decide) M4 hm (by decide : (2 : Fin 4) < 3)

/-- Action of `x_3` on a homogeneous element `m` of degree `r` in `M̃_4` under the `FourGenB3`
structure: `x_3 •_3 m = x_3 •_4 m`. -/
theorem fourGenMod3_gen_three_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M4 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (3 : Fin 4)) (3 : Fin 4)))
    {r : ℤ} {m : M4} (hm : m ∈ M4.grading.piece r) :
    ((qciGen k a (qciStepParam q (2 : Fin 4)) 3 •
        (show fourGenTransport4To3 k a q ha M4 from m)) : M4) =
      qciGen k a (qciStepParam q (3 : Fin 4)) 3 • m :=
  stepMod_gen_smul_of_le k a q ha (m := 2) (by decide) M4 hm (le_rfl : (3 : Fin 4) ≤ 3)

end FirstStep

/-! ### 3. Second Step: `B_3` to `B_2` (L700--733) -/

section SecondStep

/-- In the third coordinate grading on `FourGenB3`, generator `x_2` lies in degree `1`. -/
theorem fourGenB3_gen_two_mem_piece_one (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) :
    qciGen k a (qciStepParam q (2 : Fin 4)) 2 ∈
      qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4) 1 := by
  simpa using qciGen_mem_coordPiece k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4) 2

/-- In the third coordinate grading on `FourGenB3`, every generator `x_i` with `i ≠ 2` lies in
degree `0`. -/
theorem fourGenB3_gen_mem_piece_zero_of_ne (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) {i : Fin 4} (hi : i ≠ (2 : Fin 4)) :
    qciGen k a (qciStepParam q (2 : Fin 4)) i ∈
      qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4) 0 := by
  have hmem := qciGen_mem_coordPiece k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4) i
  rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hi] at hmem

/-- Action of `fourGenSigma3` on `x_0`: `σ_3(x_0) = (q 0 2)⁻¹ • x_0`. -/
theorem fourGenSigma3_gen_zero (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma3 k a q (qciGen k a (qciStepParam q (2 : Fin 4)) 0) =
      ((q 0 2)⁻¹ : kˣ) • qciGen k a (qciStepParam q (2 : Fin 4)) 0 :=
  stepDiagAut_gen_of_lt k a q (by decide : (0 : Fin 4) < 2)

/-- Action of `fourGenSigma3` on `x_1`: `σ_3(x_1) = (q 1 2)⁻¹ • x_1`. -/
theorem fourGenSigma3_gen_one (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma3 k a q (qciGen k a (qciStepParam q (2 : Fin 4)) 1) =
      ((q 1 2)⁻¹ : kˣ) • qciGen k a (qciStepParam q (2 : Fin 4)) 1 :=
  stepDiagAut_gen_of_lt k a q (by decide : (1 : Fin 4) < 2)

/-- Action of `fourGenSigma3` on `x_2`: `σ_3(x_2) = x_2`. -/
theorem fourGenSigma3_gen_two (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma3 k a q (qciGen k a (qciStepParam q (2 : Fin 4)) 2) =
      qciGen k a (qciStepParam q (2 : Fin 4)) 2 :=
  stepDiagAut_gen_of_le k a q (le_rfl : (2 : Fin 4) ≤ 2)

/-- Action of `fourGenSigma3` on `x_3`: `σ_3(x_3) = x_3`. -/
theorem fourGenSigma3_gen_three (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma3 k a q (qciGen k a (qciStepParam q (2 : Fin 4)) 3) =
      qciGen k a (qciStepParam q (2 : Fin 4)) 3 :=
  stepDiagAut_gen_of_le k a q (by decide : (2 : Fin 4) ≤ 3)

/-- Centrality of generator `x_3` in `FourGenB3`. -/
theorem fourGenB3_gen_three_central {k : Type u} [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (y : FourGenB3 k a q) :
    qciGen k a (qciStepParam q (2 : Fin 4)) 3 * y =
      y * qciGen k a (qciStepParam q (2 : Fin 4)) 3 :=
  qciStepGen_central_of_gt a q (by decide : (2 : Fin 4) < 3) y

/-- Underlying untwisted value chain `x_i *_3 x_2 = (q i 2)⁻¹ x_i x_2 = x_2 x_i = x_2 *_3 x_i`
in `FourGenB3` for `i < 2` (`i = 0, 1`). -/
theorem fourGenB3_twist_mul_two_val (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) {i : Fin 4} (hi : i < (2 : Fin 4)) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4)
    (stepTwistGen k a q ha (2 : Fin 4) i * stepTwistGen k a q ha (2 : Fin 4) 2).val =
        ((q i 2)⁻¹ : kˣ) •
          (qciGen k a (qciStepParam q (2 : Fin 4)) i *
            qciGen k a (qciStepParam q (2 : Fin 4)) 2) ∧
      ((q i 2)⁻¹ : kˣ) •
          (qciGen k a (qciStepParam q (2 : Fin 4)) i *
            qciGen k a (qciStepParam q (2 : Fin 4)) 2) =
        qciGen k a (qciStepParam q (2 : Fin 4)) 2 *
          qciGen k a (qciStepParam q (2 : Fin 4)) i ∧
      qciGen k a (qciStepParam q (2 : Fin 4)) 2 *
          qciGen k a (qciStepParam q (2 : Fin 4)) i =
        (stepTwistGen k a q ha (2 : Fin 4) 2 * stepTwistGen k a q ha (2 : Fin 4) i).val := by
  intro _
  have h2 := fourGenB3_gen_two_mem_piece_one k a q ha
  have hi0 := fourGenB3_gen_mem_piece_zero_of_ne k a q ha hi.ne
  refine ⟨?_, ?_, ?_⟩
  · change (stepTwistGen k a q ha (2 : Fin 4) i *
        ⟨qciGen k a (qciStepParam q (2 : Fin 4)) 2⟩).val = _
    rw [leftZhangTwist_mul_val_of_mem _ _ _ _ h2, stepTwistGen_val, zpow_one,
      stepDiagAut_gen_of_lt k a q hi, smul_mul_assoc]
  · rw [qciGen_mul_of_lt hi, qciStepParam_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _),
      one_smul]
  · symm
    change (stepTwistGen k a q ha (2 : Fin 4) 2 *
        ⟨qciGen k a (qciStepParam q (2 : Fin 4)) i⟩).val = _
    rw [leftZhangTwist_mul_val_of_mem _ _ _ _ hi0, stepTwistGen_val, zpow_zero,
      AlgEquiv.one_apply]

/-- Twisted commutation `x_i *_3 x_2 = x_2 *_3 x_i` in the Zhang twist of `FourGenB3` for
`i = 0, 1` (`i < 2`). -/
theorem fourGenB3_twist_comm_two (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) {i : Fin 4} (hi : i < (2 : Fin 4)) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4)
    stepTwistGen k a q ha (2 : Fin 4) i * stepTwistGen k a q ha (2 : Fin 4) 2 =
      stepTwistGen k a q ha (2 : Fin 4) 2 * stepTwistGen k a q ha (2 : Fin 4) i :=
  stepTwistGen_mul_same_of_lt k a q ha hi

/-- Twisted commutation `x_2 *_3 x_3 = x_3 *_3 x_2` in the Zhang twist of `FourGenB3`. -/
theorem fourGenB3_twist_comm_two_three (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4)
    stepTwistGen k a q ha (2 : Fin 4) 2 * stepTwistGen k a q ha (2 : Fin 4) 3 =
      stepTwistGen k a q ha (2 : Fin 4) 3 * stepTwistGen k a q ha (2 : Fin 4) 2 := by
  intro _
  have hrel : stepTwistGen k a q ha (2 : Fin 4) 2 * stepTwistGen k a q ha (2 : Fin 4) 3 =
      (qciStepParam q (1 : Fin 4) 2 3 : k) •
        (stepTwistGen k a q ha (2 : Fin 4) 3 * stepTwistGen k a q ha (2 : Fin 4) 2) :=
    stepTwistGen_mul_of_lt k a q ha (m := 1) (by decide) (by decide : (2 : Fin 4) < 3)
  simpa [qciStepParam_apply] using hrel

/-- In the Zhang twist of `FourGenB3`, generator `x_3` commutes with all four generators. -/
theorem fourGenB3_twist_comm_three (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) (i : Fin 4) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4)
    stepTwistGen k a q ha (2 : Fin 4) i * stepTwistGen k a q ha (2 : Fin 4) 3 =
      stepTwistGen k a q ha (2 : Fin 4) 3 * stepTwistGen k a q ha (2 : Fin 4) i := by
  intro _
  rcases lt_trichotomy i (3 : Fin 4) with hi | rfl | hi
  · have hrel : stepTwistGen k a q ha (2 : Fin 4) i * stepTwistGen k a q ha (2 : Fin 4) 3 =
        (qciStepParam q (1 : Fin 4) i 3 : k) •
          (stepTwistGen k a q ha (2 : Fin 4) 3 * stepTwistGen k a q ha (2 : Fin 4) i) :=
      stepTwistGen_mul_of_lt k a q ha (m := 1) (by decide) hi
    simpa [qciStepParam_apply] using hrel
  · rfl
  · omega

/-- Second-step `k`-algebra isomorphism `φ_3 : B_2 ≃ₐ[k] B_3^{σ_3}` with respect to the third
coordinate grading. -/
noncomputable def fourGenPhi3 (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4)
    FourGenB2 k a q ≃ₐ[k]
      LeftZhangTwist (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4))
        (fourGenSigma3 k a q) (stepDiagAut_mem_coordPiece k a q (2 : Fin 4)) :=
  stepTwistAlgEquiv k a q ha (m := 1) (by decide)

theorem fourGenPhi3_def (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ)
    (ha : ∀ i : Fin 4, 2 ≤ a i) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4)
    fourGenPhi3 k a q ha = stepTwistAlgEquiv k a q ha (m := 1) (by decide) := by
  rfl

/-- Image of the `i`-th generator under `fourGenPhi3`. -/
theorem fourGenPhi3_gen (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ)
    (ha : ∀ i : Fin 4, 2 ≤ a i) (i : Fin 4) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4)
    fourGenPhi3 k a q ha (qciGen k a (qciStepParam q (1 : Fin 4)) i) =
      stepTwistGen k a q ha (2 : Fin 4) i := by
  intro _
  have hm1 : 1 + 1 < 4 := Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)
  have happ : stepTwistAlgEquiv k a q ha (m := 1) hm1
        (qciGen k a (qciStepParam q (1 : Fin 4)) i) =
      stepTwistAlgHom k a q ha (m := 1) hm1
        (qciGen k a (qciStepParam q (1 : Fin 4)) i) :=
    stepTwistAlgEquiv_apply k a q ha (m := 1) hm1
      (qciGen k a (qciStepParam q (1 : Fin 4)) i)
  have hgen : stepTwistAlgHom k a q ha (m := 1) hm1
        (qciGen k a (qciStepParam q (1 : Fin 4)) i) =
      stepTwistGen k a q ha (2 : Fin 4) i :=
    stepTwistAlgHom_gen k a q ha (m := 1) hm1 i
  rw [fourGenPhi3_def]
  exact happ.trans hgen

/-- Explicit two-factor ordered monomial formula for `fourGenPhi3`:
`(x^α) φ_3 = q_{02}^{-α_0 α_2} q_{12}^{-α_1 α_2} • x^α`. -/
theorem fourGenPhi3_monomial (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) (α : Fin 4 → ℕ) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (2 : Fin 4)) ha (2 : Fin 4)
    (fourGenPhi3 k a q ha (qciMonomial k a (qciStepParam q (1 : Fin 4)) α)).val =
      ((q 0 2) ^ (-((α 0 : ℤ) * (α 2 : ℤ))) *
        (q 1 2) ^ (-((α 1 : ℤ) * (α 2 : ℤ)))) •
        qciMonomial k a (qciStepParam q (2 : Fin 4)) α := by
  intro _
  have hm1 : 1 + 1 < 4 := Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)
  let j : Fin 4 := ⟨1 + 1, hm1⟩
  let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
    qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  have happ : (stepTwistAlgEquiv k a q ha (m := 1) hm1
        (qciMonomial k a (qciStepParam q (1 : Fin 4)) α)).val =
      (stepTwistAlgHom k a q ha (m := 1) hm1
        (qciMonomial k a (qciStepParam q (1 : Fin 4)) α)).val :=
    congrArg LeftZhangTwist.val (stepTwistAlgEquiv_apply k a q ha (m := 1) hm1
      (qciMonomial k a (qciStepParam q (1 : Fin 4)) α))
  have hmon : (stepTwistAlgHom k a q ha (m := 1) hm1
        (qciMonomial k a (qciStepParam q (1 : Fin 4)) α)).val =
      (stepMonomialFactor q (2 : Fin 4) α : kˣ) •
        qciMonomial k a (qciStepParam q (2 : Fin 4)) α :=
    stepTwistAlgHom_monomial k a q ha (m := 1) hm1 α
  rw [fourGenPhi3_def, happ, hmon]
  congr 1
  have hset : Finset.univ.filter (· < (2 : Fin 4)) = ({0, 1} : Finset (Fin 4)) := by decide
  rw [stepMonomialFactor_def, hset, Finset.prod_insert (by decide), Finset.prod_singleton]

/-- Second-step transported `FourGenB2`-module `M_2 = R_3 F_{σ_3}(M̃_3)` attached to a third
coordinate graded `FourGenB3`-module `M̃_3`. -/
noncomputable abbrev fourGenTransport3To2 (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M3 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4))) :
    ModuleCat.{u} (FourGenB2 k a q) :=
  stepTransportObj k a q ha (m := 1) (by decide) M3

/-- Action of `x_0` on a homogeneous element `m` of degree `s` in `M̃_3` under the `FourGenB2`
structure: `x_0 •_2 m = (q 0 2)^{-s} • (x_0 •_3 m)`. -/
theorem fourGenMod2_gen_zero_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M3 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)))
    {s : ℤ} {m : M3} (hm : m ∈ M3.grading.piece s) :
    ((qciGen k a (qciStepParam q (1 : Fin 4)) 0 •
        (show fourGenTransport3To2 k a q ha M3 from m)) : M3) =
      ((q 0 2) ^ (-s) : kˣ) • (qciGen k a (qciStepParam q (2 : Fin 4)) 0 • m) :=
  stepMod_gen_smul_of_lt k a q ha (m := 1) (by decide) M3 hm (by decide : (0 : Fin 4) < 2)

/-- Action of `x_1` on a homogeneous element `m` of degree `s` in `M̃_3` under the `FourGenB2`
structure: `x_1 •_2 m = (q 1 2)^{-s} • (x_1 •_3 m)`. -/
theorem fourGenMod2_gen_one_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M3 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)))
    {s : ℤ} {m : M3} (hm : m ∈ M3.grading.piece s) :
    ((qciGen k a (qciStepParam q (1 : Fin 4)) 1 •
        (show fourGenTransport3To2 k a q ha M3 from m)) : M3) =
      ((q 1 2) ^ (-s) : kˣ) • (qciGen k a (qciStepParam q (2 : Fin 4)) 1 • m) :=
  stepMod_gen_smul_of_lt k a q ha (m := 1) (by decide) M3 hm (by decide : (1 : Fin 4) < 2)

/-- Action of `x_2` on a homogeneous element `m` of degree `s` in `M̃_3` under the `FourGenB2`
structure: `x_2 •_2 m = x_2 •_3 m`. -/
theorem fourGenMod2_gen_two_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M3 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)))
    {s : ℤ} {m : M3} (hm : m ∈ M3.grading.piece s) :
    ((qciGen k a (qciStepParam q (1 : Fin 4)) 2 •
        (show fourGenTransport3To2 k a q ha M3 from m)) : M3) =
      qciGen k a (qciStepParam q (2 : Fin 4)) 2 • m :=
  stepMod_gen_smul_of_le k a q ha (m := 1) (by decide) M3 hm (le_rfl : (2 : Fin 4) ≤ 2)

/-- Action of `x_3` on a homogeneous element `m` of degree `s` in `M̃_3` under the `FourGenB2`
structure: `x_3 •_2 m = x_3 •_3 m`. -/
theorem fourGenMod2_gen_three_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M3 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (2 : Fin 4)) (2 : Fin 4)))
    {s : ℤ} {m : M3} (hm : m ∈ M3.grading.piece s) :
    ((qciGen k a (qciStepParam q (1 : Fin 4)) 3 •
        (show fourGenTransport3To2 k a q ha M3 from m)) : M3) =
      qciGen k a (qciStepParam q (2 : Fin 4)) 3 • m :=
  stepMod_gen_smul_of_le k a q ha (m := 1) (by decide) M3 hm (by decide : (2 : Fin 4) ≤ 3)

end SecondStep

/-! ### 4. Third Step (`B_2` to `B_1`), Three-Step Chain, and Field Descent (L735--766) -/

section ThirdStepAndChain

/-- In the second coordinate grading on `FourGenB2`, generator `x_1` lies in degree `1`. -/
theorem fourGenB2_gen_one_mem_piece_one (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) :
    qciGen k a (qciStepParam q (1 : Fin 4)) 1 ∈
      qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4) 1 := by
  simpa using qciGen_mem_coordPiece k a (qciStepParam q (1 : Fin 4)) ha (1 : Fin 4) 1

/-- In the second coordinate grading on `FourGenB2`, every generator `x_i` with `i ≠ 1` lies in
degree `0`. -/
theorem fourGenB2_gen_mem_piece_zero_of_ne (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) {i : Fin 4} (hi : i ≠ (1 : Fin 4)) :
    qciGen k a (qciStepParam q (1 : Fin 4)) i ∈
      qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4) 0 := by
  have hmem := qciGen_mem_coordPiece k a (qciStepParam q (1 : Fin 4)) ha (1 : Fin 4) i
  rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hi] at hmem

/-- Action of `fourGenSigma2` on `x_0`: `σ_2(x_0) = (q 0 1)⁻¹ • x_0`. -/
theorem fourGenSigma2_gen_zero (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma2 k a q (qciGen k a (qciStepParam q (1 : Fin 4)) 0) =
      ((q 0 1)⁻¹ : kˣ) • qciGen k a (qciStepParam q (1 : Fin 4)) 0 :=
  stepDiagAut_gen_of_lt k a q (by decide : (0 : Fin 4) < 1)

/-- Action of `fourGenSigma2` on `x_1`: `σ_2(x_1) = x_1`. -/
theorem fourGenSigma2_gen_one (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma2 k a q (qciGen k a (qciStepParam q (1 : Fin 4)) 1) =
      qciGen k a (qciStepParam q (1 : Fin 4)) 1 :=
  stepDiagAut_gen_of_le k a q (le_rfl : (1 : Fin 4) ≤ 1)

/-- Action of `fourGenSigma2` on `x_2`: `σ_2(x_2) = x_2`. -/
theorem fourGenSigma2_gen_two (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma2 k a q (qciGen k a (qciStepParam q (1 : Fin 4)) 2) =
      qciGen k a (qciStepParam q (1 : Fin 4)) 2 :=
  stepDiagAut_gen_of_le k a q (by decide : (1 : Fin 4) ≤ 2)

/-- Action of `fourGenSigma2` on `x_3`: `σ_2(x_3) = x_3`. -/
theorem fourGenSigma2_gen_three (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) :
    fourGenSigma2 k a q (qciGen k a (qciStepParam q (1 : Fin 4)) 3) =
      qciGen k a (qciStepParam q (1 : Fin 4)) 3 :=
  stepDiagAut_gen_of_le k a q (by decide : (1 : Fin 4) ≤ 3)

/-- Centrality of generator `x_2` in `FourGenB2`. -/
theorem fourGenB2_gen_two_central {k : Type u} [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (y : FourGenB2 k a q) :
    qciGen k a (qciStepParam q (1 : Fin 4)) 2 * y =
      y * qciGen k a (qciStepParam q (1 : Fin 4)) 2 :=
  qciStepGen_central_of_gt a q (by decide : (1 : Fin 4) < 2) y

/-- Centrality of generator `x_3` in `FourGenB2`. -/
theorem fourGenB2_gen_three_central {k : Type u} [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (y : FourGenB2 k a q) :
    qciGen k a (qciStepParam q (1 : Fin 4)) 3 * y =
      y * qciGen k a (qciStepParam q (1 : Fin 4)) 3 :=
  qciStepGen_central_of_gt a q (by decide : (1 : Fin 4) < 3) y

/-- Underlying untwisted value chain `x_0 *_2 x_1 = (q 0 1)⁻¹ x_0 x_1 = x_1 x_0 = x_1 *_2 x_0`
in `FourGenB2`. -/
theorem fourGenB2_twist_mul_zero_one_val (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (1 : Fin 4)) ha (1 : Fin 4)
    (stepTwistGen k a q ha (1 : Fin 4) 0 * stepTwistGen k a q ha (1 : Fin 4) 1).val =
        ((q 0 1)⁻¹ : kˣ) •
          (qciGen k a (qciStepParam q (1 : Fin 4)) 0 *
            qciGen k a (qciStepParam q (1 : Fin 4)) 1) ∧
      ((q 0 1)⁻¹ : kˣ) •
          (qciGen k a (qciStepParam q (1 : Fin 4)) 0 *
            qciGen k a (qciStepParam q (1 : Fin 4)) 1) =
        qciGen k a (qciStepParam q (1 : Fin 4)) 1 *
          qciGen k a (qciStepParam q (1 : Fin 4)) 0 ∧
      qciGen k a (qciStepParam q (1 : Fin 4)) 1 *
          qciGen k a (qciStepParam q (1 : Fin 4)) 0 =
        (stepTwistGen k a q ha (1 : Fin 4) 1 * stepTwistGen k a q ha (1 : Fin 4) 0).val := by
  intro _
  have h1 := fourGenB2_gen_one_mem_piece_one k a q ha
  have h0 := fourGenB2_gen_mem_piece_zero_of_ne k a q ha (by decide : (0 : Fin 4) ≠ 1)
  refine ⟨?_, ?_, ?_⟩
  · change (stepTwistGen k a q ha (1 : Fin 4) 0 *
        ⟨qciGen k a (qciStepParam q (1 : Fin 4)) 1⟩).val = _
    rw [leftZhangTwist_mul_val_of_mem _ _ _ _ h1, stepTwistGen_val, zpow_one,
      stepDiagAut_gen_of_lt k a q (by decide : (0 : Fin 4) < 1), smul_mul_assoc]
  · rw [qciGen_mul_of_lt (by decide : (0 : Fin 4) < 1), qciStepParam_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Units.smul_def, smul_smul,
      Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  · symm
    change (stepTwistGen k a q ha (1 : Fin 4) 1 *
        ⟨qciGen k a (qciStepParam q (1 : Fin 4)) 0⟩).val = _
    rw [leftZhangTwist_mul_val_of_mem _ _ _ _ h0, stepTwistGen_val, zpow_zero,
      AlgEquiv.one_apply]

/-- Twisted commutation `x_0 *_2 x_1 = x_1 *_2 x_0` in the Zhang twist of `FourGenB2`. -/
theorem fourGenB2_twist_comm_zero_one (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (1 : Fin 4)) ha (1 : Fin 4)
    stepTwistGen k a q ha (1 : Fin 4) 0 * stepTwistGen k a q ha (1 : Fin 4) 1 =
      stepTwistGen k a q ha (1 : Fin 4) 1 * stepTwistGen k a q ha (1 : Fin 4) 0 :=
  stepTwistGen_mul_same_of_lt k a q ha (by decide : (0 : Fin 4) < 1)

/-- In the Zhang twist of `FourGenB2`, generators `x_2` and `x_3` commute with all four
generators. -/
theorem fourGenB2_twist_comm_of_gt_one (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) {ℓ : Fin 4} (hℓ : (1 : Fin 4) < ℓ)
    (i : Fin 4) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (1 : Fin 4)) ha (1 : Fin 4)
    stepTwistGen k a q ha (1 : Fin 4) i * stepTwistGen k a q ha (1 : Fin 4) ℓ =
      stepTwistGen k a q ha (1 : Fin 4) ℓ * stepTwistGen k a q ha (1 : Fin 4) i := by
  intro _
  rcases lt_trichotomy i ℓ with hiℓ | rfl | hℓi
  · have hrel : stepTwistGen k a q ha (1 : Fin 4) i * stepTwistGen k a q ha (1 : Fin 4) ℓ =
        (qciStepParam q (0 : Fin 4) i ℓ : k) •
          (stepTwistGen k a q ha (1 : Fin 4) ℓ * stepTwistGen k a q ha (1 : Fin 4) i) :=
      stepTwistGen_mul_of_lt k a q ha (m := 0) (by decide) hiℓ
    have hnℓ : ¬ ℓ ≤ (0 : Fin 4) := not_le_of_gt (lt_trans (by decide : (0 : Fin 4) < 1) hℓ)
    rwa [qciStepParam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnℓ,
      Units.val_one, one_smul] at hrel
  · rfl
  · have hrel : stepTwistGen k a q ha (1 : Fin 4) ℓ * stepTwistGen k a q ha (1 : Fin 4) i =
        (qciStepParam q (0 : Fin 4) ℓ i : k) •
          (stepTwistGen k a q ha (1 : Fin 4) i * stepTwistGen k a q ha (1 : Fin 4) ℓ) :=
      stepTwistGen_mul_of_lt k a q ha (m := 0) (by decide) hℓi
    have hni : ¬ i ≤ (0 : Fin 4) :=
      not_le_of_gt (lt_trans (lt_trans (by decide : (0 : Fin 4) < 1) hℓ) hℓi)
    rw [qciStepParam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hni,
      Units.val_one, one_smul] at hrel
    exact hrel.symm

/-- Third-step `k`-algebra isomorphism `φ_2 : B_1 ≃ₐ[k] B_2^{σ_2}` with respect to the second
coordinate grading. -/
noncomputable def fourGenPhi2 (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (1 : Fin 4)) ha (1 : Fin 4)
    FourGenB1 k a q ≃ₐ[k]
      LeftZhangTwist (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4))
        (fourGenSigma2 k a q) (stepDiagAut_mem_coordPiece k a q (1 : Fin 4)) :=
  stepTwistAlgEquiv k a q ha (m := 0) (by decide)

theorem fourGenPhi2_def (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ)
    (ha : ∀ i : Fin 4, 2 ≤ a i) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (1 : Fin 4)) ha (1 : Fin 4)
    fourGenPhi2 k a q ha = stepTwistAlgEquiv k a q ha (m := 0) (by decide) := by
  rfl

/-- Image of the `i`-th generator under `fourGenPhi2`. -/
theorem fourGenPhi2_gen (k : Type u) [Field k] (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ)
    (ha : ∀ i : Fin 4, 2 ≤ a i) (i : Fin 4) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (1 : Fin 4)) ha (1 : Fin 4)
    fourGenPhi2 k a q ha (qciGen k a (qciStepParam q (0 : Fin 4)) i) =
      stepTwistGen k a q ha (1 : Fin 4) i := by
  intro _
  have hm0 : 0 + 1 < 4 :=
    Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3))
  have happ : stepTwistAlgEquiv k a q ha (m := 0) hm0
        (qciGen k a (qciStepParam q (0 : Fin 4)) i) =
      stepTwistAlgHom k a q ha (m := 0) hm0
        (qciGen k a (qciStepParam q (0 : Fin 4)) i) :=
    stepTwistAlgEquiv_apply k a q ha (m := 0) hm0
      (qciGen k a (qciStepParam q (0 : Fin 4)) i)
  have hgen : stepTwistAlgHom k a q ha (m := 0) hm0
        (qciGen k a (qciStepParam q (0 : Fin 4)) i) =
      stepTwistGen k a q ha (1 : Fin 4) i :=
    stepTwistAlgHom_gen k a q ha (m := 0) hm0 i
  rw [fourGenPhi2_def]
  exact happ.trans hgen

/-- Explicit single-factor ordered monomial formula for `fourGenPhi2`:
`(x^α) φ_2 = q_{01}^{-α_0 α_1} • x^α`. -/
theorem fourGenPhi2_monomial (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i) (α : Fin 4 → ℕ) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)) :=
      qciCoordGradedAlgebra k a (qciStepParam q (1 : Fin 4)) ha (1 : Fin 4)
    (fourGenPhi2 k a q ha (qciMonomial k a (qciStepParam q (0 : Fin 4)) α)).val =
      ((q 0 1) ^ (-((α 0 : ℤ) * (α 1 : ℤ)))) •
        qciMonomial k a (qciStepParam q (1 : Fin 4)) α := by
  intro _
  have hm0 : 0 + 1 < 4 :=
    Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3))
  let j : Fin 4 := ⟨0 + 1, hm0⟩
  let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
    qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  have happ : (stepTwistAlgEquiv k a q ha (m := 0) hm0
        (qciMonomial k a (qciStepParam q (0 : Fin 4)) α)).val =
      (stepTwistAlgHom k a q ha (m := 0) hm0
        (qciMonomial k a (qciStepParam q (0 : Fin 4)) α)).val :=
    congrArg LeftZhangTwist.val (stepTwistAlgEquiv_apply k a q ha (m := 0) hm0
      (qciMonomial k a (qciStepParam q (0 : Fin 4)) α))
  have hmon : (stepTwistAlgHom k a q ha (m := 0) hm0
        (qciMonomial k a (qciStepParam q (0 : Fin 4)) α)).val =
      (stepMonomialFactor q (1 : Fin 4) α : kˣ) •
        qciMonomial k a (qciStepParam q (1 : Fin 4)) α :=
    stepTwistAlgHom_monomial k a q ha (m := 0) hm0 α
  rw [fourGenPhi2_def, happ, hmon]
  congr 1
  have hset : Finset.univ.filter (· < (1 : Fin 4)) = ({0} : Finset (Fin 4)) := by decide
  rw [stepMonomialFactor_def, hset, Finset.prod_singleton]

/-- Third-step transported `FourGenB1`-module `M_1 = R_2 F_{σ_2}(M̃_2)` attached to a second
coordinate graded `FourGenB2`-module `M̃_2`. -/
noncomputable abbrev fourGenTransport2To1 (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M2 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4))) :
    ModuleCat.{u} (FourGenB1 k a q) :=
  stepTransportObj k a q ha (m := 0) (by decide) M2

/-- Action of `x_0` on a homogeneous element `m` of degree `t` in `M̃_2` under the `FourGenB1`
structure: `x_0 •_1 m = (q 0 1)^{-t} • (x_0 •_2 m)`. -/
theorem fourGenMod1_gen_zero_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M2 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)))
    {t : ℤ} {m : M2} (hm : m ∈ M2.grading.piece t) :
    ((qciGen k a (qciStepParam q (0 : Fin 4)) 0 •
        (show fourGenTransport2To1 k a q ha M2 from m)) : M2) =
      ((q 0 1) ^ (-t) : kˣ) • (qciGen k a (qciStepParam q (1 : Fin 4)) 0 • m) :=
  stepMod_gen_smul_of_lt k a q ha (m := 0) (by decide) M2 hm (by decide : (0 : Fin 4) < 1)

/-- Action of `x_1` on a homogeneous element `m` of degree `t` in `M̃_2` under the `FourGenB1`
structure: `x_1 •_1 m = x_1 •_2 m`. -/
theorem fourGenMod1_gen_one_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M2 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)))
    {t : ℤ} {m : M2} (hm : m ∈ M2.grading.piece t) :
    ((qciGen k a (qciStepParam q (0 : Fin 4)) 1 •
        (show fourGenTransport2To1 k a q ha M2 from m)) : M2) =
      qciGen k a (qciStepParam q (1 : Fin 4)) 1 • m :=
  stepMod_gen_smul_of_le k a q ha (m := 0) (by decide) M2 hm (le_rfl : (1 : Fin 4) ≤ 1)

/-- Action of `x_2` on a homogeneous element `m` of degree `t` in `M̃_2` under the `FourGenB1`
structure: `x_2 •_1 m = x_2 •_2 m`. -/
theorem fourGenMod1_gen_two_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M2 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)))
    {t : ℤ} {m : M2} (hm : m ∈ M2.grading.piece t) :
    ((qciGen k a (qciStepParam q (0 : Fin 4)) 2 •
        (show fourGenTransport2To1 k a q ha M2 from m)) : M2) =
      qciGen k a (qciStepParam q (1 : Fin 4)) 2 • m :=
  stepMod_gen_smul_of_le k a q ha (m := 0) (by decide) M2 hm (by decide : (1 : Fin 4) ≤ 2)

/-- Action of `x_3` on a homogeneous element `m` of degree `t` in `M̃_2` under the `FourGenB1`
structure: `x_3 •_1 m = x_3 •_2 m`. -/
theorem fourGenMod1_gen_three_smul (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M2 : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q (1 : Fin 4)) (1 : Fin 4)))
    {t : ℤ} {m : M2} (hm : m ∈ M2.grading.piece t) :
    ((qciGen k a (qciStepParam q (0 : Fin 4)) 3 •
        (show fourGenTransport2To1 k a q ha M2 from m)) : M2) =
      qciGen k a (qciStepParam q (1 : Fin 4)) 3 • m :=
  stepMod_gen_smul_of_le k a q ha (m := 0) (by decide) M2 hm (by decide : (1 : Fin 4) ≤ 3)

/-- Any finitely generated left `FourGenB1`-module `M_1` (`a_i ≥ 2`) with `Ext_{B_1}^2(M_1, M_1)`
vanishing is free over `FourGenB1`, via `fourGenB1EquivTruncPoly` and
`free_of_ext_two_zero_truncPoly`. -/
theorem fourGenB1_free_of_ext_two_zero (k : Type u) [Field k] (a : Fin 4 → ℕ)
    (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M1 : ModuleCat.{u} (FourGenB1 k a q)) [Module.Finite (FourGenB1 k a q) M1]
    (hExt2 : Subsingleton (Ext.{u} M1 M1 2)) :
    Module.Free (FourGenB1 k a q) M1 := by
  let e := fourGenB1EquivTruncPoly k a q
  let L : ModuleCat.{u} (TruncPoly k a) := (ModuleCat.restrictScalars e.symm.toRingHom).obj M1
  have _ : Module.Finite (TruncPoly k a) L :=
    (finite_restrictScalarsAlgEquiv_iff e.symm M1).mpr inferInstance
  have hL_ext2 : Subsingleton (Ext.{u} L L 2) :=
    (subsingleton_ext_restrictScalarsAlgEquiv_iff e.symm M1 M1 2).mpr hExt2
  have _ : Module.Free (TruncPoly k a) L := free_of_ext_two_zero_truncPoly k a ha L hL_ext2
  have _ : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm e.toRingEquiv
  have _ : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv e.toRingEquiv
  let eSemilin : L ≃ₛₗ[e.symm.toRingHom] M1 :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Free.of_equiv eSemilin

/-- Over an algebraically closed field `k`, given a finite-dimensional left `FourGenB4`-module
`M_4` with vanishing `Ext^1` and `Ext^2`, the three successive graded Zhang twist steps produce
finitely generated modules `M_3, M_2, M_1` over `FourGenB3, FourGenB2, FourGenB1` with vanishing
`Ext^1` and `Ext^2`, freeness of `M_1` over `FourGenB1`, and mutual projectivity equivalences
across all three steps (`Projective M_1 → Projective M_2 → Projective M_3 → Projective M_4`). -/
theorem exists_fourGen_projectivity_chain (k : Type u) [Field k] [IsAlgClosed k]
    (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M4 : ModuleCat.{u} (FourGenB4 k a q)) [Module.Finite (FourGenB4 k a q) M4]
    (hExt1 : Subsingleton (Ext.{u} M4 M4 1))
    (hExt2 : Subsingleton (Ext.{u} M4 M4 2)) :
    ∃ (M3 : ModuleCat.{u} (FourGenB3 k a q)) (_ : Module.Finite (FourGenB3 k a q) M3)
      (M2 : ModuleCat.{u} (FourGenB2 k a q)) (_ : Module.Finite (FourGenB2 k a q) M2)
      (M1 : ModuleCat.{u} (FourGenB1 k a q)) (_ : Module.Finite (FourGenB1 k a q) M1),
      (Subsingleton (Ext.{u} M3 M3 1) ∧ Subsingleton (Ext.{u} M3 M3 2)) ∧
      (Subsingleton (Ext.{u} M2 M2 1) ∧ Subsingleton (Ext.{u} M2 M2 2)) ∧
      (Subsingleton (Ext.{u} M1 M1 1) ∧ Subsingleton (Ext.{u} M1 M1 2)) ∧
      Module.Free (FourGenB1 k a q) M1 ∧
      ((Projective M1 ↔ Projective M2) ∧
        (Projective M2 ↔ Projective M3) ∧
        (Projective M3 ↔ Projective M4)) := by
  have hm2 : 2 + 1 < 4 := Nat.lt_succ_self 3
  have hm1 : 1 + 1 < 4 := Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)
  have hm0 : 0 + 1 < 4 :=
    Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3))
  have _ : Module.Finite (QCIStepAlg k a q ⟨2 + 1, hm2⟩) M4 :=
    ‹Module.Finite (FourGenB4 k a q) M4›
  obtain ⟨M3, hM3_fin, _, hM3_ext1, hM3_ext2, hProj34⟩ :=
    exists_step_module_transport k a q ha hm2 M4 hExt1 hExt2
  have _ : Module.Finite (QCIStepAlg k a q ⟨1 + 1, hm1⟩) M3 := hM3_fin
  obtain ⟨M2, hM2_fin, _, hM2_ext1, hM2_ext2, hProj23⟩ :=
    exists_step_module_transport k a q ha hm1 M3 hM3_ext1 hM3_ext2
  have _ : Module.Finite (QCIStepAlg k a q ⟨0 + 1, hm0⟩) M2 := hM2_fin
  obtain ⟨M1, hM1_fin, _, hM1_ext1, hM1_ext2, hProj12⟩ :=
    exists_step_module_transport k a q ha hm0 M2 hM2_ext1 hM2_ext2
  have hM1_fin' : Module.Finite (FourGenB1 k a q) M1 := hM1_fin
  have hM1_free : Module.Free (FourGenB1 k a q) M1 :=
    fourGenB1_free_of_ext_two_zero k a q ha M1 hM1_ext2
  exact ⟨M3, hM3_fin, M2, hM2_fin, M1, hM1_fin',
    ⟨hM3_ext1, hM3_ext2⟩, ⟨hM2_ext1, hM2_ext2⟩, ⟨hM1_ext1, hM1_ext2⟩, hM1_free,
    ⟨hProj12, hProj23, hProj34⟩⟩

/-- Over an algebraically closed field `k`, every finitely generated left `FourGenB4`-module `M_4`
with `Ext_{B_4}^1(M_4, M_4) = 0` and `Ext_{B_4}^2(M_4, M_4) = 0` is projective. -/
theorem fourGenB4_projective_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M4 : ModuleCat.{u} (FourGenB4 k a q)) [Module.Finite (FourGenB4 k a q) M4]
    (hExt1 : Subsingleton (Ext.{u} M4 M4 1))
    (hExt2 : Subsingleton (Ext.{u} M4 M4 2)) :
    Projective M4 := by
  obtain ⟨M3, _, M2, _, M1, _, _, _, _, hM1_free, ⟨h12, h23, h34⟩⟩ :=
    exists_fourGen_projectivity_chain k a q ha M4 hExt1 hExt2
  have _ : Module.Free (FourGenB1 k a q) M1 := hM1_free
  have hProj1 : Projective M1 :=
    (IsProjective.iff_projective (P := M1)).mp
      (Module.Projective.of_basis (Module.Free.chooseBasis (FourGenB1 k a q) M1))
  exact h34.mp (h23.mp (h12.mp hProj1))

/-- Over an arbitrary field `k`, every finitely generated left module `M` over a four-generator
quantum complete intersection `QCIAlg k a q` (`a_i ≥ 2`) satisfying `Ext_A^1(M, M) = 0` and
`Ext_A^2(M, M) = 0` is projective, obtained by scalar extension to `AlgebraicClosure k`,
application of the three-step chain, and descent along `projective_scalarExt_iff`. -/
theorem fourGen_projective_of_ext_one_two_zero (k : Type u) [Field k]
    (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → kˣ) (ha : ∀ i : Fin 4, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) [Module.Finite (QCIAlg k a q) M]
    (hExt1 : Subsingleton (Ext.{u} M M 1))
    (hExt2 : Subsingleton (Ext.{u} M M 2)) :
    Projective M := by
  have _ : FiniteDimensional k (QCIAlg k a q) := finiteDimensional_qciAlg k a q ha
  let K := AlgebraicClosure k
  let MK : ModuleCat.{u} (K ⊗[k] QCIAlg k a q) := (scalarExtFunctor k K).obj M
  have hMK_ext1 : Subsingleton (Ext.{u} MK MK 1) :=
    (subsingleton_ext_scalarExt_iff k K M M 1).mpr hExt1
  have hMK_ext2 : Subsingleton (Ext.{u} MK MK 2) :=
    (subsingleton_ext_scalarExt_iff k K M M 2).mpr hExt2
  let qK := qciBaseChangeParam k K q
  let φ : FourGenB4 K a qK ≃ₐ[K] (K ⊗[k] QCIAlg k a q) :=
    (fourGenB4EquivQCI K a qK).trans (qciBaseChangeAlgEquiv k K a q).symm
  let M4 : ModuleCat.{u} (FourGenB4 K a qK) := (ModuleCat.restrictScalars φ.toRingHom).obj MK
  have _ : Module.Finite (FourGenB4 K a qK) M4 :=
    (finite_restrictScalarsAlgEquiv_iff φ MK).mpr inferInstance
  have hM4_ext1 : Subsingleton (Ext.{u} M4 M4 1) :=
    (subsingleton_ext_restrictScalarsAlgEquiv_iff φ MK MK 1).mpr hMK_ext1
  have hM4_ext2 : Subsingleton (Ext.{u} M4 M4 2) :=
    (subsingleton_ext_restrictScalarsAlgEquiv_iff φ MK MK 2).mpr hMK_ext2
  have hProj4 : Projective M4 :=
    fourGenB4_projective_of_isAlgClosed K a qK ha M4 hM4_ext1 hM4_ext2
  have hProjMK : Projective MK := (projective_restrictScalarsAlgEquiv_iff φ MK).mp hProj4
  exact (projective_scalarExt_iff k K M).mp hProjMK

/-- Non-vacuity witness for `fourGen_projective_of_ext_one_two_zero`: over any field `k` and any
commutation matrix `q : Fin 4 → Fin 4 → kˣ`, the `16`-dimensional four-generator exterior-type
quantum complete intersection `A = QCIAlg k (fun _ ↦ 2) q` admits a nontrivial finitely generated
left module satisfying `Ext_A^1(M, M) = 0`, `Ext_A^2(M, M) = 0`, and `Projective M`. -/
theorem fourGen_regular_nonvacuous (k : Type u) [Field k] (q : Fin 4 → Fin 4 → kˣ) :
    Module.finrank k (QCIAlg k (fun _ : Fin 4 ↦ 2) q) = 16 ∧
    ∃ (M : ModuleCat.{u} (QCIAlg k (fun _ : Fin 4 ↦ 2) q))
      (_ : Module.Finite (QCIAlg k (fun _ : Fin 4 ↦ 2) q) M),
      Nontrivial M ∧
      Subsingleton (Ext.{u} M M 1) ∧
      Subsingleton (Ext.{u} M M 2) ∧
      Projective M := by
  let A := QCIAlg k (fun _ : Fin 4 ↦ 2) q
  have ha : ∀ i : Fin 4, 2 ≤ (fun _ : Fin 4 ↦ 2) i := fun _ ↦ le_rfl
  refine ⟨?_, ?_⟩
  · rw [finrank_qciAlg k _ q ha]
    decide
  · let M : ModuleCat.{u} A := ModuleCat.of A A
    have hProj : Projective M := (IsProjective.iff_projective (P := M)).mp inferInstance
    have hExt1 : Subsingleton (Ext.{u} M M 1) := Ext.subsingleton_of_projective M M 0
    have hExt2 : Subsingleton (Ext.{u} M M 2) := Ext.subsingleton_of_projective M M 1
    exact ⟨M, inferInstance, nontrivial_qciAlg k _ q ha, hExt1, hExt2,
      fourGen_projective_of_ext_one_two_zero k _ q ha M hExt1 hExt2⟩

end ThirdStepAndChain

end Papers.arxiv_2609_24007
