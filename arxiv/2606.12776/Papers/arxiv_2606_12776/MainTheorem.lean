module

/- Source paper attribution (adapted work):
   Adapted from: Yuchen Ding and Junfeng Li, "An AI Proof of 18-Variable Undecidability for
   Diophantine Equations over Z[i]", arXiv:2606.12776v1 (2026-06-11),
   https://arxiv.org/abs/2606.12776v1. Copyright (c) 2026 Yuchen Ding and Junfeng Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode at
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Sec. 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2606_12776.Prerequisites.NumberTheory.Diophantine.FixedUnknowns
import Papers.arxiv_2606_12776.AuxiliaryFacts

/-!
# 18-Variable Undecidability for Diophantine Equations over $\mathbb{Z}[i]$

Section 3 and Theorem 1 of Yuchen Ding and Junfeng Li, *An AI Proof of 18-Variable Undecidability
for Diophantine Equations over $\mathbb Z[i]$* (`arXiv:2606.12776v1`):

1. **18-variable indexing & polynomial construction** (`varZ`, `varM`, `varR`, `varV`, `varX`,
   `varY`, `packVars18`, `polyCalY`, `polyT`, `polyW`, `polyU`, `polyE`, `polyB`, `polyC0`,
   `polyC1`, `polyN`, `polyQ`, `polyFCombine`, `systemPolysFor`, `combinedPolyFor`): models the
   $18$ unknowns $Z_1, \ldots, Z_{10}, M, R, V_0, X_0, Y_0, V_1, X_1, Y_1$ over `Fin 18`, the
   denominator polynomial $\mathcal{Y} = 2 \prod_{k=1}^{10} (3 Z_k + 1)$, the base-$\mathcal{Y}$
   expansion $W = \mathcal{Y}^{11} + \sum_{k=1}^{10} Z_k \mathcal{Y}^{10 - k}$, the integer-test
   polynomials $E_j, B_j$, the parity/modulo-$3$ separation $C_0 = 9 B_0$ and $C_1 = B_1$, the
   nonzero-divisibility gadget $Q(R) = (2R + 1)(3R + 1)$ combined with $N = Z_{10} V_0 V_1$, and
   the combined single integer-coefficient polynomial
   `combinedPolyFor P a : MvPolynomial (Fin 18) ℤ`.
2. **Intermediate structural lemmas**: `aeval_polyCalY`, `aeval_polyCalY_ne_zero`,
   `aeval_polyW_div_polyCalY_pow_ten`, `aeval_polyC0_ne_polyC1`, `isSquare_aeval_polyC0_iff`,
   `aeval_polyFCombine_eq_zero_imp_ne_zero`, `exists_aeval_combinedPolyFor_iff`, and
   `computable_combinedPolyFor`.
3. **Headline theorem**: `gaussianInt_eighteen_var_undecidable` proving undecidability of
   solvability in `GaussianInt` for arbitrary polynomials `F : MvPolynomial (Fin 18) ℤ`, together
   with `gaussianInt_eighteen_var_coeff_undecidable` for `MvPolynomial (Fin 18) GaussianInt`.

## Main declarations

- Variable coordinates & witness packing: `Papers.arxiv_2606_12776.varZ`,
  `Papers.arxiv_2606_12776.varM`, `Papers.arxiv_2606_12776.varR`,
  `Papers.arxiv_2606_12776.varV`, `Papers.arxiv_2606_12776.varX`,
  `Papers.arxiv_2606_12776.varY`, `Papers.arxiv_2606_12776.packVars18`.
- Polynomial building blocks: `Papers.arxiv_2606_12776.polyCalY`,
  `Papers.arxiv_2606_12776.polyT`, `Papers.arxiv_2606_12776.polyW`,
  `Papers.arxiv_2606_12776.polyU`, `Papers.arxiv_2606_12776.polyE`,
  `Papers.arxiv_2606_12776.polyB`, `Papers.arxiv_2606_12776.polyC0`,
  `Papers.arxiv_2606_12776.polyC1`, `Papers.arxiv_2606_12776.polyN`,
  `Papers.arxiv_2606_12776.polyQ`, `Papers.arxiv_2606_12776.polyFCombine`,
  `Papers.arxiv_2606_12776.systemPolysFor`, `Papers.arxiv_2606_12776.combinedPolyFor`.
- Intermediate section lemmas: `Papers.arxiv_2606_12776.aeval_polyCalY`,
  `Papers.arxiv_2606_12776.aeval_polyCalY_ne_zero`,
  `Papers.arxiv_2606_12776.aeval_polyW_div_polyCalY_pow_ten`,
  `Papers.arxiv_2606_12776.aeval_polyE`, `Papers.arxiv_2606_12776.aeval_polyB`,
  `Papers.arxiv_2606_12776.aeval_polyC0_ne_polyC1`,
  `Papers.arxiv_2606_12776.isSquare_aeval_polyC0_iff`,
  `Papers.arxiv_2606_12776.aeval_polyFCombine`,
  `Papers.arxiv_2606_12776.aeval_polyFCombine_eq_zero_imp_ne_zero`,
  `Papers.arxiv_2606_12776.exists_aeval_combinedPolyFor_iff`,
  `Papers.arxiv_2606_12776.computable_combinedPolyFor`.
- Main theorem & corollary: `Papers.arxiv_2606_12776.gaussianInt_eighteen_var_undecidable`,
  `Papers.arxiv_2606_12776.gaussianInt_eighteen_var_coeff_undecidable`.

## Source correspondence

- `zi18.tex`, Section 1 & Section 3:
  - Eq. (4): `polyCalY`, `aeval_polyCalY`, `aeval_polyCalY_ne_zero`.
  - Eqs. (5)–(6): `polyT`, `polyW`, `aeval_polyW_div_polyCalY_pow_ten`.
  - Eqs. (7)–(8): `polyU`, `polyE`, `polyB`, `aeval_polyE`, `aeval_polyB`.
  - Eqs. (9)–(10): `polyC0`, `polyC1`, `aeval_polyC0_ne_polyC1`, `isSquare_aeval_polyC0_iff`.
  - Eq. (11): `polyN`, `polyQ`, `polyFCombine`, `aeval_polyFCombine`,
    `aeval_polyFCombine_eq_zero_imp_ne_zero`.
  - Eqs. (12)–(15): `systemPolysFor`, `combinedPolyFor`, `exists_aeval_combinedPolyFor_iff`,
    `computable_combinedPolyFor`.
  - Theorem 1: `gaussianInt_eighteen_var_undecidable` (and `ℤ[i]`-coefficient corollary
    `gaussianInt_eighteen_var_coeff_undecidable`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_12776

open MvPolynomial

/-! ### 18-variable coordinates and witness packing -/

/-- Coordinate `0..9` in `Fin 18` corresponding to `Z_1, …, Z_{10}`. -/
@[expose] def varZ (k : Fin 10) : Fin 18 := ⟨k.1, by omega⟩

/-- Definitional unfolding of `varZ`. -/
theorem varZ_def (k : Fin 10) : varZ k = ⟨k.1, by omega⟩ := rfl

/-- Coordinate `10` in `Fin 18` corresponding to `M`. -/
@[expose] def varM : Fin 18 := 10

/-- Definitional unfolding of `varM`. -/
theorem varM_def : varM = 10 := rfl

/-- Coordinate `11` in `Fin 18` corresponding to `R`. -/
@[expose] def varR : Fin 18 := 11

/-- Definitional unfolding of `varR`. -/
theorem varR_def : varR = 11 := rfl

/-- Coordinate `12 + 3 * j` in `Fin 18` corresponding to `V_j` (`j = 0, 1`). -/
@[expose] def varV (j : Fin 2) : Fin 18 := ⟨12 + 3 * j.1, by omega⟩

/-- Definitional unfolding of `varV`. -/
theorem varV_def (j : Fin 2) : varV j = ⟨12 + 3 * j.1, by omega⟩ := rfl

/-- Coordinate `13 + 3 * j` in `Fin 18` corresponding to `X_j` (`j = 0, 1`). -/
@[expose] def varX (j : Fin 2) : Fin 18 := ⟨13 + 3 * j.1, by omega⟩

/-- Definitional unfolding of `varX`. -/
theorem varX_def (j : Fin 2) : varX j = ⟨13 + 3 * j.1, by omega⟩ := rfl

/-- Coordinate `14 + 3 * j` in `Fin 18` corresponding to `Y_j` (`j = 0, 1`). -/
@[expose] def varY (j : Fin 2) : Fin 18 := ⟨14 + 3 * j.1, by omega⟩

/-- Definitional unfolding of `varY`. -/
theorem varY_def (j : Fin 2) : varY j = ⟨14 + 3 * j.1, by omega⟩ := rfl

/-- Pack `(z, m, r, v, x, y)` into an assignment `Fin 18 → GaussianInt`. -/
@[expose] noncomputable def packVars18 (z : Fin 10 → GaussianInt) (m r : GaussianInt)
    (v x y : Fin 2 → GaussianInt) : Fin 18 → GaussianInt :=
  fun i ↦
    if hi : i.1 < 10 then z ⟨i.1, hi⟩
    else match i.1 with
      | 10 => m
      | 11 => r
      | 12 => v 0
      | 13 => x 0
      | 14 => y 0
      | 15 => v 1
      | 16 => x 1
      | 17 => y 1
      | _ => 0

/-- Definitional unfolding of `packVars18`. -/
theorem packVars18_def (z : Fin 10 → GaussianInt) (m r : GaussianInt)
    (v x y : Fin 2 → GaussianInt) :
    packVars18 z m r v x y =
      fun i ↦
        if hi : i.1 < 10 then z ⟨i.1, hi⟩
        else match i.1 with
          | 10 => m
          | 11 => r
          | 12 => v 0
          | 13 => x 0
          | 14 => y 0
          | 15 => v 1
          | 16 => x 1
          | 17 => y 1
          | _ => 0 :=
  rfl

/-- Evaluating `packVars18` at `varZ k` yields `z k`. -/
@[simp, grind =]
theorem packVars18_varZ (z : Fin 10 → GaussianInt) (m r : GaussianInt)
    (v x y : Fin 2 → GaussianInt) (k : Fin 10) :
    packVars18 z m r v x y (varZ k) = z k := by
  simp [packVars18, varZ]

/-- Evaluating `packVars18` at `varM` yields `m`. -/
@[simp, grind =]
theorem packVars18_varM (z : Fin 10 → GaussianInt) (m r : GaussianInt)
    (v x y : Fin 2 → GaussianInt) :
    packVars18 z m r v x y varM = m := rfl

/-- Evaluating `packVars18` at `varR` yields `r`. -/
@[simp, grind =]
theorem packVars18_varR (z : Fin 10 → GaussianInt) (m r : GaussianInt)
    (v x y : Fin 2 → GaussianInt) :
    packVars18 z m r v x y varR = r := rfl

/-- Evaluating `packVars18` at `varV j` yields `v j`. -/
@[simp, grind =]
theorem packVars18_varV (z : Fin 10 → GaussianInt) (m r : GaussianInt)
    (v x y : Fin 2 → GaussianInt) (j : Fin 2) :
    packVars18 z m r v x y (varV j) = v j := by
  fin_cases j <;> rfl

/-- Evaluating `packVars18` at `varX j` yields `x j`. -/
@[simp, grind =]
theorem packVars18_varX (z : Fin 10 → GaussianInt) (m r : GaussianInt)
    (v x y : Fin 2 → GaussianInt) (j : Fin 2) :
    packVars18 z m r v x y (varX j) = x j := by
  fin_cases j <;> rfl

/-- Evaluating `packVars18` at `varY j` yields `y j`. -/
@[simp, grind =]
theorem packVars18_varY (z : Fin 10 → GaussianInt) (m r : GaussianInt)
    (v x y : Fin 2 → GaussianInt) (j : Fin 2) :
    packVars18 z m r v x y (varY j) = y j := by
  fin_cases j <;> rfl

/-! ### Polynomial construction in `MvPolynomial (Fin 18) ℤ` -/

/-- The polynomial `calY = 2 * ∏ k : Fin 10, (3 * Z_k + 1)` in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyCalY : MvPolynomial (Fin 18) ℤ :=
  2 * ∏ k : Fin 10, (3 * X (varZ k) + 1)

/-- Definitional unfolding of `polyCalY`. -/
theorem polyCalY_def :
    polyCalY = 2 * ∏ k : Fin 10, (3 * X (varZ k) + 1) :=
  rfl

/-- The polynomial `T = ∑ k : Fin 10, Z_k * calY ^ (9 - k)` in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyT : MvPolynomial (Fin 18) ℤ :=
  ∑ k : Fin 10, X (varZ k) * polyCalY ^ (9 - k.1)

/-- Definitional unfolding of `polyT`. -/
theorem polyT_def :
    polyT = ∑ k : Fin 10, X (varZ k) * polyCalY ^ (9 - k.1) :=
  rfl

/-- The polynomial `W = calY ^ 11 + T` in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyW : MvPolynomial (Fin 18) ℤ :=
  polyCalY ^ 11 + polyT

/-- Definitional unfolding of `polyW`. -/
theorem polyW_def :
    polyW = polyCalY ^ 11 + polyT :=
  rfl

/-- Target integer expressions `U_0 = calY ^ 10` and `U_1 = W` in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyU (j : Fin 2) : MvPolynomial (Fin 18) ℤ :=
  match j.1 with
  | 0 => polyCalY ^ 10
  | _ => polyW

/-- Definitional unfolding of `polyU`. -/
theorem polyU_def (j : Fin 2) :
    polyU j = match j.1 with | 0 => polyCalY ^ 10 | _ => polyW :=
  rfl

/-- Evaluation of `polyU 0` equals `polyCalY ^ 10`. -/
@[simp, grind =]
theorem polyU_zero : polyU 0 = polyCalY ^ 10 := rfl

/-- Evaluation of `polyU 1` equals `polyW`. -/
@[simp, grind =]
theorem polyU_one : polyU 1 = polyW := rfl

/-- First integer-test polynomial `E_j` (`j = 0, 1`) in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyE (j : Fin 2) : MvPolynomial (Fin 18) ℤ :=
  4 * (2 * X (varV j) * (2 * (2 * polyU j + 1) ^ 2 + 1) - X (varY j)) ^ 2 -
    3 * X (varY j) ^ 2 - 1

/-- Definitional unfolding of `polyE`. -/
theorem polyE_def (j : Fin 2) :
    polyE j =
      4 * (2 * X (varV j) * (2 * (2 * polyU j + 1) ^ 2 + 1) - X (varY j)) ^ 2 -
        3 * X (varY j) ^ 2 - 1 :=
  rfl

/-- Second integer-test polynomial `B_j` (`j = 0, 1`) in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyB (j : Fin 2) : MvPolynomial (Fin 18) ℤ :=
  3 * X (varY j) ^ 2 * (2 * polyU j + 1 - X (varX j) * X (varY j)) ^ 2 + 1

/-- Definitional unfolding of `polyB`. -/
theorem polyB_def (j : Fin 2) :
    polyB j = 3 * X (varY j) ^ 2 * (2 * polyU j + 1 - X (varX j) * X (varY j)) ^ 2 + 1 :=
  rfl

/-- Scaled square test polynomial `C_0 = 9 * B_0` in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyC0 : MvPolynomial (Fin 18) ℤ := 9 * polyB 0

/-- Definitional unfolding of `polyC0`. -/
theorem polyC0_def : polyC0 = 9 * polyB 0 := rfl

/-- Unscaled square test polynomial `C_1 = B_1` in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyC1 : MvPolynomial (Fin 18) ℤ := polyB 1

/-- Definitional unfolding of `polyC1`. -/
theorem polyC1_def : polyC1 = polyB 1 := rfl

/-- Nonzero product `N = Z_{10} * V_0 * V_1` in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyN : MvPolynomial (Fin 18) ℤ :=
  X (varZ 9) * X (varV 0) * X (varV 1)

/-- Definitional unfolding of `polyN`. -/
theorem polyN_def : polyN = X (varZ 9) * X (varV 0) * X (varV 1) := rfl

/-- One-variable nonzero-divisibility gadget `Q(R) = (2 * R + 1) * (3 * R + 1)`. -/
@[expose] noncomputable def polyQ : MvPolynomial (Fin 18) ℤ :=
  (2 * X varR + 1) * (3 * X varR + 1)

/-- Definitional unfolding of `polyQ`. -/
theorem polyQ_def : polyQ = (2 * X varR + 1) * (3 * X varR + 1) := rfl

/-- Relation-combining equation `f(C_0, C_1, N, Q(R), M)` in `MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def polyFCombine : MvPolynomial (Fin 18) ℤ :=
  (polyQ - X varM * polyN) ^ 4 - 2 * (polyC0 + polyC1) * polyN ^ 2 * (polyQ - X varM * polyN) ^ 2 +
    (polyC0 - polyC1) ^ 2 * polyN ^ 4

/-- Definitional unfolding of `polyFCombine`. -/
theorem polyFCombine_def :
    polyFCombine =
      (polyQ - X varM * polyN) ^ 4 -
        2 * (polyC0 + polyC1) * polyN ^ 2 * (polyQ - X varM * polyN) ^ 2 +
        (polyC0 - polyC1) ^ 2 * polyN ^ 4 :=
  rfl

/-- Four-equation system `[P(a, Z_1..Z_{10}), E_0, E_1, f(C_0, C_1, N, Q(R), M)]` in
`MvPolynomial (Fin 18) ℤ`. -/
@[expose] noncomputable def systemPolysFor (P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) (a : ℕ) :
    List (MvPolynomial (Fin 18) ℤ) :=
  [MvPolynomial.rename varZ (PaperLib.MvPolynomial.substParam P (a : ℤ)),
    polyE 0, polyE 1, polyFCombine]

/-- Definitional unfolding of `systemPolysFor`. -/
theorem systemPolysFor_def (P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) (a : ℕ) :
    systemPolysFor P a =
      [MvPolynomial.rename varZ (PaperLib.MvPolynomial.substParam P (a : ℤ)),
        polyE 0, polyE 1, polyFCombine] :=
  rfl

/-- Single combined $18$-variable integer-coefficient polynomial encoding the system
`systemPolysFor P a`. -/
@[expose] noncomputable def combinedPolyFor (P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) (a : ℕ) :
    MvPolynomial (Fin 18) ℤ :=
  MvPolynomial.combineEqList (systemPolysFor P a)

/-- Definitional unfolding of `combinedPolyFor`. -/
theorem combinedPolyFor_def (P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) (a : ℕ) :
    combinedPolyFor P a = MvPolynomial.combineEqList (systemPolysFor P a) :=
  rfl

/-! ### Intermediate section lemmas and main undecidability theorem -/

/-- Evaluating `polyCalY` at `x : Fin 18 → GaussianInt` yields
`GaussianInt.msDenom (fun k ↦ x (varZ k))`. -/
@[simp, grind =]
theorem aeval_polyCalY (x : Fin 18 → GaussianInt) :
    MvPolynomial.aeval x polyCalY = GaussianInt.msDenom (fun k ↦ x (varZ k)) := by
  rw [polyCalY_def, GaussianInt.msDenom_def]
  simp

/-- `MvPolynomial.aeval x polyCalY` is nonzero for every assignment `x : Fin 18 → GaussianInt`. -/
theorem aeval_polyCalY_ne_zero (x : Fin 18 → GaussianInt) :
    MvPolynomial.aeval x polyCalY ≠ 0 := by
  rw [aeval_polyCalY]
  exact GaussianInt.msDenom_ne_zero _

/-- Identity `W / calY ^ 10 = calY + ∑ k, Z_k / calY ^ (k + 1)` in `ℂ` along any assignment
`x : Fin 18 → GaussianInt`. -/
theorem aeval_polyW_div_polyCalY_pow_ten (x : Fin 18 → GaussianInt) :
    (MvPolynomial.aeval x polyW : ℂ) / (MvPolynomial.aeval x polyCalY : ℂ) ^ 10 =
      GaussianInt.msRatioSum (fun k ↦ x (varZ k)) := by
  set yG : GaussianInt := MvPolynomial.aeval x polyCalY
  have hy_ne : (yG : ℂ) ≠ 0 :=
    GaussianInt.toComplex_eq_zero.not.mpr (aeval_polyCalY_ne_zero x)
  have hy_eq : (yG : ℂ) = (GaussianInt.msDenom (fun k ↦ x (varZ k)) : ℂ) := by
    rw [← aeval_polyCalY x]
  rw [GaussianInt.msRatioSum_def, ← hy_eq]
  have hW_raw : MvPolynomial.aeval x polyW =
      yG ^ 11 + ∑ k : Fin 10, x (varZ k) * yG ^ (9 - k.1) := by
    rw [polyW_def, polyT_def, map_add, map_pow, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, aeval_X]
  have hW : (MvPolynomial.aeval x polyW : ℂ) =
      (yG : ℂ) ^ 11 + ∑ k : Fin 10, (x (varZ k) : ℂ) * (yG : ℂ) ^ (9 - k.1) := by
    rw [hW_raw]
    simp only [map_add, map_pow, map_sum, map_mul]
  rw [hW, add_div]
  congr 1
  · rw [show (11 : ℕ) = 10 + 1 by decide, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 10 hy_ne)]
  · rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (9 - k.1) + (k.1 + 1) = 10 := by omega
    rw [← div_eq_mul_inv, show (yG : ℂ) ^ 10 = (yG : ℂ) ^ (9 - k.1) * (yG : ℂ) ^ (k.1 + 1) by
      rw [← pow_add, hk]]
    field_simp [hy_ne]

/-- Evaluating `polyE j` at `x` yields `GaussianInt.intTestEq`. -/
@[simp, grind =]
theorem aeval_polyE (x : Fin 18 → GaussianInt) (j : Fin 2) :
    MvPolynomial.aeval x (polyE j) =
      GaussianInt.intTestEq (MvPolynomial.aeval x (polyU j)) (x (varV j)) (x (varY j)) := by
  rw [polyE_def, GaussianInt.intTestEq_def]
  simp

/-- Evaluating `polyB j` at `x` yields `GaussianInt.intTestSq`. -/
@[simp, grind =]
theorem aeval_polyB (x : Fin 18 → GaussianInt) (j : Fin 2) :
    MvPolynomial.aeval x (polyB j) =
      GaussianInt.intTestSq (MvPolynomial.aeval x (polyU j)) (x (varX j)) (x (varY j)) := by
  rw [polyB_def, GaussianInt.intTestSq_def]
  simp

/-- In `GaussianInt`, `C_0 ≠ C_1` holds for every assignment `x : Fin 18 → GaussianInt` (since
`C_0 ≡ 0 (mod 3)` and `C_1 ≡ 1 (mod 3)`). -/
theorem aeval_polyC0_ne_polyC1 (x : Fin 18 → GaussianInt) :
    MvPolynomial.aeval x polyC0 ≠ MvPolynomial.aeval x polyC1 := by
  intro h
  let u1 := MvPolynomial.aeval x (polyU 1)
  let t : GaussianInt := x (varY 1) ^ 2 * (2 * u1 + 1 - x (varX 1) * x (varY 1)) ^ 2
  have hc0 : MvPolynomial.aeval x polyC0 = 9 * MvPolynomial.aeval x (polyB 0) := by
    rw [polyC0_def, map_mul, map_ofNat]
  have hc1 : MvPolynomial.aeval x polyC1 = 3 * t + 1 := by
    rw [polyC1_def, polyB_def]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat, aeval_X]
    dsimp [t, u1]
    ring
  have hdiff : 3 * (t - 3 * MvPolynomial.aeval x (polyB 0)) + 1 = 0 := by
    calc 3 * (t - 3 * MvPolynomial.aeval x (polyB 0)) + 1
        = (3 * t + 1) - 9 * MvPolynomial.aeval x (polyB 0) := by ring
      _ = MvPolynomial.aeval x polyC1 - MvPolynomial.aeval x polyC0 := by rw [hc1, hc0]
      _ = 0 := by rw [h, sub_self]
  have hre := congrArg Zsqrtd.re hdiff
  simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_one, Zsqrtd.re_zero] at hre
  norm_num at hre
  omega

private lemma three_dvd_of_sq_eq_nine_mul {η B : GaussianInt} (h : η ^ 2 = 9 * B) :
    (3 : GaussianInt) ∣ η := by
  rcases η with ⟨a, b⟩
  rcases B with ⟨u, v⟩
  have hre : a ^ 2 - b ^ 2 = 9 * u := by
    have := congrArg Zsqrtd.re h
    simp only [sq, Zsqrtd.re_mul] at this
    norm_num at this
    linarith only [this]
  have him : 2 * a * b = 9 * v := by
    have := congrArg Zsqrtd.im h
    simp only [sq, Zsqrtd.im_mul] at this
    norm_num at this
    linarith only [this]
  set qa := a / 3
  set ra := a % 3
  set qb := b / 3
  set rb := b % 3
  have ha_eq : a = 3 * qa + ra := by omega
  have hb_eq : b = 3 * qb + rb := by omega
  have hra : ra = 0 ∨ ra = 1 ∨ ra = 2 := by omega
  have hrb : rb = 0 ∨ rb = 1 ∨ rb = 2 := by omega
  have hrem1 : (ra ^ 2 - rb ^ 2) % 3 = 0 := by
    have : ra ^ 2 - rb ^ 2 =
        3 * (3 * u - (3 * qa ^ 2 + 2 * qa * ra - 3 * qb ^ 2 - 2 * qb * rb)) := by
      rw [ha_eq, hb_eq] at hre
      linarith only [hre]
    omega
  have hrem2 : (2 * ra * rb) % 3 = 0 := by
    have : 2 * ra * rb = 3 * (3 * v - (6 * qa * qb + 2 * qa * rb + 2 * qb * ra)) := by
      rw [ha_eq, hb_eq] at him
      linarith only [him]
    omega
  rcases hra with h1 | h1 | h1 <;> rcases hrb with h2 | h2 | h2 <;>
    (try (rw [h1, h2] at hrem1 hrem2; omega))
  refine ⟨⟨qa, qb⟩, ?_⟩
  ext <;> simp <;> omega

/-- Equivalence `IsSquare (aeval x polyC0) ↔ IsSquare (aeval x (polyB 0))`. -/
theorem isSquare_aeval_polyC0_iff (x : Fin 18 → GaussianInt) :
    IsSquare (MvPolynomial.aeval x polyC0) ↔ IsSquare (MvPolynomial.aeval x (polyB 0)) := by
  have hc0 : MvPolynomial.aeval x polyC0 = 9 * MvPolynomial.aeval x (polyB 0) := by
    rw [polyC0_def, map_mul, map_ofNat]
  rw [hc0]
  constructor
  · rintro ⟨η, hη⟩
    obtain ⟨η', rfl⟩ := three_dvd_of_sq_eq_nine_mul (by simpa [sq] using hη.symm)
    refine ⟨η', ?_⟩
    have h9 : (9 : GaussianInt) * (η' * η') = 9 * MvPolynomial.aeval x (polyB 0) := by
      calc (9 : GaussianInt) * (η' * η') = (3 * η') * (3 * η') := by ring
        _ = 9 * MvPolynomial.aeval x (polyB 0) := hη.symm
    exact (mul_left_cancel₀ (by decide : (9 : GaussianInt) ≠ 0) h9).symm
  · rintro ⟨β, hβ⟩
    exact ⟨3 * β, by rw [hβ]; ring⟩

/-- Evaluating `polyFCombine` at `x` yields `GaussianInt.combineSquaresDvdPoly`. -/
@[simp, grind =]
theorem aeval_polyFCombine (x : Fin 18 → GaussianInt) :
    MvPolynomial.aeval x polyFCombine =
      GaussianInt.combineSquaresDvdPoly
        (MvPolynomial.aeval x polyC0) (MvPolynomial.aeval x polyC1)
        (MvPolynomial.aeval x polyN) (GaussianInt.nonzeroDivGadget (x varR)) (x varM) := by
  rw [polyFCombine_def, polyQ_def, GaussianInt.combineSquaresDvdPoly_def,
    GaussianInt.nonzeroDivGadget_def]
  simp

/-- Vanishing of `polyFCombine` automatically forces `Z_{10} ≠ 0`, `V_0 ≠ 0`, and `V_1 ≠ 0`. -/
theorem aeval_polyFCombine_eq_zero_imp_ne_zero {x : Fin 18 → GaussianInt}
    (hf : MvPolynomial.aeval x polyFCombine = 0) :
    x (varZ 9) ≠ 0 ∧ x (varV 0) ≠ 0 ∧ x (varV 1) ≠ 0 := by
  rw [aeval_polyFCombine] at hf
  have hN : MvPolynomial.aeval x polyN ≠ 0 := by
    intro h0
    rw [h0, GaussianInt.combineSquaresDvdPoly_zero_third] at hf
    exact nonzeroDivGadget_ne_zero (x varR) (eq_zero_of_pow_eq_zero hf)
  rw [polyN_def] at hN
  simp only [map_mul, aeval_X, mul_ne_zero_iff] at hN
  exact ⟨hN.1.1, hN.1.2, hN.2⟩

private lemma intCast_eval_eq_aeval {σ : Type*} (v : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((MvPolynomial.eval v P : ℤ) : GaussianInt) =
      MvPolynomial.aeval (fun s ↦ (v s : GaussianInt)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s ih => simp [ih]

/-- Exact equivalence between $10$-variable integer solvability of `P(a, z)` with `z 9 ≠ 0` and
$18$-variable Gaussian-integer solvability of `combinedPolyFor P a`. -/
theorem exists_aeval_combinedPolyFor_iff (P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) (a : ℕ) :
    (∃ z : Fin 10 → ℤ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0) ↔
      ∃ x : Fin 18 → GaussianInt, MvPolynomial.aeval x (combinedPolyFor P a) = 0 := by
  constructor
  · rintro ⟨z, hzP, hz9⟩
    let zG : Fin 10 → GaussianInt := fun k ↦ (z k : GaussianInt)
    have hzG_int : ∀ k : Fin 10, (zG k).IsInt := fun k ↦ GaussianInt.isInt_intCast (z k)
    let yG : GaussianInt := GaussianInt.msDenom zG
    have hyG_int : yG.IsInt := GaussianInt.msDenom_isInt_of_forall_isInt hzG_int
    let u₀ : GaussianInt := yG ^ 10
    let u₁ : GaussianInt := yG ^ 11 + ∑ k : Fin 10, zG k * yG ^ (9 - k.1)
    have hu₀_int : u₀.IsInt := hyG_int.pow 10
    have hu₁_int : u₁.IsInt :=
      (hyG_int.pow 11).add
        (GaussianInt.IsInt.sum Finset.univ _ fun k _ ↦ (hzG_int k).mul (hyG_int.pow (9 - k.1)))
    obtain ⟨V₀, X₀, Y₀, hV₀, hE₀, hB₀⟩ := exists_int_witness_of_isInt hu₀_int
    obtain ⟨V₁, X₁, Y₁, hV₁, hE₁, hB₁⟩ := exists_int_witness_of_isInt hu₁_int
    have hn_ne : z 9 * V₀ * V₁ ≠ 0 := mul_ne_zero (mul_ne_zero hz9 hV₀) hV₁
    obtain ⟨R, -, hR_dvd⟩ := exists_dvd_nonzeroDivGadget_int_and_gaussianInt hn_ne
    let vI : Fin 2 → GaussianInt := ![(V₀ : GaussianInt), (V₁ : GaussianInt)]
    let xI : Fin 2 → GaussianInt := ![(X₀ : GaussianInt), (X₁ : GaussianInt)]
    let yI : Fin 2 → GaussianInt := ![(Y₀ : GaussianInt), (Y₁ : GaussianInt)]
    let x0 : Fin 18 → GaussianInt := packVars18 zG 0 (R : GaussianInt) vI xI yI
    have hx0_Z : (fun k ↦ x0 (varZ k)) = zG := funext fun k ↦ packVars18_varZ _ _ _ _ _ _ k
    have hx0_calY : MvPolynomial.aeval x0 polyCalY = yG := by
      rw [aeval_polyCalY, hx0_Z]
    have hx0_U0 : MvPolynomial.aeval x0 (polyU 0) = u₀ := by
      rw [polyU_zero, map_pow, hx0_calY]
    have hx0_U1 : MvPolynomial.aeval x0 (polyU 1) = u₁ := by
      rw [polyU_one, polyW_def, polyT_def, map_add, map_pow, map_sum, hx0_calY]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, aeval_X, hx0_calY]
      simp [x0, zG]
    have hx0_B0 : IsSquare (MvPolynomial.aeval x0 (polyB 0)) := by
      rw [aeval_polyB, hx0_U0]
      simpa [x0, xI, yI] using hB₀
    have hx0_B1 : IsSquare (MvPolynomial.aeval x0 (polyB 1)) := by
      rw [aeval_polyB, hx0_U1]
      simpa [x0, xI, yI] using hB₁
    have hx0_C0 : IsSquare (MvPolynomial.aeval x0 polyC0) :=
      (isSquare_aeval_polyC0_iff x0).mpr hx0_B0
    have hx0_C1 : IsSquare (MvPolynomial.aeval x0 polyC1) := by
      rw [polyC1_def]
      exact hx0_B1
    have hx0_N : MvPolynomial.aeval x0 polyN = ((z 9 * V₀ * V₁ : ℤ) : GaussianInt) := by
      rw [polyN_def]
      simp only [map_mul, aeval_X, packVars18_varZ, packVars18_varV, x0, vI, zG]
      push_cast
      rfl
    have hx0_N_ne : MvPolynomial.aeval x0 polyN ≠ 0 := by
      rw [hx0_N]
      exact Int.cast_ne_zero.mpr hn_ne
    have hR_dvd' :
        MvPolynomial.aeval x0 polyN ∣ GaussianInt.nonzeroDivGadget (R : GaussianInt) := by
      rwa [hx0_N]
    obtain ⟨M, hM⟩ := (combining_squares_dvd_iff
      (aeval_polyC0_ne_polyC1 x0) hx0_N_ne).mp ⟨hx0_C0, hx0_C1, hR_dvd'⟩
    let x : Fin 18 → GaussianInt := packVars18 zG M (R : GaussianInt) vI xI yI
    refine ⟨x, ?_⟩
    rw [combinedPolyFor_def, systemPolysFor_def, aeval_combineEqList_int_system_iff]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hx_Z : (fun k ↦ x (varZ k)) = zG := funext fun k ↦ packVars18_varZ _ _ _ _ _ _ k
    have hx_U0 : MvPolynomial.aeval x (polyU 0) = u₀ := by
      rw [polyU_zero, map_pow, aeval_polyCalY, hx_Z]
    have hx_U1 : MvPolynomial.aeval x (polyU 1) = u₁ := by
      rw [polyU_one, polyW_def, polyT_def, map_add, map_pow, map_sum, aeval_polyCalY, hx_Z]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, aeval_X, aeval_polyCalY, hx_Z]
      dsimp only [x]
      rw [packVars18_varZ]
    have hx_C0 : MvPolynomial.aeval x polyC0 = MvPolynomial.aeval x0 polyC0 := by
      simp only [polyC0_def, map_mul, map_ofNat, aeval_polyB, hx_U0, hx0_U0, x, x0,
        packVars18_varX, packVars18_varY]
    have hx_C1 : MvPolynomial.aeval x polyC1 = MvPolynomial.aeval x0 polyC1 := by
      simp only [polyC1_def, aeval_polyB, hx_U1, hx0_U1, x, x0, packVars18_varX, packVars18_varY]
    have hx_N : MvPolynomial.aeval x polyN = MvPolynomial.aeval x0 polyN := by
      simp [polyN_def, x, x0, vI, zG]
    rcases hq with rfl | rfl | rfl | rfl
    · rw [aeval_rename, show x ∘ varZ = fun k ↦ (z k : GaussianInt) from hx_Z,
        ← intCast_eval_eq_aeval, PaperLib.MvPolynomial.eval_substParam, hzP, Int.cast_zero]
    · rw [aeval_polyE, hx_U0]
      simpa [x, vI, yI] using hE₀
    · rw [aeval_polyE, hx_U1]
      simpa [x, vI, yI] using hE₁
    · rw [aeval_polyFCombine, hx_C0, hx_C1, hx_N]
      simpa [x] using hM
  · rintro ⟨x, hx⟩
    rw [combinedPolyFor_def, systemPolysFor_def, aeval_combineEqList_int_system_iff] at hx
    have hP0 :
        MvPolynomial.aeval x (rename varZ (PaperLib.MvPolynomial.substParam P (a : ℤ))) = 0 :=
      hx _ (by simp)
    have hE0 : MvPolynomial.aeval x (polyE 0) = 0 := hx _ (by simp)
    have hE1 : MvPolynomial.aeval x (polyE 1) = 0 := hx _ (by simp)
    have hF0 : MvPolynomial.aeval x polyFCombine = 0 := hx _ (by simp)
    obtain ⟨hz9_ne, hv0_ne, hv1_ne⟩ := aeval_polyFCombine_eq_zero_imp_ne_zero hF0
    have hF0' := hF0
    rw [aeval_polyFCombine] at hF0'
    have hN_ne : MvPolynomial.aeval x polyN ≠ 0 := by
      rw [polyN_def]
      simp only [map_mul, aeval_X, mul_ne_zero_iff]
      exact ⟨⟨hz9_ne, hv0_ne⟩, hv1_ne⟩
    obtain ⟨hC0_sq, hC1_sq, -⟩ :=
      (combining_squares_dvd_iff (aeval_polyC0_ne_polyC1 x) hN_ne).mpr ⟨x varM, hF0'⟩
    have hB0_sq : IsSquare (MvPolynomial.aeval x (polyB 0)) :=
      (isSquare_aeval_polyC0_iff x).mp hC0_sq
    have hB1_sq : IsSquare (MvPolynomial.aeval x (polyB 1)) := by
      rwa [polyC1_def] at hC1_sq
    have hU0_int : (MvPolynomial.aeval x (polyU 0)).IsInt := by
      rw [aeval_polyE] at hE0
      rw [aeval_polyB] at hB0_sq
      exact (integer_test_iff _).mpr ⟨x (varV 0), x (varX 0), x (varY 0), hv0_ne, hE0, hB0_sq⟩
    have hU1_int : (MvPolynomial.aeval x (polyU 1)).IsInt := by
      rw [aeval_polyE] at hE1
      rw [aeval_polyB] at hB1_sq
      exact (integer_test_iff _).mpr ⟨x (varV 1), x (varX 1), x (varY 1), hv1_ne, hE1, hB1_sq⟩
    have hY10_int : (MvPolynomial.aeval x polyCalY ^ 10).IsInt := by
      simpa [polyU_zero, map_pow] using hU0_int
    have hW_int : (MvPolynomial.aeval x polyW).IsInt := by
      simpa [polyU_one] using hU1_int
    have hY10_re_ne : (MvPolynomial.aeval x polyCalY ^ 10).re ≠ 0 := by
      intro hre0
      have h0 : MvPolynomial.aeval x polyCalY ^ 10 = 0 := by
        rw [← hY10_int.intCast_re_eq, hre0, Int.cast_zero]
      exact aeval_polyCalY_ne_zero x (eq_zero_of_pow_eq_zero h0)
    have hrat : GaussianInt.msRatioSum (fun k ↦ x (varZ k)) ∈ Set.range ((↑) : ℚ → ℂ) := by
      let q : ℚ := ((MvPolynomial.aeval x polyW).re : ℚ) /
        ((MvPolynomial.aeval x polyCalY ^ 10).re : ℚ)
      refine ⟨q, ?_⟩
      rw [← aeval_polyW_div_polyCalY_pow_ten]
      have hWc : (MvPolynomial.aeval x polyW : ℂ) = ((MvPolynomial.aeval x polyW).re : ℂ) := by
        simpa using congrArg GaussianInt.toComplex hW_int.intCast_re_eq.symm
      have hYc : ((MvPolynomial.aeval x polyCalY : ℂ) ^ 10) =
          ((MvPolynomial.aeval x polyCalY ^ 10).re : ℂ) := by
        have hp : (MvPolynomial.aeval x polyCalY ^ 10 : GaussianInt) =
            ((MvPolynomial.aeval x polyCalY ^ 10).re : GaussianInt) := hY10_int.intCast_re_eq.symm
        simpa using congrArg GaussianInt.toComplex hp
      rw [hWc, hYc]
      simp [q]
    have hz_int : ∀ k : Fin 10, (x (varZ k)).IsInt := (rationality_criterion _).mp hrat
    let z : Fin 10 → ℤ := fun k ↦ (x (varZ k)).re
    refine ⟨z, ?_, ?_⟩
    · rw [aeval_rename] at hP0
      have hsub : x ∘ varZ = fun k ↦ (z k : GaussianInt) := funext fun k ↦
        (hz_int k).intCast_re_eq.symm
      rw [hsub, ← intCast_eval_eq_aeval, PaperLib.MvPolynomial.eval_substParam] at hP0
      exact Int.cast_injective hP0
    · intro hz9_0
      apply hz9_ne
      have := (hz_int 9).intCast_re_eq
      change ((z 9 : ℤ) : GaussianInt) = x (varZ 9) at this
      rw [hz9_0, Int.cast_zero] at this
      exact this.symm

/-- For fixed `P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ`, the map `a ↦ combinedPolyFor P a` is
computable. -/
theorem computable_combinedPolyFor (P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ) :
    Computable (combinedPolyFor P) := by
  have hP : Computable fun a : ℕ ↦
      MvPolynomial.rename varZ (PaperLib.MvPolynomial.substParam P (a : ℤ)) :=
    (computable_rename_fin varZ).comp
      ((PaperLib.MvPolynomial.computable_substParam P).comp Computability.primrec_int_ofNat.to_comp)
  have heq : combinedPolyFor P = fun a : ℕ ↦
      MvPolynomial.combineEqTwo
        (MvPolynomial.rename varZ (PaperLib.MvPolynomial.substParam P (a : ℤ)))
        (MvPolynomial.combineEqList [polyE 0, polyE 1, polyFCombine]) := by
    funext a
    rw [combinedPolyFor_def, systemPolysFor_def, MvPolynomial.combineEqList_cons_cons]
  rw [heq]
  have hcomb : Computable fun p : MvPolynomial (Fin 18) ℤ ↦
      p ^ 2 + 2 * (MvPolynomial.combineEqList [polyE 0, polyE 1, polyFCombine]) ^ 2 :=
    (Computable.id.pow (Computable.const 2)).add
      (Computable.const (2 * (MvPolynomial.combineEqList [polyE 0, polyE 1, polyFCombine]) ^ 2))
  refine (hcomb.comp hP).of_eq fun a ↦ ?_
  rw [MvPolynomial.combineEqTwo_def]

/-- **Main Theorem (18-variable undecidability over $\mathbb{Z}[i]$)**: there is no algorithm
deciding, for an arbitrary polynomial `F ∈ MvPolynomial (Fin 18) ℤ`, whether `F = 0` has a
solution in `Fin 18 → GaussianInt`. -/
theorem gaussianInt_eighteen_var_undecidable :
    ¬ ComputablePred fun F : MvPolynomial (Fin 18) ℤ ↦
      ∃ x : Fin 18 → GaussianInt, MvPolynomial.aeval x F = 0 := by
  intro hcomp
  obtain ⟨A, P, -, hA_notcomp, hA_rep⟩ := sun_fixed_variable_input
  refine hA_notcomp ?_
  refine ComputablePred.computable_of_manyOneReducible
    ⟨combinedPolyFor P, computable_combinedPolyFor P, fun a ↦ ?_⟩ hcomp
  exact (hA_rep a).trans (exists_aeval_combinedPolyFor_iff P a)

/-- **Corollary ($\mathbb{Z}[i]$-coefficient form)**: solvability in `GaussianInt` for arbitrary
polynomials `F ∈ MvPolynomial (Fin 18) GaussianInt` is undecidable. -/
theorem gaussianInt_eighteen_var_coeff_undecidable :
    ¬ ComputablePred fun F : MvPolynomial (Fin 18) GaussianInt ↦
      ∃ x : Fin 18 → GaussianInt, MvPolynomial.eval x F = 0 := by
  intro hcomp
  refine gaussianInt_eighteen_var_undecidable ?_
  have hmap : Computable (MvPolynomial.map (Int.castRingHom GaussianInt) :
      MvPolynomial (Fin 18) ℤ → MvPolynomial (Fin 18) GaussianInt) :=
    computable_map_fin 18 (computable_intCast.of_eq fun _ ↦ rfl)
  refine ComputablePred.computable_of_manyOneReducible ⟨_, hmap, fun F ↦ ?_⟩ hcomp
  exact exists_congr fun x ↦ by rw [eval_map]; rfl

end Papers.arxiv_2606_12776

end
