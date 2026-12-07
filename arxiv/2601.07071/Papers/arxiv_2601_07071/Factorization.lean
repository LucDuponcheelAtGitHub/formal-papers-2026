module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "LINEture:
   novel signature cryptosystem", arXiv:2601.07071, https://arxiv.org/abs/2601.07071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Papers.arxiv_2601_07071.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3: Parameterization of Substitutions, Transformation 1, Example 1, and `GL_m(𝔽₂)`

Formalizes Section 3.3 of Gennady Khalimov and Yevgen Kotukh,
*"LINEture: novel signature cryptosystem"* (`arXiv:2601.07071`):

* Exact action of each Transformation 1 step (`ρ₁`–`ρ₆`) on `evalSubMatrix` and `subDiffMat`,
  and bijectivity preservation (`transform1Step1to5_bijective`, `transform1_bijective`).
* Polynomial multiplication algebra modulo a monic degree-`m` polynomial over `ZMod 2`.
* Sharp repair of the Section 3.3 inverse formulas (Eqs. (12)–(14)), paired with concrete
  counterexamples (`eq12_literal_counterexample`, `eq14_literal_counterexample`) demonstrating
  that the literal printed Eq. (12) omits `τ_Σ` and literal Eq. (14) reverses `ρ₁⁻¹` and `ρ₂⁻¹`.
* Formal refutation (`public_inversion_without_factorization`) of the claim (line 212) that
  inverting a type-2 substitution requires knowing its secret factorization: every bijective
  `[2m × m]` substitution matrix is inverted directly from its public rows via affine linear
  algebra.
* Bit-exact verification of Example 1 and Table 2 (`m = 6`, modulus `X⁶ + X + 1`,
  `γ = 1 + X + X² + X⁴`).
* Exact cardinality and order-of-magnitude bounds for `GL(Fin m, ZMod 2)` (lines 325–327).

## Main results

* `Papers.arxiv_2601_07071.transform1_bijective`: Transformation 1 preserves bijectivity.
* `Papers.arxiv_2601_07071.transform1_inv_repaired`: exact inversion of Transformation 1.
* `Papers.arxiv_2601_07071.eq12_literal_counterexample` and
  `Papers.arxiv_2601_07071.eq14_literal_counterexample`: counterexamples to literal Eqs. (12)
  and (14).
* `Papers.arxiv_2601_07071.public_inversion_without_factorization`: public affine inversion
  without secret factorization knowledge.
* `Papers.arxiv_2601_07071.example1_table2_verified`: complete bit-exact verification of
  Example 1 (Table 2).
* `Papers.arxiv_2601_07071.card_GL_ZMod2` and `card_GL_ZMod2_gt_pow_sub_two`: exact count and
  `> 2^(m^2 - 2)` lower bound for `GL_m(𝔽₂)`.
-/

public section

namespace Papers.arxiv_2601_07071

open scoped BigOperators Matrix Polynomial

/-! ### Action of `ρ₁`–`ρ₆` on Evaluation and Difference Matrices -/

/-- Row sum of an `[m × m]` binary matrix (used for `v_Σ` and `τ_Σ`). -/
def matrixRowSum {m : ℕ} (M : SquareMatrix m) : Word m :=
  fun c ↦ ∑ j : Fin m, M j c

/-- Entry formula for `matrixRowSum`. -/
@[simp]
theorem matrixRowSum_apply {m : ℕ} (M : SquareMatrix m) (c : Fin m) :
    matrixRowSum M c = ∑ j : Fin m, M j c := by rfl

/-- `ρ₁` shifts the input word by the swap mask `p`: `(ρ₁ p G)(x) = G(x + p)`. -/
theorem evalSubMatrix_rho1 {m : ℕ} (p : Word m) (G : SubMatrix m) (x : Word m) :
    evalSubMatrix (rho1 p G) x = evalSubMatrix G (x + p) := by
  funext c
  rw [evalSubMatrix_apply, evalSubMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [rho1_apply, Pi.add_apply]
  have hz : ∀ a b : ZMod 2,
      (1 - a) * (if b = 0 then G (j, 0) c else G (j, 1 - 0) c) +
        a * (if b = 0 then G (j, 1) c else G (j, 1 - 1) c) =
      (1 - (a + b)) * G (j, 0) c + (a + b) * G (j, 1) c := by
    intro a b
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    have hb : b = 0 ∨ b = 1 := by revert b; decide
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [CharTwo.add_self_eq_zero]
  exact hz (x j) (p j)

/-- `ρ₁` leaves the difference matrix `subDiffMat G` invariant. -/
theorem subDiffMat_rho1 {m : ℕ} (p : Word m) (G : SubMatrix m) :
    subDiffMat (rho1 p G) = subDiffMat G := by
  ext j c
  simp only [subDiffMat_apply, rho1_apply]
  by_cases hp : p j = 0
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte, sub_zero, sub_self, add_comm]

/-- `ρ₂` permutes the input word coordinates by `π`: `(ρ₂ π G)(x) = G(x ∘ π)`. -/
theorem evalSubMatrix_rho2 {m : ℕ} (π : Equiv.Perm (Fin m)) (G : SubMatrix m) (x : Word m) :
    evalSubMatrix (rho2 π G) x = evalSubMatrix G (x ∘ π) := by
  funext c
  rw [evalSubMatrix_apply, evalSubMatrix_apply]
  refine Fintype.sum_equiv π.symm _ _ fun j ↦ ?_
  simp only [rho2_apply, Function.comp_apply, Equiv.apply_symm_apply]

/-- `ρ₂` permutes the rows of `subDiffMat G` by `π.symm`. -/
theorem subDiffMat_rho2 {m : ℕ} (π : Equiv.Perm (Fin m)) (G : SubMatrix m) :
    subDiffMat (rho2 π G) = (subDiffMat G).submatrix π.symm id := by
  ext j c
  simp only [subDiffMat_apply, rho2_apply, Matrix.submatrix_apply, id_eq]

/-- Row permutation preserves matrix invertibility. -/
theorem isUnit_subDiffMat_rho2 {m : ℕ} (π : Equiv.Perm (Fin m)) {G : SubMatrix m}
    (hG : IsUnit (subDiffMat G)) :
    IsUnit (subDiffMat (rho2 π G)) := by
  rw [subDiffMat_rho2, Matrix.isUnit_iff_isUnit_det] at *
  rw [Matrix.det_permute π.symm (subDiffMat G)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with h | h
  · simpa only [h, Units.val_one, Int.cast_one, one_mul] using hG
  · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul,
      CharTwo.neg_eq]
    exact hG

/-- `ρ₃` adds the constant vector `v_Σ = ∑ j, v j` to `evalSubMatrix G x`. -/
theorem evalSubMatrix_rho3 {m : ℕ} (v : SquareMatrix m) (G : SubMatrix m) (x : Word m) :
    evalSubMatrix (rho3 v G) x = evalSubMatrix G x + matrixRowSum v := by
  rw [rho3_eq_add, evalSubMatrix_add, evalSubMatrix_dupRows]
  rfl

/-- `ρ₃` leaves `subDiffMat G` invariant. -/
theorem subDiffMat_rho3 {m : ℕ} (v : SquareMatrix m) (G : SubMatrix m) :
    subDiffMat (rho3 v G) = subDiffMat G := by
  rw [rho3_eq_add, subDiffMat_add, subDiffMat_dupRows, add_zero]

/-- `ρ₄` applies polynomial multiplication modulo `p` to the output word. -/
theorem evalSubMatrix_rho4 {m : ℕ} (p γ : (ZMod 2)[X]) (G : SubMatrix m) (x : Word m) :
    evalSubMatrix (rho4 p γ G) x = polyMulMod p γ (evalSubMatrix G x) := by
  rw [rho4_eq_mul, evalSubMatrix_mul, polyMulMod_eq_vecMul]

/-- `ρ₄` right-multiplies `subDiffMat G` by `polyMulMatrix m p γ`. -/
theorem subDiffMat_rho4 {m : ℕ} (p γ : (ZMod 2)[X]) (G : SubMatrix m) :
    subDiffMat (rho4 p γ G) = subDiffMat G * polyMulMatrix m p γ := by
  rw [rho4_eq_mul, subDiffMat_mul]

/-- `ρ₅` right-multiplies the output word by `φ`. -/
theorem evalSubMatrix_rho5 {m : ℕ} (φ : SquareMatrix m) (G : SubMatrix m) (x : Word m) :
    evalSubMatrix (rho5 φ G) x = evalSubMatrix G x ᵥ* φ := by
  rw [rho5_eq_mul, evalSubMatrix_mul]

/-- `ρ₅` right-multiplies `subDiffMat G` by `φ`. -/
theorem subDiffMat_rho5 {m : ℕ} (φ : SquareMatrix m) (G : SubMatrix m) :
    subDiffMat (rho5 φ G) = subDiffMat G * φ := by
  rw [rho5_eq_mul, subDiffMat_mul]

/-- `ρ₆` adds the constant vector `τ_Σ = ∑ j, τ j` to `evalSubMatrix G x`. -/
theorem evalSubMatrix_rho6 {m : ℕ} (τ : SquareMatrix m) (G : SubMatrix m) (x : Word m) :
    evalSubMatrix (rho6 τ G) x = evalSubMatrix G x + matrixRowSum τ := by
  rw [rho6_eq_add, evalSubMatrix_add, evalSubMatrix_dupRows]
  rfl

/-- `ρ₆` leaves `subDiffMat G` invariant. -/
theorem subDiffMat_rho6 {m : ℕ} (τ : SquareMatrix m) (G : SubMatrix m) :
    subDiffMat (rho6 τ G) = subDiffMat G := by
  rw [rho6_eq_add, subDiffMat_add, subDiffMat_dupRows, add_zero]

/-! ### Polynomial Multiplication Modulo a Monic Degree-`m` Polynomial (`ρ₄`) -/

private lemma mul_modByMonic_left_eq_zero {p q : (ZMod 2)[X]} (hp : p.Monic) :
    (p * q) %ₘ p = 0 :=
  (Polynomial.modByMonic_eq_zero_iff_dvd hp).mpr (dvd_mul_right p q)

private lemma coeff_eq_zero_of_modByMonic_ge {m : ℕ} {p f : (ZMod 2)[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m) {k : ℕ} (hk : m ≤ k) :
    (f %ₘ p).coeff k = 0 := by
  by_cases h0 : f %ₘ p = 0
  · rw [h0, Polynomial.coeff_zero]
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hlt : (f %ₘ p).degree < p.degree :=
      Polynomial.degree_modByMonic_lt f hp
    rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hp.ne_zero] at hlt
    have hnat : (f %ₘ p).natDegree < p.natDegree := WithBot.coe_lt_coe.mp hlt
    omega

private lemma vecToPoly_modByMonic_self {m : ℕ} {p : (ZMod 2)[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m) (v : Word m) :
    vecToPoly v %ₘ p = vecToPoly v := by
  by_cases hv : vecToPoly v = 0
  · rw [hv, Polynomial.zero_modByMonic]
  · apply (Polynomial.modByMonic_eq_self_iff hp).mpr
    rw [Polynomial.degree_eq_natDegree hv, Polynomial.degree_eq_natDegree hp.ne_zero]
    refine WithBot.coe_lt_coe.mpr ?_
    rw [hdeg]
    by_contra hge
    have hcoeff : (vecToPoly v).coeff (vecToPoly v).natDegree = 0 := by
      rw [vecToPoly_coeff]
      have hlt : ¬ ((vecToPoly v).natDegree < m) := by omega
      simp only [hlt, ↓reduceDIte]
    exact Polynomial.leadingCoeff_ne_zero.mpr hv hcoeff

/-- Polynomial multiplication by `1` modulo a monic degree-`m` polynomial is the identity. -/
theorem polyMulMod_one {m : ℕ} {p : (ZMod 2)[X]} (hp : p.Monic) (hdeg : p.natDegree = m)
    (v : Word m) :
    polyMulMod p 1 v = v := by
  rw [polyMulMod_eq, mul_one, vecToPoly_modByMonic_self hp hdeg, polyToVec_vecToPoly]

/-- Composition law for polynomial multiplication modulo a monic degree-`m` polynomial. -/
theorem polyMulMod_mul {m : ℕ} {p : (ZMod 2)[X]} (hp : p.Monic) (hdeg : p.natDegree = m)
    (γ₁ γ₂ : (ZMod 2)[X]) (v : Word m) :
    polyMulMod p γ₂ (polyMulMod p γ₁ v) = polyMulMod p (γ₁ * γ₂) v := by
  rw [polyMulMod_eq, polyMulMod_eq, polyMulMod_eq]
  have hvec : vecToPoly (polyToVec m ((vecToPoly v * γ₁) %ₘ p)) = (vecToPoly v * γ₁) %ₘ p :=
    vecToPoly_polyToVec fun k hk ↦ coeff_eq_zero_of_modByMonic_ge hp hdeg hk
  rw [hvec]
  congr 1
  have hdiv := Polynomial.modByMonic_add_div (vecToPoly v * γ₁) p
  have hcong : ((vecToPoly v * γ₁) %ₘ p * γ₂) %ₘ p = (vecToPoly v * γ₁ * γ₂) %ₘ p := by
    have hadd : (vecToPoly v * γ₁) %ₘ p * γ₂ + p * ((vecToPoly v * γ₁) /ₘ p * γ₂) =
        vecToPoly v * γ₁ * γ₂ := by
      calc
        (vecToPoly v * γ₁) %ₘ p * γ₂ + p * ((vecToPoly v * γ₁) /ₘ p * γ₂)
          = ((vecToPoly v * γ₁) %ₘ p + p * ((vecToPoly v * γ₁) /ₘ p)) * γ₂ := by ring
        _ = vecToPoly v * γ₁ * γ₂ := by rw [hdiv]
    rw [← hadd, Polynomial.add_modByMonic, mul_modByMonic_left_eq_zero hp, add_zero]
  rw [hcong, mul_assoc]

/-- Multiplicative inversion for `polyMulMod` when `(γ * γInv) %ₘ p = 1`. -/
theorem polyMulMod_inv {m : ℕ} {p γ γInv : (ZMod 2)[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m)
    (hinv : (γ * γInv) %ₘ p = 1) (v : Word m) :
    polyMulMod p γInv (polyMulMod p γ v) = v := by
  rw [polyMulMod_mul hp hdeg, polyMulMod_eq]
  have hdiv := Polynomial.modByMonic_add_div (γ * γInv) p
  rw [hinv] at hdiv
  have hcong : (vecToPoly v * (γ * γInv)) %ₘ p = vecToPoly v %ₘ p := by
    have hsplit : vecToPoly v * (γ * γInv) =
        vecToPoly v + p * (vecToPoly v * (γ * γInv /ₘ p)) := by
      calc
        vecToPoly v * (γ * γInv) = vecToPoly v * (1 + p * (γ * γInv /ₘ p)) := by rw [hdiv]
        _ = vecToPoly v + p * (vecToPoly v * (γ * γInv /ₘ p)) := by ring
    rw [hsplit, Polynomial.add_modByMonic, mul_modByMonic_left_eq_zero hp, add_zero]
  rw [hcong, vecToPoly_modByMonic_self hp hdeg, polyToVec_vecToPoly]

/-- `polyMulMatrix m p γ` is invertible whenever `γ` has an inverse `γInv` modulo monic `p`
of degree `m`. -/
theorem isUnit_polyMulMatrix {m : ℕ} {p γ γInv : (ZMod 2)[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m)
    (hinv : (γ * γInv) %ₘ p = 1) :
    IsUnit (polyMulMatrix m p γ) := by
  have hmul : polyMulMatrix m p γ * polyMulMatrix m p γInv = 1 := by
    ext i j
    have hv := polyMulMod_inv hp hdeg hinv (Pi.single i 1)
    rw [polyMulMod_eq_vecMul, polyMulMod_eq_vecMul, Matrix.vecMul_vecMul] at hv
    have hcongr := congr_fun hv j
    simpa only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply, eq_comm] using hcongr
  have hmul' : polyMulMatrix m p γInv * polyMulMatrix m p γ = 1 := by
    have hinv' : (γInv * γ) %ₘ p = 1 := by rwa [mul_comm]
    ext i j
    have hv := polyMulMod_inv hp hdeg hinv' (Pi.single i 1)
    rw [polyMulMod_eq_vecMul, polyMulMod_eq_vecMul, Matrix.vecMul_vecMul] at hv
    have hcongr := congr_fun hv j
    simpa only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply, eq_comm] using hcongr
  exact ⟨⟨polyMulMatrix m p γ, polyMulMatrix m p γInv, hmul, hmul'⟩, rfl⟩

/-- Every polynomial `γ` not divisible by an irreducible monic polynomial `p`
has a multiplicative inverse modulo `p`. -/
theorem exists_poly_inv_mod {p γ : (ZMod 2)[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hndvd : ¬ p ∣ γ) :
    ∃ γInv : (ZMod 2)[X], (γ * γInv) %ₘ p = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcop : IsCoprime p γ := hirr.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨b, ?_⟩
  have h1 : (p * a + γ * b) %ₘ p = 1 %ₘ p := by
    rw [mul_comm p a, mul_comm γ b, hab]
  rw [Polynomial.add_modByMonic, mul_modByMonic_left_eq_zero hp, zero_add] at h1
  have hpos : 0 < p.natDegree := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hdeg0
    exact hirr.not_isUnit (hp1 ▸ isUnit_one)
  have hdeg0 : (1 : (ZMod 2)[X]).degree < p.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hp.ne_zero]
    exact WithBot.coe_lt_coe.mpr hpos
  rw [(Polynomial.modByMonic_eq_self_iff hp).mpr hdeg0] at h1
  exact h1

/-! ### Bijectivity Preservation and Repaired Inversion of Transformation 1 -/

/-- Steps `ρ₁`–`ρ₅` preserve bijectivity (`IsUnit (subDiffMat _)`). -/
theorem isUnit_subDiffMat_transform1Step1to5 {m : ℕ} (p : Word m) (π : Equiv.Perm (Fin m))
    (v : SquareMatrix m) (modPoly γ : (ZMod 2)[X]) (φ : SquareMatrix m) {G : SubMatrix m}
    (hG : IsUnit (subDiffMat G)) (hγ : IsUnit (polyMulMatrix m modPoly γ)) (hφ : IsUnit φ) :
    IsUnit (subDiffMat (transform1Step1to5 p π v modPoly γ φ G)) := by
  rw [transform1Step1to5_eq, subDiffMat_rho5, subDiffMat_rho4, subDiffMat_rho3]
  exact ((isUnit_subDiffMat_rho2 π (by rwa [subDiffMat_rho1])).mul hγ).mul hφ

/-- Transformation 1 (`ρ₁`–`ρ₆`) preserves bijectivity of type-2 group factorizations. -/
theorem transform1_bijective {m : ℕ} (p : Word m) (π : Equiv.Perm (Fin m))
    (v : SquareMatrix m) (modPoly γ : (ZMod 2)[X]) (φ τ : SquareMatrix m) {G : SubMatrix m}
    (hG : Function.Bijective (evalSubMatrix G))
    (hγ : IsUnit (polyMulMatrix m modPoly γ)) (hφ : IsUnit φ) :
    Function.Bijective (evalSubMatrix (transform1 p π v modPoly γ φ τ G)) := by
  rw [bijective_evalSubMatrix_iff] at hG ⊢
  rw [transform1_eq, subDiffMat_rho6]
  exact isUnit_subDiffMat_transform1Step1to5 p π v modPoly γ φ hG hγ hφ

/-- Explicit evaluation formula for full Transformation 1 (`ρ₁`–`ρ₆`). -/
theorem evalSubMatrix_transform1 {m : ℕ} (p : Word m) (π : Equiv.Perm (Fin m))
    (v : SquareMatrix m) (modPoly γ : (ZMod 2)[X]) (φ τ : SquareMatrix m)
    (G : SubMatrix m) (x : Word m) :
    evalSubMatrix (transform1 p π v modPoly γ φ τ G) x =
      polyMulMod modPoly γ (evalSubMatrix G ((x ∘ π) + p) + matrixRowSum v) ᵥ* φ +
        matrixRowSum τ := by
  rw [transform1_eq, evalSubMatrix_rho6, transform1Step1to5_eq, evalSubMatrix_rho5,
    evalSubMatrix_rho4, evalSubMatrix_rho3, evalSubMatrix_rho2, evalSubMatrix_rho1]

/-- Repaired Eq. (12)–(14) inversion of Transformation 1:
first compute `y₃ = γ⁻¹ · ((y + τ_Σ) φ⁻¹) + v_Σ`, apply `g₁⁻¹`, then undo `ρ₁` (`+ p`)
before undoing `ρ₂` (`∘ π.symm`). -/
theorem transform1_inv_repaired {m : ℕ} (p : Word m) (π : Equiv.Perm (Fin m))
    (v : SquareMatrix m) {modPoly γ γInv : (ZMod 2)[X]}
    (hmod : modPoly.Monic) (hdeg : modPoly.natDegree = m)
    (hγ : (γ * γInv) %ₘ modPoly = 1)
    {φ : SquareMatrix m} (hφ : IsUnit φ) (τ : SquareMatrix m)
    {G : SubMatrix m} (hG : IsUnit (subDiffMat G)) (x : Word m) :
    let y := evalSubMatrix (transform1 p π v modPoly γ φ τ G) x
    let y3 := polyMulMod modPoly γInv ((y + matrixRowSum τ) ᵥ* φ⁻¹) + matrixRowSum v
    ((invEvalSubMatrix G y3 + p) ∘ π.symm) = x := by
  intro y y3
  have hy3 : y3 = evalSubMatrix G ((x ∘ π) + p) := by
    change polyMulMod modPoly γInv ((y + matrixRowSum τ) ᵥ* φ⁻¹) + matrixRowSum v = _
    have hy : y + matrixRowSum τ =
        polyMulMod modPoly γ (evalSubMatrix G ((x ∘ π) + p) + matrixRowSum v) ᵥ* φ := by
      dsimp only [y]
      rw [evalSubMatrix_transform1, add_assoc, word_add_self, add_zero]
    rw [hy, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hφ), Matrix.vecMul_one,
      polyMulMod_inv hmod hdeg hγ, add_assoc, word_add_self, add_zero]
  rw [hy3, invEvalSubMatrix_evalSubMatrix hG, add_assoc, word_add_self, add_zero]
  funext i
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-! ### Counterexamples to Literal Eqs. (12) and (14) -/

private lemma trinomial_monic_and_natDegree {n : ℕ} (hn : 2 ≤ n) :
    (Polynomial.X ^ n + Polynomial.X + 1 : (ZMod 2)[X]).Monic ∧
    (Polynomial.X ^ n + Polynomial.X + 1 : (ZMod 2)[X]).natDegree = n := by
  have hle : (Polynomial.X + 1 : (ZMod 2)[X]).degree ≤ 1 := by
    calc
      (Polynomial.X + 1 : (ZMod 2)[X]).degree
        ≤ max (Polynomial.X : (ZMod 2)[X]).degree (1 : (ZMod 2)[X]).degree :=
          Polynomial.degree_add_le _ _
      _ = 1 := by rw [Polynomial.degree_X, Polynomial.degree_one]; rfl
  have hlt : (Polynomial.X + 1 : (ZMod 2)[X]).degree < (Polynomial.X ^ n : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_X_pow n]
    have h1n : (1 : WithBot ℕ) < (n : WithBot ℕ) := by exact_mod_cast (by omega : 1 < n)
    exact lt_of_le_of_lt hle h1n
  have hrew : (Polynomial.X ^ n + Polynomial.X + 1 : (ZMod 2)[X]) =
      Polynomial.X ^ n + (Polynomial.X + 1) := by ring
  rw [hrew]
  exact ⟨(Polynomial.monic_X_pow n).add_of_left hlt, by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩

/-- Counterexample to literal Eq. (12) (Section 3.3, line 303): omitting `τ_Σ` in
`y₃ = γ⁻¹ · (y φ⁻¹) + v_Σ` fails to recover `g₃(x)` whenever `τ_Σ ≠ 0` (witnessed on `m = 2`
with irreducible `X² + X + 1`, `γ = 1`, `φ = I₂`, and bijective `g₁`). -/
theorem eq12_literal_counterexample :
    ∃ (p : Word 2) (π : Equiv.Perm (Fin 2)) (v : SquareMatrix 2)
      (modPoly γ γInv : (ZMod 2)[X]) (φ τ : SquareMatrix 2) (G : SubMatrix 2) (x : Word 2),
      modPoly.Monic ∧ modPoly.natDegree = 2 ∧ (γ * γInv) %ₘ modPoly = 1 ∧
      IsUnit φ ∧ IsUnit (subDiffMat G) ∧
      let g3 := rho2 π (rho1 p G)
      let y := evalSubMatrix (transform1 p π v modPoly γ φ τ G) x
      let y3Literal := polyMulMod modPoly γInv (y ᵥ* φ⁻¹) + matrixRowSum v
      y3Literal ≠ evalSubMatrix g3 x := by
  let modPoly : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  let G : SubMatrix 2 := Matrix.of fun (j, b) c ↦ if b = 1 ∧ j = c then 1 else 0
  let τ : SquareMatrix 2 := Matrix.of fun j c ↦ if j = 0 ∧ c = 0 then 1 else 0
  have ⟨hmodMonic, hmodDeg⟩ := trinomial_monic_and_natDegree (n := 2) (by decide)
  have h1inv : ((1 : (ZMod 2)[X]) * 1) %ₘ modPoly = 1 := by
    rw [mul_one, Polynomial.modByMonic_eq_self_iff hmodMonic, Polynomial.degree_one,
      Polynomial.degree_eq_natDegree hmodMonic.ne_zero, hmodDeg]
    decide
  have hGunit : IsUnit (subDiffMat G) := by
    have hId : subDiffMat G = (1 : SquareMatrix 2) := by
      ext j c
      simp only [subDiffMat_apply, G, Matrix.of_apply, Matrix.one_apply]
      fin_cases j <;> fin_cases c <;> decide
    rw [hId]
    exact isUnit_one
  refine ⟨0, Equiv.refl _, 0, modPoly, 1, 1, 1, τ, G, (0 : Word 2),
    hmodMonic, hmodDeg, h1inv, isUnit_one, hGunit, ?_⟩
  dsimp only
  rw [evalSubMatrix_transform1, inv_one, Matrix.vecMul_one, Matrix.vecMul_one,
    polyMulMod_one hmodMonic hmodDeg, polyMulMod_one hmodMonic hmodDeg]
  have hzero : matrixRowSum (0 : SquareMatrix 2) = 0 := by
    funext c
    simp only [matrixRowSum_apply, Matrix.zero_apply, Finset.sum_const_zero, Pi.zero_apply]
  rw [hzero, add_zero, add_zero]
  have hg3 : evalSubMatrix (rho2 (Equiv.refl _) (rho1 0 G)) (0 : Word 2) =
      evalSubMatrix G (((0 : Word 2) ∘ Equiv.refl _) + 0) := by
    rw [evalSubMatrix_rho2, evalSubMatrix_rho1]
  rw [hg3]
  intro heq
  have h0 := congr_fun heq 0
  simp only [Pi.add_apply] at h0
  have hτ0 : matrixRowSum τ 0 = 1 := by
    simp only [matrixRowSum_apply, τ, Matrix.of_apply]
    decide
  rw [hτ0] at h0
  have hcontra : (1 : ZMod 2) = 0 :=
    add_left_cancel (show evalSubMatrix G (((0 : Word 2) ∘ Equiv.refl _) + 0) 0 + 1 =
      evalSubMatrix G (((0 : Word 2) ∘ Equiv.refl _) + 0) 0 + 0 by simpa only [add_zero] using h0)
  exact one_ne_zero hcontra

/-- Counterexample to literal Eq. (14) (Section 3.3, line 318): applying `ρ₁⁻¹` after `ρ₂⁻¹`
instead of `ρ₂⁻¹` after `ρ₁⁻¹` fails to recover `x` whenever the swap mask `p` is not invariant
under `π` (witnessed on `m = 2` with `p = (1, 0)` and swap permutation `π`). -/
theorem eq14_literal_counterexample :
    ∃ (p : Word 2) (π : Equiv.Perm (Fin 2)) (G : SubMatrix 2) (x : Word 2),
      IsUnit (subDiffMat G) ∧
      let y3 := evalSubMatrix (rho2 π (rho1 p G)) x
      let u := invEvalSubMatrix G y3
      ((u ∘ π.symm) + p) ≠ x := by
  let p : Word 2 := ![1, 0]
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let G : SubMatrix 2 := Matrix.of fun (j, b) c ↦ if b = 1 ∧ j = c then 1 else 0
  have hGunit : IsUnit (subDiffMat G) := by
    have hId : subDiffMat G = (1 : SquareMatrix 2) := by
      ext j c
      simp only [subDiffMat_apply, G, Matrix.of_apply, Matrix.one_apply]
      fin_cases j <;> fin_cases c <;> decide
    rw [hId]
    exact isUnit_one
  refine ⟨p, π, G, 0, hGunit, ?_⟩
  dsimp only
  rw [evalSubMatrix_rho2, evalSubMatrix_rho1, invEvalSubMatrix_evalSubMatrix hGunit]
  intro heq
  have h0 := congr_fun heq 0
  revert h0
  decide

/-! ### Formal Refutation of Section 3.3 Factorization-Secrecy Claim (Line 212) -/

/-- **Refutation of Section 3.3 factorization-secrecy claim (line 212)**:
Contrary to the claim that *"To compute the inverse transformation, `g⁻¹(y) = x` one must know
the factorization `g`"*, every bijective type-2 `[2m × m]` substitution matrix `G` (including
every output of Transformation 1) is inverted by the explicit public affine map
`invEvalSubMatrix G y = (y + subConst G) ᵥ* (subDiffMat G)⁻¹`, computed solely from the entries
of `G` with zero knowledge of the secret factorization `g₁` or masking parameters `ρ₁`–`ρ₆`. -/
theorem public_inversion_without_factorization {m : ℕ} (G : SubMatrix m)
    (hG : Function.Bijective (evalSubMatrix G)) :
    (∀ y : Word m, evalSubMatrix G (invEvalSubMatrix G y) = y) ∧
    (∀ x : Word m, invEvalSubMatrix G (evalSubMatrix G x) = x) := by
  have hunit : IsUnit (subDiffMat G) := (bijective_evalSubMatrix_iff G).mp hG
  exact ⟨evalSubMatrix_invEvalSubMatrix hunit, invEvalSubMatrix_evalSubMatrix hunit⟩

/-! ### Example 1 and Table 2 Bit-Exact Verification (`m = 6`, Lines 232–296) -/

private def bits6 (b0 b1 b2 b3 b4 b5 : ZMod 2) : Word 6 := ![b0, b1, b2, b3, b4, b5]

private def mkSub6 (rows : Fin 6 → Word 6 × Word 6) : SubMatrix 6 :=
  Matrix.of fun (j, b) c ↦ if b = 0 then (rows j).1 c else (rows j).2 c

/-- Prime group factorization `g₁` of Example 1 (Table 2, column 1). -/
def example1G1 : SubMatrix 6 :=
  mkSub6 ![
    (bits6 0 0 0 0 0 0, bits6 1 0 0 0 0 0),
    (bits6 1 0 0 0 0 0, bits6 0 1 0 0 0 0),
    (bits6 0 0 0 0 0 0, bits6 0 0 1 0 0 0),
    (bits6 1 1 0 0 0 0, bits6 0 0 0 1 0 0),
    (bits6 1 0 0 0 0 0, bits6 0 1 0 1 1 0),
    (bits6 1 1 1 0 0 0, bits6 0 0 1 0 0 1)
  ]

/-- Swap mask `ρ₁ = [1, 1, 0, 1, 1, 0]` of Example 1 (line 235). -/
def example1P : Word 6 := bits6 1 1 0 1 1 0

/-- Block permutation `ρ₂ = [3, 4, 0, 1, 5, 2]` of Example 1 (line 236). -/
def example1Pi : Equiv.Perm (Fin 6) where
  toFun := ![3, 4, 0, 1, 5, 2]
  invFun := ![2, 3, 5, 0, 1, 4]
  left_inv := by decide
  right_inv := by decide

/-- Random masking vectors `v = [v₁, ..., v₆]` of Example 1 (lines 239–246). -/
def example1V : SquareMatrix 6 :=
  Matrix.of ![
    bits6 1 0 1 1 1 1,
    bits6 1 0 1 0 0 0,
    bits6 1 1 1 0 0 1,
    bits6 0 1 0 1 0 0,
    bits6 0 0 0 0 0 0,
    bits6 0 1 1 1 1 0
  ]

/-- Primitive degree-6 modulus `X⁶ + X + 1` over `𝔽₂` underlying Table 2 column 5. -/
noncomputable def example1ModPoly : (ZMod 2)[X] :=
  Polynomial.X ^ 6 + Polynomial.X + 1

/-- Polynomial multiplier `γ = 1 + X + X² + X⁴` of Example 1 (line 248). -/
noncomputable def example1Gamma : (ZMod 2)[X] :=
  1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4

/-- Explicit inverse polynomial `γ⁻¹ = X³ + X⁴` modulo `X⁶ + X + 1`. -/
noncomputable def example1GammaInv : (ZMod 2)[X] :=
  Polynomial.X ^ 3 + Polynomial.X ^ 4

/-- Non-singular `[6 × 6]` matrix `φ` of Example 1 (lines 251–258). -/
def example1Phi : SquareMatrix 6 :=
  Matrix.of ![
    bits6 1 0 1 0 0 0,
    bits6 0 0 1 0 1 0,
    bits6 1 1 0 0 0 1,
    bits6 0 0 0 1 1 1,
    bits6 0 1 0 0 0 0,
    bits6 1 1 1 0 1 0
  ]

/-- Additive matrix `τ` of Example 1 (lines 262–271, consistent with Table 2 columns 6–7). -/
def example1Tau : SquareMatrix 6 :=
  Matrix.of ![
    bits6 1 1 1 0 0 1,
    bits6 0 1 1 0 1 0,
    bits6 0 1 0 1 0 1,
    bits6 0 0 1 0 1 1,
    bits6 0 1 0 0 1 0,
    bits6 1 0 1 0 1 0
  ]

/-- Expected Table 2 column 2 (`g₂`). -/
def example1TableG2 : SubMatrix 6 :=
  mkSub6 ![
    (bits6 1 0 0 0 0 0, bits6 0 0 0 0 0 0),
    (bits6 0 1 0 0 0 0, bits6 1 0 0 0 0 0),
    (bits6 0 0 0 0 0 0, bits6 0 0 1 0 0 0),
    (bits6 0 0 0 1 0 0, bits6 1 1 0 0 0 0),
    (bits6 0 1 0 1 1 0, bits6 1 0 0 0 0 0),
    (bits6 1 1 1 0 0 0, bits6 0 0 1 0 0 1)
  ]

/-- Expected Table 2 column 3 (`g₃`). -/
def example1TableG3 : SubMatrix 6 :=
  mkSub6 ![
    (bits6 0 0 0 0 0 0, bits6 0 0 1 0 0 0),
    (bits6 0 0 0 1 0 0, bits6 1 1 0 0 0 0),
    (bits6 1 1 1 0 0 0, bits6 0 0 1 0 0 1),
    (bits6 1 0 0 0 0 0, bits6 0 0 0 0 0 0),
    (bits6 0 1 0 0 0 0, bits6 1 0 0 0 0 0),
    (bits6 0 1 0 1 1 0, bits6 1 0 0 0 0 0)
  ]

/-- Expected Table 2 column 4 (`g₄`). -/
def example1TableG4 : SubMatrix 6 :=
  mkSub6 ![
    (bits6 1 0 1 1 1 1, bits6 1 0 0 1 1 1),
    (bits6 1 0 1 1 0 0, bits6 0 1 1 0 0 0),
    (bits6 0 0 0 0 0 1, bits6 1 1 0 0 0 0),
    (bits6 1 1 0 1 0 0, bits6 0 1 0 1 0 0),
    (bits6 0 1 0 0 0 0, bits6 1 0 0 0 0 0),
    (bits6 0 0 1 0 0 0, bits6 1 1 1 1 1 0)
  ]

/-- Expected Table 2 column 5 (`g₅`). -/
def example1TableG5 : SubMatrix 6 :=
  mkSub6 ![
    (bits6 0 0 1 0 1 1, bits6 1 1 0 1 0 1),
    (bits6 0 1 1 0 1 1, bits6 1 0 0 0 1 1),
    (bits6 1 0 1 1 1 1, bits6 1 0 0 1 1 1),
    (bits6 1 1 1 0 0 0, bits6 0 0 0 0 1 0),
    (bits6 0 1 1 1 0 1, bits6 1 1 1 0 1 0),
    (bits6 1 1 1 1 1 0, bits6 1 1 1 0 0 1)
  ]

/-- Expected Table 2 column 6 (`g₆`). -/
def example1TableG6 : SubMatrix 6 :=
  mkSub6 ![
    (bits6 0 1 1 0 1 1, bits6 0 1 1 1 1 1),
    (bits6 0 1 0 0 0 1, bits6 0 0 0 0 1 0),
    (bits6 1 1 0 1 0 0, bits6 0 0 0 1 0 1),
    (bits6 0 1 0 0 1 1, bits6 0 1 0 0 0 0),
    (bits6 0 0 0 1 1 0, bits6 0 0 0 0 1 1),
    (bits6 0 0 0 1 0 0, bits6 1 0 1 0 0 1)
  ]

/-- Expected Table 2 column 7 (`g₇`). -/
def example1TableG7 : SubMatrix 6 :=
  mkSub6 ![
    (bits6 1 0 0 0 1 0, bits6 1 0 0 1 1 0),
    (bits6 0 0 1 0 1 1, bits6 0 1 1 0 0 0),
    (bits6 1 0 0 0 0 1, bits6 0 1 0 0 0 0),
    (bits6 0 1 1 0 0 0, bits6 0 1 1 0 1 1),
    (bits6 0 1 0 1 0 0, bits6 0 1 0 0 0 1),
    (bits6 1 0 1 1 1 0, bits6 0 0 0 0 1 1)
  ]

private def example1GammaMat : SquareMatrix 6 :=
  Matrix.of ![
    bits6 1 1 1 0 1 0,
    bits6 0 1 1 1 0 1,
    bits6 1 1 1 1 1 0,
    bits6 0 1 1 1 1 1,
    bits6 1 1 1 1 1 1,
    bits6 1 0 1 1 1 1
  ]

private lemma example1ModPoly_monic : example1ModPoly.Monic :=
  (trinomial_monic_and_natDegree (n := 6) (by decide)).1

private lemma example1ModPoly_natDegree : example1ModPoly.natDegree = 6 :=
  (trinomial_monic_and_natDegree (n := 6) (by decide)).2

private lemma modByMonic_eq_of_eq_mul_add {p a q r : (ZMod 2)[X]} (hp : p.Monic)
    (heq : a = p * q + r) (hr : r.degree < p.degree) : a %ₘ p = r := by
  rw [heq, Polynomial.add_modByMonic, mul_modByMonic_left_eq_zero hp, zero_add]
  exact (Polynomial.modByMonic_eq_self_iff hp).mpr hr

private lemma vecToPoly_degree_lt_six (v : Word 6) :
    (vecToPoly v).degree < example1ModPoly.degree := by
  rw [Polynomial.degree_eq_natDegree example1ModPoly_monic.ne_zero, example1ModPoly_natDegree]
  by_cases hv : vecToPoly v = 0
  · rw [hv, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 6
  · rw [Polynomial.degree_eq_natDegree hv]
    refine WithBot.coe_lt_coe.mpr ?_
    by_contra hge
    have hcoeff : (vecToPoly v).coeff (vecToPoly v).natDegree = 0 := by
      rw [vecToPoly_coeff]
      have hlt : ¬ ((vecToPoly v).natDegree < 6) := by omega
      simp only [hlt, ↓reduceDIte]
    exact Polynomial.leadingCoeff_ne_zero.mpr hv hcoeff

private lemma vecToPoly_six_eq (b0 b1 b2 b3 b4 b5 : ZMod 2) :
    vecToPoly (bits6 b0 b1 b2 b3 b4 b5) =
      Polynomial.C b0 + Polynomial.C b1 * Polynomial.X + Polynomial.C b2 * Polynomial.X ^ 2 +
        Polynomial.C b3 * Polynomial.X ^ 3 + Polynomial.C b4 * Polynomial.X ^ 4 +
        Polynomial.C b5 * Polynomial.X ^ 5 := by
  ext k
  rw [vecToPoly_coeff]
  match k with
  | 0 => simp [bits6]
  | 1 => simp [bits6]
  | 2 => simp [bits6]
  | 3 => simp [bits6]
  | 4 => simp [bits6]
  | 5 => simp [bits6]
  | k + 6 =>
    have hlt : ¬ (k + 6 < 6) := by omega
    simp only [hlt, ↓reduceDIte, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    have h2 : k + 6 ≠ 2 := by omega
    have h3 : k + 6 ≠ 3 := by omega
    have h4 : k + 6 ≠ 4 := by omega
    have h5 : k + 6 ≠ 5 := by omega
    simp [h2, h3, h4, h5]

private lemma example1_poly_row_mod {n : ℕ} (r : Word 6) (q : (ZMod 2)[X])
    (heq : Polynomial.X ^ n * example1Gamma = example1ModPoly * q + vecToPoly r) :
    (Polynomial.X ^ n * example1Gamma) %ₘ example1ModPoly = vecToPoly r :=
  modByMonic_eq_of_eq_mul_add example1ModPoly_monic heq (vecToPoly_degree_lt_six r)

private lemma polyMulMatrix_example1_eq :
    polyMulMatrix 6 example1ModPoly example1Gamma = example1GammaMat := by
  have hchar : (2 : (ZMod 2)[X]) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congr_arg Polynomial.C h2
  have hmod : ∀ i : Fin 6,
      (Polynomial.X ^ i.val * example1Gamma) %ₘ example1ModPoly =
        vecToPoly (example1GammaMat i) := by
    intro i
    fin_cases i
    · change (Polynomial.X ^ 0 * example1Gamma) %ₘ example1ModPoly =
        vecToPoly (bits6 1 1 1 0 1 0)
      refine example1_poly_row_mod (bits6 1 1 1 0 1 0) 0 ?_
      rw [vecToPoly_six_eq]
      dsimp only [example1Gamma, example1ModPoly]
      simp only [map_one, map_zero]
      ring
    · change (Polynomial.X ^ 1 * example1Gamma) %ₘ example1ModPoly =
        vecToPoly (bits6 0 1 1 1 0 1)
      refine example1_poly_row_mod (bits6 0 1 1 1 0 1) 0 ?_
      rw [vecToPoly_six_eq]
      dsimp only [example1Gamma, example1ModPoly]
      simp only [map_one, map_zero]
      ring
    · change (Polynomial.X ^ 2 * example1Gamma) %ₘ example1ModPoly =
        vecToPoly (bits6 1 1 1 1 1 0)
      refine example1_poly_row_mod (bits6 1 1 1 1 1 0) 1 ?_
      rw [vecToPoly_six_eq]
      dsimp only [example1Gamma, example1ModPoly]
      simp only [map_one, map_zero]
      apply sub_eq_zero.mp
      calc
        Polynomial.X ^ 2 * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4) -
            ((Polynomial.X ^ 6 + Polynomial.X + 1) * 1 +
              (1 + 1 * Polynomial.X + 1 * Polynomial.X ^ 2 + 1 * Polynomial.X ^ 3 +
                1 * Polynomial.X ^ 4 + 0 * Polynomial.X ^ 5))
          = -(2 : (ZMod 2)[X]) * (1 + Polynomial.X) := by ring
        _ = 0 := by rw [hchar, neg_zero, zero_mul]
    · change (Polynomial.X ^ 3 * example1Gamma) %ₘ example1ModPoly =
        vecToPoly (bits6 0 1 1 1 1 1)
      refine example1_poly_row_mod (bits6 0 1 1 1 1 1) Polynomial.X ?_
      rw [vecToPoly_six_eq]
      dsimp only [example1Gamma, example1ModPoly]
      simp only [map_one, map_zero]
      apply sub_eq_zero.mp
      calc
        Polynomial.X ^ 3 * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4) -
            ((Polynomial.X ^ 6 + Polynomial.X + 1) * Polynomial.X +
              (0 + 1 * Polynomial.X + 1 * Polynomial.X ^ 2 + 1 * Polynomial.X ^ 3 +
                1 * Polynomial.X ^ 4 + 1 * Polynomial.X ^ 5))
          = -(2 : (ZMod 2)[X]) * (Polynomial.X + Polynomial.X ^ 2) := by ring
        _ = 0 := by rw [hchar, neg_zero, zero_mul]
    · change (Polynomial.X ^ 4 * example1Gamma) %ₘ example1ModPoly =
        vecToPoly (bits6 1 1 1 1 1 1)
      refine example1_poly_row_mod (bits6 1 1 1 1 1 1) (1 + Polynomial.X ^ 2) ?_
      rw [vecToPoly_six_eq]
      dsimp only [example1Gamma, example1ModPoly]
      simp only [map_one]
      apply sub_eq_zero.mp
      calc
        Polynomial.X ^ 4 * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4) -
            ((Polynomial.X ^ 6 + Polynomial.X + 1) * (1 + Polynomial.X ^ 2) +
              (1 + 1 * Polynomial.X + 1 * Polynomial.X ^ 2 + 1 * Polynomial.X ^ 3 +
                1 * Polynomial.X ^ 4 + 1 * Polynomial.X ^ 5))
          = -(2 : (ZMod 2)[X]) * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) := by ring
        _ = 0 := by rw [hchar, neg_zero, zero_mul]
    · change (Polynomial.X ^ 5 * example1Gamma) %ₘ example1ModPoly =
        vecToPoly (bits6 1 0 1 1 1 1)
      refine example1_poly_row_mod (bits6 1 0 1 1 1 1) (1 + Polynomial.X + Polynomial.X ^ 3) ?_
      rw [vecToPoly_six_eq]
      dsimp only [example1Gamma, example1ModPoly]
      simp only [map_one, map_zero]
      apply sub_eq_zero.mp
      calc
        Polynomial.X ^ 5 * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4) -
            ((Polynomial.X ^ 6 + Polynomial.X + 1) * (1 + Polynomial.X + Polynomial.X ^ 3) +
              (1 + 0 * Polynomial.X + 1 * Polynomial.X ^ 2 + 1 * Polynomial.X ^ 3 +
                1 * Polynomial.X ^ 4 + 1 * Polynomial.X ^ 5))
          = -(2 : (ZMod 2)[X]) * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
              Polynomial.X ^ 4) := by ring
        _ = 0 := by rw [hchar, neg_zero, zero_mul]
  ext i c
  rw [polyMulMatrix_apply, hmod i, vecToPoly_coeff]
  simp only [c.isLt, ↓reduceDIte]

private def example1G1DiffInv : SquareMatrix 6 :=
  Matrix.of ![
    bits6 1 0 0 0 0 0,
    bits6 1 1 0 0 0 0,
    bits6 0 0 1 0 0 0,
    bits6 0 1 0 1 0 0,
    bits6 0 0 0 1 1 0,
    bits6 0 1 0 0 0 1
  ]

private def example1G7DiffInv : SquareMatrix 6 :=
  Matrix.of ![
    bits6 1 1 1 1 1 0,
    bits6 0 1 0 1 0 0,
    bits6 1 1 1 1 0 1,
    bits6 1 0 0 0 0 0,
    bits6 1 0 0 1 1 0,
    bits6 1 0 0 0 1 0
  ]

/-- Bit-exact verification of all six transformation stages (`g₁ → g₂ → g₃ → g₄ → g₅ → g₆ → g₇`)
and bijectivity of Example 1 (Table 2, lines 232–296). -/
theorem example1_table2_verified :
    rho1 example1P example1G1 = example1TableG2 ∧
    rho2 example1Pi example1TableG2 = example1TableG3 ∧
    rho3 example1V example1TableG3 = example1TableG4 ∧
    rho4 example1ModPoly example1Gamma example1TableG4 = example1TableG5 ∧
    rho5 example1Phi example1TableG5 = example1TableG6 ∧
    rho6 example1Tau example1TableG6 = example1TableG7 ∧
    transform1 example1P example1Pi example1V example1ModPoly example1Gamma example1Phi
      example1Tau example1G1 = example1TableG7 ∧
    Function.Bijective (evalSubMatrix example1G1) ∧
    Function.Bijective (evalSubMatrix example1TableG7) := by
  have hg2 : rho1 example1P example1G1 = example1TableG2 := by
    ext ⟨j, b⟩ c
    rw [rho1_apply]
    fin_cases j <;> fin_cases b <;> fin_cases c <;> decide
  have hg3 : rho2 example1Pi example1TableG2 = example1TableG3 := by
    ext ⟨j, b⟩ c
    rw [rho2_apply]
    fin_cases j <;> fin_cases b <;> fin_cases c <;> decide
  have hg4 : rho3 example1V example1TableG3 = example1TableG4 := by
    rw [rho3_eq_add]
    ext ⟨j, b⟩ c
    simp only [Matrix.add_apply, dupRows_apply]
    fin_cases j <;> fin_cases b <;> fin_cases c <;> decide
  have hg5 : rho4 example1ModPoly example1Gamma example1TableG4 = example1TableG5 := by
    rw [rho4_eq_mul, polyMulMatrix_example1_eq]
    decide
  have hg6 : rho5 example1Phi example1TableG5 = example1TableG6 := by
    rw [rho5_eq_mul]
    decide
  have hg7 : rho6 example1Tau example1TableG6 = example1TableG7 := by
    rw [rho6_eq_add]
    ext ⟨j, b⟩ c
    simp only [Matrix.add_apply, dupRows_apply]
    fin_cases j <;> fin_cases b <;> fin_cases c <;> decide
  have hfull : transform1 example1P example1Pi example1V example1ModPoly example1Gamma
      example1Phi example1Tau example1G1 = example1TableG7 := by
    rw [transform1_eq, transform1Step1to5_eq, hg2, hg3, hg4, hg5, hg6, hg7]
  have hbij1 : Function.Bijective (evalSubMatrix example1G1) := by
    rw [bijective_evalSubMatrix_iff]
    let D1 : SquareMatrix 6 := Matrix.of fun j c ↦ example1G1 (j, 0) c + example1G1 (j, 1) c
    have hdiff : subDiffMat example1G1 = D1 := by ext j c; exact subDiffMat_apply _ _ _
    rw [hdiff]
    have hmul : D1 * example1G1DiffInv = 1 := by decide
    have hmul' : example1G1DiffInv * D1 = 1 := by decide
    exact ⟨⟨D1, example1G1DiffInv, hmul, hmul'⟩, rfl⟩
  have hbij7 : Function.Bijective (evalSubMatrix example1TableG7) := by
    rw [bijective_evalSubMatrix_iff]
    let D7 : SquareMatrix 6 :=
      Matrix.of fun j c ↦ example1TableG7 (j, 0) c + example1TableG7 (j, 1) c
    have hdiff : subDiffMat example1TableG7 = D7 := by ext j c; exact subDiffMat_apply _ _ _
    rw [hdiff]
    have hmul : D7 * example1G7DiffInv = 1 := by decide
    have hmul' : example1G7DiffInv * D7 = 1 := by decide
    exact ⟨⟨D7, example1G7DiffInv, hmul, hmul'⟩, rfl⟩
  exact ⟨hg2, hg3, hg4, hg5, hg6, hg7, hfull, hbij1, hbij7⟩

/-! ### Cardinality and Order-of-Magnitude Bounds for `GL_m(𝔽₂)` (Lines 325–329) -/

/-- Exact number of non-singular `[m × m]` binary matrices (Section 3.3, line 326):
`|GL(Fin m, ZMod 2)| = ∏ k ∈ Fin m, (2^m - 2^k)`. -/
theorem card_GL_ZMod2 (m : ℕ) :
    Nat.card (GL (Fin m) (ZMod 2)) = ∏ k : Fin m, (2 ^ m - 2 ^ k.val) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using
    (Matrix.card_GL_field (n := m) (𝔽 := ZMod 2))

/-- Upper bound `|GL(Fin m, ZMod 2)| ≤ 2^(m^2)` (strict for `m ≥ 1`). -/
theorem card_GL_ZMod2_le_pow (m : ℕ) :
    Nat.card (GL (Fin m) (ZMod 2)) ≤ 2 ^ (m ^ 2) := by
  rw [card_GL_ZMod2]
  calc
    ∏ k : Fin m, (2 ^ m - 2 ^ k.val) ≤ ∏ _k : Fin m, 2 ^ m :=
      Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _
    _ = (2 ^ m) ^ m := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = 2 ^ (m ^ 2) := by rw [← pow_mul, sq]

private lemma prod_one_sub_inv_two_pow_ge (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℚ) / 4 + 1 / (2 : ℚ) ^ (m + 1) ≤
      ∏ j ∈ Finset.range m, (1 - 1 / (2 : ℚ) ^ (j + 1)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num [Finset.prod_range_succ]
  | succ k hk ih =>
    rw [Finset.prod_range_succ]
    have hpos : (0 : ℚ) ≤ 1 - 1 / (2 : ℚ) ^ (k + 1) := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      rw [sub_nonneg, div_le_one (by positivity)]
      exact h1
    have hstep : ((1 : ℚ) / 4 + 1 / (2 : ℚ) ^ (k + 1)) * (1 - 1 / (2 : ℚ) ^ (k + 1)) ≤
        (∏ j ∈ Finset.range k, (1 - 1 / (2 : ℚ) ^ (j + 1))) * (1 - 1 / (2 : ℚ) ^ (k + 1)) :=
      mul_le_mul_of_nonneg_right ih hpos
    refine le_trans ?_ hstep
    have hp : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
    have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
      have hpow : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      exact hpow
    have hpow2 : (2 : ℚ) ^ (k + 2) = 2 * (2 : ℚ) ^ (k + 1) := by rw [pow_succ]; ring
    rw [hpow2]
    have hinv : 1 / ((2 : ℚ) ^ (k + 1)) ^ 2 ≤ 1 / (4 * (2 : ℚ) ^ (k + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hdiff : ((1 : ℚ) / 4 + 1 / (2 : ℚ) ^ (k + 1)) * (1 - 1 / (2 : ℚ) ^ (k + 1)) -
        ((1 : ℚ) / 4 + 1 / (2 * (2 : ℚ) ^ (k + 1))) =
        1 / (4 * (2 : ℚ) ^ (k + 1)) - 1 / ((2 : ℚ) ^ (k + 1)) ^ 2 := by
      field_simp
      ring
    linarith

/-- Strict lower bound `2^(m^2 - 2) < |GL(Fin m, ZMod 2)|` for all `m ≥ 2`, rigorously
justifying the Section 3.3 estimate `|GL_m(𝔽₂)| ≈ 2^(m^2 - 2)` (line 326). -/
theorem card_GL_ZMod2_gt_pow_sub_two {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m ^ 2 - 2) < Nat.card (GL (Fin m) (ZMod 2)) := by
  have hm2 : 2 ≤ m ^ 2 := by nlinarith
  rw [card_GL_ZMod2]
  have hQ : ((2 ^ (m ^ 2 - 2) : ℕ) : ℚ) < ((∏ k : Fin m, (2 ^ m - 2 ^ k.val) : ℕ) : ℚ) := by
    have hprod_eq : ((∏ k : Fin m, (2 ^ m - 2 ^ k.val) : ℕ) : ℚ) =
        (2 : ℚ) ^ (m ^ 2) * ∏ j ∈ Finset.range m, (1 - 1 / (2 : ℚ) ^ (j + 1)) := by
      rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun k ↦ ((2 ^ m - 2 ^ k : ℕ) : ℚ))]
      have hfactor : ∀ k ∈ Finset.range m,
          ((2 ^ m - 2 ^ k : ℕ) : ℚ) = (2 : ℚ) ^ m * (1 - 1 / (2 : ℚ) ^ (m - k)) := by
        intro k hk
        have hlt : k < m := Finset.mem_range.mp hk
        have hle : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt)
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        have hsplit : (2 : ℚ) ^ m = (2 : ℚ) ^ k * (2 : ℚ) ^ (m - k) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        have hne : (2 : ℚ) ^ (m - k) ≠ 0 := by positivity
        field_simp [hne]
        linarith
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul, sq]
      congr 1
      have hbij : ∏ k ∈ Finset.range m, (1 - 1 / (2 : ℚ) ^ (m - k)) =
          ∏ j ∈ Finset.range m, (1 - 1 / (2 : ℚ) ^ (j + 1)) := by
        refine Finset.prod_bij (fun k _ ↦ m - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk ⊢
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_range] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk
          have hsub : m - 1 - k + 1 = m - k := by omega
          rw [hsub]
      exact hbij
    rw [hprod_eq]
    have hlow := prod_one_sub_inv_two_pow_ge m hm
    have hstrict : (1 : ℚ) / 4 < ∏ j ∈ Finset.range m, (1 - 1 / (2 : ℚ) ^ (j + 1)) := by
      have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (m + 1) := by positivity
      linarith
    have hpow : ((2 ^ (m ^ 2 - 2) : ℕ) : ℚ) = (2 : ℚ) ^ (m ^ 2) * (1 / 4) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have hsplit : (2 : ℚ) ^ (m ^ 2) = (2 : ℚ) ^ (m ^ 2 - 2) * (2 : ℚ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hm2]
      rw [hsplit]
      ring
    rw [hpow]
    exact mul_lt_mul_of_pos_left hstrict (by positivity)
  exact_mod_cast hQ

/-- Memory cost comparison (Section 3.3, line 329): a `[2m × m]` group-factorization substitution
uses `2m²` bits, which is strictly smaller than the `m · 2^m` bits of a lookup table for `m ≥ 5`
(and `≤` for `m ≥ 4`). -/
theorem factorization_memory_le_table {m : ℕ} (hm : 4 ≤ m) :
    2 * m ^ 2 ≤ m * 2 ^ m := by
  have h2m : 2 * m ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  calc
    2 * m ^ 2 = m * (2 * m) := by ring
    _ ≤ m * 2 ^ m := Nat.mul_le_mul_left m h2m

end Papers.arxiv_2601_07071
