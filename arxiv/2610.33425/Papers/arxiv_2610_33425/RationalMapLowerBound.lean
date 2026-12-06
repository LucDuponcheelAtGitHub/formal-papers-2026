module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2610_33425.RationalMapDim

import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Matrix Conjugation Derivatives and Jacobian Lower Bounds for Rational Parametrizations

This module develops two components used to bound the affine Zariski topological Krull dimension
of matrix solution loci from below:

1. **Matrix differential calculus over `FractionRing (MvPolynomial σ K)`**: Leibniz rule for
   entrywise formal partial derivatives `fracPderiv` on matrix products, inverse matrices
   `u : GL (Fin n) (FractionRing (MvPolynomial σ K))`, and matrix conjugations `u A u⁻¹`, together
   with adjugate identities and a formula for `ratJacobiMatrixAt` on polynomial matrix
   conjugations `M(x) A(x) M(x)⁻¹` away from `det M(x) = 0`.
2. **Jacobian minor dimension lower bound over `ℂ`**: if a rational map
   `x ↦ (P j(x) / Q(x))_{j ∈ τ}` defined on a subset `U ⊆ σ → ℂ` (with `v ∈ U` and `Q ≠ 0` on
   `U`) lands in a Zariski-closed set `Z ⊆ τ → ℂ` and has a nonvanishing `σ × σ` Jacobian minor at
   `v`, then the corresponding `σ` rational functions are algebraically independent over `ℂ` and
   `Fintype.card σ ≤ topologicalKrullDim Z`.

## Main declarations

* `fracPderiv_mul_matrix`, `fracPderiv_inv_matrix`, `fracPderiv_conj_matrix`: entrywise formal
  partial derivatives of matrix products, `GL` inverses, and conjugations.
* `gl_det_ne_zero`, `mapMatrix_adjugate_of_gl`, `map_conj_adj_div`,
  `ratJacobiMatrixAt_conj_apply`: adjugate-determinant identities and the point-evaluated
  Jacobian formula for matrix conjugation `M(x) A(x) M(x)⁻¹`.
* `ker_aeval_rat_le_vanishingIdeal`: polynomial relations among `P j / Q` belong to the
  vanishing ideal of the rational image of `U`.
* `algebraicIndependent_rat_of_jacobi_det_ne_zero`: nonvanishing of a `σ × σ` Jacobian minor at
  `v` implies algebraic independence of `(P (rIdx i) / Q)_{i ∈ σ}` over `ℂ`.
* `le_topologicalKrullDim_of_rat_param_det_ne_zero`: Krull dimension lower bound
  `Fintype.card σ ≤ topologicalKrullDim Z` from a nonvanishing `σ × σ` Jacobian minor.

## Source correspondence

* Section 4 (proof of Lemma 1.1 and the Möbius matrix zero-locus bound) of Jiachen
  Lu, *Noncommutative algebraic sets are not generically nc manifolds*, `arXiv:2610.33425v1`:
  dimension lower bounds for rational conjugacy/orbit parametrizations of matrix varieties.

## Formalization Notes

None.
-/

public section

open AlgebraicGeometry Matrix MvPolynomial Order Set TopologicalSpace Topology

namespace Papers.arxiv_2610_33425

/-! ### Matrix differential calculus and adjugate conjugation identities -/

section MatrixFracPderiv

private lemma fracPderiv_sum {K σ ι : Type*} [Field K] (k : σ) (s : Finset ι)
    (f : ι → FractionRing (MvPolynomial σ K)) :
    fracPderiv k (∑ l ∈ s, f l) = ∑ l ∈ s, fracPderiv k (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, fracPderiv_add, ih]

/-- Leibniz rule for entrywise formal partial differentiation `fracPderiv k` on products of
square matrices over `FractionRing (MvPolynomial σ K)`. -/
theorem fracPderiv_mul_matrix {K σ : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial σ K))) (k : σ) :
    (A * B).map (fracPderiv k) = A.map (fracPderiv k) * B + A * B.map (fracPderiv k) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [fracPderiv_sum (s := Finset.univ), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ fracPderiv_mul k (A i l) (B l j)

/-- Entrywise formal partial derivative of the inverse matrix `u.inv` for
`u : GL (Fin n) (FractionRing (MvPolynomial σ K))`. -/
theorem fracPderiv_inv_matrix {K σ : Type*} [Field K] {n : ℕ}
    (u : GL (Fin n) (FractionRing (MvPolynomial σ K))) (k : σ) :
    (u.inv).map (fracPderiv k) = -u.inv * ((u.val).map (fracPderiv k)) * u.inv := by
  have hprod : ((u.val * u.inv).map (fracPderiv k)) = 0 := by
    rw [u.val_inv]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply_ne]
  rw [fracPderiv_mul_matrix] at hprod
  have hstep := eq_neg_of_add_eq_zero_right hprod
  calc (u.inv).map (fracPderiv k)
      = u.inv * (u.val * (u.inv).map (fracPderiv k)) := by
        rw [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul]
    _ = -u.inv * ((u.val).map (fracPderiv k)) * u.inv := by
        rw [hstep]
        simp [Matrix.mul_assoc]

/-- Entrywise formal partial derivative of matrix conjugation `u A u⁻¹` over
`FractionRing (MvPolynomial σ K)`. -/
theorem fracPderiv_conj_matrix {K σ : Type*} [Field K] {n : ℕ}
    (u : GL (Fin n) (FractionRing (MvPolynomial σ K)))
    (A : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial σ K))) (k : σ) :
    (u.val * A * u.inv).map (fracPderiv k) =
      u.val *
        ((u.inv * (u.val).map (fracPderiv k)) * A -
          A * (u.inv * (u.val).map (fracPderiv k)) +
          A.map (fracPderiv k)) * u.inv := by
  rw [fracPderiv_mul_matrix, fracPderiv_mul_matrix, fracPderiv_inv_matrix u k]
  calc ((u.val).map (fracPderiv k) * A + u.val * A.map (fracPderiv k)) * u.inv +
        (u.val * A) * (-u.inv * (u.val).map (fracPderiv k) * u.inv)
      = (u.val * u.inv) * (u.val).map (fracPderiv k) * A * u.inv +
          u.val * A.map (fracPderiv k) * u.inv -
          u.val * A * u.inv * (u.val).map (fracPderiv k) * u.inv := by
        rw [u.val_inv, Matrix.one_mul, Matrix.add_mul]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        rw [← sub_eq_add_neg]
    _ = u.val *
          ((u.inv * (u.val).map (fracPderiv k)) * A -
            A * (u.inv * (u.val).map (fracPderiv k)) +
            A.map (fracPderiv k)) * u.inv := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_assoc]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply]
        ring

/-- Every invertible matrix `u : GL (Fin n) R` over a nontrivial commutative ring has nonzero
determinant. -/
theorem gl_det_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (u : GL (Fin n) R) :
    u.val.det ≠ 0 := by
  have h := congrArg Matrix.det u.val_inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)

/-- If a ring homomorphism `f : R →+* S` maps `M` to `u.val` for `u : GL (Fin n) S`, then
`f.mapMatrix M.adjugate = f M.det • u.inv`. -/
theorem mapMatrix_adjugate_of_gl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (u : GL (Fin n) S) (hu : u.val = f.mapMatrix M) :
    f.mapMatrix M.adjugate = f M.det • u.inv := by
  have h1 : f.mapMatrix (M * M.adjugate) = f M.det • (1 : Matrix (Fin n) (Fin n) S) := by
    rw [Matrix.mul_adjugate]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  rw [map_mul, ← hu] at h1
  calc f.mapMatrix M.adjugate
      = u.inv * (u.val * f.mapMatrix M.adjugate) := by
        rw [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul]
    _ = f M.det • u.inv := by rw [h1, Matrix.mul_smul, Matrix.mul_one]

/-- If `f : R →+* K` (`K` a field) maps `M` to `u.val` for `u : GL (Fin n) K`, then
`f.mapMatrix (M * A * M.adjugate) = f M.det • (u.val * f.mapMatrix A * u.inv)`. -/
theorem map_conj_adj_div {R K : Type*} [CommRing R] [Field K] (f : R →+* K) {n : ℕ}
    (M A : Matrix (Fin n) (Fin n) R) (u : GL (Fin n) K) (hu : u.val = f.mapMatrix M) :
    f.mapMatrix (M * A * M.adjugate) = f M.det • (u.val * f.mapMatrix A * u.inv) := by
  rw [map_mul, map_mul, mapMatrix_adjugate_of_gl f M u hu, ← hu, Matrix.mul_smul]

/-- Point-evaluated Jacobian formula for a polynomial matrix conjugation `M(x) A(x) M(x)⁻¹`
written with numerator `(M * A * M.adjugate) i j` and denominator `M.det` at a point `x` where
`det M(x) ≠ 0`. -/
theorem ratJacobiMatrixAt_conj_apply {σ τ : Type*} {n : ℕ}
    (Mpoly Apoly : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (P D : τ → MvPolynomial σ ℂ) (t : τ) (i j : Fin n)
    (hP : P t = (Mpoly * Apoly * Mpoly.adjugate) i j) (hD : D t = Mpoly.det)
    {x : σ → ℂ} (hx : MvPolynomial.eval x Mpoly.det ≠ 0) (s : σ) :
    let Mx := (MvPolynomial.eval x).mapMatrix Mpoly
    let uMx : GL (Fin n) ℂ := Matrix.nonsingInvUnit Mx (isUnit_iff_ne_zero.mpr (by
      have h : MvPolynomial.eval x Mpoly.det = Mx.det :=
        RingHom.map_det (MvPolynomial.eval x) Mpoly
      rwa [← h]))
    let Ax := (MvPolynomial.eval x).mapMatrix Apoly
    let δM := (MvPolynomial.eval x).mapMatrix (Mpoly.map (MvPolynomial.pderiv s))
    let δA := (MvPolynomial.eval x).mapMatrix (Apoly.map (MvPolynomial.pderiv s))
    let H := uMx.inv * δM
    ratJacobiMatrixAt P D x t s = (uMx.val * (H * Ax - Ax * H + δA) * uMx.inv) i j := by
  intro Mx uMx Ax δM δA H
  let L := FractionRing (MvPolynomial σ ℂ)
  let algL := algebraMap (MvPolynomial σ ℂ) L
  let ML : Matrix (Fin n) (Fin n) L := algL.mapMatrix Mpoly
  have hD0_ne_L : algL Mpoly.det ≠ 0 := fun h0 ↦
    hx (by rw [IsFractionRing.to_map_eq_zero_iff.mp h0, map_zero])
  have hML_det : ML.det ≠ 0 := by
    dsimp only [ML]
    rw [← RingHom.map_det]
    exact hD0_ne_L
  let uML : GL (Fin n) L := Matrix.nonsingInvUnit ML (isUnit_iff_ne_zero.mpr hML_det)
  have huML_val : uML.val = ML := rfl
  let AL : Matrix (Fin n) (Fin n) L := algL.mapMatrix Apoly
  have hML_adj : algL.mapMatrix Mpoly.adjugate = algL Mpoly.det • uML.inv :=
    mapMatrix_adjugate_of_gl algL Mpoly uML huML_val
  have hrat_eq : algL (P t) / algL (D t) = (uML.val * AL * uML.inv) i j := by
    rw [hP, hD]
    have hm := congr_fun (congr_fun (map_conj_adj_div algL Mpoly Apoly uML rfl) i) j
    change (algL.mapMatrix (Mpoly * Apoly * Mpoly.adjugate)) i j / algL Mpoly.det = _
    rw [hm, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hD0_ne_L]
  let denL : L := algL (Mpoly.det ^ 2)
  have hquot : denL * fracPderiv s (algL (P t) / algL (D t)) =
      algL (MvPolynomial.pderiv s (P t) * D t - P t * MvPolynomial.pderiv s (D t)) := by
    rw [hD, fracPderiv_div, fracPderiv_algebraMap, fracPderiv_algebraMap]
    dsimp only [denL]
    rw [map_pow, div_eq_inv_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hD0_ne_L),
      one_mul, map_sub, map_mul, map_mul]
  rw [hrat_eq] at hquot
  have hderiv := congr_fun (congr_fun (fracPderiv_conj_matrix uML AL s) i) j
  change denL * ((uML.val * AL * uML.inv).map (fracPderiv s) i j) = _ at hquot
  rw [hderiv] at hquot
  have hclear :
      denL * (uML.val *
        ((uML.inv * (uML.val).map (fracPderiv s)) * AL -
          AL * (uML.inv * (uML.val).map (fracPderiv s)) +
          AL.map (fracPderiv s)) * uML.inv) i j =
      algL ((Mpoly *
        ((Mpoly.adjugate * Mpoly.map (MvPolynomial.pderiv s)) * Apoly -
          Apoly * (Mpoly.adjugate * Mpoly.map (MvPolynomial.pderiv s)) +
          Mpoly.det • Apoly.map (MvPolynomial.pderiv s)) * Mpoly.adjugate) i j) := by
    have hML_s :
        (uML.val).map (fracPderiv s) = algL.mapMatrix (Mpoly.map (MvPolynomial.pderiv s)) := by
      ext a b'
      rw [huML_val]
      dsimp only [ML, algL, RingHom.mapMatrix_apply, Matrix.map_apply]
      exact fracPderiv_algebraMap s (Mpoly a b')
    have hAL_s : AL.map (fracPderiv s) = algL.mapMatrix (Apoly.map (MvPolynomial.pderiv s)) := by
      ext a b'
      dsimp only [AL, algL, RingHom.mapMatrix_apply, Matrix.map_apply]
      exact fracPderiv_algebraMap s (Apoly a b')
    have hm :
        denL • (uML.val *
          ((uML.inv * (uML.val).map (fracPderiv s)) * AL -
            AL * (uML.inv * (uML.val).map (fracPderiv s)) +
            AL.map (fracPderiv s)) * uML.inv) =
        algL.mapMatrix (Mpoly *
          ((Mpoly.adjugate * Mpoly.map (MvPolynomial.pderiv s)) * Apoly -
            Apoly * (Mpoly.adjugate * Mpoly.map (MvPolynomial.pderiv s)) +
            Mpoly.det • Apoly.map (MvPolynomial.pderiv s)) * Mpoly.adjugate) := by
      have hsmul_l : algL.mapMatrix (Mpoly.det • Apoly.map (MvPolynomial.pderiv s)) =
          algL Mpoly.det • AL.map (fracPderiv s) := by
        rw [hAL_s]
        ext a b'
        simp [Matrix.smul_apply, smul_eq_mul]
      simp only [map_mul, map_add, map_sub]
      rw [hsmul_l, hML_adj, hML_s, huML_val]
      dsimp only [ML, AL, denL]
      rw [map_pow, sq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.add_mul, Matrix.mul_add, smul_sub, smul_add, smul_smul, mul_assoc]
    exact congr_fun (congr_fun hm i) j
  rw [hclear] at hquot
  have heval := congrArg (MvPolynomial.eval x) (IsFractionRing.injective (MvPolynomial σ ℂ) L hquot)
  rw [map_sub, map_mul, map_mul, hD] at heval
  have huMx_val : uMx.val = Mx := rfl
  have hMx_adj : (MvPolynomial.eval x).mapMatrix Mpoly.adjugate =
      MvPolynomial.eval x Mpoly.det • uMx.inv :=
    mapMatrix_adjugate_of_gl (MvPolynomial.eval x) Mpoly uMx huMx_val
  have hm_eval :
      (MvPolynomial.eval x).mapMatrix (Mpoly *
        ((Mpoly.adjugate * Mpoly.map (MvPolynomial.pderiv s)) * Apoly -
          Apoly * (Mpoly.adjugate * Mpoly.map (MvPolynomial.pderiv s)) +
          Mpoly.det • Apoly.map (MvPolynomial.pderiv s)) * Mpoly.adjugate) =
      MvPolynomial.eval x (Mpoly.det ^ 2) • (uMx.val * (H * Ax - Ax * H + δA) * uMx.inv) := by
    have hsmul_c :
        (MvPolynomial.eval x).mapMatrix (Mpoly.det • Apoly.map (MvPolynomial.pderiv s)) =
          MvPolynomial.eval x Mpoly.det • δA := by
      ext a b'
      simp [δA, Matrix.smul_apply, smul_eq_mul]
    simp only [map_mul, map_add, map_sub]
    rw [hsmul_c, hMx_adj, map_pow, sq, huMx_val]
    dsimp only [Mx, Ax, δM, δA, H]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, smul_sub, smul_add, smul_smul, mul_assoc]
  have hm_ij :
      (MvPolynomial.eval x) ((Mpoly *
        ((Mpoly.adjugate * Mpoly.map (MvPolynomial.pderiv s)) * Apoly -
          Apoly * (Mpoly.adjugate * Mpoly.map (MvPolynomial.pderiv s)) +
          Mpoly.det • Apoly.map (MvPolynomial.pderiv s)) * Mpoly.adjugate) i j) =
      (MvPolynomial.eval x Mpoly.det) ^ 2 *
        (uMx.val * (H * Ax - Ax * H + δA) * uMx.inv) i j := by
    have h := congr_fun (congr_fun hm_eval i) j
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, sq] using h
  have hrat_val : (MvPolynomial.eval x Mpoly.det) ^ 2 * ratJacobiMatrixAt P D x t s =
      (MvPolynomial.eval x Mpoly.det) ^ 2 *
        (uMx.val * (H * Ax - Ax * H + δA) * uMx.inv) i j := by
    rw [ratJacobiMatrixAt_apply, hD, mul_div_cancel₀ _ (pow_ne_zero 2 hx), ← heval, hm_ij]
  exact mul_left_cancel₀ (pow_ne_zero 2 hx) hrat_val

end MatrixFracPderiv

/-! ### Jacobian minor lower bound on topological Krull dimension -/

section RationalJacobianLowerBound

private noncomputable def clearDenomPoly {σ τ : Type*} (P : τ → MvPolynomial σ ℂ)
    (Q : MvPolynomial σ ℂ) (q : MvPolynomial τ ℂ) : MvPolynomial σ ℂ :=
  ∑ m ∈ q.support, MvPolynomial.C (q.coeff m) *
    (∏ i ∈ m.support, P i ^ m i) * Q ^ (q.totalDegree - m.sum fun _ e ↦ e)

private lemma map_clearDenomPoly {σ τ R : Type*} [Field R] (P : τ → MvPolynomial σ ℂ)
    (Q : MvPolynomial σ ℂ) (q : MvPolynomial τ ℂ) (f : MvPolynomial σ ℂ →+* R) (hfQ : f Q ≠ 0) :
    f (clearDenomPoly P Q q) =
      MvPolynomial.eval₂ (f.comp MvPolynomial.C) (fun j ↦ f (P j) / f Q) q *
        f Q ^ q.totalDegree := by
  classical
  dsimp only [clearDenomPoly]
  rw [MvPolynomial.eval₂_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : (m.sum fun _ e ↦ e) ≤ q.totalDegree :=
    Finset.le_sup (f := fun s : τ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
  have hprod : (∏ i ∈ m.support, (f (P i) / f Q) ^ m i) =
      (∏ i ∈ m.support, f (P i) ^ m i) / f Q ^ (m.sum fun _ e ↦ e) := by
    simp only [Finsupp.sum, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [map_mul, map_pow, map_prod, RingHom.comp_apply]
  rw [hprod]
  calc f (MvPolynomial.C (q.coeff m)) *
        (∏ i ∈ m.support, f (P i) ^ m i) * f Q ^ (q.totalDegree - m.sum fun _ e ↦ e)
      = f (MvPolynomial.C (q.coeff m)) *
          ((∏ i ∈ m.support, f (P i) ^ m i) / f Q ^ (m.sum fun _ e ↦ e)) *
          (f Q ^ (m.sum fun _ e ↦ e) * f Q ^ (q.totalDegree - m.sum fun _ e ↦ e)) := by
        field_simp [hfQ]
    _ = f (MvPolynomial.C (q.coeff m)) *
          ((∏ i ∈ m.support, f (P i) ^ m i) / f Q ^ (m.sum fun _ e ↦ e)) *
          f Q ^ q.totalDegree := by
        rw [← pow_add, Nat.add_sub_of_le hdeg]

/-- If a rational map `x ↦ (P j(x) / Q(x))_{j ∈ τ}` is defined on a subset `U ⊆ σ → ℂ` with
`v ∈ U` and `Q ≠ 0` on `U`, then the kernel of evaluation at `(P j / Q)` in
`FractionRing (MvPolynomial σ ℂ)` is contained in `MvPolynomial.vanishingIdeal ℂ` of the rational
image of `U`. -/
theorem ker_aeval_rat_le_vanishingIdeal
    {σ τ : Type*} (P : τ → MvPolynomial σ ℂ) (Q : MvPolynomial σ ℂ)
    {U : Set (σ → ℂ)} {v : σ → ℂ} (hvU : v ∈ U) (hQ_ne : ∀ x ∈ U, MvPolynomial.eval x Q ≠ 0) :
    RingHom.ker (MvPolynomial.aeval fun j ↦
      algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (P j) /
        algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) Q) ≤
      MvPolynomial.vanishingIdeal ℂ
        ((fun x j ↦ MvPolynomial.eval x (P j) / MvPolynomial.eval x Q) '' U) := by
  let K := FractionRing (MvPolynomial σ ℂ)
  let algK := algebraMap (MvPolynomial σ ℂ) K
  have halgQ : algK Q ≠ 0 := fun h0 ↦
    hQ_ne v hvU (by rw [IsFractionRing.to_map_eq_zero_iff.mp h0, map_zero])
  intro q hq
  have hqClear0 : clearDenomPoly P Q q = 0 := by
    apply IsFractionRing.injective (MvPolynomial σ ℂ) K
    rw [map_zero, map_clearDenomPoly P Q q algK halgQ]
    have hφ0 : MvPolynomial.eval₂ (algK.comp MvPolynomial.C)
        (fun j ↦ algK (P j) / algK Q) q = 0 := hq
    rw [hφ0, zero_mul]
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro _ ⟨x, hxU, rfl⟩
  have h0 := congrArg (MvPolynomial.eval x) hqClear0
  rw [map_zero, map_clearDenomPoly P Q q (MvPolynomial.eval x) (hQ_ne x hxU)] at h0
  rw [MvPolynomial.aeval_def,
    show algebraMap ℂ ℂ = (MvPolynomial.eval x).comp MvPolynomial.C from
      RingHom.ext fun c ↦ (MvPolynomial.eval_C c).symm]
  exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ (hQ_ne x hxU))

private lemma vanishingIdeal_image_rat_le_ker_aeval
    {σ τ : Type*} (P : τ → MvPolynomial σ ℂ) (Q : MvPolynomial σ ℂ)
    {U : Set (σ → ℂ)} (hU_open : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U)
    {v : σ → ℂ} (hvU : v ∈ U) (hQ_ne : ∀ x ∈ U, MvPolynomial.eval x Q ≠ 0) :
    MvPolynomial.vanishingIdeal ℂ
        ((fun x j ↦ MvPolynomial.eval x (P j) / MvPolynomial.eval x Q) '' U) ≤
      RingHom.ker (MvPolynomial.aeval fun j ↦
        algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (P j) /
          algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) Q) := by
  let _ : TopologicalSpace (σ → ℂ) := affineZariskiTopology ℂ σ
  have : PreirreducibleSpace (σ → ℂ) := ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
  let K := FractionRing (MvPolynomial σ ℂ)
  let algK := algebraMap (MvPolynomial σ ℂ) K
  have halgQ : algK Q ≠ 0 := fun h0 ↦
    hQ_ne v hvU (by rw [IsFractionRing.to_map_eq_zero_iff.mp h0, map_zero])
  intro q hq
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hq
  have hU_van : MvPolynomial.vanishingIdeal ℂ U = ⊥ :=
    dense_affineZariski_iff_vanishingIdeal_eq_bot.mp (hU_open.dense ⟨v, hvU⟩)
  have hclear_mem : clearDenomPoly P Q q ∈ MvPolynomial.vanishingIdeal ℂ U := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hxU
    rw [MvPolynomial.aeval_eq_eval,
      map_clearDenomPoly P Q q (MvPolynomial.eval x) (hQ_ne x hxU)]
    have hqx :
        MvPolynomial.aeval (fun j ↦ MvPolynomial.eval x (P j) / MvPolynomial.eval x Q) q = 0 :=
      hq _ ⟨x, hxU, rfl⟩
    rw [MvPolynomial.aeval_def,
      show algebraMap ℂ ℂ = (MvPolynomial.eval x).comp MvPolynomial.C from
        RingHom.ext fun c ↦ (MvPolynomial.eval_C c).symm] at hqx
    rw [hqx, zero_mul]
  rw [hU_van, Ideal.mem_bot] at hclear_mem
  have h0 := congrArg algK hclear_mem
  rw [map_zero, map_clearDenomPoly P Q q algK halgQ] at h0
  exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ halgQ)

/-- Over `ℂ`, if the rational parametrization `x ↦ (P j(x) / Q(x))_{j ∈ τ}` has an invertible
`σ × σ` Jacobian minor at a point `v` where `Q(v) ≠ 0`, then the corresponding `σ`-indexed
rational functions `P (rIdx i) / Q` in `FractionRing (MvPolynomial σ ℂ)` are algebraically
independent over `ℂ`. -/
theorem algebraicIndependent_rat_of_jacobi_det_ne_zero
    {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (P : τ → MvPolynomial σ ℂ) (Q : MvPolynomial σ ℂ)
    {v : σ → ℂ} (hvQ : MvPolynomial.eval v Q ≠ 0) (rIdx : σ ↪ τ)
    (hdet : ((ratJacobiMatrixAt P (fun _ ↦ Q) v).submatrix rIdx (Equiv.refl σ)).det ≠ 0) :
    AlgebraicIndependent ℂ (fun i : σ ↦
      algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (P (rIdx i)) /
        algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) Q) := by
  classical
  let K := FractionRing (MvPolynomial σ ℂ)
  let algK := algebraMap (MvPolynomial σ ℂ) K
  let g : σ → K := fun i ↦ algK (P (rIdx i)) / algK Q
  have halgQ : algK Q ≠ 0 := fun h0 ↦
    hvQ (by rw [IsFractionRing.to_map_eq_zero_iff.mp h0, map_zero])
  by_contra hnot
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  let Pdeg (d : ℕ) : Prop := ∃ R : MvPolynomial σ ℂ,
    R ≠ 0 ∧ MvPolynomial.aeval g R = 0 ∧ R.totalDegree = d
  have hex : ∃ d, Pdeg d :=
    let ⟨R, hR0, hRne⟩ := hnot
    ⟨R.totalDegree, R, hRne, hR0, rfl⟩
  obtain ⟨R, hRne, hR0, hRdeg⟩ := Nat.find_spec hex
  have hd_pos : 0 < Nat.find hex := by
    by_contra hd0
    push Not at hd0
    rw [Nat.le_zero, ← hRdeg, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
    have hc0 : R.coeff 0 ≠ 0 := fun hc ↦ hRne (by rw [hd0, hc, map_zero])
    rw [hd0, MvPolynomial.aeval_C] at hR0
    exact hc0 ((algebraMap ℂ K).injective (hR0.trans (map_zero _).symm))
  obtain ⟨m, hmR, hm_pos⟩ : ∃ m ∈ R.support, 0 < m.sum fun _ e ↦ e := by
    rw [← hRdeg, MvPolynomial.totalDegree] at hd_pos
    exact Finset.lt_sup_iff.mp hd_pos
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, 0 < m i₀ := by
    by_contra hall
    push Not at hall
    have h0 : (m.sum fun _ e ↦ e) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hall i)
    omega
  let w : σ → K := fun i ↦ MvPolynomial.aeval g (MvPolynomial.pderiv i R)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hp0 : MvPolynomial.pderiv i₀ R ≠ 0 := by
      intro hp
      have hc := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff (m - Finsupp.single i₀ 1)) hp
      rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi₀),
        Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hi₀, Nat.cast_one,
        sub_add_cancel, AddMonoidAlgebra.coeff_zero] at hc
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmR) (Nat.cast_ne_zero.mpr hi₀.ne') hc
    have hlt : (MvPolynomial.pderiv i₀ R).totalDegree < Nat.find hex := by
      rw [MvPolynomial.totalDegree]
      refine (Finset.sup_lt_iff hd_pos).mpr fun s hs ↦ ?_
      have hsc : R.coeff (s + Finsupp.single i₀ 1) * ((s i₀ : ℂ) + 1) ≠ 0 := by
        rw [← MvPolynomial.coeff_pderiv]
        exact MvPolynomial.mem_support_iff.mp hs
      have hs'R : s + Finsupp.single i₀ 1 ∈ R.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hsc)
      have hsum_eq :
          ((s + Finsupp.single i₀ 1).sum fun _ e ↦ e) = (s.sum fun _ e ↦ e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
      have hlt_s : (s.sum fun _ e ↦ e) < (s + Finsupp.single i₀ 1).sum fun _ e ↦ e := by
        omega
      rw [← hRdeg, MvPolynomial.totalDegree]
      exact hlt_s.trans_le (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hs'R)
    exact Nat.find_min hex hlt ⟨MvPolynomial.pderiv i₀ R, hp0, congrFun hw0 i₀, rfl⟩
  let Jpoly : Matrix σ σ (MvPolynomial σ ℂ) :=
    Matrix.of fun i k ↦
      MvPolynomial.pderiv k (P (rIdx i)) * Q - P (rIdx i) * MvPolynomial.pderiv k Q
  have hmul : (algK.mapMatrix Jpoly)ᵀ *ᵥ w = 0 := by
    ext k
    have hk0 := congrArg (fracPderiv k) hR0
    rw [fracPderiv_aeval, fracPderiv_zero] at hk0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Pi.zero_apply]
    have hterm (i : σ) : algK (Jpoly i k) * w i = w i * fracPderiv k (g i) * algK Q ^ 2 := by
      dsimp only [Jpoly, Matrix.of_apply, g]
      rw [fracPderiv_div, fracPderiv_algebraMap, fracPderiv_algebraMap, map_sub, map_mul, map_mul]
      field_simp [halgQ]
      dsimp only [algK, K]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [hk0, zero_mul]
  have hJpoly_det : Jpoly.det = 0 := by
    by_contra hd
    have hadj : (algK.mapMatrix Jpoly)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, ← RingHom.map_det]
      exact fun h0 ↦ hd (IsFractionRing.injective (MvPolynomial σ ℂ) K (h0.trans (map_zero _).symm))
    have hw0 := congrArg (((algK.mapMatrix Jpoly)ᵀ)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hadj),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hw0
    exact hw_ne hw0
  have hJv_det : ((MvPolynomial.eval v).mapMatrix Jpoly).det = 0 := by
    rw [← RingHom.map_det, hJpoly_det, map_zero]
  let Jsub := (ratJacobiMatrixAt P (fun _ ↦ Q) v).submatrix rIdx (Equiv.refl σ)
  have hJv_eq : (MvPolynomial.eval v).mapMatrix Jpoly = (MvPolynomial.eval v Q ^ 2) • Jsub := by
    ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Jpoly, Matrix.of_apply,
      Matrix.smul_apply, Jsub, Matrix.submatrix_apply, Equiv.refl_apply, ratJacobiMatrixAt_apply,
      smul_eq_mul, map_sub, map_mul]
    field_simp [hvQ]
  rw [hJv_eq, Matrix.det_smul] at hJv_det
  exact hdet ((mul_eq_zero.mp hJv_det).resolve_left (pow_ne_zero _ (pow_ne_zero 2 hvQ)))

/-- Over `ℂ`, if a rational map `x ↦ (P j(x) / Q(x))_{j ∈ τ}` defined on a Zariski-open subset
`U ⊆ σ → ℂ` with `v ∈ U` and `Q(x) ≠ 0` on `U` lands in a Zariski-closed set `Z ⊆ τ → ℂ` and has
an invertible `σ × σ` Jacobian minor at `v`, then `Fintype.card σ ≤ topologicalKrullDim Z`. -/
theorem le_topologicalKrullDim_of_rat_param_det_ne_zero
    {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Finite τ]
    (P : τ → MvPolynomial σ ℂ) (Q : MvPolynomial σ ℂ)
    {U : Set (σ → ℂ)} (hU_open : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U)
    {v : σ → ℂ} (hvU : v ∈ U) (hQ_ne : ∀ x ∈ U, MvPolynomial.eval x Q ≠ 0)
    {Z : Set (τ → ℂ)} (hZ_closed : @IsClosed (τ → ℂ) (affineZariskiTopology ℂ τ) Z)
    (hsub : ∀ x ∈ U, (fun j ↦ MvPolynomial.eval x (P j) / MvPolynomial.eval x Q) ∈ Z)
    (rIdx : σ ↪ τ)
    (hdet : ((ratJacobiMatrixAt P (fun _ ↦ Q) v).submatrix rIdx (Equiv.refl σ)).det ≠ 0) :
    (Fintype.card σ : WithBot ℕ∞) ≤
      @topologicalKrullDim {y // y ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ τ)) := by
  let _ : TopologicalSpace (τ → ℂ) := affineZariskiTopology ℂ τ
  let K := FractionRing (MvPolynomial σ ℂ)
  let g : τ → K := fun j ↦
    algebraMap (MvPolynomial σ ℂ) K (P j) / algebraMap (MvPolynomial σ ℂ) K Q
  let φ : MvPolynomial τ ℂ →ₐ[ℂ] K := MvPolynomial.aeval g
  let I : Ideal (MvPolynomial τ ℂ) := RingHom.ker φ
  have hI_prime : I.IsPrime := RingHom.ker_isPrime φ
  have hI_eq :
      I = MvPolynomial.vanishingIdeal ℂ
        ((fun x j ↦ MvPolynomial.eval x (P j) / MvPolynomial.eval x Q) '' U) :=
    le_antisymm (ker_aeval_rat_le_vanishingIdeal P Q hvU hQ_ne)
      (vanishingIdeal_image_rat_le_ker_aeval P Q hU_open hvU hQ_ne)
  have hind := algebraicIndependent_rat_of_jacobi_det_ne_zero P Q (hQ_ne v hvU) rIdx hdet
  let A := MvPolynomial τ ℂ ⧸ I
  let _ : IsDomain A := Ideal.Quotient.isDomain I
  let _ : Algebra.FiniteType ℂ A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective
  let ψ : A →ₐ[ℂ] K := Ideal.Quotient.liftₐ I φ fun _ h ↦ h
  have hcomp : (ψ ∘ fun i : σ ↦ Ideal.Quotient.mk I (MvPolynomial.X (rIdx i))) =
      fun i : σ ↦
        algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (P (rIdx i)) /
          algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) Q := by
    ext i
    change φ (MvPolynomial.X (rIdx i)) = _
    simp only [φ, g, MvPolynomial.aeval_X]
    rfl
  have hindA :
      AlgebraicIndependent ℂ (fun i : σ ↦ Ideal.Quotient.mk I (MvPolynomial.X (rIdx i))) :=
    AlgebraicIndependent.of_comp ψ (hcomp.symm ▸ hind)
  have htrdeg :
      Cardinal.lift (Algebra.trdeg ℂ (MvPolynomial σ ℂ)) ≤
        Cardinal.lift (Algebra.trdeg ℂ A) :=
    lift_trdeg_le_of_injective
      (MvPolynomial.aeval fun i : σ ↦ Ideal.Quotient.mk I (MvPolynomial.X (rIdx i))) hindA
  have htrdeg_fin :
      Cardinal.lift (Algebra.trdeg ℂ A) < Cardinal.aleph0 := by
    rw [Cardinal.lift_lt_aleph0]
    exact trdeg_lt_aleph0_of_finiteType (R := ℂ) (S := A)
  have htr_le : Fintype.card σ ≤ (Algebra.trdeg ℂ A).toNat := by
    have h := Cardinal.toNat_le_toNat htrdeg htrdeg_fin
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype] at h
    simpa [Cardinal.toNat_lift] using h
  have hring_le : (Fintype.card σ : WithBot ℕ∞) ≤ ringKrullDim A := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg ℂ A]
    exact_mod_cast htr_le
  have hzero_sub (p : (PrimeSpectrum A)ᵒᵈ) :
      MvPolynomial.zeroLocus ℂ
        (Ideal.comap (Ideal.Quotient.mk I) (OrderDual.ofDual p).asIdeal) ⊆ Z := by
    have hle : I ≤ Ideal.comap (Ideal.Quotient.mk I) (OrderDual.ofDual p).asIdeal := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Submodule.zero_mem _
    have h1 :
        MvPolynomial.zeroLocus ℂ
          (Ideal.comap (Ideal.Quotient.mk I) (OrderDual.ofDual p).asIdeal) ⊆
        MvPolynomial.zeroLocus ℂ I :=
      MvPolynomial.zeroLocus_anti_mono hle
    have h2 :
        MvPolynomial.zeroLocus ℂ I =
          MvPolynomial.zariskiClosure ℂ
            ((fun x j ↦ MvPolynomial.eval x (P j) / MvPolynomial.eval x Q) '' U) := by
      rw [hI_eq, ← MvPolynomial.zariskiClosure_apply]
    rw [h2] at h1
    have hsub_cl : MvPolynomial.zariskiClosure ℂ
        ((fun x j ↦ MvPolynomial.eval x (P j) / MvPolynomial.eval x Q) '' U) ⊆ Z := by
      rw [← isClosed_affineZariski_iff_zariskiClosure.mp hZ_closed]
      exact (MvPolynomial.zariskiClosure ℂ).monotone (Set.image_subset_iff.mpr hsub)
    exact h1.trans hsub_cl
  let toIrr (p : (PrimeSpectrum A)ᵒᵈ) : IrreducibleCloseds {y // y ∈ Z} :=
    let P := Ideal.comap (Ideal.Quotient.mk I) (OrderDual.ofDual p).asIdeal
    let _ : P.IsPrime := Ideal.IsPrime.comap _
    ⟨Subtype.val ⁻¹' MvPolynomial.zeroLocus ℂ P,
      by
        have hS_irr : IsIrreducible (MvPolynomial.zeroLocus ℂ P) :=
          isIrreducible_affineZariski_of_zeroLocus_isPrime inferInstance
            (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P)
        refine ⟨?_, ?_⟩
        · obtain ⟨y, hy⟩ := hS_irr.nonempty
          exact ⟨⟨y, hzero_sub p hy⟩, hy⟩
        · intro W₁ W₂ hW₁ hW₂ h1 h2
          obtain ⟨W₁', hW₁', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hW₁
          obtain ⟨W₂', hW₂', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hW₂
          obtain ⟨x₁, hx₁, hxW₁⟩ := h1
          obtain ⟨x₂, hx₂, hxW₂⟩ := h2
          obtain ⟨z, hzS, hz1, hz2⟩ := hS_irr.isPreirreducible W₁' W₂' hW₁' hW₂'
            ⟨x₁.1, hx₁, hxW₁⟩ ⟨x₂.1, hx₂, hxW₂⟩
          exact ⟨⟨z, hzero_sub p hzS⟩, hzS, hz1, hz2⟩,
      IsClosed.preimage continuous_subtype_val (isClosed_affineZariski_zeroLocus P)⟩
  have hmono : StrictMono toIrr := by
    intro p₁ p₂ hp
    refine lt_of_le_of_ne (fun y hy ↦ MvPolynomial.zeroLocus_anti_mono (K := ℂ)
      (Ideal.comap_mono (le_of_lt hp)) hy) fun heq ↦ ?_
    have hset :=
      congrArg (fun s : IrreducibleCloseds {y // y ∈ Z} ↦ Subtype.val '' (s : Set {y // y ∈ Z}))
        heq
    change
      Subtype.val ''
        (Subtype.val ⁻¹' MvPolynomial.zeroLocus ℂ
          (Ideal.comap (Ideal.Quotient.mk I) (OrderDual.ofDual p₁).asIdeal)) =
      Subtype.val ''
        (Subtype.val ⁻¹' MvPolynomial.zeroLocus ℂ
          (Ideal.comap (Ideal.Quotient.mk I) (OrderDual.ofDual p₂).asIdeal)) at hset
    rw [Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hzero_sub p₁),
      Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hzero_sub p₂)] at hset
    let _ : (Ideal.comap (Ideal.Quotient.mk I) (OrderDual.ofDual p₁).asIdeal).IsPrime :=
      Ideal.IsPrime.comap _
    let _ : (Ideal.comap (Ideal.Quotient.mk I) (OrderDual.ofDual p₂).asIdeal).IsPrime :=
      Ideal.IsPrime.comap _
    have hvan := congrArg (MvPolynomial.vanishingIdeal ℂ) hset
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _,
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _] at hvan
    exact hp.ne (OrderDual.ofDual.injective (PrimeSpectrum.ext
      (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective hvan)))
  rw [ringKrullDim, ← Order.krullDim_orderDual] at hring_le
  exact hring_le.trans (Order.krullDim_le_of_strictMono toIrr hmono)

end RationalJacobianLowerBound

end Papers.arxiv_2610_33425
