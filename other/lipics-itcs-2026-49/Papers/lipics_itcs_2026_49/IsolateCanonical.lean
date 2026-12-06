module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anakin Dey and Zeyu Guo, "Debordering Closure
   Results in Determinantal and Pfaffian Ideals", lipics-itcs-2026-49, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.49. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.lipics_itcs_2026_49.IsolateLowestDeg
public import Papers.lipics_itcs_2026_49.OracleCircuit
public import Papers.lipics_itcs_2026_49.Unitriangular
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_49.Isolation

/-!
# Isolation of a Canonical Bideterminant and Depth-3 Oracle Circuits

This file formalizes Lemma 41 and Theorem 42 of Section 3.1:
* `lemma_41_isolation_poly`: transporting `(Λ, Ξ)` via `unitriangularAlgEquiv` to generic
  unitriangular matrices `(U, V)` (having degree `≤ 1` per entry) and applying Klivans–Spielman
  monomial isolation (`exists_monomialSubst_unique_min`) produces a univariate `w`-substitution of
  degree `O(d^3 (n^3 + m^3))` whose `w^i`-coefficient equals `c • (K_σ | K_σ)(X)` (`c ≠ 0`).
* `theorem_42_isolate_canonical_bideterminant`: evaluating at `|F| ≥ d_w + 1` points and applying
  Lagrange interpolation yields a `depth3AffineOracleCircuit` of size `O(n^2 m^2 d^3 (n^3 + m^3))`
  and non-input size `O(n m d^3 (n^3 + m^3))` computing `(K_σ | K_σ)(X)`.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial Matrix Polynomial

/-! ### Degree bound and multivariate degree helper -/

/-- Explicit polynomial upper bound majorizing the `w`-degree `d_w` in Lemma 41 and Theorem 42. -/
@[expose] def isoWdegBound (n m d : ℕ) : ℕ :=
  let ℓ := n * n + m * m + (n + m)
  let M := 4 * d * ℓ
  let zv := 4 * d * M + 1
  d * (n + m) * zv + 4 * d * M

theorem isoWdegBound_add_one_le (n m d : ℕ) :
    isoWdegBound n m d + 1 ≤ 100 * (d + 1) ^ 3 * ((n + 1) ^ 3 + (m + 1) ^ 3) := by
  dsimp only [isoWdegBound]
  set S : ℕ := (n + 1) ^ 3 + (m + 1) ^ 3
  have h1 : n * n + m * m + (n + m) ≤ 2 * (n ^ 2 + m ^ 2 + 1) := by
    zify
    nlinarith [sq_nonneg ((n : ℤ) - 1), sq_nonneg ((m : ℤ) - 1)]
  have h2 : (n + m) * (n ^ 2 + m ^ 2 + 1) ≤ 2 * S := by
    dsimp only [S]
    zify
    nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (n : ℤ) + m) (sq_nonneg ((n : ℤ) - m))]
  have h3 : n ^ 2 + m ^ 2 + 1 ≤ S := by
    dsimp only [S]
    zify
    nlinarith [mul_nonneg (sq_nonneg (n : ℤ)) (Int.natCast_nonneg n),
      mul_nonneg (sq_nonneg (m : ℤ)) (Int.natCast_nonneg m)]
  have hℓS : (n + m) * (n * n + m * m + (n + m)) ≤ 4 * S := by
    calc (n + m) * (n * n + m * m + (n + m))
        ≤ (n + m) * (2 * (n ^ 2 + m ^ 2 + 1)) := Nat.mul_le_mul_left _ h1
      _ = 2 * ((n + m) * (n ^ 2 + m ^ 2 + 1)) := by ring
      _ ≤ 2 * (2 * S) := Nat.mul_le_mul_left 2 h2
      _ = 4 * S := by ring
  have hℓS' : n * n + m * m + (n + m) ≤ 2 * S := h1.trans (Nat.mul_le_mul_left 2 h3)
  have hnmS : n + m ≤ 2 * S := by
    have hle : n + m ≤ 2 * (n ^ 2 + m ^ 2 + 1) := by
      zify; nlinarith [sq_nonneg ((n : ℤ) - 1), sq_nonneg ((m : ℤ) - 1)]
    exact hle.trans (Nat.mul_le_mul_left 2 h3)
  have h1S : 1 ≤ S := by dsimp [S]; omega
  have hd1 : d ≤ d + 1 := Nat.le_succ d
  have hd2 : d ^ 2 ≤ (d + 1) ^ 3 := by
    calc d ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left hd1 2
      _ = (d + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (d + 1) ^ 2 * (d + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos d)
      _ = (d + 1) ^ 3 := by ring
  have hd3 : d ^ 3 ≤ (d + 1) ^ 3 := Nat.pow_le_pow_left hd1 3
  have h1_d3 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow 3 (d + 1) (Nat.succ_pos d)
  have hlin_d3 : d + 1 ≤ (d + 1) ^ 3 := by
    calc d + 1 = (d + 1) * 1 := (mul_one _).symm
      _ ≤ (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 _ (Nat.succ_pos d))
      _ = (d + 1) ^ 3 := by ring
  calc d * (n + m) * (4 * d * (4 * d * (n * n + m * m + (n + m))) + 1) +
        4 * d * (4 * d * (n * n + m * m + (n + m))) + 1
      = 16 * d ^ 3 * ((n + m) * (n * n + m * m + (n + m))) + d * (n + m) +
          16 * d ^ 2 * (n * n + m * m + (n + m)) + 1 := by ring
    _ ≤ 16 * (d + 1) ^ 3 * (4 * S) + (d + 1) * (2 * S) + 16 * (d + 1) ^ 3 * (2 * S) + S := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) h1S
        · exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 hd3) hℓS
        · exact Nat.mul_le_mul hd1 hnmS
        · exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 hd2) hℓS'
    _ = (96 * (d + 1) ^ 3 + 2 * (d + 1) + 1) * S := by ring
    _ ≤ (96 * (d + 1) ^ 3 + 2 * (d + 1) ^ 3 + (d + 1) ^ 3) * S := by
        refine Nat.mul_le_mul_right S (add_le_add (add_le_add le_rfl ?_) h1_d3)
        exact Nat.mul_le_mul_left 2 hlin_d3
    _ ≤ 100 * (d + 1) ^ 3 * S := by nlinarith

private lemma mvPolynomial_totalDegree_aeval_le {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {σ τ : Type*} (φ : σ → MvPolynomial τ A) {k : ℕ}
    (hk : ∀ s, (φ s).totalDegree ≤ k) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval (R := R) φ p).totalDegree ≤ p.totalDegree * k := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he ↦ ?_)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
    IsScalarTower.algebraMap_apply R A (MvPolynomial τ A), MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hc : (MvPolynomial.C (algebraMap R A (p.coeff e)) : MvPolynomial τ A).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [hc, zero_add, Finsupp.prod, map_prod]
  simp only [map_pow, MvPolynomial.aeval_X]
  have hprod_le : ∀ t : Finset σ,
      (∏ s ∈ t, φ s ^ e s).totalDegree ≤ ∑ s ∈ t, (φ s ^ e s).totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert s t hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl ih)
  refine (hprod_le e.support).trans ?_
  have hdeg_e : e.sum (fun _ c ↦ c) ≤ p.totalDegree := MvPolynomial.le_totalDegree he
  calc ∑ s ∈ e.support, (φ s ^ e s).totalDegree
      ≤ ∑ s ∈ e.support, e s * k := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        calc (φ s ^ e s).totalDegree ≤ e s * (φ s).totalDegree := MvPolynomial.totalDegree_pow _ _
          _ ≤ e s * k := Nat.mul_le_mul_left _ (hk s)
    _ = e.sum (fun _ c ↦ c) * k := by
        rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * k := Nat.mul_le_mul_right k hdeg_e

/-! ### Transport to generic upper unitriangular matrices and Lemma 41 -/

/-- Lift `unitriangularAlgEquiv` on `(Λ, Ξ)` to an `A`-algebra equivalence of
`MvPolynomial (VarQuad n m) A`, fixing `(Y, Z)`. -/
noncomputable def quadUnitriangularEquiv (A : Type*) [CommRing A] (n m : ℕ) :
    MvPolynomial (VarQuad n m) A ≃ₐ[A] MvPolynomial (VarQuad n m) A :=
  let liftL : MvPolynomial (Fin n × Fin n) A →ₐ[A] MvPolynomial (VarQuad n m) A :=
    MvPolynomial.rename (Sum.inl ∘ Sum.inl)
  let liftR : MvPolynomial (Fin m × Fin m) A →ₐ[A] MvPolynomial (VarQuad n m) A :=
    MvPolynomial.rename (Sum.inl ∘ Sum.inr)
  let φL := unitriangularAlgEquiv A n
  let φR := unitriangularAlgEquiv A m
  let fwdFn : VarQuad n m → MvPolynomial (VarQuad n m) A :=
    Sum.elim
      (Sum.elim (fun p ↦ liftL (φL (MvPolynomial.X p)))
        (fun q ↦ liftR (φR (MvPolynomial.X q))))
      (fun yz ↦ MvPolynomial.X (Sum.inr yz))
  let bwdFn : VarQuad n m → MvPolynomial (VarQuad n m) A :=
    Sum.elim
      (Sum.elim (fun p ↦ liftL (φL.symm (MvPolynomial.X p)))
        (fun q ↦ liftR (φR.symm (MvPolynomial.X q))))
      (fun yz ↦ MvPolynomial.X (Sum.inr yz))
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fwdFn) (MvPolynomial.aeval bwdFn)
    (by
      have hcompL : (MvPolynomial.aeval fwdFn).comp liftL = liftL.comp φL.toAlgHom := by
        apply MvPolynomial.algHom_ext
        intro p
        simp [liftL, fwdFn]
      have hcompR : (MvPolynomial.aeval fwdFn).comp liftR = liftR.comp φR.toAlgHom := by
        apply MvPolynomial.algHom_ext
        intro q
        simp [liftR, fwdFn]
      apply MvPolynomial.algHom_ext
      rintro ((p | q) | yz)
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, bwdFn,
          Sum.elim_inl]
        have hp := AlgHom.congr_fun hcompL (φL.symm (MvPolynomial.X p))
        change (MvPolynomial.aeval fwdFn) (liftL (φL.symm (MvPolynomial.X p))) =
          liftL (φL (φL.symm (MvPolynomial.X p))) at hp
        rw [AlgEquiv.apply_symm_apply] at hp
        simpa [liftL] using hp
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, bwdFn,
          Sum.elim_inl, Sum.elim_inr]
        have hq := AlgHom.congr_fun hcompR (φR.symm (MvPolynomial.X q))
        change (MvPolynomial.aeval fwdFn) (liftR (φR.symm (MvPolynomial.X q))) =
          liftR (φR (φR.symm (MvPolynomial.X q))) at hq
        rw [AlgEquiv.apply_symm_apply] at hq
        simpa [liftR] using hq
      · simp [bwdFn, fwdFn])
    (by
      have hcompL : (MvPolynomial.aeval bwdFn).comp liftL = liftL.comp φL.symm.toAlgHom := by
        apply MvPolynomial.algHom_ext
        intro p
        simp [liftL, bwdFn]
      have hcompR : (MvPolynomial.aeval bwdFn).comp liftR = liftR.comp φR.symm.toAlgHom := by
        apply MvPolynomial.algHom_ext
        intro q
        simp [liftR, bwdFn]
      apply MvPolynomial.algHom_ext
      rintro ((p | q) | yz)
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, fwdFn,
          Sum.elim_inl]
        have hp := AlgHom.congr_fun hcompL (φL (MvPolynomial.X p))
        change (MvPolynomial.aeval bwdFn) (liftL (φL (MvPolynomial.X p))) =
          liftL (φL.symm (φL (MvPolynomial.X p))) at hp
        rw [AlgEquiv.symm_apply_apply] at hp
        simpa [liftL] using hp
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, fwdFn,
          Sum.elim_inl, Sum.elim_inr]
        have hq := AlgHom.congr_fun hcompR (φR (MvPolynomial.X q))
        change (MvPolynomial.aeval bwdFn) (liftR (φR (MvPolynomial.X q))) =
          liftR (φR.symm (φR (MvPolynomial.X q))) at hq
        rw [AlgEquiv.symm_apply_apply] at hq
        simpa [liftR] using hq
      · simp [bwdFn, fwdFn])

@[simp] theorem quadUnitriangularEquiv_symm_inr (A : Type*) [CommRing A] (n m : ℕ)
    (yz : Fin n ⊕ Fin m) :
    (quadUnitriangularEquiv A n m).symm (MvPolynomial.X (Sum.inr yz)) =
      MvPolynomial.X (Sum.inr yz) := by
  simp [quadUnitriangularEquiv]

private lemma quadUnitriangularEquiv_symm_inl_inl (A : Type*) [CommRing A] (n m : ℕ)
    (p : Fin n × Fin n) :
    (quadUnitriangularEquiv A n m).symm (MvPolynomial.X (Sum.inl (Sum.inl p))) =
      MvPolynomial.rename (Sum.inl ∘ Sum.inl)
        (if p.1 < p.2 then elemCoords n (unitriangularMatrix n MvPolynomial.X) p
         else MvPolynomial.X p) := by
  simp [quadUnitriangularEquiv, unitriangularAlgEquiv_symm_X]

private lemma quadUnitriangularEquiv_symm_inl_inr (A : Type*) [CommRing A] (n m : ℕ)
    (q : Fin m × Fin m) :
    (quadUnitriangularEquiv A n m).symm (MvPolynomial.X (Sum.inl (Sum.inr q))) =
      MvPolynomial.rename (Sum.inl ∘ Sum.inr)
        (if q.1 < q.2 then elemCoords m (unitriangularMatrix m MvPolynomial.X) q
         else MvPolynomial.X q) := by
  simp [quadUnitriangularEquiv, unitriangularAlgEquiv_symm_X]

private lemma quadUnitriangularEquiv_symm_inl_support_inr_zero (A : Type*) [CommRing A] (n m : ℕ)
    (v : VarLX n m) (ν : VarQuad n m →₀ ℕ)
    (hν : ν ∈ ((quadUnitriangularEquiv A n m).symm (MvPolynomial.X (Sum.inl v))).support)
    (yz : Fin n ⊕ Fin m) : ν (Sum.inr yz) = 0 := by
  rcases v with p | q'
  · rw [quadUnitriangularEquiv_symm_inl_inl] at hν
    rw [MvPolynomial.support_rename_of_injective (Sum.inl_injective.comp Sum.inl_injective)] at hν
    obtain ⟨β, _, rfl⟩ := Finset.mem_image.1 hν
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨a, ha⟩
    cases ha
  · rw [quadUnitriangularEquiv_symm_inl_inr] at hν
    rw [MvPolynomial.support_rename_of_injective (Sum.inl_injective.comp Sum.inr_injective)] at hν
    obtain ⟨β, _, rfl⟩ := Finset.mem_image.1 hν
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨a, ha⟩
    cases ha

theorem quadUnitriangularEquiv_apply_unitriangularMatrix_left (A : Type*) [CommRing A] (n m : ℕ) :
    (unitriangularMatrix n (fun p ↦ (MvPolynomial.X (Sum.inl (Sum.inl p)) :
        MvPolynomial (VarQuad n m) A))).map
      (quadUnitriangularEquiv A n m : MvPolynomial (VarQuad n m) A →+*
        MvPolynomial (VarQuad n m) A) =
      elemProdLeft (orderedPairs n) (fun p ↦ MvPolynomial.X (Sum.inl (Sum.inl p))) := by
  let liftL : MvPolynomial (Fin n × Fin n) A →+* MvPolynomial (VarQuad n m) A :=
    (MvPolynomial.rename (Sum.inl ∘ Sum.inl)).toRingHom
  have hL := congrArg (Matrix.map · liftL) (unitriangularAlgEquiv_map_matrix A n)
  rw [Matrix.map_map] at hL
  have h1 :
      (unitriangularMatrix n (MvPolynomial.X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) A)).map
        (⇑liftL ∘ ⇑(unitriangularAlgEquiv A n : MvPolynomial (Fin n × Fin n) A →+*
          MvPolynomial (Fin n × Fin n) A)) =
      (unitriangularMatrix n (fun p ↦ (MvPolynomial.X (Sum.inl (Sum.inl p)) :
        MvPolynomial (VarQuad n m) A))).map
        (quadUnitriangularEquiv A n m : MvPolynomial (VarQuad n m) A →+*
          MvPolynomial (VarQuad n m) A) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, unitriangularMatrix_apply, Function.comp_apply]
    by_cases hlt : i < j
    · simp [hlt, quadUnitriangularEquiv, liftL]
    · by_cases heq : i = j <;> simp [hlt, heq]
  have h2 :
      (elemProdLeft (orderedPairs n) MvPolynomial.X).map liftL =
      elemProdLeft (orderedPairs n) (fun p ↦ (MvPolynomial.X (Sum.inl (Sum.inl p)) :
        MvPolynomial (VarQuad n m) A)) := by
    rw [elemProdLeft_eq_unitriangularMatrix_map]
    congr 1; funext p; simp [liftL]
  rw [← h1, hL, h2]

theorem quadUnitriangularEquiv_apply_unitriangularMatrix_right (A : Type*) [CommRing A] (n m : ℕ) :
    ((unitriangularMatrix m (fun q ↦ (MvPolynomial.X (Sum.inl (Sum.inr q)) :
        MvPolynomial (VarQuad n m) A)))ᵀ).map
      (quadUnitriangularEquiv A n m : MvPolynomial (VarQuad n m) A →+*
        MvPolynomial (VarQuad n m) A) =
      elemProdRight (orderedPairs m) (fun q ↦ MvPolynomial.X (Sum.inl (Sum.inr q))) := by
  let liftR : MvPolynomial (Fin m × Fin m) A →+* MvPolynomial (VarQuad n m) A :=
    (MvPolynomial.rename (Sum.inl ∘ Sum.inr)).toRingHom
  have hR := congrArg (fun M ↦ (M.map liftR)ᵀ) (unitriangularAlgEquiv_map_matrix A m)
  rw [Matrix.map_map] at hR
  have h1 :
      ((unitriangularMatrix m (MvPolynomial.X : Fin m × Fin m → MvPolynomial (Fin m × Fin m) A)).map
        (⇑liftR ∘ ⇑(unitriangularAlgEquiv A m : MvPolynomial (Fin m × Fin m) A →+*
          MvPolynomial (Fin m × Fin m) A)))ᵀ =
      ((unitriangularMatrix m (fun q ↦ (MvPolynomial.X (Sum.inl (Sum.inr q)) :
        MvPolynomial (VarQuad n m) A)))ᵀ).map
        (quadUnitriangularEquiv A n m : MvPolynomial (VarQuad n m) A →+*
          MvPolynomial (VarQuad n m) A) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, unitriangularMatrix_apply,
      Function.comp_apply]
    by_cases hlt : j < i
    · simp [hlt, quadUnitriangularEquiv, liftR]
    · by_cases heq : j = i <;> simp [hlt, heq]
  have h2 :
      ((elemProdLeft (orderedPairs m) MvPolynomial.X).map liftR)ᵀ =
      elemProdRight (orderedPairs m) (fun q ↦ (MvPolynomial.X (Sum.inl (Sum.inr q)) :
        MvPolynomial (VarQuad n m) A)) := by
    rw [elemProdLeft_eq_unitriangularMatrix_map]
    dsimp only [Function.comp_def]
    have hfun : (fun x ↦ liftR (MvPolynomial.X x)) = fun q ↦ (MvPolynomial.X (Sum.inl (Sum.inr q)) :
        MvPolynomial (VarQuad n m) A) := by
      funext q; simp [liftR]
    rw [hfun]
    rfl
  rw [← h1, hR, h2]

private lemma quadUnitriangularEquiv_symm_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (n m : ℕ) (q : MvPolynomial (VarQuad n m) A) :
    (quadUnitriangularEquiv B n m).symm (MvPolynomial.map φ q) =
      MvPolynomial.map φ ((quadUnitriangularEquiv A n m).symm q) := by
  have hU_map : ∀ k, (unitriangularMatrix k (MvPolynomial.X : Fin k × Fin k →
      MvPolynomial (Fin k × Fin k) A)).map (MvPolynomial.map φ) =
      unitriangularMatrix k (MvPolynomial.X : Fin k × Fin k →
        MvPolynomial (Fin k × Fin k) B) := by
    intro k
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, unitriangularMatrix_apply]
    by_cases hlt : i < j
    · simp [hlt]
    · by_cases heq : i = j <;> simp [hlt, heq]
  have hcomp :
      ((quadUnitriangularEquiv B n m).symm : MvPolynomial (VarQuad n m) B →+*
          MvPolynomial (VarQuad n m) B).comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp
        ((quadUnitriangularEquiv A n m).symm : MvPolynomial (VarQuad n m) A →+*
          MvPolynomial (VarQuad n m) A) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change (quadUnitriangularEquiv B n m).symm (MvPolynomial.map φ (MvPolynomial.C a)) =
        MvPolynomial.map φ ((quadUnitriangularEquiv A n m).symm (MvPolynomial.C a))
      rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
        AlgEquiv.commutes, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
        MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    · rintro ((p | q') | yz)
      · change (quadUnitriangularEquiv B n m).symm
            (MvPolynomial.map φ (MvPolynomial.X (Sum.inl (Sum.inl p)))) =
          MvPolynomial.map φ ((quadUnitriangularEquiv A n m).symm
            (MvPolynomial.X (Sum.inl (Sum.inl p))))
        rw [MvPolynomial.map_X, quadUnitriangularEquiv_symm_inl_inl,
          quadUnitriangularEquiv_symm_inl_inl]
        by_cases hp : p.1 < p.2
        · simp only [hp, ↓reduceIte, MvPolynomial.map_rename]
          congr 1
          rw [← elemCoords_map (MvPolynomial.map φ), hU_map n]
        · simp [hp]
      · change (quadUnitriangularEquiv B n m).symm
            (MvPolynomial.map φ (MvPolynomial.X (Sum.inl (Sum.inr q')))) =
          MvPolynomial.map φ ((quadUnitriangularEquiv A n m).symm
            (MvPolynomial.X (Sum.inl (Sum.inr q'))))
        rw [MvPolynomial.map_X, quadUnitriangularEquiv_symm_inl_inr,
          quadUnitriangularEquiv_symm_inl_inr]
        by_cases hq : q'.1 < q'.2
        · simp only [hq, ↓reduceIte, MvPolynomial.map_rename]
          congr 1
          rw [← elemCoords_map (MvPolynomial.map φ), hU_map m]
        · simp [hq]
      · simp
  exact congrFun (congrArg DFunLike.coe hcomp) q

private lemma yz_deg_preserved_under_quadUnitriangular_symm {A : Type*} [CommRing A] {n m : ℕ}
    (Ψ : MvPolynomial (VarQuad n m) A ≃ₐ[A] MvPolynomial (VarQuad n m) A)
    (hfix : ∀ yz : Fin n ⊕ Fin m, Ψ (MvPolynomial.X (Sum.inr yz)) = MvPolynomial.X (Sum.inr yz))
    (hinl : ∀ v : VarLX n m, ∀ ν ∈ (Ψ (MvPolynomial.X (Sum.inl v))).support,
      ∀ yz : Fin n ⊕ Fin m, ν (Sum.inr yz) = 0)
    (e μ : VarQuad n m →₀ ℕ) (hsupp : μ ∈ (Ψ (MvPolynomial.monomial e (1 : A))).support) :
    ∀ yz : Fin n ⊕ Fin m, μ (Sum.inr yz) = e (Sum.inr yz) := by
  classical
  have hprod : Ψ (MvPolynomial.monomial e (1 : A)) =
      (e.prod fun v k ↦ Ψ (MvPolynomial.X v) ^ k) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
    simp only [map_pow]
    rfl
  rw [hprod] at hsupp
  suffices ∀ (s : Finset (VarQuad n m)) (f : VarQuad n m → ℕ),
      ∀ ν ∈ (∏ v ∈ s, Ψ (MvPolynomial.X v) ^ f v).support,
        ∀ yz : Fin n ⊕ Fin m, ν (Sum.inr yz) = if Sum.inr yz ∈ s then f (Sum.inr yz) else 0 by
    have h := this e.support e μ hsupp
    intro yz
    rw [h yz]
    split_ifs with hyz
    · rfl
    · exact (Finsupp.notMem_support_iff.1 hyz).symm
  intro s f
  induction s using Finset.induction_on with
  | empty =>
    intro ν hν yz
    simp only [Finset.prod_empty] at hν
    have h1 : (1 : MvPolynomial (VarQuad n m) A) = MvPolynomial.monomial 0 1 := rfl
    rw [h1] at hν
    have h0 := MvPolynomial.support_monomial_subset hν
    simp only [Finset.mem_singleton] at h0
    subst h0
    simp
  | @insert v s hv ih =>
    intro ν hν yz
    rw [Finset.prod_insert hv] at hν
    obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hν)
    have hih := ih ν₂ hν₂ yz
    rw [Finsupp.add_apply, hih]
    rcases v with v' | yz'
    · have hpow : ∀ k : ℕ, ∀ α ∈ (Ψ (MvPolynomial.X (Sum.inl v')) ^ k).support,
          α (Sum.inr yz) = 0 := by
        intro k
        induction k with
        | zero =>
          intro α hα
          simp only [pow_zero] at hα
          have h1 : (1 : MvPolynomial (VarQuad n m) A) = MvPolynomial.monomial 0 1 := rfl
          rw [h1] at hα
          have h0 := MvPolynomial.support_monomial_subset hα
          simp only [Finset.mem_singleton] at h0
          subst h0; rfl
        | succ k ihk =>
          intro α hα
          rw [pow_succ] at hα
          obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hα)
          rw [Finsupp.add_apply, ihk α₁ hα₁, hinl v' α₂ hα₂ yz, add_zero]
      rw [hpow _ ν₁ hν₁, zero_add]
      have hne : (Sum.inr yz : VarQuad n m) ≠ Sum.inl v' := by simp
      simp [hne]
    · rw [hfix yz', MvPolynomial.X_pow_eq_monomial] at hν₁
      have h1 : ν₁ = Finsupp.single (Sum.inr yz') (f (Sum.inr yz')) := by
        simpa using MvPolynomial.support_monomial_subset hν₁
      subst h1
      by_cases heq : yz = yz'
      · subst heq
        have hnot : (Sum.inr yz : VarQuad n m) ∉ s := hv
        simp [hnot]
      · simp [heq]

/-- **Lemma 41**: let `f(X) ∈ I_{n, m, r}^{det}` be a nonzero polynomial of degree `d` over a field
`F`. Replacing `(Λ, Ξ)` by generic upper unitriangular matrices `(U, V)` yields a univariate
monomial substitution `t ↦ w^{z t}`, `v ↦ w^{z_v}` with `z t ≤ 4 * d * (n^2 + m^2 + n + m)` and
`z_v ≤ 4 * d * (4 * d * (n^2 + m^2 + n + m)) + 1` such that `h(X, w) ∈ (F[X])[w]` satisfies
`h.natDegree ≤ isoWdegBound n m d`, and `h.coeff i₀ = c • (K_σ | K_σ)(X)` for some
`i₀ ≤ h.natDegree`, `c ≠ 0`, `σ₁ ≥ r`, and `|σ| ≤ d`. -/
theorem lemma_41_isolation_poly (F : Type*) [Field F] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal F (Fin n) (Fin m) (Fin r)) :
    let R₀ := MvPolynomial (Fin n × Fin m) F
    ∃ (z : VarQuad n m → ℕ) (z_v : ℕ) (i₀ : ℕ) (c : F)
      (σ : YoungDiagram) (hn : σ.rowLen 0 ≤ n) (hm : σ.rowLen 0 ≤ m),
      (∀ t, z t ≤ 4 * f.totalDegree * (n * n + m * m + (n + m))) ∧
      z_v ≤ 4 * f.totalDegree * (4 * f.totalDegree * (n * n + m * m + (n + m))) + 1 ∧
      c ≠ 0 ∧ r ≤ σ.rowLen 0 ∧ σ.card ≤ f.totalDegree ∧
      let Uw : Matrix (Fin n) (Fin n) (Polynomial R₀) :=
        unitriangularMatrix n (fun p ↦ Polynomial.X ^ z (Sum.inl (Sum.inl p)))
      let Vw : Matrix (Fin m) (Fin m) (Polynomial R₀) :=
        (unitriangularMatrix m (fun q ↦ Polynomial.X ^ z (Sum.inl (Sum.inr q))))ᵀ
      let Dw : Matrix (Fin n) (Fin n) (Polynomial R₀) :=
        Matrix.diagonal fun i : Fin n ↦
          Polynomial.X ^ (z (Sum.inr (Sum.inl i)) + (i.val + 1) * z_v)
      let Dw' : Matrix (Fin m) (Fin m) (Polynomial R₀) :=
        Matrix.diagonal fun j : Fin m ↦
          Polynomial.X ^ (z (Sum.inr (Sum.inr j)) + (j.val + 1) * z_v)
      let Xw : Matrix (Fin n) (Fin m) (Polynomial R₀) :=
        (Matrix.mvPolynomialX (Fin n) (Fin m) F).map Polynomial.C
      let h : Polynomial R₀ := MvPolynomial.aeval (R := F)
        (fun ij : Fin n × Fin m ↦
          (Uw * antiDiagMatrix (Polynomial R₀) n * Dw * Xw * Dw' *
            antiDiagMatrix (Polynomial R₀) m * Vw) ij.1 ij.2) f
      h.natDegree ≤ isoWdegBound n m f.totalDegree ∧
      i₀ ≤ h.natDegree ∧
      h.coeff i₀ =
        MvPolynomial.C c * bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm) := by
  classical
  intro R₀
  let P := Polynomial (MvPolynomial (VarQuad n m) R₀)
  let X_q : Matrix (Fin n) (Fin m) P :=
    (Matrix.mvPolynomialX (Fin n) (Fin m) F).map (Polynomial.C ∘ MvPolynomial.C)
  let M_L : Matrix (Fin n) (Fin n) P :=
    elemProdLeft (orderedPairs n) (fun p ↦ Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl p))))
  let M_R : Matrix (Fin m) (Fin m) P :=
    elemProdRight (orderedPairs m) (fun q ↦ Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr q))))
  let J_n := antiDiagMatrix P n
  let J_m := antiDiagMatrix P m
  let D_tilde := weightedDiagLeft F n m
  let D_tilde' := weightedDiagRight F n m
  let g : P := MvPolynomial.aeval (R := F)
    (fun ij : Fin n × Fin m ↦ (M_L * J_n * D_tilde * X_q * D_tilde' * J_m * M_R) ij.1 ij.2) f
  obtain ⟨hg_deg, d_min, hd_min_bnd, hj_lt, hd_min_ne, hslice⟩ :=
    lemma_40_lowest_v_degree F hf0 hfI
  let Ψ := quadUnitriangularEquiv R₀ n m
  let ΨF := quadUnitriangularEquiv F n m
  let Ψ_symmP : P →+* P := Polynomial.mapRingHom (Ψ.symm : _ →+* _)
  have hΨP : ∀ q : P, Ψ_symmP q = Polynomial.map (Ψ.symm : _ →+* _) q := fun _ ↦ rfl
  let g_U : P := Ψ_symmP g
  let U_q : Matrix (Fin n) (Fin n) P :=
    unitriangularMatrix n (fun p ↦ Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl p))))
  let V_q : Matrix (Fin m) (Fin m) P :=
    (unitriangularMatrix m (fun q ↦ Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr q)))))ᵀ
  have hU_q_eq : M_L.map Ψ_symmP = U_q := by
    have h1 := congrArg (Matrix.map · (Polynomial.C : MvPolynomial (VarQuad n m) R₀ →+* P))
      (quadUnitriangularEquiv_apply_unitriangularMatrix_left R₀ n m)
    have h2 := congrArg (Matrix.map · Ψ_symmP) h1
    rw [Matrix.map_map, Matrix.map_map] at h2
    have hcomp : ∀ x : MvPolynomial (VarQuad n m) R₀,
        Ψ_symmP (Polynomial.C (Ψ x)) = Polynomial.C x := fun x ↦ by
      rw [hΨP, Polynomial.map_C]
      exact congrArg Polynomial.C (Ψ.symm_apply_apply x)
    have hlhs :
        (unitriangularMatrix n (fun p ↦ (MvPolynomial.X (Sum.inl (Sum.inl p)) :
          MvPolynomial (VarQuad n m) R₀))).map
          ((⇑Ψ_symmP ∘ ⇑(Polynomial.C : MvPolynomial (VarQuad n m) R₀ →+* P)) ∘
            ⇑(Ψ : MvPolynomial (VarQuad n m) R₀ →+* MvPolynomial (VarQuad n m) R₀)) = U_q := by
      apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, Function.comp_apply, U_q, unitriangularMatrix_apply]
      by_cases hlt : i < j
      · simp [hlt, hcomp]
      · by_cases heq : i = j <;> simp [hlt, heq]
    have hrhs :
        ((elemProdLeft (orderedPairs n) (fun p ↦ (MvPolynomial.X (Sum.inl (Sum.inl p)) :
          MvPolynomial (VarQuad n m) R₀))).map Polynomial.C).map Ψ_symmP =
        M_L.map Ψ_symmP := by
      congr 1
      rw [elemProdLeft_eq_unitriangularMatrix_map]
      rfl
    rw [hlhs, hrhs] at h2
    exact h2.symm
  have hV_q_eq : M_R.map Ψ_symmP = V_q := by
    have h1 := congrArg (Matrix.map · (Polynomial.C : MvPolynomial (VarQuad n m) R₀ →+* P))
      (quadUnitriangularEquiv_apply_unitriangularMatrix_right R₀ n m)
    have h2 := congrArg (Matrix.map · Ψ_symmP) h1
    rw [Matrix.map_map, Matrix.map_map] at h2
    have hcomp : ∀ x : MvPolynomial (VarQuad n m) R₀,
        Ψ_symmP (Polynomial.C (Ψ x)) = Polynomial.C x := fun x ↦ by
      rw [hΨP, Polynomial.map_C]
      exact congrArg Polynomial.C (Ψ.symm_apply_apply x)
    have hlhs :
        ((unitriangularMatrix m (fun q ↦ (MvPolynomial.X (Sum.inl (Sum.inr q)) :
          MvPolynomial (VarQuad n m) R₀)))ᵀ).map
          ((⇑Ψ_symmP ∘ ⇑(Polynomial.C : MvPolynomial (VarQuad n m) R₀ →+* P)) ∘
            ⇑(Ψ : MvPolynomial (VarQuad n m) R₀ →+* MvPolynomial (VarQuad n m) R₀)) = V_q := by
      apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, Matrix.transpose_apply, Function.comp_apply, V_q,
        unitriangularMatrix_apply]
      by_cases hlt : j < i
      · simp [hlt, hcomp]
      · by_cases heq : j = i <;> simp [hlt, heq]
    have hrhs :
        ((elemProdRight (orderedPairs m) (fun q ↦ (MvPolynomial.X (Sum.inl (Sum.inr q)) :
          MvPolynomial (VarQuad n m) R₀))).map Polynomial.C).map Ψ_symmP =
        M_R.map Ψ_symmP := by
      congr 1
      have htr : ∀ A_mat : Matrix (Fin m) (Fin m) (MvPolynomial (VarQuad n m) R₀),
          (A_matᵀ).map (Polynomial.C : MvPolynomial (VarQuad n m) R₀ →+* P) =
          (A_mat.map Polynomial.C)ᵀ := fun _ ↦ rfl
      dsimp only [M_R]
      rw [elemProdRight_eq, htr, elemProdLeft_eq_unitriangularMatrix_map]
      rfl
    rw [hlhs, hrhs] at h2
    exact h2.symm
  have hgU_aeval : g_U = MvPolynomial.aeval (R := F)
      (fun ij : Fin n × Fin m ↦
        (U_q * J_n * D_tilde * X_q * D_tilde' * J_m * V_q) ij.1 ij.2) f := by
    have hcomp :
        Ψ_symmP.comp (MvPolynomial.aeval (R := F)
          (fun ij : Fin n × Fin m ↦
            (M_L * J_n * D_tilde * X_q * D_tilde' * J_m * M_R) ij.1 ij.2)).toRingHom =
        (MvPolynomial.aeval (R := F)
          (fun ij : Fin n × Fin m ↦
            (U_q * J_n * D_tilde * X_q * D_tilde' * J_m * V_q) ij.1 ij.2)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply F (MvPolynomial (VarQuad n m) R₀) P,
          Polynomial.algebraMap_eq, hΨP, Polynomial.map_C,
          IsScalarTower.algebraMap_apply F R₀ (MvPolynomial (VarQuad n m) R₀)]
        change Polynomial.C (Ψ.symm (algebraMap R₀ (MvPolynomial (VarQuad n m) R₀)
            (algebraMap F R₀ a))) =
          Polynomial.C (algebraMap R₀ (MvPolynomial (VarQuad n m) R₀) (algebraMap F R₀ a))
        rw [AlgEquiv.commutes]
      · intro ij
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X]
        have hJn : J_n.map Ψ_symmP = J_n := by
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, J_n, antiDiagMatrix_apply]
          split_ifs <;> simp
        have hJm : J_m.map Ψ_symmP = J_m := by
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, J_m, antiDiagMatrix_apply]
          split_ifs <;> simp
        have hD : D_tilde.map Ψ_symmP = D_tilde := by
          apply Matrix.ext; intro i j
          by_cases hij : i = j
          · subst hij
            dsimp only [D_tilde]
            rw [weightedDiagLeft_eq, Matrix.map_apply, Matrix.diagonal_apply_eq, hΨP,
              Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
            change Polynomial.C (Ψ.symm (MvPolynomial.X (Sum.inr (Sum.inl i)))) *
                Polynomial.X ^ (i.val + 1) =
              Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl i))) * Polynomial.X ^ (i.val + 1)
            rw [quadUnitriangularEquiv_symm_inr]
          · simp [D_tilde, weightedDiagLeft_eq, Matrix.diagonal_apply_ne _ hij]
        have hD' : D_tilde'.map Ψ_symmP = D_tilde' := by
          apply Matrix.ext; intro i j
          by_cases hij : i = j
          · subst hij
            dsimp only [D_tilde']
            rw [weightedDiagRight_eq, Matrix.map_apply, Matrix.diagonal_apply_eq, hΨP,
              Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
            change Polynomial.C (Ψ.symm (MvPolynomial.X (Sum.inr (Sum.inr i)))) *
                Polynomial.X ^ (i.val + 1) =
              Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr i))) * Polynomial.X ^ (i.val + 1)
            rw [quadUnitriangularEquiv_symm_inr]
          · simp [D_tilde', weightedDiagRight_eq, Matrix.diagonal_apply_ne _ hij]
        have hX : X_q.map Ψ_symmP = X_q := by
          apply Matrix.ext; intro i j
          dsimp only [X_q]
          rw [Matrix.map_apply, Matrix.map_apply, Function.comp_apply, hΨP, Polynomial.map_C]
          change Polynomial.C (Ψ.symm (MvPolynomial.C
              (Matrix.mvPolynomialX (Fin n) (Fin m) F i j))) =
            Polynomial.C (MvPolynomial.C (Matrix.mvPolynomialX (Fin n) (Fin m) F i j))
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
        have hmat : (M_L * J_n * D_tilde * X_q * D_tilde' * J_m * M_R).map Ψ_symmP =
            U_q * J_n * D_tilde * X_q * D_tilde' * J_m * V_q := by
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
            Matrix.map_mul, hU_q_eq, hJn, hD, hX, hD', hJm, hV_q_eq]
        have hij := congrFun (congrFun hmat ij.1) ij.2
        rw [Matrix.map_apply] at hij
        exact hij
    exact congrFun (congrArg DFunLike.coe hcomp) f
  have hgU_vdeg : g_U.natDegree ≤ f.totalDegree * (n + m) := by
    dsimp only [g_U]
    rw [hΨP]
    exact (Polynomial.natDegree_map_le).trans hg_deg
  have hgU_lt : ∀ j < d_min, g_U.coeff j = 0 := fun j hj ↦ by
    dsimp only [g_U]
    rw [hΨP, Polynomial.coeff_map, hj_lt j hj, map_zero]
  have hgU_ne : g_U.coeff d_min ≠ 0 := by
    dsimp only [g_U]
    rw [hΨP, Polynomial.coeff_map, RingHom.coe_coe]
    intro h0
    exact hd_min_ne (Ψ.symm.injective (h0.trans (map_zero _).symm))
  have hinl_ψ : ∀ (v : VarLX n m) (ν : VarQuad n m →₀ ℕ),
      ν ∈ (Ψ.symm (MvPolynomial.X (Sum.inl v))).support → ∀ yz, ν (Sum.inr yz) = 0 :=
    quadUnitriangularEquiv_symm_inl_support_inr_zero R₀ n m
  have hΨ_mon_yz : ∀ e ν : VarQuad n m →₀ ℕ,
      ν ∈ (Ψ.symm (MvPolynomial.monomial e (1 : R₀))).support →
      ∀ yz, ν (Sum.inr yz) = e (Sum.inr yz) := fun e ν hν yz ↦
    yz_deg_preserved_under_quadUnitriangular_symm Ψ.symm (quadUnitriangularEquiv_symm_inr R₀ n m)
      hinl_ψ e ν hν yz
  have hsliceU : ∀ μ ∈ (g_U.coeff d_min).support,
      ∃ (c : F) (σ : YoungDiagram) (hn : σ.rowLen 0 ≤ n) (hm : σ.rowLen 0 ≤ m),
        c ≠ 0 ∧ r ≤ σ.rowLen 0 ∧ σ.card ≤ f.totalDegree ∧
        (g_U.coeff d_min).coeff μ =
          MvPolynomial.C c *
            bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm) := by
    intro μ hμ
    have hcoeff_μ : (g_U.coeff d_min).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.1 hμ
    have hgU_sum : g_U.coeff d_min =
        ∑ ν ∈ (g.coeff d_min).support,
          MvPolynomial.C ((g.coeff d_min).coeff ν) * Ψ.symm (MvPolynomial.monomial ν 1) := by
      dsimp only [g_U]
      rw [hΨP, Polynomial.coeff_map, RingHom.coe_coe]
      conv_lhs => rw [(g.coeff d_min).as_sum, map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hm : MvPolynomial.monomial ν ((g.coeff d_min).coeff ν) =
          MvPolynomial.C ((g.coeff d_min).coeff ν) * MvPolynomial.monomial ν 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hm, map_mul, ← MvPolynomial.algebraMap_eq (R := R₀), AlgEquiv.commutes,
        MvPolynomial.algebraMap_eq]
    have hμ_sum : (g_U.coeff d_min).coeff μ =
        ∑ ν ∈ (g.coeff d_min).support,
          (g.coeff d_min).coeff ν * (Ψ.symm (MvPolynomial.monomial ν 1)).coeff μ := by
      rw [hgU_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      exact MvPolynomial.coeff_C_mul _ _ _
    have hwit : ∃ ν₀ ∈ (g.coeff d_min).support,
        (Ψ.symm (MvPolynomial.monomial ν₀ 1)).coeff μ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hcoeff_μ
      rw [hμ_sum]
      exact Finset.sum_eq_zero fun ν hν ↦ by rw [hnone ν hν, mul_zero]
    obtain ⟨ν₀, hν₀, hν₀_coeff⟩ := hwit
    have hν₀_supp : μ ∈ (Ψ.symm (MvPolynomial.monomial ν₀ 1)).support :=
      MvPolynomial.mem_support_iff.2 hν₀_coeff
    obtain ⟨c₀, σ, hn, hm, _, hrσ, hcσ, hν₀Y, hν₀Z, _⟩ := hslice ν₀ hν₀
    have hμ_yz : ∀ yz, μ (Sum.inr yz) = ν₀ (Sum.inr yz) := hΨ_mon_yz ν₀ μ hν₀_supp
    have hC_scal : ∀ ν : VarQuad n m →₀ ℕ,
        ∃ k : F, (Ψ.symm (MvPolynomial.monomial ν (1 : R₀))).coeff μ = MvPolynomial.C k := by
      intro ν
      have hmap_eq : MvPolynomial.monomial ν (1 : R₀) =
          MvPolynomial.map (MvPolynomial.C : F →+* R₀) (MvPolynomial.monomial ν (1 : F)) := by
        simp
      rw [hmap_eq]
      rw [show (Ψ.symm (MvPolynomial.map (MvPolynomial.C : F →+* R₀)
            (MvPolynomial.monomial ν (1 : F)))) =
          (quadUnitriangularEquiv R₀ n m).symm (MvPolynomial.map (MvPolynomial.C : F →+* R₀)
            (MvPolynomial.monomial ν (1 : F))) from rfl]
      rw [quadUnitriangularEquiv_symm_map (MvPolynomial.C : F →+* R₀) n m, MvPolynomial.coeff_map]
      exact ⟨((ΨF.symm (MvPolynomial.monomial ν 1)).coeff μ), rfl⟩
    choose kF hkF using hC_scal
    choose! cN σN hnN hmN hcN hrN hcardN hNY hNZ hcoeffN using hslice
    let cTot : F := ∑ ν ∈ (g.coeff d_min).support,
      if ν ∈ (g.coeff d_min).support ∧
          (Ψ.symm (MvPolynomial.monomial ν 1)).coeff μ ≠ 0 then
        cN ν * kF ν
      else 0
    have hfac : (g_U.coeff d_min).coeff μ =
        MvPolynomial.C cTot *
          bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm) := by
      rw [hμ_sum]
      simp only [cTot, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      by_cases hcond : (Ψ.symm (MvPolynomial.monomial ν 1)).coeff μ ≠ 0
      · have hμ_ν : ∀ yz, μ (Sum.inr yz) = ν (Sum.inr yz) :=
          hΨ_mon_yz ν μ (MvPolynomial.mem_support_iff.2 hcond)
        have hcont : (canonicalTableau (σN ν) n (hnN ν hν)).content =
            (canonicalTableau σ n hn).content := by
          funext i
          rw [← hNY ν hν i, ← hμ_ν (Sum.inl i), hμ_yz (Sum.inl i), hν₀Y i]
        have hsh : σN ν = σ := canonicalTableau_content_injective (hnN ν hν) hn hcont
        have hbid_eq : bideterminant F (canonicalTableau (σN ν) n (hnN ν hν))
            (canonicalTableau (σN ν) m (hmN ν hν)) =
            bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm) := by
          subst hsh; rfl
        rw [ite_eq_left_iff.2 fun hna ↦ absurd ⟨hν, hcond⟩ hna]
        rw [hcoeffN ν hν, hkF ν, hbid_eq, map_mul]
        ring
      · push Not at hcond
        simp [hcond]
    have hc_ne : cTot ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hfac
      exact hcoeff_μ hfac
    exact ⟨cTot, σ, hn, hm, hc_ne, hrσ, hcσ, hfac⟩
  -- Bound the total `(VarQuad n m)`-degree of every `g_U.coeff j` by `4 * f.totalDegree`.
  let toPolyMv : P →+* MvPolynomial (VarQuad n m) (Polynomial R₀) :=
    Polynomial.eval₂RingHom (MvPolynomial.map (Polynomial.C : R₀ →+* Polynomial R₀))
      (MvPolynomial.C Polynomial.X)
  have htoPolyMv_C : ∀ a : MvPolynomial (VarQuad n m) R₀,
      toPolyMv (Polynomial.C a) = MvPolynomial.map Polynomial.C a := fun _ ↦
    Polynomial.eval₂_C _ _
  have htoPolyMv_X : toPolyMv Polynomial.X = MvPolynomial.C Polynomial.X :=
    Polynomial.eval₂_X _ _
  have htoPolyMv_coeff : ∀ (p : P) (j : ℕ) (μ : VarQuad n m →₀ ℕ),
      ((toPolyMv p).coeff μ).coeff j = (p.coeff j).coeff μ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      intro j μ
      simp [map_add, ihp, ihq]
    | monomial k a =>
      intro j μ
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, htoPolyMv_C, htoPolyMv_X,
        ← MvPolynomial.C_pow, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
        mul_comm (Polynomial.X ^ k), Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      by_cases hjk : k = j
      · subst hjk; simp
      · simp [Ne.symm hjk]
  have hgU_mvDeg : (toPolyMv g_U).totalDegree ≤ 4 * f.totalDegree := by
    have hcomp :
        toPolyMv.comp (MvPolynomial.aeval (R := F)
          (fun ij : Fin n × Fin m ↦
            (U_q * J_n * D_tilde * X_q * D_tilde' * J_m * V_q) ij.1 ij.2)).toRingHom =
        (MvPolynomial.aeval (R := F)
          (fun ij : Fin n × Fin m ↦
            ((U_q * J_n * D_tilde * X_q * D_tilde' * J_m * V_q).map
              toPolyMv) ij.1 ij.2)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply F (MvPolynomial (VarQuad n m) R₀) P,
          Polynomial.algebraMap_eq, htoPolyMv_C,
          IsScalarTower.algebraMap_apply F R₀ (MvPolynomial (VarQuad n m) R₀),
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
          IsScalarTower.algebraMap_apply F (Polynomial R₀)
            (MvPolynomial (VarQuad n m) (Polynomial R₀)),
          MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply F R₀ (Polynomial R₀),
          Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      · intro ij
        simp [Matrix.map_apply]
    have hgU_toPoly : toPolyMv g_U = MvPolynomial.aeval (R := F)
        (fun ij : Fin n × Fin m ↦
          ((U_q * J_n * D_tilde * X_q * D_tilde' * J_m * V_q).map toPolyMv) ij.1 ij.2) f := by
      rw [hgU_aeval]
      exact congrFun (congrArg DFunLike.coe hcomp) f
    rw [hgU_toPoly, mul_comm 4 f.totalDegree]
    refine mvPolynomial_totalDegree_aeval_le _ (fun ⟨i, j⟩ ↦ ?_) f
    have hX1 : ∀ v : VarQuad n m, (MvPolynomial.X v :
        MvPolynomial (VarQuad n m) (Polynomial R₀)).totalDegree ≤ 1 := fun v ↦
      (MvPolynomial.totalDegree_X v).le
    have hU : ∀ a b, ((U_q.map toPolyMv) a b).totalDegree ≤ 1 := fun a b ↦ by
      simp only [Matrix.map_apply, U_q, unitriangularMatrix_apply]
      by_cases hlt : a < b
      · simp [hlt, htoPolyMv_C]
      · by_cases heq : a = b <;> simp [hlt, heq]
    have hJn : ∀ a b, ((J_n.map toPolyMv) a b).totalDegree ≤ 0 := fun a b ↦ by
      simp only [Matrix.map_apply, J_n, antiDiagMatrix_apply]
      split_ifs <;> simp
    have hD : ∀ a b, ((D_tilde.map toPolyMv) a b).totalDegree ≤ 1 := fun a b ↦ by
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.map_apply, D_tilde, weightedDiagLeft_eq, Matrix.diagonal_apply_eq,
          map_mul, map_pow, htoPolyMv_C, htoPolyMv_X, MvPolynomial.map_X]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [← MvPolynomial.C_pow, MvPolynomial.totalDegree_C, add_zero]
          exact hX1 _)
      · simp [Matrix.map_apply, D_tilde, weightedDiagLeft_eq, Matrix.diagonal_apply_ne _ hab]
    have hX : ∀ a b, ((X_q.map toPolyMv) a b).totalDegree ≤ 0 := fun a b ↦ by
      simp only [Matrix.map_apply, Function.comp_apply, X_q, htoPolyMv_C, MvPolynomial.map_C]
      exact (MvPolynomial.totalDegree_C _).le
    have hD' : ∀ a b, ((D_tilde'.map toPolyMv) a b).totalDegree ≤ 1 := fun a b ↦ by
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.map_apply, D_tilde', weightedDiagRight_eq, Matrix.diagonal_apply_eq,
          map_mul, map_pow, htoPolyMv_C, htoPolyMv_X, MvPolynomial.map_X]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [← MvPolynomial.C_pow, MvPolynomial.totalDegree_C, add_zero]
          exact hX1 _)
      · simp [Matrix.map_apply, D_tilde', weightedDiagRight_eq, Matrix.diagonal_apply_ne _ hab]
    have hJm : ∀ a b, ((J_m.map toPolyMv) a b).totalDegree ≤ 0 := fun a b ↦ by
      simp only [Matrix.map_apply, J_m, antiDiagMatrix_apply]
      split_ifs <;> simp
    have hV : ∀ a b, ((V_q.map toPolyMv) a b).totalDegree ≤ 1 := fun a b ↦ by
      simp only [Matrix.map_apply, Matrix.transpose_apply, V_q, unitriangularMatrix_apply]
      by_cases hlt : b < a
      · simp [hlt, htoPolyMv_C]
      · by_cases heq : b = a <;> simp [hlt, heq]
    have hmatMul : ∀ {p₁ p₂ p₃ : ℕ}
        (A : Matrix (Fin p₁) (Fin p₂) (MvPolynomial (VarQuad n m) (Polynomial R₀)))
        (B : Matrix (Fin p₂) (Fin p₃) (MvPolynomial (VarQuad n m) (Polynomial R₀))) {da db : ℕ},
        (∀ a b, (A a b).totalDegree ≤ da) → (∀ a b, (B a b).totalDegree ≤ db) →
        ∀ a b, ((A * B) a b).totalDegree ≤ da + db := by
      intro p₁ p₂ p₃ A B da db hA hB a b
      rw [Matrix.mul_apply]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ ↦ ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA a k) (hB k b))
    simp only [Matrix.map_mul]
    have h1 := hmatMul (U_q.map toPolyMv) (J_n.map toPolyMv) hU hJn
    have h2 := hmatMul _ (D_tilde.map toPolyMv) h1 hD
    have h3 := hmatMul _ (X_q.map toPolyMv) h2 hX
    have h4 := hmatMul _ (D_tilde'.map toPolyMv) h3 hD'
    have h5 := hmatMul _ (J_m.map toPolyMv) h4 hJm
    have h6 := hmatMul _ (V_q.map toPolyMv) h5 hV
    exact h6 i j
  have hgU_supp_deg : ∀ j (μ : VarQuad n m →₀ ℕ), μ ∈ (g_U.coeff j).support →
      μ.sum (fun _ k ↦ k) ≤ 4 * f.totalDegree := by
    intro j μ hμ
    have h1 : (((toPolyMv g_U).coeff μ).coeff j) ≠ 0 := by
      rw [htoPolyMv_coeff]
      exact MvPolynomial.mem_support_iff.1 hμ
    have hsupp : μ ∈ (toPolyMv g_U).support := MvPolynomial.mem_support_iff.2 fun h0 ↦
      h1 (by rw [h0]; rfl)
    exact (MvPolynomial.le_totalDegree hsupp).trans hgU_mvDeg
  -- Apply Klivans–Spielman monomial isolation to `g_U.coeff d_min`.
  let eFin := varQuadEquivFin n m
  let ℓ := n * n + m * m + (n + m)
  let K := 4 * f.totalDegree
  let M := K * ℓ
  let q_fin : MvPolynomial (Fin ℓ) R₀ := MvPolynomial.rename eFin (g_U.coeff d_min)
  have hq_ne : q_fin ≠ 0 := by
    intro h0
    exact hgU_ne (MvPolynomial.rename_injective _ eFin.injective (h0.trans (map_zero _).symm))
  have hq_deg : ∀ i : Fin ℓ, q_fin.degreeOf i ≤ K := by
    intro i
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun ν hν ↦ ?_
    rw [MvPolynomial.support_rename_of_injective eFin.injective] at hν
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hν
    rw [Finsupp.mapDomain_equiv_apply]
    have hle : μ (eFin.symm i) ≤ μ.sum (fun _ k ↦ k) := by
      rw [Finsupp.sum]
      by_cases hm : eFin.symm i ∈ μ.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
      · simp [Finsupp.notMem_support_iff.1 hm]
    exact hle.trans (hgU_supp_deg d_min μ hμ)
  obtain ⟨z_fin, hz_fin, ν₀, hν₀_supp, hν₀_min, hν₀_coeff⟩ :=
    exists_monomialSubst_unique_min hq_ne hq_deg (le_rfl (a := K * ℓ))
  let z : VarQuad n m → ℕ := fun t ↦ z_fin (eFin t)
  let z_v : ℕ := K * M + 1
  let wdeg₀ : ℕ := linearFormVal z_fin (fun i ↦ ν₀ i)
  have hwdeg₀_le : wdeg₀ ≤ K * M := by
    have hsum : ν₀.sum (fun _ k ↦ k) ≤ K := by
      rw [MvPolynomial.support_rename_of_injective eFin.injective] at hν₀_supp
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hν₀_supp
      simpa [Finsupp.sum_mapDomain_index] using hgU_supp_deg d_min μ hμ
    calc wdeg₀ = ∑ i : Fin ℓ, ν₀ i * z_fin i := rfl
      _ ≤ ∑ i : Fin ℓ, ν₀ i * M := Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul_left _ (hz_fin i)
      _ = (∑ i : Fin ℓ, ν₀ i) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ K * M := by
          refine Nat.mul_le_mul_right M ?_
          simpa [Finsupp.sum, Finset.sum_subset (Finset.subset_univ ν₀.support)] using hsum
  let μ₀ : VarQuad n m →₀ ℕ := ν₀.mapDomain eFin.symm
  have hμ₀_supp : μ₀ ∈ (g_U.coeff d_min).support := by
    rw [MvPolynomial.support_rename_of_injective eFin.injective] at hν₀_supp
    obtain ⟨μ, hμ, hmeq⟩ := Finset.mem_image.1 hν₀_supp
    have heq : μ₀ = μ := by
      dsimp only [μ₀]; rw [← hmeq]
      ext x; simp
    rwa [heq]
  have hq_coeff_eq : q_fin.coeff ν₀ = (g_U.coeff d_min).coeff μ₀ := by
    have hmap : ν₀ = μ₀.mapDomain eFin := by ext i; simp [μ₀]
    conv_lhs => rw [hmap]
    exact MvPolynomial.coeff_rename_mapDomain eFin eFin.injective _ _
  obtain ⟨c, σ, hn, hm, hc_ne, hrσ, hcardσ, hcoeff_μ₀⟩ := hsliceU μ₀ hμ₀_supp
  -- Construct the `w`-substitution and prove `h` matches the matrix evaluation.
  let substW_mv : MvPolynomial (VarQuad n m) R₀ →+* Polynomial R₀ :=
    (monomialSubst z_fin).comp (MvPolynomial.rename eFin).toRingHom
  let substW : P →+* Polynomial R₀ :=
    Polynomial.eval₂RingHom substW_mv (Polynomial.X ^ z_v)
  have hsubstW_C : ∀ a : MvPolynomial (VarQuad n m) R₀,
      substW (Polynomial.C a) = substW_mv a := fun _ ↦ Polynomial.eval₂_C _ _
  have hsubstW_X : substW Polynomial.X = Polynomial.X ^ z_v := Polynomial.eval₂_X _ _
  have hsubstW_mv_deg : ∀ j : ℕ, (substW_mv (g_U.coeff j)).natDegree ≤ K * M := by
    intro j
    let qj := MvPolynomial.rename eFin (g_U.coeff j)
    change (monomialSubst z_fin qj).natDegree ≤ K * M
    conv_lhs => rw [qj.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ν hν ↦ ?_)
    simp only [Function.comp_apply]
    rw [monomialSubst_monomial]
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [MvPolynomial.support_rename_of_injective eFin.injective] at hν
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hν
    have hsum : (μ.mapDomain eFin).sum (fun _ k ↦ k) ≤ K := by
      simpa [Finsupp.sum_mapDomain_index] using hgU_supp_deg j μ hμ
    calc linearFormVal z_fin (fun i ↦ (μ.mapDomain eFin) i)
        = ∑ i : Fin ℓ, (μ.mapDomain eFin) i * z_fin i := rfl
      _ ≤ ∑ i : Fin ℓ, (μ.mapDomain eFin) i * M :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hz_fin i)
      _ = (∑ i : Fin ℓ, (μ.mapDomain eFin) i) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ K * M := by
          refine Nat.mul_le_mul_right M ?_
          calc ∑ i : Fin ℓ, (μ.mapDomain eFin) i
              = ∑ i ∈ (μ.mapDomain eFin).support, (μ.mapDomain eFin) i :=
                (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
                  Finsupp.notMem_support_iff.1 hi).symm
            _ = (μ.mapDomain eFin).sum (fun _ k ↦ k) := rfl
            _ ≤ K := hsum
  let Uw : Matrix (Fin n) (Fin n) (Polynomial R₀) :=
    unitriangularMatrix n (fun p ↦ Polynomial.X ^ z (Sum.inl (Sum.inl p)))
  let Vw : Matrix (Fin m) (Fin m) (Polynomial R₀) :=
    (unitriangularMatrix m (fun q ↦ Polynomial.X ^ z (Sum.inl (Sum.inr q))))ᵀ
  let Dw : Matrix (Fin n) (Fin n) (Polynomial R₀) :=
    Matrix.diagonal fun i : Fin n ↦
      Polynomial.X ^ (z (Sum.inr (Sum.inl i)) + (i.val + 1) * z_v)
  let Dw' : Matrix (Fin m) (Fin m) (Polynomial R₀) :=
    Matrix.diagonal fun j : Fin m ↦
      Polynomial.X ^ (z (Sum.inr (Sum.inr j)) + (j.val + 1) * z_v)
  let Xw : Matrix (Fin n) (Fin m) (Polynomial R₀) :=
    (Matrix.mvPolynomialX (Fin n) (Fin m) F).map Polynomial.C
  let h : Polynomial R₀ := MvPolynomial.aeval (R := F)
    (fun ij : Fin n × Fin m ↦
      (Uw * antiDiagMatrix (Polynomial R₀) n * Dw * Xw * Dw' *
        antiDiagMatrix (Polynomial R₀) m * Vw) ij.1 ij.2) f
  have hsubst_eq : substW g_U = h := by
    have hcomp :
        substW.comp (MvPolynomial.aeval (R := F)
          (fun ij : Fin n × Fin m ↦
            (U_q * J_n * D_tilde * X_q * D_tilde' * J_m * V_q) ij.1 ij.2)).toRingHom =
        (MvPolynomial.aeval (R := F)
          (fun ij : Fin n × Fin m ↦
            (Uw * antiDiagMatrix (Polynomial R₀) n * Dw * Xw * Dw' *
              antiDiagMatrix (Polynomial R₀) m * Vw) ij.1 ij.2)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply F (MvPolynomial (VarQuad n m) R₀) P,
          Polynomial.algebraMap_eq, hsubstW_C,
          IsScalarTower.algebraMap_apply F R₀ (MvPolynomial (VarQuad n m) R₀),
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
        dsimp only [substW_mv]
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C,
          monomialSubst_C, IsScalarTower.algebraMap_apply F R₀ (Polynomial R₀),
          Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      · intro ij
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X]
        have hUw : U_q.map substW = Uw := by
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, U_q, Uw, unitriangularMatrix_apply]
          by_cases hlt : i < j
          · simp only [hlt, ↓reduceIte, hsubstW_C]
            dsimp only [substW_mv, z]
            rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.rename_X, monomialSubst_X]
          · by_cases heq : i = j <;> simp [hlt, heq]
        have hVw : V_q.map substW = Vw := by
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, Matrix.transpose_apply, V_q, Vw,
            unitriangularMatrix_apply]
          by_cases hlt : j < i
          · simp only [hlt, ↓reduceIte, hsubstW_C]
            dsimp only [substW_mv, z]
            rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.rename_X, monomialSubst_X]
          · by_cases heq : j = i <;> simp [hlt, heq]
        have hJn : J_n.map substW = antiDiagMatrix (Polynomial R₀) n := by
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, J_n, antiDiagMatrix_apply]
          split_ifs <;> simp
        have hJm : J_m.map substW = antiDiagMatrix (Polynomial R₀) m := by
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, J_m, antiDiagMatrix_apply]
          split_ifs <;> simp
        have hDw : D_tilde.map substW = Dw := by
          apply Matrix.ext; intro i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.map_apply, D_tilde, weightedDiagLeft_eq, Matrix.diagonal_apply_eq,
              map_mul, map_pow, hsubstW_C, hsubstW_X]
            dsimp only [substW_mv, Dw, z]
            rw [Matrix.diagonal_apply_eq, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.rename_X, monomialSubst_X, ← pow_mul, ← pow_add,
              mul_comm z_v (i.val + 1)]
          · simp [D_tilde, weightedDiagLeft_eq, Dw, Matrix.diagonal_apply_ne _ hij]
        have hDw' : D_tilde'.map substW = Dw' := by
          apply Matrix.ext; intro i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.map_apply, D_tilde', weightedDiagRight_eq, Matrix.diagonal_apply_eq,
              map_mul, map_pow, hsubstW_C, hsubstW_X]
            dsimp only [substW_mv, Dw', z]
            rw [Matrix.diagonal_apply_eq, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.rename_X, monomialSubst_X, ← pow_mul, ← pow_add,
              mul_comm z_v (i.val + 1)]
          · simp [D_tilde', weightedDiagRight_eq, Dw', Matrix.diagonal_apply_ne _ hij]
        have hXw : X_q.map substW = Xw := by
          apply Matrix.ext; intro i j
          dsimp only [X_q, Xw]
          rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Function.comp_apply,
            hsubstW_C]
          dsimp only [substW_mv]
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C,
            monomialSubst_C]
        have hmat : (U_q * J_n * D_tilde * X_q * D_tilde' * J_m * V_q).map substW =
            Uw * antiDiagMatrix (Polynomial R₀) n * Dw * Xw * Dw' *
              antiDiagMatrix (Polynomial R₀) m * Vw := by
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
            Matrix.map_mul, hUw, hJn, hDw, hXw, hDw', hJm, hVw]
        have hij := congrFun (congrFun hmat ij.1) ij.2
        rw [Matrix.map_apply] at hij
        exact hij
    rw [hgU_aeval]
    exact congrFun (congrArg DFunLike.coe hcomp) f
  have h_sum_j : h =
      ∑ j ∈ Finset.range (g_U.natDegree + 1),
        substW_mv (g_U.coeff j) * Polynomial.X ^ (j * z_v) := by
    rw [← hsubst_eq]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g_U, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, hsubstW_C, hsubstW_X, ← pow_mul, mul_comm z_v j]
  have hh_deg : h.natDegree ≤ isoWdegBound n m f.totalDegree := by
    rw [h_sum_j]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    have hjle : j ≤ g_U.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 := hsubstW_mv_deg j
    have h2 : (Polynomial.X ^ (j * z_v) : Polynomial R₀).natDegree ≤ j * z_v :=
      Polynomial.natDegree_X_pow_le _
    calc (substW_mv (g_U.coeff j)).natDegree + (Polynomial.X ^ (j * z_v) : Polynomial R₀).natDegree
        ≤ K * M + j * z_v := Nat.add_le_add h1 h2
      _ ≤ K * M + g_U.natDegree * z_v := Nat.add_le_add_left (Nat.mul_le_mul_right _ hjle) _
      _ ≤ K * M + (f.totalDegree * (n + m)) * z_v :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hgU_vdeg) _
      _ = isoWdegBound n m f.totalDegree := by dsimp [isoWdegBound, K, M, z_v, ℓ]; ring
  let i₀ : ℕ := d_min * z_v + wdeg₀
  have hi₀_coeff : h.coeff i₀ =
      MvPolynomial.C c * bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm) := by
    have hd_min_le_gU : d_min ≤ g_U.natDegree := Polynomial.le_natDegree_of_ne_zero hgU_ne
    have hfinset_coeff : ∀ (s : Finset ℕ) (φ : ℕ → Polynomial R₀),
        (∑ j ∈ s, φ j).coeff i₀ = ∑ j ∈ s, (φ j).coeff i₀ := by
      intro s φ
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    rw [h_sum_j, hfinset_coeff, Finset.sum_eq_single d_min]
    · rw [Polynomial.coeff_mul_X_pow']
      have hle : d_min * z_v ≤ i₀ := Nat.le_add_right _ _
      simp only [hle, ↓reduceIte, i₀, Nat.add_sub_cancel_left]
      change (monomialSubst z_fin q_fin).coeff wdeg₀ = _
      rw [hν₀_coeff, hq_coeff_eq, hcoeff_μ₀]
    · intro j _ hj_ne
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · simp [hgU_lt j hlt]
      · rw [Polynomial.coeff_mul_X_pow']
        split_ifs with hle
        · exfalso
          have hge : (d_min + 1) * z_v ≤ j * z_v := Nat.mul_le_mul_right z_v hgt
          have hexp : (d_min + 1) * z_v = d_min * z_v + (K * M + 1) := by ring
          omega
        · rfl
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hd_min_le_gU)) hnot
  have hi₀_le : i₀ ≤ h.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hi₀_coeff]
    have hca : MvPolynomial.C c ≠ (0 : R₀) := fun h0 ↦ hc_ne (MvPolynomial.C_eq_zero.1 h0)
    exact mul_ne_zero hca (bideterminant_canonical_ne_zero F hn hm)
  exact ⟨z, z_v, i₀, c, σ, hn, hm, fun t ↦ hz_fin (eFin t), le_rfl, hc_ne, hrσ, hcardσ,
    hh_deg, hi₀_le, hi₀_coeff⟩

/-! ### Theorem 42: Depth-3 oracle circuit computing a canonical bideterminant -/

/-- **Theorem 42**: let `f ∈ I_{n, m, r}^{det}` be a nonzero polynomial of degree `d` over a field
`F` with `|F| ≥ 100 * (d + 1)^3 * ((n + 1)^3 + (m + 1)^3)` (which is `O(d^3 (n^3 + m^3))` and
exceeds `d_w + 1`). Then there exists a `depth3AffineOracleCircuit` `C` with `f`-oracle gates
computing `(K_σ | K_σ)(X)` where `σ₁ ≥ r` and `|σ| ≤ d`, such that:
* `C.depth ≤ 3` and `C.TopGateIsAdd`;
* `C.totalSize ≤ (isoWdegBound n m d + 1) * ((n * m)^2 + 2 * n * m + 2) + 1`;
* `C.nonInputSize ≤ (isoWdegBound n m d + 1) * (2 * n * m + 2) + 1 = O(n m d^3 (n^3 + m^3))`. -/
theorem theorem_42_isolate_canonical_bideterminant (F : Type*) [Field F] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal F (Fin n) (Fin m) (Fin r))
    (hF : ((100 * (f.totalDegree + 1) ^ 3 * ((n + 1) ^ 3 + (m + 1) ^ 3) : ℕ) : ℕ∞) ≤
      ENat.card F) :
    let f_flat : MvPolynomial (Fin (n * m)) F := f.rename finProdFinEquiv
    ∃ (N : ℕ) (topWeights : Fin N → F)
      (coeffs : Fin N → Fin (n * m) → Fin (n * m) → F)
      (consts : Fin N → Fin (n * m) → F)
      (σ : YoungDiagram) (hn : σ.rowLen 0 ≤ n) (hm : σ.rowLen 0 ≤ m),
      r ≤ σ.rowLen 0 ∧ σ.card ≤ f.totalDegree ∧
      N = isoWdegBound n m f.totalDegree + 1 ∧
      let C := depth3AffineOracleCircuit topWeights coeffs consts
      C.computePoly f_flat =
        (bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm)).rename
          finProdFinEquiv ∧
      C.depth ≤ 3 ∧
      C.TopGateIsAdd ∧
      C.totalSize ≤ (isoWdegBound n m f.totalDegree + 1) *
        (n * m * (n * m) + 2 * (n * m) + 2) + 1 ∧
      C.nonInputSize ≤ (isoWdegBound n m f.totalDegree + 1) * (2 * (n * m) + 2) + 1 := by
  classical
  intro f_flat
  obtain ⟨z, z_v, i₀, c, σ, hn, hm, _, _, hc_ne, hrσ, hcardσ, hh_deg, _, hi₀_coeff⟩ :=
    lemma_41_isolation_poly F hf0 hfI
  let D_w := isoWdegBound n m f.totalDegree
  have hF_dw : ((D_w + 1 : ℕ) : ℕ∞) ≤ ENat.card F :=
    le_trans (by exact_mod_cast isoWdegBound_add_one_le n m f.totalDegree) hF
  obtain ⟨pts, hinj⟩ := exists_inj_fin_of_le_enatCard hF_dw
  let R₀ := MvPolynomial (Fin n × Fin m) F
  let Uw : Matrix (Fin n) (Fin n) (Polynomial R₀) :=
    unitriangularMatrix n (fun p ↦ Polynomial.X ^ z (Sum.inl (Sum.inl p)))
  let Vw : Matrix (Fin m) (Fin m) (Polynomial R₀) :=
    (unitriangularMatrix m (fun q ↦ Polynomial.X ^ z (Sum.inl (Sum.inr q))))ᵀ
  let Dw : Matrix (Fin n) (Fin n) (Polynomial R₀) :=
    Matrix.diagonal fun i : Fin n ↦
      Polynomial.X ^ (z (Sum.inr (Sum.inl i)) + (i.val + 1) * z_v)
  let Dw' : Matrix (Fin m) (Fin m) (Polynomial R₀) :=
    Matrix.diagonal fun j : Fin m ↦
      Polynomial.X ^ (z (Sum.inr (Sum.inr j)) + (j.val + 1) * z_v)
  let Xw : Matrix (Fin n) (Fin m) (Polynomial R₀) :=
    (Matrix.mvPolynomialX (Fin n) (Fin m) F).map Polynomial.C
  let h : Polynomial R₀ := MvPolynomial.aeval (R := F)
    (fun ij : Fin n × Fin m ↦
      (Uw * antiDiagMatrix (Polynomial R₀) n * Dw * Xw * Dw' *
        antiDiagMatrix (Polynomial R₀) m * Vw) ij.1 ij.2) f
  -- Transport `h` from `Polynomial (MvPolynomial (Fin n × Fin m) F)` to
  -- `Polynomial (MvPolynomial (Fin (n * m)) F)`.
  let rFlat : R₀ →+* MvPolynomial (Fin (n * m)) F :=
    (MvPolynomial.rename finProdFinEquiv).toRingHom
  let h_flat : Polynomial (MvPolynomial (Fin (n * m)) F) := h.map rFlat
  have hh_flat_deg : h_flat.natDegree ≤ D_w :=
    (Polynomial.natDegree_map_le).trans hh_deg
  obtain ⟨lam, hlam⟩ := coeff_eq_sum_eval_lagrange pts hinj h_flat hh_flat_deg i₀
  have hcoeff_flat :
      (bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm)).rename
        finProdFinEquiv =
      ∑ a : Fin (D_w + 1), MvPolynomial.C (c⁻¹ * lam a) *
        h_flat.eval (MvPolynomial.C (pts a)) := by
    have hcoeff_lhs : h_flat.coeff i₀ =
        MvPolynomial.C c *
          (bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm)).rename
            finProdFinEquiv := by
      dsimp only [h_flat, rFlat]
      rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hi₀_coeff, map_mul,
        MvPolynomial.rename_C]
    rw [hcoeff_lhs] at hlam
    have hmul := congrArg (MvPolynomial.C c⁻¹ * ·) hlam
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
  -- Evaluate `h_flat` at scalar points `α : F` via explicit linear combinations of matrix entries.
  let L_mat (α : F) : Matrix (Fin n) (Fin n) F :=
    unitriangularMatrix n (fun p ↦ α ^ z (Sum.inl (Sum.inl p))) *
      antiDiagMatrix F n *
      Matrix.diagonal (fun i : Fin n ↦ α ^ (z (Sum.inr (Sum.inl i)) + (i.val + 1) * z_v))
  let R_mat (α : F) : Matrix (Fin m) (Fin m) F :=
    Matrix.diagonal (fun j : Fin m ↦ α ^ (z (Sum.inr (Sum.inr j)) + (j.val + 1) * z_v)) *
      antiDiagMatrix F m *
      (unitriangularMatrix m (fun q ↦ α ^ z (Sum.inl (Sum.inr q))))ᵀ
  let coeffs : Fin (D_w + 1) → Fin (n * m) → Fin (n * m) → F := fun a u v ↦
    let ij := finProdFinEquiv.symm u
    let kl := finProdFinEquiv.symm v
    L_mat (pts a) ij.1 kl.1 * R_mat (pts a) kl.2 ij.2
  have heval_eq : ∀ a : Fin (D_w + 1),
      h_flat.eval (MvPolynomial.C (pts a)) =
      (depth2AffineOracleCircuit (coeffs a) (fun _ ↦ 0)).computePoly f_flat := by
    intro a
    rw [computePoly_depth2AffineOracleCircuit]
    let α := pts a
    let evα : Polynomial R₀ →+* MvPolynomial (Fin (n * m)) F :=
      (Polynomial.evalRingHom (MvPolynomial.C α)).comp (Polynomial.mapRingHom rFlat)
    have hevα_h : evα h = h_flat.eval (MvPolynomial.C α) := by
      simp [evα, h_flat]
    have hcomp_eval :
        evα.comp (MvPolynomial.aeval (R := F)
          (fun ij : Fin n × Fin m ↦
            (Uw * antiDiagMatrix (Polynomial R₀) n * Dw * Xw * Dw' *
              antiDiagMatrix (Polynomial R₀) m * Vw) ij.1 ij.2)).toRingHom =
        ((MvPolynomial.aeval (R := F)
          (fun u : Fin (n * m) ↦ MvPolynomial.C (0 : F) +
            ∑ v : Fin (n * m), MvPolynomial.C (coeffs a u v) * MvPolynomial.X v)).comp
          (MvPolynomial.rename finProdFinEquiv :
            R₀ →ₐ[F] MvPolynomial (Fin (n * m)) F)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r₀
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, AlgHom.comp_apply, MvPolynomial.rename_C]
        rw [IsScalarTower.algebraMap_apply F R₀ (Polynomial R₀), Polynomial.algebraMap_eq,
          MvPolynomial.algebraMap_eq]
        dsimp only [evα, rFlat]
        rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
          Polynomial.coe_evalRingHom, Polynomial.eval_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.algebraMap_eq]
      · intro ij
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, AlgHom.comp_apply, MvPolynomial.rename_X, map_zero, zero_add]
        have hL_ev : (Uw * antiDiagMatrix (Polynomial R₀) n * Dw).map evα =
            (L_mat α).map (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F) := by
          have h1 : Uw.map evα = (unitriangularMatrix n (fun p ↦ α ^ z (Sum.inl (Sum.inl p)))).map
              (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F) := by
            apply Matrix.ext; intro i j
            simp only [Matrix.map_apply, Uw, unitriangularMatrix_apply]
            by_cases hlt : i < j
            · simp [hlt, evα, α]
            · by_cases heq : i = j <;> simp [hlt, heq]
          have h2 : (antiDiagMatrix (Polynomial R₀) n).map evα =
              (antiDiagMatrix F n).map (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F) := by
            apply Matrix.ext; intro i j
            simp only [Matrix.map_apply, antiDiagMatrix_apply]
            split_ifs <;> simp
          have h3 : Dw.map evα = (Matrix.diagonal fun i : Fin n ↦
              α ^ (z (Sum.inr (Sum.inl i)) + (i.val + 1) * z_v)).map
              (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F) := by
            apply Matrix.ext; intro i j
            by_cases hij : i = j
            · subst hij; simp [Dw, evα, α]
            · simp [Dw, Matrix.diagonal_apply_ne _ hij]
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, h1, h2, h3]
        have hR_ev : (Dw' * antiDiagMatrix (Polynomial R₀) m * Vw).map evα =
            (R_mat α).map (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F) := by
          have h1 : Dw'.map evα = (Matrix.diagonal fun j : Fin m ↦
              α ^ (z (Sum.inr (Sum.inr j)) + (j.val + 1) * z_v)).map
              (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F) := by
            apply Matrix.ext; intro i j
            by_cases hij : i = j
            · subst hij; simp [Dw', evα, α]
            · simp [Dw', Matrix.diagonal_apply_ne _ hij]
          have h2 : (antiDiagMatrix (Polynomial R₀) m).map evα =
              (antiDiagMatrix F m).map (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F) := by
            apply Matrix.ext; intro i j
            simp only [Matrix.map_apply, antiDiagMatrix_apply]
            split_ifs <;> simp
          have h3 : Vw.map evα =
              ((unitriangularMatrix m (fun q ↦ α ^ z (Sum.inl (Sum.inr q))))ᵀ).map
              (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F) := by
            apply Matrix.ext; intro i j
            simp only [Matrix.map_apply, Matrix.transpose_apply, Vw, unitriangularMatrix_apply]
            by_cases hlt : j < i
            · simp [hlt, evα, α]
            · by_cases heq : j = i <;> simp [hlt, heq]
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, h1, h2, h3]
        have hX_ev : Xw.map evα =
            Matrix.of fun k l ↦ MvPolynomial.X (finProdFinEquiv (k, l)) := by
          apply Matrix.ext; intro k l
          dsimp only [Xw, Matrix.mvPolynomialX, evα, rFlat]
          rw [Matrix.map_apply, Matrix.map_apply, Matrix.of_apply, RingHom.comp_apply,
            Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_evalRingHom,
            Polynomial.eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
          rfl
        have hassoc :
            Uw * antiDiagMatrix (Polynomial R₀) n * Dw * Xw * Dw' *
              antiDiagMatrix (Polynomial R₀) m * Vw =
            (Uw * antiDiagMatrix (Polynomial R₀) n * Dw) * Xw *
              (Dw' * antiDiagMatrix (Polynomial R₀) m * Vw) := by
          simp only [Matrix.mul_assoc]
        have hmat :
            (Uw * antiDiagMatrix (Polynomial R₀) n * Dw * Xw * Dw' *
              antiDiagMatrix (Polynomial R₀) m * Vw).map evα =
            ((L_mat α).map (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F)) *
              (Matrix.of fun k l ↦ MvPolynomial.X (finProdFinEquiv (k, l))) *
              ((R_mat α).map (MvPolynomial.C : F →+* MvPolynomial (Fin (n * m)) F)) := by
          rw [hassoc, Matrix.map_mul, Matrix.map_mul, hL_ev, hX_ev, hR_ev]
        have hij_entry := congrFun (congrFun hmat ij.1) ij.2
        rw [Matrix.map_apply] at hij_entry
        rw [hij_entry]
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Finset.sum_mul]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [coeffs, finProdFinEquiv.symm_apply_apply, map_mul]
        ring
    rw [← hevα_h]
    exact congrFun (congrArg DFunLike.coe hcomp_eval) f
  refine ⟨D_w + 1, fun a ↦ c⁻¹ * lam a, coeffs, fun _ _ ↦ 0, σ, hn, hm, hrσ, hcardσ, rfl, ?_,
    depth_depth3AffineOracleCircuit _ _ _, topGateIsAdd_depth3AffineOracleCircuit _ _ _, ?_, ?_⟩
  · rw [computePoly_depth3AffineOracleCircuit, hcoeff_flat]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [heval_eq a, computePoly_depth2AffineOracleCircuit]
  · rw [totalSize_depth3AffineOracleCircuit]
  · exact nonInputSize_depth3AffineOracleCircuit_le _ _ _

attribute [nolint defsWithUnderscore]
  isoWdegBound quadUnitriangularEquiv

end Papers.lipics_itcs_2026_49
