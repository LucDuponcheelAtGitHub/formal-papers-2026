module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the commutation of
   variation and differentiation in nonholonomic Systems: A Chetaev-based approach",
   arXiv:2602.03869 (v1), https://arxiv.org/abs/2602.03869. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03869.ObstructionTensor
public import TauCeti.LinearAlgebra.Matrix.Minor

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Special Cases of the Obstruction Tensor: Integrability and `κ = 1, 2, n - 1`

Formalization of Section 3.1 (exact constraints, constraints admitting an integrating factor and
the closure identity `\eqref{ccgint}`, and explicit formulas for `κ = 1`, `κ = 2`, and
`κ = n - 1`) of Federico Talamucci, *"On the commutation of variation and differentiation in
nonholonomic Systems: A Chetaev-based approach"* (`arXiv:2602.03869v1`).

## Main declarations

- **Exactness and integrating-factor closure (Sections 3.1.1 & 3.1.2)**:
  `Papers.arxiv_2602_03869.exact_pfaffian_obstruction_zero`,
  `Papers.arxiv_2602_03869.integrating_factor_closure_necessary`,
  `Papers.arxiv_2602_03869.integrating_factor_closure_obstruction_zero`,
  `Papers.arxiv_2602_03869.integrating_factor_pfaffian_obstruction_zero`.
- **Explicit formulas for `κ = 1`, `κ = 2`, and codimension one `κ = n - 1` (Section 3.1.3)**:
  `Papers.arxiv_2602_03869.obstruction_k1_formula`,
  `Papers.arxiv_2602_03869.obstruction_k2_formula`,
  `Papers.arxiv_2602_03869.obstruction_codim_one_zero`.

## Source correspondence

* `derlagrarxiv.tex` (`arXiv:2602.03869v1`):
  - Section 3.1.1 (Eq. at L489): `exact_pfaffian_obstruction_zero`.
  - Section 3.1.2 (`\label{ccgint}` and expansion at L506–516):
    `integrating_factor_closure_necessary`, `integrating_factor_closure_obstruction_zero`,
    `integrating_factor_pfaffian_obstruction_zero`.
  - Section 3.1.3 (`\label{muk1}`, `κ = n - 1`):
    `obstruction_k1_formula`, `obstruction_k2_formula`, `obstruction_codim_one_zero`.

## Formalization Notes

None in the general formulas proved here; see `README.md#formalization-notes` for Examples 1
and 4 in `Papers/arxiv_2602_03869/Examples.lean`.
-/

public section

namespace Papers.arxiv_2602_03869

open Filter Finset Matrix
open scoped Topology

section SpecialCasesSection

variable {κ n : ℕ}

private theorem sum_fin_prod_split' (f : Fin κ → Fin κ → ℝ) :
    (∑ r : Fin κ, ∑ s : Fin κ, f r s) =
      (∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, (f r s + f s r)) + ∑ r : Fin κ, f r r := by
  rw [show (∑ r : Fin κ, ∑ s : Fin κ, f r s) = ∑ r : Fin κ, ∑ s : Fin κ,
      ((if r < s then f r s else 0) + (if r = s then f r s else 0) +
        (if s < r then f r s else 0)) from
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rcases lt_trichotomy r s with h | rfl | h
      · simp [h, h.ne, lt_asymm h]
      · simp
      · simp [h, h.ne', lt_asymm h]]
  simp only [Finset.sum_add_distrib]
  rw [show (∑ r : Fin κ, ∑ s : Fin κ, if r < s then f r s else 0) =
      ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, f r s from
    Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_filter]; congr 1; ext s; simp,
    show (∑ r : Fin κ, ∑ s : Fin κ, if r = s then f r s else 0) = ∑ r : Fin κ, f r r from
    Finset.sum_congr rfl fun r _ ↦ (Finset.sum_eq_single r
      (fun s _ hsr ↦ by simp [hsr.symm]) (fun hr ↦ absurd (Finset.mem_univ r) hr)).trans (by simp),
    show (∑ r : Fin κ, ∑ s : Fin κ, if s < r then f r s else 0) =
      ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, f s r from by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_filter]; congr 1; ext s; simp,
    add_right_comm, ← Finset.sum_add_distrib]

private theorem submatrix_updateCol
    (M : Matrix (Fin κ) (Fin n) ℝ) (idx : Fin κ → Fin n) (r : Fin κ) (k : Fin n) :
    (M.submatrix id idx).updateCol r (fun ν ↦ M ν k) =
      M.submatrix id (Function.update idx r k) := by
  ext ν p
  rcases eq_or_ne p r with rfl | hpr
  · simp
  · simp [hpr]

private theorem coordinateDeriv_pair_comm_of_contDiffAt
    {f : TauCeti.CoordinateSpace n → ℝ} {q : TauCeti.CoordinateSpace n}
    (hf : ContDiffAt ℝ 2 f q) (i j : Fin n) :
    TauCeti.coordinateDeriv [i, j] f q = TauCeti.coordinateDeriv [j, i] f q := by
  have hsymm : IsSymmSndFDerivAt ℝ f q := hf.isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hclm : ∀ p m : Fin n,
      TauCeti.coordinateDeriv [p, m] f q =
        fderiv ℝ (fderiv ℝ f) q (EuclideanSpace.single p 1) (EuclideanSpace.single m 1) := by
    intro p m
    have hcd : TauCeti.coordinateDeriv [m] f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single m 1) :=
      funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    rw [TauCeti.coordinateDeriv_cons, hcd, fderiv_clm_apply hdiff (differentiableAt_const _)]; simp
  rw [hclm i j, hclm j i]; exact hsymm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- **Section 3.1.1 (Exact constraints)**: if `a_ν(z) = ∇f_ν(z)` near `q` with `f_ν ∈ C²`, then
`μ^(ν)_{i, j}(q) = 0` identically. -/
theorem exact_pfaffian_obstruction_zero
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (ν : Fin κ)
    (f : TauCeti.CoordinateSpace n → ℝ) (hf : ContDiffAt ℝ 2 f q)
    (hexact : ∀ᶠ z in nhds q, ∀ j : Fin n, a ν z j = TauCeti.coordinateDeriv [j] f z)
    (i j : Fin (n - κ)) :
    chetaevObstruction a hκ q ν i j = 0 := by
  have hcurl : ∀ p m : Fin n, curlTensor a ν q p m = 0 := fun p m ↦ by
    have hp : (fun z ↦ a ν z p) =ᶠ[nhds q] TauCeti.coordinateDeriv [p] f := by
      filter_upwards [hexact] with z hz using hz p
    have hm : (fun z ↦ a ν z m) =ᶠ[nhds q] TauCeti.coordinateDeriv [m] f := by
      filter_upwards [hexact] with z hz using hz m
    rw [curlTensor_apply, (hp.coordinateDeriv [m]).eq_of_nhds,
      (hm.coordinateDeriv [p]).eq_of_nhds, ← TauCeti.coordinateDeriv_append,
      ← TauCeti.coordinateDeriv_append]
    exact sub_eq_zero.mpr (coordinateDeriv_pair_comm_of_contDiffAt hf m p)
  simp only [chetaevObstruction_apply, hcurl, zero_mul, sub_self, Finset.sum_const_zero]

/-- **Section 3.1.2 (`\label{ccgint}` necessity)**: if `φ_ν(z) a_{ν, j}(z) = ∂_{q_j} f_ν(z)` near
`q` with `φ_ν ∈ C¹`, `f_ν ∈ C²`, and `φ_ν(q) ≠ 0`, then the integrating-factor closure condition
`φ_ν(q) A^(ν)_{p, m}(q) = a_{ν, m}(q) ∂_{q_p} φ_ν(q) - a_{ν, p}(q) ∂_{q_m} φ_ν(q)` holds. -/
theorem integrating_factor_closure_necessary
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q : TauCeti.CoordinateSpace n) (ν : Fin κ)
    (φ f : TauCeti.CoordinateSpace n → ℝ)
    (hφ : ContDiffAt ℝ 1 φ q) (hf : ContDiffAt ℝ 2 f q) (hφ0 : φ q ≠ 0)
    (hprod : ∀ᶠ z in nhds q, ∀ j : Fin n, φ z * a ν z j = TauCeti.coordinateDeriv [j] f z)
    (p m : Fin n) :
    φ q * curlTensor a ν q p m =
      a ν q m * TauCeti.coordinateDeriv [p] φ q - a ν q p * TauCeti.coordinateDeriv [m] φ q := by
  have hφ_diff : DifferentiableAt ℝ φ q := hφ.differentiableAt one_ne_zero
  have ha_diff : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ a ν z j) q := fun j ↦ by
    have hinv : DifferentiableAt ℝ (fun z ↦ (φ z)⁻¹) q := hφ_diff.inv hφ0
    have hdf : DifferentiableAt ℝ (TauCeti.coordinateDeriv [j] f) q := by
      rw [show TauCeti.coordinateDeriv [j] f =
          fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) from
        funext fun x ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]]
      exact ((hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero
    refine (hinv.mul hdf).congr_of_eventuallyEq ?_
    filter_upwards [hprod, hφ.continuousAt.eventually_ne hφ0] with z hz hφz
    change a ν z j = (φ z)⁻¹ * TauCeti.coordinateDeriv [j] f z
    rw [← hz j, ← mul_assoc, inv_mul_cancel₀ hφz, one_mul]
  have hleib : ∀ r s : Fin n,
      TauCeti.coordinateDeriv [s] (fun z ↦ φ z * a ν z r) q =
        φ q * TauCeti.coordinateDeriv [s] (fun z ↦ a ν z r) q +
          a ν q r * TauCeti.coordinateDeriv [s] φ q := fun r s ↦ by
    simp only [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hmul : fderiv ℝ (fun z ↦ φ z * a ν z r) q =
        φ q • fderiv ℝ (fun z ↦ a ν z r) q + a ν q r • fderiv ℝ φ q :=
      fderiv_mul hφ_diff (ha_diff r)
    rw [hmul]; simp only [add_apply, smul_apply, smul_eq_mul]
  have hcl : TauCeti.coordinateDeriv [m] (fun z ↦ φ z * a ν z p) q =
      TauCeti.coordinateDeriv [p] (fun z ↦ φ z * a ν z m) q := by
    have hp : (fun z ↦ φ z * a ν z p) =ᶠ[nhds q] TauCeti.coordinateDeriv [p] f := by
      filter_upwards [hprod] with z hz using hz p
    have hm : (fun z ↦ φ z * a ν z m) =ᶠ[nhds q] TauCeti.coordinateDeriv [m] f := by
      filter_upwards [hprod] with z hz using hz m
    rw [(hp.coordinateDeriv [m]).eq_of_nhds, (hm.coordinateDeriv [p]).eq_of_nhds,
      ← TauCeti.coordinateDeriv_append, ← TauCeti.coordinateDeriv_append]
    exact coordinateDeriv_pair_comm_of_contDiffAt hf m p
  rw [hleib p m, hleib m p] at hcl
  rw [curlTensor_apply]; linarith

/-- **Section 3.1.2 (`\label{ccgint}` annihilation)**: under the integrating-factor closure
condition `φ_ν A^(ν)_{p, m} = a_{ν, m} ∂_p φ_ν - a_{ν, p} ∂_m φ_ν`, the product
`φ_ν(q) μ^(ν)_{i, j}(q)` vanishes identically. -/
theorem integrating_factor_closure_obstruction_zero
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (ν : Fin κ)
    (φ : TauCeti.CoordinateSpace n → ℝ)
    (hclosed : ∀ p m : Fin n,
      φ q * curlTensor a ν q p m =
        a ν q m * TauCeti.coordinateDeriv [p] φ q - a ν q p * TauCeti.coordinateDeriv [m] φ q)
    (i j : Fin (n - κ)) :
    φ q * chetaevObstruction a hκ q ν i j = 0 := by
  let M := constraintMatrix a q
  let A : Matrix (Fin κ) (Fin κ) ℝ := M.submatrix id (Fin.castLE hκ)
  let c : Fin n → ℝ := fun p ↦ a ν q p
  let d : Fin n → ℝ := fun p ↦ TauCeti.coordinateDeriv [p] φ q
  have hcramer1 : ∀ k : Fin n,
      (∑ r : Fin κ, c (Fin.castLE hκ r) * M.replaceOneMinor hκ r k) = c k * M.leadMinor hκ := by
    intro k; have hmul := congrFun (Matrix.mulVec_cramer A (fun μ ↦ M μ k)) ν
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, show
        (∑ r : Fin κ, A ν r * Matrix.cramer A (fun μ ↦ M μ k) r) =
        ∑ r : Fin κ, c (Fin.castLE hκ r) * M.replaceOneMinor hκ r k from
      Finset.sum_congr rfl fun r _ ↦ by
        rw [replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def,
          Matrix.cramer_apply, submatrix_updateCol]
        simp [A, M, c, constraintMatrix_apply]]
      at hmul
    have hMνk : M ν k = c k := by simp [M, c, constraintMatrix_apply]
    rw [hMνk] at hmul
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, hmul, mul_comm]
  have hcramer2 : ∀ (r : Fin κ) (ℓ m : Fin n),
      c m * M.replaceOneMinor hκ r ℓ - c ℓ * M.replaceOneMinor hκ r m -
        (∑ s ∈ Finset.univ.erase r, c (Fin.castLE hκ s) * M.replaceTwoMinor hκ r s ℓ m) = 0 := by
    intro r ℓ m
    let B : Matrix (Fin κ) (Fin κ) ℝ := A.updateCol r (fun μ ↦ M μ ℓ)
    have hBsub : B = M.submatrix id (Function.update (Fin.castLE hκ) r ℓ) :=
      submatrix_updateCol M (Fin.castLE hκ) r ℓ
    have hmul := congrFun (Matrix.mulVec_cramer B (fun μ ↦ M μ m)) ν
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      show B.det = M.replaceOneMinor hκ r ℓ from by
        rw [replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, hBsub],
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      show B ν r * Matrix.cramer B (fun μ ↦ M μ m) r = c ℓ * M.replaceOneMinor hκ r m from by
        have hBνr : B ν r = c ℓ := by simp [B, M, c, constraintMatrix_apply]
        rw [hBνr, Matrix.cramer_apply, hBsub, submatrix_updateCol, Function.update_idem,
          ← pluckerSubmatrix_def, ← pluckerMinor_def, ← replaceOneMinor_apply],
      show (∑ s ∈ Finset.univ.erase r, B ν s * Matrix.cramer B (fun μ ↦ M μ m) s) =
          ∑ s ∈ Finset.univ.erase r, c (Fin.castLE hκ s) * M.replaceTwoMinor hκ r s ℓ m from
        Finset.sum_congr rfl fun s hs ↦ by
          have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
          have hBνs : B ν s = c (Fin.castLE hκ s) := by
            simp [B, A, M, c, hsr, constraintMatrix_apply]
          rw [hBνs, Matrix.cramer_apply, hBsub, submatrix_updateCol,
            ← pluckerSubmatrix_def, ← pluckerMinor_def, ← replaceTwoMinor_apply]] at hmul
    have hMνm : M ν m = c m := by simp [M, c, constraintMatrix_apply]
    rw [hMνm] at hmul
    linarith
  set ℓ := indIdx hκ i
  set m := indIdx hκ j
  let D2alt : Fin κ → Fin κ → ℝ := fun r s ↦ if r = s then 0 else M.replaceTwoMinor hκ r s ℓ m
  have hD2_skew : ∀ r s : Fin κ, D2alt s r = -D2alt r s := fun r s ↦ by
    rcases eq_or_ne r s with rfl | hrs
    · simp [D2alt]
    · dsimp only [D2alt]
      rw [ite_eq_right hrs.symm, ite_eq_right hrs, M.replaceTwoMinor_swap_pos hκ hrs ℓ m]
  have hdouble :
      (∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
        (c (Fin.castLE hκ s) * d (Fin.castLE hκ r) -
          c (Fin.castLE hκ r) * d (Fin.castLE hκ s)) * M.replaceTwoMinor hκ r s ℓ m) =
      ∑ r : Fin κ, d (Fin.castLE hκ r) *
        ∑ s ∈ Finset.univ.erase r, c (Fin.castLE hκ s) * M.replaceTwoMinor hκ r s ℓ m := by
    let G : Fin κ → Fin κ → ℝ :=
      fun r s ↦ d (Fin.castLE hκ r) * c (Fin.castLE hκ s) * D2alt r s
    have hsplit := sum_fin_prod_split' G
    rw [show (∑ r : Fin κ, G r r) = 0 from Finset.sum_eq_zero fun r _ ↦ by simp [G, D2alt],
      add_zero, show (∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, (G r s + G s r)) =
        ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
          (c (Fin.castLE hκ s) * d (Fin.castLE hκ r) -
            c (Fin.castLE hκ r) * d (Fin.castLE hκ s)) * M.replaceTwoMinor hκ r s ℓ m from
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ by
        have hrs : r ≠ s := (Finset.mem_Ioi.mp hs).ne
        dsimp only [G]; rw [hD2_skew r s]; dsimp only [D2alt]; rw [ite_eq_right hrs]; ring]
      at hsplit
    refine hsplit.symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      show G r r = 0 from by simp [G, D2alt], zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
    dsimp only [G, D2alt]; rw [ite_eq_right hrs]; ring
  rw [chetaevObstruction_apply, mul_sub, mul_sub, Finset.mul_sum]
  have hmul_curl : ∀ (p q' : Fin n) (u : ℝ),
      φ q * (curlTensor a ν q p q' * u) = d p * (c q' * u) - d q' * (c p * u) := fun p q' u ↦ by
    rw [← mul_assoc, hclosed p q']; dsimp only [c, d]; ring
  have hterm1 :
      (∑ x : Fin κ,
        φ q * (curlTensor a ν q (Fin.castLE hκ x) m * M.replaceOneMinor hκ x ℓ -
          curlTensor a ν q (Fin.castLE hκ x) ℓ * M.replaceOneMinor hκ x m)) =
      (∑ x : Fin κ, d (Fin.castLE hκ x) *
          (c m * M.replaceOneMinor hκ x ℓ - c ℓ * M.replaceOneMinor hκ x m)) +
        d ℓ * (∑ x : Fin κ, c (Fin.castLE hκ x) * M.replaceOneMinor hκ x m) -
        d m * (∑ x : Fin κ, c (Fin.castLE hκ x) * M.replaceOneMinor hκ x ℓ) := by
    rw [show (∑ x : Fin κ, d (Fin.castLE hκ x) *
          (c m * M.replaceOneMinor hκ x ℓ - c ℓ * M.replaceOneMinor hκ x m)) =
        (∑ x : Fin κ, d (Fin.castLE hκ x) * (c m * M.replaceOneMinor hκ x ℓ)) -
          ∑ x : Fin κ, d (Fin.castLE hκ x) * (c ℓ * M.replaceOneMinor hκ x m) from by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_sub, hmul_curl, hmul_curl]; ring
  have hterm3 :
      (φ q * ∑ x : Fin κ, ∑ s ∈ Finset.Ioi x,
        curlTensor a ν q (Fin.castLE hκ x) (Fin.castLE hκ s) *
          M.replaceTwoMinor hκ x s ℓ m) =
      ∑ x : Fin κ, d (Fin.castLE hκ x) *
        ∑ s ∈ Finset.univ.erase x, c (Fin.castLE hκ s) * M.replaceTwoMinor hκ x s ℓ m := by
    rw [← hdouble, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hmul_curl]; ring
  change (∑ x : Fin κ,
      φ q * (curlTensor a ν q (Fin.castLE hκ x) m * M.replaceOneMinor hκ x ℓ -
        curlTensor a ν q (Fin.castLE hκ x) ℓ * M.replaceOneMinor hκ x m)) -
    φ q * (curlTensor a ν q ℓ m * M.leadMinor hκ) -
    φ q * ∑ x : Fin κ, ∑ s ∈ Finset.Ioi x,
      curlTensor a ν q (Fin.castLE hκ x) (Fin.castLE hκ s) * M.replaceTwoMinor hκ x s ℓ m = 0
  rw [hterm1, hmul_curl ℓ m _, hterm3, hcramer1 m, hcramer1 ℓ, show
      (∑ x : Fin κ, d (Fin.castLE hκ x) *
          (c m * M.replaceOneMinor hκ x ℓ - c ℓ * M.replaceOneMinor hκ x m)) +
        d ℓ * (c m * M.leadMinor hκ) - d m * (c ℓ * M.leadMinor hκ) -
        (d ℓ * (c m * M.leadMinor hκ) - d m * (c ℓ * M.leadMinor hκ)) -
        ∑ x : Fin κ, d (Fin.castLE hκ x) *
          ∑ s ∈ Finset.univ.erase x, c (Fin.castLE hκ s) * M.replaceTwoMinor hκ x s ℓ m =
      ∑ x : Fin κ, d (Fin.castLE hκ x) *
        (c m * M.replaceOneMinor hκ x ℓ - c ℓ * M.replaceOneMinor hκ x m -
          ∑ s ∈ Finset.univ.erase x, c (Fin.castLE hκ s) * M.replaceTwoMinor hκ x s ℓ m) from by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [hcramer2 x ℓ m, mul_zero]

/-- **Section 3.1.2 (Constraints with an integrating factor)**: when `φ_ν * a_ν = ∇f_ν` near `q`
with `φ_ν ∈ C¹`, `f_ν ∈ C²`, and `φ_ν(q) ≠ 0`, the obstruction tensor vanishes:
`μ^(ν)_{i, j}(q) = 0`. -/
theorem integrating_factor_pfaffian_obstruction_zero
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (ν : Fin κ)
    (φ f : TauCeti.CoordinateSpace n → ℝ)
    (hφ : ContDiffAt ℝ 1 φ q) (hf : ContDiffAt ℝ 2 f q) (hφ0 : φ q ≠ 0)
    (hprod : ∀ᶠ z in nhds q, ∀ j : Fin n, φ z * a ν z j = TauCeti.coordinateDeriv [j] f z)
    (i j : Fin (n - κ)) :
    chetaevObstruction a hκ q ν i j = 0 :=
  (mul_eq_zero.mp (integrating_factor_closure_obstruction_zero a hκ q ν φ
    (integrating_factor_closure_necessary a q ν φ f hφ hf hφ0 hprod) i j)).resolve_left hφ0

/-- **Section 3.1.3 (`κ = 1` formula)**: for a single linear constraint (`κ = 1`,
`1 ≤ n`), `μ^(0)_{i, j}(q) = -A^(0)_{0, 1+i} a_{0, 1+j} + A^(0)_{0, 1+j} a_{0, 1+i} -`
`A^(0)_{1+i, 1+j} a_{0, 0}`. -/
theorem obstruction_k1_formula {n : ℕ}
    (a : Fin 1 → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (h1 : 1 ≤ n) (q : TauCeti.CoordinateSpace n) (i j : Fin (n - 1)) :
    chetaevObstruction a h1 q 0 i j =
      -curlTensor a 0 q ⟨0, by omega⟩ (indIdx h1 i) * a 0 q (indIdx h1 j) +
        curlTensor a 0 q ⟨0, by omega⟩ (indIdx h1 j) * a 0 q (indIdx h1 i) -
        curlTensor a 0 q (indIdx h1 i) (indIdx h1 j) * a 0 q ⟨0, by omega⟩ := by
  rw [chetaevObstruction_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  have hlead : Fin.castLE h1 0 = ⟨0, by omega⟩ := Fin.ext rfl
  have hD : (constraintMatrix a q).leadMinor h1 = a 0 q ⟨0, by omega⟩ := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_one]
    simp [constraintMatrix_apply, hlead]
  have hD1 : ∀ k : Fin n, (constraintMatrix a q).replaceOneMinor h1 0 k = a 0 q k := fun k ↦ by
    rw [replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_one]
    simp [constraintMatrix_apply]
  have hsum0 : (∑ s ∈ Finset.Ioi (0 : Fin 1),
      curlTensor a 0 q (Fin.castLE h1 0) (Fin.castLE h1 s) *
        (constraintMatrix a q).replaceTwoMinor h1 0 s (indIdx h1 i) (indIdx h1 j)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    fin_cases s
    simp at hs
  rw [hsum0, hlead, hD, hD1, hD1, sub_zero]
  ring

/-- **Section 3.1.3 (`κ = 2` formula)**: for `κ = 2`
(`2 ≤ n`), each obstruction entry `μ^(ν)_{i, j}(q)` expands into six `2 × 2` minor terms
`(constraintMatrix a q).pairMinor (0, 1) (α, β)`. -/
theorem obstruction_k2_formula {n : ℕ}
    (a : Fin 2 → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (h2 : 2 ≤ n) (q : TauCeti.CoordinateSpace n) (ν : Fin 2) (i j : Fin (n - 2)) :
    chetaevObstruction a h2 q ν i j =
      curlTensor a ν q ⟨0, by omega⟩ (indIdx h2 j) *
          (constraintMatrix a q).pairMinor (0, 1) (indIdx h2 i, ⟨1, by omega⟩) -
        curlTensor a ν q ⟨0, by omega⟩ (indIdx h2 i) *
          (constraintMatrix a q).pairMinor (0, 1) (indIdx h2 j, ⟨1, by omega⟩) +
        curlTensor a ν q ⟨1, by omega⟩ (indIdx h2 j) *
          (constraintMatrix a q).pairMinor (0, 1) (⟨0, by omega⟩, indIdx h2 i) -
        curlTensor a ν q ⟨1, by omega⟩ (indIdx h2 i) *
          (constraintMatrix a q).pairMinor (0, 1) (⟨0, by omega⟩, indIdx h2 j) -
        curlTensor a ν q (indIdx h2 i) (indIdx h2 j) *
          (constraintMatrix a q).pairMinor (0, 1) (⟨0, by omega⟩, ⟨1, by omega⟩) -
        curlTensor a ν q ⟨0, by omega⟩ ⟨1, by omega⟩ *
          (constraintMatrix a q).pairMinor (0, 1) (indIdx h2 i, indIdx h2 j) := by
  rw [chetaevObstruction_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsum0 : (∑ s ∈ Finset.Ioi (0 : Fin 2),
      curlTensor a ν q (Fin.castLE h2 0) (Fin.castLE h2 s) *
        (constraintMatrix a q).replaceTwoMinor h2 0 s (indIdx h2 i) (indIdx h2 j)) =
      curlTensor a ν q (Fin.castLE h2 0) (Fin.castLE h2 1) *
        (constraintMatrix a q).replaceTwoMinor h2 0 1 (indIdx h2 i) (indIdx h2 j) := by
    refine Finset.sum_eq_single 1 ?_ ?_
    · intro s hs hs1
      fin_cases s
      · simp at hs
      · exact absurd rfl hs1
    · intro h1; exact absurd (by decide : (1 : Fin 2) ∈ Finset.Ioi 0) h1
  have hsum1 : (∑ s ∈ Finset.Ioi (1 : Fin 2),
      curlTensor a ν q (Fin.castLE h2 1) (Fin.castLE h2 s) *
        (constraintMatrix a q).replaceTwoMinor h2 1 s (indIdx h2 i) (indIdx h2 j)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    fin_cases s <;> simp at hs
  rw [hsum0, hsum1, add_zero]
  have hlead0 : Fin.castLE h2 0 = ⟨0, by omega⟩ := Fin.ext rfl
  have hlead1 : Fin.castLE h2 1 = ⟨1, by omega⟩ := Fin.ext rfl
  have hD : (constraintMatrix a q).leadMinor h2 =
      (constraintMatrix a q).pairMinor (0, 1) (⟨0, by omega⟩, ⟨1, by omega⟩) := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two,
      Matrix.pairMinor_eq]
    simp [constraintMatrix_apply, hlead0, hlead1]
  have hD1 : ∀ k : Fin n, (constraintMatrix a q).replaceOneMinor h2 0 k =
      (constraintMatrix a q).pairMinor (0, 1) (k, ⟨1, by omega⟩) := fun k ↦ by
    rw [replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two,
      Matrix.pairMinor_eq]
    simp [constraintMatrix_apply, hlead1]
  have hD2 : ∀ k : Fin n, (constraintMatrix a q).replaceOneMinor h2 1 k =
      (constraintMatrix a q).pairMinor (0, 1) (⟨0, by omega⟩, k) := fun k ↦ by
    rw [replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two,
      Matrix.pairMinor_eq]
    simp [constraintMatrix_apply, hlead0]
  have hD12 : ∀ ℓ m : Fin n, (constraintMatrix a q).replaceTwoMinor h2 0 1 ℓ m =
      (constraintMatrix a q).pairMinor (0, 1) (ℓ, m) := fun ℓ m ↦ by
    rw [replaceTwoMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two,
      Matrix.pairMinor_eq]
    simp [constraintMatrix_apply]
  rw [hlead0, hlead1, hD, hD1, hD1, hD2, hD2, hD12]
  ring

/-- **Section 3.1.3 (`κ = n - 1` codimension-one case)**: when `n = κ + 1`, `Fin (n - κ)` is a
subsingleton, so `μ^(ν)_{i, j}(q) = 0` identically for all `a, q, ν, i, j`. -/
theorem obstruction_codim_one_zero
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (hcodim : n = κ + 1) (q : TauCeti.CoordinateSpace n)
    (ν : Fin κ) (i j : Fin (n - κ)) :
    chetaevObstruction a hκ q ν i j = 0 := by
  have hsub : Subsingleton (Fin (n - κ)) := Fin.subsingleton_iff_le_one.mpr (by omega)
  obtain rfl : i = j := Subsingleton.elim i j
  exact obstruction_diag a hκ q ν i

end SpecialCasesSection

end Papers.arxiv_2602_03869
