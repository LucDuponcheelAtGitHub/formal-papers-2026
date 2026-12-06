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

public import Papers.arxiv_2602_03869.CurlGeometry
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Frobenius Integrability Comparison and Dynamic Compensation

Formalization of Section 5 (`Comparative analysis: condition (fp) vs. Frobenius integrability` and
`Dynamic compensation in nonholonomic systems`) of Federico Talamucci, *"On the commutation of
variation and differentiation in nonholonomic Systems: A Chetaev-based approach"*
(`arXiv:2602.03869v1`).

## Main declarations

- **Graph basis of the velocity kernel distribution and Frobenius Lie-bracket equivalence**:
  `Papers.arxiv_2602_03869.graphBasisVec`,
  `Papers.arxiv_2602_03869.graphBasisVec_apply_castLE`,
  `Papers.arxiv_2602_03869.graphBasisVec_apply_indIdx`,
  `Papers.arxiv_2602_03869.isAdmissibleVelocity_graphBasisVec`,
  `Papers.arxiv_2602_03869.mem_span_graphBasisVec_iff_isAdmissibleVelocity`,
  `Papers.arxiv_2602_03869.lieBracket_graphBasisVec_apply_indIdx`,
  `Papers.arxiv_2602_03869.lieBracket_graphBasisVec_apply_castLE`,
  `Papers.arxiv_2602_03869.lieBracket_graphBasisVec_mem_span_iff_eq_zero`,
  `Papers.arxiv_2602_03869.lead_mul_lieBracket_eq_neg_obstruction`,
  `Papers.arxiv_2602_03869.frobenius_involutivity_iff_obstruction_zero`,
  `Papers.arxiv_2602_03869.k1_chetaev_iff_frobenius_involutive`.
- **Multi-constraint dynamic compensation**:
  `Papers.arxiv_2602_03869.dynamicCompensation4Covector`,
  `Papers.arxiv_2602_03869.dynamic_compensation_exists`.

## Source correspondence

* `derlagrarxiv.tex` (`arXiv:2602.03869v1`):
  - Section 5 (`Comparative analysis: condition (fp) vs. Frobenius integrability`,
    L880–889): `graphBasisVec`, `isAdmissibleVelocity_graphBasisVec`,
    `mem_span_graphBasisVec_iff_isAdmissibleVelocity`, `lieBracket_graphBasisVec_apply_indIdx`,
    `lieBracket_graphBasisVec_apply_castLE`, `lieBracket_graphBasisVec_mem_span_iff_eq_zero`,
    `lead_mul_lieBracket_eq_neg_obstruction`, `frobenius_involutivity_iff_obstruction_zero`,
    `k1_chetaev_iff_frobenius_involutive`.
  - Section 5 (`\subsubsection*{Dynamic compensation in nonholonomic systems}`, L890–894):
    `dynamicCompensation4Covector`, `dynamic_compensation_exists`.

## Formalization Notes

* Section 5 (L885–888): when `κ > 1` and `D(q) ≠ 0`, condition `\eqref{fp}` (`μ^(ν)_{i, j}(q) = 0`
  for all `ν, i, j`) does not require individual-constraint integrability (`μ^(ν, single) = 0`) nor
  involutivity of the normal covector span `span {a₁, …, a_κ}` (`dynamic_compensation_exists`),
  whereas it *is* equivalent to Frobenius involutivity of the constrained velocity kernel
  distribution `ker M(q) = (span {a₁, …, a_κ})ᗮ` (`frobenius_involutivity_iff_obstruction_zero`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_03869

open Filter Finset Matrix
open scoped Topology

section FrobeniusAndCompensationSection

variable {κ n : ℕ}

/-- Graph basis vector field `u^(i)(q) = ∑_r α_{r, i}(q) e_r + e_{κ + i}` spanning the constrained
velocity distribution `ker M(q)` when `D(q) ≠ 0`. -/
noncomputable def graphBasisVec
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (i : Fin (n - κ)) :
    TauCeti.CoordinateSpace n :=
  (∑ r : Fin κ, solvedSlope a hκ q r i • EuclideanSpace.single (Fin.castLE hκ r) (1 : ℝ)) +
    EuclideanSpace.single (indIdx hκ i) (1 : ℝ)

/-- Definitional formula for `graphBasisVec`. -/
theorem graphBasisVec_def
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (i : Fin (n - κ)) :
    graphBasisVec a hκ q i =
      (∑ r : Fin κ, solvedSlope a hκ q r i • EuclideanSpace.single (Fin.castLE hκ r) (1 : ℝ)) +
        EuclideanSpace.single (indIdx hκ i) (1 : ℝ) := by rfl

/-- Evaluation of `graphBasisVec` at a dependent coordinate index `Fin.castLE hκ r`. -/
@[simp, grind =]
theorem graphBasisVec_apply_castLE
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (i : Fin (n - κ)) (r : Fin κ) :
    graphBasisVec a hκ q i (Fin.castLE hκ r) = solvedSlope a hκ q r i := by
  rw [graphBasisVec_def]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  have hne : Fin.castLE hκ r ≠ indIdx hκ i := castLE_ne_indIdx hκ r i
  simp only [hne, ↓reduceIte, add_zero]
  rw [Finset.sum_eq_single r
    (fun s _ hsr ↦ by
      have hns : Fin.castLE hκ r ≠ Fin.castLE hκ s := fun h ↦
        hsr (Fin.ext (by simpa using congrArg Fin.val h.symm))
      simp [hns])
    (fun hr ↦ absurd (Finset.mem_univ r) hr)]
  simp

/-- Evaluation of `graphBasisVec` at an independent coordinate index `indIdx hκ m`. -/
@[simp, grind =]
theorem graphBasisVec_apply_indIdx
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n) (i m : Fin (n - κ)) :
    graphBasisVec a hκ q i (indIdx hκ m) = if m = i then 1 else 0 := by
  rw [graphBasisVec_def]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  have hsum : (∑ r : Fin κ, solvedSlope a hκ q r i *
      if indIdx hκ m = Fin.castLE hκ r then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hne : indIdx hκ m ≠ Fin.castLE hκ r := (castLE_ne_indIdx hκ r m).symm
      simp [hne]
  rw [hsum, zero_add]
  by_cases hmi : m = i
  · subst hmi; simp
  · have hne : indIdx hκ m ≠ indIdx hκ i := fun h ↦ hmi (indIdx_injective hκ h)
    simp [hmi, hne]

private theorem differentiableAt_det_matrix {m : ℕ}
    (M : TauCeti.CoordinateSpace n → Matrix (Fin m) (Fin m) ℝ)
    (q : TauCeti.CoordinateSpace n)
    (hM : ∀ r c : Fin m, DifferentiableAt ℝ (fun x ↦ M x r c) q) :
    DifferentiableAt ℝ (fun x ↦ (M x).det) q := by
  have hprod : ∀ (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)),
      DifferentiableAt ℝ (fun x ↦ ∏ r ∈ S, M x (σ r) r) q := by
    intro σ S
    induction S using Finset.induction_on with
    | empty => exact differentiableAt_const (1 : ℝ)
    | insert r S hrs ih =>
      simp_rw [Finset.prod_insert hrs]
      exact (hM (σ r) r).mul ih
  have hdet : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin m, M x (σ r) r := by
    ext x
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_const _).mul (hprod σ Finset.univ)

private theorem differentiableAt_solvedSlope
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (ha : ∀ (μ : Fin κ) (k : Fin n), DifferentiableAt ℝ (fun x ↦ a μ x k) q)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (s : Fin κ) (j : Fin (n - κ)) :
    DifferentiableAt ℝ (fun x ↦ solvedSlope a hκ x s j) q := by
  have hnum : DifferentiableAt ℝ
      (fun x ↦ -(constraintMatrix a x).replaceOneMinor hκ s (indIdx hκ j)) q := by
    refine DifferentiableAt.neg ?_
    simp_rw [replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def]
    exact differentiableAt_det_matrix _ q fun r c ↦ by
      simpa only [submatrix_apply, id_eq, constraintMatrix_apply] using ha r _
  have hden : DifferentiableAt ℝ (fun x ↦ (constraintMatrix a x).leadMinor hκ) q := by
    simp_rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def]
    exact differentiableAt_det_matrix _ q fun r c ↦ by
      simpa only [submatrix_apply, id_eq, constraintMatrix_apply] using ha r _
  have heq : (fun x ↦ solvedSlope a hκ x s j) =
      fun x ↦ (-(constraintMatrix a x).replaceOneMinor hκ s (indIdx hκ j)) *
        ((constraintMatrix a x).leadMinor hκ)⁻¹ :=
    funext fun x ↦ (solvedSlope_apply a hκ x s j).trans (div_eq_mul_inv _ _)
  rw [heq]
  exact hnum.mul (hden.inv hD)

private theorem differentiableAt_graphBasisVec
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (ha : ∀ (μ : Fin κ) (k : Fin n), DifferentiableAt ℝ (fun x ↦ a μ x k) q)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0) (i : Fin (n - κ)) :
    DifferentiableAt ℝ (fun x ↦ graphBasisVec a hκ x i) q := by
  have hfun : (fun x ↦ graphBasisVec a hκ x i) =
      fun x ↦ (∑ r : Fin κ, solvedSlope a hκ x r i •
        EuclideanSpace.single (Fin.castLE hκ r) (1 : ℝ)) +
        EuclideanSpace.single (indIdx hκ i) (1 : ℝ) :=
    funext fun x ↦ graphBasisVec_def a hκ x i
  rw [hfun]
  exact (DifferentiableAt.fun_sum fun r _ ↦
    (differentiableAt_solvedSlope a hκ q ha hD r i).smul_const _).add (differentiableAt_const _)

private lemma fderiv_coord_space_apply
    (V : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q w : TauCeti.CoordinateSpace n)
    (hV : ∀ k : Fin n, DifferentiableAt ℝ (fun x ↦ V x k) q) (k : Fin n) :
    (fderiv ℝ V q w) k = fderiv ℝ (fun x ↦ V x k) q w := by
  have hVeq : V = fun x ↦ ∑ m : Fin n, V x m • EuclideanSpace.single m (1 : ℝ) := by
    ext x j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have hVdiff : DifferentiableAt ℝ V q := by
    rw [hVeq]
    exact DifferentiableAt.fun_sum fun m _ ↦ (hV m).smul_const _
  have hcomp : HasFDerivAt (fun x ↦ V x k)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) k).comp (fderiv ℝ V q)) q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) k).hasFDerivAt.comp q hVdiff.hasFDerivAt
  exact congrArg (fun L : TauCeti.CoordinateSpace n →L[ℝ] ℝ ↦ L w) hcomp.fderiv.symm

private theorem solvedSlope_defining_rel
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (x : TauCeti.CoordinateSpace n)
    (hDx : (constraintMatrix a x).leadMinor hκ ≠ 0)
    (μ : Fin κ) (j : Fin (n - κ)) :
    (∑ s : Fin κ, a μ x (Fin.castLE hκ s) * solvedSlope a hκ x s j) +
      a μ x (indIdx hκ j) = 0 := by
  let A : Matrix (Fin κ) (Fin κ) ℝ := (constraintMatrix a x).submatrix id (Fin.castLE hκ)
  have hmul := congrFun (Matrix.mulVec_cramer A (fun ν ↦ (constraintMatrix a x) ν (indIdx hκ j))) μ
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmul
  have hcram : ∀ s : Fin κ,
      Matrix.cramer A (fun ν ↦ (constraintMatrix a x) ν (indIdx hκ j)) s =
        (constraintMatrix a x).replaceOneMinor hκ s (indIdx hκ j) := fun s ↦ by
    rw [Matrix.cramer_apply, replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def]
    congr 1; ext ν r
    rcases eq_or_ne r s with rfl | hrs
    · simp [A, constraintMatrix_apply]
    · simp [A, hrs, constraintMatrix_apply]
  simp_rw [hcram] at hmul
  have hAdet : A.det = (constraintMatrix a x).leadMinor hκ := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def]
  have hAent : ∀ s : Fin κ, A μ s = a μ x (Fin.castLE hκ s) := fun s ↦ by
    simp [A, constraintMatrix_apply]
  have hcent : (constraintMatrix a x) μ (indIdx hκ j) = a μ x (indIdx hκ j) := by
    rw [constraintMatrix_apply]
  simp_rw [hAent, hAdet, hcent] at hmul
  have hD_inv : ((constraintMatrix a x).leadMinor hκ)⁻¹ *
      (constraintMatrix a x).leadMinor hκ = 1 := inv_mul_cancel₀ hDx
  calc (∑ s : Fin κ, a μ x (Fin.castLE hκ s) * solvedSlope a hκ x s j) + a μ x (indIdx hκ j)
      = -((constraintMatrix a x).leadMinor hκ)⁻¹ *
          (∑ s : Fin κ, a μ x (Fin.castLE hκ s) *
            (constraintMatrix a x).replaceOneMinor hκ s (indIdx hκ j)) +
          a μ x (indIdx hκ j) := by
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [solvedSlope_apply]; ring
    _ = -((constraintMatrix a x).leadMinor hκ)⁻¹ *
          ((constraintMatrix a x).leadMinor hκ * a μ x (indIdx hκ j)) +
          a μ x (indIdx hκ j) := by rw [hmul]
    _ = (-((constraintMatrix a x).leadMinor hκ)⁻¹ *
          (constraintMatrix a x).leadMinor hκ) * a μ x (indIdx hκ j) +
          a μ x (indIdx hκ j) := by ring
    _ = -1 * a μ x (indIdx hκ j) + a μ x (indIdx hκ j) := by rw [neg_mul, hD_inv]
    _ = 0 := by ring

/-- When `D(q) ≠ 0`, every graph basis vector `graphBasisVec a hκ q m` is kinematically
admissible (`IsAdmissibleVelocity a q (graphBasisVec a hκ q m)`). -/
theorem isAdmissibleVelocity_graphBasisVec
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0) (m : Fin (n - κ)) :
    IsAdmissibleVelocity a q (graphBasisVec a hκ q m) := by
  rw [isAdmissibleVelocity_iff]
  intro μ
  rw [linearConstraint_apply, sum_fin_eq_sum_castLE_add_ind hκ]
  simp only [graphBasisVec_apply_castLE, graphBasisVec_apply_indIdx, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact solvedSlope_defining_rel a hκ q hD μ m

/-- When `D(q) ≠ 0`, the graph basis vectors `{u^(m)(q)}` span the constrained velocity kernel
`{w | IsAdmissibleVelocity a q w}`. -/
theorem mem_span_graphBasisVec_iff_isAdmissibleVelocity
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0) (w : TauCeti.CoordinateSpace n) :
    w ∈ Submodule.span ℝ (Set.range fun m : Fin (n - κ) ↦ graphBasisVec a hκ q m) ↔
      IsAdmissibleVelocity a q w := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [isAdmissibleVelocity_iff_mem_orthogonal]
    have hle : Submodule.span ℝ (Set.range fun m : Fin (n - κ) ↦ graphBasisVec a hκ q m) ≤
        (Submodule.span ℝ (Set.range fun μ ↦ a μ q))ᗮ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, rfl⟩
      exact (isAdmissibleVelocity_iff_mem_orthogonal a q _).mp
        (isAdmissibleVelocity_graphBasisVec a hκ q hD m)
    exact hle hw
  · have hw_eq : w = ∑ m : Fin (n - κ), w (indIdx hκ m) • graphBasisVec a hκ q m := by
      ext k
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hk : k.1 < κ
      · let r : Fin κ := ⟨k.1, hk⟩
        have hkr : k = Fin.castLE hκ r := Fin.ext rfl
        rw [hkr]
        simp_rw [graphBasisVec_apply_castLE, mul_comm (w _)]
        exact admissible_velocity_explicit_solved_form a hκ q w hD hw r
      · let m : Fin (n - κ) := ⟨k.1 - κ, by omega⟩
        have hkm : k = indIdx hκ m := Fin.ext (by simp [m]; omega)
        rw [hkm]
        simp only [graphBasisVec_apply_indIdx]
        rw [Finset.sum_eq_single m (fun j _ hjm ↦ by simp [hjm.symm])
          (fun hm ↦ absurd (Finset.mem_univ m) hm)]
        simp
    rw [hw_eq]
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- Any independent coordinate component `(κ + m)` of the Lie bracket
`VectorField.lieBracket ℝ (u^(i)) (u^(j)) q` vanishes identically. -/
theorem lieBracket_graphBasisVec_apply_indIdx
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (ha : ∀ (μ : Fin κ) (k : Fin n), DifferentiableAt ℝ (fun x ↦ a μ x k) q)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (i j m : Fin (n - κ)) :
    (VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
      (fun x ↦ graphBasisVec a hκ x j) q) (indIdx hκ m) = 0 := by
  have hdiff : ∀ (u : Fin (n - κ)) (k : Fin n),
      DifferentiableAt ℝ (fun x ↦ graphBasisVec a hκ x u k) q := fun u k ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) k).differentiableAt.comp q
      (differentiableAt_graphBasisVec a hκ q ha hD u)
  rw [VectorField.lieBracket_eq]
  change (fderiv ℝ (fun x ↦ graphBasisVec a hκ x j) q (graphBasisVec a hκ q i)) (indIdx hκ m) -
    (fderiv ℝ (fun x ↦ graphBasisVec a hκ x i) q (graphBasisVec a hκ q j)) (indIdx hκ m) = 0
  rw [fderiv_coord_space_apply _ q _ (hdiff j) (indIdx hκ m),
    fderiv_coord_space_apply _ q _ (hdiff i) (indIdx hκ m)]
  simp_rw [graphBasisVec_apply_indIdx, (hasFDerivAt_const _ q).fderiv]
  simp

/-- Leading coordinate component `s : Fin κ` of the Lie bracket
`VectorField.lieBracket ℝ (u^(i)) (u^(j)) q`: `∂_{u^(i)} α_{s, j}(q) - ∂_{u^(j)} α_{s, i}(q)`. -/
theorem lieBracket_graphBasisVec_apply_castLE
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (ha : ∀ (μ : Fin κ) (k : Fin n), DifferentiableAt ℝ (fun x ↦ a μ x k) q)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (i j : Fin (n - κ)) (s : Fin κ) :
    (VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
        (fun x ↦ graphBasisVec a hκ x j) q) (Fin.castLE hκ s) =
      fderiv ℝ (fun x ↦ solvedSlope a hκ x s j) q (graphBasisVec a hκ q i) -
        fderiv ℝ (fun x ↦ solvedSlope a hκ x s i) q (graphBasisVec a hκ q j) := by
  have hdiff : ∀ (u : Fin (n - κ)) (k : Fin n),
      DifferentiableAt ℝ (fun x ↦ graphBasisVec a hκ x u k) q := fun u k ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) k).differentiableAt.comp q
      (differentiableAt_graphBasisVec a hκ q ha hD u)
  rw [VectorField.lieBracket_eq]
  change (fderiv ℝ (fun x ↦ graphBasisVec a hκ x j) q (graphBasisVec a hκ q i)) (Fin.castLE hκ s) -
    (fderiv ℝ (fun x ↦ graphBasisVec a hκ x i) q (graphBasisVec a hκ q j)) (Fin.castLE hκ s) = _
  rw [fderiv_coord_space_apply _ q _ (hdiff j) (Fin.castLE hκ s),
    fderiv_coord_space_apply _ q _ (hdiff i) (Fin.castLE hκ s)]
  simp_rw [graphBasisVec_apply_castLE]

/-- Because `[u^(i), u^(j)](q)` vanishes in all independent coordinates `indIdx hκ m`, it belongs
to `span {u^(m)(q)}` if and only if it vanishes identically (`= 0`). -/
theorem lieBracket_graphBasisVec_mem_span_iff_eq_zero
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (ha : ∀ (μ : Fin κ) (k : Fin n), DifferentiableAt ℝ (fun x ↦ a μ x k) q)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (i j : Fin (n - κ)) :
    VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
        (fun x ↦ graphBasisVec a hκ x j) q ∈
        Submodule.span ℝ (Set.range fun m ↦ graphBasisVec a hκ q m) ↔
      VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
        (fun x ↦ graphBasisVec a hκ x j) q = 0 := by
  refine ⟨fun hmem ↦ ?_, fun h0 ↦ by rw [h0]; exact Submodule.zero_mem _⟩
  have hadm : IsAdmissibleVelocity a q
      (VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
        (fun x ↦ graphBasisVec a hκ x j) q) :=
    (mem_span_graphBasisVec_iff_isAdmissibleVelocity a hκ q hD _).mp hmem
  ext k
  simp only [PiLp.zero_apply]
  by_cases hk : k.1 < κ
  · let r : Fin κ := ⟨k.1, hk⟩
    have hkr : k = Fin.castLE hκ r := Fin.ext rfl
    rw [hkr, admissible_velocity_explicit_solved_form a hκ q _ hD hadm r]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [lieBracket_graphBasisVec_apply_indIdx a hκ q ha hD i j m, mul_zero]
  · let m : Fin (n - κ) := ⟨k.1 - κ, by omega⟩
    have hkm : k = indIdx hκ m := Fin.ext (by simp [m]; omega)
    rw [hkm]
    exact lieBracket_graphBasisVec_apply_indIdx a hκ q ha hD i j m

private theorem sum_fin_prod_split_frob (G : Fin κ → Fin κ → ℝ) :
    (∑ r : Fin κ, ∑ s : Fin κ, G r s) =
      (∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, (G r s + G s r)) + ∑ r : Fin κ, G r r := by
  rw [show (∑ r : Fin κ, ∑ s : Fin κ, G r s) = ∑ r : Fin κ, ∑ s : Fin κ,
      ((if r < s then G r s else 0) + (if r = s then G r s else 0) +
        (if s < r then G r s else 0)) from
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rcases lt_trichotomy r s with h | rfl | h
      · simp [h, h.ne, lt_asymm h]
      · simp
      · simp [h, h.ne', lt_asymm h]]
  simp only [Finset.sum_add_distrib]
  rw [show (∑ r : Fin κ, ∑ s : Fin κ, if r < s then G r s else 0) =
      ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, G r s from
    Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_filter]; congr 1; ext s; simp,
    show (∑ r : Fin κ, ∑ s : Fin κ, if r = s then G r s else 0) = ∑ r : Fin κ, G r r from
    Finset.sum_congr rfl fun r _ ↦ (Finset.sum_eq_single r
      (fun s _ hsr ↦ by simp [hsr.symm]) (fun hr ↦ absurd (Finset.mem_univ r) hr)).trans
      (by simp),
    show (∑ r : Fin κ, ∑ s : Fin κ, if s < r then G r s else 0) =
      ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r, G s r from by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_filter]; congr 1; ext s; simp,
    add_right_comm, ← Finset.sum_add_distrib]

private theorem sum_lieBracket_eq_neg_slope_form
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (ha : ∀ (μ : Fin κ) (k : Fin n), DifferentiableAt ℝ (fun x ↦ a μ x k) q)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (μ : Fin κ) (i j : Fin (n - κ)) :
    (∑ s : Fin n, a μ q s *
        (VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
          (fun x ↦ graphBasisVec a hκ x j) q) s) =
      -((∑ r : Fin κ, ∑ s : Fin κ,
          curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) *
            solvedSlope a hκ q r i * solvedSlope a hκ q s j) +
        (∑ s : Fin κ, curlTensor a μ q (Fin.castLE hκ s) (indIdx hκ i) *
          solvedSlope a hκ q s j) +
        (∑ r : Fin κ, curlTensor a μ q (indIdx hκ j) (Fin.castLE hκ r) *
          solvedSlope a hκ q r i) +
        curlTensor a μ q (indIdx hκ j) (indIdx hκ i)) := by
  have hsplit : (∑ s : Fin n, a μ q s *
        (VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
          (fun x ↦ graphBasisVec a hκ x j) q) s) =
      ∑ s : Fin κ, a μ q (Fin.castLE hκ s) *
        (fderiv ℝ (fun x ↦ solvedSlope a hκ x s j) q (graphBasisVec a hκ q i) -
          fderiv ℝ (fun x ↦ solvedSlope a hκ x s i) q (graphBasisVec a hκ q j)) := by
    rw [sum_fin_eq_sum_castLE_add_ind hκ,
      show (∑ m : Fin (n - κ), a μ q (indIdx hκ m) *
          (VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
            (fun x ↦ graphBasisVec a hκ x j) q) (indIdx hκ m)) = 0 from
        Finset.sum_eq_zero fun m _ ↦ by
          rw [lieBracket_graphBasisVec_apply_indIdx a hκ q ha hD i j m, mul_zero],
      add_zero]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [lieBracket_graphBasisVec_apply_castLE a hκ q ha hD i j s]
  rw [hsplit]
  have hcontD : ContinuousAt (fun x ↦ (constraintMatrix a x).leadMinor hκ) q := by
    simp_rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def]
    exact (differentiableAt_det_matrix _ q fun r c ↦ by
      simpa only [submatrix_apply, id_eq, constraintMatrix_apply] using ha r _).continuousAt
  have hevD : ∀ᶠ x in nhds q, (constraintMatrix a x).leadMinor hκ ≠ 0 :=
    hcontD.eventually_ne hD
  have hdiff_b : ∀ (s : Fin κ) (m : Fin (n - κ)),
      DifferentiableAt ℝ (fun x ↦ solvedSlope a hκ x s m) q :=
    differentiableAt_solvedSlope a hκ q ha hD
  have hderiv_rel : ∀ (m : Fin (n - κ)) (u : TauCeti.CoordinateSpace n),
      (∑ s : Fin κ, a μ q (Fin.castLE hκ s) * fderiv ℝ (fun x ↦ solvedSlope a hκ x s m) q u) +
      (∑ s : Fin κ, fderiv ℝ (fun x ↦ a μ x (Fin.castLE hκ s)) q u * solvedSlope a hκ q s m) +
      fderiv ℝ (fun x ↦ a μ x (indIdx hκ m)) q u = 0 := by
    intro m u
    have hfun : (fun x ↦ (∑ s : Fin κ, a μ x (Fin.castLE hκ s) * solvedSlope a hκ x s m) +
        a μ x (indIdx hκ m)) =ᶠ[nhds q] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hevD] with x hDx using solvedSlope_defining_rel a hκ x hDx μ m
    have hfd0 : fderiv ℝ (fun x ↦ (∑ s : Fin κ, a μ x (Fin.castLE hκ s) * solvedSlope a hκ x s m) +
        a μ x (indIdx hκ m)) q = 0 := by
      rw [hfun.fderiv_eq, (hasFDerivAt_const (0 : ℝ) q).fderiv]
    have hfd_sum : HasFDerivAt
        (fun x ↦ (∑ s : Fin κ, a μ x (Fin.castLE hκ s) * solvedSlope a hκ x s m) +
          a μ x (indIdx hκ m))
        ((∑ s : Fin κ, (a μ q (Fin.castLE hκ s) • fderiv ℝ (fun x ↦ solvedSlope a hκ x s m) q +
          solvedSlope a hκ q s m • fderiv ℝ (fun x ↦ a μ x (Fin.castLE hκ s)) q)) +
          fderiv ℝ (fun x ↦ a μ x (indIdx hκ m)) q) q :=
      HasFDerivAt.add
        (HasFDerivAt.fun_sum fun s _ ↦
          (ha μ (Fin.castLE hκ s)).hasFDerivAt.mul (hdiff_b s m).hasFDerivAt)
        (ha μ (indIdx hκ m)).hasFDerivAt
    have h0 := congrArg (fun L : TauCeti.CoordinateSpace n →L[ℝ] ℝ ↦ L u)
      (hfd_sum.fderiv.symm.trans hfd0)
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] at h0
    calc (∑ s : Fin κ, a μ q (Fin.castLE hκ s) * fderiv ℝ (fun x ↦ solvedSlope a hκ x s m) q u) +
          (∑ s : Fin κ, fderiv ℝ (fun x ↦ a μ x (Fin.castLE hκ s)) q u * solvedSlope a hκ q s m) +
          fderiv ℝ (fun x ↦ a μ x (indIdx hκ m)) q u
        = (∑ s : Fin κ, (a μ q (Fin.castLE hκ s) *
              fderiv ℝ (fun x ↦ solvedSlope a hκ x s m) q u +
            solvedSlope a hκ q s m * fderiv ℝ (fun x ↦ a μ x (Fin.castLE hκ s)) q u)) +
          fderiv ℝ (fun x ↦ a μ x (indIdx hκ m)) q u := by
            rw [Finset.sum_add_distrib]
            congr 1; congr 1
            exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
      _ = 0 := h0
  have hdir : ∀ (g : TauCeti.CoordinateSpace n → ℝ) (m : Fin (n - κ)),
      fderiv ℝ g q (graphBasisVec a hκ q m) =
        (∑ r : Fin κ, solvedSlope a hκ q r m * TauCeti.coordinateDeriv [Fin.castLE hκ r] g q) +
          TauCeti.coordinateDeriv [indIdx hκ m] g q := fun g m ↦ by
    simp only [graphBasisVec_def, map_add, map_sum, map_smul, smul_eq_mul,
      TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have h1 := hderiv_rel j (graphBasisVec a hκ q i)
  have h2 := hderiv_rel i (graphBasisVec a hκ q j)
  have h1' : (∑ s : Fin κ, a μ q (Fin.castLE hκ s) *
        fderiv ℝ (fun x ↦ solvedSlope a hκ x s j) q (graphBasisVec a hκ q i)) =
      -((∑ s : Fin κ,
          fderiv ℝ (fun x ↦ a μ x (Fin.castLE hκ s)) q (graphBasisVec a hκ q i) *
            solvedSlope a hκ q s j) +
        fderiv ℝ (fun x ↦ a μ x (indIdx hκ j)) q (graphBasisVec a hκ q i)) := by linarith
  have h2' : (∑ s : Fin κ, a μ q (Fin.castLE hκ s) *
        fderiv ℝ (fun x ↦ solvedSlope a hκ x s i) q (graphBasisVec a hκ q j)) =
      -((∑ s : Fin κ,
          fderiv ℝ (fun x ↦ a μ x (Fin.castLE hκ s)) q (graphBasisVec a hκ q j) *
            solvedSlope a hκ q s i) +
        fderiv ℝ (fun x ↦ a μ x (indIdx hκ i)) q (graphBasisVec a hκ q j)) := by linarith
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1', h2']
  simp_rw [hdir]
  have hd1 : (∑ s : Fin κ,
        ((∑ r : Fin κ, solvedSlope a hκ q r i *
            TauCeti.coordinateDeriv [Fin.castLE hκ r] (fun x ↦ a μ x (Fin.castLE hκ s)) q) +
          TauCeti.coordinateDeriv [indIdx hκ i] (fun x ↦ a μ x (Fin.castLE hκ s)) q) *
          solvedSlope a hκ q s j) =
      (∑ r : Fin κ, ∑ s : Fin κ,
        TauCeti.coordinateDeriv [Fin.castLE hκ r] (fun x ↦ a μ x (Fin.castLE hκ s)) q *
          solvedSlope a hκ q r i * solvedSlope a hκ q s j) +
      ∑ s : Fin κ,
        TauCeti.coordinateDeriv [indIdx hκ i] (fun x ↦ a μ x (Fin.castLE hκ s)) q *
          solvedSlope a hκ q s j := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hd2 : (∑ s : Fin κ,
        ((∑ r : Fin κ, solvedSlope a hκ q r j *
            TauCeti.coordinateDeriv [Fin.castLE hκ r] (fun x ↦ a μ x (Fin.castLE hκ s)) q) +
          TauCeti.coordinateDeriv [indIdx hκ j] (fun x ↦ a μ x (Fin.castLE hκ s)) q) *
          solvedSlope a hκ q s i) =
      (∑ r : Fin κ, ∑ s : Fin κ,
        TauCeti.coordinateDeriv [Fin.castLE hκ s] (fun x ↦ a μ x (Fin.castLE hκ r)) q *
          solvedSlope a hκ q r i * solvedSlope a hκ q s j) +
      ∑ r : Fin κ,
        TauCeti.coordinateDeriv [indIdx hκ j] (fun x ↦ a μ x (Fin.castLE hκ r)) q *
          solvedSlope a hκ q r i := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hd1, hd2]
  have hc1 : (∑ r : Fin κ, ∑ s : Fin κ,
        curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) *
          solvedSlope a hκ q r i * solvedSlope a hκ q s j) =
      (∑ r : Fin κ, ∑ s : Fin κ,
        TauCeti.coordinateDeriv [Fin.castLE hκ r] (fun x ↦ a μ x (Fin.castLE hκ s)) q *
          solvedSlope a hκ q r i * solvedSlope a hκ q s j) -
      ∑ r : Fin κ, ∑ s : Fin κ,
        TauCeti.coordinateDeriv [Fin.castLE hκ s] (fun x ↦ a μ x (Fin.castLE hκ r)) q *
          solvedSlope a hκ q r i * solvedSlope a hκ q s j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [curlTensor_apply]; ring
  have hc2 : (∑ s : Fin κ, curlTensor a μ q (Fin.castLE hκ s) (indIdx hκ i) *
        solvedSlope a hκ q s j) =
      (∑ s : Fin κ, TauCeti.coordinateDeriv [indIdx hκ i] (fun x ↦ a μ x (Fin.castLE hκ s)) q *
        solvedSlope a hκ q s j) -
      ∑ s : Fin κ, solvedSlope a hκ q s j *
        TauCeti.coordinateDeriv [Fin.castLE hκ s] (fun x ↦ a μ x (indIdx hκ i)) q := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [curlTensor_apply]; ring
  have hc3 : (∑ r : Fin κ, curlTensor a μ q (indIdx hκ j) (Fin.castLE hκ r) *
        solvedSlope a hκ q r i) =
      (∑ r : Fin κ, solvedSlope a hκ q r i *
        TauCeti.coordinateDeriv [Fin.castLE hκ r] (fun x ↦ a μ x (indIdx hκ j)) q) -
      ∑ r : Fin κ, TauCeti.coordinateDeriv [indIdx hκ j] (fun x ↦ a μ x (Fin.castLE hκ r)) q *
        solvedSlope a hκ q r i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [curlTensor_apply]; ring
  rw [hc1, hc2, hc3, curlTensor_apply]
  ring

/-- **Section 5 (Fundamental Frobenius–Obstruction Identity)**: at any point `q` with `D(q) ≠ 0`,
`D(q) ∑_{s = 1}^n a_{μ, s}(q) ([u^(i), u^(j)](q))_s = - μ^(μ)_{i, j}(q)`. -/
theorem lead_mul_lieBracket_eq_neg_obstruction
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (ha : ∀ (μ : Fin κ) (k : Fin n), DifferentiableAt ℝ (fun x ↦ a μ x k) q)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0)
    (μ : Fin κ) (i j : Fin (n - κ)) :
    (constraintMatrix a q).leadMinor hκ *
      (∑ s : Fin n, a μ q s *
        (VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
          (fun x ↦ graphBasisVec a hκ x j) q) s) =
      -chetaevObstruction a hκ q μ i j := by
  let D := (constraintMatrix a q).leadMinor hκ
  let D1 : Fin κ → Fin (n - κ) → ℝ :=
    fun r m ↦ (constraintMatrix a q).replaceOneMinor hκ r (indIdx hκ m)
  have hDb : ∀ (r : Fin κ) (m : Fin (n - κ)), D * solvedSlope a hκ q r m = -D1 r m := fun r m ↦ by
    rw [solvedSlope_apply]
    change D * (-D1 r m / D) = -D1 r m
    calc D * (-D1 r m / D) = -(D * D1 r m / D) := by ring
      _ = -D1 r m := by rw [mul_div_cancel_left₀ _ hD]
  have hmulD : D * (D * (∑ s : Fin n, a μ q s *
        (VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
          (fun x ↦ graphBasisVec a hκ x j) q) s)) =
      D * (-chetaevObstruction a hκ q μ i j) := by
    rw [sum_lieBracket_eq_neg_slope_form a hκ q ha hD μ i j]
    have ht1 : D * (D * (∑ r : Fin κ, ∑ s : Fin κ,
          curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) *
            solvedSlope a hκ q r i * solvedSlope a hκ q s j)) =
        -D * ∑ r : Fin κ, ∑ s ∈ Finset.Ioi r,
          curlTensor a μ q (Fin.castLE hκ r) (Fin.castLE hκ s) *
            (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j) := by
      have hprod : D * (D * (∑ r : Fin κ, ∑ s : Fin κ,
            curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) *
              solvedSlope a hκ q r i * solvedSlope a hκ q s j)) =
          ∑ r : Fin κ, ∑ s : Fin κ,
            curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) * D1 r i * D1 s j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc D * (D * (curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) *
                solvedSlope a hκ q r i * solvedSlope a hκ q s j))
            = curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) *
                (D * solvedSlope a hκ q r i) * (D * solvedSlope a hκ q s j) := by ring
          _ = curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) * (-D1 r i) * (-D1 s j) := by
                rw [hDb, hDb]
          _ = curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) * D1 r i * D1 s j := by ring
      rw [hprod]
      let G : Fin κ → Fin κ → ℝ :=
        fun r s ↦ curlTensor a μ q (Fin.castLE hκ s) (Fin.castLE hκ r) * D1 r i * D1 s j
      change (∑ r : Fin κ, ∑ s : Fin κ, G r s) = _
      rw [sum_fin_prod_split_frob G, show (∑ r : Fin κ, G r r) = 0 from
        Finset.sum_eq_zero fun r _ ↦ by dsimp [G]; rw [curlTensor_self]; ring,
        add_zero, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hrs : r ≠ s := (Finset.mem_Ioi.mp hs).ne
      dsimp only [G]
      rw [curlTensor_skew a μ q (Fin.castLE hκ r) (Fin.castLE hκ s)]
      have hpl :=
        (constraintMatrix a q).plucker_replaceTwoMinor hκ hrs (indIdx hκ j) (indIdx hκ i)
      have hswap :=
        (constraintMatrix a q).replaceTwoMinor_swap_cols hκ hrs (indIdx hκ i) (indIdx hκ j)
      change -curlTensor a μ q (Fin.castLE hκ r) (Fin.castLE hκ s) * D1 r i * D1 s j +
          curlTensor a μ q (Fin.castLE hκ r) (Fin.castLE hκ s) * D1 s i * D1 r j =
        -(D * (curlTensor a μ q (Fin.castLE hκ r) (Fin.castLE hκ s) *
          (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j)))
      have hpl' : D1 r j * D1 s i - D1 s j * D1 r i =
          -D * (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j) := by
        calc D1 r j * D1 s i - D1 s j * D1 r i
            = D * (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ j) (indIdx hκ i) := hpl
          _ = -D * (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j) := by
                rw [hswap]; ring
      calc -curlTensor a μ q (Fin.castLE hκ r) (Fin.castLE hκ s) * D1 r i * D1 s j +
              curlTensor a μ q (Fin.castLE hκ r) (Fin.castLE hκ s) * D1 s i * D1 r j
          = curlTensor a μ q (Fin.castLE hκ r) (Fin.castLE hκ s) *
              (D1 r j * D1 s i - D1 s j * D1 r i) := by ring
        _ = curlTensor a μ q (Fin.castLE hκ r) (Fin.castLE hκ s) *
              (-D * (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j)) := by
              rw [hpl']
        _ = -(D * (curlTensor a μ q (Fin.castLE hκ r) (Fin.castLE hκ s) *
              (constraintMatrix a q).replaceTwoMinor hκ r s (indIdx hκ i) (indIdx hκ j))) := by
              ring
    have ht2 : D * (D * (∑ s : Fin κ,
          curlTensor a μ q (Fin.castLE hκ s) (indIdx hκ i) * solvedSlope a hκ q s j)) =
        -D * ∑ s : Fin κ, curlTensor a μ q (Fin.castLE hκ s) (indIdx hκ i) * D1 s j := by
      rw [Finset.mul_sum, Finset.mul_sum, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      calc D * (D * (curlTensor a μ q (Fin.castLE hκ s) (indIdx hκ i) * solvedSlope a hκ q s j))
          = D * (curlTensor a μ q (Fin.castLE hκ s) (indIdx hκ i) *
              (D * solvedSlope a hκ q s j)) := by ring
        _ = D * (curlTensor a μ q (Fin.castLE hκ s) (indIdx hκ i) * (-D1 s j)) := by rw [hDb]
        _ = -(D * (curlTensor a μ q (Fin.castLE hκ s) (indIdx hκ i) * D1 s j)) := by ring
    have ht3 : D * (D * (∑ r : Fin κ,
          curlTensor a μ q (indIdx hκ j) (Fin.castLE hκ r) * solvedSlope a hκ q r i)) =
        D * ∑ r : Fin κ, curlTensor a μ q (Fin.castLE hκ r) (indIdx hκ j) * D1 r i := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      calc D * (D * (curlTensor a μ q (indIdx hκ j) (Fin.castLE hκ r) * solvedSlope a hκ q r i))
          = D * (D * (-curlTensor a μ q (Fin.castLE hκ r) (indIdx hκ j) *
              solvedSlope a hκ q r i)) := by
              rw [curlTensor_skew a μ q (Fin.castLE hκ r) (indIdx hκ j)]
        _ = D * (-curlTensor a μ q (Fin.castLE hκ r) (indIdx hκ j) *
              (D * solvedSlope a hκ q r i)) := by ring
        _ = D * (-curlTensor a μ q (Fin.castLE hκ r) (indIdx hκ j) * (-D1 r i)) := by rw [hDb]
        _ = D * (curlTensor a μ q (Fin.castLE hκ r) (indIdx hκ j) * D1 r i) := by ring
    have ht4 : D * (D * curlTensor a μ q (indIdx hκ j) (indIdx hκ i)) =
        -D * (curlTensor a μ q (indIdx hκ i) (indIdx hκ j) * D) := by
      rw [curlTensor_skew a μ q (indIdx hκ i) (indIdx hκ j)]; ring
    simp only [mul_neg, mul_add]
    rw [ht1, ht2, ht3, ht4, chetaevObstruction_apply]
    dsimp only [D, D1]
    simp only [Finset.sum_sub_distrib, mul_sub]
    ring
  exact mul_left_cancel₀ hD hmulD

/-- **Section 5 (Frobenius integrability equivalence for the velocity kernel distribution)**: at any
configuration `q` with `D(q) ≠ 0`, Frobenius involutivity
`VectorField.lieBracket ℝ (u^(i)) (u^(j)) q ∈ span {u^(m)(q)}` for all `i, j` holds if and only
if `μ^(μ)_{i, j}(q) = 0` for all `μ, i, j`. -/
theorem frobenius_involutivity_iff_obstruction_zero
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hκ : κ ≤ n) (q : TauCeti.CoordinateSpace n)
    (ha : ∀ (μ : Fin κ) (k : Fin n), DifferentiableAt ℝ (fun x ↦ a μ x k) q)
    (hD : (constraintMatrix a q).leadMinor hκ ≠ 0) :
    (∀ i j : Fin (n - κ),
        VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
          (fun x ↦ graphBasisVec a hκ x j) q ∈
          Submodule.span ℝ (Set.range fun m ↦ graphBasisVec a hκ q m)) ↔
      ∀ (μ : Fin κ) (i j : Fin (n - κ)), chetaevObstruction a hκ q μ i j = 0 := by
  refine ⟨fun hinv μ i j ↦ ?_, fun hobs i j ↦ ?_⟩
  · have h0 : VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a hκ x i)
        (fun x ↦ graphBasisVec a hκ x j) q = 0 :=
      (lieBracket_graphBasisVec_mem_span_iff_eq_zero a hκ q ha hD i j).mp (hinv i j)
    have hmul := lead_mul_lieBracket_eq_neg_obstruction a hκ q ha hD μ i j
    rw [h0] at hmul
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero] at hmul
    linarith
  · rw [mem_span_graphBasisVec_iff_isAdmissibleVelocity a hκ q hD, isAdmissibleVelocity_iff]
    intro μ
    rw [linearConstraint_apply]
    have hmul := lead_mul_lieBracket_eq_neg_obstruction a hκ q ha hD μ i j
    rw [hobs μ i j, neg_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hD

/-- **Section 5 (`κ = 1` equivalence with Frobenius integrability)**: for a single linear
constraint (`κ = 1`, `1 ≤ n`) with `a₀(q)₀ ≠ 0`, Chetaev orthogonality for all admissible
velocities is equivalent to Frobenius involutivity of the hyperplane distribution. -/
theorem k1_chetaev_iff_frobenius_involutive
    (a : Fin 1 → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (h1 : 1 ≤ n) (q : TauCeti.CoordinateSpace n)
    (ha : ∀ k : Fin n, DifferentiableAt ℝ (fun x ↦ a 0 x k) q)
    (ha0 : a 0 q ⟨0, by omega⟩ ≠ 0) :
    (∀ v : TauCeti.CoordinateSpace n, IsAdmissibleVelocity a q v →
      IsPfaffianChetaevOrthogonal a q v 0) ↔
      ∀ i j : Fin (n - 1),
        VectorField.lieBracket ℝ (fun x ↦ graphBasisVec a h1 x i)
          (fun x ↦ graphBasisVec a h1 x j) q ∈
          Submodule.span ℝ (Set.range fun m ↦ graphBasisVec a h1 q m) := by
  have hlead0 : Fin.castLE h1 0 = ⟨0, by omega⟩ := rfl
  have hD : (constraintMatrix a q).leadMinor h1 ≠ 0 := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_one]
    simpa only [submatrix_apply, id_eq, constraintMatrix_apply, hlead0] using ha0
  have h1_iff : (∀ v : TauCeti.CoordinateSpace n, IsAdmissibleVelocity a q v →
      IsPfaffianChetaevOrthogonal a q v 0) ↔
      ∀ v : TauCeti.CoordinateSpace n, IsAdmissibleVelocity a q v →
        ∀ ν : Fin 1, IsPfaffianChetaevOrthogonal a q v ν :=
    ⟨fun h v hv ν ↦ by fin_cases ν; exact h v hv, fun h v hv ↦ h v hv 0⟩
  rw [h1_iff, theorem1_chetaev_obstruction_iff a h1 q hD,
    ← frobenius_involutivity_iff_obstruction_zero a h1 q (fun μ ↦ by fin_cases μ; exact ha) hD]

/-- Non-codimension-one (`n = 4, κ = 2`) coupled Pfaffian system exhibiting dynamic compensation:
`a₀(q) = (1, 0, q₁, 0)` and `a₁(q) = (0, 1, q₀, 0)`. Each individual constraint fails
single-constraint integrability (`μ^(ν, single) ≠ 0` and Chetaev orthogonality fails directly), yet
the coupled system satisfies `μ^(ν)_{i, j} = 0` everywhere. -/
def dynamicCompensation4Covector :
    Fin 2 → TauCeti.CoordinateSpace 4 → TauCeti.CoordinateSpace 4
  | 0 => fun q ↦ WithLp.toLp 2 ![1, 0, q 1, 0]
  | 1 => fun q ↦ WithLp.toLp 2 ![0, 1, q 0, 0]

/-- Definitional formula for `dynamicCompensation4Covector`. -/
theorem dynamicCompensation4Covector_def :
    dynamicCompensation4Covector = fun ν q ↦
      match ν with
      | 0 => WithLp.toLp 2 ![1, 0, q 1, 0]
      | 1 => WithLp.toLp 2 ![0, 1, q 0, 0] := by
  ext ν q i; fin_cases ν <;> rfl

private theorem dynamicCompensation4_curl_eq (ν : Fin 2) (q : TauCeti.CoordinateSpace 4)
    (i j : Fin 4) :
    curlTensor dynamicCompensation4Covector ν q i j =
      match ν with
      | 0 => if i = 2 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then -1 else 0
      | 1 => if i = 2 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then -1 else 0 := by
  have hproj : ∀ (r m : Fin 4),
      TauCeti.coordinateDeriv [m] (fun x : TauCeti.CoordinateSpace 4 ↦ x r) q =
        if r = m then 1 else 0 := fun r m ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hfd : HasFDerivAt (fun x : TauCeti.CoordinateSpace 4 ↦ x r)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) r) q :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) r).hasFDerivAt
    rw [hfd.fderiv]; simp [PiLp.single_apply]
  have hconst : ∀ (c : ℝ) (m : Fin 4),
      TauCeti.coordinateDeriv [m] (fun _ : TauCeti.CoordinateSpace 4 ↦ c) q = 0 := fun c m ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      (hasFDerivAt_const c q).fderiv]; rfl
  rw [curlTensor_apply]
  fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    simp [dynamicCompensation4Covector, hproj, hconst]

private theorem dynamicCompensation3_exists :
    ∃ (b : Fin 2 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3),
      ∀ q : TauCeti.CoordinateSpace 3,
        (constraintMatrix b q).leadMinor (by omega) ≠ 0 ∧
        chetaevObstruction (fun _ : Fin 1 ↦ b 0) (by omega) q 0 0 1 ≠ 0 ∧
        chetaevObstruction (fun _ : Fin 1 ↦ b 1) (by omega) q 0 0 1 ≠ 0 ∧
        (∃ v : TauCeti.CoordinateSpace 3,
          IsAdmissibleVelocity (fun _ : Fin 1 ↦ b 0) q v ∧
          ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ b 0) q v 0) ∧
        (∃ v : TauCeti.CoordinateSpace 3,
          IsAdmissibleVelocity (fun _ : Fin 1 ↦ b 1) q v ∧
          ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ b 1) q v 0) ∧
        VectorField.lieBracket ℝ (b 0) (b 1) q ∉ Submodule.span ℝ (Set.range fun μ ↦ b μ q) ∧
        (∀ (ν : Fin 2) (i j : Fin 1), chetaevObstruction b (by omega) q ν i j = 0) ∧
        (∀ v : TauCeti.CoordinateSpace 3, IsAdmissibleVelocity b q v →
          ∀ ν : Fin 2, IsPfaffianChetaevOrthogonal b q v ν) := by
  let b : Fin 2 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3
    | 0 => fun q ↦ WithLp.toLp 2 ![Real.sin (q 2), -Real.cos (q 2), 0]
    | 1 => fun q ↦ WithLp.toLp 2 ![Real.cos (q 2), Real.sin (q 2), -1]
  refine ⟨b, fun q ↦ ?_⟩
  have hD : (constraintMatrix b q).leadMinor (by omega) = 1 := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two]
    have hl0 : Fin.castLE (by omega : 2 ≤ 3) 0 = 0 := rfl
    have hl1 : Fin.castLE (by omega : 2 ≤ 3) 1 = 1 := rfl
    simp only [submatrix_apply, id_eq, constraintMatrix_apply, hl0, hl1, b,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [Real.sin_sq_add_cos_sq (q 2)]
  have hproj2 : HasFDerivAt (fun x : TauCeti.CoordinateSpace 3 ↦ x 2)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
  have hcomp_sin : HasFDerivAt (fun x : TauCeti.CoordinateSpace 3 ↦ Real.sin (x 2))
      (Real.cos (q 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) q :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) q (Real.hasDerivAt_sin (q 2)) hproj2
  have hcomp_cos : HasFDerivAt (fun x : TauCeti.CoordinateSpace 3 ↦ Real.cos (x 2))
      ((-Real.sin (q 2)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) q :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) q (Real.hasDerivAt_cos (q 2)) hproj2
  have hcomp_negcos : HasFDerivAt (fun x : TauCeti.CoordinateSpace 3 ↦ -Real.cos (x 2))
      (-((-Real.sin (q 2)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2)) q :=
    hcomp_cos.neg
  have hfd_sin := hcomp_sin.fderiv
  have hfd_cos := hcomp_cos.fderiv
  have hfd_negcos := hcomp_negcos.fderiv
  have hsin : ∀ m : Fin 3,
      TauCeti.coordinateDeriv [m] (fun x : TauCeti.CoordinateSpace 3 ↦ Real.sin (x 2)) q =
        if m = 2 then Real.cos (q 2) else 0 := fun m ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfd_sin]; fin_cases m <;> simp
  have hcos : ∀ m : Fin 3,
      TauCeti.coordinateDeriv [m] (fun x : TauCeti.CoordinateSpace 3 ↦ Real.cos (x 2)) q =
        if m = 2 then -Real.sin (q 2) else 0 := fun m ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfd_cos]; fin_cases m <;> simp
  have hnegcos : ∀ m : Fin 3,
      TauCeti.coordinateDeriv [m] (fun x : TauCeti.CoordinateSpace 3 ↦ -Real.cos (x 2)) q =
        if m = 2 then Real.sin (q 2) else 0 := fun m ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfd_negcos]; fin_cases m <;> simp
  have hconst : ∀ (c : ℝ) (m : Fin 3),
      TauCeti.coordinateDeriv [m] (fun _ : TauCeti.CoordinateSpace 3 ↦ c) q = 0 := fun c m ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      (hasFDerivAt_const c q).fderiv]; rfl
  have hi13_0 : indIdx (by omega : 1 ≤ 3) 0 = 1 := Fin.ext (by simp [indIdx_apply])
  have hi13_1 : indIdx (by omega : 1 ≤ 3) 1 = 2 := Fin.ext (by simp [indIdx_apply])
  have h03 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h0_single : chetaevObstruction (fun _ : Fin 1 ↦ b 0) (by omega) q 0 0 1 = -1 := by
    rw [obstruction_k1_formula, hi13_0, hi13_1, h03]; simp only [curlTensor_apply]
    change -(TauCeti.coordinateDeriv [1] (fun z ↦ Real.sin (z 2)) q -
          TauCeti.coordinateDeriv [0] (fun z ↦ -Real.cos (z 2)) q) * b 0 q 2 +
        (TauCeti.coordinateDeriv [2] (fun z ↦ Real.sin (z 2)) q -
          TauCeti.coordinateDeriv [0] (fun _ ↦ (0 : ℝ)) q) * b 0 q 1 -
        (TauCeti.coordinateDeriv [2] (fun z ↦ -Real.cos (z 2)) q -
          TauCeti.coordinateDeriv [1] (fun _ ↦ (0 : ℝ)) q) * b 0 q 0 = -1
    simp [hsin, hnegcos, hconst, b]; linarith [Real.sin_sq_add_cos_sq (q 2)]
  have h1_single : chetaevObstruction (fun _ : Fin 1 ↦ b 1) (by omega) q 0 0 1 = -1 := by
    rw [obstruction_k1_formula, hi13_0, hi13_1, h03]; simp only [curlTensor_apply]
    change -(TauCeti.coordinateDeriv [1] (fun z ↦ Real.cos (z 2)) q -
          TauCeti.coordinateDeriv [0] (fun z ↦ Real.sin (z 2)) q) * b 1 q 2 +
        (TauCeti.coordinateDeriv [2] (fun z ↦ Real.cos (z 2)) q -
          TauCeti.coordinateDeriv [0] (fun _ ↦ (-1 : ℝ)) q) * b 1 q 1 -
        (TauCeti.coordinateDeriv [2] (fun z ↦ Real.sin (z 2)) q -
          TauCeti.coordinateDeriv [1] (fun _ ↦ (-1 : ℝ)) q) * b 1 q 0 = -1
    simp [hsin, hcos, hconst, b]; linarith [Real.sin_sq_add_cos_sq (q 2)]
  have hb0_ne : b 0 q ≠ 0 := by
    intro h0
    have hs : Real.sin (q 2) = 0 := by
      simpa [b] using congrArg (fun v : TauCeti.CoordinateSpace 3 ↦ v 0) h0
    have hc : Real.cos (q 2) = 0 := by
      simpa [b] using congrArg (fun v : TauCeti.CoordinateSpace 3 ↦ v 1) h0
    have hsq := Real.sin_sq_add_cos_sq (q 2)
    rw [hs, hc] at hsq
    norm_num at hsq
  have hb1_ne : b 1 q ≠ 0 := by
    intro h0
    have h2 : (-1 : ℝ) = 0 := by
      simpa [b] using congrArg (fun v : TauCeti.CoordinateSpace 3 ↦ v 2) h0
    norm_num at h2
  have h0_fail : ∃ v : TauCeti.CoordinateSpace 3,
      IsAdmissibleVelocity (fun _ : Fin 1 ↦ b 0) q v ∧
      ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ b 0) q v 0 := by
    by_contra h
    push Not at h
    have hhel := (n3_k1_chetaev_orth_iff_helicity_zero (fun _ : Fin 1 ↦ b 0) q hb0_ne).mp h
    rw [← n3_k1_obstruction_eq_helicity (fun _ : Fin 1 ↦ b 0) q, h0_single] at hhel
    norm_num at hhel
  have h1_fail : ∃ v : TauCeti.CoordinateSpace 3,
      IsAdmissibleVelocity (fun _ : Fin 1 ↦ b 1) q v ∧
      ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ b 1) q v 0 := by
    by_contra h
    push Not at h
    have hhel := (n3_k1_chetaev_orth_iff_helicity_zero (fun _ : Fin 1 ↦ b 1) q hb1_ne).mp h
    rw [← n3_k1_obstruction_eq_helicity (fun _ : Fin 1 ↦ b 1) q, h1_single] at hhel
    norm_num at hhel
  have hdiff_b0 : ∀ k : Fin 3, DifferentiableAt ℝ (fun x ↦ b 0 x k) q := fun k ↦ by
    fin_cases k
    · exact hcomp_sin.differentiableAt
    · exact hcomp_negcos.differentiableAt
    · exact differentiableAt_const (0 : ℝ)
  have hdiff_b1 : ∀ k : Fin 3, DifferentiableAt ℝ (fun x ↦ b 1 x k) q := fun k ↦ by
    fin_cases k
    · exact hcomp_cos.differentiableAt
    · exact hcomp_sin.differentiableAt
    · exact differentiableAt_const (-1 : ℝ)
  have hnot_span :
      VectorField.lieBracket ℝ (b 0) (b 1) q ∉ Submodule.span ℝ (Set.range fun μ ↦ b μ q) := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [Fin.sum_univ_two] at hc
    have hbr_coord : ∀ k : Fin 3,
        (VectorField.lieBracket ℝ (b 0) (b 1) q) k =
          fderiv ℝ (fun z ↦ b 1 z k) q (b 0 q) - fderiv ℝ (fun z ↦ b 0 z k) q (b 1 q) :=
      fun k ↦ by
        rw [VectorField.lieBracket_eq]
        change (fderiv ℝ (b 1) q (b 0 q)) k - (fderiv ℝ (b 0) q (b 1 q)) k = _
        rw [fderiv_coord_space_apply (b 1) q (b 0 q) hdiff_b1 k,
          fderiv_coord_space_apply (b 0) q (b 1 q) hdiff_b0 k]
    have hbr0 : (VectorField.lieBracket ℝ (b 0) (b 1) q) 0 = Real.cos (q 2) := by
      rw [hbr_coord 0]
      change fderiv ℝ (fun z : TauCeti.CoordinateSpace 3 ↦ Real.cos (z 2)) q (b 0 q) -
        fderiv ℝ (fun z : TauCeti.CoordinateSpace 3 ↦ Real.sin (z 2)) q (b 1 q) = _
      rw [hfd_cos, hfd_sin]; simp [b]
    have hbr1 : (VectorField.lieBracket ℝ (b 0) (b 1) q) 1 = Real.sin (q 2) := by
      rw [hbr_coord 1]
      change fderiv ℝ (fun z : TauCeti.CoordinateSpace 3 ↦ Real.sin (z 2)) q (b 0 q) -
        fderiv ℝ (fun z : TauCeti.CoordinateSpace 3 ↦ -Real.cos (z 2)) q (b 1 q) = _
      rw [hfd_sin, hfd_negcos]; simp [b]
    have hbr2 : (VectorField.lieBracket ℝ (b 0) (b 1) q) 2 = 0 := by
      rw [hbr_coord 2]
      change fderiv ℝ (fun _ : TauCeti.CoordinateSpace 3 ↦ (-1 : ℝ)) q (b 0 q) -
        fderiv ℝ (fun _ : TauCeti.CoordinateSpace 3 ↦ (0 : ℝ)) q (b 1 q) = 0
      rw [(hasFDerivAt_const (-1 : ℝ) q).fderiv, (hasFDerivAt_const (0 : ℝ) q).fderiv]; simp
    have hc0 : c 0 * Real.sin (q 2) + c 1 * Real.cos (q 2) = Real.cos (q 2) := by
      have h := congrArg (fun v : TauCeti.CoordinateSpace 3 ↦ v 0) hc
      rw [hbr0] at h; simpa [b] using h
    have hc1 : -(c 0 * Real.cos (q 2)) + c 1 * Real.sin (q 2) = Real.sin (q 2) := by
      have h := congrArg (fun v : TauCeti.CoordinateSpace 3 ↦ v 1) hc
      rw [hbr1] at h; simpa [b] using h
    have hc2 : c 1 = 0 := by
      have h := congrArg (fun v : TauCeti.CoordinateSpace 3 ↦ v 2) hc
      rw [hbr2] at h; simpa [b] using h
    rw [hc2] at hc0 hc1
    have hsq0 : Real.sin (q 2) ^ 2 + Real.cos (q 2) ^ 2 = 0 := by
      linear_combination -Real.cos (q 2) * hc0 - Real.sin (q 2) * hc1
    linarith [Real.sin_sq_add_cos_sq (q 2)]
  have hobs : ∀ (ν : Fin 2) (i j : Fin 1), chetaevObstruction b (by omega) q ν i j = 0 :=
    fun ν i j ↦ obstruction_codim_one_zero b (by omega) rfl q ν i j
  exact ⟨by rw [hD]; exact one_ne_zero, by rw [h0_single]; norm_num,
    by rw [h1_single]; norm_num, h0_fail, h1_fail, hnot_span, hobs,
    (theorem1_chetaev_obstruction_iff b (by omega) q (by rw [hD]; exact one_ne_zero)).2 hobs⟩

/-- **Section 5 (Dynamic compensation theorem)**: for `κ > 1`, global Chetaev consistency
(`μ^(ν)_{i, j} = 0` and Chetaev orthogonality for all admissible velocities) holds in both
non-codimension-one `(n = 4, κ = 2)` (`dynamicCompensation4Covector`) and `(n = 3, κ = 2)` even
when each individual constraint fails single-constraint integrability (`μ^(ν, single) ≠ 0` and
Chetaev orthogonality fails for each individual constraint alone) and (in `(n = 3, κ = 2)`) the
covector span `span {b₀, b₁}` is nowhere Lie-involutive. -/
theorem dynamic_compensation_exists :
    (∃ (a : Fin 2 → TauCeti.CoordinateSpace 4 → TauCeti.CoordinateSpace 4),
      ∀ q : TauCeti.CoordinateSpace 4,
        (constraintMatrix a q).leadMinor (by omega) ≠ 0 ∧
        chetaevObstruction (fun _ : Fin 1 ↦ a 0) (by omega) q 0 0 1 ≠ 0 ∧
        chetaevObstruction (fun _ : Fin 1 ↦ a 1) (by omega) q 0 0 1 ≠ 0 ∧
        (∃ v : TauCeti.CoordinateSpace 4,
          IsAdmissibleVelocity (fun _ : Fin 1 ↦ a 0) q v ∧
          ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ a 0) q v 0) ∧
        (∃ v : TauCeti.CoordinateSpace 4,
          IsAdmissibleVelocity (fun _ : Fin 1 ↦ a 1) q v ∧
          ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ a 1) q v 0) ∧
        (∀ (ν : Fin 2) (i j : Fin 2), chetaevObstruction a (by omega) q ν i j = 0) ∧
        (∀ v : TauCeti.CoordinateSpace 4, IsAdmissibleVelocity a q v →
          ∀ ν : Fin 2, IsPfaffianChetaevOrthogonal a q v ν)) ∧
    (∃ (b : Fin 2 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3),
      ∀ q : TauCeti.CoordinateSpace 3,
        (constraintMatrix b q).leadMinor (by omega) ≠ 0 ∧
        chetaevObstruction (fun _ : Fin 1 ↦ b 0) (by omega) q 0 0 1 ≠ 0 ∧
        chetaevObstruction (fun _ : Fin 1 ↦ b 1) (by omega) q 0 0 1 ≠ 0 ∧
        (∃ v : TauCeti.CoordinateSpace 3,
          IsAdmissibleVelocity (fun _ : Fin 1 ↦ b 0) q v ∧
          ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ b 0) q v 0) ∧
        (∃ v : TauCeti.CoordinateSpace 3,
          IsAdmissibleVelocity (fun _ : Fin 1 ↦ b 1) q v ∧
          ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ b 1) q v 0) ∧
        VectorField.lieBracket ℝ (b 0) (b 1) q ∉ Submodule.span ℝ (Set.range fun μ ↦ b μ q) ∧
        (∀ (ν : Fin 2) (i j : Fin 1), chetaevObstruction b (by omega) q ν i j = 0) ∧
        (∀ v : TauCeti.CoordinateSpace 3, IsAdmissibleVelocity b q v →
          ∀ ν : Fin 2, IsPfaffianChetaevOrthogonal b q v ν)) := by
  refine ⟨⟨dynamicCompensation4Covector, fun q ↦ ?_⟩, dynamicCompensation3_exists⟩
  have hD : (constraintMatrix dynamicCompensation4Covector q).leadMinor (by omega) = 1 := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two]
    simp [constraintMatrix_apply, dynamicCompensation4Covector]
  have hi14_0 : indIdx (by omega : 1 ≤ 4) 0 = 1 := Fin.ext (by simp [indIdx_apply])
  have hi14_1 : indIdx (by omega : 1 ≤ 4) 1 = 2 := Fin.ext (by simp [indIdx_apply])
  have h04 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have h14 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have hi24_0 : indIdx (by omega : 2 ≤ 4) 0 = 2 := Fin.ext (by simp [indIdx_apply])
  have hi24_1 : indIdx (by omega : 2 ≤ 4) 1 = 3 := Fin.ext (by simp [indIdx_apply])
  have hcurl_single : ∀ (ν : Fin 2) (r s : Fin 4),
      curlTensor (fun _ : Fin 1 ↦ dynamicCompensation4Covector ν) 0 q r s =
        curlTensor dynamicCompensation4Covector ν q r s := fun _ _ _ ↦ by
    simp only [curlTensor_apply]
  have h0_single :
      chetaevObstruction (fun _ : Fin 1 ↦ dynamicCompensation4Covector 0)
        (by omega) q 0 0 1 = 1 := by
    rw [obstruction_k1_formula, hi14_0, hi14_1, h04]
    simp_rw [hcurl_single, dynamicCompensation4_curl_eq]
    simp [dynamicCompensation4Covector]
  have h1_single :
      chetaevObstruction (fun _ : Fin 1 ↦ dynamicCompensation4Covector 1)
        (by omega) q 0 0 1 = -1 := by
    rw [obstruction_k1_formula, hi14_0, hi14_1, h04]
    simp_rw [hcurl_single, dynamicCompensation4_curl_eq]
    simp [dynamicCompensation4Covector]
  have h0_fail : ∃ v : TauCeti.CoordinateSpace 4,
      IsAdmissibleVelocity (fun _ : Fin 1 ↦ dynamicCompensation4Covector 0) q v ∧
      ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ dynamicCompensation4Covector 0) q v 0 := by
    refine ⟨WithLp.toLp 2 ![0, 1, 0, 0], ?_, ?_⟩
    · rw [isAdmissibleVelocity_iff]; intro μ; fin_cases μ
      rw [linearConstraint_apply, Fin.sum_univ_four]; simp [dynamicCompensation4Covector]
    · rw [isPfaffianChetaevOrthogonal_iff]; intro h
      have hδ : IsAdmissibleVelocity (fun _ : Fin 1 ↦ dynamicCompensation4Covector 0) q
          (WithLp.toLp 2 ![-q 1, 0, 1, 0]) := by
        rw [isAdmissibleVelocity_iff]; intro μ; fin_cases μ
        rw [linearConstraint_apply, Fin.sum_univ_four]; simp [dynamicCompensation4Covector]
      have hsum := h (WithLp.toLp 2 ![-q 1, 0, 1, 0]) hδ
      rw [Fin.sum_univ_four] at hsum
      simp_rw [Fin.sum_univ_four, hcurl_single, dynamicCompensation4_curl_eq] at hsum
      simp at hsum
  have h1_fail : ∃ v : TauCeti.CoordinateSpace 4,
      IsAdmissibleVelocity (fun _ : Fin 1 ↦ dynamicCompensation4Covector 1) q v ∧
      ¬IsPfaffianChetaevOrthogonal (fun _ : Fin 1 ↦ dynamicCompensation4Covector 1) q v 0 := by
    refine ⟨WithLp.toLp 2 ![1, 0, 0, 0], ?_, ?_⟩
    · rw [isAdmissibleVelocity_iff]; intro μ; fin_cases μ
      rw [linearConstraint_apply, Fin.sum_univ_four]; simp [dynamicCompensation4Covector]
    · rw [isPfaffianChetaevOrthogonal_iff]; intro h
      have hδ : IsAdmissibleVelocity (fun _ : Fin 1 ↦ dynamicCompensation4Covector 1) q
          (WithLp.toLp 2 ![0, -q 0, 1, 0]) := by
        rw [isAdmissibleVelocity_iff]; intro μ; fin_cases μ
        rw [linearConstraint_apply, Fin.sum_univ_four]; simp [dynamicCompensation4Covector]
      have hsum := h (WithLp.toLp 2 ![0, -q 0, 1, 0]) hδ
      rw [Fin.sum_univ_four] at hsum
      simp_rw [Fin.sum_univ_four, hcurl_single, dynamicCompensation4_curl_eq] at hsum
      simp at hsum
  have hobs01 : ∀ ν : Fin 2,
      chetaevObstruction dynamicCompensation4Covector (by omega) q ν 0 1 = 0 := by
    intro ν; fin_cases ν <;>
      rw [obstruction_k2_formula, hi24_0, hi24_1, h04, h14] <;>
      simp_rw [dynamicCompensation4_curl_eq] <;>
      simp [Matrix.pairMinor_eq, dynamicCompensation4Covector]
  have hobs : ∀ (ν : Fin 2) (i j : Fin 2),
      chetaevObstruction dynamicCompensation4Covector (by omega) q ν i j = 0 := by
    intro ν i j
    fin_cases i <;> fin_cases j <;> dsimp
    · exact obstruction_diag dynamicCompensation4Covector (by omega) q ν 0
    · exact hobs01 ν
    · rw [obstruction_skew, hobs01 ν, neg_zero]
    · exact obstruction_diag dynamicCompensation4Covector (by omega) q ν 1
  refine ⟨by rw [hD]; exact one_ne_zero, by rw [h0_single]; exact one_ne_zero,
    by rw [h1_single]; norm_num, h0_fail, h1_fail, hobs, ?_⟩
  exact (theorem1_chetaev_obstruction_iff dynamicCompensation4Covector (by omega) q
    (by rw [hD]; exact one_ne_zero)).2 hobs

end FrobeniusAndCompensationSection

end Papers.arxiv_2602_03869
