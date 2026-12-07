module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Humpherys, "Riccati Stability
   Without Auxiliary Matrices", arXiv:2609.06275, https://arxiv.org/abs/2609.06275v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OperatorSpace.CStarAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2609_06275.MainCharacterization

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2609_06275.ContinuousMapOperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Bisection Computation and Operator-Space Spectral Radius Interpretation

Formalizes Section 5 (`Riccati_final.tex`, lines 364–386) of Jeffrey Humpherys, *Riccati
Stability Without Auxiliary Matrices* (`arXiv:2609.06275v2`):

1. **Bisection via scaled Riccati stability & LMI feasibility (`Riccati_final.tex`:367–372)**:
   for `γ > 0`, `A.IsHurwitzStable ∧ ρ_R(A, B) < γ ↔ IsRiccatiStable A (γ⁻¹ • B)`, LMI
   formulation via `riccatiLMI`, and infimal characterization
   `ρ_R(A, B) = inf {γ > 0 | IsRiccatiStable A (γ⁻¹ • B)}`.
2. **Entry-span operator space `resolventEntrySpace` and Shalit–Shamovich similarity radius
   (`Riccati_final.tex`:374–384)**: extends `G_{A,B}` continuously to `OnePoint ℝ` with value `0`
   at `∞`, defines `resolventEntrySpace A B hA : Submodule ℂ C(OnePoint ℝ, ℂ)` and
   `opSpaceSimilarityRadius d X = inf_{S ∈ GL_d(ℂ)} ‖S⁻¹ X S‖_{M_d(E)}`, identifies the similarity
   norm with the quadratic metric `H = S⁻ᴴ S⁻¹`, and uses
   `Papers.arxiv_2609_06275.continuousMap_matrixNorm_eq` to prove
   `opSpaceSimilarityRadius d (resolventEntryMatrix A B hA) = riccatiCovRadius A B`.

## Main declarations

- `Papers.arxiv_2609_06275.isRiccatiStable_smul_inv_iff`,
  `Papers.arxiv_2609_06275.riccatiCovRadius_lt_iff_isRiccatiStable_smul_inv`,
  `Papers.arxiv_2609_06275.riccatiCovRadius_lt_iff_exists_lmi_smul_inv`,
  `Papers.arxiv_2609_06275.riccatiCovRadius_eq_sInf_isRiccatiStable_smul_inv`.
- `Papers.arxiv_2609_06275.resolventOnePointFun`,
  `Papers.arxiv_2609_06275.resolventOnePointMatrix`,
  `Papers.arxiv_2609_06275.resolventEntrySpace`,
  `Papers.arxiv_2609_06275.resolventEntryMatrix`,
  `Papers.arxiv_2609_06275.opSpaceSimilarityRadius`.
- `Papers.arxiv_2609_06275.norm_ellipsoidalConj_inv_conjTranspose_mul_inv`,
  `Papers.arxiv_2609_06275.matrixNorm_opBimodule_resolventEntryMatrix_eq`,
  `Papers.arxiv_2609_06275.opSpaceSimilarityRadius_resolventEntryMatrix_eq_riccatiCovRadius_fin`,
  `Papers.arxiv_2609_06275.opSpaceSimilarityRadius_resolventEntryMatrix_eq_riccatiCovRadius`.

## Source correspondence

`arXiv:2609.06275v2`, Section 5 (`Riccati_final.tex`:364–386):
- Bisection characterization (lines 366–372): `isRiccatiStable_smul_inv_iff`,
  `riccatiCovRadius_lt_iff_isRiccatiStable_smul_inv`,
  `riccatiCovRadius_lt_iff_exists_lmi_smul_inv`,
  `riccatiCovRadius_eq_sInf_isRiccatiStable_smul_inv`.
- Operator-space spectral radius (lines 374–384): `resolventOnePointFun`, `resolventEntrySpace`,
  `resolventEntryMatrix`, `opSpaceSimilarityRadius`,
  `norm_ellipsoidalConj_inv_conjTranspose_mul_inv`,
  `matrixNorm_opBimodule_resolventEntryMatrix_eq`,
  `opSpaceSimilarityRadius_resolventEntryMatrix_eq_riccatiCovRadius_fin`,
  `opSpaceSimilarityRadius_resolventEntryMatrix_eq_riccatiCovRadius`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_06275

/-! ### 1. Bisection Characterization (Section 5) -/

section BisectionAndScaling

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Bisection step (full equivalence, `Riccati_final.tex`:367–371)**: for `γ > 0`,
`(A, γ⁻¹ • B)` is Riccati-stable iff `A` is Hurwitz stable and `ρ_R(A, B) < γ`. -/
theorem isRiccatiStable_smul_inv_iff (A B : Matrix n n ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsRiccatiStable A (γ⁻¹ • B) ↔ A.IsHurwitzStable ∧ riccatiCovRadius A B < γ := by
  rw [isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one,
    riccatiCovRadius_smul_right, abs_of_pos (inv_pos.mpr hγ), inv_mul_lt_one₀ hγ]

/-- **Bisection criterion for Hurwitz `A` (`Riccati_final.tex`:368–370)**: for Hurwitz-stable `A`
and `γ > 0`, `ρ_R(A, B) < γ ↔ IsRiccatiStable A (γ⁻¹ • B)`. -/
theorem riccatiCovRadius_lt_iff_isRiccatiStable_smul_inv {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) {γ : ℝ} (hγ : 0 < γ) :
    riccatiCovRadius A B < γ ↔ IsRiccatiStable A (γ⁻¹ • B) := by
  rw [isRiccatiStable_smul_inv_iff A B hγ, and_iff_right hA]

/-- **Bisection LMI feasibility (`Riccati_final.tex`:372)**: for Hurwitz-stable `A` and `γ > 0`,
`ρ_R(A, B) < γ` iff the block LMI `-riccatiLMI A (γ⁻¹ • B) P Q ≻ 0` is feasible with `P, Q ≻ 0`. -/
theorem riccatiCovRadius_lt_iff_exists_lmi_smul_inv {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) {γ : ℝ} (hγ : 0 < γ) :
    riccatiCovRadius A B < γ ↔
      ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ (-riccatiLMI A (γ⁻¹ • B) P Q).PosDef := by
  rw [riccatiCovRadius_lt_iff_isRiccatiStable_smul_inv hA hγ, isRiccatiStable_iff_exists_lmi]

/-- **Bisection infimal identity**: for Hurwitz-stable `A`,
`ρ_R(A, B) = inf {γ > 0 | IsRiccatiStable A (γ⁻¹ • B)}`. -/
theorem riccatiCovRadius_eq_sInf_isRiccatiStable_smul_inv {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    riccatiCovRadius A B = sInf {γ : ℝ | 0 < γ ∧ IsRiccatiStable A (γ⁻¹ • B)} := by
  have hset : {γ : ℝ | 0 < γ ∧ IsRiccatiStable A (γ⁻¹ • B)} = Set.Ioi (riccatiCovRadius A B) := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    refine ⟨fun ⟨hγ, hRic⟩ ↦ (riccatiCovRadius_lt_iff_isRiccatiStable_smul_inv hA hγ).mpr hRic,
      fun hlt ↦ ?_⟩
    have hγ : 0 < γ := (riccatiCovRadius_nonneg A B).trans_lt hlt
    exact ⟨hγ, (riccatiCovRadius_lt_iff_isRiccatiStable_smul_inv hA hγ).mp hlt⟩
  rw [hset, csInf_Ioi]

end BisectionAndScaling

/-! ### 2. Resolvent Entry Space `E_{A,B}` and Operator-Space Spectral Radius (Section 5) -/

section ResolventEntrySpaceAndRadius

/-- Scalar entry `(i, j)` of `G_{A,B}` extended continuously to `OnePoint ℝ` with value `0` at
`∞` (`Riccati_final.tex`:374). -/
def resolventOnePointFun {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) (i j : n) : C(OnePoint ℝ, ℂ) :=
  OnePoint.continuousMapMk
    ⟨fun ω ↦ resolventFamily A B ω i j,
      ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_resolventFamily_of_isHurwitzStable hA)))⟩
    0
    (by
      rw [Filter.coclosedCompact_eq_cocompact]
      have h0 : Tendsto (fun M : Matrix n n ℂ ↦ M i j) (nhds 0) (nhds 0) :=
        ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto
      exact h0.comp (tendsto_resolventFamily_zero_cocompact hA))

/-- Evaluation of `resolventOnePointFun` at a finite real frequency `ω : ℝ`. -/
@[simp, grind =]
theorem resolventOnePointFun_coe {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) (i j : n) (ω : ℝ) :
    resolventOnePointFun A B hA i j (ω : OnePoint ℝ) = resolventFamily A B ω i j := by
  rfl

/-- Evaluation of `resolventOnePointFun` at `∞ : OnePoint ℝ`. -/
@[simp, grind =]
theorem resolventOnePointFun_infty {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) (i j : n) :
    resolventOnePointFun A B hA i j OnePoint.infty = 0 := by
  rfl

/-- Matrix in `Matrix n n C(OnePoint ℝ, ℂ)` formed by the continuous extensions
`resolventOnePointFun A B hA i j`. -/
def resolventOnePointMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) : Matrix n n C(OnePoint ℝ, ℂ) :=
  Matrix.of fun i j ↦ resolventOnePointFun A B hA i j

/-- Definitional unfolding of `resolventOnePointMatrix`. -/
theorem resolventOnePointMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) :
    resolventOnePointMatrix A B hA = Matrix.of fun i j ↦ resolventOnePointFun A B hA i j := by
  rfl

/-- Entrywise evaluation of `resolventOnePointMatrix`. -/
@[simp, grind =]
theorem resolventOnePointMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) (i j : n) :
    resolventOnePointMatrix A B hA i j = resolventOnePointFun A B hA i j := by
  rfl

/-- The complex entry-span operator space `E_{A,B} ⊂ C(ℝ ∪ {∞}, ℂ)` spanned by the scalar
entries of `G_{A,B}` (`Riccati_final.tex`:374). -/
def resolventEntrySpace {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) : Submodule ℂ C(OnePoint ℝ, ℂ) :=
  Submodule.span ℂ (Set.range fun p : n × n ↦ resolventOnePointFun A B hA p.1 p.2)

/-- Definitional unfolding of `resolventEntrySpace`. -/
theorem resolventEntrySpace_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) :
    resolventEntrySpace A B hA =
      Submodule.span ℂ (Set.range fun p : n × n ↦ resolventOnePointFun A B hA p.1 p.2) := by
  rfl

/-- Every scalar entry of `G_{A,B}` belongs to `resolventEntrySpace A B hA`. -/
theorem resolventOnePointFun_mem_resolventEntrySpace {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) (i j : n) :
    resolventOnePointFun A B hA i j ∈ resolventEntrySpace A B hA :=
  Submodule.subset_span ⟨(i, j), rfl⟩

/-- The resolvent family regarded as an `n × n` matrix over `resolventEntrySpace A B hA`
(`Riccati_final.tex`:375). -/
def resolventEntryMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) : Matrix n n (resolventEntrySpace A B hA) :=
  Matrix.of fun i j ↦
    ⟨resolventOnePointFun A B hA i j, resolventOnePointFun_mem_resolventEntrySpace A B hA i j⟩

/-- Definitional unfolding of `resolventEntryMatrix`. -/
theorem resolventEntryMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) :
    resolventEntryMatrix A B hA =
      Matrix.of fun i j ↦
        ⟨resolventOnePointFun A B hA i j,
          resolventOnePointFun_mem_resolventEntrySpace A B hA i j⟩ := by
  rfl

/-- Entrywise subtype-coercion evaluation of `resolventEntryMatrix`. -/
@[simp, grind =]
theorem resolventEntryMatrix_apply_coe {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) (i j : n) :
    ((resolventEntryMatrix A B hA i j : resolventEntrySpace A B hA) : C(OnePoint ℝ, ℂ)) =
      resolventOnePointFun A B hA i j := by
  rfl

/-- The Shalit–Shamovich operator-space similarity radius
`ρ_E(X) = inf_{S ∈ GL_d(ℂ)} ‖S⁻¹ X S‖_{M_d(E)}` (`Riccati_final.tex`:375–379). -/
def opSpaceSimilarityRadius (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (X : Matrix (Fin d) (Fin d) E) : ℝ :=
  sInf (Set.range fun S : Matrix.GeneralLinearGroup (Fin d) ℂ ↦
    OperatorSpace.matrixNorm ℂ d d
      (Matrix.opBimodule (S⁻¹ : Matrix (Fin d) (Fin d) ℂ) X (S : Matrix (Fin d) (Fin d) ℂ)))

/-- Definitional unfolding of `opSpaceSimilarityRadius`. -/
theorem opSpaceSimilarityRadius_def (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (X : Matrix (Fin d) (Fin d) E) :
    opSpaceSimilarityRadius d X =
      sInf (Set.range fun S : Matrix.GeneralLinearGroup (Fin d) ℂ ↦
        OperatorSpace.matrixNorm ℂ d d
          (Matrix.opBimodule (S⁻¹ : Matrix (Fin d) (Fin d) ℂ) X
            (S : Matrix (Fin d) (Fin d) ℂ))) := by
  rfl

end ResolventEntrySpaceAndRadius

/-! ### 3. Operator-Space Spectral Radius Equals Covariance Radius (`Riccati_final.tex`:374–384) -/

section OperatorSpaceSpectralRadiusIdentity

private lemma l2OpNorm_eq_norm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : Matrix.l2OpNorm M = ‖M‖ := by
  rw [Matrix.l2OpNorm_def, ← Matrix.l2_opNorm_toEuclideanCLM]
  rfl

private lemma eval_opBimodule_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    {d : ℕ} (e : n ≃ Fin d) (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable)
    (α : Matrix (Fin d) (Fin d) ℂ) (β : Matrix (Fin d) (Fin d) ℂ) (x : OnePoint ℝ) :
    (Matrix.opBimodule α
        ((Matrix.reindex e e (resolventEntryMatrix A B hA)).map
          (resolventEntrySpace A B hA).subtype) β).map (fun f ↦ f x) =
      match x with
      | (ω : ℝ) => α * Matrix.reindex e e (resolventFamily A B ω) * β
      | OnePoint.infty => 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.opBimodule_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Submodule.coe_subtype, resolventEntryMatrix_apply_coe,
    ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply]
  cases x with
  | infty => simp
  | coe ω =>
    simp only [Pi.smul_apply, smul_eq_mul, resolventOnePointFun_coe, Matrix.mul_apply,
      Matrix.submatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- For `S ∈ GL_d(ℂ)` and `X = G_{A,B}`, the operator-space matrix norm of `S⁻¹ X S` in
`M_d(E_{A,B})` equals `sup_{ω ∈ ℝ} ‖S⁻¹ G_{A,B}(ω) S‖₂` (`Riccati_final.tex`:380). -/
theorem matrixNorm_opBimodule_resolventEntryMatrix_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsHurwitzStable) (S : Matrix.GeneralLinearGroup (Fin d) ℂ) :
    OperatorSpace.matrixNorm ℂ d d
        (Matrix.opBimodule (S⁻¹ : Matrix (Fin d) (Fin d) ℂ) (resolventEntryMatrix A B hA)
          (S : Matrix (Fin d) (Fin d) ℂ)) =
      sSup (Set.range fun ω : ℝ ↦
        ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * resolventFamily A B ω *
          (S : Matrix (Fin d) (Fin d) ℂ)‖) := by
  have he : Matrix.reindex (Equiv.refl (Fin d)) (Equiv.refl (Fin d))
      (resolventEntryMatrix A B hA) = resolventEntryMatrix A B hA := by
    ext i j; rfl
  rw [Submodule.matrixNorm_apply, Matrix.map_opBimodule, continuousMap_matrixNorm_eq]
  have hpt : ∀ x : OnePoint ℝ,
      Matrix.l2OpNorm ((Matrix.opBimodule (S⁻¹ : Matrix (Fin d) (Fin d) ℂ)
        ((resolventEntryMatrix A B hA).map (resolventEntrySpace A B hA).subtype)
          (S : Matrix (Fin d) (Fin d) ℂ)).map fun f ↦ f x) =
        x.elim 0 fun ω ↦
          ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * resolventFamily A B ω *
            (S : Matrix (Fin d) (Fin d) ℂ)‖ := by
    intro x
    have hev := eval_opBimodule_resolvent (Equiv.refl (Fin d)) A B hA
      (S⁻¹ : Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin d) ℂ) x
    rw [he] at hev
    rw [hev]
    cases x with
    | infty => simp
    | coe ω =>
      simp only [OnePoint.elim_some, l2OpNorm_eq_norm]
      rfl
  simp_rw [hpt]
  have hbddR : BddAbove (Set.range fun ω : ℝ ↦
      ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * resolventFamily A B ω *
        (S : Matrix (Fin d) (Fin d) ℂ)‖) := by
    have hcont : Continuous fun ω : ℝ ↦
        ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * resolventFamily A B ω *
          (S : Matrix (Fin d) (Fin d) ℂ)‖ :=
      ((continuous_const.mul (continuous_resolventFamily_of_isHurwitzStable hA)).mul
        continuous_const).norm
    have hlim : Tendsto (fun ω : ℝ ↦
        ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * resolventFamily A B ω *
          (S : Matrix (Fin d) (Fin d) ℂ)‖) (cocompact ℝ) (nhds 0) := by
      have h0 : Tendsto (fun M : Matrix (Fin d) (Fin d) ℂ ↦
          ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * M * (S : Matrix (Fin d) (Fin d) ℂ)‖)
          (nhds 0) (nhds 0) := by
        have hcont0 : Continuous fun M : Matrix (Fin d) (Fin d) ℂ ↦
            ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * M * (S : Matrix (Fin d) (Fin d) ℂ)‖ := by
          fun_prop
        simpa only [Matrix.mul_zero, Matrix.zero_mul, norm_zero] using
          (hcont0.continuousAt (x := (0 : Matrix (Fin d) (Fin d) ℂ))).tendsto
      exact h0.comp (tendsto_resolventFamily_zero_cocompact hA)
    obtain ⟨K, hK_comp, hK_out⟩ := Filter.mem_cocompact'.mp
      ((tendsto_nhds.mp hlim) (Set.Iio 1) isOpen_Iio zero_lt_one)
    obtain ⟨M₀, hM₀⟩ := hK_comp.bddAbove_image hcont.continuousOn
    refine ⟨max M₀ 1, ?_⟩
    rintro _ ⟨ω, rfl⟩
    by_cases hω : ω ∈ K
    · exact (hM₀ ⟨ω, hω, rfl⟩).trans (le_max_left _ _)
    · have hnot : ¬ (1 : ℝ) ≤ ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * resolventFamily A B ω *
          (S : Matrix (Fin d) (Fin d) ℂ)‖ := by
        intro hge
        exact hω (hK_out (by simpa using hge))
      exact (not_le.mp hnot).le.trans (le_max_right _ _)
  have hbddOP : BddAbove (Set.range fun x : OnePoint ℝ ↦
      x.elim 0 fun ω ↦ ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * resolventFamily A B ω *
        (S : Matrix (Fin d) (Fin d) ℂ)‖) := by
    obtain ⟨M, hM⟩ := hbddR
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    cases x with
    | infty => exact le_max_right _ _
    | coe ω => exact (hM ⟨ω, rfl⟩).trans (le_max_left _ _)
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
  · rintro _ ⟨x, rfl⟩
    cases x with
    | infty => exact (norm_nonneg _).trans (le_csSup hbddR ⟨0, rfl⟩)
    | coe ω => exact le_csSup hbddR ⟨ω, rfl⟩
  · rintro _ ⟨ω, rfl⟩
    exact le_csSup hbddOP ⟨(ω : OnePoint ℝ), rfl⟩

/-- **Polar-metric conjugation identity (`Riccati_final.tex`:380)**: for `S ∈ GL n ℂ` and
`H = S⁻ᴴ * S⁻¹`, `H` is positive definite and `‖H^{1/2} X H^{-1/2}‖₂ = ‖S⁻¹ X S‖₂` for every
`X : Matrix n n ℂ`. -/
theorem norm_ellipsoidalConj_inv_conjTranspose_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix.GeneralLinearGroup n ℂ) (X : Matrix n n ℂ) :
    let H : Matrix n n ℂ := (S⁻¹ : Matrix n n ℂ)ᴴ * (S⁻¹ : Matrix n n ℂ)
    H.PosDef ∧ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖ =
      ‖(S⁻¹ : Matrix n n ℂ) * X * (S : Matrix n n ℂ)‖ := by
  intro H
  have hSinv_unit : IsUnit (S⁻¹ : Matrix n n ℂ) := by
    rw [← Matrix.coe_units_inv S]
    exact (S⁻¹).isUnit
  have hS_unit : IsUnit (S : Matrix n n ℂ) := S.isUnit
  have hSinv_inj : Function.Injective (S⁻¹ : Matrix n n ℂ).mulVec :=
    Matrix.mulVec_injective_of_isUnit hSinv_unit
  have hH_pos : H.PosDef := Matrix.PosDef.conjTranspose_mul_self _ hSinv_inj
  have hSSinv : (S : Matrix n n ℂ) * (S⁻¹ : Matrix n n ℂ) = 1 := by
    rw [← Matrix.coe_units_inv S]
    exact Units.mul_inv S
  have hSinvS : (S⁻¹ : Matrix n n ℂ) * (S : Matrix n n ℂ) = 1 := by
    rw [← Matrix.coe_units_inv S]
    exact Units.inv_mul S
  have hnorm_iff : ∀ {γ : ℝ}, 0 ≤ γ →
      (‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖ ≤ γ ↔
        ‖(S⁻¹ : Matrix n n ℂ) * X * (S : Matrix n n ℂ)‖ ≤ γ) := fun {γ} hγ ↦ by
    rw [← ellipsoidalConj_def, norm_ellipsoidalConj_le_iff_of_posDef hH_pos X hγ,
      l2_opNorm_le_iff_posSemidef _ hγ]
    have hconj : star (S : Matrix n n ℂ) * ((γ ^ 2 : ℝ) • H - Xᴴ * H * X) *
        (S : Matrix n n ℂ) =
        (γ ^ 2 : ℝ) • (1 : Matrix n n ℂ) -
          ((S⁻¹ : Matrix n n ℂ) * X * (S : Matrix n n ℂ))ᴴ *
            ((S⁻¹ : Matrix n n ℂ) * X * (S : Matrix n n ℂ)) := by
      have h1 : (S : Matrix n n ℂ)ᴴ * H * (S : Matrix n n ℂ) = 1 := by
        calc (S : Matrix n n ℂ)ᴴ * ((S⁻¹ : Matrix n n ℂ)ᴴ * (S⁻¹ : Matrix n n ℂ)) *
              (S : Matrix n n ℂ)
            = ((S⁻¹ : Matrix n n ℂ) * (S : Matrix n n ℂ))ᴴ *
                ((S⁻¹ : Matrix n n ℂ) * (S : Matrix n n ℂ)) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hSinvS, Matrix.conjTranspose_one, Matrix.mul_one]
      have h2 : (S : Matrix n n ℂ)ᴴ * (Xᴴ * H * X) * (S : Matrix n n ℂ) =
          ((S⁻¹ : Matrix n n ℂ) * X * (S : Matrix n n ℂ))ᴴ *
            ((S⁻¹ : Matrix n n ℂ) * X * (S : Matrix n n ℂ)) := by
        simp only [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      calc star (S : Matrix n n ℂ) * ((γ ^ 2 : ℝ) • H - Xᴴ * H * X) * (S : Matrix n n ℂ)
          = (S : Matrix n n ℂ)ᴴ * ((γ ^ 2 : ℝ) • H - Xᴴ * H * X) * (S : Matrix n n ℂ) := rfl
        _ = (γ ^ 2 : ℝ) • ((S : Matrix n n ℂ)ᴴ * H * (S : Matrix n n ℂ)) -
              (S : Matrix n n ℂ)ᴴ * (Xᴴ * H * X) * (S : Matrix n n ℂ) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by rw [h1, h2]
    rw [← (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hS_unit), hconj]
  refine ⟨hH_pos, le_antisymm ?_ ?_⟩
  · exact (hnorm_iff (norm_nonneg _)).mpr le_rfl
  · exact (hnorm_iff (norm_nonneg _)).mp le_rfl

private lemma bddBelow_ellipsoidal_range_fin {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsHurwitzStable) :
    BddBelow ((fun H : Matrix (Fin d) (Fin d) ℂ ↦ sSup (Set.range fun ω : ℝ ↦
      ‖CFC.sqrt H * resolventFamily A B ω * (CFC.sqrt H)⁻¹‖)) '' {H | H.PosDef}) :=
  ⟨0, fun _ ⟨H, _, hr⟩ ↦ hr ▸ le_csSup_of_le
    (bddAbove_ellipsoidalNorm_resolventRange hA H) ⟨0, rfl⟩ (norm_nonneg _)⟩

/-- **Operator-space spectral radius equals covariance radius on `Fin d`
(`Riccati_final.tex`:374–384)**: for Hurwitz-stable `A`,
`ρ_{E_{A,B}}(G_{A,B}) = ρ_R(A, B)`. -/
theorem opSpaceSimilarityRadius_resolventEntryMatrix_eq_riccatiCovRadius_fin {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHurwitzStable) :
    opSpaceSimilarityRadius d (resolventEntryMatrix A B hA) = riccatiCovRadius A B := by
  rw [opSpaceSimilarityRadius_def, riccatiCovRadius_eq_sInf_sSup_ellipsoidalNorm_range hA]
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, rfl⟩
    rw [matrixNorm_opBimodule_resolventEntryMatrix_eq]
    refine ⟨(S⁻¹ : Matrix (Fin d) (Fin d) ℂ)ᴴ * (S⁻¹ : Matrix (Fin d) (Fin d) ℂ),
      (norm_ellipsoidalConj_inv_conjTranspose_mul_inv S 0).1, ?_⟩
    have hfn : (fun ω : ℝ ↦
        ‖CFC.sqrt ((S⁻¹ : Matrix (Fin d) (Fin d) ℂ)ᴴ * (S⁻¹ : Matrix (Fin d) (Fin d) ℂ)) *
          resolventFamily A B ω *
          (CFC.sqrt ((S⁻¹ : Matrix (Fin d) (Fin d) ℂ)ᴴ *
            (S⁻¹ : Matrix (Fin d) (Fin d) ℂ)))⁻¹‖) =
        (fun ω : ℝ ↦
          ‖(S⁻¹ : Matrix (Fin d) (Fin d) ℂ) * resolventFamily A B ω *
            (S : Matrix (Fin d) (Fin d) ℂ)‖) :=
      funext fun ω ↦ (norm_ellipsoidalConj_inv_conjTranspose_mul_inv S (resolventFamily A B ω)).2
    rw [hfn]
  · rintro ⟨H, hH, rfl⟩
    let u : Matrix.GeneralLinearGroup (Fin d) ℂ := (hH.isStrictlyPositive.isUnit_cfcSqrt H).unit
    refine ⟨u⁻¹, ?_⟩
    rw [matrixNorm_opBimodule_resolventEntryMatrix_eq]
    have hu_inv : ((u⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)⁻¹ =
        CFC.sqrt H := by
      rw [← Matrix.coe_units_inv (u⁻¹), inv_inv]
      rfl
    have hu_val : ((u⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
        (CFC.sqrt H)⁻¹ :=
      Matrix.coe_units_inv u
    have hfn : (fun ω : ℝ ↦
        ‖((u⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)⁻¹ *
          resolventFamily A B ω *
          ((u⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)‖) =
        (fun ω : ℝ ↦ ‖CFC.sqrt H * resolventFamily A B ω * (CFC.sqrt H)⁻¹‖) :=
      funext fun ω ↦ by rw [hu_inv, hu_val]
    rw [hfn]

private lemma l2OpNorm_reindex_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (M : Matrix n n ℂ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  rw [← l2OpNorm_eq_norm, ← l2OpNorm_eq_norm, Matrix.l2OpNorm_reindex]

private def glReindexEquiv {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m) :
    Matrix.GeneralLinearGroup n ℂ ≃* Matrix.GeneralLinearGroup m ℂ :=
  Units.mapEquiv (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.toMulEquiv

/-- **Operator-space spectral radius equals covariance radius on arbitrary finite index types
(`Riccati_final.tex`:374–384)**: for every `[Fintype n] [DecidableEq n]` and Hurwitz-stable `A`,
`opSpaceSimilarityRadius (Fintype.card n) ((resolventEntryMatrix A B hA).reindex e e) = ρ_R(A, B)`
where `e = Fintype.equivFin n`. -/
theorem opSpaceSimilarityRadius_resolventEntryMatrix_eq_riccatiCovRadius {n : Type*}
    [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) (hA : A.IsHurwitzStable) :
    opSpaceSimilarityRadius (Fintype.card n)
        (Matrix.reindex (Fintype.equivFin n) (Fintype.equivFin n) (resolventEntryMatrix A B hA)) =
      riccatiCovRadius A B := by
  let e := Fintype.equivFin n
  let Ae : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ := Matrix.reindex e e A
  let Be : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ := Matrix.reindex e e B
  have hAe : Ae.IsHurwitzStable := (Matrix.isHurwitzStable_reindex_iff e A).mpr hA
  have hG : ∀ ω : ℝ, resolventFamily Ae Be ω = Matrix.reindex e e (resolventFamily A B ω) := by
    intro ω
    have hAmap : Ae.map Complex.ofReal = Matrix.reindex e e (A.map Complex.ofReal) := by
      ext i j; simp [Ae]
    have hBmap : Be.map Complex.ofReal = Matrix.reindex e e (B.map Complex.ofReal) := by
      ext i j; simp [Be]
    have hR : (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin (Fintype.card n))
        (Fin (Fintype.card n)) ℂ) - Ae.map Complex.ofReal =
        Matrix.reindex e e ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) -
          A.map Complex.ofReal) := by
      ext i j
      by_cases hij : i = j <;>
        simp [hAmap, hij, Matrix.reindex_apply, e.symm.injective.eq_iff]
    have hRinv : ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin (Fintype.card n))
        (Fin (Fintype.card n)) ℂ) - Ae.map Complex.ofReal)⁻¹ =
        Matrix.reindex e e (((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) -
          A.map Complex.ofReal)⁻¹) := by
      rw [hR]
      simp [Matrix.reindex_apply]
    rw [resolventFamily_eq, resolventFamily_eq, hRinv, hBmap, Matrix.reindex_apply,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hM_coe :
      (Matrix.reindex e e (resolventEntryMatrix A B hA)).map (resolventEntrySpace A B hA).subtype =
        (resolventEntryMatrix Ae Be hAe).map (resolventEntrySpace Ae Be hAe).subtype := by
    ext i j x
    cases x with
    | infty => simp
    | coe ω =>
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Submodule.coe_subtype, resolventEntryMatrix_apply_coe, resolventOnePointFun_coe, hG ω]
  have hnorm_S : ∀ S : Matrix.GeneralLinearGroup (Fin (Fintype.card n)) ℂ,
      OperatorSpace.matrixNorm ℂ (Fintype.card n) (Fintype.card n)
        (Matrix.opBimodule (S⁻¹ : Matrix _ _ ℂ)
          (Matrix.reindex e e (resolventEntryMatrix A B hA)) (S : Matrix _ _ ℂ)) =
      OperatorSpace.matrixNorm ℂ (Fintype.card n) (Fintype.card n)
        (Matrix.opBimodule (S⁻¹ : Matrix _ _ ℂ) (resolventEntryMatrix Ae Be hAe)
          (S : Matrix _ _ ℂ)) := fun S ↦ by
    rw [Submodule.matrixNorm_apply, Submodule.matrixNorm_apply, Matrix.map_opBimodule,
      Matrix.map_opBimodule, hM_coe]
  have hleft : opSpaceSimilarityRadius (Fintype.card n)
      (Matrix.reindex e e (resolventEntryMatrix A B hA)) =
      opSpaceSimilarityRadius (Fintype.card n) (resolventEntryMatrix Ae Be hAe) := by
    rw [opSpaceSimilarityRadius_def, opSpaceSimilarityRadius_def, funext hnorm_S]
  have hright : riccatiCovRadius Ae Be = riccatiCovRadius A B := by
    rw [riccatiCovRadius_eq_sInf_sSup_ellipsoidalNorm_range hAe,
      riccatiCovRadius_eq_sInf_sSup_ellipsoidalNorm_range hA]
    congr 1; ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨He, hHe, rfl⟩
      refine ⟨Matrix.reindex e.symm e.symm He,
        by simpa [Matrix.reindex_apply] using hHe.submatrix e.injective, ?_⟩
      let U := (glReindexEquiv e.symm)
        ⟨CFC.sqrt He, (CFC.sqrt He)⁻¹,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
            (hHe.isStrictlyPositive.isUnit_cfcSqrt He)),
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
            (hHe.isStrictlyPositive.isUnit_cfcSqrt He))⟩
      have hU_val : (U : Matrix n n ℂ) = Matrix.reindex e.symm e.symm (CFC.sqrt He) := rfl
      have hsqrt_re : CFC.sqrt (Matrix.reindex e.symm e.symm He) = (U : Matrix n n ℂ) := by
        have hU_psd : (U : Matrix n n ℂ).PosSemidef := by
          have hs := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg He)
          simpa [hU_val, Matrix.reindex_apply] using hs.submatrix e.symm.symm
        have hU_sq : (U : Matrix n n ℂ) ^ 2 = Matrix.reindex e.symm e.symm He := by
          rw [show (U : Matrix n n ℂ) = Matrix.reindexAlgEquiv ℂ ℂ e.symm (CFC.sqrt He) from rfl,
            ← map_pow, sq, CFC.sqrt_mul_sqrt_self He hHe.posSemidef.nonneg]
          rfl
        rw [← hU_sq, CFC.sqrt_sq _ hU_psd.nonneg]
      have hUinv : (CFC.sqrt (Matrix.reindex e.symm e.symm He))⁻¹ =
          Matrix.reindex e.symm e.symm (CFC.sqrt He)⁻¹ := by
        rw [hsqrt_re]
        exact Matrix.inv_eq_right_inv (by
          rw [show (U : Matrix n n ℂ) * Matrix.reindex e.symm e.symm (CFC.sqrt He)⁻¹ =
              Matrix.reindexAlgEquiv ℂ ℂ e.symm (CFC.sqrt He * (CFC.sqrt He)⁻¹) from
              (map_mul (Matrix.reindexAlgEquiv ℂ ℂ e.symm) _ _).symm,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
              (hHe.isStrictlyPositive.isUnit_cfcSqrt He)), map_one])
      refine congrArg (fun f : ℝ → ℝ ↦ sSup (Set.range f)) (funext fun ω ↦ ?_)
      rw [hUinv, hsqrt_re, hU_val, hG ω, ← l2OpNorm_reindex_self e]
      have hconj : Matrix.reindex e e (Matrix.reindex e.symm e.symm (CFC.sqrt He) *
            resolventFamily A B ω * Matrix.reindex e.symm e.symm (CFC.sqrt He)⁻¹) =
          CFC.sqrt He * Matrix.reindex e e (resolventFamily A B ω) * (CFC.sqrt He)⁻¹ := by
        change Matrix.reindexAlgEquiv ℂ ℂ e _ = _
        rw [map_mul, map_mul]
        congr 1 <;> [congr 1; skip] <;>
          exact by change Matrix.reindex e e _ = _; ext i j; simp
      rw [hconj]
    · rintro ⟨H, hH, rfl⟩
      refine ⟨Matrix.reindex e e H,
        by simpa [Matrix.reindex_apply] using hH.submatrix e.symm.injective, ?_⟩
      have hsqrt_re : CFC.sqrt (Matrix.reindex e e H) = Matrix.reindex e e (CFC.sqrt H) := by
        have hs := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
        have hs_re : (Matrix.reindex e e (CFC.sqrt H)).PosSemidef := by
          simpa [Matrix.reindex_apply] using hs.submatrix e.symm
        have hsq : (Matrix.reindex e e (CFC.sqrt H)) ^ 2 = Matrix.reindex e e H := by
          rw [show Matrix.reindex e e (CFC.sqrt H) =
              Matrix.reindexAlgEquiv ℂ ℂ e (CFC.sqrt H) from rfl,
            ← map_pow, sq, CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
          rfl
        rw [← hsq, CFC.sqrt_sq _ hs_re.nonneg]
      have hinv_re : (CFC.sqrt (Matrix.reindex e e H))⁻¹ = Matrix.reindex e e (CFC.sqrt H)⁻¹ := by
        rw [hsqrt_re]
        exact Matrix.inv_eq_right_inv (by
          rw [show Matrix.reindex e e (CFC.sqrt H) * Matrix.reindex e e (CFC.sqrt H)⁻¹ =
              Matrix.reindexAlgEquiv ℂ ℂ e (CFC.sqrt H * (CFC.sqrt H)⁻¹) from
              (map_mul (Matrix.reindexAlgEquiv ℂ ℂ e) _ _).symm,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
              (hH.isStrictlyPositive.isUnit_cfcSqrt H)), map_one])
      refine congrArg (fun f : ℝ → ℝ ↦ sSup (Set.range f)) (funext fun ω ↦ ?_)
      rw [hinv_re, hsqrt_re, hG ω, ← l2OpNorm_reindex_self e]
      have hconj : Matrix.reindex e e (CFC.sqrt H * resolventFamily A B ω * (CFC.sqrt H)⁻¹) =
          Matrix.reindex e e (CFC.sqrt H) * Matrix.reindex e e (resolventFamily A B ω) *
            Matrix.reindex e e (CFC.sqrt H)⁻¹ := by
        change Matrix.reindexAlgEquiv ℂ ℂ e _ = _
        rw [map_mul, map_mul]
        rfl
      rw [hconj]
  rw [hleft, opSpaceSimilarityRadius_resolventEntryMatrix_eq_riccatiCovRadius_fin Ae Be hAe, hright]

end OperatorSpaceSpectralRadiusIdentity

end Papers.arxiv_2609_06275
