module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Causal Optimizer Interaction
   Calculus: Hidden Geometric Relaxation and Identifiable Interventions", arXiv:2607.07206 (v2),
   https://arxiv.org/abs/2607.07206v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_07206.CausalRealization
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Extension.Linear

/-!
# Experimental Gauge, Sharp Quotient Stability, and Intervention Complexity

Formalizes experimental gauge geometry, sharp Moore--Penrose quotient stability, exact fixed and
adaptive intervention complexity, passive impossibility, falsifiable out-of-sample prediction, and
the unified causal--interventional representation from Section 4 and Appendix A.3--A.6 of Zavier Li
(`arXiv:2607.07206v2`).

## Main declarations
* `Papers.arxiv_2607_07206.piLpEquivProdEuclidean`, `finrank_ker_incidenceObsEuclidean`,
  `compatibleFiberAffine`, `injective_incidenceObsEuclidean_iff`, `passiveDesign`,
  `rank_incidenceMatrix_passiveDesign`, `quotient_stability_incidenceObsEuclidean`,
  `quotient_stability_sharp_incidenceObsEuclidean`
* `Papers.arxiv_2607_07206.isUnit_saturatedIncidenceMatrix`, `AdaptiveQueryScheme`,
  `RandomizedQueryScheme`, `not_almost_sure_randomized_lt_card`, `exactInterventionComplexity`,
  `exactInterventionComplexity_eq_card`, `booleanOrderSupport`, `card_booleanOrderSupport`,
  `existsUnique_effect_and_predict_of_full_rank`, `universal_interventional_calculus`

## Source correspondence
* `sections/04_universal_representation.tex`, `appendix/a_universal_proof.tex` (Sections A.3--A.6).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2607_07206
open MeasureTheory Finset Matrix
open scoped RealInnerProductSpace Kronecker

/-! ### 1. Complete experimental gauge, Kronecker coordinates, and passive impossibility -/
private theorem incidenceObsEuclidean_eq_matrixTensorIdLin {P D H : Type*} [LE P]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] (a : D → P) (K : Finset P) :
    incidenceObsEuclidean a K H = matrixTensorIdLin (incidenceMatrix a K) H := by ext ζ i; simp
/-- Isometric equivalence between `PiLp 2` of `EuclideanSpace ℝ (Fin d)` and product coordinates. -/
noncomputable def piLpEquivProdEuclidean (κ : Type*) [Fintype κ] (d : ℕ) :
    PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (κ × Fin d) :=
  { toFun := fun x ↦ WithLp.toLp 2 fun p : κ × Fin d ↦ (x.ofLp p.1).ofLp p.2
    invFun := fun y ↦ WithLp.toLp 2 fun t : κ ↦ WithLp.toLp 2 fun j : Fin d ↦ y.ofLp (t, j)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun t _ ↦
        (PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ) (x.ofLp t)).symm }
/-- Pointwise evaluation of `piLpEquivProdEuclidean`. -/
@[simp] theorem piLpEquivProdEuclidean_apply {κ : Type*} [Fintype κ] {d : ℕ}
    (x : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin d))) (p : κ × Fin d) :
    (piLpEquivProdEuclidean κ d x).ofLp p = (x.ofLp p.1).ofLp p.2 := by rfl
/-- `piLpEquivProdEuclidean` intertwines `incidenceObsEuclidean` with `incidenceKronecker a K d`. -/
theorem piLpEquivProdEuclidean_incidenceObsEuclidean {P D : Type*} [LE P] [Fintype D]
    [DecidableEq P] (a : D → P) (K : Finset P) (d : ℕ)
    (ζ : PiLp 2 (fun _ : K ↦ EuclideanSpace ℝ (Fin d))) :
    piLpEquivProdEuclidean D d (incidenceObsEuclidean a K (EuclideanSpace ℝ (Fin d)) ζ) =
      (incidenceKronecker a K d).toEuclideanLin (piLpEquivProdEuclidean K d ζ) := by
  ext ⟨i, j⟩; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply]
private noncomputable def piLpOrthonormalBlockEquiv (κ : Type*) [Fintype κ] {ι H : Type*}
    [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : OrthonormalBasis ι ℝ H) :
    PiLp 2 (fun _ : κ ↦ H) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ κ) :=
  { toFun := fun x ↦ WithLp.toLp 2 fun j : ι ↦ WithLp.toLp 2 fun t : κ ↦ (b.repr (x.ofLp t)).ofLp j
    invFun := fun y ↦ WithLp.toLp 2 fun t ↦ b.repr.symm (WithLp.toLp 2 fun j ↦ (y.ofLp j).ofLp t)
    left_inv := fun x ↦ by ext t; simp, right_inv := fun y ↦ by ext j t; simp
    map_add' := fun x y ↦ by
      ext j t; exact congrArg (·.ofLp j) (map_add b.repr (x.ofLp t) (y.ofLp t))
    map_smul' := fun c x ↦ by
      ext j t; exact congrArg (·.ofLp j) (map_smul b.repr c (x.ofLp t))
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp_rw [PiLp.norm_sq_eq_of_L2]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change ∑ j : ι, ‖(b.repr (x.ofLp t)).ofLp j‖ ^ 2 = ‖x.ofLp t‖ ^ 2
      rw [← PiLp.norm_sq_eq_of_L2, LinearIsometryEquiv.norm_map] }
private theorem piLpOrthonormalBlockEquiv_matrixTensorIdLin {D K ι H : Type*} [Fintype D]
    [Fintype K] [DecidableEq K] [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : OrthonormalBasis ι ℝ H) (X : Matrix D K ℝ) (ζ : PiLp 2 (fun _ : K ↦ H)) (j : ι) :
    (piLpOrthonormalBlockEquiv D b (matrixTensorIdLin X H ζ)).ofLp j =
      X.toEuclideanLin ((piLpOrthonormalBlockEquiv K b ζ).ofLp j) := by
  ext i; simp [piLpOrthonormalBlockEquiv, matrixTensorIdLin_apply, map_sum, map_smul,
    Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
private theorem mem_ker_matrixTensorIdLin_iff {D' K' ι H : Type*} [Finite D'] [Fintype K']
    [DecidableEq K'] [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : OrthonormalBasis ι ℝ H) (X : Matrix D' K' ℝ) (z : PiLp 2 (fun _ : K' ↦ H)) :
    z ∈ LinearMap.ker (matrixTensorIdLin X H) ↔
      ∀ j, (piLpOrthonormalBlockEquiv K' b z).ofLp j ∈ LinearMap.ker X.toEuclideanLin := by
  cases nonempty_fintype D'; rw [LinearMap.mem_ker,
    ← (piLpOrthonormalBlockEquiv D' b).map_eq_zero_iff, PiLp.ext_iff]
  simp [piLpOrthonormalBlockEquiv_matrixTensorIdLin, LinearMap.mem_ker]
/-- Observational equivalence in `PiLp 2` iff the difference lies in `ker incidenceObsEuclidean`. -/
theorem incidenceObsEuclidean_eq_iff_sub_mem_ker {P D H : Type*} [LE P] [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (a : D → P) (K : Finset P) (ζ ζ' : PiLp 2 (fun _ : K ↦ H)) :
    incidenceObsEuclidean a K H ζ = incidenceObsEuclidean a K H ζ' ↔
      ζ - ζ' ∈ LinearMap.ker (incidenceObsEuclidean a K H) := LinearMap.sub_mem_ker_iff.symm
/-- Observational equivalence in `K → H` iff the difference lies in `ker incidenceObsLin`. -/
theorem incidenceObsLin_eq_iff_sub_mem_ker {P D H : Type*} [LE P] [AddCommGroup H] [Module ℝ H]
    (a : D → P) (K : Finset P) (ζ ζ' : K → H) :
    incidenceObsLin a K H ζ = incidenceObsLin a K H ζ' ↔
      ζ - ζ' ∈ LinearMap.ker (incidenceObsLin a K H) := LinearMap.sub_mem_ker_iff.symm
/-- Kronecker observational equivalence iff the difference lies in `ker toEuclideanLin`. -/
theorem incidenceKronecker_eq_iff_sub_mem_ker {P D : Type*} [LE P] [DecidableEq P] (a : D → P)
    (K : Finset P) (d : ℕ) (v v' : EuclideanSpace ℝ (K × Fin d)) :
    (incidenceKronecker a K d).toEuclideanLin v = (incidenceKronecker a K d).toEuclideanLin v' ↔
      v - v' ∈ LinearMap.ker (incidenceKronecker a K d).toEuclideanLin :=
  LinearMap.sub_mem_ker_iff.symm
/-- Compatible observational fiber through `ζ` as an affine coset of `ker incidenceObsEuclidean`. -/
noncomputable def compatibleFiberAffine {P D H : Type*} [LE P] [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (a : D → P) (K : Finset P) (ζ : PiLp 2 (fun _ : K ↦ H)) :
    AffineSubspace ℝ (PiLp 2 (fun _ : K ↦ H)) :=
  AffineSubspace.mk' ζ (LinearMap.ker (incidenceObsEuclidean a K H))
/-- Membership in `compatibleFiberAffine a K ζ` characterizes observational equivalence with `ζ`. -/
@[simp] theorem mem_compatibleFiberAffine_iff {P D H : Type*} [LE P] [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (a : D → P) (K : Finset P) (ζ ζ' : PiLp 2 (fun _ : K ↦ H)) :
    ζ' ∈ compatibleFiberAffine a K ζ ↔
      incidenceObsEuclidean a K H ζ' = incidenceObsEuclidean a K H ζ := by
  rw [compatibleFiberAffine, AffineSubspace.mem_mk', vsub_eq_sub,
    ← incidenceObsEuclidean_eq_iff_sub_mem_ker]
section GaugeDimension
variable {P D K₀ H : Type*} [LE P] [Finite D] [Fintype K₀]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
private theorem finrank_ker_matrixTensorIdLin (X : Matrix D K₀ ℝ) :
    Module.finrank ℝ (LinearMap.ker (matrixTensorIdLin X H)) =
      Module.finrank ℝ H * (Fintype.card K₀ - X.rank) := by
  cases nonempty_fintype D; let _ : DecidableEq D := Classical.decEq D
  let _ : DecidableEq K₀ := Classical.decEq K₀; let b := stdOrthonormalBasis ℝ H
  let UK := piLpOrthonormalBlockEquiv K₀ b
  have hkerT : Module.finrank ℝ (LinearMap.ker X.toEuclideanLin) = Fintype.card K₀ - X.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker X.toEuclideanLin
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at h; omega
  let eKer : LinearMap.ker (matrixTensorIdLin X H) ≃ₗ[ℝ]
      (Fin (Module.finrank ℝ H) → LinearMap.ker X.toEuclideanLin) :=
    { toFun := fun z j ↦ ⟨(UK z.1).ofLp j, (mem_ker_matrixTensorIdLin_iff b X z.1).mp z.2 j⟩
      invFun := fun g ↦ ⟨UK.symm (WithLp.toLp 2 fun j ↦ (g j).1),
        (mem_ker_matrixTensorIdLin_iff b X _).mpr fun j ↦ by simp [UK, (g j).2]⟩
      left_inv := fun z ↦ Subtype.ext (UK.symm_apply_apply z.1)
      right_inv := fun g ↦ funext fun j ↦ Subtype.ext (congrArg (·.ofLp j) (UK.apply_symm_apply _))
      map_add' := fun x y ↦ funext fun j ↦ Subtype.ext (congrArg (·.ofLp j) (UK.map_add x.1 y.1))
      map_smul' := fun c x ↦ funext fun j ↦ Subtype.ext (congrArg (·.ofLp j) (UK.map_smul c x.1)) }
  rw [LinearEquiv.finrank_eq eKer, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, hkerT]
private theorem finrank_range_matrixTensorIdLin (X : Matrix D K₀ ℝ) :
    Module.finrank ℝ (LinearMap.range (matrixTensorIdLin X H)) = Module.finrank ℝ H * X.rank := by
  cases nonempty_fintype D; let _ : DecidableEq D := Classical.decEq D
  let _ : DecidableEq K₀ := Classical.decEq K₀; have hr_le : X.rank ≤ Fintype.card K₀ := by
    have h := LinearMap.finrank_range_add_finrank_ker X.toEuclideanLin
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at h; omega
  have hdom : Module.finrank ℝ (PiLp 2 fun _ : K₀ ↦ H) = Fintype.card K₀ * Module.finrank ℝ H := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (K₀ → H)), Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsum := LinearMap.finrank_range_add_finrank_ker (matrixTensorIdLin X H)
  rw [finrank_ker_matrixTensorIdLin, hdom, Nat.mul_sub_left_distrib,
    Nat.mul_comm (Fintype.card K₀)] at hsum
  have _ := Nat.mul_le_mul_left (Module.finrank ℝ H) hr_le; omega
/-- Range dimension of `incidenceObsEuclidean a K H`. -/
theorem finrank_range_incidenceObsEuclidean (a : D → P) (K : Finset P) :
    Module.finrank ℝ (LinearMap.range (incidenceObsEuclidean a K H)) =
      Module.finrank ℝ H * (incidenceMatrix a K).rank := by
  rw [incidenceObsEuclidean_eq_matrixTensorIdLin, finrank_range_matrixTensorIdLin]
/-- Kernel dimension of `incidenceObsEuclidean a K H`. -/
theorem finrank_ker_incidenceObsEuclidean (a : D → P) (K : Finset P) :
    Module.finrank ℝ (LinearMap.ker (incidenceObsEuclidean a K H)) =
      Module.finrank ℝ H * (K.card - (incidenceMatrix a K).rank) := by
  rw [incidenceObsEuclidean_eq_matrixTensorIdLin, finrank_ker_matrixTensorIdLin, Fintype.card_coe]
/-- Direction dimension of `compatibleFiberAffine a K ζ`. -/
theorem finrank_direction_compatibleFiberAffine (a : D → P) (K : Finset P)
    (ζ : PiLp 2 (fun _ : K ↦ H)) : Module.finrank ℝ (compatibleFiberAffine a K ζ).direction =
      Module.finrank ℝ H * (K.card - (incidenceMatrix a K).rank) := by
  rw [compatibleFiberAffine, AffineSubspace.direction_mk', finrank_ker_incidenceObsEuclidean]
/-- Exact identification in `PiLp 2` on nontrivial `H` iff `(incidenceMatrix a K).rank = K.card`. -/
theorem injective_incidenceObsEuclidean_iff [Nontrivial H] (a : D → P) (K : Finset P) :
    Function.Injective (incidenceObsEuclidean a K H) ↔ (incidenceMatrix a K).rank = K.card := by
  cases nonempty_fintype D; let _ : DecidableEq D := Classical.decEq D
  let _ : DecidableEq P := Classical.decEq P; have hr_le : (incidenceMatrix a K).rank ≤ K.card := by
    have h := LinearMap.finrank_range_add_finrank_ker (incidenceMatrix a K).toEuclideanLin
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace,
      Fintype.card_coe] at h; omega
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, finrank_ker_incidenceObsEuclidean,
    mul_eq_zero, or_iff_right (Nat.ne_of_gt (Module.finrank_pos (R := ℝ) (M := H)))]; omega
/-- Exact identification for `incidenceObsLin a K H` on nontrivial finite-dimensional `H`. -/
theorem injective_incidenceObsLin_iff [Nontrivial H] (a : D → P) (K : Finset P) :
    Function.Injective (incidenceObsLin a K H) ↔ (incidenceMatrix a K).rank = K.card := by
  rw [← injective_incidenceObsEuclidean_iff a K (H := H)]
  refine ⟨fun hinj x y hxy ↦ WithLp.ofLp_injective 2 (hinj (funext fun i ↦ ?_)),
    fun hinj x y hxy ↦ congrArg WithLp.ofLp (hinj (by ext i; simpa using congrFun hxy i))⟩
  simpa using congrArg (fun v ↦ v.ofLp i) hxy
end GaugeDimension
/-- Single-configuration passive experimental design querying only the top configuration `⊤`. -/
def passiveDesign (P : Type*) [LE P] [OrderTop P] : Unit → P := fun _ ↦ ⊤
/-- Pointwise evaluation of `passiveDesign`. -/
@[simp] theorem passiveDesign_apply (P : Type*) [LE P] [OrderTop P] (u : Unit) :
    passiveDesign P u = ⊤ := by rfl
/-- On any nonempty finite support `K`, the passive incidence matrix has rank `1`. -/
theorem rank_incidenceMatrix_passiveDesign {P : Type*} [Preorder P] [OrderTop P] {K : Finset P}
    (hK : K.Nonempty) : (incidenceMatrix (passiveDesign P) K).rank = 1 := by
  let _ : DecidableEq P := Classical.decEq P; let X := incidenceMatrix (passiveDesign P) K
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hle : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  obtain ⟨t₀, ht₀⟩ := hK; let e₀ : EuclideanSpace ℝ K := EuclideanSpace.single ⟨t₀, ht₀⟩ 1
  have hne : X.toEuclideanLin e₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ Unit ↦ v.ofLp ()) h0
    simp [X, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, e₀, le_top] at hval
  let _ : Nontrivial (LinearMap.range X.toEuclideanLin) :=
    ⟨⟨0, ⟨X.toEuclideanLin e₀, e₀, rfl⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩⟩
  exact le_antisymm hle Module.finrank_pos
/-- Passive impossibility: `passiveDesign` leaves gauge dimension `finrank ℝ H * (K.card - 1)`. -/
theorem finrank_ker_incidenceObsEuclidean_passiveDesign {P H : Type*} [Preorder P] [OrderTop P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {K : Finset P}
    (hK : K.Nonempty) :
    Module.finrank ℝ (LinearMap.ker (incidenceObsEuclidean (passiveDesign P) K H)) =
      Module.finrank ℝ H * (K.card - 1) := by
  rw [finrank_ker_incidenceObsEuclidean, rank_incidenceMatrix_passiveDesign hK]

/-! ### 2. Sharp Moore--Penrose quotient stability -/
section QuotientStability
variable {D K₀ H : Type*} [Fintype D] [Fintype K₀] [DecidableEq K₀]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
private theorem smallestNonzeroSingularValue_toEuclideanLin {X : Matrix D K₀ ℝ} (hX : 0 < X.rank) :
    X.toEuclideanLin.toContinuousLinearMap.smallestNonzeroSingularValue =
      X.minPosSingularValue := by
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, Matrix.minPosSingularValue_def,
    show Module.finrank ℝ (LinearMap.range X.toEuclideanLin.toContinuousLinearMap.toLinearMap) =
      X.rank from (Matrix.rank_eq_finrank_range_toEuclideanLin X).symm,
    ite_eq_right_iff.mpr fun h0 ↦ (Nat.ne_of_gt hX h0).elim]; rfl
omit [FiniteDimensional ℝ H] in
private theorem mem_ker_orthogonal_matrixTensorIdLin_iff {D' : Type*} [Finite D']
    (X : Matrix D' K₀ ℝ) (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (ζ : PiLp 2 (fun _ : K₀ ↦ H)) : ζ ∈ (LinearMap.ker (matrixTensorIdLin X H))ᗮ ↔
      ∀ j, (piLpOrthonormalBlockEquiv K₀ b ζ).ofLp j ∈ (LinearMap.ker X.toEuclideanLin)ᗮ := by
  cases nonempty_fintype D'; let UK := piLpOrthonormalBlockEquiv K₀ b
  simp only [Submodule.mem_orthogonal]; refine ⟨fun h j w hw ↦ ?_, fun h z hz ↦ ?_⟩
  · let z := UK.symm (WithLp.toLp 2 fun j' ↦ if j' = j then w else 0)
    have h0 := h z ((mem_ker_matrixTensorIdLin_iff b X z).mpr fun j' ↦ by
      simp only [UK, z, LinearIsometryEquiv.apply_symm_apply]
      exact if hjj : j' = j then by subst hjj; simpa using hw else by simp [hjj])
    rw [← UK.inner_map_map, PiLp.inner_apply, Finset.sum_eq_single j
      (fun j' _ hj' ↦ by simp [z, UK, hj']) (fun hj ↦ (hj (Finset.mem_univ j)).elim)] at h0
    simpa [z, UK] using h0
  · rw [← UK.inner_map_map, PiLp.inner_apply]; exact Finset.sum_eq_zero fun j _ ↦
      h j ((UK z).ofLp j) ((mem_ker_matrixTensorIdLin_iff b X z).mp hz j)
private theorem smallestNonzeroSingularValue_matrixTensorIdLin [Nontrivial H] {X : Matrix D K₀ ℝ}
    (hX : 0 < X.rank) : (matrixTensorIdLin X H).toContinuousLinearMap.smallestNonzeroSingularValue =
      X.minPosSingularValue := by
  let A := (matrixTensorIdLin X H).toContinuousLinearMap; let b := stdOrthonormalBasis ℝ H
  let T := X.toEuclideanLin.toContinuousLinearMap
  let UK := piLpOrthonormalBlockEquiv K₀ b; let UD := piLpOrthonormalBlockEquiv D b
  have hAne : A ≠ 0 := fun h0 ↦ by
    have hr := finrank_range_matrixTensorIdLin (H := H) X
    have hzero : matrixTensorIdLin X H = 0 := LinearMap.ext fun x ↦
      PiLp.ext fun i ↦ congrArg (·.ofLp i) (ContinuousLinearMap.ext_iff.mp h0 x)
    rw [hzero, LinearMap.range_zero, finrank_bot] at hr
    exact Nat.ne_of_gt (Nat.mul_pos Module.finrank_pos hX) hr.symm
  have hXpos : 0 < X.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff.mpr fun h0 ↦ by simp [h0] at hX
  have hTne : T ≠ 0 := T.smallestNonzeroSingularValue_pos_iff.mp
    ((smallestNonzeroSingularValue_toEuclideanLin hX).symm ▸ hXpos)
  rw [← smallestNonzeroSingularValue_toEuclideanLin hX]; refine le_antisymm ?_ ?_
  · obtain ⟨w, hw_orth, hw_norm, hw_apply⟩ :=
      T.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hTne
    let j₀ : Fin (Module.finrank ℝ H) := ⟨0, Module.finrank_pos⟩
    let v := UK.symm (WithLp.toLp 2 fun j ↦ if j = j₀ then w else 0)
    have hv_orth : v ∈ (LinearMap.ker A.toLinearMap)ᗮ :=
      (mem_ker_orthogonal_matrixTensorIdLin_iff X b v).mpr fun j ↦ by
        simp only [v, UK, LinearIsometryEquiv.apply_symm_apply]
        exact if hj : j = j₀ then by subst hj; exact hw_orth else by simp [hj]
    have hv_norm : ‖v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        show ‖v‖ = ‖WithLp.toLp 2 fun j : Fin (Module.finrank ℝ H) ↦ if j = j₀ then w else 0‖ from
          LinearIsometryEquiv.norm_map UK.symm _, PiLp.norm_sq_eq_of_L2]
      simp [apply_ite norm, hw_norm]
    have hUD : ∀ j, (UD (A v)).ofLp j = if j = j₀ then T w else 0 := fun j ↦ by
      have hj := piLpOrthonormalBlockEquiv_matrixTensorIdLin b X v j
      simp only [v, UK, LinearIsometryEquiv.apply_symm_apply] at hj
      change (UD (matrixTensorIdLin X H v)).ofLp j = _; rw [hj]; split_ifs <;> simp [T]
    have hAv_norm : ‖A v‖ = T.smallestNonzeroSingularValue := by
      rw [← hw_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← UD.norm_map (A v),
        PiLp.norm_sq_eq_of_L2]; simp [hUD, apply_ite norm]
    have hbound := A.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hv_orth
    rwa [hv_norm, mul_one, hAv_norm] at hbound
  · obtain ⟨v, hv_orth, hv_norm, hv_apply⟩ :=
      A.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hAne
    have hv_orth' := (mem_ker_orthogonal_matrixTensorIdLin_iff X b v).mp hv_orth
    have hsq : T.smallestNonzeroSingularValue ^ 2 ≤ A.smallestNonzeroSingularValue ^ 2 := by
      calc T.smallestNonzeroSingularValue ^ 2
          = ∑ j, T.smallestNonzeroSingularValue ^ 2 * ‖(UK v).ofLp j‖ ^ 2 := by
            rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, UK.norm_map, hv_norm, one_pow, mul_one]
        _ ≤ ∑ j, ‖T ((UK v).ofLp j)‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            simpa [mul_pow] using pow_le_pow_left₀
              (mul_nonneg T.smallestNonzeroSingularValue_nonneg (norm_nonneg _))
              (T.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal (hv_orth' j)) 2
        _ = A.smallestNonzeroSingularValue ^ 2 := by
            rw [← hv_apply, ← UD.norm_map (A v), PiLp.norm_sq_eq_of_L2]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [show UD (A v) = UD (matrixTensorIdLin X H v) from rfl,
                piLpOrthonormalBlockEquiv_matrixTensorIdLin]; rfl
    nlinarith [T.smallestNonzeroSingularValue_nonneg, A.smallestNonzeroSingularValue_nonneg]
private theorem moorePenroseInverse_apply_self_eq_starProjection {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F)
    (ζ : E) : L.moorePenroseInverse (L ζ) = (LinearMap.ker L)ᗮ.starProjection ζ := by
  let A := L.toContinuousLinearMap; have hL_eq : L ((LinearMap.ker L)ᗮ.starProjection ζ) = L ζ := by
    have h := congrArg L
      (Submodule.starProjection_add_starProjection_orthogonal (K := LinearMap.ker L) ζ)
    rwa [map_add, LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ _), zero_add] at h
  have hLS : A.IsLeastSquaresSol (L ζ) ((LinearMap.ker L)ᗮ.starProjection ζ) := by
    rw [ContinuousLinearMap.isLeastSquaresSol_iff_apply_eq_starProjection]
    change L ((LinearMap.ker L)ᗮ.starProjection ζ) = (LinearMap.range L).starProjection (L ζ)
    rw [hL_eq, Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self L ζ)]
  exact (A.eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal hLS
    (Submodule.starProjection_apply_mem _ _)).symm
/-- Sharp Moore--Penrose quotient stability bound for `A = matrixTensorIdLin X H`. -/
theorem quotient_stability_matrixTensorIdLin [Nontrivial H] {X : Matrix D K₀ ℝ} (hX : 0 < X.rank)
    (ζ : PiLp 2 (fun _ : K₀ ↦ H)) (e : PiLp 2 (fun _ : D ↦ H)) : let A := matrixTensorIdLin X H
    ‖A.moorePenroseInverse (A ζ + e) - (LinearMap.ker A)ᗮ.starProjection ζ‖ ≤
      ‖(LinearMap.range A).starProjection e‖ / X.minPosSingularValue := by
  intro A; let Ac := A.toContinuousLinearMap
  have hXpos : 0 < X.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff.mpr fun h0 ↦ by simp [h0] at hX
  rw [map_add, moorePenroseInverse_apply_self_eq_starProjection, add_sub_cancel_left,
    le_div_iff₀' hXpos,
    ← smallestNonzeroSingularValue_matrixTensorIdLin (H := H) hX]
  have hproj : Ac (A.moorePenroseInverse e) = (LinearMap.range A).starProjection e :=
    Ac.isLeastSquaresSol_iff_apply_eq_starProjection.mp (Ac.isLeastSquaresSol_moorePenroseInverse e)
  exact hproj ▸ Ac.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal
    (Ac.moorePenroseInverse_mem_ker_orthogonal e)
/-- Sharpness of `1 / X.minPosSingularValue` for `matrixTensorIdLin X H`. -/
theorem quotient_stability_sharp_matrixTensorIdLin [Nontrivial H] {X : Matrix D K₀ ℝ}
    (hX : 0 < X.rank) (ζ : PiLp 2 (fun _ : K₀ ↦ H)) : let A := matrixTensorIdLin X H
    ∃ e : PiLp 2 (fun _ : D ↦ H), (LinearMap.range A).starProjection e ≠ 0 ∧
      ‖A.moorePenroseInverse (A ζ + e) - (LinearMap.ker A)ᗮ.starProjection ζ‖ =
        ‖(LinearMap.range A).starProjection e‖ / X.minPosSingularValue := by
  intro A; let Ac := A.toContinuousLinearMap
  have hXpos : 0 < X.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff.mpr fun h0 ↦ by simp [h0] at hX
  have hσ_pos : 0 < Ac.smallestNonzeroSingularValue :=
    (smallestNonzeroSingularValue_matrixTensorIdLin (H := H) hX).symm ▸ hXpos
  obtain ⟨v, hv_orth, hv_norm, hv_apply⟩ := Ac.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq
    (Ac.smallestNonzeroSingularValue_pos_iff.mp hσ_pos)
  have hv_orth' : v ∈ (LinearMap.ker A)ᗮ := hv_orth; refine ⟨A v, ?_, ?_⟩
  · rw [Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self A v)]
    intro h0; rw [show Ac v = A v from rfl, h0, norm_zero] at hv_apply; linarith
  · rw [map_add, moorePenroseInverse_apply_self_eq_starProjection A ζ, add_sub_cancel_left,
      moorePenroseInverse_apply_self_eq_starProjection A v,
      Submodule.starProjection_eq_self_iff.mpr hv_orth',
      Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self A v), hv_norm,
      show ‖A v‖ = ‖Ac v‖ from rfl, hv_apply,
      smallestNonzeroSingularValue_matrixTensorIdLin (H := H) hX,
      div_self (ne_of_gt hXpos)]
end QuotientStability
section IncidenceQuotientStability
variable {P D H : Type*} [LE P] [Fintype D] [DecidableEq P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H]
/-- Sharp Moore--Penrose quotient stability bound for `incidenceObsEuclidean a K H`. -/
theorem quotient_stability_incidenceObsEuclidean {a : D → P} {K : Finset P}
    (hX : 0 < (incidenceMatrix a K).rank) (ζ : PiLp 2 (fun _ : K ↦ H))
    (e : PiLp 2 (fun _ : D ↦ H)) : let A := incidenceObsEuclidean a K H
    ‖A.moorePenroseInverse (A ζ + e) - (LinearMap.ker A)ᗮ.starProjection ζ‖ ≤
      ‖(LinearMap.range A).starProjection e‖ / (incidenceMatrix a K).minPosSingularValue := by
  dsimp only; rw [incidenceObsEuclidean_eq_matrixTensorIdLin]
  exact quotient_stability_matrixTensorIdLin hX ζ e
/-- Sharpness of the quotient stability bound for `incidenceObsEuclidean a K H`. -/
theorem quotient_stability_sharp_incidenceObsEuclidean {a : D → P} {K : Finset P}
    (hX : 0 < (incidenceMatrix a K).rank) (ζ : PiLp 2 (fun _ : K ↦ H)) :
    let A := incidenceObsEuclidean a K H
    ∃ e : PiLp 2 (fun _ : D ↦ H), (LinearMap.range A).starProjection e ≠ 0 ∧
      ‖A.moorePenroseInverse (A ζ + e) - (LinearMap.ker A)ᗮ.starProjection ζ‖ =
        ‖(LinearMap.range A).starProjection e‖ / (incidenceMatrix a K).minPosSingularValue := by
  dsimp only; rw [incidenceObsEuclidean_eq_matrixTensorIdLin]
  exact quotient_stability_sharp_matrixTensorIdLin hX ζ
end IncidenceQuotientStability

/-! ### 3. Exact fixed, deterministic adaptive, and randomized adaptive intervention complexity -/
private theorem det_saturatedIncidenceMatrix {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) : (incidenceMatrix (Subtype.val : K → P) K).det = 1 := by
  let e : K ≃ LinearExtension K := ⟨toLinearExtension, fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype (LinearExtension K) := Fintype.ofEquiv K e
  let _ : DecidableEq (LinearExtension K) := Equiv.decidableEq e.symm
  let M := Matrix.reindex e e (incidenceMatrix (Subtype.val : K → P) K)
  have hLow : M.IsLowerTriangular := fun i j hij ↦
    incidenceMatrix_apply_of_not_le _ _ (e.symm i) (e.symm j) fun hle ↦
      not_le_of_gt hij (toLinearExtension.monotone (Subtype.mk_le_mk.mpr hle))
  have hdetM : M.det = 1 := (Matrix.det_of_isLowerTriangular M hLow).trans
    (Finset.prod_eq_one fun i _ ↦ incidenceMatrix_apply_of_le _ K (e.symm i) (e.symm i) le_rfl)
  simpa [M] using (Matrix.det_reindex_self e (incidenceMatrix (Subtype.val : K → P) K)).symm.trans
    hdetM
/-- The square saturated incidence matrix `incidenceMatrix (Subtype.val : K → P) K` is a unit. -/
theorem isUnit_saturatedIncidenceMatrix {P : Type*} [PartialOrder P] [DecidableEq P]
    (K : Finset P) : IsUnit (incidenceMatrix (Subtype.val : K → P) K) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_saturatedIncidenceMatrix]; exact isUnit_one
/-- Full column rank of the saturated incidence matrix on `K`. -/
theorem rank_saturatedIncidenceMatrix {P : Type*} [PartialOrder P] (K : Finset P) :
    (incidenceMatrix (Subtype.val : K → P) K).rank = K.card := by
  let _ : DecidableEq P := Classical.decEq P; let X := incidenceMatrix (Subtype.val : K → P) K
  have hne : X.det ≠ 0 := by rw [det_saturatedIncidenceMatrix]; exact one_ne_zero
  have hsurj : Function.Surjective X.toEuclideanLin := fun y ↦ ⟨(X.toEuclideanCLE hne).symm y,
    (X.toEuclideanCLE_apply hne _).symm.trans ((X.toEuclideanCLE hne).apply_symm_apply y)⟩
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, LinearMap.range_eq_top.mpr hsurj,
    finrank_top, finrank_euclideanSpace, Fintype.card_coe]
private theorem sum_smul_sum_smul_of_mul_eq_one {κ H : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup H] [Module ℝ H] {A B : Matrix κ κ ℝ} (hAB : A * B = 1) (z : κ → H) (t : κ) :
    ∑ i : κ, A t i • ∑ s : κ, B i s • z s = z t := by
  simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hcongr : (∑ s : κ, ∑ i : κ, (A t i * B i s) • z s) = ∑ s : κ, (A * B) t s • z s :=
    Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]
  rw [hcongr, hAB]; simp [Matrix.one_apply]
private theorem bijective_saturatedIncidenceObsLin {P H : Type*} [PartialOrder P] (K : Finset P)
    [AddCommGroup H] [Module ℝ H] :
    Function.Bijective (incidenceObsLin (Subtype.val : K → P) K H) := by
  let _ : DecidableEq P := Classical.decEq P; let X := incidenceMatrix (Subtype.val : K → P) K
  have hdet : IsUnit X.det := by rw [det_saturatedIncidenceMatrix]; exact isUnit_one
  let invFun : (K → H) → (K → H) := fun y t ↦ ∑ i : K, (X⁻¹) t i • y i
  refine ⟨Function.LeftInverse.injective (g := invFun) fun ζ ↦ funext fun t ↦ ?_,
    fun y ↦ ⟨invFun y, funext fun i ↦ ?_⟩⟩
  · simp_rw [invFun, incidenceObsLin_apply]
    exact sum_smul_sum_smul_of_mul_eq_one (Matrix.nonsing_inv_mul X hdet) ζ t
  · rw [incidenceObsLin_apply]
    exact sum_smul_sum_smul_of_mul_eq_one (Matrix.mul_nonsing_inv X hdet) y i
/-- Bijectivity of `incidenceObsEuclidean` under the saturated design `D = K`. -/
theorem bijective_saturatedIncidenceObsEuclidean {P H : Type*} [PartialOrder P] (K : Finset P)
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] :
    Function.Bijective (incidenceObsEuclidean (Subtype.val : K → P) K H) := by
  obtain ⟨hinj, hsurj⟩ := bijective_saturatedIncidenceObsLin K (H := H)
  refine ⟨fun x y hxy ↦ WithLp.ofLp_injective 2 (hinj (funext fun i ↦ ?_)), fun y ↦ ?_⟩
  · simpa using congrArg (fun v ↦ v.ofLp i) hxy
  · obtain ⟨ζ, hζ⟩ := hsurj y.ofLp; exact ⟨WithLp.toLp 2 ζ, by ext i; simpa using congrFun hζ i⟩
/-- `T`-step deterministic adaptive intervention query scheme for support `K` and response `H`. -/
structure AdaptiveQueryScheme (P : Type*) (K : Finset P) (H : Type*) (T : ℕ) where
  /-- Next configuration queried at step `t` from the prefix of prior query--response pairs. -/
  nextQuery : ∀ t : Fin T, (Fin t.1 → P × H) → P
  /-- Effect estimator applied to the complete `T`-step query--response transcript. -/
  estimate : (Fin T → P × H) → (K → H)
/-- Randomized adaptive query scheme parameterized by exogenous random seed `ω : Ω`. -/
abbrev RandomizedQueryScheme (Ω P : Type*) (K : Finset P) (H : Type*) (T : ℕ) : Type _ :=
  Ω → AdaptiveQueryScheme P K H T
section Transcript
variable {P H : Type*} [LE P] [AddCommMonoid H] {K : Finset P} {T : ℕ}
/-- Prefix transcript of length `k ≤ T` generated under the oracle `supportedPrediction K ζ`. -/
noncomputable def AdaptiveQueryScheme.transcriptPrefix (A : AdaptiveQueryScheme P K H T)
    (ζ : K → H) : ∀ (k : ℕ) (_ : k ≤ T), Fin k → P × H
  | 0, _ => Fin.elim0
  | k + 1, hk => let prev := A.transcriptPrefix ζ k (Nat.le_of_succ_le hk)
      let q := A.nextQuery ⟨k, hk⟩ prev; Fin.snoc prev (q, supportedPrediction K ζ q)
/-- Complete `T`-step query--response transcript under `supportedPrediction K ζ`. -/
noncomputable def AdaptiveQueryScheme.transcript (A : AdaptiveQueryScheme P K H T) (ζ : K → H) :
    Fin T → P × H := A.transcriptPrefix ζ T le_rfl
/-- Estimated effect collection returned by `A` on true effects `ζ`. -/
noncomputable def AdaptiveQueryScheme.recover (A : AdaptiveQueryScheme P K H T) (ζ : K → H) :
    K → H := A.estimate (A.transcript ζ)
/-- Number of distinct configurations queried by `A` along its transcript on `ζ`. -/
noncomputable def AdaptiveQueryScheme.distinctQueries (A : AdaptiveQueryScheme P K H T)
    (ζ : K → H) : ℕ := let _ : DecidableEq P := Classical.decEq P
  (Finset.univ.image fun t : Fin T ↦ (A.transcript ζ t).1).card
private theorem transcriptPrefix_eq_transcript (A : AdaptiveQueryScheme P K H T) (ζ : K → H) :
    ∀ {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ T) (i : Fin m), A.transcriptPrefix ζ m (hmn.trans hn) i =
      A.transcriptPrefix ζ n hn ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ := by
  intro m n hmn hn i; induction n with
  | zero => have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn; subst hm0; exact i.elim0
  | succ n ihn =>
    refine (eq_or_lt_of_le hmn).elim (by rintro rfl; rfl) fun hlt ↦ ?_
    have hmn' : m ≤ n := Nat.le_of_lt_succ hlt; let j : Fin n := ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn'⟩
    rw [ihn hmn' (Nat.le_of_succ_le hn), show (⟨i.1, _⟩ : Fin (n + 1)) = j.castSucc from rfl,
      AdaptiveQueryScheme.transcriptPrefix, Fin.snoc_castSucc]
private theorem transcript_eq_of_oracle_eq (A : AdaptiveQueryScheme P K H T) {ζ₁ ζ₂ : K → H}
    (horacle : ∀ j : Fin T, supportedPrediction K ζ₁ (A.transcript ζ₁ j).1 =
        supportedPrediction K ζ₂ (A.transcript ζ₁ j).1) : A.transcript ζ₁ = A.transcript ζ₂ := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ T), A.transcriptPrefix ζ₁ k hk = A.transcriptPrefix ζ₂ k hk from
    h T le_rfl
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk); have hqk : (A.transcript ζ₁ ⟨k, hk⟩).1 =
        A.nextQuery ⟨k, hk⟩ (A.transcriptPrefix ζ₁ k (Nat.le_of_succ_le hk)) :=
      (congrArg Prod.fst (transcriptPrefix_eq_transcript A ζ₁ hk le_rfl (Fin.last k)).symm).trans
        (by simp [AdaptiveQueryScheme.transcriptPrefix])
    have hor := horacle ⟨k, hk⟩; rw [hqk] at hor
    simp only [AdaptiveQueryScheme.transcriptPrefix]; rw [← hprev, hor]
private theorem distinctQueries_eq_card_image [DecidableEq P] (A : AdaptiveQueryScheme P K H T)
    (ζ : K → H) : A.distinctQueries ζ = (Finset.univ.image fun t ↦ (A.transcript ζ t).1).card :=
  congrArg (fun d ↦ (@Finset.image _ _ d (fun t : Fin T ↦ (A.transcript ζ t).1) Finset.univ).card)
    (Subsingleton.elim (Classical.decEq P) ‹DecidableEq P›)
end Transcript
private theorem exists_ne_zero_sum_smul_eq_zero {R K₀ H : Type*} [Fintype R] [Fintype K₀]
    [AddCommGroup H] [Module ℝ H] [Nontrivial H] (M : Matrix R K₀ ℝ)
    (hcard : Fintype.card R < Fintype.card K₀) :
    ∃ h : K₀ → H, h ≠ 0 ∧ ∀ i : R, ∑ t : K₀, M i t • h t = 0 := by
  classical
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp only [Module.finrank_pi] at hle; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨v, hv⟩ := exists_ne (0 : H); refine ⟨fun t ↦ c t • v, fun hh0 ↦ hc_ne (funext fun t ↦
    (smul_eq_zero.mp (congrFun hh0 t)).resolve_right hv), fun i ↦ ?_⟩
  have hi := congrFun (LinearMap.mem_ker.mp hc_mem) i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
  rw [Finset.sum_congr rfl fun t _ ↦ smul_smul (M i t) (c t) v, ← Finset.sum_smul, hi, zero_smul]
/-- Fixed-design lower bound: injective `incidenceObsLin` on nontrivial `H` requires `|K| ≤ |D|`. -/
theorem card_le_of_injective_incidenceObsLin {P D H : Type*} [LE P] [Fintype D] [AddCommGroup H]
    [Module ℝ H] [Nontrivial H] {a : D → P} {K : Finset P}
    (hinj : Function.Injective (incidenceObsLin a K H)) : K.card ≤ Fintype.card D := by
  by_contra! hlt; obtain ⟨h, hh_ne, hsum⟩ := exists_ne_zero_sum_smul_eq_zero (H := H)
    (incidenceMatrix a K) (by simpa [Fintype.card_coe] using hlt)
  exact hh_ne (hinj (funext fun i ↦ by rw [incidenceObsLin_apply, map_zero, Pi.zero_apply, hsum i]))
/-- Deterministic adaptive lower bound: recovering all `ζ : K → H` queries `≥ |K|` points on `0`. -/
theorem distinctQueries_ge_card_of_recover_all {P H : Type*} [LE P] [AddCommGroup H] [Module ℝ H]
    [Nontrivial H] {K : Finset P} {T : ℕ} (A : AdaptiveQueryScheme P K H T)
    (hrec : ∀ ζ : K → H, A.recover ζ = ζ) : K.card ≤ A.distinctQueries 0 := by
  by_contra! hlt; classical
  let D₀ : Finset P := Finset.univ.image fun j : Fin T ↦ (A.transcript 0 j).1
  obtain ⟨h, hh_ne, hsum⟩ := exists_ne_zero_sum_smul_eq_zero (H := H)
    (incidenceMatrix (Subtype.val : D₀ → P) K)
    (by simpa [Fintype.card_coe, D₀, ← distinctQueries_eq_card_image] using hlt)
  have horacle : ∀ j : Fin T, supportedPrediction K 0 (A.transcript 0 j).1 =
      supportedPrediction K h (A.transcript 0 j).1 := fun j ↦ by
    let q : D₀ := ⟨(A.transcript 0 j).1, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
    rw [← incidenceObsLin_eq_supportedPrediction (Subtype.val : D₀ → P) K H 0 q,
      ← incidenceObsLin_eq_supportedPrediction (Subtype.val : D₀ → P) K H h q,
      map_zero, Pi.zero_apply, incidenceObsLin_apply, hsum q]
  have hest := congrArg A.estimate (transcript_eq_of_oracle_eq A horacle)
  change A.recover 0 = A.recover h at hest; rw [hrec 0, hrec h] at hest; exact hh_ne hest.symm
/-- Randomized adaptive lower bound: on nontrivial `H`, no randomized adaptive scheme recovers
every `ζ : K → H` almost surely using strictly fewer than `K.card` distinct queries. -/
theorem not_almost_sure_randomized_lt_card {Ω P H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [LE P] [AddCommGroup H] [Module ℝ H] [Nontrivial H] {K : Finset P}
    {T : ℕ} (S : RandomizedQueryScheme Ω P K H T) :
    ¬ (∀ ζ : K → H, μ {ω | (S ω).recover ζ ≠ ζ ∨ K.card ≤ (S ω).distinctQueries ζ} = 0) := by
  intro hS; classical
  let rowPat : P → (K → Bool) := fun b t ↦ decide ((t : P) ≤ b)
  let patSet : Ω → Finset (K → Bool) := fun ω ↦
    Finset.univ.image fun j : Fin T ↦ rowPat ((S ω).transcript 0 j).1
  let B₀ : Set Ω := {ω | (S ω).recover 0 ≠ 0 ∨ K.card ≤ (S ω).distinctQueries 0}
  have hGood_ne : μ B₀ᶜ ≠ 0 := fun h0 ↦ not_le_of_gt zero_lt_one <| by
    have hle := (Set.union_compl_self B₀).symm ▸ measure_union_le (μ := μ) B₀ B₀ᶜ
    rwa [IsProbabilityMeasure.measure_univ, hS 0, h0, add_zero] at hle
  let ℱ : Finset (Finset (K → Bool)) := Finset.univ.filter fun R ↦ R.card < K.card
  have hcov : B₀ᶜ ⊆ ⋃ R ∈ ℱ, {ω : Ω | patSet ω = R} := fun ω hω ↦ by
    let Dω : Finset P := Finset.univ.image fun j : Fin T ↦ ((S ω).transcript 0 j).1
    have hle : (patSet ω).card ≤ (S ω).distinctQueries 0 := by
      rw [distinctQueries_eq_card_image, show patSet ω = Dω.image rowPat by
        simp [patSet, Dω, Finset.image_image]; rfl]; exact Finset.card_image_le
    exact Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_le_of_lt hle (not_le.mp (not_or.mp hω).2)⟩) rfl
  obtain ⟨R₀, hR₀_mem, hμR₀⟩ : ∃ R₀ ∈ ℱ, μ {ω : Ω | patSet ω = R₀} ≠ 0 := by
    by_contra! hall; exact hGood_ne (nonpos_iff_eq_zero.mp ((measure_mono hcov).trans
      ((measure_biUnion_finset_le (μ := μ) ℱ _).trans_eq (Finset.sum_eq_zero hall))))
  let M : Matrix R₀ K ℝ := Matrix.of fun r t ↦ if r.1 t = true then 1 else 0
  obtain ⟨h, hh_ne, hsum⟩ := exists_ne_zero_sum_smul_eq_zero (H := H) M
    (by simpa [Fintype.card_coe] using (Finset.mem_filter.mp hR₀_mem).2)
  have hsub : {ω : Ω | patSet ω = R₀} ⊆
      B₀ ∪ {ω | (S ω).recover h ≠ h ∨ K.card ≤ (S ω).distinctQueries h} := fun ω hω ↦ by
    have horacle : ∀ j : Fin T, supportedPrediction K 0 (((S ω).transcript 0 j).1) =
        supportedPrediction K h (((S ω).transcript 0 j).1) := fun j ↦ by
      let q := ((S ω).transcript 0 j).1
      have hmem : rowPat q ∈ R₀ := hω ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      rw [supportedPrediction_apply_decidable, supportedPrediction_apply_decidable]
      simp only [Pi.zero_apply, ite_self, Finset.sum_const_zero]
      refine ((Finset.sum_congr rfl fun t _ ↦ ?_).trans (hsum ⟨rowPat q, hmem⟩)).symm
      by_cases htq : (t : P) ≤ q <;> simp [M, rowPat, q, htq]
    have hest : (S ω).recover 0 = (S ω).recover h :=
      congrArg (S ω).estimate (transcript_eq_of_oracle_eq (S ω) horacle)
    exact if h0 : (S ω).recover 0 = 0 then Or.inr (Or.inl (by rw [← hest, h0]; exact hh_ne.symm))
      else Or.inl (Or.inl h0)
  exact hμR₀ (nonpos_iff_eq_zero.mp
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hS 0, hS h, add_zero]))))
/-- Non-adaptive saturated query scheme querying each element of `K` once. -/
noncomputable def saturatedAdaptiveScheme {P : Type*} [PartialOrder P] (K : Finset P) (H : Type*)
    [AddCommGroup H] [Module ℝ H] : AdaptiveQueryScheme P K H K.card :=
  let _ : DecidableEq P := Classical.decEq P; let eK : Fin K.card ≃ K := K.equivFin.symm
  { nextQuery := fun t _ ↦ (eK t : P)
    estimate := fun tr t ↦
      ∑ i : K, (incidenceMatrix (Subtype.val : K → P) K)⁻¹ t i • (tr (eK.symm i)).2 }
/-- `saturatedAdaptiveScheme K H` recovers every `ζ : K → H` using `K.card` distinct queries. -/
theorem saturatedAdaptiveScheme_spec {P H : Type*} [PartialOrder P] (K : Finset P)
    [AddCommGroup H] [Module ℝ H] (ζ : K → H) : (saturatedAdaptiveScheme K H).recover ζ = ζ ∧
      (saturatedAdaptiveScheme K H).distinctQueries ζ = K.card := by
  let _ : DecidableEq P := Classical.decEq P; let eK : Fin K.card ≃ K := K.equivFin.symm
  let S₀ := saturatedAdaptiveScheme K H
  have htr : ∀ j : Fin K.card, S₀.transcript ζ j = ((eK j : P), supportedPrediction K ζ (eK j)) :=
    fun j ↦ by simpa [AdaptiveQueryScheme.transcript, AdaptiveQueryScheme.transcriptPrefix,
      S₀, saturatedAdaptiveScheme, eK] using
      (transcriptPrefix_eq_transcript S₀ ζ j.2 le_rfl (Fin.last j.1)).symm
  refine ⟨funext fun t ↦ ?_, ?_⟩
  · change ∑ i : K, (incidenceMatrix (Subtype.val : K → P) K)⁻¹ t i •
        (S₀.transcript ζ (eK.symm i)).2 = ζ t
    have hval : ∀ i : K, (S₀.transcript ζ (eK.symm i)).2 =
        ∑ s : K, incidenceMatrix (Subtype.val : K → P) K i s • ζ s := fun i ↦ by
      rw [htr (eK.symm i), Equiv.apply_symm_apply, ← incidenceObsLin_eq_supportedPrediction,
        incidenceObsLin_apply]
    simp_rw [hval]; exact sum_smul_sum_smul_of_mul_eq_one
      (Matrix.nonsing_inv_mul _ (by rw [det_saturatedIncidenceMatrix]; exact isUnit_one)) ζ t
  · rw [distinctQueries_eq_card_image, show (Finset.univ.image fun j ↦ (S₀.transcript ζ j).1) = K by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, htr]
      exact ⟨by rintro ⟨j, rfl⟩; exact (eK j).2,
        fun hx ↦ ⟨eK.symm ⟨x, hx⟩, congrArg Subtype.val (Equiv.apply_symm_apply eK ⟨x, hx⟩)⟩⟩]
/-- Exact noiseless configuration complexity across randomized adaptive query schemes. -/
noncomputable def exactInterventionComplexity (P : Type*) [PartialOrder P] (K : Finset P)
    (H : Type*) [AddCommGroup H] : ℕ :=
  sInf {n : ℕ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (T : ℕ) (S : RandomizedQueryScheme Ω P K H T),
    ∀ ζ : K → H, μ {ω | (S ω).recover ζ ≠ ζ ∨ n < (S ω).distinctQueries ζ} = 0}
/-- Exact intervention complexity theorem: $N_{\mathrm{exact}}(K) = |K|$ for nontrivial `H`. -/
theorem exactInterventionComplexity_eq_card (P : Type*) [PartialOrder P] (K : Finset P)
    (H : Type*) [AddCommGroup H] [Module ℝ H] [Nontrivial H] :
    exactInterventionComplexity P K H = K.card := by
  let S_set : Set ℕ := {n : ℕ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (T : ℕ) (S : RandomizedQueryScheme Ω P K H T),
    ∀ ζ : K → H, μ {ω | (S ω).recover ζ ≠ ζ ∨ n < (S ω).distinctQueries ζ} = 0}
  have hmem : K.card ∈ S_set := ⟨Unit, inferInstance, Measure.dirac (), inferInstance, K.card,
    fun _ ↦ saturatedAdaptiveScheme K H, fun ζ ↦ by
      obtain ⟨hrec, hcnt⟩ := saturatedAdaptiveScheme_spec K (H := H) ζ
      rw [show {ω : Unit | (saturatedAdaptiveScheme K H).recover ζ ≠ ζ ∨
        K.card < (saturatedAdaptiveScheme K H).distinctQueries ζ} = ∅ by ext; simp [hrec, hcnt],
        measure_empty]⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨K.card, hmem⟩ fun n hn ↦ ?_)
  by_contra! hlt; rcases hn with ⟨Ω, _, μ, _, T, S, hS⟩
  refine not_almost_sure_randomized_lt_card μ S fun ζ ↦ nonpos_iff_eq_zero.mp ?_
  rw [← hS ζ]; exact measure_mono fun ω hω ↦ hω.imp_right fun hge ↦ lt_of_lt_of_le hlt hge
/-- Full Boolean attribution on `Finset (Fin m)` has exact intervention complexity `2 ^ m`. -/
theorem exactInterventionComplexity_booleanFull (m : ℕ) (H : Type*) [AddCommGroup H] [Module ℝ H]
    [Nontrivial H] : exactInterventionComplexity (Finset (Fin m)) Finset.univ H = 2 ^ m := by
  rw [exactInterventionComplexity_eq_card]; simp
/-- Order-`q` Boolean interaction support $\{T \subseteq \mathrm{Fin}\,m : |T| \le q\}$. -/
def booleanOrderSupport (m q : ℕ) : Finset (Finset (Fin m)) := univ.filter fun T ↦ T.card ≤ q
/-- Membership characterization for `booleanOrderSupport`. -/
@[simp] theorem mem_booleanOrderSupport_iff {m q : ℕ} {T : Finset (Fin m)} :
    T ∈ booleanOrderSupport m q ↔ T.card ≤ q := by simp [booleanOrderSupport]
/-- Exact cardinality of `booleanOrderSupport m q` equals $\sum_{j=0}^q \binom{m}{j}$. -/
theorem card_booleanOrderSupport (m q : ℕ) :
    (booleanOrderSupport m q).card = ∑ j ∈ Finset.range (q + 1), m.choose j := by
  have heq : booleanOrderSupport m q =
      (range (q + 1)).biUnion fun j ↦ (univ : Finset (Fin m)).powersetCard j := by
    ext T; simp only [mem_booleanOrderSupport_iff, mem_biUnion, mem_range, mem_powersetCard_univ]
    exact ⟨fun h ↦ ⟨T.card, Nat.lt_succ_of_le h, rfl⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
  rw [heq, Finset.card_biUnion]
  · exact sum_congr rfl fun j _ ↦ by rw [card_powersetCard, card_univ, Fintype.card_fin]
  · exact fun i _ j _ hij ↦ disjoint_left.mpr fun T hTi hTj ↦ hij <|
      (mem_powersetCard_univ.mp hTi).symm.trans (mem_powersetCard_univ.mp hTj)
/-- Product-of-posets support `K₁ ×ˢ K₂` has exact intervention complexity `K₁.card * K₂.card`. -/
theorem exactInterventionComplexity_prod {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (K₁ : Finset P₁) (K₂ : Finset P₂) (H : Type*) [AddCommGroup H] [Module ℝ H] [Nontrivial H] :
    exactInterventionComplexity (P₁ × P₂) (K₁ ×ˢ K₂) H = K₁.card * K₂.card := by
  rw [exactInterventionComplexity_eq_card, Finset.card_product]

/-! ### 4. Out-of-sample prediction, falsification, and unified theorem -/
/-- When effects of `F` are supported on `K`, `F b` equals `supportedPrediction K` at all `b`. -/
theorem eq_supportedPrediction_of_isEffectSupportedOn {P H : Type*} [PartialOrder P]
    [LocallyFiniteOrderBot P] [AddCommGroup H] {K : Finset P} {F : P → H}
    (hsupp : IsEffectSupportedOn (K : Set P) (interventionalEffect F)) (b : P) :
    F b = supportedPrediction K (fun t : K ↦ interventionalEffect F t) b := by
  classical
  have hrec := congrFun (reconstructResponse_interventionalEffect F) b
  rw [reconstructResponse_apply] at hrec; rw [← hrec, supportedPrediction_apply_decidable]
  have hatt : (∑ t : K, if (t : P) ≤ b then interventionalEffect F t else 0) =
      ∑ s ∈ K, if s ≤ b then interventionalEffect F s else 0 := by rw [← sum_attach K]; rfl
  rw [hatt, ← sum_filter]; symm
  exact sum_subset (fun s hs ↦ mem_Iic.mpr (mem_filter.mp hs).2) fun s hs hnot ↦
    isEffectSupportedOn_iff.mp hsupp s fun hm ↦ hnot (mem_filter.mpr ⟨hm, mem_Iic.mp hs⟩)
section PredictionFalsification
variable {P D H : Type*} [PartialOrder P] [LocallyFiniteOrderBot P] [Finite D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H]
/-- Full-rank recovery and out-of-sample prediction for `F` with effects supported on `K`. -/
theorem existsUnique_effect_and_predict_of_full_rank {a : D → P} {K : Finset P}
    (hrank : (incidenceMatrix a K).rank = K.card) {F : P → H}
    (hsupp : IsEffectSupportedOn (K : Set P) (interventionalEffect F)) :
    ∃! ζ : K → H, (∀ i : D, incidenceObsLin a K H ζ i = F (a i)) ∧
      ∀ b : P, F b = supportedPrediction K ζ b := by
  let ζ₀ : K → H := fun t ↦ interventionalEffect F t
  have hpred := eq_supportedPrediction_of_isEffectSupportedOn hsupp
  have hfit : ∀ i, incidenceObsLin a K H ζ₀ i = F (a i) := fun i ↦ by
    rw [incidenceObsLin_eq_supportedPrediction, hpred (a i)]
  have hinj := (injective_incidenceObsLin_iff a K (H := H)).mpr hrank
  exact ⟨ζ₀, ⟨hfit, hpred⟩, fun ζ ⟨hfit', _⟩ ↦ hinj (funext fun i ↦ (hfit' i).trans (hfit i).symm)⟩
/-- Falsification of a declared effect support `K` from a held-out configuration mismatch. -/
theorem not_isEffectSupportedOn_of_heldOut_mismatch {a : D → P} {K : Finset P}
    (hrank : (incidenceMatrix a K).rank = K.card) {F : P → H} {ζ : K → H}
    (hfit : ∀ i : D, incidenceObsLin a K H ζ i = F (a i)) {b : P}
    (hmismatch : F b ≠ supportedPrediction K ζ b) :
    ¬ IsEffectSupportedOn (K : Set P) (interventionalEffect F) := fun hsupp ↦ by
  obtain ⟨ζ₀, ⟨hfit₀, hpred₀⟩, _⟩ := existsUnique_effect_and_predict_of_full_rank hrank hsupp
  have hinj := (injective_incidenceObsLin_iff a K (H := H)).mpr hrank
  exact hmismatch ((hinj (funext fun i ↦ (hfit i).trans (hfit₀ i).symm)) ▸ hpred₀ b)
end PredictionFalsification
/-- Unified universal causal--interventional representation packaging minimal causal quotient,
Möbius incidence completeness, experimental gauge, sharp quotient stability, exact intervention
complexity, and out-of-sample prediction. -/
theorem universal_interventional_calculus {H₀ Inp Obs Inn Out P D H : Type*} {N : ℕ}
    (L : CausalStepLaw H₀ Inp Obs Inn Out N) [PartialOrder P] [LocallyFiniteOrderBot P]
    [DecidableEq P] [Fintype D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H] (a : D → P) (K : Finset P) (F : P → H) :
    (L.predictiveQuotient.IsReachable ∧ L.predictiveQuotient.SufficientFor L ∧
      L.predictiveQuotient.IsBehaviorallyMinimal) ∧ (∃! ζ : P → H, reconstructResponse ζ = F) ∧
    (Module.finrank ℝ (LinearMap.ker (incidenceObsEuclidean a K H)) =
        Module.finrank ℝ H * (K.card - (incidenceMatrix a K).rank) ∧
      (Function.Injective (incidenceObsEuclidean a K H) ↔ (incidenceMatrix a K).rank = K.card)) ∧
    (0 < (incidenceMatrix a K).rank → ∀ (ζ : PiLp 2 (fun _ : K ↦ H)) (e : PiLp 2 (fun _ : D ↦ H)),
      let A := incidenceObsEuclidean a K H
      ‖A.moorePenroseInverse (A ζ + e) - (LinearMap.ker A)ᗮ.starProjection ζ‖ ≤
        ‖(LinearMap.range A).starProjection e‖ / (incidenceMatrix a K).minPosSingularValue) ∧
    exactInterventionComplexity P K H = K.card ∧ ((incidenceMatrix a K).rank = K.card →
      IsEffectSupportedOn (K : Set P) (interventionalEffect F) →
        ∀ b : P, F b = supportedPrediction K (fun t : K ↦ interventionalEffect F t) b) :=
  ⟨⟨L.isReachable_predictiveQuotient, L.sufficientFor_predictiveQuotient,
      L.isBehaviorallyMinimal_predictiveQuotient⟩, existsUnique_reconstructResponse_eq F,
    ⟨finrank_ker_incidenceObsEuclidean a K, injective_incidenceObsEuclidean_iff a K⟩,
    fun hpos ζ e ↦ quotient_stability_incidenceObsEuclidean hpos ζ e,
    exactInterventionComplexity_eq_card P K H,
    fun _ hsupp b ↦ eq_supportedPrediction_of_isEffectSupportedOn hsupp b⟩
/-- Non-degenerate sanity witness on order-2 Boolean support over `Fin 3` (`|K₂| = 7`, `d = 2`). -/
theorem orderTwoBooleanThree_sanity :
    let K₂ := booleanOrderSupport 3 2; let a : K₂ → Finset (Fin 3) := Subtype.val
    K₂.card = 7 ∧ (incidenceMatrix a K₂).rank = 7 ∧
      0 < (incidenceMatrix a K₂).minPosSingularValue ∧
      Function.Injective (incidenceObsEuclidean a K₂ (EuclideanSpace ℝ (Fin 2))) ∧
      exactInterventionComplexity (Finset (Fin 3)) K₂ (EuclideanSpace ℝ (Fin 2)) = 7 := by
  dsimp only; have hcard : (booleanOrderSupport 3 2).card = 7 := by
    rw [card_booleanOrderSupport]; decide
  have hrank := (rank_saturatedIncidenceMatrix (booleanOrderSupport 3 2)).trans hcard
  exact ⟨hcard, hrank, Matrix.minPosSingularValue_pos_iff.mpr
      fun h0 ↦ by simp [h0] at hrank,
    (injective_incidenceObsEuclidean_iff _ _).mpr (hrank.trans hcard.symm),
    (exactInterventionComplexity_eq_card _ _ _).trans hcard⟩
end Papers.arxiv_2607_07206
