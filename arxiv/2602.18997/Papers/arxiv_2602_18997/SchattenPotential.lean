module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danil Akhtiamov, Reza Ghane, Omead
   Pooladzandi, Babak Hassibi, "Implicit Bias and Convergence of Matrix Stochastic Mirror
   Descent", arXiv:2602.18997 (v2), https://arxiv.org/abs/2602.18997. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralSmoothness.Sendov
public import Papers.arxiv_2602_18997.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Schatten-`p` Regularized Mirror Potentials for Matrix SMD

Formalization of Examples 3 and 4 from *Implicit Bias and Convergence of Matrix Stochastic Mirror
Descent* (`arXiv:2602.18997v2`): strong convexity, differentiability, global `C²` smoothness for
`p ≥ 2` (Example 3), and the nonsingularity characterization of `C²` smoothness and bounded
Hessians on Bregman sublevel sets for `1 < p < 2` (Example 4).

## Main declarations

- **Schatten-`p` regularized potential**: `schattenRegularizedPotential`,
  `schattenRegularizedPotential_def`, `schattenRegularizedPotential_apply`.
- **Strong convexity & differentiability**: `schattenRegularizedPotential_strongConvexOn_two_mul`,
  `schattenRegularizedPotential_strongConvexOn`,
  `schattenRegularizedPotential_differentiable_of_one_lt`.
- **Example 3 (`p ≥ 2`)**: `schattenRegularizedPotential_contDiff_two_of_two_le`,
  `schattenRegularizedPotential_assumptions1To6_of_two_le`.
- **Example 4 (`1 < p < 2`)**: `schattenRegularizedPotential_contDiffAt_two_iff_of_lt_two`,
  `schattenRegularizedPotential_assumptions1To5_of_lt_two`,
  `schattenRegularizedPotential_assumptions1To6_iff_of_lt_two`.

## Source correspondence

- `matrix_mirror_descent.tex`:
  - Section III (`L232–237`, Examples 3 and 4): `schattenRegularizedPotential` through
    `schattenRegularizedPotential_assumptions1To6_iff_of_lt_two`.

## Formalization Notes

None; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2602_18997

section NormBridges

private def SupMat (d k : ℕ) := Matrix (Fin d) (Fin k) ℝ
private def toSup {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) : SupMat d k := W
private def ofSup {d k : ℕ} (W : SupMat d k) : Matrix (Fin d) (Fin k) ℝ := W

private instance instNormedAddCommGroupSupMat (d k : ℕ) : NormedAddCommGroup (SupMat d k) :=
  Matrix.normedAddCommGroup

private instance instNormedSpaceSupMat (d k : ℕ) : NormedSpace ℝ (SupMat d k) := Matrix.normedSpace

private def frobeniusToElementwiseCLE (d k : ℕ) :
    Matrix (Fin d) (Fin k) ℝ ≃L[ℝ] SupMat d k :=
  ({ toFun := toSup, invFun := ofSup, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Matrix (Fin d) (Fin k) ℝ ≃ₗ[ℝ] SupMat d k).toContinuousLinearEquiv

private def toEucLinear (d k : ℕ) :
    Matrix (Fin d) (Fin k) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin k) :=
  { toFun := fun W ↦ WithLp.toLp 2 (fun ij : Fin d × Fin k ↦ W ij.1 ij.2)
    invFun := fun x ↦ Matrix.of fun i j ↦ x.ofLp (i, j)
    left_inv := fun _ ↦ by ext _ _; rfl, right_inv := fun _ ↦ by ext ⟨_, _⟩; rfl
    map_add' := fun _ _ ↦ by ext ⟨_, _⟩; rfl, map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; rfl }

private lemma norm_toEucLinear {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    ‖toEucLinear d k W‖ = ‖W‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [toEucLinear, Real.norm_eq_abs, sq]

private def toEucCLE (d k : ℕ) :
    Matrix (Fin d) (Fin k) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin d × Fin k) :=
  (toEucLinear d k).toContinuousLinearEquiv

private lemma inner_toEucCLE {d k : ℕ} (U V : Matrix (Fin d) (Fin k) ℝ) :
    ⟪toEucCLE d k U, toEucCLE d k V⟫_ℝ = ⟪U, V⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.frobenius_real_inner_eq_sum_mul,
    dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [toEucCLE, toEucLinear, mul_comm]

private def supTransposeCLE (d k : ℕ) : SupMat d k ≃L[ℝ] SupMat k d :=
  let T : SupMat d k ≃ₗ[ℝ] SupMat k d :=
    { toFun := fun W ↦ toSup (ofSup W)ᵀ, invFun := fun W ↦ toSup (ofSup W)ᵀ
      left_inv := fun W ↦ Matrix.transpose_transpose (ofSup W)
      right_inv := fun W ↦ Matrix.transpose_transpose (ofSup W)
      map_add' := fun U V ↦ Matrix.transpose_add (ofSup U) (ofSup V)
      map_smul' := fun r W ↦ Matrix.transpose_smul r (ofSup W) }
  { T with
    continuous_toFun := (T.toLinearMap.mkContinuous 1 fun W ↦ by
      rw [one_mul]
      exact (@Matrix.norm_transpose (Fin d) (Fin k) ℝ _ _ _ (ofSup W)).le).continuous
    continuous_invFun := (T.symm.toLinearMap.mkContinuous 1 fun W ↦ by
      rw [one_mul]
      exact (@Matrix.norm_transpose (Fin k) (Fin d) ℝ _ _ _ (ofSup W)).le).continuous }

private lemma schattenNorm_transpose {d k : ℕ} {q : ℝ} (hq : 0 < q)
    (X : Matrix (Fin d) (Fin k) ℝ) : Matrix.schattenNorm q Xᵀ = Matrix.schattenNorm q X := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.schattenNorm_conjTranspose hq X

open PaperLib.Matrix Matrix in
private lemma singularValues_eq_singularValueVec {n m : ℕ} (hmn : m ≤ n)
    (X : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    X.toEuclideanLin.singularValues j = singularValueVec X j := by
  obtain ⟨U, V, hUUt, _, _, hVtV, hX⟩ := exists_orth_mul_rectDiagCLM_singularValueVec hmn X
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hUUt
  have hV : Vᵀ ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hVtV
  let R := rectDiagCLM hmn (singularValueVec X)
  have hX' : X = ((⟨U, hU⟩ : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * R *
      ((⟨Vᵀ, hV⟩ : Matrix.unitaryGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) := hX
  conv_lhs => rw [hX']
  rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.singularValues_toEuclideanLin_unitary_mul]
  have hR_adj : LinearMap.adjoint R.toEuclideanLin ∘ₗ R.toEuclideanLin =
      (Rᵀ * R).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa only [Matrix.toEuclideanLin] using (Matrix.toLpLin_mul_same (p := 2) Rᵀ R).symm
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have hb (i : Fin m) : (LinearMap.adjoint R.toEuclideanLin ∘ₗ R.toEuclideanLin) (b i) =
      ((singularValueVec X i ^ 2 : ℝ) : ℝ) • b i := by
    rw [hR_adj, transpose_rectDiagCLM_mul_self]; ext a
    simp [b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  have hanti : Antitone (fun i : Fin m ↦ singularValueVec X i ^ 2) := fun _ _ hab ↦
    pow_le_pow_left₀ (singularValueVec_nonneg X _) (antitone_singularValueVec X hab) 2
  exact (sq_eq_sq₀ (R.toEuclideanLin.singularValues_nonneg j)
    (singularValueVec_nonneg X j)).mp
    (R.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hb j)

private lemma schattenNorm_rpow_eq_sum_abs_singularValueVec {n m : ℕ} (hmn : m ≤ n)
    {p : ℝ} (hp : 0 < p) (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.schattenNorm p X ^ p = ∑ j : Fin m, |PaperLib.Matrix.singularValueVec X j| ^ p := by
  rw [schattenNorm_rpow_eq_sum_min hp X]
  have hmin : min n m = m := min_eq_right hmn
  refine Finset.sum_bij (fun i _ ↦ Fin.cast hmin i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.cast_injective hmin h)
    (fun j _ ↦ ⟨Fin.cast hmin.symm j, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ ↦ ?_)
  rw [← show (Fin.cast hmin i : ℕ) = (i : ℕ) from rfl,
    singularValues_eq_singularValueVec hmn X (Fin.cast hmin i),
    abs_of_nonneg (PaperLib.Matrix.singularValueVec_nonneg X _)]

private lemma contDiff_schattenNorm_rpow_sup {d k : ℕ} {q : ℝ} (hq : 0 < q)
    {r : ℕ∞} (hr : ContDiff ℝ r (fun t : ℝ ↦ |t| ^ q)) :
    ContDiff ℝ r (fun W : SupMat d k ↦ Matrix.schattenNorm q (ofSup W) ^ q) := by
  have hsum_diff (m : ℕ) : ContDiff ℝ r (fun y : Fin m → ℝ ↦ ∑ j : Fin m, |y j| ^ q) :=
    ContDiff.sum fun j _ ↦ hr.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff
  have hperm (m : ℕ) (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ) :
      (∑ j : Fin m, |y (σ j)| ^ q) = ∑ j : Fin m, |y j| ^ q := Equiv.sum_comp σ fun j ↦ |y j| ^ q
  have hsign (m : ℕ) (ε : Fin m → ℤˣ) (y : Fin m → ℝ) :
      (∑ j : Fin m, |(ε j : ℝ) * y j| ^ q) = ∑ j : Fin m, |y j| ^ q :=
    Finset.sum_congr rfl fun j _ ↦ by rcases Int.units_eq_one_or (ε j) with h1 | h1 <;> simp [h1]
  rcases le_total k d with hkd | hdk
  · rw [show (fun W : SupMat d k ↦ Matrix.schattenNorm q (ofSup W) ^ q) =
        fun W : SupMat d k ↦ ∑ j : Fin k, |PaperLib.Matrix.singularValueVec (ofSup W) j| ^ q from
      funext fun W ↦ schattenNorm_rpow_eq_sum_abs_singularValueVec hkd hq (ofSup W)]
    exact PaperLib.Matrix.contDiff_comp_singularValueVec (n := d) (m := k) (p := r)
      hkd (hperm k) (hsign k) (hsum_diff k)
  · let Φ : SupMat d k ≃L[ℝ] SupMat k d := supTransposeCLE d k
    have hcomp : ContDiff ℝ r
        (fun X : SupMat k d ↦ ∑ j : Fin d, |PaperLib.Matrix.singularValueVec (ofSup X) j| ^ q) :=
      PaperLib.Matrix.contDiff_comp_singularValueVec (n := k) (m := d) (p := r)
        hdk (hperm d) (hsign d) (hsum_diff d)
    have heq : (fun W : SupMat d k ↦ Matrix.schattenNorm q (ofSup W) ^ q) =
        (fun X : SupMat k d ↦ ∑ j : Fin d, |PaperLib.Matrix.singularValueVec (ofSup X) j| ^ q) ∘
          Φ := by
      ext W
      rw [← schattenNorm_transpose hq (ofSup W),
        schattenNorm_rpow_eq_sum_abs_singularValueVec hdk hq (ofSup W)ᵀ]; rfl
    rw [heq]; exact hcomp.comp Φ.contDiff

private lemma contDiffAt_schattenNorm_rpow_sup_iff {d k : ℕ} (_hdk : 0 < min d k)
    {q : ℝ} (hq : 0 < q) {r : ℕ∞}
    (hr_sym : ∀ (m : ℕ) (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ),
      (∑ j : Fin m, |(ε j : ℝ) * y (σ j)| ^ q) = ∑ j : Fin m, |y j| ^ q)
    (W : SupMat d k) :
    ContDiffAt ℝ r (fun X : SupMat d k ↦ Matrix.schattenNorm q (ofSup X) ^ q) W ↔
      if k ≤ d then
        ContDiffAt ℝ r (fun y : Fin k → ℝ ↦ ∑ j : Fin k, |y j| ^ q)
          (PaperLib.Matrix.singularValueVec (ofSup W))
      else
        ContDiffAt ℝ r (fun y : Fin d → ℝ ↦ ∑ j : Fin d, |y j| ^ q)
          (PaperLib.Matrix.singularValueVec (ofSup W)ᵀ) := by
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte]
    rw [show (fun X : SupMat d k ↦ Matrix.schattenNorm q (ofSup X) ^ q) =
        (fun y : Fin k → ℝ ↦ ∑ j : Fin k, |y j| ^ q) ∘ PaperLib.Matrix.singularValueVec from
      funext fun X ↦ schattenNorm_rpow_eq_sum_abs_singularValueVec hkd hq (ofSup X)]
    exact PaperLib.Matrix.contDiffAt_comp_singularValueVec_iff hkd
      (Eventually.of_forall fun y ε σ _ ↦ hr_sym k ε σ y)
  · have hdk' : d ≤ k := Nat.le_of_not_ge hkd
    simp only [hkd, ↓reduceIte]
    let Φ : SupMat d k ≃L[ℝ] SupMat k d := supTransposeCLE d k
    have hiffΦ : ContDiffAt ℝ r (fun X : SupMat d k ↦ Matrix.schattenNorm q (ofSup X) ^ q) W ↔
        ContDiffAt ℝ r (fun Y : SupMat k d ↦ Matrix.schattenNorm q (ofSup Y) ^ q) (Φ W) := by
      rw [show (fun X : SupMat d k ↦ Matrix.schattenNorm q (ofSup X) ^ q) =
          (fun Y : SupMat k d ↦ Matrix.schattenNorm q (ofSup Y) ^ q) ∘ Φ from
        funext fun X ↦ by rw [← schattenNorm_transpose hq (ofSup X)]; rfl]
      exact ⟨fun h ↦ (h.comp (Φ W) Φ.symm.contDiff.contDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun Y ↦ by simp), fun h ↦ h.comp W Φ.contDiff.contDiffAt⟩
    rw [hiffΦ, show (fun Y : SupMat k d ↦ Matrix.schattenNorm q (ofSup Y) ^ q) =
        (fun y : Fin d → ℝ ↦ ∑ j : Fin d, |y j| ^ q) ∘ PaperLib.Matrix.singularValueVec from
      funext fun Y ↦ schattenNorm_rpow_eq_sum_abs_singularValueVec hdk' hq (ofSup Y)]
    exact PaperLib.Matrix.contDiffAt_comp_singularValueVec_iff hdk'
      (Eventually.of_forall fun y ε σ _ ↦ hr_sym d ε σ y)

private lemma contDiff_const_mul_frobenius_norm_sq {d k : ℕ} (ν : ℝ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun W : Matrix (Fin d) (Fin k) ℝ ↦ ν * ‖W‖ ^ 2) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_id)

end NormBridges

/-! ### Examples 3 & 4: Schatten-`p` Regularized Mirror Potential -/

/-- Schatten-`p` regularized mirror potential
`ψ(W) = ‖W‖_{Schatten, p}^p + ν ‖W‖_F^2` (Section III, Examples 3 and 4). -/
def schattenRegularizedPotential {d k : ℕ} (p ν : ℝ) (W : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  Matrix.schattenNorm p W ^ p + ν * ‖W‖ ^ 2

theorem schattenRegularizedPotential_def {d k : ℕ} (p ν : ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    schattenRegularizedPotential p ν W = Matrix.schattenNorm p W ^ p + ν * ‖W‖ ^ 2 := by rfl

@[simp, grind =]
theorem schattenRegularizedPotential_apply {d k : ℕ} (p ν : ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    schattenRegularizedPotential p ν W = Matrix.schattenNorm p W ^ p + ν * ‖W‖ ^ 2 := by rfl

private lemma convexOn_schattenNorm_rpow {d k : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun W : Matrix (Fin d) (Fin k) ℝ ↦ Matrix.schattenNorm p W ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hconv_norm :
      ConvexOn ℝ Set.univ (fun W : Matrix (Fin d) (Fin k) ℝ ↦ Matrix.schattenNorm p W) :=
    ⟨convex_univ, fun U _ V _ a b ha hb _ ↦ (Matrix.schattenNorm_add_le hp _ _).trans_eq <| by
      dsimp only; rw [smul_eq_mul, smul_eq_mul, Matrix.schattenNorm_smul hp0,
        Matrix.schattenNorm_smul hp0, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩
  exact ⟨convex_univ, fun U _ V _ a b ha hb hab ↦
    (Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
      (hconv_norm.2 (mem_univ U) (mem_univ V) ha hb hab) hp0.le).trans
      ((convexOn_rpow hp).2 (Matrix.schattenNorm_nonneg p U)
        (Matrix.schattenNorm_nonneg p V) ha hb hab)⟩

/-- For `1 ≤ p` and `0 < ν`, `schattenRegularizedPotential p ν` is `(2 * ν)`-strongly convex
(and hence `ν`-strongly convex) on `ℝ^{d × k}`. -/
theorem schattenRegularizedPotential_strongConvexOn_two_mul {d k : ℕ} {p ν : ℝ}
    (hp : 1 ≤ p) (hν : 0 < ν) :
    StrongConvexOn Set.univ (2 * ν) (schattenRegularizedPotential (d := d) (k := k) p ν) := by
  refine ⟨convex_univ, fun U _ V _ a b ha hb hab ↦ ?_⟩
  have hsch := (convexOn_schattenNorm_rpow hp).2 (mem_univ U) (mem_univ V) ha hb hab
  have hnorm_id : ‖a • U + b • V‖ ^ 2 = a * ‖U‖ ^ 2 + b * ‖V‖ ^ 2 - a * b * ‖U - V‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, ← inner_toEucCLE, map_smul, map_smul, inner_smul_left,
      inner_smul_right, inner_toEucCLE, conj_trivial]
    linear_combination ‖U‖ ^ 2 * (by linear_combination a * hab : a ^ 2 = a - a * b) +
      ‖V‖ ^ 2 * (by linear_combination b * hab : b ^ 2 = b - a * b)
  have hmul := mul_le_mul_of_nonneg_left (le_of_eq hnorm_id) hν.le
  dsimp only [schattenRegularizedPotential, smul_eq_mul] at *; linarith

/-- For `1 ≤ p` and `0 < ν`, `schattenRegularizedPotential p ν` is `ν`-strongly convex on
`ℝ^{d × k}`. -/
theorem schattenRegularizedPotential_strongConvexOn {d k : ℕ} {p ν : ℝ}
    (hp : 1 ≤ p) (hν : 0 < ν) :
    StrongConvexOn Set.univ ν (schattenRegularizedPotential (d := d) (k := k) p ν) :=
  (schattenRegularizedPotential_strongConvexOn_two_mul hp hν).mono (by linarith)

private lemma rpow_self_div {x q : ℝ} (hx : 0 < x) : x⁻¹ * x ^ q = x ^ (q - 1) := by
  conv_lhs => rw [← Real.rpow_neg_one x, ← Real.rpow_add hx, neg_add_eq_sub]

private lemma hasDerivAt_abs_rpow_of_one_lt {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p)
      (if 0 < t then p * t ^ (p - 1) else if t < 0 then -p * (-t) ^ (p - 1) else 0) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte, hneg]
    have hev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 t] fun x ↦ (-x) ^ p := by
      filter_upwards [Iio_mem_nhds hneg] with x hx; rw [abs_of_neg hx]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert HasDerivAt.comp t
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_ne_zero.mpr hneg.ne)))
      (hasDerivAt_id t).neg using 1 <;> [rfl; ring]
  · simp only [lt_irrefl, ↓reduceIte]
    have h0 : |(0 : ℝ)| ^ p = 0 := by rw [abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne']
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun s : ℝ ↦ s⁻¹ • (|0 + s| ^ p - |(0 : ℝ)| ^ p)) =ᶠ[𝓝[≠] 0]
        fun s ↦ (if 0 < s then (1 : ℝ) else -1) * |s| ^ (p - 1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [h0, zero_add, smul_eq_mul, sub_zero]
      rcases lt_trichotomy s 0 with hsn | rfl | hsp
      · simp only [not_lt.mpr hsn.le, ↓reduceIte, abs_of_neg hsn, neg_one_mul]
        rw [show s⁻¹ * (-s) ^ p = -((-s)⁻¹ * (-s) ^ p) by ring, rpow_self_div (neg_pos.mpr hsn)]
      · exact (hs rfl).elim
      · simp only [hsp, ↓reduceIte, abs_of_pos hsp, one_mul, rpow_self_div hsp]
    have htend : Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h := (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).tendsto 0
      rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] at h; exact h.mono_left nhdsWithin_le_nhds
    refine Tendsto.congr' hev.symm (squeeze_zero_norm' ?_ htend)
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
    split_ifs <;> simp
  · simp only [hpos, ↓reduceIte]
    have hev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 t] fun x ↦ x ^ p := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx; rw [abs_of_pos hx]
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).congr_of_eventuallyEq hev

private lemma deriv_abs_rpow_of_one_lt {p : ℝ} (hp : 1 < p) :
    deriv (fun t : ℝ ↦ |t| ^ p) = fun t : ℝ ↦
      if 0 < t then p * t ^ (p - 1) else if t < 0 then -p * (-t) ^ (p - 1) else 0 :=
  funext fun t ↦ (hasDerivAt_abs_rpow_of_one_lt hp t).deriv

private lemma continuous_deriv_abs_rpow_of_one_lt {p : ℝ} (hp : 1 < p) :
    Continuous (fun t : ℝ ↦
      if 0 < t then p * t ^ (p - 1) else if t < 0 then -p * (-t) ^ (p - 1) else 0) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : Continuous (fun t : ℝ ↦ p * (max t 0) ^ (p - 1)) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp1.le)
  have h2 : Continuous (fun t : ℝ ↦ -p * (max (-t) 0) ^ (p - 1)) :=
    continuous_const.mul ((continuous_id.neg.max continuous_const).rpow_const fun _ ↦ Or.inr hp1.le)
  convert h1.add h2 using 1; ext t
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · simp [not_lt.mpr hneg.le, hneg, max_eq_right hneg.le, max_eq_left (neg_nonneg.mpr hneg.le),
      Real.zero_rpow hp1.ne']
  · simp [Real.zero_rpow hp1.ne']
  · simp [hpos, max_eq_left hpos.le, max_eq_right (neg_nonpos.mpr hpos.le), Real.zero_rpow hp1.ne']

private lemma contDiff_one_abs_rpow_of_one_lt {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ (1 : ℕ∞) (fun t : ℝ ↦ |t| ^ p) := by
  rw [show ((1 : ℕ∞) : WithTop ℕ∞) = 1 from rfl, contDiff_one_iff_deriv,
    deriv_abs_rpow_of_one_lt hp]
  exact ⟨fun t ↦ (hasDerivAt_abs_rpow_of_one_lt hp t).differentiableAt,
    continuous_deriv_abs_rpow_of_one_lt hp⟩

private lemma hasDerivAt_deriv_abs_rpow_of_two_lt {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ if 0 < x then p * x ^ (p - 1) else if x < 0 then -p * (-x) ^ (p - 1) else 0)
      (p * (p - 1) * |t| ^ (p - 2)) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hev : (fun x : ℝ ↦ if 0 < x then p * x ^ (p - 1)
          else if x < 0 then -p * (-x) ^ (p - 1) else 0) =ᶠ[𝓝 t]
        fun x ↦ -p * (-x) ^ (p - 1) := by
      filter_upwards [Iio_mem_nhds hneg] with x (hx : x < 0); simp [not_lt.mpr hx.le, hx]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert (HasDerivAt.comp t
      (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (neg_ne_zero.mpr hneg.ne)))
      (hasDerivAt_id t).neg).const_mul (-p) using 1 <;>
      [rfl; (rw [abs_of_neg hneg]; ring_nf)]
  · have hp2 : 0 < p - 2 := sub_pos.mpr hp
    rw [abs_zero, Real.zero_rpow hp2.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : (if (0 : ℝ) < 0 then p * (0 : ℝ) ^ (p - 1)
        else if (0 : ℝ) < 0 then -p * (-(0 : ℝ)) ^ (p - 1) else 0) = 0 := by simp
    have hev : (fun s : ℝ ↦ s⁻¹ • ((if 0 < 0 + s then p * (0 + s) ^ (p - 1)
          else if 0 + s < 0 then -p * (-(0 + s)) ^ (p - 1) else 0) - 0)) =ᶠ[𝓝[≠] 0]
        fun s ↦ p * |s| ^ (p - 2) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [zero_add, smul_eq_mul, sub_zero]
      rcases lt_trichotomy s 0 with hsn | rfl | hsp
      · simp only [not_lt.mpr hsn.le, ↓reduceIte, hsn, abs_of_neg hsn]
        rw [show s⁻¹ * (-p * (-s) ^ (p - 1)) = p * ((-s)⁻¹ * (-s) ^ (p - 1)) by ring,
          rpow_self_div (neg_pos.mpr hsn)]; ring_nf
      · exact (hs rfl).elim
      · simp only [hsp, ↓reduceIte, abs_of_pos hsp]
        rw [show s⁻¹ * (p * s ^ (p - 1)) = p * (s⁻¹ * s ^ (p - 1)) by ring,
          rpow_self_div hsp]; ring_nf
    have htend : Tendsto (fun s : ℝ ↦ p * |s| ^ (p - 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp2.ne'] using
        tendsto_const_nhds.mul ((continuous_abs.rpow_const fun _ ↦ Or.inr hp2.le).tendsto 0)
    rw [h0]; exact (htend.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hev : (fun x : ℝ ↦ if 0 < x then p * x ^ (p - 1)
          else if x < 0 then -p * (-x) ^ (p - 1) else 0) =ᶠ[𝓝 t]
        fun x ↦ p * x ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds hpos] with x (hx : 0 < x); simp [hx]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hpos.ne')).const_mul p using 1
    rw [abs_of_pos hpos]; ring_nf

private lemma contDiff_two_abs_rpow_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ (2 : ℕ∞) (fun t : ℝ ↦ |t| ^ p) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [show (fun t : ℝ ↦ |t| ^ (2 : ℝ)) = fun t ↦ t ^ (2 : ℕ) from
      funext fun t ↦ by simp [sq_abs]]
    exact (contDiff_id.pow 2).of_le le_top
  · have hp1 : 1 < p := by linarith
    rw [show ((2 : ℕ∞) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_abs_rpow_of_one_lt hp1 t).differentiableAt, by simp, ?_⟩
    rw [deriv_abs_rpow_of_one_lt hp1, contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_deriv_abs_rpow_of_two_lt hp2 t).differentiableAt, ?_⟩
    rw [show deriv (fun t : ℝ ↦ if 0 < t then p * t ^ (p - 1)
          else if t < 0 then -p * (-t) ^ (p - 1) else 0) =
        fun t : ℝ ↦ p * (p - 1) * |t| ^ (p - 2) from
      funext fun t ↦ (hasDerivAt_deriv_abs_rpow_of_two_lt hp2 t).deriv]
    exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp2).le)

private lemma contDiff_schattenNorm_rpow_of_contDiff_abs_rpow {d k : ℕ} {q : ℝ} (hq : 0 < q)
    {r : ℕ∞} (hr : ContDiff ℝ r (fun t : ℝ ↦ |t| ^ q)) :
    ContDiff ℝ r (fun W : Matrix (Fin d) (Fin k) ℝ ↦ Matrix.schattenNorm q W ^ q) :=
  (contDiff_schattenNorm_rpow_sup hq hr).comp (frobeniusToElementwiseCLE d k).contDiff

private lemma schattenRegularizedPotential_contDiff_one_of_one_lt {d k : ℕ} {p ν : ℝ}
    (hp : 1 < p) : ContDiff ℝ (1 : ℕ∞) (schattenRegularizedPotential (d := d) (k := k) p ν) :=
  (contDiff_schattenNorm_rpow_of_contDiff_abs_rpow (zero_lt_one.trans hp)
    (contDiff_one_abs_rpow_of_one_lt hp)).add (contDiff_const_mul_frobenius_norm_sq ν)

/-- For `1 < p`, `schattenRegularizedPotential p ν` is Fréchet differentiable everywhere on
`ℝ^{d × k}`. -/
theorem schattenRegularizedPotential_differentiable_of_one_lt {d k : ℕ} {p ν : ℝ} (hp : 1 < p) :
    Differentiable ℝ (schattenRegularizedPotential (d := d) (k := k) p ν) :=
  (schattenRegularizedPotential_contDiff_one_of_one_lt hp).differentiable one_ne_zero

/-- For `2 ≤ p`, `schattenRegularizedPotential p ν` is twice continuously differentiable (`C²`)
everywhere on `ℝ^{d × k}` (Example 3). -/
theorem schattenRegularizedPotential_contDiff_two_of_two_le {d k : ℕ} {p ν : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ (2 : ℕ∞) (schattenRegularizedPotential (d := d) (k := k) p ν) :=
  (contDiff_schattenNorm_rpow_of_contDiff_abs_rpow (by linarith)
    (contDiff_two_abs_rpow_of_two_le hp)).add (contDiff_const_mul_frobenius_norm_sq ν)

private lemma exists_hessian_bound_of_contDiffOn_nhds_general {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {ψ : E → ℝ} {W_star : E} {r₀ ν : ℝ} (hν : 0 < ν) (hψ_sc : StrongConvexOn Set.univ ν ψ)
    (hψ_c1 : ContDiff ℝ (1 : ℕ∞) ψ)
    (hψ_loc_c2 : ∀ W ∈ {W : E | ψ W_star - ψ W - fderiv ℝ ψ W (W_star - W) ≤ r₀},
      ContDiffAt ℝ (2 : ℕ∞) ψ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ W ∈ {W : E | ψ W_star - ψ W - fderiv ℝ ψ W (W_star - W) ≤ r₀},
      ∀ H : E, ⟪H, fderiv ℝ (gradient ψ) W H⟫_ℝ ≤ C * ‖H‖ ^ 2 := by
  let ℬ : Set E := {W : E | ψ W_star - ψ W - fderiv ℝ ψ W (W_star - W) ≤ r₀}
  have hclosed : IsClosed ℬ := isClosed_le ((continuous_const.sub hψ_c1.continuous).sub
    (((hψ_c1.fderiv_right (by decide : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ∞))).continuous).clm_apply
      (continuous_const.sub continuous_id))) continuous_const
  have hℬ_comp : IsCompact ℬ :=
    (isCompact_closedBall W_star √(max 0 (2 * r₀ / ν))).of_isClosed_subset hclosed
      fun W (hW : ψ W_star - ψ W - fderiv ℝ ψ W (W_star - W) ≤ r₀) ↦ by
        have htan := (strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
          (fun U _ ↦ (hψ_c1.differentiable one_ne_zero U).hasFDerivAt.hasFDerivWithinAt)).mp
          hψ_sc W_star (mem_univ _) W (mem_univ _)
        have hsq : ‖W - W_star‖ ^ 2 ≤ 2 * r₀ / ν := by rw [norm_sub_rev, le_div_iff₀ hν]; linarith
        rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (hsq.trans (le_max_right _ _))
  have hU_ex : ∀ W ∈ ℬ, ∃ U : Set E, IsOpen U ∧ W ∈ U ∧ ContDiffOn ℝ (2 : ℕ∞) ψ U := fun W hW ↦
    let ⟨U₀, hU₀_nhds, hU₀_diff⟩ := (hψ_loc_c2 W hW).contDiffOn le_rfl (by simp)
    let ⟨U, hU_sub, hU_open, hWU⟩ := mem_nhds_iff.mp hU₀_nhds
    ⟨U, hU_open, hWU, hU₀_diff.mono hU_sub⟩
  choose U hU_open hWU hU_diff using hU_ex
  let V : Set E := ⋃ W, ⋃ hW : W ∈ ℬ, U W hW
  have hV_open : IsOpen V := isOpen_iUnion fun W ↦ isOpen_iUnion fun hW ↦ hU_open W hW
  have hV_diff : ContDiffOn ℝ (2 : ℕ∞) ψ V := fun x hx ↦ by
    obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp hx
    exact ((hU_diff W hW x hxW).contDiffAt ((hU_open W hW).mem_nhds hxW)).contDiffWithinAt
  have hgrad_c1 : ContDiffOn ℝ (1 : ℕ∞) (gradient ψ) V := by
    rw [show gradient ψ = fun W ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ψ W) from rfl]
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn fun x hx ↦
      (((hV_diff x hx).contDiffAt (hV_open.mem_nhds hx)).fderiv_right
        (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞))).contDiffWithinAt
  have hbdd : BddAbove ((fun W ↦ ‖fderiv ℝ (gradient ψ) W‖) '' ℬ) :=
    (hℬ_comp.image_of_continuousOn
      ((hgrad_c1.continuousOn_fderiv_of_isOpen hV_open le_rfl).mono
        fun W hW ↦ mem_iUnion.mpr ⟨W, mem_iUnion.mpr ⟨hW, hWU W hW⟩⟩).norm).bddAbove
  let C : ℝ := max 1 (sSup ((fun W ↦ ‖fderiv ℝ (gradient ψ) W‖) '' ℬ))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun W hW H ↦ ?_⟩
  have hle_C : ‖fderiv ℝ (gradient ψ) W‖ ≤ C :=
    (le_csSup hbdd (mem_image_of_mem _ hW)).trans (le_max_right _ _)
  exact (real_inner_le_norm H _).trans <| (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.le_opNorm _ H).trans (mul_le_mul_of_nonneg_right hle_C (norm_nonneg H)))
    (norm_nonneg H)).trans_eq (by ring)

private lemma frobenius_smul_eq {d k : ℕ} (r : ℝ) (A : Matrix (Fin d) (Fin k) ℝ) :
    @SMul.smul ℝ (Matrix (Fin d) (Fin k) ℝ)
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin d) (n := Fin k)).toModule.toSMul
      r A = r • A := by
  apply ext_inner_left ℝ; intro B; rw [real_inner_comm]
  exact (Matrix.frobeniusInnerProductSpace.smul_left A B r).trans
    ((Matrix.frobenius_inner_smul_left r A B).symm.trans (real_inner_comm (r • A) B).symm)

private lemma exists_hessian_bound_of_contDiffOn_nhds {d k : ℕ}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {W₀ W_star : Matrix (Fin d) (Fin k) ℝ}
    {ν : ℝ} (hν : 0 < ν) (hψ_sc : StrongConvexOn Set.univ ν ψ)
    (hψ_c1 : ContDiff ℝ (1 : ℕ∞) ψ)
    (hψ_loc_c2 : ∀ W ∈ bregmanSublevel ψ W_star W₀, ContDiffAt ℝ (2 : ℕ∞) ψ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ W ∈ bregmanSublevel ψ W_star W₀, ∀ H : Matrix (Fin d) (Fin k) ℝ,
      ⟪H, fderiv ℝ (gradient ψ) W H⟫_ℝ ≤ C * ‖H‖ ^ 2 := by
  let Φ := toEucCLE d k
  let ψ' : EuclideanSpace ℝ (Fin d × Fin k) → ℝ := fun x ↦ ψ (Φ.symm x)
  have hψ'_sc : StrongConvexOn Set.univ ν ψ' := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hnorm : ‖Φ.symm x - Φ.symm y‖ = ‖x - y‖ := by
      rw [← map_sub]; exact (norm_toEucLinear _).symm.trans (congr_arg norm (Φ.apply_symm_apply _))
    simpa only [ψ', map_add, map_smul, hnorm] using
      hψ_sc.2 (mem_univ (Φ.symm x)) (mem_univ (Φ.symm y)) ha hb hab⟩
  have hψ'_c1 : ContDiff ℝ (1 : ℕ∞) ψ' := hψ_c1.comp Φ.symm.contDiff
  have hfderiv_ψ (W : Matrix (Fin d) (Fin k) ℝ) :
      fderiv ℝ ψ W = (fderiv ℝ ψ' (Φ W)).comp Φ.toContinuousLinearMap := by
    rw [show ψ = ψ' ∘ Φ from funext fun U ↦ by simp [ψ']]
    exact (HasFDerivAt.comp W (hψ'_c1.differentiable one_ne_zero (Φ W)).hasFDerivAt
      Φ.hasFDerivAt).fderiv
  let r₀ : ℝ := bregmanDivergence ψ W_star W₀
  have hloc' : ∀ x ∈ {x | ψ' (Φ W_star) - ψ' x - fderiv ℝ ψ' x (Φ W_star - x) ≤ r₀},
      ContDiffAt ℝ (2 : ℕ∞) ψ' x := fun x hx ↦ by
    refine (hψ_loc_c2 (Φ.symm x) ?_).comp x Φ.symm.contDiff.contDiffAt
    rw [mem_bregmanSublevel_iff, bregmanDivergence_def]
    have hd : fderiv ℝ ψ (Φ.symm x) (W_star - Φ.symm x) = fderiv ℝ ψ' x (Φ W_star - x) := by
      rw [hfderiv_ψ, ContinuousLinearMap.comp_apply, Φ.apply_symm_apply]
      change fderiv ℝ ψ' x (Φ (W_star - Φ.symm x)) = _; rw [map_sub, Φ.apply_symm_apply]
    have hx' : ψ (Φ.symm (Φ W_star)) - ψ (Φ.symm x) - fderiv ℝ ψ' x (Φ W_star - x) ≤ r₀ := hx
    rwa [Φ.symm_apply_apply W_star, ← hd] at hx'
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_hessian_bound_of_contDiffOn_nhds_general hν hψ'_sc hψ'_c1 hloc'
  have hgrad_eq : gradient ψ = fun Z ↦ Φ.symm (gradient ψ' (Φ Z)) := by
    refine funext fun Z ↦ ext_inner_right ℝ fun U ↦ ?_
    have hdual : ⟪gradient ψ Z, U⟫_ℝ = (fderiv ℝ ψ Z) U := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
      congr 2 <;> exact Module.ext (funext fun r ↦ funext fun A ↦ frobenius_smul_eq r A)
    rw [hdual, hfderiv_ψ Z, ContinuousLinearMap.comp_apply, ← inner_toEucCLE, Φ.apply_symm_apply,
      ← InnerProductSpace.toDual_symm_apply]; rfl
  refine ⟨C, hC_pos, fun W hW H ↦ ?_⟩
  have hmem' : Φ W ∈ {x | ψ' (Φ W_star) - ψ' x - fderiv ℝ ψ' x (Φ W_star - x) ≤ r₀} := by
    rw [mem_bregmanSublevel_iff, bregmanDivergence_def] at hW
    have hd : fderiv ℝ ψ W (W_star - W) = fderiv ℝ ψ' (Φ W) (Φ W_star - Φ W) := by
      rw [hfderiv_ψ, ContinuousLinearMap.comp_apply]; rfl
    change ψ (Φ.symm (Φ W_star)) - ψ (Φ.symm (Φ W)) - fderiv ℝ ψ' (Φ W) (Φ W_star - Φ W) ≤ r₀
    rwa [Φ.symm_apply_apply W_star, Φ.symm_apply_apply W, ← hd]
  have hgrad'_diff : DifferentiableAt ℝ (gradient ψ') (Φ W) :=
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d × Fin k))).symm.contDiff.contDiffAt).comp
      (Φ W) ((hloc' (Φ W) hmem').fderiv_right
        (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞)))).differentiableAt one_ne_zero
  have hfgrad : fderiv ℝ (gradient ψ) W =
      (Φ.symm.toContinuousLinearMap.comp (fderiv ℝ (gradient ψ') (Φ W))).comp
        Φ.toContinuousLinearMap := by
    rw [hgrad_eq]
    exact ((Φ.symm.hasFDerivAt.comp (Φ W) hgrad'_diff.hasFDerivAt).comp W Φ.hasFDerivAt).fderiv
  have hinner : ⟪H, fderiv ℝ (gradient ψ) W H⟫_ℝ =
      ⟪Φ H, fderiv ℝ (gradient ψ') (Φ W) (Φ H)⟫_ℝ := by
    rw [hfgrad, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← inner_toEucCLE]
    congr 1
  exact hinner.trans_le
    ((hC (Φ W) hmem' (Φ H)).trans_eq (by rw [show ‖Φ H‖ = ‖H‖ from norm_toEucLinear H]))

/-- For `2 ≤ p`, `schattenRegularizedPotential p ν` satisfies all of Assumptions 1–6 whenever
Assumptions 1–5 and minimality of `W_star` hold (Example 3). -/
theorem schattenRegularizedPotential_assumptions1To6_of_two_le {d k p : ℕ}
    {S : LinearConstraintSystem d k p} {ℓ : Fin p → ℝ → ℝ}
    {W₀ W_star : Matrix (Fin d) (Fin k) ℝ} {q ν μ η : ℝ}
    (hq : 2 ≤ q) (h15 : Assumptions1To5 S (schattenRegularizedPotential q ν) ℓ ν μ η)
    (hw : S.IsFeasible W_star ∧ ∀ W, S.IsFeasible W →
      bregmanDivergence (schattenRegularizedPotential q ν) W_star W₀ ≤
        bregmanDivergence (schattenRegularizedPotential q ν) W W₀) :
    ∃ C : ℝ, Assumptions1To6 S (schattenRegularizedPotential q ν) ℓ W₀ W_star ν μ η C := by
  have hc2 := schattenRegularizedPotential_contDiff_two_of_two_le (d := d) (k := k) (ν := ν) hq
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_hessian_bound_of_contDiffOn_nhds h15.nu_pos
    h15.psi_strongConvex (schattenRegularizedPotential_contDiff_one_of_one_lt (by linarith))
    (fun W _ ↦ hc2.contDiffAt)
  exact ⟨C, ⟨h15, hw, fun _ _ ↦ hc2.contDiffAt, hC_pos, hC_bound⟩⟩

private lemma not_contDiffAt_two_abs_rpow_zero {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ¬ ContDiffAt ℝ (2 : ℕ∞) (fun t : ℝ ↦ |t| ^ q) 0 := by
  intro h2
  have hderiv_diff : DifferentiableAt ℝ (deriv fun t : ℝ ↦ |t| ^ q) 0 :=
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp 0 (h2.fderiv_right
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞)))).differentiableAt one_ne_zero
  let L := deriv (deriv fun t : ℝ ↦ |t| ^ q) 0
  have hev_slope : (fun t : ℝ ↦ t⁻¹ • (deriv (fun x : ℝ ↦ |x| ^ q) (0 + t) -
      deriv (fun x : ℝ ↦ |x| ^ q) 0)) =ᶠ[𝓝[>] 0] fun t ↦ q * t ^ (q - 2) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [deriv_abs_rpow_of_one_lt hq1, zero_add, smul_eq_mul, ht, ↓reduceIte, lt_irrefl,
      sub_zero]
    rw [show t⁻¹ * (q * t ^ (q - 1)) = q * (t⁻¹ * t ^ (q - 1)) by ring,
      rpow_self_div ht]; ring_nf
  have htend' : Tendsto (fun t : ℝ ↦ q * t ^ (q - 2)) (𝓝[>] 0) (𝓝 L) :=
    (hderiv_diff.hasDerivAt.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr' hev_slope
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, L + 1 < q * t ^ (q - 2) := by
    have h2q : 0 < 2 - q := sub_pos.mpr hq2
    have hq0 : 0 < q := zero_lt_one.trans hq1
    let B : ℝ := max 1 ((|L| + 2) / q)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ : ℝ := B ^ (-(1 / (2 - q)))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hB_pos _
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht0, htδ⟩
    have hδ_pow : δ ^ (2 - q) = B⁻¹ := by
      rw [← Real.rpow_mul hB_pos.le, neg_mul, one_div_mul_cancel h2q.ne', Real.rpow_neg_one]
    have hinv_gt : B < t ^ (q - 2) := by
      rw [show t ^ (q - 2) = (t ^ (2 - q))⁻¹ from by rw [← Real.rpow_neg ht0.le]; ring_nf,
        ← inv_inv B, ← hδ_pow]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos ht0 _) (Real.rpow_lt_rpow ht0.le htδ h2q)
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hinv_gt) hq0
    rw [mul_div_cancel₀ _ hq0.ne'] at hmul; linarith [le_abs_self L]
  have hlt_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, q * t ^ (q - 2) < L + 1 :=
    htend'.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨t, ht1, ht2⟩ := (hgt.and hlt_ev).exists; linarith

private lemma contDiffAt_two_sum_abs_rpow_iff {m : ℕ} {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    (y₀ : Fin m → ℝ) :
    ContDiffAt ℝ (2 : ℕ∞) (fun y : Fin m → ℝ ↦ ∑ j : Fin m, |y j| ^ q) y₀ ↔
      ∀ j : Fin m, y₀ j ≠ 0 := by
  constructor
  · intro hdiff j₀ hy₀
    apply not_contDiffAt_two_abs_rpow_zero hq1 hq2
    let emb : ℝ →L[ℝ] (Fin m → ℝ) :=
      ({ toFun := fun t ↦ Function.update 0 j₀ t
         map_add' := fun a b ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj]
         map_smul' := fun r a ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj] } :
        ℝ →ₗ[ℝ] (Fin m → ℝ)).toContinuousLinearMap
    have haff : (fun t : ℝ ↦ (∑ j : Fin m, |(y₀ + emb t) j| ^ q) -
        ∑ j ∈ Finset.univ.erase j₀, |y₀ j| ^ q) = fun t : ℝ ↦ |t| ^ q := by
      ext t; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        Finset.sum_congr rfl fun j hj ↦ show |(y₀ + emb t) j| ^ q = |y₀ j| ^ q from by
          simp [emb, (Finset.mem_erase.mp hj).1]]
      simp [emb, hy₀]
    rw [← haff]
    rw [show y₀ = y₀ + emb 0 from by ext j; by_cases hj : j = j₀ <;> simp [emb, hj]] at hdiff
    exact (hdiff.comp (0 : ℝ) (contDiffAt_const.add emb.contDiff.contDiffAt)).sub contDiffAt_const
  · intro hne
    refine ContDiffAt.sum fun j _ ↦ ?_
    have hj_diff : ContDiffAt ℝ (2 : ℕ∞) (fun y : Fin m → ℝ ↦ y j) y₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff.contDiffAt
    by_cases hy : 0 < y₀ j
    · exact (hj_diff.rpow_const_of_ne (p := q) hy.ne').congr_of_eventuallyEq
        ((((continuous_apply j).tendsto y₀).eventually (Ioi_mem_nhds hy)).mono fun _ h ↦
          congr_arg (· ^ q) (abs_of_pos h))
    · have hy_neg : y₀ j < 0 := lt_of_le_of_ne (not_lt.mp hy) (hne j)
      exact (hj_diff.neg.rpow_const_of_ne (p := q) <|
        neg_ne_zero.mpr hy_neg.ne).congr_of_eventuallyEq
        ((((continuous_apply j).tendsto y₀).eventually (Iio_mem_nhds hy_neg)).mono fun _ h ↦
          congr_arg (· ^ q) (abs_of_neg h))

/-- For `1 < p < 2` and `0 < min d k`, `schattenRegularizedPotential p ν` is `C²` at `W` if and
only if `W` is nonsingular (`σ_{min(d, k)}(W) > 0`) (Example 4). -/
theorem schattenRegularizedPotential_contDiffAt_two_iff_of_lt_two {d k : ℕ} (hdk : 0 < min d k)
    {p ν : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (W : Matrix (Fin d) (Fin k) ℝ) :
    ContDiffAt ℝ (2 : ℕ∞) (schattenRegularizedPotential (d := d) (k := k) p ν) W ↔
      0 < W.toEuclideanLin.singularValues (min d k - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hquad := (contDiff_const_mul_frobenius_norm_sq (d := d) (k := k) ν
    (r := (2 : ℕ∞))).contDiffAt (x := W)
  have hadd_iff : ContDiffAt ℝ (2 : ℕ∞) (schattenRegularizedPotential (d := d) (k := k) p ν) W ↔
      ContDiffAt ℝ (2 : ℕ∞) (fun X : Matrix (Fin d) (Fin k) ℝ ↦ Matrix.schattenNorm p X ^ p) W :=
    ⟨fun h ↦ by simpa [schattenRegularizedPotential] using h.sub hquad, fun h ↦ h.add hquad⟩
  have hr_sym (m : ℕ) (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ) :
      (∑ j : Fin m, |(ε j : ℝ) * y (σ j)| ^ p) = ∑ j : Fin m, |y j| ^ p :=
    (Finset.sum_congr rfl fun j _ ↦ by rcases Int.units_eq_one_or (ε j) with h | h <;>
      simp [h]).trans (Equiv.sum_comp σ fun j ↦ |y j| ^ p)
  have hlast_iff (m : ℕ) (hm : 0 < m) (y : Fin m → ℝ) (hy_nn : ∀ j, 0 ≤ y j)
      (hy_anti : Antitone y) :
      (∀ j : Fin m, y j ≠ 0) ↔ 0 < y ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
    ⟨fun hall ↦ lt_of_le_of_ne (hy_nn _) (Ne.symm (hall _)), fun hlast j ↦
      (lt_of_lt_of_le hlast (hy_anti (Fin.le_def.mpr (by simp; omega)))).ne'⟩
  let Φ := frobeniusToElementwiseCLE d k
  have hcle_iff :
      ContDiffAt ℝ (2 : ℕ∞) (fun X : Matrix (Fin d) (Fin k) ℝ ↦ Matrix.schattenNorm p X ^ p) W ↔
      ContDiffAt ℝ (2 : ℕ∞)
        (fun X : SupMat d k ↦ Matrix.schattenNorm p (ofSup X) ^ p) (toSup W) :=
    ⟨fun h ↦ (h.comp (Φ W) Φ.symm.contDiff.contDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl), fun h ↦ h.comp W Φ.contDiff.contDiffAt⟩
  have hsv {a b : ℕ} (hab : b ≤ a) (hb : 0 < b) (M : Matrix (Fin a) (Fin b) ℝ) :
      ContDiffAt ℝ (2 : ℕ∞) (fun y : Fin b → ℝ ↦ ∑ j : Fin b, |y j| ^ p)
        (PaperLib.Matrix.singularValueVec M) ↔ 0 < M.toEuclideanLin.singularValues (b - 1) := by
    rw [contDiffAt_two_sum_abs_rpow_iff hp1 hp2, hlast_iff b hb _
        (PaperLib.Matrix.singularValueVec_nonneg M) (PaperLib.Matrix.antitone_singularValueVec M),
      ← singularValues_eq_singularValueVec hab M ⟨b - 1, Nat.sub_lt hb zero_lt_one⟩]
  rw [hadd_iff, hcle_iff, contDiffAt_schattenNorm_rpow_sup_iff hdk hp0 hr_sym (toSup W)]
  dsimp only [toSup, ofSup]
  split_ifs with hkd
  · rw [min_eq_right hkd]; exact hsv hkd (by omega) W
  · have hdk' : d ≤ k := Nat.le_of_not_ge hkd
    rw [min_eq_left hdk', ← show Wᵀ.toEuclideanLin.singularValues =
        W.toEuclideanLin.singularValues from by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]]
    exact hsv hdk' (by omega) Wᵀ

/-- For `1 < p < 2` and `0 < ν`, `schattenRegularizedPotential p ν` satisfies Assumptions 1–5
(Example 4, Part 1). -/
theorem schattenRegularizedPotential_assumptions1To5_of_lt_two {d k p : ℕ}
    {S : LinearConstraintSystem d k p} {ℓ : Fin p → ℝ → ℝ}
    {q ν μ η : ℝ} (hq1 : 1 < q) (_hq2 : q < 2) (hν : 0 < ν)
    (hloss : LossAssumptions ℓ μ)
    (hfeas : ∃ W : Matrix (Fin d) (Fin k) ℝ, S.IsFeasible W) (hη : 0 < η)
    (hstep : ∀ {B : ℕ}, 0 < B → ∀ batch : Fin B → Fin p,
      ConvexOn ℝ Set.univ (fun W ↦ schattenRegularizedPotential q ν W - η * batchLoss S ℓ batch W))
    (hp : 0 < p) (hσ : 0 < S.matrixRep.toEuclideanLin.singularValues (p - 1)) :
    Assumptions1To5 S (schattenRegularizedPotential q ν) ℓ ν μ η where
  nu_pos := hν; psi_differentiable := schattenRegularizedPotential_differentiable_of_one_lt hq1
  psi_strongConvex := schattenRegularizedPotential_strongConvexOn hq1.le hν; loss := hloss
  feasible := hfeas; eta_pos := hη; step_convex := hstep; p_pos := hp; sigma_p_pos := hσ

private lemma finrank_range_toEuclideanLin_eq_rank_prod {m k d : ℕ}
    (M : Matrix (Fin m) (Fin k × Fin d) ℝ) :
    Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = M.rank := by
  rw [show M.toEuclideanLin = ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
      M.toLin') ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin k × Fin d → ℝ)).toLinearMap from by ext x; rfl,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearMap.range_comp,
    LinearEquiv.finrank_map_eq]; rfl

/-- For `1 < p < 2` under Assumptions 1–5 (with Bregman projection `W_star`),
`schattenRegularizedPotential p ν` satisfies Assumption 6 on `ℬ` (so all of Assumptions 1–6 hold
for some `C > 0`) if and only if `ℬ` contains no singular matrices
(`σ_{min(d, k)}(W) > 0` for all `W ∈ ℬ`) (Example 4, Part 2). -/
theorem schattenRegularizedPotential_assumptions1To6_iff_of_lt_two {d k p : ℕ}
    {S : LinearConstraintSystem d k p} {ℓ : Fin p → ℝ → ℝ}
    {W₀ W_star : Matrix (Fin d) (Fin k) ℝ} {q ν μ η : ℝ}
    (hq1 : 1 < q) (hq2 : q < 2)
    (h15 : Assumptions1To5 S (schattenRegularizedPotential q ν) ℓ ν μ η)
    (hw : S.IsFeasible W_star ∧ ∀ W, S.IsFeasible W →
      bregmanDivergence (schattenRegularizedPotential q ν) W_star W₀ ≤
        bregmanDivergence (schattenRegularizedPotential q ν) W W₀) :
    (∃ C : ℝ, Assumptions1To6 S (schattenRegularizedPotential q ν) ℓ W₀ W_star ν μ η C) ↔
      ∀ W ∈ bregmanSublevel (schattenRegularizedPotential q ν) W_star W₀,
        0 < W.toEuclideanLin.singularValues (min d k - 1) := by
  have hdk : 0 < min d k := by
    have hpos := h15.sigma_p_pos
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      finrank_range_toEuclideanLin_eq_rank_prod] at hpos
    have hle := S.matrixRep.rank_le_card_width
    simp only [Fintype.card_prod, Fintype.card_fin] at hle
    have hkd_pos : 0 < k * d := by have := h15.p_pos; omega
    exact lt_min (Nat.pos_of_mul_pos_left hkd_pos) (Nat.pos_of_mul_pos_right hkd_pos)
  refine ⟨fun ⟨_, h16⟩ W hW ↦
    (schattenRegularizedPotential_contDiffAt_two_iff_of_lt_two hdk hq1 hq2 W).mp
      (h16.psi_contDiffAt W hW),
    fun hnonsing ↦ ?_⟩
  have hc2 : ∀ W ∈ bregmanSublevel (schattenRegularizedPotential q ν) W_star W₀,
      ContDiffAt ℝ (2 : ℕ∞) (schattenRegularizedPotential (d := d) (k := k) q ν) W := fun W hW ↦
    (schattenRegularizedPotential_contDiffAt_two_iff_of_lt_two hdk hq1 hq2 W).mpr (hnonsing W hW)
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_hessian_bound_of_contDiffOn_nhds h15.nu_pos
    h15.psi_strongConvex (schattenRegularizedPotential_contDiff_one_of_one_lt hq1) hc2
  exact ⟨C, ⟨h15, hw, hc2, hC_pos, hC_bound⟩⟩

end Papers.arxiv_2602_18997
