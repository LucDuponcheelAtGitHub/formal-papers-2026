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

public import Papers.arxiv_2609_06275.RiccatiStability
public import Papers.arxiv_2609_06275.WordSpectralBounds

import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Main Characterization of Riccati Stability and Frequency-Domain Bounds

Formalizes Section 3 (`Riccati_final.tex`, lines 214–315) of Jeffrey Humpherys,
*Riccati Stability Without Auxiliary Matrices* (`arXiv:2609.06275v2`):
1. Resolvent compact set `resolventCompactSet` & `riccatiCovRadius` (`\eqref{eq:rhoR}`).
2. Real symmetrization & Theorem 3.1.
3. Finite obstruction certificate (Corollary 3.2).
4. Spectral-radius / small-gain bounds (`\label{prop:bounds}`, Remark 3.4). Source
discrepancies: none.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2609_06275

/-! ### 1. Resolvent Compact Set and Covariance Radius -/

section ResolventCompactSetAndRadius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Resolvent set `Σ_{A,B} = {G_{A,B}(ω) : ω ∈ ℝ} ∪ {0}` (`Riccati_final.tex`:218). -/
def resolventCompactSet (A B : Matrix n n ℝ) : Set (Matrix n n ℂ) :=
  Set.range (resolventFamily A B) ∪ {0}

/-- Definitional expansion of `resolventCompactSet`. -/
theorem resolventCompactSet_def (A B : Matrix n n ℝ) :
    resolventCompactSet A B = Set.range (resolventFamily A B) ∪ {0} := by rfl

/-- Membership characterization for `resolventCompactSet`. -/
@[simp, grind =]
theorem mem_resolventCompactSet_iff (A B : Matrix n n ℝ) (X : Matrix n n ℂ) :
    X ∈ resolventCompactSet A B ↔ (∃ ω : ℝ, resolventFamily A B ω = X) ∨ X = 0 := by
  simp [resolventCompactSet_def, or_comm]

/-- Zero belongs to `resolventCompactSet A B`. -/
theorem zero_mem_resolventCompactSet (A B : Matrix n n ℝ) :
    (0 : Matrix n n ℂ) ∈ resolventCompactSet A B := by simp

/-- Every value `G_{A,B}(ω)` belongs to `resolventCompactSet A B`. -/
theorem resolventFamily_mem_resolventCompactSet (A B : Matrix n n ℝ) (ω : ℝ) :
    resolventFamily A B ω ∈ resolventCompactSet A B :=
  (mem_resolventCompactSet_iff A B _).mpr (Or.inl ⟨ω, rfl⟩)

/-- When `B = 0`, `resolventCompactSet A 0 = {0}`. -/
@[simp, grind =]
theorem resolventCompactSet_zero_right (A : Matrix n n ℝ) :
    resolventCompactSet A 0 = {0} := by ext X; simp [eq_comm]

/-- Right-scaling equivariance `Σ_{A, c B} = c • Σ_{A,B}`. -/
theorem resolventCompactSet_smul_right (A B : Matrix n n ℝ) (c : ℝ) :
    resolventCompactSet A (c • B) = c • resolventCompactSet A B := by
  ext X; simp only [mem_resolventCompactSet_iff, Set.mem_smul_set, resolventFamily_smul_right]
  exact ⟨by rintro (⟨ω, rfl⟩ | rfl) <;>
      [exact ⟨_, Or.inl ⟨_, rfl⟩, Complex.coe_smul c _⟩; exact ⟨0, Or.inr rfl, smul_zero c⟩],
    by rintro ⟨Y, ⟨ω, rfl⟩ | rfl, rfl⟩ <;>
      [exact Or.inl ⟨ω, (Complex.coe_smul c _).symm⟩; exact Or.inr (smul_zero c)]⟩

/-- Joint-scaling invariance `Σ_{α A, α B} = Σ_{A,B}` for `α ≠ 0`. -/
theorem resolventCompactSet_joint_smul (A B : Matrix n n ℝ) {α : ℝ} (hα : α ≠ 0) :
    resolventCompactSet (α • A) (α • B) = resolventCompactSet A B := by
  ext X; simp only [mem_resolventCompactSet_iff]
  refine or_congr_left ⟨fun ⟨ω, hω⟩ ↦ ⟨ω / α, hω ▸ by
    simpa [mul_div_cancel₀ ω hα] using (resolventFamily_joint_smul A B hα (ω / α)).symm⟩,
    fun ⟨ω, hω⟩ ↦ ⟨α * ω, hω ▸ resolventFamily_joint_smul A B hα ω⟩⟩

/-- Similarity equivariance of `resolventCompactSet` under `Matrix.GeneralLinearGroup n ℝ`. -/
theorem resolventCompactSet_conj_units (A B : Matrix n n ℝ)
    (U : Matrix.GeneralLinearGroup n ℝ) :
    resolventCompactSet ((U : Matrix n n ℝ) * A * (U⁻¹ : Matrix n n ℝ))
        ((U : Matrix n n ℝ) * B * (U⁻¹ : Matrix n n ℝ)) =
      (fun X : Matrix n n ℂ ↦ ((U : Matrix n n ℝ).map Complex.ofReal) * X *
        ((U⁻¹ : Matrix n n ℝ).map Complex.ofReal)) '' resolventCompactSet A B := by
  ext X; simp only [mem_resolventCompactSet_iff, Set.mem_image, resolventFamily_conj_units]
  exact ⟨by rintro (⟨ω, rfl⟩ | rfl) <;>
      [exact ⟨_, Or.inl ⟨_, rfl⟩, rfl⟩; exact ⟨0, Or.inr rfl, by simp⟩],
    by rintro ⟨Y, ⟨ω, rfl⟩ | rfl, rfl⟩ <;> [exact Or.inl ⟨ω, rfl⟩; exact Or.inr (by simp)]⟩

/-- Compactness of `Σ_{A,B}` for Hurwitz `A` via extension to `OnePoint ℝ`. -/
theorem isCompact_resolventCompactSet_of_isHurwitzStable {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) : IsCompact (resolventCompactSet A B) := by
  let f : OnePoint ℝ → Matrix n n ℂ := fun p ↦ p.elim 0 (resolventFamily A B)
  have hf : Continuous f := by
    rw [OnePoint.continuous_iff]
    exact ⟨by simpa [f, Filter.coclosedCompact_eq_cocompact] using
        tendsto_resolventFamily_zero_cocompact hA,
      continuous_resolventFamily_of_isHurwitzStable hA⟩
  rw [show resolventCompactSet A B = Set.range f by
    ext X; simp only [Set.mem_range, mem_resolventCompactSet_iff]
    exact ⟨by rintro (⟨ω, rfl⟩ | rfl); exacts [⟨(ω : OnePoint ℝ), rfl⟩, ⟨OnePoint.infty, rfl⟩],
      fun ⟨p, hp⟩ ↦ by cases p with
        | infty => exact Or.inr hp.symm | coe ω => exact Or.inl ⟨ω, hp⟩⟩]
  exact isCompact_range hf

/-- The Riccati covariance radius `ρ_R(A,B) = ρ_cov(Σ_{A,B})` (`\eqref{eq:rhoR}`). -/
def riccatiCovRadius (A B : Matrix n n ℝ) : ℝ := covRadius (resolventCompactSet A B)

/-- Definitional expansion of `riccatiCovRadius`. -/
theorem riccatiCovRadius_def (A B : Matrix n n ℝ) :
    riccatiCovRadius A B = covRadius (resolventCompactSet A B) := by rfl

/-- `riccatiCovRadius A B` is always nonnegative. -/
theorem riccatiCovRadius_nonneg (A B : Matrix n n ℝ) : 0 ≤ riccatiCovRadius A B :=
  covRadius_nonneg _

/-- On an empty index type, `riccatiCovRadius A B = 0`. -/
@[simp, grind =]
theorem riccatiCovRadius_eq_zero_of_isEmpty [IsEmpty n] (A B : Matrix n n ℝ) :
    riccatiCovRadius A B = 0 := by simp [riccatiCovRadius_def]

/-- When `B = 0`, `riccatiCovRadius A 0 = 0`. -/
@[simp, grind =]
theorem riccatiCovRadius_zero_right (A : Matrix n n ℝ) :
    riccatiCovRadius A 0 = 0 := by simp [riccatiCovRadius_def]

/-- Right-scaling homogeneity `ρ_R(A, c B) = |c| ρ_R(A, B)`. -/
theorem riccatiCovRadius_smul_right (A B : Matrix n n ℝ) (c : ℝ) :
    riccatiCovRadius A (c • B) = |c| * riccatiCovRadius A B := by
  simp only [riccatiCovRadius_def, resolventCompactSet_smul_right, covRadius_real_smul]

/-- Joint scaling invariance `ρ_R(α A, α B) = ρ_R(A, B)` for `α > 0`. -/
theorem riccatiCovRadius_joint_smul (A B : Matrix n n ℝ) {α : ℝ} (hα : 0 < α) :
    riccatiCovRadius (α • A) (α • B) = riccatiCovRadius A B := by
  rw [riccatiCovRadius_def, resolventCompactSet_joint_smul A B hα.ne', riccatiCovRadius_def]

/-- Similarity invariance `ρ_R(U A U⁻¹, U B U⁻¹) = ρ_R(A, B)` under `GL n ℝ`. -/
theorem riccatiCovRadius_conj_units (A B : Matrix n n ℝ)
    (U : Matrix.GeneralLinearGroup n ℝ) :
    riccatiCovRadius ((U : Matrix n n ℝ) * A * (U⁻¹ : Matrix n n ℝ))
        ((U : Matrix n n ℝ) * B * (U⁻¹ : Matrix n n ℝ)) =
      riccatiCovRadius A B := by
  have hmul : ∀ X Y : Matrix n n ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
    fun X Y ↦ by ext i j; simp [Matrix.mul_apply]
  have h1 : (1 : Matrix n n ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  let Uc : (Matrix n n ℂ)ˣ :=
    { val := (U : Matrix n n ℝ).map Complex.ofReal, inv := (U⁻¹ : Matrix n n ℝ).map Complex.ofReal
      val_inv := by rw [← hmul, show (U : Matrix n n ℝ) * (U⁻¹ : Matrix n n ℝ) = 1 from by
        exact_mod_cast Units.mul_inv U, h1]
      inv_val := by rw [← hmul, show (U⁻¹ : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 from by
        exact_mod_cast Units.inv_mul U, h1] }
  rw [riccatiCovRadius_def, resolventCompactSet_conj_units]
  exact covRadius_image_conj_units Uc (resolventCompactSet A B)

/-- Boundedness of `ω ↦ ‖H^{1/2} G_{A,B}(ω) H^{-1/2}‖₂` over `ω ∈ ℝ` for Hurwitz `A`. -/
theorem bddAbove_ellipsoidalNorm_resolventRange {A B : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (H : Matrix n n ℂ) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖CFC.sqrt H * resolventFamily A B ω * (CFC.sqrt H)⁻¹‖) :=
  (bddAbove_ellipsoidalNorm_image
    (isCompact_resolventCompactSet_of_isHurwitzStable (B := B) hA) H).mono
    (by rintro _ ⟨ω, rfl⟩; exact ⟨_, resolventFamily_mem_resolventCompactSet A B ω, rfl⟩)

private lemma sSup_ellipsoidalNorm_resolventCompactSet_eq_range {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (H : Matrix n n ℂ) :
    sSup ((fun X ↦ ‖CFC.sqrt H * X * (CFC.sqrt H)⁻¹‖) '' resolventCompactSet A B) =
      sSup (Set.range fun ω : ℝ ↦ ‖CFC.sqrt H * resolventFamily A B ω * (CFC.sqrt H)⁻¹‖) := by
  have hbddR := bddAbove_ellipsoidalNorm_resolventRange (B := B) hA H
  refine le_antisymm (csSup_le ⟨0, 0, zero_mem_resolventCompactSet A B, by simp⟩ ?_)
    (csSup_le (Set.range_nonempty _) fun _ ⟨ω, hω⟩ ↦ hω ▸ le_csSup
      (bddAbove_ellipsoidalNorm_image (isCompact_resolventCompactSet_of_isHurwitzStable hA) H)
      ⟨_, resolventFamily_mem_resolventCompactSet A B ω, rfl⟩)
  rintro _ ⟨X, hX, rfl⟩
  rcases (mem_resolventCompactSet_iff A B X).mp hX with ⟨ω, rfl⟩ | rfl
  · exact le_csSup hbddR ⟨ω, rfl⟩
  · simpa using (norm_nonneg _).trans (le_csSup hbddR ⟨0, rfl⟩)

/-- Variational ellipsoidal-norm representation of `ρ_R(A,B)` over `ℝ` for Hurwitz `A`. -/
theorem riccatiCovRadius_eq_sInf_sSup_ellipsoidalNorm_range {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    riccatiCovRadius A B = sInf ((fun H : Matrix n n ℂ ↦ sSup (Set.range fun ω : ℝ ↦
      ‖CFC.sqrt H * resolventFamily A B ω * (CFC.sqrt H)⁻¹‖)) '' {H | H.PosDef}) := by
  rw [riccatiCovRadius_def, covRadius_eq_sInf_sSup_ellipsoidalNorm
    (isCompact_resolventCompactSet_of_isHurwitzStable hA) (zero_mem_resolventCompactSet A B)]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq,
    sSup_ellipsoidalNorm_resolventCompactSet_eq_range hA]

end ResolventCompactSetAndRadius

/-! ### 2. Real Symmetrization and Main Characterization (Theorem 3.1) -/

section RealSymmetrizationAndMainTheorem

private lemma isHermitian_map_star {n : Type*} {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    (M.map star).IsHermitian := by
  ext i j; simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.eq j) i).symm

private lemma star_dotProduct_map_star_mulVec {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((M.map star) *ᵥ v) = star (star (star ∘ v) ⬝ᵥ (M *ᵥ (star ∘ v))) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.map_apply, Function.comp_apply,
    star_star, star_sum, star_mul', Finset.mul_sum]

private lemma posSemidef_map_star_iff {n : Type*} [Finite n] (M : Matrix n n ℂ) :
    (M.map star).PosSemidef ↔ M.PosSemidef := by
  let _ := Fintype.ofFinite n
  suffices h : ∀ N : Matrix n n ℂ, N.PosSemidef → (N.map star).PosSemidef from
    ⟨fun hs ↦ by rw [show M = (M.map star).map star by ext i j; simp]; exact h _ hs, h M⟩
  refine fun N hN ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_map_star hN.isHermitian) fun v ↦ ?_
  have hnn := RCLike.nonneg_iff.mp (hN.dotProduct_mulVec_nonneg (star ∘ v))
  rw [RCLike.re_to_complex, RCLike.im_to_complex] at hnn
  rw [star_dotProduct_map_star_mulVec, RCLike.nonneg_iff, RCLike.re_to_complex,
    RCLike.im_to_complex, Complex.star_def, Complex.conj_re, Complex.conj_im]
  exact ⟨hnn.1, neg_eq_zero.mpr hnn.2⟩

private lemma posDef_map_star_of_posDef {n : Type*} [Finite n] {H : Matrix n n ℂ}
    (hH : H.PosDef) : (H.map star).PosDef := by
  let _ := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_map_star hH.isHermitian) fun v hv ↦ ?_
  have hv' : star ∘ v ≠ 0 :=
    fun h0 ↦ hv (funext fun i ↦ by simpa using congrArg star (congrFun h0 i))
  have hpos := RCLike.pos_iff.mp (hH.dotProduct_mulVec_pos hv')
  rw [RCLike.re_to_complex, RCLike.im_to_complex] at hpos
  rw [star_dotProduct_map_star_mulVec, RCLike.pos_iff, RCLike.re_to_complex,
    RCLike.im_to_complex, Complex.star_def, Complex.conj_re, Complex.conj_im]
  exact ⟨hpos.1, neg_eq_zero.mpr hpos.2⟩

private lemma map_star_cfcSqrt_of_posDef {n : Type*} [Fintype n] {H : Matrix n n ℂ}
    (hH : H.PosDef) :
    let _ : DecidableEq n := Classical.decEq n
    (CFC.sqrt H).map star = CFC.sqrt (H.map star) := by
  classical
  dsimp only; set S := CFC.sqrt H
  have hSm_psd : (S.map star).PosSemidef :=
    (posSemidef_map_star_iff S).mpr (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg H))
  have hsq : (S.map star) ^ 2 = H.map star := by
    rw [sq]; ext i j; simpa [S, Matrix.mul_apply, star_sum, star_mul'] using
      congrArg (fun M : Matrix n n ℂ ↦ star (M i j))
        (CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg)
  rw [← hsq, CFC.sqrt_sq (S.map star) hSm_psd.nonneg]

private lemma l2_opNorm_map_star {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    ‖M.map star‖ = ‖M‖ := by
  have hiff : ∀ {γ : ℝ}, 0 ≤ γ → (‖M.map star‖ ≤ γ ↔ ‖M‖ ≤ γ) := fun {γ} hγ ↦ by
    rw [l2_opNorm_le_iff_posSemidef _ hγ, l2_opNorm_le_iff_posSemidef _ hγ,
      show (γ ^ 2 : ℝ) • (1 : Matrix n n ℂ) - (M.map star)ᴴ * (M.map star) =
        ((γ ^ 2 : ℝ) • (1 : Matrix n n ℂ) - Mᴴ * M).map star from by
          ext i j; by_cases hij : i = j <;> simp [hij, Matrix.mul_apply, Complex.real_smul],
      posSemidef_map_star_iff]
  exact le_antisymm ((hiff (norm_nonneg M)).mpr le_rfl) ((hiff (norm_nonneg _)).mp le_rfl)

private lemma posDef_re_of_posDef {n : Type*} [Finite n] {H : Matrix n n ℂ} (hH : H.PosDef) :
    (H.map Complex.re).PosDef := by
  let _ := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    ext i j; simpa [Matrix.conjTranspose_apply] using
      (congrArg Complex.re (congrFun (congrFun hH.isHermitian.eq j) i)).symm) fun x hx ↦ ?_
  have hv : (fun i ↦ (x i : ℂ)) ≠ 0 :=
    fun hv0 ↦ hx (funext fun i ↦ by simpa using congrArg Complex.re (congrFun hv0 i))
  have hre : x ⬝ᵥ ((H.map Complex.re) *ᵥ x) =
      (star (fun i ↦ (x i : ℂ)) ⬝ᵥ (H *ᵥ fun i ↦ (x i : ℂ))).re := by
    simp [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum]
  rw [star_trivial, hre]; simpa using (RCLike.pos_iff.mp (hH.dotProduct_mulVec_pos hv)).1

private lemma map_ofReal_re_eq_half_add_map_star {n : Type*} (H : Matrix n n ℂ) :
    (H.map Complex.re).map Complex.ofReal = (1 / 2 : ℝ) • (H + H.map star) := by
  ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,
    Complex.star_def, Complex.add_conj]; push_cast; ring

private lemma posDef_map_ofReal_of_posDef {n : Type*} [Finite n] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) : (Q.map Complex.ofReal).PosDef := by
  let _ := Fintype.ofFinite n
  have hsymm : (Q.map Complex.ofReal).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, hQ.isHermitian.isSymm.apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  let x : n → ℝ := fun i ↦ (v i).re; let y : n → ℝ := fun i ↦ (v i).im
  have hre : (star v ⬝ᵥ ((Q.map Complex.ofReal) *ᵥ v)).re = x ⬝ᵥ (Q *ᵥ x) + y ⬝ᵥ (Q *ᵥ y) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
      Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul, sub_neg_eq_add,
      ← Finset.sum_add_distrib, Complex.im_ofReal_mul, x, y]
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hall; exact hv (funext fun i ↦ Complex.ext (congrFun hall.1 i) (congrFun hall.2 i))
  refine RCLike.pos_iff.mpr ⟨?_, by simpa using hsymm.im_star_dotProduct_mulVec_self v⟩
  rw [RCLike.re_to_complex, hre]
  rcases hxy with hx | hy
  exacts [add_pos_of_pos_of_nonneg (by simpa using hQ.dotProduct_mulVec_pos hx)
      (by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg y),
    add_pos_of_nonneg_of_pos (by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg x)
      (by simpa using hQ.dotProduct_mulVec_pos hy)]

private lemma real_symmetrize_ellipsoidalNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) {H : Matrix n n ℂ} (hH : H.PosDef) {γ : ℝ} (hγ : 0 ≤ γ)
    (hbound : ∀ ω : ℝ, ‖CFC.sqrt H * resolventFamily A B ω * (CFC.sqrt H)⁻¹‖ ≤ γ) :
    (H.map Complex.re).PosDef ∧
      ∀ ω : ℝ, ‖CFC.sqrt ((H.map Complex.re).map Complex.ofReal) * resolventFamily A B ω *
        (CFC.sqrt ((H.map Complex.re).map Complex.ofReal))⁻¹‖ ≤ γ := by
  have hQ : (H.map Complex.re).PosDef := posDef_re_of_posDef hH
  refine ⟨hQ, fun ω ↦ ?_⟩
  set G := resolventFamily A B ω
  have hinv : ((CFC.sqrt H).map star)⁻¹ = ((CFC.sqrt H)⁻¹).map star := Matrix.inv_eq_left_inv (by
    have hmul := Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H))
    ext i j; by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij, star_sum, star_mul'] using
        congrArg (fun M : Matrix n n ℂ ↦ star (M i j)) hmul)
  have hconj_bound : ‖CFC.sqrt (H.map star) * G * (CFC.sqrt (H.map star))⁻¹‖ ≤ γ := by
    rw [← map_star_cfcSqrt_of_posDef hH, hinv, show G = (resolventFamily A B (-ω)).map star by
        simpa [G] using resolventFamily_neg_freq A B (-ω),
      show (CFC.sqrt H).map star * (resolventFamily A B (-ω)).map star *
          ((CFC.sqrt H)⁻¹).map star =
        (CFC.sqrt H * resolventFamily A B (-ω) * (CFC.sqrt H)⁻¹).map star from by
          ext i j; simp [Matrix.mul_apply], l2_opNorm_map_star]
    exact hbound (-ω)
  have h1 := (norm_ellipsoidalConj_le_iff_of_posDef hH G hγ).mp
    (by simpa [ellipsoidalConj_def] using hbound ω)
  have h2 := (norm_ellipsoidalConj_le_iff_of_posDef (posDef_map_star_of_posDef hH) G hγ).mp
    (by simpa [ellipsoidalConj_def] using hconj_bound)
  have heq : (γ ^ 2 : ℝ) • ((H.map Complex.re).map Complex.ofReal) -
      Gᴴ * ((H.map Complex.re).map Complex.ofReal) * G = (1 / 2 : ℝ) •
      (((γ ^ 2 : ℝ) • H - Gᴴ * H * G) + ((γ ^ 2 : ℝ) • H.map star - Gᴴ * H.map star * G)) := by
    rw [map_ofReal_re_eq_half_add_map_star, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, smul_comm (γ ^ 2 : ℝ) (1 / 2 : ℝ), ← smul_sub (1 / 2 : ℝ)]
    congr 1; rw [smul_add (γ ^ 2 : ℝ)]; abel
  rw [← ellipsoidalConj_def,
    norm_ellipsoidalConj_le_iff_of_posDef (posDef_map_ofReal_of_posDef hQ) _ hγ, heq]
  exact (h1.add h2).smul (by norm_num)

private lemma bddBelow_sSup_ellipsoidalNorm_range {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    BddBelow ((fun H : Matrix n n ℂ ↦ sSup (Set.range fun ω : ℝ ↦
      ‖CFC.sqrt H * resolventFamily A B ω * (CFC.sqrt H)⁻¹‖)) ''
      {H : Matrix n n ℂ | H.PosDef}) :=
  ⟨0, fun _ ⟨H, _, hr⟩ ↦ hr ▸ le_csSup_of_le
    (bddAbove_ellipsoidalNorm_resolventRange hA H) ⟨0, rfl⟩ (norm_nonneg _)⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 3.1 (`\label{thm:main}`, lines 227–250)**: a real pair `(A, B)`
is Riccati-stable iff `A` is Hurwitz stable and `riccatiCovRadius A B < 1`. -/
theorem isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one (A B : Matrix n n ℝ) :
    IsRiccatiStable A B ↔ A.IsHurwitzStable ∧ riccatiCovRadius A B < 1 := by
  refine ⟨fun hRic ↦ ?_, fun ⟨hA, hρ⟩ ↦ ?_⟩
  · obtain ⟨hA, Q, hQ, hsup⟩ :=
      (isRiccatiStable_iff_isHurwitzStable_and_exists_real_posDef_sSup_lt A B).mp hRic
    rw [riccatiCovRadius_eq_sInf_sSup_ellipsoidalNorm_range hA]
    exact ⟨hA, (csInf_le (bddBelow_sSup_ellipsoidalNorm_range hA)
      ⟨Q.map Complex.ofReal, posDef_map_ofReal_of_posDef hQ, rfl⟩).trans_lt hsup⟩
  · rw [isRiccatiStable_iff_isHurwitzStable_and_exists_real_posDef_norm_lt]
    rw [riccatiCovRadius_eq_sInf_sSup_ellipsoidalNorm_range hA] at hρ
    obtain ⟨_, ⟨H, hH, rfl⟩, hH_lt⟩ := (csInf_lt_iff (bddBelow_sSup_ellipsoidalNorm_range hA)
      ⟨_, 1, Matrix.PosDef.one, rfl⟩).mp hρ
    obtain ⟨hQ, hQ_bound⟩ := real_symmetrize_ellipsoidalNorm_le A B hH
      (le_csSup_of_le (bddAbove_ellipsoidalNorm_resolventRange hA H) ⟨0, rfl⟩ (norm_nonneg _))
      fun ω ↦ le_csSup (bddAbove_ellipsoidalNorm_resolventRange hA H) ⟨ω, rfl⟩
    exact ⟨hA, H.map Complex.re, hQ, _, hH_lt, hQ_bound⟩

/-! ### 3. Finite Obstruction Certificate (Corollary 3.2) -/

/-- **Corollary 3.2 (`\label{cor:finitecert}`, lines 254–266)**: `(A, B)` fails Riccati stability
iff `A` is not Hurwitz or `∃ 1 ≤ m ≤ n ^ 2 + 1`, `ω : Fin m → ℝ`, `z ≠ 0` with
`∑ j, G_{A,B}(ω_j) z_j z_jᴴ G_{A,B}(ω_j)ᴴ ≽ ∑ j, z_j z_jᴴ`. -/
theorem not_isRiccatiStable_iff_not_isHurwitzStable_or_exists_finite_cov_obstruction
    (A B : Matrix n n ℝ) :
    ¬ IsRiccatiStable A B ↔
      ¬ A.IsHurwitzStable ∨
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card n ^ 2 + 1 ∧
          ∃ (ω : Fin m → ℝ) (z : Fin m → n → ℂ), (∃ j, z j ≠ 0) ∧
            (∑ j, resolventFamily A B (ω j) * rankOneCov (z j) *
                (resolventFamily A B (ω j))ᴴ -
              ∑ j, rankOneCov (z j)).PosSemidef := by
  constructor
  · intro hnot
    by_cases hA : A.IsHurwitzStable
    · refine Or.inr ?_
      have hρ_ge : 1 ≤ riccatiCovRadius A B := by
        by_contra! hlt; exact hnot
          ((isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one A B).mpr ⟨hA, hlt⟩)
      rcases isEmpty_or_nonempty n with _ | _
      · exact absurd hρ_ge (by simp)
      · have hK := isCompact_resolventCompactSet_of_isHurwitzStable (B := B) hA
        have ht_mem := covRadius_sq_mem_covBalanceSet hK (zero_mem_resolventCompactSet A B)
        have ht_ge : 1 ≤ riccatiCovRadius A B ^ 2 := by nlinarith
        obtain ⟨_, m, hm1, hm2, X, z, hX, ⟨j₀, hj₀⟩, hpsd_t⟩ := mem_covBalanceSet_iff.mp ht_mem
        let fX : Fin m → Matrix n n ℂ := fun j ↦ X j * rankOneCov (z j) * (X j)ᴴ
        let fz : Fin m → Matrix n n ℂ := fun j ↦ rankOneCov (z j)
        have hpsd_1 : (∑ j, fX j - ∑ j, fz j).PosSemidef := by
          rw [show ∑ j, fX j - ∑ j, fz j = (∑ j, fX j - ((riccatiCovRadius A B ^ 2 : ℝ) : ℂ) •
              ∑ j, fz j) + (riccatiCovRadius A B ^ 2 - 1 : ℝ) • ∑ j, fz j by
            ext i k; simp [Complex.real_smul]; ring]
          exact hpsd_t.add ((Matrix.posSemidef_sum _ fun j _ ↦ posSemidef_rankOneCov (z j)).smul
            (sub_nonneg.mpr ht_ge))
        let Sidx : Finset (Fin m) := Finset.univ.filter fun j ↦ X j ≠ 0
        have hnz_mem : ∃ j ∈ Sidx, z j ≠ 0 := by
          by_contra! hall
          have hX_sum0 : ∑ j : Fin m, fX j = 0 := Finset.sum_eq_zero fun j _ ↦
            if hXj : X j = 0 then by simp [fX, hXj]
            else by simp [fX, hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hXj⟩)]
          rw [hX_sum0, zero_sub] at hpsd_1
          have htr : 0 ≤ ((-∑ j : Fin m, fz j).trace).re :=
            (RCLike.nonneg_iff.mp hpsd_1.trace_nonneg).1
          simp only [fz, Matrix.trace_neg, Matrix.trace_sum, Complex.neg_re, Complex.re_sum,
            re_trace_rankOneCov] at htr
          have hj₀_pos : 0 < ‖WithLp.toLp 2 (z j₀)‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hj₀ (congrArg WithLp.ofLp h))
          linarith [hj₀_pos.trans_le (Finset.single_le_sum
            (f := fun j : Fin m ↦ ‖WithLp.toLp 2 (z j)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))]
        obtain ⟨j₁, hj₁_S, hj₁_ne⟩ := hnz_mem
        set m' := Fintype.card Sidx
        have hm'_card : m' = Sidx.card := Fintype.card_coe Sidx
        have hm'_pos : 1 ≤ m' := hm'_card ▸ Finset.card_pos.mpr ⟨j₁, hj₁_S⟩
        have hm'_le : m' ≤ Fintype.card n ^ 2 + 1 :=
          hm'_card ▸ (Finset.card_le_univ Sidx).trans (by simpa using hm2)
        let e : Fin m' ≃ Sidx := (Fintype.equivFin Sidx).symm
        have hrange : ∀ k : Fin m', ∃ ωk : ℝ, resolventFamily A B ωk = X (e k).1 := fun k ↦
          ((mem_resolventCompactSet_iff A B _).mp (hX (e k).1)).resolve_right
            (Finset.mem_filter.mp (e k).2).2
        choose ω hω using hrange
        let z' : Fin m' → n → ℂ := fun k ↦ z (e k).1
        refine ⟨m', hm'_pos, hm'_le, ω, z', ⟨e.symm ⟨j₁, hj₁_S⟩, by simpa [z'] using hj₁_ne⟩, ?_⟩
        have hsum_X : ∑ k : Fin m', resolventFamily A B (ω k) * rankOneCov (z' k) *
              (resolventFamily A B (ω k))ᴴ = ∑ j : Fin m, fX j := by
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ X j ≠ 0), fX j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [fX, not_not.mp (Finset.mem_filter.mp hj).2]
          simp_rw [hω, z']
          rw [Fintype.sum_equiv e _ (fun j : Sidx ↦ fX j.1) (fun _ ↦ rfl),
            Finset.sum_coe_sort Sidx fX,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ X j ≠ 0) fX, h0, add_zero]
        have hsum_z : ∑ j : Fin m, fz j = ∑ k : Fin m', rankOneCov (z' k) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ X j ≠ 0), fz j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ X j ≠ 0) fz,
            ← Finset.sum_coe_sort Sidx fz,
            ← Fintype.sum_equiv e (fun k ↦ rankOneCov (z' k)) (fun j : Sidx ↦ fz j.1)
              (fun _ ↦ rfl)]
        rw [show ∑ k : Fin m', resolventFamily A B (ω k) * rankOneCov (z' k) *
              (resolventFamily A B (ω k))ᴴ - ∑ k : Fin m', rankOneCov (z' k) =
            (∑ j : Fin m, fX j - ∑ j : Fin m, fz j) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ X j ≠ 0), fz j by
          rw [hsum_X, hsum_z]; abel]
        exact hpsd_1.add (Matrix.posSemidef_sum _ fun j _ ↦ posSemidef_rankOneCov (z j))
    · exact Or.inl hA
  · rintro (hnotA | ⟨m, hm1, hm2, ω, z, hz, hpsd⟩)
    · exact fun hRic ↦ hnotA hRic.isHurwitzStable
    · intro hRic
      obtain ⟨hA, hρ_lt⟩ :=
        (isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one A B).mp hRic
      have hK := isCompact_resolventCompactSet_of_isHurwitzStable (B := B) hA
      have h1_le : (1 : ℝ) ^ 2 ≤ riccatiCovRadius A B ^ 2 := by
        rw [one_pow, riccatiCovRadius_def,
          covRadius_sq_eq_sSup hK (zero_mem_resolventCompactSet A B)]
        exact le_csSup (bddAbove_covBalanceSet_of_isCompact hK) (mem_covBalanceSet_iff.mpr
          ⟨zero_le_one, m, hm1, hm2, fun j ↦ resolventFamily A B (ω j), z,
            fun j ↦ resolventFamily_mem_resolventCompactSet A B (ω j), hz, by simpa using hpsd⟩)
      linarith [le_of_sq_le_sq h1_le (riccatiCovRadius_nonneg A B)]

end RealSymmetrizationAndMainTheorem

/-! ### 4. Spectral-Radius and Small-Gain Bounds (Proposition 3.3 and Remark 3.4) -/

section BoundsAndRemark

private lemma spectralRadius_neg_eq {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    spectralRadius ℂ (-X) = spectralRadius ℂ X := by
  classical
  have hspec : spectrum ℂ (-X) = -spectrum ℂ X := by
    ext μ; simp only [Set.mem_neg, spectrum.mem_iff]
    exact not_congr <| by
      rw [show algebraMap ℂ (Matrix n n ℂ) μ - (-X) = -(algebraMap ℂ (Matrix n n ℂ) (-μ) - X)
          by simp [Algebra.algebraMap_eq_smul_one]; abel, IsUnit.neg_iff]
  have hq : ∀ μ : ℂ, μ ∈ quasispectrum ℂ (-X) ↔ -μ ∈ quasispectrum ℂ X :=
    fun μ ↦ by simp [quasispectrum_eq_spectrum_union_zero, hspec]
  simp only [spectralRadius]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun μ hμ ↦ ?_
    simpa only [nnNorm_neg] using le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ENNReal)) (-μ) ((hq μ).mp hμ)
  · refine iSup₂_le fun μ hμ ↦ ?_
    simpa only [nnNorm_neg] using
      le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ENNReal)) (-μ) ((hq (-μ)).mpr (by simpa using hμ))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Proposition 3.3**: `r(∏ G_{A,B}(ωⱼ))^(1/k) ≤ ρ_R(A,B)`. -/
theorem spectralRadius_prod_rpow_resolventFamily_le_riccatiCovRadius {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) {k : ℕ} (hk : 1 ≤ k) (ω : Fin k → ℝ) :
    ((spectralRadius ℂ (List.ofFn fun j ↦ resolventFamily A B (ω j)).prod).toReal) ^
        ((1 : ℝ) / (k : ℝ)) ≤ riccatiCovRadius A B :=
  spectralRadius_prod_rpow_le_covRadius (isCompact_resolventCompactSet_of_isHurwitzStable hA)
    (zero_mem_resolventCompactSet A B) hk _
    fun j ↦ resolventFamily_mem_resolventCompactSet A B (ω j)

/-- Pointwise spectral-radius bound `r(G_{A,B}(ω)) ≤ ρ_R(A,B)` for Hurwitz `A`. -/
theorem spectralRadius_resolventFamily_le_riccatiCovRadius {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (ω : ℝ) :
    (spectralRadius ℂ (resolventFamily A B ω)).toReal ≤ riccatiCovRadius A B :=
  spectralRadius_le_covRadius (isCompact_resolventCompactSet_of_isHurwitzStable hA)
    (zero_mem_resolventCompactSet A B) (resolventFamily_mem_resolventCompactSet A B ω)

/-- Boundedness of `ω ↦ r(G_{A,B}(ω))` for Hurwitz `A`. -/
theorem bddAbove_spectralRadius_resolventFamily {A B : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    BddAbove (Set.range fun ω : ℝ ↦ (spectralRadius ℂ (resolventFamily A B ω)).toReal) :=
  ⟨riccatiCovRadius A B, fun _ ⟨ω, hω⟩ ↦
    hω ▸ spectralRadius_resolventFamily_le_riccatiCovRadius hA ω⟩

/-- **Proposition 3.3 (`\eqref{eq:sandwich}`, left)**: `sup_ω r(G_{A,B}(ω)) ≤ ρ_R(A,B)`. -/
theorem sSup_spectralRadius_resolventFamily_le_riccatiCovRadius {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    sSup (Set.range fun ω : ℝ ↦ (spectralRadius ℂ (resolventFamily A B ω)).toReal) ≤
      riccatiCovRadius A B :=
  csSup_le (Set.range_nonempty _) fun _ ⟨ω, hω⟩ ↦
    hω ▸ spectralRadius_resolventFamily_le_riccatiCovRadius hA ω

/-- Boundedness of `ω ↦ ‖G_{A,B}(ω)‖₂` for Hurwitz `A`. -/
theorem bddAbove_norm_resolventFamily {A B : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖resolventFamily A B ω‖) := by
  simpa [CFC.sqrt_one] using bddAbove_ellipsoidalNorm_resolventRange (B := B) hA 1

/-- **Proposition 3.3 (`\eqref{eq:sandwich}`, right)**: `ρ_R(A,B) ≤ sup_ω ‖G_{A,B}(ω)‖₂`. -/
theorem riccatiCovRadius_le_sSup_norm_resolventFamily {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    riccatiCovRadius A B ≤ sSup (Set.range fun ω : ℝ ↦ ‖resolventFamily A B ω‖) := by
  rw [riccatiCovRadius_eq_sInf_sSup_ellipsoidalNorm_range hA]
  simpa [CFC.sqrt_one] using csInf_le (bddBelow_sSup_ellipsoidalNorm_range hA)
    ⟨1, Matrix.PosDef.one, rfl⟩

/-- **Proposition 3.3**: spectral/norm sandwich. -/
theorem riccatiCovRadius_sandwich {A B : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    sSup (Set.range fun ω : ℝ ↦ (spectralRadius ℂ (resolventFamily A B ω)).toReal) ≤
        riccatiCovRadius A B ∧
      riccatiCovRadius A B ≤ sSup (Set.range fun ω : ℝ ↦ ‖resolventFamily A B ω‖) :=
  ⟨sSup_spectralRadius_resolventFamily_le_riccatiCovRadius hA,
    riccatiCovRadius_le_sSup_norm_resolventFamily hA⟩

/-- Unscaled small-gain stability implies Riccati stability (lines 294–300). -/
theorem isRiccatiStable_of_isHurwitzStable_of_sSup_norm_lt_one {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable)
    (hsg : sSup (Set.range fun ω : ℝ ↦ ‖resolventFamily A B ω‖) < 1) :
    IsRiccatiStable A B :=
  (isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one A B).mpr
    ⟨hA, (riccatiCovRadius_le_sSup_norm_resolventFamily hA).trans_lt hsg⟩

/-- Riccati stability implies strong delay-independent stability (lines 294–300). -/
theorem sSup_spectralRadius_lt_one_of_isRiccatiStable {A B : Matrix n n ℝ}
    (hRic : IsRiccatiStable A B) :
    sSup (Set.range fun ω : ℝ ↦ (spectralRadius ℂ (resolventFamily A B ω)).toReal) < 1 := by
  obtain ⟨hA, hρ⟩ := (isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one A B).mp hRic
  exact (sSup_spectralRadius_resolventFamily_le_riccatiCovRadius hA).trans_lt hρ

/-- **Remark 3.4 (lines 303–307)**: `r((-A)⁻¹ B) ≤ ρ_R(A,B)` for Hurwitz `A`. -/
theorem spectralRadius_neg_inv_mul_le_riccatiCovRadius {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    (spectralRadius ℂ ((-A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal)).toReal ≤
      riccatiCovRadius A B := by
  simpa only [← resolventFamily_zero_freq] using
    spectralRadius_resolventFamily_le_riccatiCovRadius (B := B) hA 0

/-- **Remark 3.4 (lines 303–307)**: `r(A⁻¹ B) ≤ ρ_R(A,B)` for Hurwitz `A`. -/
theorem spectralRadius_inv_mul_le_riccatiCovRadius {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    (spectralRadius ℂ ((A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal)).toReal ≤
      riccatiCovRadius A B := by
  have hunit : IsUnit (-A.map Complex.ofReal).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (by simpa using isUnit_I_smul_sub_ofReal_of_isHurwitzStable hA 0)
  have hneg_inv : (-A.map Complex.ofReal)⁻¹ = -(A.map Complex.ofReal)⁻¹ := by
    have hmul : (-(-A.map Complex.ofReal)⁻¹) * A.map Complex.ofReal = 1 := by
      simpa [Matrix.neg_mul, Matrix.mul_neg] using Matrix.nonsing_inv_mul _ hunit
    simpa [neg_neg] using (congrArg Neg.neg (Matrix.inv_eq_left_inv hmul)).symm
  rw [← spectralRadius_neg_eq, ← Matrix.neg_mul, ← hneg_inv]
  exact spectralRadius_neg_inv_mul_le_riccatiCovRadius hA

/-- **Remark 3.4 (lines 305–307)**: Riccati stability forces `r(A⁻¹ B) < 1`. -/
theorem spectralRadius_inv_mul_lt_one_of_isRiccatiStable {A B : Matrix n n ℝ}
    (hRic : IsRiccatiStable A B) :
    (spectralRadius ℂ ((A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal)).toReal < 1 := by
  obtain ⟨hA, hρ⟩ := (isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one A B).mp hRic
  exact (spectralRadius_inv_mul_le_riccatiCovRadius hA).trans_lt hρ

end BoundsAndRemark

end Papers.arxiv_2609_06275
