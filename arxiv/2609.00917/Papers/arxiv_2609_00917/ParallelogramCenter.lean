module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Alexa, "The Discrete Harmonic Center
   of a Quadrilateral", arXiv:2609.00917, https://arxiv.org/abs/2609.00917. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00917.HopfDifferential
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio

/-!
# Parallelogram Center and the Opposite-Corner Möbius Involution

Formalization of the first half of Section 6 of Marc Alexa's *"The Discrete Harmonic Center of a
Quadrilateral"* (`arXiv:2609.00917`):

* **Scaling and affine shift invariance**: `optEnergy_smul`, `optEnergy_add_isAffineData`.
* **Parallelogram center (Proposition 4)**: `IsParallelogram`, `diagonalMidpoint`, `altVec`,
  affine-dependency proportionality `IsParallelogram.affineDep_eq`, and proof that
  `diagonalMidpoint Q` minimizes `optEnergy Q · f` on `kernel Q` for all corner data `f`
  (uniquely for non-affine data, `IsParallelogram.optEnergy_eq_diagonalMidpoint_iff`).
* **Cross ratio and Möbius involution `σ`**: `paperCrossRatio`, the explicit trace-zero matrix
  `involutionMatrix Q`, `involutionGL`, `involutionPGL`, `involutionPSL` swapping opposite corners
  `0 ↔ 2` and `1 ↔ 3`, involution law `σ ^ 2 = 1`, and characterization of the two distinct fixed
  points in `OnePoint ℂ`.

## Main declarations

* `Papers.arxiv_2609_00917.optEnergy_smul`,
  `Papers.arxiv_2609_00917.optEnergy_add_isAffineData`.
* `Papers.arxiv_2609_00917.IsParallelogram`,
  `Papers.arxiv_2609_00917.diagonalMidpoint`,
  `Papers.arxiv_2609_00917.altVec`,
  `Papers.arxiv_2609_00917.IsParallelogram.diagonalMidpoint_mem_kernel`,
  `Papers.arxiv_2609_00917.IsParallelogram.optEnergy_diagonalMidpoint_le`,
  `Papers.arxiv_2609_00917.IsParallelogram.optEnergy_eq_diagonalMidpoint_iff`.
* `Papers.arxiv_2609_00917.paperCrossRatio`, `Papers.arxiv_2609_00917.involutionMatrix`,
  `Papers.arxiv_2609_00917.involutionGL`, `Papers.arxiv_2609_00917.involutionPGL`,
  `Papers.arxiv_2609_00917.involutionPSL`, `Papers.arxiv_2609_00917.polygonEmb`,
  `Papers.arxiv_2609_00917.involutionGL_smul_coe_eq_self_iff`,
  `Papers.arxiv_2609_00917.involutionGL_smul_infty_eq_infty_iff`,
  `Papers.arxiv_2609_00917.exists_two_fixedPoints_involutionPGL`,
  `Papers.arxiv_2609_00917.exists_two_fixedPoints_involutionGL`.

## Source correspondence

* `rippa_insertion.tex` (Section 6, first half): Proposition 4 (`IsParallelogram`,
  `diagonalMidpoint`, `IsParallelogram.optEnergy_diagonalMidpoint_le`,
  `IsParallelogram.optEnergy_eq_diagonalMidpoint_iff`), cross ratio (`paperCrossRatio`,
  `paperCrossRatio_swap_opposite`), `Eq. (26)` (`involutionMatrix`,
  `involutionGL`, `involutionPGL`, `involutionPSL`, `exists_two_fixedPoints_involutionPGL`).

## Formalization Notes

None.
-/

public section

open Complex Matrix
open scoped MatrixGroups OnePoint

namespace Papers.arxiv_2609_00917

private lemma complex_exists_sq (z : ℂ) : ∃ r : ℂ, r ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  set a := Real.sqrt ((‖z‖ + z.re) / 2); set b := Real.sqrt ((‖z‖ - z.re) / 2)
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have ha : a ^ 2 = (‖z‖ + z.re) / 2 := Real.sq_sqrt (by linarith [neg_le_of_abs_le hre_le])
  have hb : b ^ 2 = (‖z‖ - z.re) / 2 := Real.sq_sqrt (by linarith [le_of_abs_le hre_le])
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hprod : (2 * a * b) ^ 2 = z.im ^ 2 := by nlinarith [ha, hb, hnorm_sq]
  have hab : 2 * a * b = |z.im| :=
    (sq_eq_sq₀ (by positivity) (abs_nonneg z.im)).mp (by rw [hprod, sq_abs])
  refine ⟨⟨a, if 0 ≤ z.im then b else -b⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]; split_ifs <;> linarith [ha, hb]
  · simp only [sq, Complex.mul_im]; split_ifs with him
    · linarith [hab, abs_of_nonneg him]
    · linarith [hab, abs_of_neg (not_le.mp him)]

private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp] private lemma mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl
@[simp] private lemma mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl
@[simp] private lemma mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl
@[simp] private lemma mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

private lemma mat2_det (a b c d : ℂ) : (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; simp

/-! ### Scaling and Affine Shift Invariance of Optimal Energy -/

/-- Scaling corner data `f` scales `optEnergy Q z f` by `c^2`. -/
theorem optEnergy_smul (Q : Polygon ℂ 4) (z : ℂ) (c : ℝ) (f : Fin 4 → ℝ) :
    optEnergy Q z (c • f) = c ^ 2 * optEnergy Q z f := by
  rw [optEnergy_def, optEnergy_def, dirichletEnergy_def, dirichletEnergy_def, optValue_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : gradCoeff Q z (c * optValue Q z f) (c • f) k =
      (c : ℂ) * gradCoeff Q z (optValue Q z f) f k := by
    simp only [gradCoeff_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
  rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Adding affine corner data `h` shifts `optEnergy Q z f` by a constant independent of
`z ∈ kernel Q`. -/
theorem optEnergy_add_isAffineData {Q : Polygon ℂ 4} {z w : ℂ}
    (hz : z ∈ kernel Q) (hw : w ∈ kernel Q) (f : Fin 4 → ℝ) {h : Fin 4 → ℝ}
    (hh : isAffineData Q h) :
    optEnergy Q z (f + h) - optEnergy Q w (f + h) = optEnergy Q z f - optEnergy Q w f := by
  have hd : dotProduct (affineDep Q) h = 0 :=
    (isAffineData_iff_dotProduct_affineDep_of_mem_kernel hz h).mp hh
  rw [optEnergy_eq_baseQuadratic_add hz hw (f + h), optEnergy_eq_baseQuadratic_add hw hw (f + h),
    optEnergy_eq_baseQuadratic_add hz hw f, optEnergy_eq_baseQuadratic_add hw hw f]
  simp only [basePhi_def, sub_self, zero_mul, add_zero, dotProduct_add, hd]
  ring

/-! ### Parallelogram Center -/

/-- A quadrilateral `Q : Polygon ℂ 4` is a parallelogram if opposite corners sum equally:
`Q 0 + Q 2 = Q 1 + Q 3`. -/
@[expose, nolint defsWithUnderscore] def IsParallelogram (Q : Polygon ℂ 4) : Prop :=
  Q 0 + Q 2 = Q 1 + Q 3

theorem isParallelogram_def (Q : Polygon ℂ 4) :
    IsParallelogram Q ↔ Q 0 + Q 2 = Q 1 + Q 3 := Iff.rfl

theorem isParallelogram_iff_midpoint_eq (Q : Polygon ℂ 4) :
    IsParallelogram Q ↔ midpoint ℝ (Q 0) (Q 2) = midpoint ℝ (Q 1) (Q 3) := by
  simp only [isParallelogram_def, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  constructor
  · intro h; rw [h]
  · intro h; linear_combination 2 * h

theorem isParallelogram_iff_edge_eq (Q : Polygon ℂ 4) :
    IsParallelogram Q ↔ Q 3 - Q 0 = Q 2 - Q 1 := by
  rw [isParallelogram_def]
  constructor <;> intro h <;> linear_combination -h

/-- Similarity transformations preserve and reflect `IsParallelogram`. -/
theorem isParallelogram_map_simAffineMap (Q : Polygon ℂ 4) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsParallelogram (Q.map (simAffineMap a b)) ↔ IsParallelogram Q := by
  simp only [isParallelogram_def, Polygon.map_apply, simAffineMap_apply]
  constructor
  · intro h; exact mul_left_cancel₀ ha (by linear_combination h)
  · intro h; linear_combination a * h

/-- Midpoint of the `0`–`2` diagonal of a quadrilateral. -/
@[expose, nolint defsWithUnderscore] noncomputable def diagonalMidpoint (Q : Polygon ℂ 4) : ℂ :=
  midpoint ℝ (Q 0) (Q 2)

theorem diagonalMidpoint_def (Q : Polygon ℂ 4) :
    diagonalMidpoint Q = midpoint ℝ (Q 0) (Q 2) := rfl

/-- On a parallelogram, `diagonalMidpoint Q` equals the midpoint of the `1`–`3` diagonal. -/
theorem IsParallelogram.diagonalMidpoint_eq_one_three {Q : Polygon ℂ 4}
    (hP : IsParallelogram Q) :
    diagonalMidpoint Q = midpoint ℝ (Q 1) (Q 3) :=
  (isParallelogram_iff_midpoint_eq Q).mp hP

private lemma diagonalMidpoint_eq_div (Q : Polygon ℂ 4) :
    diagonalMidpoint Q = (Q 0 + Q 2) / 2 := by
  simp [diagonalMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]; ring

/-- On a parallelogram, all four fan triangles from `diagonalMidpoint Q` have equal signed area. -/
theorem IsParallelogram.triSignedArea_diagonalMidpoint_eq {Q : Polygon ℂ 4}
    (hP : IsParallelogram Q) (k : Fin 4) :
    triSignedArea Q (diagonalMidpoint Q) k = triSignedArea Q (diagonalMidpoint Q) 0 := by
  have hmid := diagonalMidpoint_eq_div Q
  have hP' := (isParallelogram_def Q).mp hP
  have h01 : (0 : Fin 4) + 1 = 1 := rfl
  have h11 : (1 : Fin 4) + 1 = 2 := rfl
  have h21 : (2 : Fin 4) + 1 = 3 := rfl
  have h31 : (3 : Fin 4) + 1 = 0 := rfl
  have h2 : Q 2 - (Q 0 + Q 2) / 2 = -(Q 0 - (Q 0 + Q 2) / 2) := by ring
  have h3 : Q 3 - (Q 0 + Q 2) / 2 = -(Q 1 - (Q 0 + Q 2) / 2) := by linear_combination -hP'
  fin_cases k
  · rfl
  · change triSignedArea Q (diagonalMidpoint Q) 1 = _
    simp only [triSignedArea_def, spokeVec_def, hmid, h11, h01, h2]
    congr 1; simp [Complex.mul_im]; ring
  · change triSignedArea Q (diagonalMidpoint Q) 2 = _
    simp only [triSignedArea_def, spokeVec_def, hmid, h21, h01, h2, h3, star_neg, neg_mul_neg]
  · change triSignedArea Q (diagonalMidpoint Q) 3 = _
    simp only [triSignedArea_def, spokeVec_def, hmid, h31, h01, h3]
    congr 1; simp [Complex.mul_im]; ring

/-- On any parallelogram with `(kernel Q).Nonempty`, `diagonalMidpoint Q` lies in `kernel Q`. -/
theorem IsParallelogram.diagonalMidpoint_mem_kernel {Q : Polygon ℂ 4}
    (hP : IsParallelogram Q) (hK : (kernel Q).Nonempty) :
    diagonalMidpoint Q ∈ kernel Q := by
  obtain ⟨z₀, hz₀⟩ := hK
  have hsum : 4 * triSignedArea Q (diagonalMidpoint Q) 0 =
      ∑ k : Fin 4, triSignedArea Q z₀ k := by
    rw [sum_triSignedArea Q z₀, ← sum_triSignedArea Q (diagonalMidpoint Q), Fin.sum_univ_four]
    simp only [hP.triSignedArea_diagonalMidpoint_eq]; ring
  have hpos : 0 < ∑ k : Fin 4, triSignedArea Q z₀ k :=
    Finset.sum_pos (fun k _ => mem_kernel_iff.mp hz₀ k) Finset.univ_nonempty
  rw [mem_kernel_iff]
  intro k
  rw [hP.triSignedArea_diagonalMidpoint_eq k]
  linarith

/-- Alternating unit data `(1, -1, 1, -1)`. -/
@[expose, nolint defsWithUnderscore] def altVec : Fin 4 → ℝ := fun k => (-1 : ℝ) ^ k.val

theorem altVec_def (k : Fin 4) : altVec k = (-1 : ℝ) ^ k.val := rfl

@[simp]
theorem altVec_add_two (k : Fin 4) : altVec (k + 2) = altVec k := by
  fin_cases k <;> simp [altVec] <;> norm_num

/-- On a parallelogram, `affineDep Q` is proportional to `altVec`. -/
theorem IsParallelogram.affineDep_eq {Q : Polygon ℂ 4} (hP : IsParallelogram Q) (k : Fin 4) :
    affineDep Q k = (quadSignedArea Q / 2) * altVec k := by
  have hQ2 : Q 2 = Q 1 + Q 3 - Q 0 := by linear_combination (isParallelogram_def Q).mp hP
  have him : ∀ a b : ℂ, (star a * b).im = a.re * b.im - a.im * b.re := fun a b => by
    simp [Complex.mul_im]; ring
  rcases (by fin_cases k <;> tauto : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
    rfl | rfl | rfl | rfl
  · simp only [affineDep_apply, quadSignedArea_def, altVec_def, Fin.val_zero]
    rw [show (0 : Fin 4) + 1 = 1 by rfl, show (0 : Fin 4) + 2 = 2 by rfl,
      show (0 : Fin 4) + 3 = 3 by rfl, hQ2, him, him]
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
  · simp only [affineDep_apply, quadSignedArea_def, altVec_def, Fin.val_one]
    rw [show (1 : Fin 4) + 1 = 2 by rfl, show (1 : Fin 4) + 2 = 3 by rfl,
      show (1 : Fin 4) + 3 = 0 by rfl, hQ2, him, him]
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
  · simp only [affineDep_apply, quadSignedArea_def, altVec_def, Fin.val_two]
    rw [show (2 : Fin 4) + 1 = 3 by rfl, show (2 : Fin 4) + 2 = 0 by rfl,
      show (2 : Fin 4) + 3 = 1 by rfl, hQ2, him, him]
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
  · simp only [affineDep_apply, quadSignedArea_def, altVec_def]
    rw [show (3 : Fin 4) + 1 = 0 by rfl, show (3 : Fin 4) + 2 = 1 by rfl,
      show (3 : Fin 4) + 3 = 2 by rfl, show (3 : Fin 4).val = 3 by rfl, hQ2, him, him]
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring

/-- On a parallelogram, `dotProduct (affineDep Q) f` is `(quadSignedArea Q / 2) * (f 0 - f 1 +
f 2 - f 3)`. -/
theorem IsParallelogram.dotProduct_affineDep {Q : Polygon ℂ 4} (hP : IsParallelogram Q)
    (f : Fin 4 → ℝ) :
    dotProduct (affineDep Q) f = (quadSignedArea Q / 2) * (f 0 - f 1 + f 2 - f 3) := by
  rw [dotProduct, Fin.sum_univ_four]
  simp only [hP.affineDep_eq, altVec_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 by rfl]
  norm_num; ring

/-- On a parallelogram with nonempty kernel, corner data `f` is affine iff
`f 0 - f 1 + f 2 - f 3 = 0`. -/
theorem IsParallelogram.isAffineData_iff {Q : Polygon ℂ 4} (hP : IsParallelogram Q)
    (hK : (kernel Q).Nonempty) (f : Fin 4 → ℝ) :
    isAffineData Q f ↔ f 0 - f 1 + f 2 - f 3 = 0 := by
  obtain ⟨z₀, hz₀⟩ := hK
  have hq : quadSignedArea Q / 2 ≠ 0 :=
    div_ne_zero (quadSignedArea_pos_of_mem_kernel hz₀).ne' two_ne_zero
  rw [isAffineData_iff_dotProduct_affineDep_of_mem_kernel hz₀ f, hP.dotProduct_affineDep,
    mul_eq_zero, or_iff_right hq]

/-- On a parallelogram with nonempty kernel, every `f : Fin 4 → ℝ` decomposes as `h + c • altVec`
with `h` affine and `c = (f 0 - f 1 + f 2 - f 3) / 4`. -/
theorem IsParallelogram.exists_isAffineData_add_smul_altVec {Q : Polygon ℂ 4}
    (hP : IsParallelogram Q) (hK : (kernel Q).Nonempty) (f : Fin 4 → ℝ) :
    ∃ (h : Fin 4 → ℝ), isAffineData Q h ∧
      f = h + ((f 0 - f 1 + f 2 - f 3) / 4 : ℝ) • altVec := by
  set c : ℝ := (f 0 - f 1 + f 2 - f 3) / 4
  refine ⟨f - c • altVec, (hP.isAffineData_iff hK _).mpr ?_, by ext k; simp⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, altVec_def, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).val = 3 by rfl, c]
  norm_num; ring

private lemma rotTwo_optValue_optEnergy (Q : Polygon ℂ 4) (z : ℂ) (f : Fin 4 → ℝ) :
    optValue ⟨fun k => Q (k + 2)⟩ z (fun k => f (k + 2)) = optValue Q z f ∧
      optEnergy ⟨fun k => Q (k + 2)⟩ z (fun k => f (k + 2)) = optEnergy Q z f := by
  set Q' : Polygon ℂ 4 := ⟨fun k => Q (k + 2)⟩
  set f' : Fin 4 → ℝ := fun k => f (k + 2)
  have hadd : ∀ k : Fin 4, k + 1 + 2 = k + 2 + 1 := fun k => add_right_comm k 1 2
  have hsub : ∀ k : Fin 4, k - 1 + 2 = k + 2 - 1 := fun k => by abel
  have he : ∀ k, edgeVec Q' k = edgeVec Q (k + 2) := fun k => by
    simp only [edgeVec_def, Q', hadd]
  have hA : ∀ k, triSignedArea Q' z k = triSignedArea Q z (k + 2) := fun k => by
    simp only [triSignedArea_def, spokeVec_def, Q', hadd]
  have hω : ∀ k, spokeWeight Q' z k = spokeWeight Q z (k + 2) := fun k => by
    simp only [spokeWeight_def, he, spokeVec_def, Q', hA, hadd, hsub]
  have hℓ : cotWeightSum Q' z = cotWeightSum Q z := by
    rw [cotWeightSum_def, cotWeightSum_def]; simp_rw [hω]
    exact Equiv.sum_comp (Equiv.addRight (2 : Fin 4)) (spokeWeight Q z)
  have hu : optValue Q' z f' = optValue Q z f := by
    rw [optValue_def, optValue_def, hℓ]; congr 1
    simp_rw [hω, f']
    exact Equiv.sum_comp (Equiv.addRight (2 : Fin 4)) (fun k => spokeWeight Q z k * f k)
  refine ⟨hu, ?_⟩
  rw [optEnergy_def, optEnergy_def, dirichletEnergy_def, dirichletEnergy_def, hu]
  have hc : ∀ k, gradCoeff Q' z (optValue Q z f) f' k =
      gradCoeff Q z (optValue Q z f) f (k + 2) := fun k => by
    simp only [gradCoeff_def, he, spokeVec_def, Q', f', hadd]
  simp_rw [hc, hA]
  exact Equiv.sum_comp (Equiv.addRight (2 : Fin 4))
    (fun k => ‖gradCoeff Q z (optValue Q z f) f k‖ ^ 2 / (4 * triSignedArea Q z k))

private lemma IsParallelogram.map_reflect_eq {Q : Polygon ℂ 4} (hP : IsParallelogram Q) :
    Q.map (simAffineMap (-1) (2 * diagonalMidpoint Q)) = ⟨fun k => Q (k + 2)⟩ := by
  refine congrArg Polygon.mk (funext fun k => ?_)
  have hmid : 2 * diagonalMidpoint Q = Q 0 + Q 2 := by rw [diagonalMidpoint_eq_div]; ring
  have hP' := (isParallelogram_def Q).mp hP
  simp only [Polygon.map_apply, simAffineMap_apply, neg_one_mul, hmid]
  fin_cases k
  · change -Q 0 + (Q 0 + Q 2) = Q (0 + 2); rw [show (0 : Fin 4) + 2 = 2 by rfl]; ring
  · change -Q 1 + (Q 0 + Q 2) = Q (1 + 2); rw [show (1 : Fin 4) + 2 = 3 by rfl]
    linear_combination hP'
  · change -Q 2 + (Q 0 + Q 2) = Q (2 + 2); rw [show (2 : Fin 4) + 2 = 0 by rfl]; ring
  · change -Q 3 + (Q 0 + Q 2) = Q (3 + 2); rw [show (3 : Fin 4) + 2 = 1 by rfl]
    linear_combination hP'

private lemma IsParallelogram.triSignedArea_reflect {Q : Polygon ℂ 4} (hP : IsParallelogram Q)
    (z : ℂ) (k : Fin 4) :
    triSignedArea Q (2 * diagonalMidpoint Q - z) k = triSignedArea Q z (k + 2) := by
  have hk2 : k + 2 + 2 = k := by fin_cases k <;> rfl
  have hk3 : k + 2 + 1 + 2 = k + 1 := by fin_cases k <;> rfl
  have hsim : triSignedArea (Q.map (simAffineMap (-1) (2 * diagonalMidpoint Q)))
      ((-1) * z + 2 * diagonalMidpoint Q) (k + 2) = triSignedArea Q z (k + 2) := by
    simp only [triSignedArea_def, spokeVec_def, Polygon.map_apply, simAffineMap_apply]
    have hneg : ∀ x : ℂ, -1 * x + 2 * diagonalMidpoint Q - (-1 * z + 2 * diagonalMidpoint Q) =
        -(x - z) := fun x => by ring
    rw [hneg (Q (k + 2)), hneg (Q (k + 2 + 1)), star_neg, neg_mul_neg]
  rw [hP.map_reflect_eq, show (-1 : ℂ) * z + 2 * diagonalMidpoint Q = 2 * diagonalMidpoint Q - z
    by ring] at hsim
  have hshift : triSignedArea ⟨fun j => Q (j + 2)⟩ (2 * diagonalMidpoint Q - z) (k + 2) =
      triSignedArea Q (2 * diagonalMidpoint Q - z) k := by
    simp only [triSignedArea_def, spokeVec_def, hk2, hk3]
  exact hshift ▸ hsim

private lemma IsParallelogram.reflect_mem_kernel_iff {Q : Polygon ℂ 4} (hP : IsParallelogram Q)
    (z : ℂ) : 2 * diagonalMidpoint Q - z ∈ kernel Q ↔ z ∈ kernel Q := by
  simp only [mem_kernel_iff, hP.triSignedArea_reflect z]
  exact ⟨fun h k => by
    have hk2 : k + 2 + 2 = k := by fin_cases k <;> rfl
    simpa [hk2] using h (k + 2), fun h k => h (k + 2)⟩

private lemma IsParallelogram.reflect_altVec {Q : Polygon ℂ 4} (hP : IsParallelogram Q) (z : ℂ) :
    optValue Q (2 * diagonalMidpoint Q - z) altVec = optValue Q z altVec ∧
      optEnergy Q (2 * diagonalMidpoint Q - z) altVec = optEnergy Q z altVec := by
  have hinv := optEnergy_similarity_invariant Q z altVec (neg_ne_zero.mpr one_ne_zero)
    (2 * diagonalMidpoint Q)
  rw [hP.map_reflect_eq, show (-1 : ℂ) * z + 2 * diagonalMidpoint Q =
    2 * diagonalMidpoint Q - z by ring] at hinv
  have hrot := rotTwo_optValue_optEnergy Q (2 * diagonalMidpoint Q - z) altVec
  rw [show (fun k : Fin 4 => altVec (k + 2)) = altVec from funext altVec_add_two] at hrot
  exact ⟨hrot.1.symm.trans hinv.1, hrot.2.symm.trans hinv.2⟩

/-- For any parallelogram `Q` with nonempty kernel, the diagonal intersection
`P = diagonalMidpoint Q` lies in `kernel Q` and minimizes `optEnergy Q · f` on `kernel Q` for
every boundary data `f : Fin 4 → ℝ`. -/
theorem IsParallelogram.optEnergy_diagonalMidpoint_le {Q : Polygon ℂ 4}
    (hP : IsParallelogram Q) (hK : (kernel Q).Nonempty) (f : Fin 4 → ℝ)
    {z : ℂ} (hz : z ∈ kernel Q) :
    optEnergy Q (diagonalMidpoint Q) f ≤ optEnergy Q z f := by
  set P := diagonalMidpoint Q
  have hPK : P ∈ kernel Q := hP.diagonalMidpoint_mem_kernel hK
  have hz' : 2 * P - z ∈ kernel Q := (hP.reflect_mem_kernel_iff z).mpr hz
  have hmid_eq : P = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (2 * P - z) := by
    simp only [Complex.real_smul]; push_cast; ring
  have hconv := (convexOn_optEnergy Q altVec).2 hz hz'
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconv
  rw [← hmid_eq, smul_eq_mul, smul_eq_mul, (hP.reflect_altVec z).2] at hconv
  have halt_le : optEnergy Q P altVec ≤ optEnergy Q z altVec := by linarith
  obtain ⟨h, hh, hf_eq⟩ := hP.exists_isAffineData_add_smul_altVec hK f
  set c := (f 0 - f 1 + f 2 - f 3) / 4
  have hshift := optEnergy_add_isAffineData hz hPK (c • altVec) hh
  rw [add_comm (c • altVec) h, ← hf_eq] at hshift
  have hsq : c ^ 2 * optEnergy Q P altVec ≤ c ^ 2 * optEnergy Q z altVec :=
    mul_le_mul_of_nonneg_left halt_le (sq_nonneg c)
  rw [← optEnergy_smul Q P c altVec, ← optEnergy_smul Q z c altVec] at hsq
  linarith

/-- For non-affine corner data (`f 0 - f 1 + f 2 - f 3 ≠ 0`), `diagonalMidpoint Q` is the unique
minimizer of `optEnergy Q · f` on `kernel Q`. -/
theorem IsParallelogram.optEnergy_eq_diagonalMidpoint_iff {Q : Polygon ℂ 4}
    (hP : IsParallelogram Q) (hK : (kernel Q).Nonempty) {f : Fin 4 → ℝ}
    (hf : f 0 - f 1 + f 2 - f 3 ≠ 0) {z : ℂ} (hz : z ∈ kernel Q) :
    optEnergy Q z f = optEnergy Q (diagonalMidpoint Q) f ↔ z = diagonalMidpoint Q := by
  refine ⟨fun heq => ?_, fun h => by rw [h]⟩
  have hPK : diagonalMidpoint Q ∈ kernel Q := hP.diagonalMidpoint_mem_kernel hK
  have hnaff : ¬ isAffineData Q f := fun ha => hf ((hP.isAffineData_iff hK f).mp ha)
  have hminP : IsMinOn (fun w => optEnergy Q w f) (kernel Q) (diagonalMidpoint Q) :=
    fun w hw => hP.optEnergy_diagonalMidpoint_le hK f hw
  have hminz : IsMinOn (fun w => optEnergy Q w f) (kernel Q) z := fun w hw => by
    change optEnergy Q z f ≤ optEnergy Q w f
    rw [heq]
    exact hP.optEnergy_diagonalMidpoint_le hK f hw
  exact unique_min_optEnergy_of_nonAffine hnaff hz hPK hminz hminP

/-! ### Cross Ratio and the Möbius Involution `σ` -/

/-- The quadrilateral cross ratio `((z₀ - z₂)(z₁ - z₃)) / ((z₁ - z₂)(z₀ - z₃))` implemented via
`OnePoint.crossRatio z₀ z₃ z₁ z₂`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperCrossRatio (z₀ z₁ z₂ z₃ : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.crossRatio z₀ z₃ z₁ z₂

theorem paperCrossRatio_def (z₀ z₁ z₂ z₃ : OnePoint ℂ) :
    paperCrossRatio z₀ z₁ z₂ z₃ = OnePoint.crossRatio z₀ z₃ z₁ z₂ := rfl

@[simp]
theorem paperCrossRatio_smul (g : PGL(2, ℂ)) (z₀ z₁ z₂ z₃ : OnePoint ℂ) :
    paperCrossRatio (g • z₀) (g • z₁) (g • z₂) (g • z₃) = paperCrossRatio z₀ z₁ z₂ z₃ :=
  OnePoint.crossRatio_smul g z₀ z₃ z₁ z₂

@[simp]
theorem paperCrossRatio_psl_smul (g : PSL(2, ℂ)) (z₀ z₁ z₂ z₃ : OnePoint ℂ) :
    paperCrossRatio (g • z₀) (g • z₁) (g • z₂) (g • z₃) = paperCrossRatio z₀ z₁ z₂ z₃ :=
  OnePoint.crossRatio_psl_smul g z₀ z₃ z₁ z₂

/-- Explicit formula for `paperCrossRatio` on four finite complex numbers. -/
theorem paperCrossRatio_coe {z₀ z₁ z₂ z₃ : ℂ} (h03 : z₀ ≠ z₃) (h01 : z₀ ≠ z₁)
    (h31 : z₃ ≠ z₁) (h21 : z₂ ≠ z₁) :
    paperCrossRatio (z₀ : OnePoint ℂ) z₁ z₂ z₃ =
      (((z₀ - z₂) * (z₁ - z₃) / ((z₁ - z₂) * (z₀ - z₃)) : ℂ) : OnePoint ℂ) := by
  rw [paperCrossRatio_def, OnePoint.crossRatio_coe h03 h01 h31 h21]
  congr 1; ring

/-- Swapping opposite corners `(z₀, z₁, z₂, z₃) ↦ (z₂, z₃, z₀, z₁)` preserves `paperCrossRatio`. -/
theorem paperCrossRatio_swap_opposite {z₀ z₁ z₂ z₃ : OnePoint ℂ}
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h03 : z₀ ≠ z₃)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    paperCrossRatio z₂ z₃ z₀ z₁ = paperCrossRatio z₀ z₁ z₂ z₃ := by
  have hcomp := OnePoint.crossRatio_mem_compl
    ⟨![z₀, z₃, z₁, z₂], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcomp
  obtain ⟨t, ht⟩ : ∃ t : ℂ, OnePoint.crossRatio z₀ z₃ z₁ z₂ = (t : OnePoint ℂ) := by
    induction h : OnePoint.crossRatio z₀ z₃ z₁ z₂ using OnePoint.rec with
    | infty => exact absurd h hcomp.2.2
    | coe t => exact ⟨t, rfl⟩
  have ht1' : t ≠ 1 := fun h => hcomp.2.1 (ht.trans (congrArg OnePoint.some h))
  have hs1 := OnePoint.crossRatio_swap_first_fourth ht ht1'
  have h1' : t / (t - 1) ≠ 1 := fun h =>
    one_ne_zero (by linear_combination (div_eq_one_iff_eq (sub_ne_zero.mpr ht1')).mp h)
  have hs2 := OnePoint.crossRatio_swap_second_third hs1 h1'
  rw [paperCrossRatio_def, paperCrossRatio_def, ht, hs2]
  congr 1; field_simp [sub_ne_zero.mpr ht1']; ring

/-- Explicit `2 × 2` trace-zero matrix defining the Möbius involution `σ`. -/
@[expose, nolint defsWithUnderscore]
def involutionMatrix (Q : Polygon ℂ 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z₃₀ := Q 3 - Q 0
  let z₁₂ := Q 1 - Q 2
  Matrix.of fun i j => match i, j with
    | 0, 0 => Q 1 * z₃₀ + Q 0 * z₁₂
    | 0, 1 => -(Q 1 * Q 2 * z₃₀ + Q 0 * Q 3 * z₁₂)
    | 1, 0 => z₁₂ + z₃₀
    | 1, 1 => -(Q 2 * z₃₀ + Q 3 * z₁₂)

theorem involutionMatrix_def (Q : Polygon ℂ 4) :
    involutionMatrix Q = Matrix.of fun i j : Fin 2 => match i, j with
      | 0, 0 => Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)
      | 0, 1 => -(Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2))
      | 1, 0 => (Q 1 - Q 2) + (Q 3 - Q 0)
      | 1, 1 => -(Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2)) := rfl

/-- Trace-zero property of `involutionMatrix Q`: its bottom-right entry equals `-` its top-left
entry. -/
theorem involutionMatrix_one_one_eq_neg_zero_zero (Q : Polygon ℂ 4) :
    involutionMatrix Q 1 1 = -involutionMatrix Q 0 0 := by
  change -(Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2)) =
    -(Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2))
  ring

/-- Determinant of `involutionMatrix Q` as a product of consecutive and opposite vertex
differences. -/
theorem involutionMatrix_det (Q : Polygon ℂ 4) :
    (involutionMatrix Q).det =
      -(Q 1 - Q 0) * (Q 3 - Q 0) * (Q 1 - Q 2) * (Q 3 - Q 2) := by
  rw [involutionMatrix_def, Matrix.det_fin_two]; simp only [Matrix.of_apply]; ring

/-- Nonvanishing of `det (involutionMatrix Q)` whenever the four corners of `Q` are distinct. -/
theorem involutionMatrix_det_ne_zero {Q : Polygon ℂ 4} (hQ : Function.Injective Q) :
    (involutionMatrix Q).det ≠ 0 := by
  rw [involutionMatrix_det]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hQ.ne (by decide))))
      (sub_ne_zero.mpr (hQ.ne (by decide)))) (sub_ne_zero.mpr (hQ.ne (by decide))))
    (sub_ne_zero.mpr (hQ.ne (by decide)))

/-- `involutionMatrix Q` as an element of `GL (Fin 2) ℂ` for pairwise distinct corners. -/
@[expose, nolint defsWithUnderscore]
noncomputable def involutionGL {Q : Polygon ℂ 4} (hQ : Function.Injective Q) :
    GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (involutionMatrix Q) (involutionMatrix_det_ne_zero hQ)

theorem involutionGL_coe {Q : Polygon ℂ 4} (hQ : Function.Injective Q) :
    ((involutionGL hQ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = involutionMatrix Q :=
  Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _

/-- Explicit rational formula for `involutionGL hQ • (z : OnePoint ℂ)`. -/
theorem involutionGL_smul_coe {Q : Polygon ℂ 4} (hQ : Function.Injective Q) {z : ℂ}
    (hden : ((Q 1 - Q 2) + (Q 3 - Q 0)) * z - (Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2)) ≠ 0) :
    involutionGL hQ • (z : OnePoint ℂ) =
      ((((Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * z -
          (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2))) /
        (((Q 1 - Q 2) + (Q 3 - Q 0)) * z - (Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2))) : ℂ) :
        OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  have hden' : ((involutionGL hQ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z +
      ((involutionGL hQ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    rw [involutionGL_coe, involutionMatrix_def]; simpa [sub_eq_add_neg] using hden
  rw [ite_eq_right hden', involutionGL_coe, involutionMatrix_def]
  simp only [Matrix.of_apply]
  congr 1

/-- `involutionGL hQ` exchanges opposite vertices of `Q`: `0 ↔ 2` and `1 ↔ 3`. -/
@[simp]
theorem involutionGL_smul_vertex {Q : Polygon ℂ 4} (hQ : Function.Injective Q) (k : Fin 4) :
    involutionGL hQ • (Q k : OnePoint ℂ) = (Q (k + 2) : OnePoint ℂ) := by
  have hden_eq : ∀ z w : ℂ, ((Q 1 - Q 2) + (Q 3 - Q 0)) * z -
      (Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2)) ≠ 0 →
      (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * z -
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) =
      w * (((Q 1 - Q 2) + (Q 3 - Q 0)) * z -
        (Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2))) →
      involutionGL hQ • (z : OnePoint ℂ) = (w : OnePoint ℂ) := fun z w hd hnum => by
    rw [involutionGL_smul_coe hQ hd]; congr 1; rw [div_eq_iff hd]; exact hnum
  fin_cases k
  · refine hden_eq (Q 0) (Q 2) ?_ (by ring)
    rw [show ((Q 1 - Q 2) + (Q 3 - Q 0)) * Q 0 - (Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2)) =
      -(Q 0 - Q 1) * (Q 0 - Q 3) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hQ.ne (by decide))))
      (sub_ne_zero.mpr (hQ.ne (by decide)))
  · refine hden_eq (Q 1) (Q 3) ?_ (by ring)
    rw [show ((Q 1 - Q 2) + (Q 3 - Q 0)) * Q 1 - (Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2)) =
      (Q 1 - Q 0) * (Q 1 - Q 2) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (hQ.ne (by decide))) (sub_ne_zero.mpr (hQ.ne (by decide)))
  · refine hden_eq (Q 2) (Q 0) ?_ (by ring)
    rw [show ((Q 1 - Q 2) + (Q 3 - Q 0)) * Q 2 - (Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2)) =
      -(Q 2 - Q 1) * (Q 2 - Q 3) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hQ.ne (by decide))))
      (sub_ne_zero.mpr (hQ.ne (by decide)))
  · refine hden_eq (Q 3) (Q 1) ?_ (by ring)
    rw [show ((Q 1 - Q 2) + (Q 3 - Q 0)) * Q 3 - (Q 2 * (Q 3 - Q 0) + Q 3 * (Q 1 - Q 2)) =
      (Q 3 - Q 0) * (Q 3 - Q 2) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (hQ.ne (by decide))) (sub_ne_zero.mpr (hQ.ne (by decide)))

private def swapOppEmb (z : Fin 4 ↪ OnePoint ℂ) : Fin 4 ↪ OnePoint ℂ :=
  ⟨fun k => z (k + 2), fun i j h => by
    have hij := z.injective h; fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma existsUnique_pgl_swap (z : Fin 4 ↪ OnePoint ℂ) :
    ∃! g : PGL(2, ℂ), g • z = swapOppEmb z := by
  have hcr : OnePoint.crossRatio (z 0) (z 1) (z 2) (z 3) =
      OnePoint.crossRatio (z 2) (z 3) (z 0) (z 1) := by
    have hcomp := OnePoint.crossRatio_mem_compl z
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcomp
    obtain ⟨t, ht⟩ : ∃ t : ℂ, OnePoint.crossRatio (z 0) (z 1) (z 2) (z 3) = (t : OnePoint ℂ) := by
      induction h : OnePoint.crossRatio (z 0) (z 1) (z 2) (z 3) using OnePoint.rec with
      | infty => exact absurd h hcomp.2.2
      | coe t => exact ⟨t, rfl⟩
    have ht0' : t ≠ 0 := fun h => hcomp.1 (ht.trans (congrArg OnePoint.some h))
    have hs1 := OnePoint.crossRatio_swap_first_third ht ht0'
    have hs2 := OnePoint.crossRatio_swap_second_fourth hs1 (inv_ne_zero ht0')
    rw [ht, hs2, inv_inv]
  obtain ⟨g, hg⟩ := (OnePoint.crossRatio_eq_crossRatio_iff z (swapOppEmb z)).mp hcr
  refine ⟨g, hg, fun h hh => ?_⟩
  have hfix : ∀ k : Fin 4, (g⁻¹ * h) • z k = z k := fun k => by
    rw [mul_smul, show h • z k = swapOppEmb z k from DFunLike.congr_fun hh k,
      ← show g • z k = swapOppEmb z k from DFunLike.congr_fun hg k, inv_smul_smul]
  obtain ⟨k, hk0, hk1, hk2⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty
    (z.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (z.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (z.injective.ne (by decide : (1 : Fin 4) ≠ 2))
  have hconj : (k * (g⁻¹ * h) * k⁻¹) • ((0 : ℂ) : OnePoint ℂ) = (0 : ℂ) ∧
      (k * (g⁻¹ * h) * k⁻¹) • ((1 : ℂ) : OnePoint ℂ) = (1 : ℂ) ∧
      (k * (g⁻¹ * h) * k⁻¹) • (∞ : OnePoint ℂ) = ∞ :=
    ⟨by rw [mul_smul, mul_smul, ← hk0, inv_smul_smul, hfix 0],
     by rw [mul_smul, mul_smul, ← hk1, inv_smul_smul, hfix 1],
     by rw [mul_smul, mul_smul, ← hk2, inv_smul_smul, hfix 2]⟩
  have hu := (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq
    (OnePoint.coe_injective.ne zero_ne_one) (OnePoint.coe_ne_infty _)
    (OnePoint.coe_ne_infty _)).unique hconj ⟨one_smul _ _, one_smul _ _, one_smul _ _⟩
  have h1 : g⁻¹ * h = 1 := by
    calc g⁻¹ * h = k⁻¹ * (k * (g⁻¹ * h) * k⁻¹) * k := by group
      _ = k⁻¹ * 1 * k := by rw [hu]
      _ = 1 := by group
  exact (inv_mul_eq_one.mp h1).symm

/-- The unique Möbius involution `σ ∈ PGL(2, ℂ)` exchanging opposite points of any quadruple of
distinct points in `OnePoint ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def involutionPGL (z : Fin 4 ↪ OnePoint ℂ) : PGL(2, ℂ) :=
  (existsUnique_pgl_swap z).choose

@[simp]
theorem involutionPGL_smul_apply (z : Fin 4 ↪ OnePoint ℂ) (k : Fin 4) :
    involutionPGL z • z k = z (k + 2) :=
  DFunLike.congr_fun (existsUnique_pgl_swap z).choose_spec.1 k

/-- Uniqueness of the `PGL(2, ℂ)` involution exchanging opposite points of `z`. -/
theorem involutionPGL_unique {z : Fin 4 ↪ OnePoint ℂ} {g : PGL(2, ℂ)}
    (hg : ∀ k : Fin 4, g • z k = z (k + 2)) : g = involutionPGL z :=
  (existsUnique_pgl_swap z).unique (Function.Embedding.ext hg)
    (existsUnique_pgl_swap z).choose_spec.1

@[simp]
theorem involutionPGL_sq_eq_one (z : Fin 4 ↪ OnePoint ℂ) :
    involutionPGL z * involutionPGL z = 1 := by
  have h3 : (involutionPGL z * involutionPGL z * involutionPGL z) • z = swapOppEmb z := by
    ext k
    rw [smul_apply, mul_smul, mul_smul, involutionPGL_smul_apply,
      involutionPGL_smul_apply, involutionPGL_smul_apply]
    change z (k + 2 + 2 + 2) = z (k + 2)
    rw [show k + 2 + 2 + 2 = k + 2 by fin_cases k <;> rfl]
  have h : involutionPGL z * involutionPGL z * involutionPGL z = involutionPGL z :=
    (existsUnique_pgl_swap z).unique h3 (existsUnique_pgl_swap z).choose_spec.1
  calc involutionPGL z * involutionPGL z
      = (involutionPGL z * involutionPGL z * involutionPGL z) * (involutionPGL z)⁻¹ := by group
    _ = involutionPGL z * (involutionPGL z)⁻¹ := by rw [h]
    _ = 1 := mul_inv_cancel _

/-- The opposite-corner swap `involutionPGL z` is nontrivial. -/
theorem involutionPGL_ne_one (z : Fin 4 ↪ OnePoint ℂ) : involutionPGL z ≠ 1 := fun h => by
  have h0 := involutionPGL_smul_apply z 0
  rw [h, one_smul] at h0
  exact z.injective.ne (by decide : (0 : Fin 4) ≠ 2) h0

private lemma exists_psl_toPGL_eq (g : PGL(2, ℂ)) :
    ∃ s : PSL(2, ℂ), Matrix.ProjectiveSpecialLinearGroup.toPGL s = g := by
  obtain ⟨M, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  obtain ⟨s, u, hs⟩ := Matrix.GeneralLinearGroup.exists_toGL_mul_scalar_eq_of_roots M (fun r => by
    obtain ⟨k, hk⟩ := complex_exists_sq (r : ℂ)
    exact ⟨Units.mk0 k (fun h => r.ne_zero (by rw [← hk, h, zero_pow two_ne_zero])), Units.ext hk⟩)
  refine ⟨(s : PSL(2, ℂ)), eq_of_smul_eq_smul (α := OnePoint ℂ) fun w => ?_⟩
  rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_smul, OnePoint.pslMk_smul, OnePoint.pglMk_smul,
    ← hs, mul_smul, TauCeti.scalar_smul_onePoint_eq_self]

/-- Lift of `involutionPGL z` to `PSL(2, ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable def involutionPSL (z : Fin 4 ↪ OnePoint ℂ) : PSL(2, ℂ) :=
  (exists_psl_toPGL_eq (involutionPGL z)).choose

@[simp]
theorem involutionPSL_toPGL (z : Fin 4 ↪ OnePoint ℂ) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (involutionPSL z) = involutionPGL z :=
  (exists_psl_toPGL_eq (involutionPGL z)).choose_spec

@[simp]
theorem involutionPSL_smul_apply (z : Fin 4 ↪ OnePoint ℂ) (k : Fin 4) :
    involutionPSL z • z k = z (k + 2) := by
  rw [← Matrix.ProjectiveSpecialLinearGroup.toPGL_smul, involutionPSL_toPGL,
    involutionPGL_smul_apply]

@[simp]
theorem involutionPSL_sq_eq_one (z : Fin 4 ↪ OnePoint ℂ) :
    involutionPSL z * involutionPSL z = 1 :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (by simp)

/-- Embedding of an injective polygon `Q : Polygon ℂ 4` into `OnePoint ℂ`. -/
@[expose, nolint defsWithUnderscore]
def polygonEmb {Q : Polygon ℂ 4} (hQ : Function.Injective Q) : Fin 4 ↪ OnePoint ℂ :=
  ⟨fun k => (Q k : OnePoint ℂ), fun _ _ h => hQ (OnePoint.coe_eq_coe.mp h)⟩

@[simp]
theorem polygonEmb_apply {Q : Polygon ℂ 4} (hQ : Function.Injective Q) (k : Fin 4) :
    polygonEmb hQ k = (Q k : OnePoint ℂ) := rfl

/-- `involutionPGL (polygonEmb hQ)` agrees with the projective image of `involutionGL hQ`. -/
theorem involutionPGL_eq_mk_involutionGL {Q : Polygon ℂ 4} (hQ : Function.Injective Q) :
    involutionPGL (polygonEmb hQ) = ProjGenLinGroup.mk (involutionGL hQ) := by
  refine (involutionPGL_unique fun k => ?_).symm
  simp only [OnePoint.pglMk_smul, polygonEmb_apply, involutionGL_smul_vertex]

/-- Characterization of finite fixed points of `involutionGL hQ`. -/
theorem involutionGL_smul_coe_eq_self_iff {Q : Polygon ℂ 4} (hQ : Function.Injective Q) (v : ℂ) :
    involutionGL hQ • (v : OnePoint ℂ) = v ↔
      ((Q 1 - Q 2) + (Q 3 - Q 0)) * v ^ 2 -
        2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * v +
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) = 0 := by
  set M := involutionMatrix Q
  have hM00 : M 0 0 = Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2) := rfl
  have hM01 : M 0 1 = -(Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) := rfl
  have hM10 : M 1 0 = (Q 1 - Q 2) + (Q 3 - Q 0) := rfl
  have hM11 : M 1 1 = -(Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) := by
    rw [← hM00]; exact involutionMatrix_one_one_eq_neg_zero_zero Q
  have hquad_eq : M 1 0 * v ^ 2 + (M 1 1 - M 0 0) * v - M 0 1 =
      ((Q 1 - Q 2) + (Q 3 - Q 0)) * v ^ 2 -
        2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * v +
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) := by
    rw [hM00, hM01, hM10, hM11]; ring
  rw [← hquad_eq]
  have hm_eq := involutionGL_coe hQ
  by_cases hden : M 1 0 * v + M 1 1 = 0
  · have hinf : involutionGL hQ • (v : OnePoint ℂ) = ∞ := by
      rw [OnePoint.smul_some_eq_infty_iff, hm_eq]; exact hden
    refine ⟨fun h => absurd h (hinf ▸ OnePoint.infty_ne_coe v), fun hq => absurd (by
      rw [Matrix.det_fin_two]
      change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0
      have h11 : M 1 1 = -M 1 0 * v := by linear_combination hden
      have h01 : M 0 1 = -(M 0 0 * v) := by linear_combination -hq + v * hden
      rw [h11, h01]; ring) (involutionMatrix_det_ne_zero hQ)⟩
  · rw [OnePoint.smul_some_eq_ite, ite_eq_right (by simpa [hm_eq] using hden), hm_eq,
      OnePoint.coe_eq_coe, div_eq_iff hden]
    constructor <;> intro h <;> linear_combination -h

/-- `∞` is a fixed point of `involutionGL hQ` iff `Q` is a parallelogram. -/
theorem involutionGL_smul_infty_eq_infty_iff {Q : Polygon ℂ 4} (hQ : Function.Injective Q) :
    involutionGL hQ • (∞ : OnePoint ℂ) = ∞ ↔ IsParallelogram Q := by
  rw [OnePoint.smul_infty_eq_self_iff, involutionGL_coe, involutionMatrix_def]
  simp only [Matrix.of_apply, isParallelogram_def]
  constructor <;> intro h <;> linear_combination -h

/-- Every nontrivial involution `σ ∈ PGL(2, ℂ)` has exactly two distinct fixed points. -/
theorem exists_two_fixedPoints_involutionPGL (z : Fin 4 ↪ OnePoint ℂ) :
    ∃ w₁ w₂ : OnePoint ℂ, w₁ ≠ w₂ ∧
      ∀ w : OnePoint ℂ, involutionPGL z • w = w ↔ w = w₁ ∨ w = w₂ := by
  obtain ⟨g, hg0, hg1, hg2⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty
    (z.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (z.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (z.injective.ne (by decide : (1 : Fin 4) ≠ 2))
  obtain ⟨t, ht⟩ : ∃ t : ℂ, g • z 3 = (t : OnePoint ℂ) := by
    induction h : g • z 3 using OnePoint.rec with
    | infty =>
      exact absurd ((MulAction.injective g) (h.trans hg2.symm)) (z.injective.ne (by decide))
    | coe t => exact ⟨t, rfl⟩
  have ht0 : t ≠ 0 := fun h0 =>
    z.injective.ne (by decide : (3 : Fin 4) ≠ 0)
      ((MulAction.injective g) (ht.trans (by rw [h0, ← hg0])))
  have hdet : (mat2 0 t 1 0).det ≠ 0 := by rw [mat2_det]; simpa using ht0
  let M : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero (mat2 0 t 1 0) hdet
  let τ : PGL(2, ℂ) := ProjGenLinGroup.mk M
  have hM_coe : (M : Matrix (Fin 2) (Fin 2) ℂ) = mat2 0 t 1 0 :=
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _
  have hτ_0 : τ • ((0 : ℂ) : OnePoint ℂ) = ∞ := by
    rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_infty_iff, hM_coe]; simp
  have hτ_inf : τ • (∞ : OnePoint ℂ) = (0 : ℂ) := by
    rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite, ite_eq_right (by simp [hM_coe])]
    simp [hM_coe]
  have hτ_coe : ∀ {x : ℂ}, x ≠ 0 → τ • (x : OnePoint ℂ) = ((t / x : ℂ) : OnePoint ℂ) :=
    fun {x} hx => by
      rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite,
        ite_eq_right (by simpa [hM_coe] using hx)]
      simp [hM_coe]
  have hconj : g⁻¹ * τ * g = involutionPGL z := by
    refine involutionPGL_unique fun k => ?_
    rw [mul_smul, mul_smul]
    fin_cases k
    · change g⁻¹ • (τ • (g • z 0)) = z 2
      rw [hg0, hτ_0, ← hg2, inv_smul_smul]
    · change g⁻¹ • (τ • (g • z 1)) = z 3
      rw [hg1, hτ_coe one_ne_zero, div_one, ← ht, inv_smul_smul]
    · change g⁻¹ • (τ • (g • z 2)) = z 0
      rw [hg2, hτ_inf, ← hg0, inv_smul_smul]
    · change g⁻¹ • (τ • (g • z 3)) = z 1
      rw [ht, hτ_coe ht0, div_self ht0, ← hg1, inv_smul_smul]
  obtain ⟨r, hr⟩ := complex_exists_sq t
  have hr0 : r ≠ 0 := fun h0 => ht0 (by rw [← hr, h0, zero_pow two_ne_zero])
  refine ⟨g⁻¹ • (r : OnePoint ℂ), g⁻¹ • ((-r : ℂ) : OnePoint ℂ), fun h => hr0 (by
    have h1 := OnePoint.coe_eq_coe.mp ((MulAction.injective g⁻¹) h)
    linear_combination h1 / 2), fun w => ?_⟩
  rw [← hconj, mul_smul, mul_smul, inv_smul_eq_iff]
  have hgw : ∀ x : OnePoint ℂ, τ • x = x ↔ x = (r : OnePoint ℂ) ∨ x = ((-r : ℂ) : OnePoint ℂ) := by
    intro x; induction x using OnePoint.rec with
    | infty => simp [hτ_inf, OnePoint.coe_ne_infty, OnePoint.infty_ne_coe]
    | coe y =>
      by_cases hy : y = 0
      · subst hy
        simp only [hτ_0, OnePoint.infty_ne_coe, OnePoint.coe_eq_coe, false_iff, not_or]
        exact ⟨hr0.symm, fun h => hr0 (by linear_combination h)⟩
      · rw [hτ_coe hy, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe,
          div_eq_iff hy, ← sq]
        have hfac : y ^ 2 = r ^ 2 ↔ (y - r) * (y + r) = 0 := by
          constructor <;> intro h <;> linear_combination h
        rw [← hr, eq_comm (a := r ^ 2), hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  rw [hgw (g • w), eq_inv_smul_iff, eq_inv_smul_iff, eq_comm (a := g • w), eq_comm (a := g • w)]

/-- Two distinct fixed points for the `GL(2, ℂ)` action of `involutionGL hQ`. -/
theorem exists_two_fixedPoints_involutionGL {Q : Polygon ℂ 4} (hQ : Function.Injective Q) :
    ∃ w₁ w₂ : OnePoint ℂ, w₁ ≠ w₂ ∧
      ∀ w : OnePoint ℂ, involutionGL hQ • w = w ↔ w = w₁ ∨ w = w₂ := by
  simpa [involutionPGL_eq_mk_involutionGL hQ, OnePoint.pglMk_smul] using
    exists_two_fixedPoints_involutionPGL (polygonEmb hQ)

end Papers.arxiv_2609_00917
