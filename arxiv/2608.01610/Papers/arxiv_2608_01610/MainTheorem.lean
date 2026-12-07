module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fried, "Conjugation invariants
   determine the metacommutation permutation only up to relabelling", arXiv:2608.01610 (v2),
   https://arxiv.org/abs/2608.01610v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Papers.arxiv_2608_01610.MatrixModel

/-!
# Main Conjugation-Invariance Obstruction and Trivial Centralizer

This module formalizes Lemma 4 (trivial centralizer of the Hurwitz unit image in
`PGL(2, ZMod p)`), Theorem 1 (conjugation-invariance characterization of trivial metacommutation
and non-determination by conjugation invariants), and Remark 5 (exactness of the unit-conjugacy
residue), under standard Lean axioms.

## Main declarations

* `unit_eq_one_or_neg_one_of_modPEq_intCast`, `frameUnitPGL_eq_iff`,
  `frameUnitPGL_eq_one_iff`, `mem_kleinFour_of_commute_unitI_unitJ`,
  `eq_one_of_commute_range_frameUnitPGL`, `centralizer_range_frameUnitPGL_eq_bot`:
  faithfulness modulo `±1` of `frameUnitPGL`, the Klein four-group relations and cyclic `unitRho`
  conjugation, and triviality of the centralizer of the image of `HurwitzQuaternionˣ` in
  `PGL(2, ZMod p)`.
* `piQPerm_eq_iff_framePGL_eq`, `forall_piQPerm_conj_eq_iff_piQPerm_eq_one`,
  `piQPerm_eq_one_iff_exists_modPEq_intCast`, `forall_piQPerm_conj_eq_iff_exists_modPEq_intCast`,
  `tfae_piQPerm_conj_invariant`, `theorem_A_tfae`, `theorem_A_not_function_of_conjInvariant`,
  `exists_unit_conj_piQPerm_ne_of_ne_one`, `piQPerm_unitConjOrbit_eq_rhoPerm_conjOrbit`:
  equivalence of conjugation invariance of `piQPerm p Q`, triviality `piQPerm p Q = 1`, and scalar
  congruence modulo `p`, impossibility of recovering `piQPerm` from any conjugation invariant, and
  the unit-conjugacy residue identity.

## Source correspondence

* `metacommutation_note.tex` (`arXiv:2608.01610v2`):
  * Section 1: `theorem_A_tfae`, `theorem_A_not_function_of_conjInvariant`,
    `exists_unit_conj_piQPerm_ne_of_ne_one`.
  * Section 2:
    * Lemma 4: `unit_eq_one_or_neg_one_of_modPEq_intCast`,
      `frameUnitPGL_eq_iff`, `frameUnitPGL_eq_one_iff`, `mem_kleinFour_of_commute_unitI_unitJ`,
      `eq_one_of_commute_range_frameUnitPGL`, `centralizer_range_frameUnitPGL_eq_bot`.
    * Remark 5: `piQPerm_unitConjOrbit_eq_rhoPerm_conjOrbit`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion MatrixGroups LinearAlgebra.Projectivization Papers.arxiv_2608_01610
open HurwitzQuaternion

namespace Papers.arxiv_2608_01610

/-! ### Part 1: Trivial Centralizer of the Hurwitz Unit Image (Lemma 4) -/

private lemma int_sq_le_four_and_prime_dvd_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {x : ℤ} (hx_dvd : (p : ℤ) ∣ x) (hx_sq : x ^ 2 ≤ 4) : x = 0 := by
  obtain ⟨k, rfl⟩ := hx_dvd
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hp9 : (9 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have hk_sq : k ^ 2 = 0 := by nlinarith [sq_nonneg k]
  simp [sq_eq_zero_iff.mp hk_sq]

/-- Any Hurwitz unit congruent to an integer modulo an odd prime `p` is `1` or `-1`. -/
theorem unit_eq_one_or_neg_one_of_modPEq_intCast {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (u : HurwitzQuaternionˣ) {n : ℤ}
    (h : ModPEq p (u : HurwitzQuaternion) (n : HurwitzQuaternion)) : u = 1 ∨ u = -1 := by
  have hu_norm : (u : HurwitzQuaternion).normSq = 1 :=
    (isUnit_iff_normSq_eq_one (u : HurwitzQuaternion)).mp u.isUnit
  have h4 := four_mul_normSq (u : HurwitzQuaternion)
  rw [hu_norm, mul_one] at h4
  have hnn_a := sq_nonneg (2 * (u : HurwitzQuaternion).a + (u : HurwitzQuaternion).d)
  have hnn_b := sq_nonneg (2 * (u : HurwitzQuaternion).b + (u : HurwitzQuaternion).d)
  have hnn_c := sq_nonneg (2 * (u : HurwitzQuaternion).c + (u : HurwitzQuaternion).d)
  have hnn_d := sq_nonneg (u : HurwitzQuaternion).d
  rw [modPEq_def, coordDvd_def] at h
  obtain ⟨_, hb, hc, hd⟩ := h
  simp only [b_sub, c_sub, d_sub, b_intCast, c_intCast, d_intCast, sub_zero] at hb hc hd
  have hd0 : (u : HurwitzQuaternion).d = 0 :=
    int_sq_le_four_and_prime_dvd_eq_zero hp hp2 hd (by linarith)
  rw [hd0, add_zero, add_zero, add_zero] at h4
  have h4' : (2 * (u : HurwitzQuaternion).a) ^ 2 + (2 * (u : HurwitzQuaternion).b) ^ 2 +
      (2 * (u : HurwitzQuaternion).c) ^ 2 = 4 := by linarith
  have hb0 : (u : HurwitzQuaternion).b = 0 :=
    int_sq_le_four_and_prime_dvd_eq_zero hp hp2 hb (by
      have := sq_nonneg (2 * (u : HurwitzQuaternion).a)
      have := sq_nonneg (2 * (u : HurwitzQuaternion).c)
      have h4b : (2 * (u : HurwitzQuaternion).b) ^ 2 ≤ 4 := by linarith
      nlinarith)
  have hc0 : (u : HurwitzQuaternion).c = 0 :=
    int_sq_le_four_and_prime_dvd_eq_zero hp hp2 hc (by
      have := sq_nonneg (2 * (u : HurwitzQuaternion).a)
      have := sq_nonneg (2 * (u : HurwitzQuaternion).b)
      have h4c : (2 * (u : HurwitzQuaternion).c) ^ 2 ≤ 4 := by linarith
      nlinarith)
  rw [hb0, hc0] at h4'
  have ha_sq : (u : HurwitzQuaternion).a ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.mp ha_sq with ha1 | ha_neg1
  · left; exact Units.ext (by ext <;> simp [ha1, hb0, hc0, hd0])
  · right; exact Units.ext (by ext <;> simp [ha_neg1, hb0, hc0, hd0])

private lemma frameUnitPGL_neg {p : ℕ} (φ : Frame p) (u : HurwitzQuaternionˣ) :
    frameUnitPGL φ (-u) = frameUnitPGL φ u := by
  have hneg : (-u : HurwitzQuaternionˣ) = (-1 : HurwitzQuaternionˣ) * u :=
    Units.ext (by simp [Units.val_neg])
  have hneg1 : frameUnitGL φ (-1) = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
    apply Units.ext
    rw [coe_frameUnitGL, Units.val_neg, Units.val_one, frameEval_neg, frameEval_one,
      Matrix.GeneralLinearGroup.coe_scalar]
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hneg, map_mul, frameUnitPGL_apply, hneg1, Matrix.ProjGenLinGroup.mk_scalar, one_mul]

/-- An element of `HurwitzQuaternionˣ` maps to `1` in `PGL(2, ZMod p)` iff it is `1` or `-1`. -/
theorem frameUnitPGL_eq_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (u : HurwitzQuaternionˣ) : frameUnitPGL φ u = 1 ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro h
    rw [frameUnitPGL_apply, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at h
    obtain ⟨c, hc⟩ := h
    have hmat : frameEval φ (u : HurwitzQuaternion) =
        algebraMap (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p) := by
      rw [← coe_frameUnitGL φ u, ← hc, Matrix.GeneralLinearGroup.coe_scalar]
      ext i j; by_cases hij : i = j <;>
        simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, hij]
    have hmod : (Ideal.Quotient.mk _ (u : HurwitzQuaternion) : HurwitzMod p) =
        algebraMap (ZMod p) (HurwitzMod p) (c : ZMod p) :=
      φ.injective (by rw [← frameEval_def, hmat, φ.commutes])
    obtain ⟨n, hn⟩ := (exists_modPEq_intCast_iff_quotient (p := p) (u : HurwitzQuaternion)).mpr
      ⟨(c : ZMod p), hmod⟩
    exact unit_eq_one_or_neg_one_of_modPEq_intCast Fact.out hp2 u hn
  · rintro (rfl | rfl)
    · exact map_one _
    · rw [frameUnitPGL_neg, map_one]

/-- Two Hurwitz units have the same image under `frameUnitPGL` iff they agree up to `±1`. -/
theorem frameUnitPGL_eq_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (u v : HurwitzQuaternionˣ) :
    frameUnitPGL φ u = frameUnitPGL φ v ↔ u = v ∨ u = -v := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, frameUnitPGL_eq_one_iff hp2]
  constructor
  · rintro (h | h)
    · left; exact eq_of_mul_inv_eq_one h
    · right; apply Units.ext
      calc (u : HurwitzQuaternion)
          = ((u * v⁻¹ : HurwitzQuaternionˣ) : HurwitzQuaternion) * v := by simp
        _ = ((-1 : HurwitzQuaternionˣ) : HurwitzQuaternion) * v := by rw [h]
        _ = (-v : HurwitzQuaternionˣ) := by simp [Units.val_neg]
  · rintro (rfl | rfl)
    · left; simp
    · right; apply Units.ext; simp [Units.val_neg]

private lemma hurwitz_one_ne_neg_one : (1 : HurwitzQuaternionˣ) ≠ -1 := by
  intro h
  have ht := congrArg (fun x : HurwitzQuaternionˣ ↦ tr (x : HurwitzQuaternion)) h
  rw [Units.val_one, Units.val_neg, Units.val_one, tr_neg, tr_one] at ht
  omega

private lemma ne_one_and_ne_neg_one_of_sq_eq_neg_one {u : HurwitzQuaternionˣ}
    (hu : u ^ 2 = -1) : u ≠ 1 ∧ u ≠ -1 := by
  refine ⟨fun h ↦ hurwitz_one_ne_neg_one ?_, fun h ↦ hurwitz_one_ne_neg_one ?_⟩
  · calc (1 : HurwitzQuaternionˣ) = 1 ^ 2 := by simp
      _ = u ^ 2 := by rw [h]
      _ = -1 := hu
  · calc (1 : HurwitzQuaternionˣ) = (-1) ^ 2 := by simp
      _ = u ^ 2 := by rw [h]
      _ = -1 := hu

private lemma unitI_sq : unitI ^ 2 = -1 := Units.ext (by simp [Units.val_neg, qI_sq])
private lemma unitJ_sq : unitJ ^ 2 = -1 := Units.ext (by simp [Units.val_neg, qJ_sq])
private lemma unitK_sq : unitK ^ 2 = -1 := Units.ext (by simp [Units.val_neg, qK_sq])
private lemma unitI_mul_unitJ : unitI * unitJ = unitK := Units.ext (by simp)
private lemma unitJ_mul_unitI : unitJ * unitI = -unitK := Units.ext (by simp [Units.val_neg])
private lemma unitRho_conj_unitI : unitRho * unitI * unitRho⁻¹ = unitJ :=
  Units.ext (by simpa using unitRho_conj_qI)
private lemma unitRho_conj_unitJ : unitRho * unitJ * unitRho⁻¹ = unitK :=
  Units.ext (by simpa using unitRho_conj_qJ)
private lemma unitRho_conj_unitK : unitRho * unitK * unitRho⁻¹ = unitI :=
  Units.ext (by simpa using unitRho_conj_qK)

private lemma unitI_ne_one_or_neg_one : unitI ≠ 1 ∧ unitI ≠ -1 :=
  ne_one_and_ne_neg_one_of_sq_eq_neg_one unitI_sq

private lemma unitJ_ne_one_or_neg_one : unitJ ≠ 1 ∧ unitJ ≠ -1 :=
  ne_one_and_ne_neg_one_of_sq_eq_neg_one unitJ_sq

private lemma unitK_ne_one_or_neg_one : unitK ≠ 1 ∧ unitK ≠ -1 :=
  ne_one_and_ne_neg_one_of_sq_eq_neg_one unitK_sq

private lemma unitI_ne_pm_unitJ : unitI ≠ unitJ ∧ unitI ≠ -unitJ := by
  refine ⟨fun h ↦ unitK_ne_one_or_neg_one.2 ?_, fun h ↦ unitK_ne_one_or_neg_one.2 ?_⟩
  · calc unitK = unitI * unitJ := unitI_mul_unitJ.symm
      _ = unitJ ^ 2 := by rw [h, sq]
      _ = -1 := unitJ_sq
  · have hneg : -unitK = 1 := by
      calc -unitK = unitJ * unitI := unitJ_mul_unitI.symm
        _ = unitJ * (-unitJ) := by rw [h]
        _ = -(unitJ ^ 2) := by rw [mul_neg, sq]
        _ = 1 := by rw [unitJ_sq, neg_neg]
    exact neg_inj.mp (by rw [hneg, neg_neg])

private lemma unitI_ne_pm_unitK : unitI ≠ unitK ∧ unitI ≠ -unitK := by
  refine ⟨fun h ↦ unitJ_ne_one_or_neg_one.1 ?_, fun h ↦ unitJ_ne_one_or_neg_one.2 ?_⟩
  · have hneg : -unitJ = -1 := by
      calc -unitJ = (unitI ^ 2) * unitJ := by rw [unitI_sq, neg_one_mul]
        _ = unitI * (unitI * unitJ) := by rw [sq, mul_assoc]
        _ = unitI * unitK := by rw [unitI_mul_unitJ]
        _ = unitI ^ 2 := by rw [← h, sq]
        _ = -1 := unitI_sq
    exact neg_inj.mp hneg
  · have hk : unitK = -unitI := (neg_eq_iff_eq_neg.mpr h).symm
    have hneg : -unitJ = 1 := by
      calc -unitJ = (unitI ^ 2) * unitJ := by rw [unitI_sq, neg_one_mul]
        _ = unitI * (unitI * unitJ) := by rw [sq, mul_assoc]
        _ = unitI * unitK := by rw [unitI_mul_unitJ]
        _ = unitI * (-unitI) := by rw [hk]
        _ = -(unitI ^ 2) := by rw [mul_neg, sq]
        _ = 1 := by rw [unitI_sq, neg_neg]
    exact neg_inj.mp (by rw [hneg, neg_neg])

private lemma unitJ_ne_pm_unitK : unitJ ≠ unitK ∧ unitJ ≠ -unitK := by
  refine ⟨fun h ↦ unitI_ne_one_or_neg_one.1 ?_, fun h ↦ unitI_ne_one_or_neg_one.2 ?_⟩
  · calc unitI = -(unitI * (-1)) := by simp
      _ = -(unitI * unitJ ^ 2) := by rw [unitJ_sq]
      _ = -((unitI * unitJ) * unitJ) := by rw [sq, mul_assoc]
      _ = -(unitK * unitJ) := by rw [unitI_mul_unitJ]
      _ = -(unitJ ^ 2) := by rw [← h, sq]
      _ = 1 := by rw [unitJ_sq, neg_neg]
  · have hk : unitK = -unitJ := (neg_eq_iff_eq_neg.mpr h).symm
    calc unitI = -(unitI * (-1)) := by simp
      _ = -(unitI * unitJ ^ 2) := by rw [unitJ_sq]
      _ = -((unitI * unitJ) * unitJ) := by rw [sq, mul_assoc]
      _ = -(unitK * unitJ) := by rw [unitI_mul_unitJ]
      _ = -((-unitJ) * unitJ) := by rw [hk]
      _ = unitJ ^ 2 := by rw [neg_mul, neg_neg, sq]
      _ = -1 := unitJ_sq

/-- The image of `unitI` in `PGL(2, ZMod p)` is nontrivial. -/
theorem frameUnitPGL_unitI_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    frameUnitPGL φ unitI ≠ 1 := by
  rw [Ne, frameUnitPGL_eq_one_iff hp2]
  rintro (h | h) <;> exact absurd h (by simp [unitI_ne_one_or_neg_one])

/-- The image of `unitJ` in `PGL(2, ZMod p)` is nontrivial. -/
theorem frameUnitPGL_unitJ_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    frameUnitPGL φ unitJ ≠ 1 := by
  rw [Ne, frameUnitPGL_eq_one_iff hp2]
  rintro (h | h) <;> exact absurd h (by simp [unitJ_ne_one_or_neg_one])

/-- The image of `unitK` in `PGL(2, ZMod p)` is nontrivial. -/
theorem frameUnitPGL_unitK_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    frameUnitPGL φ unitK ≠ 1 := by
  rw [Ne, frameUnitPGL_eq_one_iff hp2]
  rintro (h | h) <;> exact absurd h (by simp [unitK_ne_one_or_neg_one])

/-- The images of `unitI` and `unitJ` in `PGL(2, ZMod p)` are distinct. -/
theorem frameUnitPGL_unitI_ne_unitJ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    frameUnitPGL φ unitI ≠ frameUnitPGL φ unitJ := by
  rw [Ne, frameUnitPGL_eq_iff hp2]
  rintro (h | h) <;> exact absurd h (by simp [unitI_ne_pm_unitJ])

/-- The images of `unitI` and `unitK` in `PGL(2, ZMod p)` are distinct. -/
theorem frameUnitPGL_unitI_ne_unitK {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    frameUnitPGL φ unitI ≠ frameUnitPGL φ unitK := by
  rw [Ne, frameUnitPGL_eq_iff hp2]
  rintro (h | h) <;> exact absurd h (by simp [unitI_ne_pm_unitK])

/-- The images of `unitJ` and `unitK` in `PGL(2, ZMod p)` are distinct. -/
theorem frameUnitPGL_unitJ_ne_unitK {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    frameUnitPGL φ unitJ ≠ frameUnitPGL φ unitK := by
  rw [Ne, frameUnitPGL_eq_iff hp2]
  rintro (h | h) <;> exact absurd h (by simp [unitJ_ne_pm_unitK])

/-- The image of `unitI` in `PGL(2, ZMod p)` has order `2`. -/
theorem frameUnitPGL_unitI_sq {p : ℕ} (φ : Frame p) : (frameUnitPGL φ unitI) ^ 2 = 1 := by
  rw [← map_pow, unitI_sq, frameUnitPGL_neg, map_one]

/-- The image of `unitJ` in `PGL(2, ZMod p)` has order `2`. -/
theorem frameUnitPGL_unitJ_sq {p : ℕ} (φ : Frame p) : (frameUnitPGL φ unitJ) ^ 2 = 1 := by
  rw [← map_pow, unitJ_sq, frameUnitPGL_neg, map_one]

/-- The image of `unitK` in `PGL(2, ZMod p)` has order `2`. -/
theorem frameUnitPGL_unitK_sq {p : ℕ} (φ : Frame p) : (frameUnitPGL φ unitK) ^ 2 = 1 := by
  rw [← map_pow, unitK_sq, frameUnitPGL_neg, map_one]

/-- The product of the images of `unitI` and `unitJ` in `PGL(2, ZMod p)` is the image of
`unitK`. -/
theorem frameUnitPGL_unitI_mul_unitJ {p : ℕ} (φ : Frame p) :
    frameUnitPGL φ unitI * frameUnitPGL φ unitJ = frameUnitPGL φ unitK := by
  rw [← map_mul, unitI_mul_unitJ]

/-- The images of `unitI` and `unitJ` in `PGL(2, ZMod p)` commute. -/
theorem commute_frameUnitPGL_unitI_unitJ {p : ℕ} (φ : Frame p) :
    Commute (frameUnitPGL φ unitI) (frameUnitPGL φ unitJ) := by
  change frameUnitPGL φ unitI * frameUnitPGL φ unitJ = frameUnitPGL φ unitJ * frameUnitPGL φ unitI
  rw [← map_mul, ← map_mul, unitI_mul_unitJ, unitJ_mul_unitI, frameUnitPGL_neg]

/-- The images of `unitI` and `unitK` in `PGL(2, ZMod p)` commute. -/
theorem commute_frameUnitPGL_unitI_unitK {p : ℕ} (φ : Frame p) :
    Commute (frameUnitPGL φ unitI) (frameUnitPGL φ unitK) := by
  rw [← frameUnitPGL_unitI_mul_unitJ]
  exact Commute.mul_right (Commute.refl _) (commute_frameUnitPGL_unitI_unitJ φ)

/-- The images of `unitJ` and `unitK` in `PGL(2, ZMod p)` commute. -/
theorem commute_frameUnitPGL_unitJ_unitK {p : ℕ} (φ : Frame p) :
    Commute (frameUnitPGL φ unitJ) (frameUnitPGL φ unitK) := by
  rw [← frameUnitPGL_unitI_mul_unitJ]
  exact Commute.mul_right (commute_frameUnitPGL_unitI_unitJ φ).symm (Commute.refl _)

/-- Conjugating the image of `unitI` by the image of `unitRho` yields the image of `unitJ`. -/
theorem frameUnitPGL_unitRho_conj_unitI {p : ℕ} (φ : Frame p) :
    frameUnitPGL φ unitRho * frameUnitPGL φ unitI * (frameUnitPGL φ unitRho)⁻¹ =
      frameUnitPGL φ unitJ := by
  rw [← map_inv, ← map_mul, ← map_mul, unitRho_conj_unitI]

/-- Conjugating the image of `unitJ` by the image of `unitRho` yields the image of `unitK`. -/
theorem frameUnitPGL_unitRho_conj_unitJ {p : ℕ} (φ : Frame p) :
    frameUnitPGL φ unitRho * frameUnitPGL φ unitJ * (frameUnitPGL φ unitRho)⁻¹ =
      frameUnitPGL φ unitK := by
  rw [← map_inv, ← map_mul, ← map_mul, unitRho_conj_unitJ]

/-- Conjugating the image of `unitK` by the image of `unitRho` yields the image of `unitI`. -/
theorem frameUnitPGL_unitRho_conj_unitK {p : ℕ} (φ : Frame p) :
    frameUnitPGL φ unitRho * frameUnitPGL φ unitK * (frameUnitPGL φ unitRho)⁻¹ =
      frameUnitPGL φ unitI := by
  rw [← map_inv, ← map_mul, ← map_mul, unitRho_conj_unitK]

private lemma quaternion_scalar_of_commute_i_j {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {r : ℍ[ZMod p]} (hi : r * modPHom hp2 qI = modPHom hp2 qI * r)
    (hj : r * modPHom hp2 qJ = modPHom hp2 qJ * r) :
    r = r.re • (1 : ℍ[ZMod p]) := by
  have h2 := zmod_two_ne_zero hp2
  have hI_val : modPHom hp2 qI = ⟨0, 1, 0, 0⟩ := by
    change modPHom hp2 ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩
    ext <;> simp [modPHom_apply]
  have hJ_val : modPHom hp2 qJ = ⟨0, 0, 1, 0⟩ := by
    change modPHom hp2 ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩
    ext <;> simp [modPHom_apply]
  rw [hI_val] at hi
  rw [hJ_val] at hj
  have hij := congrArg QuaternionAlgebra.imJ hi
  have hik := congrArg QuaternionAlgebra.imK hi
  have hjk := congrArg QuaternionAlgebra.imK hj
  simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at hij hik hjk
  have h2k : 2 * r.imK = 0 := by linear_combination hij
  have h2j : 2 * r.imJ = 0 := by linear_combination -hik
  have h2i : 2 * r.imI = 0 := by linear_combination hjk
  have hj0 : r.imJ = 0 := (mul_eq_zero.mp h2j).resolve_left h2
  have hk0 : r.imK = 0 := (mul_eq_zero.mp h2k).resolve_left h2
  have hi0 : r.imI = 0 := (mul_eq_zero.mp h2i).resolve_left h2
  ext <;> simp [hi0, hj0, hk0]

private lemma smul_comm_sq_eq_one {p : ℕ} [Fact p.Prime] {q qInv x : ℍ[ZMod p]}
    (hq : q * qInv = 1) (hx : x * x = -1) {a : ZMod p} (hqx : q * x = a • (x * q)) :
    a ^ 2 = 1 := by
  have hneg : -q = -(a ^ 2 • q) := by
    calc -q = q * (-1 : ℍ[ZMod p]) := by simp
      _ = (q * x) * x := by rw [← hx, mul_assoc]
      _ = (a • (x * q)) * x := by rw [hqx]
      _ = a • (x * (q * x)) := by rw [smul_mul_assoc, mul_assoc]
      _ = a • (x * (a • (x * q))) := by rw [hqx]
      _ = (a * a) • ((x * x) * q) := by rw [mul_smul_comm, smul_smul, mul_assoc]
      _ = -(a ^ 2 • q) := by rw [hx, neg_one_mul, smul_neg, sq]
  have hq_eq : q = a ^ 2 • q := neg_inj.mp hneg
  have h1 : (1 : ℍ[ZMod p]) = a ^ 2 • 1 := by
    calc (1 : ℍ[ZMod p]) = q * qInv := hq.symm
      _ = (a ^ 2 • q) * qInv := by conv_lhs => rw [hq_eq]
      _ = a ^ 2 • (q * qInv) := smul_mul_assoc _ _ _
      _ = a ^ 2 • 1 := by rw [hq]
  simpa using (congrArg QuaternionAlgebra.re h1).symm

private lemma frameUnitPGL_eq_of_quat_eq_smul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {G : GL (Fin 2) (ZMod p)} {u : HurwitzQuaternionˣ} {c : ZMod p}
    (hq : (φ.toQuatAlgEquiv hp2).symm G.1 = c • modPHom hp2 (u : HurwitzQuaternion)) :
    Matrix.ProjGenLinGroup.mk G = frameUnitPGL φ u := by
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hq
    have hG0 : G.1 = 0 := by
      simpa only [AlgEquiv.apply_symm_apply, map_zero] using congrArg (φ.toQuatAlgEquiv hp2) hq
    exact G.det_ne_zero (by rw [hG0, Matrix.det_zero])
  have hmat : G.1 = (frameUnitGL φ u).1 *
      (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc0)).1 := by
    have hφ := congrArg (φ.toQuatAlgEquiv hp2) hq
    rw [AlgEquiv.apply_symm_apply, map_smul, ← frameEval_eq_toQuatAlgEquiv hp2 φ,
      ← coe_frameUnitGL φ u] at hφ
    rw [hφ, Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hGL : G = frameUnitGL φ u *
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc0) := Units.ext hmat
  rw [hGL, map_mul, Matrix.ProjGenLinGroup.mk_scalar, mul_one, frameUnitPGL_apply]

private lemma matrix_mul_scalar {p : ℕ} (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (r : ZMod p) :
    M * Matrix.scalar (Fin 2) r = r • M := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

private lemma extract_comm_sign {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {G : GL (Fin 2) (ZMod p)} (u : HurwitzQuaternionˣ)
    (hu : (u : HurwitzQuaternion) ^ 2 = -1)
    (hcomm : Commute (Matrix.ProjGenLinGroup.mk G) (frameUnitPGL φ u)) :
    ∃ a : ZMod p, (a = 1 ∨ a = -1) ∧
      (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 (u : HurwitzQuaternion) =
        a • (modPHom hp2 (u : HurwitzQuaternion) * (φ.toQuatAlgEquiv hp2).symm G.1) := by
  have hmk : Matrix.ProjGenLinGroup.mk (G * frameUnitGL φ u) =
      Matrix.ProjGenLinGroup.mk (frameUnitGL φ u * G) := by
    simpa only [map_mul, frameUnitPGL_apply] using hcomm.eq
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk
  have hGL : G * frameUnitGL φ u =
      frameUnitGL φ u * G * Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ := by
    calc G * frameUnitGL φ u
        = (G * frameUnitGL φ u * Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
            Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ := by
              rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = frameUnitGL φ u * G * Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ := by rw [hc]
  have hmat : G.1 * frameEval φ (u : HurwitzQuaternion) =
      ((c⁻¹ : (ZMod p)ˣ) : ZMod p) • (frameEval φ (u : HurwitzQuaternion) * G.1) := by
    have hc' := congrArg (·.1) hGL
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_mul, coe_frameUnitGL,
      Matrix.GeneralLinearGroup.coe_scalar, matrix_mul_scalar] at hc'
    exact hc'
  have hq_comm : (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 (u : HurwitzQuaternion) =
      ((c⁻¹ : (ZMod p)ˣ) : ZMod p) •
        (modPHom hp2 (u : HurwitzQuaternion) * (φ.toQuatAlgEquiv hp2).symm G.1) := by
    rw [frameEval_eq_toQuatAlgEquiv hp2 φ] at hmat
    have hφ := congrArg (φ.toQuatAlgEquiv hp2).symm hmat
    simpa only [map_mul, map_smul, AlgEquiv.symm_apply_apply] using hφ
  have hqinv : (φ.toQuatAlgEquiv hp2).symm G.1 * (φ.toQuatAlgEquiv hp2).symm (G⁻¹).1 = 1 := by
    rw [← map_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, map_one]
  have hxsq : modPHom hp2 (u : HurwitzQuaternion) * modPHom hp2 (u : HurwitzQuaternion) = -1 := by
    rw [← map_mul, ← sq, hu, map_neg, map_one]
  have hsq1 : (((c⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 = 1 :=
    smul_comm_sq_eq_one hqinv hxsq hq_comm
  exact ⟨_, sq_eq_one_iff.mp hsq1, hq_comm⟩

private lemma pgl_eq_unit_of_quat_mul_comm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {G : GL (Fin 2) (ZMod p)} (u : HurwitzQuaternionˣ)
    (hu_sq : modPHom hp2 (u : HurwitzQuaternion) * modPHom hp2 (u : HurwitzQuaternion) = -1)
    (hri : ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 (u : HurwitzQuaternion)) *
      modPHom hp2 qI = modPHom hp2 qI *
      ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 (u : HurwitzQuaternion)))
    (hrj : ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 (u : HurwitzQuaternion)) *
      modPHom hp2 qJ = modPHom hp2 qJ *
      ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 (u : HurwitzQuaternion))) :
    Matrix.ProjGenLinGroup.mk G = frameUnitPGL φ u := by
  have hr := quaternion_scalar_of_commute_i_j hp2 hri hrj
  have hmul := congrArg (· * modPHom hp2 (u : HurwitzQuaternion)) hr
  rw [mul_assoc, hu_sq, mul_neg_one, smul_mul_assoc, one_mul] at hmul
  have hq_eq : (φ.toQuatAlgEquiv hp2).symm G.1 =
      (-((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 (u : HurwitzQuaternion)).re) •
        modPHom hp2 (u : HurwitzQuaternion) :=
    neg_inj.mp (by rw [hmul, neg_smul, neg_neg])
  exact frameUnitPGL_eq_of_quat_eq_smul hp2 φ hq_eq

private lemma kleinFour_case_one_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {G : GL (Fin 2) (ZMod p)}
    (hqi : (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qI =
      modPHom hp2 qI * (φ.toQuatAlgEquiv hp2).symm G.1)
    (hqj : (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qJ =
      modPHom hp2 qJ * (φ.toQuatAlgEquiv hp2).symm G.1) :
    Matrix.ProjGenLinGroup.mk G = 1 := by
  have hq_sc : (φ.toQuatAlgEquiv hp2).symm G.1 =
      ((φ.toQuatAlgEquiv hp2).symm G.1).re • (1 : ℍ[ZMod p]) :=
    quaternion_scalar_of_commute_i_j hp2 hqi hqj
  have hq1 : ((φ.toQuatAlgEquiv hp2).symm G.1).re ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hq_sc
    have hG0 : G.1 = 0 := by
      simpa only [AlgEquiv.apply_symm_apply, map_zero] using congrArg (φ.toQuatAlgEquiv hp2) hq_sc
    exact G.det_ne_zero (by rw [hG0, Matrix.det_zero])
  have hG : G = Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 ((φ.toQuatAlgEquiv hp2).symm G.1).re hq1) := by
    ext i j
    have hφ := congrArg (φ.toQuatAlgEquiv hp2) hq_sc
    rw [AlgEquiv.apply_symm_apply, map_smul, map_one] at hφ
    conv_lhs => rw [hφ]
    rw [Matrix.GeneralLinearGroup.coe_scalar]
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hG, Matrix.ProjGenLinGroup.mk_scalar]

private lemma kleinFour_case_one_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {G : GL (Fin 2) (ZMod p)}
    (hqi : (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qI =
      modPHom hp2 qI * (φ.toQuatAlgEquiv hp2).symm G.1)
    (hqj : (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qJ =
      -(modPHom hp2 qJ * (φ.toQuatAlgEquiv hp2).symm G.1)) :
    Matrix.ProjGenLinGroup.mk G = frameUnitPGL φ unitI := by
  have hi_sq : modPHom hp2 qI * modPHom hp2 qI = -1 := by
    rw [← map_mul, ← sq, qI_sq, map_neg, map_one]
  have hij : modPHom hp2 qI * modPHom hp2 qJ = modPHom hp2 qK := by rw [← map_mul, qI_mul_qJ]
  have hji : modPHom hp2 qJ * modPHom hp2 qI = -(modPHom hp2 qK) := by
    rw [← map_mul, qJ_mul_qI, map_neg]
  refine pgl_eq_unit_of_quat_mul_comm hp2 φ unitI (by rw [coe_unitI]; exact hi_sq) ?_ ?_
  · rw [coe_unitI]; conv_lhs => rw [hqi, mul_assoc]
  · rw [coe_unitI]
    calc ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qI) * modPHom hp2 qJ
        = (φ.toQuatAlgEquiv hp2).symm G.1 * (modPHom hp2 qI * modPHom hp2 qJ) := mul_assoc _ _ _
      _ = (φ.toQuatAlgEquiv hp2).symm G.1 * -(modPHom hp2 qJ * modPHom hp2 qI) := by
            rw [hij, hji, neg_neg]
      _ = -(((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qJ) * modPHom hp2 qI) := by
            simp only [mul_neg, mul_assoc]
      _ = -(-(modPHom hp2 qJ * (φ.toQuatAlgEquiv hp2).symm G.1) * modPHom hp2 qI) := by rw [hqj]
      _ = modPHom hp2 qJ * ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qI) := by
            simp only [neg_mul, neg_neg, mul_assoc]

private lemma kleinFour_case_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {G : GL (Fin 2) (ZMod p)}
    (hqi : (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qI =
      -(modPHom hp2 qI * (φ.toQuatAlgEquiv hp2).symm G.1))
    (hqj : (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qJ =
      modPHom hp2 qJ * (φ.toQuatAlgEquiv hp2).symm G.1) :
    Matrix.ProjGenLinGroup.mk G = frameUnitPGL φ unitJ := by
  have hj_sq : modPHom hp2 qJ * modPHom hp2 qJ = -1 := by
    rw [← map_mul, ← sq, qJ_sq, map_neg, map_one]
  have hij : modPHom hp2 qI * modPHom hp2 qJ = modPHom hp2 qK := by rw [← map_mul, qI_mul_qJ]
  have hji : modPHom hp2 qJ * modPHom hp2 qI = -(modPHom hp2 qK) := by
    rw [← map_mul, qJ_mul_qI, map_neg]
  refine pgl_eq_unit_of_quat_mul_comm hp2 φ unitJ (by rw [coe_unitJ]; exact hj_sq) ?_ ?_
  · rw [coe_unitJ]
    calc ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qJ) * modPHom hp2 qI
        = (φ.toQuatAlgEquiv hp2).symm G.1 * (modPHom hp2 qJ * modPHom hp2 qI) := mul_assoc _ _ _
      _ = (φ.toQuatAlgEquiv hp2).symm G.1 * -(modPHom hp2 qI * modPHom hp2 qJ) := by rw [hji, hij]
      _ = -(((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qI) * modPHom hp2 qJ) := by
            simp only [mul_neg, mul_assoc]
      _ = -(-(modPHom hp2 qI * (φ.toQuatAlgEquiv hp2).symm G.1) * modPHom hp2 qJ) := by rw [hqi]
      _ = modPHom hp2 qI * ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qJ) := by
            simp only [neg_mul, neg_neg, mul_assoc]
  · rw [coe_unitJ]; conv_lhs => rw [hqj, mul_assoc]

private lemma qK_mul_qI : qK * qI = qJ := by
  calc qK * qI = -(qJ * qI) * qI := by rw [qJ_mul_qI, neg_neg]
    _ = -(qJ * (qI ^ 2)) := by rw [neg_mul, mul_assoc, sq]
    _ = qJ := by rw [qI_sq, mul_neg_one, neg_neg]

private lemma qI_mul_qK : qI * qK = -qJ := by
  calc qI * qK = (qI ^ 2) * qJ := by rw [← qI_mul_qJ, ← mul_assoc, sq]
    _ = -qJ := by rw [qI_sq, neg_one_mul]

private lemma qK_mul_qJ : qK * qJ = -qI := by
  calc qK * qJ = qI * (qJ ^ 2) := by rw [← qI_mul_qJ, mul_assoc, sq]
    _ = -qI := by rw [qJ_sq, mul_neg_one]

private lemma qJ_mul_qK : qJ * qK = qI := by
  calc qJ * qK = qJ * (qI * qJ) := by rw [← qI_mul_qJ]
    _ = (qJ * qI) * qJ := by rw [mul_assoc]
    _ = -(qK * qJ) := by rw [qJ_mul_qI, neg_mul]
    _ = qI := by rw [qK_mul_qJ, neg_neg]

private lemma kleinFour_case_neg_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {G : GL (Fin 2) (ZMod p)}
    (hqi : (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qI =
      -(modPHom hp2 qI * (φ.toQuatAlgEquiv hp2).symm G.1))
    (hqj : (φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qJ =
      -(modPHom hp2 qJ * (φ.toQuatAlgEquiv hp2).symm G.1)) :
    Matrix.ProjGenLinGroup.mk G = frameUnitPGL φ unitK := by
  have hk_sq : modPHom hp2 qK * modPHom hp2 qK = -1 := by
    rw [← map_mul, ← sq, qK_sq, map_neg, map_one]
  have hik : modPHom hp2 qI * modPHom hp2 qK = -(modPHom hp2 qJ) := by
    rw [← map_mul, qI_mul_qK, map_neg]
  have hki : modPHom hp2 qK * modPHom hp2 qI = modPHom hp2 qJ := by
    rw [← map_mul, qK_mul_qI]
  have hjk : modPHom hp2 qJ * modPHom hp2 qK = modPHom hp2 qI := by
    rw [← map_mul, qJ_mul_qK]
  have hkj : modPHom hp2 qK * modPHom hp2 qJ = -(modPHom hp2 qI) := by
    rw [← map_mul, qK_mul_qJ, map_neg]
  refine pgl_eq_unit_of_quat_mul_comm hp2 φ unitK (by rw [coe_unitK]; exact hk_sq) ?_ ?_
  · rw [coe_unitK]
    calc ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qK) * modPHom hp2 qI
        = (φ.toQuatAlgEquiv hp2).symm G.1 * -(modPHom hp2 qI * modPHom hp2 qK) := by
            rw [mul_assoc, hki, hik, neg_neg]
      _ = -(((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qI) * modPHom hp2 qK) := by
            simp only [mul_neg, mul_assoc]
      _ = -(-(modPHom hp2 qI * (φ.toQuatAlgEquiv hp2).symm G.1) * modPHom hp2 qK) := by rw [hqi]
      _ = modPHom hp2 qI * ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qK) := by
            simp only [neg_mul, neg_neg, mul_assoc]
  · rw [coe_unitK]
    calc ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qK) * modPHom hp2 qJ
        = (φ.toQuatAlgEquiv hp2).symm G.1 * -(modPHom hp2 qJ * modPHom hp2 qK) := by
            rw [mul_assoc, hkj, hjk]
      _ = -(((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qJ) * modPHom hp2 qK) := by
            simp only [mul_neg, mul_assoc]
      _ = -(-(modPHom hp2 qJ * (φ.toQuatAlgEquiv hp2).symm G.1) * modPHom hp2 qK) := by rw [hqj]
      _ = modPHom hp2 qJ * ((φ.toQuatAlgEquiv hp2).symm G.1 * modPHom hp2 qK) := by
            simp only [neg_mul, neg_neg, mul_assoc]

/-- Any element of `PGL(2, ZMod p)` commuting with the images of `unitI` and `unitJ` lies in the
Klein four-group `{1, pglI, pglJ, pglK}`. -/
theorem mem_kleinFour_of_commute_unitI_unitJ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {g : PGL(2, ZMod p)} (hi : Commute g (frameUnitPGL φ unitI))
    (hj : Commute g (frameUnitPGL φ unitJ)) :
    g = 1 ∨ g = frameUnitPGL φ unitI ∨ g = frameUnitPGL φ unitJ ∨
      g = frameUnitPGL φ unitK := by
  obtain ⟨G, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  obtain ⟨ai, hai, hqi⟩ := extract_comm_sign hp2 φ unitI (by rw [coe_unitI, qI_sq]) hi
  obtain ⟨aj, haj, hqj⟩ := extract_comm_sign hp2 φ unitJ (by rw [coe_unitJ, qJ_sq]) hj
  rw [coe_unitI] at hqi
  rw [coe_unitJ] at hqj
  rcases hai with h_ai | h_ai <;> rcases haj with h_aj | h_aj
  · left
    rw [h_ai, one_smul] at hqi
    rw [h_aj, one_smul] at hqj
    exact kleinFour_case_one_one hp2 φ hqi hqj
  · right; left
    rw [h_ai, one_smul] at hqi
    rw [h_aj, neg_one_smul] at hqj
    exact kleinFour_case_one_neg hp2 φ hqi hqj
  · right; right; left
    rw [h_ai, neg_one_smul] at hqi
    rw [h_aj, one_smul] at hqj
    exact kleinFour_case_neg_one hp2 φ hqi hqj
  · right; right; right
    rw [h_ai, neg_one_smul] at hqi
    rw [h_aj, neg_one_smul] at hqj
    exact kleinFour_case_neg_neg hp2 φ hqi hqj

/-- Only the identity in `PGL(2, ZMod p)` commutes with the entire image of
`HurwitzQuaternionˣ`. -/
theorem eq_one_of_commute_range_frameUnitPGL {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {g : PGL(2, ZMod p)} (h : ∀ u : HurwitzQuaternionˣ, Commute g (frameUnitPGL φ u)) :
    g = 1 := by
  have hrho : frameUnitPGL φ unitRho * g * (frameUnitPGL φ unitRho)⁻¹ = g := by
    rw [(h unitRho).eq.symm, mul_inv_cancel_right]
  rcases mem_kleinFour_of_commute_unitI_unitJ hp2 φ (h unitI) (h unitJ) with
    rfl | rfl | rfl | rfl
  · rfl
  · exfalso; rw [frameUnitPGL_unitRho_conj_unitI] at hrho
    exact frameUnitPGL_unitI_ne_unitJ hp2 φ hrho.symm
  · exfalso; rw [frameUnitPGL_unitRho_conj_unitJ] at hrho
    exact frameUnitPGL_unitJ_ne_unitK hp2 φ hrho.symm
  · exfalso; rw [frameUnitPGL_unitRho_conj_unitK] at hrho
    exact frameUnitPGL_unitI_ne_unitK hp2 φ hrho

/-- The centralizer in `PGL(2, ZMod p)` of the image of `HurwitzQuaternionˣ` is trivial. -/
theorem centralizer_range_frameUnitPGL_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    Subgroup.centralizer (Set.range (frameUnitPGL φ)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_centralizer_iff] at hg
  rw [Subgroup.mem_bot]
  exact eq_one_of_commute_range_frameUnitPGL hp2 φ fun u ↦ (hg _ ⟨u, rfl⟩).symm

/-! ### Part 2: Conjugation-Invariance Characterization (Theorem 1) and Residue (Remark 5) -/

/-- Two quaternions of norm prime to `p` induce the same metacommutation permutation iff their
images in `PGL(2, ZMod p)` coincide. -/
theorem piQPerm_eq_iff_framePGL_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {Q₁ Q₂ : HurwitzQuaternion}
    (hQ₁ : ¬ ((p : ℤ) ∣ Q₁.normSq)) (hQ₂ : ¬ ((p : ℤ) ∣ Q₂.normSq)) :
    piQPerm p Q₁ = piQPerm p Q₂ ↔ framePGL hp2 φ Q₁ hQ₁ = framePGL hp2 φ Q₂ hQ₂ := by
  rw [Equiv.Perm.ext_iff]
  constructor
  · intro h
    apply rightActPGL_injective
    ext ℓ
    obtain ⟨C, rfl⟩ := (rowLineEquiv hp2 φ).surjective ℓ
    rw [← rowLineEquiv_piQPerm hp2 φ hQ₁ C, ← rowLineEquiv_piQPerm hp2 φ hQ₂ C, h C]
  · intro h C
    apply (rowLineEquiv hp2 φ).injective
    rw [rowLineEquiv_piQPerm hp2 φ hQ₁ C, rowLineEquiv_piQPerm hp2 φ hQ₂ C, h]

private lemma piQPerm_eq_one_iff_framePGL_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    piQPerm p Q = 1 ↔ framePGL hp2 φ Q hQ = 1 := by
  have h1 : ¬ ((p : ℤ) ∣ (1 : HurwitzQuaternion).normSq) := by
    rw [normSq_one]
    exact fun h ↦ absurd (Int.le_of_dvd zero_lt_one h)
      (by have := (Fact.out : p.Prime).two_le; omega)
  have hpi1 : piQPerm p 1 = 1 := by
    ext C; induction C with | h P hP =>
    exact piQPerm_mkLeftAssocClass_of_mul_eq Fact.out h1 hP hP normSq_one (by simp)
  have hpgl1 : framePGL hp2 φ 1 h1 = 1 := by
    have hGL : frameGL hp2 φ 1 h1 = 1 := by
      ext i j; simp [coe_frameGL, frameEval_one]
    change Matrix.ProjGenLinGroup.mk (frameGL hp2 φ 1 h1) = 1
    rw [hGL, Matrix.ProjGenLinGroup.mk_one]
  rw [← hpi1, ← hpgl1]
  exact piQPerm_eq_iff_framePGL_eq hp2 φ hQ h1

private lemma framePGL_conj_unit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) (u : HurwitzQuaternionˣ) :
    framePGL hp2 φ ((u : HurwitzQuaternion) * Q * ↑u⁻¹)
        (by rw [normSq_conj_unit]; exact hQ) =
      frameUnitPGL φ u * framePGL hp2 φ Q hQ * (frameUnitPGL φ u)⁻¹ := by
  have huinv : (frameUnitGL φ u)⁻¹ = frameUnitGL φ u⁻¹ := (map_inv _ _).symm
  have hGL : frameGL hp2 φ ((u : HurwitzQuaternion) * Q * ↑u⁻¹)
        (by rw [normSq_conj_unit]; exact hQ) =
      frameUnitGL φ u * frameGL hp2 φ Q hQ * (frameUnitGL φ u)⁻¹ := by
    ext i j
    simp only [coe_frameGL, Matrix.GeneralLinearGroup.coe_mul, huinv, coe_frameUnitGL,
      frameEval_mul]
  calc framePGL hp2 φ ((u : HurwitzQuaternion) * Q * ↑u⁻¹)
        (by rw [normSq_conj_unit]; exact hQ)
      = Matrix.ProjGenLinGroup.mk (frameGL hp2 φ ((u : HurwitzQuaternion) * Q * ↑u⁻¹)
          (by rw [normSq_conj_unit]; exact hQ)) := rfl
    _ = Matrix.ProjGenLinGroup.mk
          (frameUnitGL φ u * frameGL hp2 φ Q hQ * (frameUnitGL φ u)⁻¹) := by rw [hGL]
    _ = frameUnitPGL φ u * framePGL hp2 φ Q hQ * (frameUnitPGL φ u)⁻¹ := by
          rw [map_mul, map_mul, map_inv, frameUnitPGL_apply]; rfl

/-- Metacommutation by `Q` is invariant under all unit conjugations iff `piQPerm p Q = 1`. -/
theorem forall_piQPerm_conj_eq_iff_piQPerm_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    (∀ u : HurwitzQuaternionˣ, piQPerm p ((u : HurwitzQuaternion) * Q * ↑u⁻¹) = piQPerm p Q) ↔
      piQPerm p Q = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ⟩ := instNonemptyFrame hp2
  rw [piQPerm_eq_one_iff_framePGL_eq_one hp2 φ hQ]
  constructor
  · intro h
    refine eq_one_of_commute_range_frameUnitPGL hp2 φ fun u ↦ ?_
    have hQu : ¬ ((p : ℤ) ∣ ((u : HurwitzQuaternion) * Q * ↑u⁻¹).normSq) := by
      rw [normSq_conj_unit]; exact hQ
    have hu := (piQPerm_eq_iff_framePGL_eq hp2 φ hQu hQ).mp (h u)
    rw [framePGL_conj_unit hp2 φ hQ u] at hu
    exact (mul_inv_eq_iff_eq_mul.mp hu).symm
  · intro h1 u
    have hQu : ¬ ((p : ℤ) ∣ ((u : HurwitzQuaternion) * Q * ↑u⁻¹).normSq) := by
      rw [normSq_conj_unit]; exact hQ
    rw [piQPerm_eq_iff_framePGL_eq hp2 φ hQu hQ, framePGL_conj_unit hp2 φ hQ u, h1, mul_one,
      mul_inv_cancel]

/-- Metacommutation by `Q` is the identity iff `Q` is congruent to an integer modulo `p`. -/
theorem piQPerm_eq_one_iff_exists_modPEq_intCast {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    piQPerm p Q = 1 ↔ ∃ n : ℤ, ModPEq p Q (n : HurwitzQuaternion) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ⟩ := instNonemptyFrame hp2
  have hmk : framePGL hp2 φ Q hQ = Matrix.ProjGenLinGroup.mk (frameGL hp2 φ Q hQ) := rfl
  rw [piQPerm_eq_one_iff_framePGL_eq_one hp2 φ hQ, hmk, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range,
    exists_modPEq_intCast_iff_quotient Q]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(c : ZMod p), φ.injective ?_⟩
    rw [← frameEval_def, ← coe_frameGL hp2 φ Q hQ, ← hc, Matrix.GeneralLinearGroup.coe_scalar,
      φ.commutes]
    ext i j; by_cases hij : i = j <;>
      simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, hij]
  · rintro ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hc
      have hQ0 : frameEval φ Q = 0 := by rw [frameEval_def, hc, map_zero]
      have hdet := det_frameEval hp2 φ Q
      rw [hQ0, Matrix.det_zero] at hdet
      exact hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q.normSq p).mp hdet.symm)
    refine ⟨Units.mk0 c hc_ne, Units.ext ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_scalar, coe_frameGL, frameEval_def, hc, φ.commutes]
    ext i j; by_cases hij : i = j <;>
      simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, hij]

/-- Metacommutation by `Q` is invariant under all unit conjugations iff `Q` is congruent to an
integer modulo `p`. -/
theorem forall_piQPerm_conj_eq_iff_exists_modPEq_intCast {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    (∀ u : HurwitzQuaternionˣ, piQPerm p ((u : HurwitzQuaternion) * Q * ↑u⁻¹) = piQPerm p Q) ↔
      ∃ n : ℤ, ModPEq p Q (n : HurwitzQuaternion) :=
  (forall_piQPerm_conj_eq_iff_piQPerm_eq_one hp hp2 hQ).trans
    (piQPerm_eq_one_iff_exists_modPEq_intCast hp hp2 hQ)

/-- Equivalence of unit-conjugation invariance, triviality of `piQPerm`, and scalar congruence
modulo `p`. -/
theorem tfae_piQPerm_conj_invariant {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    List.TFAE
      [∀ u : HurwitzQuaternionˣ, piQPerm p ((u : HurwitzQuaternion) * Q * ↑u⁻¹) = piQPerm p Q,
       piQPerm p Q = 1,
       ∃ n : ℤ, ModPEq p Q (n : HurwitzQuaternion)] := by
  tfae_have 1 ↔ 2 := forall_piQPerm_conj_eq_iff_piQPerm_eq_one hp hp2 hQ
  tfae_have 2 ↔ 3 := piQPerm_eq_one_iff_exists_modPEq_intCast hp hp2 hQ
  tfae_finish

private lemma not_prime_dvd_normSq_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) {Q : HurwitzQuaternion} (hQ : Q.normSq = (q : ℤ)) :
    ¬ ((p : ℤ) ∣ Q.normSq) := by
  rw [hQ, Int.natCast_dvd_natCast]
  intro hdvd
  exact hqp ((Nat.dvd_prime hq).mp hdvd |>.resolve_left hp.ne_one).symm

/-- Prime-norm `TFAE` characterization of conjugation-invariant metacommutation. -/
theorem theorem_A_tfae {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hqp : q ≠ p)
    {Q : HurwitzQuaternion} (hQ : Q.normSq = (q : ℤ)) :
    List.TFAE
      [∀ u : HurwitzQuaternionˣ, piQPerm p ((u : HurwitzQuaternion) * Q * ↑u⁻¹) = piQPerm p Q,
       piQPerm p Q = 1,
       ∃ n : ℤ, ModPEq p Q (n : HurwitzQuaternion)] :=
  tfae_piQPerm_conj_invariant hp hp2 (not_prime_dvd_normSq_of_prime_ne hp hq hqp hQ)

/-- If `piQPerm p Q ≠ 1` with `¬ p ∣ Q.normSq`, some unit conjugate of `Q` induces a different
permutation. -/
theorem exists_unit_conj_piQPerm_ne_of_ne_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) (hne : piQPerm p Q ≠ 1) :
    ∃ u : HurwitzQuaternionˣ, piQPerm p ((u : HurwitzQuaternion) * Q * ↑u⁻¹) ≠ piQPerm p Q := by
  by_contra! h
  exact hne ((forall_piQPerm_conj_eq_iff_piQPerm_eq_one hp hp2 hQ).mp h)

/-- No conjugation-invariant function on Hurwitz primes of norm `q ≠ p` determines `piQPerm` on
any set containing a prime `Q₀` with `piQPerm p Q₀ ≠ 1` and all its unit conjugates. -/
theorem theorem_A_not_function_of_conjInvariant {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hqp : q ≠ p) {α : Type*} (I : HurwitzQuaternion → α)
    (hI : ∀ Q : HurwitzQuaternion, Q.normSq = (q : ℤ) →
      ∀ u : HurwitzQuaternionˣ, I ((u : HurwitzQuaternion) * Q * ↑u⁻¹) = I Q)
    (S : Set HurwitzQuaternion) (hS_norm : ∀ Q ∈ S, Q.normSq = (q : ℤ))
    {Q₀ : HurwitzQuaternion} (hQ₀ : Q₀ ∈ S) (hQ₀_ne : piQPerm p Q₀ ≠ 1)
    (hS_orbit : ∀ u : HurwitzQuaternionˣ, (u : HurwitzQuaternion) * Q₀ * ↑u⁻¹ ∈ S) :
    ¬ ∃ F : α → Equiv.Perm (LeftAssocClass p), ∀ Q ∈ S, piQPerm p Q = F (I Q) := by
  have hQ₀_norm : Q₀.normSq = (q : ℤ) := hS_norm Q₀ hQ₀
  have hndvd : ¬ ((p : ℤ) ∣ Q₀.normSq) := not_prime_dvd_normSq_of_prime_ne hp hq hqp hQ₀_norm
  obtain ⟨u, hu⟩ := exists_unit_conj_piQPerm_ne_of_ne_one hp hp2 hndvd hQ₀_ne
  rintro ⟨F, hF⟩
  apply hu
  rw [hF _ (hS_orbit u), hF Q₀ hQ₀, hI Q₀ hQ₀_norm u]

/-- The unit-conjugacy orbit of `piQPerm p Q` coincides with its conjugacy orbit under
`rhoPerm p`. -/
theorem piQPerm_unitConjOrbit_eq_rhoPerm_conjOrbit {p : ℕ} (hp : p.Prime)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    {σ : Equiv.Perm (LeftAssocClass p) |
        ∃ u : HurwitzQuaternionˣ, σ = piQPerm p ((u : HurwitzQuaternion) * Q * ↑u⁻¹)} =
      {σ : Equiv.Perm (LeftAssocClass p) |
        ∃ u : HurwitzQuaternionˣ, σ = rhoPerm p u * piQPerm p Q * (rhoPerm p u)⁻¹} := by
  ext σ
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun u ↦ by rw [piQPerm_conj_unit hp hQ u]

end Papers.arxiv_2608_01610
