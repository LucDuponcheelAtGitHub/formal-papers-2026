module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00231.RHPToRecurrence
public import Papers.arxiv_2607_00231.XRHPForward
public import Papers.arxiv_2607_00231.YRHPOriginAndErratum1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witness and Erratum 2 Counterexample

Explicit $(1/2)$-Hölder, strictly nonvanishing Laurent-polynomial weight `witnessWeight` on the
unit circle verifying **Verified Erratum 2** (Eq. (274) at `GW2.tex:4513`) and jointly
witnessing all main `IsYRHPSolution`, `matrixY_origin_nondegeneracy`, `IsXRHPSolution`, and
Section 8 recurrence hypotheses, following Gharakhloo and Witte (`arXiv:2607.00231v1`). All
results are proved under standard Lean axioms.

## Main declarations

* `witnessCoeff`, `witnessWeight`: explicit strictly nonvanishing Laurent-polynomial weight with
  coefficients `{-4 ↦ 2, -3 ↦ 1, -2 ↦ 3, -1 ↦ 1, 0 ↦ 16, 1 ↦ 2, 2 ↦ 1, 3 ↦ 1, 4 ↦ 1, 5 ↦ 1}`.
* `circleMoment_witnessWeight`, `witnessWeight_holder`, `witnessWeight_norm_ge_three`: exact
  unit-circle moments, `(1 / 2)`-Hölder continuity, and lower bound `3 ≤ ‖witnessWeight ζ‖`.
* `erratum2_gRatio_counterexample`: refutation of the misprinted index `2m` in Eq. (274)
  (`GW2.tex:4513`) while all relevant `detD` determinants are nonzero and `IsYRHPSolution` holds.
* `joint_nonvacuity_witness`: simultaneous satisfaction of `IsYRHPSolution` (`m = 1, 2`),
  `matrixY_origin_nondegeneracy` (`m = 1, 2`), Section 8 recurrence hypotheses, and
  `IsXRHPSolution` (`m = 1, 2`).

## Source correspondence

* Section 8 Eq. (274) (`GW2.tex:4513`), Section 1 Theorems 3 and 5.

## Formalization notes

* Section 8 Eq. (274) (`GW2.tex:4513`): the printed formula writes
  $\mathfrak{g}_{2m-1}^{(r)} / \mathfrak{g}_{2m-2}^{(r)} = \delta_{2m}^{(r)} + \eta_{2m}^{(r-2)}$
  with `2m` in place of `2m - 2` on the right-hand side; `erratum2_gRatio_counterexample`
  disproves the printed formula at `m = 1, r = 0` (`13 / 48 ≠ 5611 / 17066`).
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology

/-! ### Explicit Weight `witnessWeight`, Moments, Hölder Bound, and Lower Bound -/

section WitnessWeight

/-- Integer Fourier coefficients of the joint witness weight `witnessWeight`:
`{-4 ↦ 2, -3 ↦ 1, -2 ↦ 3, -1 ↦ 1, 0 ↦ 16, 1 ↦ 2, 2 ↦ 1, 3 ↦ 1, 4 ↦ 1, 5 ↦ 1}` and `0` elsewhere.
-/
def witnessCoeff (k : ℤ) : ℤ :=
  match k with
  | -4 => 2
  | -3 => 1
  | -2 => 3
  | -1 => 1
  | 0  => 16
  | 1  => 2
  | 2  => 1
  | 3  => 1
  | 4  => 1
  | 5  => 1
  | _  => 0

/-- Definitional formula for `witnessCoeff`. -/
theorem witnessCoeff_def (k : ℤ) :
    witnessCoeff k =
      match k with
      | -4 => 2
      | -3 => 1
      | -2 => 3
      | -1 => 1
      | 0  => 16
      | 1  => 2
      | 2  => 1
      | 3  => 1
      | 4  => 1
      | 5  => 1
      | _  => 0 := by
  unfold witnessCoeff; rfl

/-- Vanishing of `witnessCoeff k` outside `Finset.Icc (-4 : ℤ) 5`. -/
theorem witnessCoeff_eq_zero_of_notMem {k : ℤ} (hk : k ∉ Finset.Icc (-4 : ℤ) 5) :
    witnessCoeff k = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rw [witnessCoeff_def]
  split <;> first | rfl | omega

/-- Explicit smooth strictly nonvanishing Laurent-polynomial weight on the unit circle. -/
noncomputable def witnessWeight (ζ : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-4 : ℤ) 5, (witnessCoeff k : ℂ) * ζ ^ k

/-- Definitional formula for `witnessWeight`. -/
theorem witnessWeight_def :
    witnessWeight = fun ζ : ℂ ↦
      ∑ k ∈ Finset.Icc (-4 : ℤ) 5, (witnessCoeff k : ℂ) * ζ ^ k := by
  unfold witnessWeight; rfl

/-- Pointwise evaluation of `witnessWeight`. -/
@[simp, grind =] theorem witnessWeight_apply (ζ : ℂ) :
    witnessWeight ζ = ∑ k ∈ Finset.Icc (-4 : ℤ) 5, (witnessCoeff k : ℂ) * ζ ^ k := by
  unfold witnessWeight; rfl

private lemma continuousOn_sphere_const_mul_zpow (c : ℂ) (k : ℤ) :
    ContinuousOn (fun ζ : ℂ ↦ c * ζ ^ k) (sphere (0 : ℂ) 1) :=
  continuousOn_const.mul (continuousOn_id.zpow₀ k fun ζ hζ ↦
    Or.inl (norm_pos_iff.mp
      (by rw [id_eq, mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one)))

private lemma circleMoment_sum_zpow (s : Finset ℤ) (a : ℤ → ℂ) (ℓ : ℤ) :
    circleMoment (fun ζ : ℂ ↦ ∑ k ∈ s, a k * ζ ^ k) ℓ =
      ∑ k ∈ s, if k = ℓ then a ℓ else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleMoment_const]
  | insert k s hk ih =>
    have h1 : CircleIntegrable (fun ζ : ℂ ↦ a k * ζ ^ k) 0 1 :=
      (continuousOn_sphere_const_mul_zpow (a k) k).circleIntegrable (by norm_num)
    have h2 : CircleIntegrable (fun ζ : ℂ ↦ ∑ j ∈ s, a j * ζ ^ j) 0 1 :=
      (continuousOn_finsetSum s fun j _ ↦
        continuousOn_sphere_const_mul_zpow (a j) j).circleIntegrable (by norm_num)
    have heq : (fun ζ : ℂ ↦ ∑ j ∈ insert k s, a j * ζ ^ j) =
        fun ζ : ℂ ↦ a k * ζ ^ k + ∑ j ∈ s, a j * ζ ^ j := by
      ext ζ; exact Finset.sum_insert hk
    rw [heq, circleMoment_add h1 h2, ih, Finset.sum_insert hk,
      circleMoment_mul_zpow, circleMoment_const]
    by_cases hkl : k = ℓ
    · subst hkl; simp
    · have hsub : ℓ - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkl)
      simp [hkl, hsub]

/-- Exact unit-circle moments of `witnessWeight`. -/
theorem circleMoment_witnessWeight (ℓ : ℤ) :
    circleMoment witnessWeight ℓ = (witnessCoeff ℓ : ℂ) := by
  rw [witnessWeight_def, circleMoment_sum_zpow, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [witnessCoeff_eq_zero_of_notMem h, Int.cast_zero]

private lemma holderOn_sphere_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {α : ℝ}
    (hf : ∀ i ∈ s, ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖f i ζ - f i η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖(∑ i ∈ s, f i ζ) - (∑ i ∈ s, f i η)‖ ≤ H * ‖ζ - η‖ ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun ζ hζ η hη ↦ ?_⟩
    simp
  | insert i s hi ih =>
    obtain ⟨H1, hH1⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨H2, hH2⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨H1 + H2, fun ζ hζ η hη ↦ ?_⟩
    simpa [Finset.sum_insert hi] using Complex.holderOn_sphere_add hH1 hH2 ζ hζ η hη

/-- `witnessWeight` is `(1 / 2)`-Hölder continuous on `Metric.sphere 0 1`. -/
theorem witnessWeight_holder :
    ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖witnessWeight ζ - witnessWeight η‖ ≤ H * ‖ζ - η‖ ^ ((1 : ℝ) / 2) := by
  obtain ⟨H, hH⟩ := holderOn_sphere_sum (Finset.Icc (-4 : ℤ) 5)
    (f := fun k ζ ↦ (witnessCoeff k : ℂ) * ζ ^ k) (α := (1 : ℝ) / 2) fun k _ ↦ by
      obtain ⟨Hk, hHk⟩ := Complex.holderOn_sphere_zpow k (α := (1 : ℝ) / 2)
        (by norm_num) (by norm_num)
      exact ⟨‖(witnessCoeff k : ℂ)‖ * Hk, Complex.holderOn_sphere_smul (witnessCoeff k : ℂ) hHk⟩
  exact ⟨H, fun ζ hζ η hη ↦ by simpa only [witnessWeight_apply] using hH ζ hζ η hη⟩

/-- Circle integrability of `witnessWeight`. -/
theorem circleIntegrable_witnessWeight : CircleIntegrable witnessWeight 0 1 :=
  (continuousOn_finsetSum (Finset.Icc (-4 : ℤ) 5) fun k _ ↦
    continuousOn_sphere_const_mul_zpow (witnessCoeff k : ℂ) k).circleIntegrable (by norm_num)

/-- Strict nonvanishing of `witnessWeight` on `Metric.sphere 0 1`: `3 ≤ ‖witnessWeight ζ‖`. -/
theorem witnessWeight_norm_ge_three :
    ∀ ζ ∈ sphere (0 : ℂ) 1, 3 ≤ ‖witnessWeight ζ‖ := fun ζ hζ ↦ by
  have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let s' : Finset ℤ := (Finset.Icc (-4 : ℤ) 5).erase 0
  have hsplit : witnessWeight ζ =
      (16 : ℂ) + ∑ k ∈ s', (witnessCoeff k : ℂ) * ζ ^ k := by
    rw [witnessWeight_apply, ← Finset.add_sum_erase (Finset.Icc (-4 : ℤ) 5)
      (fun k ↦ (witnessCoeff k : ℂ) * ζ ^ k) (by decide : (0 : ℤ) ∈ Finset.Icc (-4 : ℤ) 5)]
    have h0 : (witnessCoeff 0 : ℂ) * ζ ^ (0 : ℤ) = 16 := by
      have : witnessCoeff 0 = 16 := rfl
      rw [this, zpow_zero, mul_one]; norm_num
    rw [h0]
  have htri := norm_sub_norm_le (16 : ℂ) (-∑ k ∈ s', (witnessCoeff k : ℂ) * ζ ^ k)
  rw [sub_neg_eq_add, norm_neg, show ‖(16 : ℂ)‖ = (16 : ℝ) by norm_num, ← hsplit] at htri
  have hsum_int : ∑ k ∈ s', witnessCoeff k = 13 := by decide
  have hsum : ‖∑ k ∈ s', (witnessCoeff k : ℂ) * ζ ^ k‖ ≤ (13 : ℝ) := by
    calc ‖∑ k ∈ s', (witnessCoeff k : ℂ) * ζ ^ k‖
      _ ≤ ∑ k ∈ s', ‖(witnessCoeff k : ℂ) * ζ ^ k‖ := norm_sum_le s' _
      _ = ∑ k ∈ s', (witnessCoeff k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk' : 0 ≤ witnessCoeff k := by rw [witnessCoeff_def]; split <;> norm_num
          have hnn : (0 : ℝ) ≤ (witnessCoeff k : ℝ) := by exact_mod_cast hk'
          rw [norm_mul, norm_zpow, hζn, one_zpow, mul_one, Complex.norm_intCast, abs_of_nonneg hnn]
      _ = 13 := by
          rw [← Int.cast_sum, hsum_int]
          norm_num
  linarith [htri, hsum]

end WitnessWeight

/-! ### Exact Slanted Determinants and Generic-Weight Ratios -/

section WitnessDets

private theorem detD_circleMoment_witnessWeight (r : ℤ) (n : ℕ) :
    detD (circleMoment witnessWeight) r n = ((detD (R := ℤ) witnessCoeff r n : ℤ) : ℂ) := by
  have hm : momentMatD (circleMoment witnessWeight) r n =
      (Int.castRingHom ℂ).mapMatrix (momentMatD witnessCoeff r n) := by
    ext j k; simp [momentMatD_apply, circleMoment_witnessWeight]
  rw [detD_def, detD_def, hm, ← RingHom.map_det, eq_intCast]

private theorem detE_circleMoment_witnessWeight (s : ℤ) (n : ℕ) :
    detE (circleMoment witnessWeight) s n = ((detE (R := ℤ) witnessCoeff s n : ℤ) : ℂ) := by
  have hm : momentMatE (circleMoment witnessWeight) s n =
      (Int.castRingHom ℂ).mapMatrix (momentMatE witnessCoeff s n) := by
    ext j k; simp [momentMatE_apply, circleMoment_witnessWeight]
  rw [detE_def, detE_def, hm, ← RingHom.map_det, eq_intCast]

private theorem hatDetE_circleMoment_witnessWeight (s : ℤ) (n : ℕ) :
    hatDetE (circleMoment witnessWeight) s n =
      ((hatDetE (R := ℤ) witnessCoeff s n : ℤ) : ℂ) := by
  have hm : hatMatE (circleMoment witnessWeight) s n =
      (Int.castRingHom ℂ).mapMatrix (hatMatE witnessCoeff s n) := by
    ext j k; simp [hatMatE_apply, circleMoment_witnessWeight]
  rw [hatDetE_def, hatDetE_def, hm, ← RingHom.map_det, eq_intCast]

private lemma detD_witnessCoeff_two (r : ℤ) :
    detD witnessCoeff r 2 = witnessCoeff r * witnessCoeff (r + 1) -
      witnessCoeff (r - 1) * witnessCoeff (r + 2) := by
  rw [detD_def, Matrix.det_fin_two]
  simp only [momentMatD_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
  ring

private lemma detD_witnessCoeff_three (r : ℤ) :
    detD witnessCoeff r 3 =
      witnessCoeff r * witnessCoeff (r + 1) * witnessCoeff (r + 2) -
      witnessCoeff r * witnessCoeff r * witnessCoeff (r + 3) -
      witnessCoeff (r - 1) * witnessCoeff (r + 2) * witnessCoeff (r + 2) +
      witnessCoeff (r - 1) * witnessCoeff r * witnessCoeff (r + 4) +
      witnessCoeff (r - 2) * witnessCoeff (r + 2) * witnessCoeff (r + 3) -
      witnessCoeff (r - 2) * witnessCoeff (r + 1) * witnessCoeff (r + 4) := by
  rw [detD_def, Matrix.det_fin_three]
  simp only [momentMatD_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

private lemma detD_witnessCoeff_four (r : ℤ) :
    detD witnessCoeff r 4 =
      ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) * momentMatD witnessCoeff r 4 0 j *
        ((momentMatD witnessCoeff r 4).submatrix Fin.succ j.succAbove).det := by
  rw [detD_def, Matrix.det_succ_row_zero]

private theorem wdetD_0_0 : detD (circleMoment witnessWeight) 0 0 = 1 := by
  rw [detD_circleMoment_witnessWeight, detD_zero]; norm_num
private theorem wdetD_0_1 : detD (circleMoment witnessWeight) 0 1 = 16 := by
  rw [detD_circleMoment_witnessWeight, detD_one]; norm_num [witnessCoeff]
private theorem wdetD_0_2 : detD (circleMoment witnessWeight) 0 2 = 31 := by
  rw [detD_circleMoment_witnessWeight, detD_witnessCoeff_two]
  norm_num [show witnessCoeff 0 * witnessCoeff 1 - witnessCoeff (-1) * witnessCoeff 2 = 31 by
    decide]
private theorem wdetD_0_3 : detD (circleMoment witnessWeight) 0 3 = -212 := by
  rw [detD_circleMoment_witnessWeight]
  have h : detD (R := ℤ) witnessCoeff 0 3 = -212 := by rw [detD_witnessCoeff_three]; decide
  rw [h]; norm_num
private theorem detD_witnessCoeff_0_4 : detD (R := ℤ) witnessCoeff 0 4 = 220 := by
  rw [detD_witnessCoeff_four, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, momentMatD_apply]
  decide
private theorem wdetD_0_4 : detD (circleMoment witnessWeight) 0 4 = 220 := by
  rw [detD_circleMoment_witnessWeight, detD_witnessCoeff_0_4]; norm_num

private theorem wdetD_m1_0 : detD (circleMoment witnessWeight) (-1) 0 = 1 := by
  rw [detD_circleMoment_witnessWeight, detD_zero]; norm_num
private theorem wdetD_m1_1 : detD (circleMoment witnessWeight) (-1) 1 = 1 := by
  rw [detD_circleMoment_witnessWeight, detD_one]
  have h : witnessCoeff (-1) = 1 := rfl
  rw [h]; norm_num
private theorem wdetD_m1_2 : detD (circleMoment witnessWeight) (-1) 2 = 10 := by
  rw [detD_circleMoment_witnessWeight]
  have h : detD (R := ℤ) witnessCoeff (-1) 2 = 10 := by rw [detD_witnessCoeff_two]; decide
  rw [h]; norm_num
private theorem wdetD_m1_3 : detD (circleMoment witnessWeight) (-1) 3 = 8 := by
  rw [detD_circleMoment_witnessWeight]
  have h : detD (R := ℤ) witnessCoeff (-1) 3 = 8 := by rw [detD_witnessCoeff_three]; decide
  rw [h]; norm_num

private theorem wdetD_m2_0 : detD (circleMoment witnessWeight) (-2) 0 = 1 := by
  rw [detD_circleMoment_witnessWeight, detD_zero]; norm_num
private theorem wdetD_m2_1 : detD (circleMoment witnessWeight) (-2) 1 = 3 := by
  rw [detD_circleMoment_witnessWeight, detD_one]
  have h : witnessCoeff (-2) = 3 := rfl
  rw [h]; norm_num
private theorem wdetD_m2_2 : detD (circleMoment witnessWeight) (-2) 2 = -13 := by
  rw [detD_circleMoment_witnessWeight]
  have h : detD (R := ℤ) witnessCoeff (-2) 2 = -13 := by rw [detD_witnessCoeff_two]; decide
  rw [h]; norm_num
private theorem wdetD_m2_3 : detD (circleMoment witnessWeight) (-2) 3 = -161 := by
  rw [detD_circleMoment_witnessWeight]
  have h : detD (R := ℤ) witnessCoeff (-2) 3 = -161 := by rw [detD_witnessCoeff_three]; decide
  rw [h]; norm_num

private theorem wdetD_m3_1 : detD (circleMoment witnessWeight) (-3) 1 = 1 := by
  rw [detD_circleMoment_witnessWeight, detD_one]
  have h : witnessCoeff (-3) = 1 := rfl
  rw [h]; norm_num
private theorem wdetD_m3_2 : detD (circleMoment witnessWeight) (-3) 2 = 1 := by
  rw [detD_circleMoment_witnessWeight]
  have h : detD (R := ℤ) witnessCoeff (-3) 2 = 1 := by rw [detD_witnessCoeff_two]; decide
  rw [h]; norm_num
private theorem wdetD_m3_3 : detD (circleMoment witnessWeight) (-3) 3 = -11 := by
  rw [detD_circleMoment_witnessWeight]
  have h : detD (R := ℤ) witnessCoeff (-3) 3 = -11 := by rw [detD_witnessCoeff_three]; decide
  rw [h]; norm_num

private theorem wdetD_m4_0 : detD (circleMoment witnessWeight) (-4) 0 = 1 := by
  rw [detD_circleMoment_witnessWeight, detD_zero]; norm_num
private theorem wdetD_m4_1 : detD (circleMoment witnessWeight) (-4) 1 = 2 := by
  rw [detD_circleMoment_witnessWeight, detD_one]
  have h : witnessCoeff (-4) = 2 := rfl
  rw [h]; norm_num
private theorem wdetD_m4_2 : detD (circleMoment witnessWeight) (-4) 2 = 2 := by
  rw [detD_circleMoment_witnessWeight]
  have h : detD (R := ℤ) witnessCoeff (-4) 2 = 2 := by rw [detD_witnessCoeff_two]; decide
  rw [h]; norm_num
private theorem wdetD_m4_3 : detD (circleMoment witnessWeight) (-4) 3 = 2 := by
  rw [detD_circleMoment_witnessWeight]
  have h : detD (R := ℤ) witnessCoeff (-4) 3 = 2 := by rw [detD_witnessCoeff_three]; decide
  rw [h]; norm_num

private theorem detE_witnessCoeff_0_0 : detE (R := ℤ) witnessCoeff 0 0 = 1 := detE_zero _ _
private theorem detE_witnessCoeff_0_1 : detE (R := ℤ) witnessCoeff 0 1 = 16 := by
  rw [detE_one]; rfl
private theorem detE_witnessCoeff_0_2 : detE (R := ℤ) witnessCoeff 0 2 = 10 := by
  rw [detE_def, Matrix.det_fin_two]; simp only [momentMatE_apply]; decide
private theorem detE_witnessCoeff_0_3 : detE (R := ℤ) witnessCoeff 0 3 = -161 := by
  rw [detE_def, Matrix.det_fin_three]; simp only [momentMatE_apply]; decide
private theorem detE_witnessCoeff_0_4 : detE (R := ℤ) witnessCoeff 0 4 = -135 := by
  rw [detE_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, momentMatE_apply]
  decide

private theorem detE_witnessCoeff_1_1 : detE (R := ℤ) witnessCoeff 1 1 = 2 := by
  rw [detE_one]; rfl
private theorem detE_witnessCoeff_1_2 : detE (R := ℤ) witnessCoeff 1 2 = 31 := by
  rw [detE_def, Matrix.det_fin_two]; simp only [momentMatE_apply]; decide
private theorem detE_witnessCoeff_1_3 : detE (R := ℤ) witnessCoeff 1 3 = 8 := by
  rw [detE_def, Matrix.det_fin_three]; simp only [momentMatE_apply]; decide
private theorem detE_witnessCoeff_1_4 : detE (R := ℤ) witnessCoeff 1 4 = -362 := by
  rw [detE_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, momentMatE_apply]
  decide

private theorem hatDetE_witnessCoeff_0_1 : hatDetE (R := ℤ) witnessCoeff 0 1 = 16 := by
  rw [hatDetE_one]; rfl
private theorem hatDetE_witnessCoeff_0_2 : hatDetE (R := ℤ) witnessCoeff 0 2 = 253 := by
  rw [hatDetE_def, Matrix.det_fin_two]; simp only [hatMatE_apply]; decide
private theorem hatDetE_witnessCoeff_0_3 : hatDetE (R := ℤ) witnessCoeff 0 3 = 138 := by
  rw [hatDetE_def, Matrix.det_fin_three]; simp only [hatMatE_apply]; decide
private theorem hatDetE_witnessCoeff_0_4 : hatDetE (R := ℤ) witnessCoeff 0 4 = -2667 := by
  rw [hatDetE_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hatMatE_apply]
  decide

private theorem genericWeightDet_witnessWeight_1 :
    genericWeightDet (circleMoment witnessWeight) 0 1 = -(1 : ℂ) / 16 := by
  rw [genericWeightDet_def, show 2 * 1 = 2 by omega, show 2 - 1 = 1 by omega,
    show (0 : ℤ) + 1 = 1 by ring]
  rw [detE_circleMoment_witnessWeight, hatDetE_circleMoment_witnessWeight,
    detE_circleMoment_witnessWeight, hatDetE_circleMoment_witnessWeight,
    detE_circleMoment_witnessWeight, detE_circleMoment_witnessWeight]
  rw [detE_witnessCoeff_1_2, hatDetE_witnessCoeff_0_1, detE_witnessCoeff_1_1,
    hatDetE_witnessCoeff_0_2, detE_witnessCoeff_0_2, detE_witnessCoeff_0_1]
  norm_num

private theorem genericWeightDet_witnessWeight_2 :
    genericWeightDet (circleMoment witnessWeight) 0 2 = -(212 : ℂ) / 161 := by
  rw [genericWeightDet_def, show 2 * 2 = 4 by omega, show 4 - 1 = 3 by omega,
    show (0 : ℤ) + 1 = 1 by ring]
  rw [detE_circleMoment_witnessWeight, hatDetE_circleMoment_witnessWeight,
    detE_circleMoment_witnessWeight, hatDetE_circleMoment_witnessWeight,
    detE_circleMoment_witnessWeight, detE_circleMoment_witnessWeight]
  rw [detE_witnessCoeff_1_4, hatDetE_witnessCoeff_0_3, detE_witnessCoeff_1_3,
    hatDetE_witnessCoeff_0_4, detE_witnessCoeff_0_4, detE_witnessCoeff_0_3]
  norm_num

end WitnessDets

/-! ### Verified Erratum 2 Counterexample and Joint Non-Vacuity Witness -/

section Erratum2AndJointWitness

/-- Concrete verification of Erratum 2 on `witnessWeight` at `m = 1, r = 0`: every `detD` entry
appearing in both the repaired identity `gCoeff_div_gCoeff_two_mul_sub_two` and the printed
Eq. (274) (`GW2.tex:4513`) is nonzero, `IsYRHPSolution witnessWeight 1 0` holds, the
repaired ratio equals `13 / 48`, and the printed formula with `2m` gives `5611 / 17066 ≠ 13 / 48`.
-/
theorem witnessWeight_erratum2_gRatio :
    detD (circleMoment witnessWeight) 0 0 ≠ 0 ∧
    detD (circleMoment witnessWeight) 0 1 ≠ 0 ∧
    detD (circleMoment witnessWeight) 0 2 ≠ 0 ∧
    detD (circleMoment witnessWeight) 0 3 ≠ 0 ∧
    detD (circleMoment witnessWeight) (-2) 1 ≠ 0 ∧
    detD (circleMoment witnessWeight) (-2) 2 ≠ 0 ∧
    detD (circleMoment witnessWeight) (-2) 3 ≠ 0 ∧
    detD (circleMoment witnessWeight) (-1) 0 ≠ 0 ∧
    detD (circleMoment witnessWeight) (-1) 2 ≠ 0 ∧
    detD (circleMoment witnessWeight) (-1) 3 ≠ 0 ∧
    detD (circleMoment witnessWeight) (-3) 1 ≠ 0 ∧
    detD (circleMoment witnessWeight) (-3) 3 ≠ 0 ∧
    IsYRHPSolution witnessWeight 1 0 (matrixY witnessWeight 0 1) ∧
    gCoeff (circleMoment witnessWeight) 0 (2 * 1 - 1) /
        gCoeff (circleMoment witnessWeight) 0 (2 * 1 - 2) =
      recCoeffDelta (circleMoment witnessWeight) 0 (2 * 1 - 2) +
        recCoeffEta (circleMoment witnessWeight) (0 - 2) (2 * 1 - 2) ∧
    gCoeff (circleMoment witnessWeight) 0 (2 * 1 - 1) /
        gCoeff (circleMoment witnessWeight) 0 (2 * 1 - 2) = (13 : ℂ) / 48 ∧
    recCoeffDelta (circleMoment witnessWeight) 0 (2 * 1) +
        recCoeffEta (circleMoment witnessWeight) (0 - 2) (2 * 1) = (5611 : ℂ) / 17066 ∧
    gCoeff (circleMoment witnessWeight) 0 (2 * 1 - 1) /
        gCoeff (circleMoment witnessWeight) 0 (2 * 1 - 2) ≠
      recCoeffDelta (circleMoment witnessWeight) 0 (2 * 1) +
        recCoeffEta (circleMoment witnessWeight) (0 - 2) (2 * 1) := by
  have hD00 : detD (circleMoment witnessWeight) 0 0 ≠ 0 := by rw [wdetD_0_0]; norm_num
  have hD01 : detD (circleMoment witnessWeight) 0 1 ≠ 0 := by rw [wdetD_0_1]; norm_num
  have hD02 : detD (circleMoment witnessWeight) 0 2 ≠ 0 := by rw [wdetD_0_2]; norm_num
  have hD03 : detD (circleMoment witnessWeight) 0 3 ≠ 0 := by rw [wdetD_0_3]; norm_num
  have hDm21 : detD (circleMoment witnessWeight) (-2) 1 ≠ 0 := by rw [wdetD_m2_1]; norm_num
  have hDm22 : detD (circleMoment witnessWeight) (-2) 2 ≠ 0 := by rw [wdetD_m2_2]; norm_num
  have hDm23 : detD (circleMoment witnessWeight) (-2) 3 ≠ 0 := by rw [wdetD_m2_3]; norm_num
  have hDm10 : detD (circleMoment witnessWeight) (-1) 0 ≠ 0 := by rw [wdetD_m1_0]; norm_num
  have hDm12 : detD (circleMoment witnessWeight) (-1) 2 ≠ 0 := by rw [wdetD_m1_2]; norm_num
  have hDm13 : detD (circleMoment witnessWeight) (-1) 3 ≠ 0 := by rw [wdetD_m1_3]; norm_num
  have hDm31 : detD (circleMoment witnessWeight) (-3) 1 ≠ 0 := by rw [wdetD_m3_1]; norm_num
  have hDm33 : detD (circleMoment witnessWeight) (-3) 3 ≠ 0 := by rw [wdetD_m3_3]; norm_num
  obtain ⟨H, hH⟩ := witnessWeight_holder
  have hY1 : IsYRHPSolution witnessWeight 1 0 (matrixY witnessWeight 0 1) :=
    matrixY_isYRHPSolution (m := 1) le_rfl (by norm_num) (by norm_num) hH
      (by simpa only [Nat.mul_one] using hD02)
      (by simpa only [Nat.mul_one, Nat.reduceSub] using hD01)
      (by simpa only [Nat.mul_one, Nat.reduceSub] using hD00)
      (by simpa only [Nat.mul_one, Nat.reduceSub, zero_sub] using hDm21)
  have hrep := gCoeff_div_gCoeff_two_mul_sub_two (circleMoment witnessWeight) 0 (m := 1) le_rfl
    (by simpa only [Nat.mul_one, Nat.reduceSub, zero_sub] using hDm10)
    (by simpa only [Nat.mul_one, Nat.reduceSub] using hD01)
    (by simpa only [Nat.mul_one, Nat.reduceSub, zero_sub] using hDm21)
    (by simpa only [Nat.mul_one, Nat.reduceSub] using hD00)
  have hlhs : gCoeff (circleMoment witnessWeight) 0 (2 * 1 - 1) /
      gCoeff (circleMoment witnessWeight) 0 (2 * 1 - 2) = (13 : ℂ) / 48 := by
    rw [show 2 * 1 - 1 = 1 by omega, show 2 * 1 - 2 = 0 by omega,
      gCoeff_def, gCoeff_def, show (0 : ℤ) - 2 = -2 by ring,
      wdetD_m2_2, wdetD_0_1, wdetD_m2_1, wdetD_0_0]
    norm_num
  have hrhs : recCoeffDelta (circleMoment witnessWeight) 0 (2 * 1) +
      recCoeffEta (circleMoment witnessWeight) (0 - 2) (2 * 1) = (5611 : ℂ) / 17066 := by
    rw [show 2 * 1 = 2 by omega, recCoeffDelta_def, recCoeffEta_def, normH_def, normH_def,
      show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) - 2 = -2 by ring,
      show (-2 : ℤ) + 2 = 0 by ring, show (-2 : ℤ) - 1 = -3 by ring,
      show (-2 : ℤ) + 1 = -1 by ring,
      wdetD_m1_3, wdetD_m1_2, wdetD_0_3, wdetD_0_2, wdetD_m2_3, wdetD_m3_3]
    norm_num
  refine ⟨hD00, hD01, hD02, hD03, hDm21, hDm22, hDm23, hDm10, hDm12, hDm13, hDm31, hDm33,
    hY1, hrep, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- **Verified Erratum 2 (Eq. (274), `GW2.tex:4513`)**: there exists a $(1/2)$-Hölder,
strictly nonvanishing (`3 ≤ ‖w ζ‖`) unit-circle weight `w` for which `IsYRHPSolution w 1 0`
holds and every determinant appearing in Eq. (274) (both repaired and printed) is
nonzero, yet `gCoeff (circleMoment w) 0 (2 * 1 - 1) / gCoeff (circleMoment w) 0 (2 * 1 - 2) ≠
recCoeffDelta (circleMoment w) 0 (2 * 1) + recCoeffEta (circleMoment w) (0 - 2) (2 * 1)`. -/
theorem erratum2_gRatio_counterexample :
    ∃ w : ℂ → ℂ,
      (∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
        ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ ((1 : ℝ) / 2)) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, 3 ≤ ‖w ζ‖) ∧
      detD (circleMoment w) 0 1 ≠ 0 ∧
      detD (circleMoment w) 0 2 ≠ 0 ∧
      detD (circleMoment w) 0 3 ≠ 0 ∧
      detD (circleMoment w) (-2) 1 ≠ 0 ∧
      detD (circleMoment w) (-2) 2 ≠ 0 ∧
      detD (circleMoment w) (-2) 3 ≠ 0 ∧
      detD (circleMoment w) (-1) 2 ≠ 0 ∧
      detD (circleMoment w) (-1) 3 ≠ 0 ∧
      detD (circleMoment w) (-3) 3 ≠ 0 ∧
      IsYRHPSolution w 1 0 (matrixY w 0 1) ∧
      gCoeff (circleMoment w) 0 (2 * 1 - 1) / gCoeff (circleMoment w) 0 (2 * 1 - 2) ≠
        recCoeffDelta (circleMoment w) 0 (2 * 1) +
          recCoeffEta (circleMoment w) (0 - 2) (2 * 1) := by
  have h := witnessWeight_erratum2_gRatio
  exact ⟨witnessWeight, witnessWeight_holder, witnessWeight_norm_ge_three,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Joint Non-Vacuity Witness**: `witnessWeight` is `(1/2)`-Hölder continuous and strictly
nonvanishing on `Metric.sphere 0 1`, and simultaneously satisfies:
1. `IsYRHPSolution` (Theorem 3) at `(m = 1, r = 0)` and `(m = 2, r = 0)`;
2. `matrixY_origin_nondegeneracy` (`Y_{33}(0) ≠ 0` and the `2 × 2` origin determinant `≠ 0`) at
   `(m = 1, r = 0)` and `(m = 2, r = 0)`;
3. All Section 8 determinant nonvanishing hypotheses (`matrixPsi_eq_matrixPsiPoly`,
   `matrixY_succ_eq_matrixPsiPoly_mul`, `rhp_four_term_recurrence`, `rhp_aux_equation`,
   `polyP_pure_recurrence_even_of_rhp` at `m = 1, r = 0`, and
   `section8_circDetD_dodgson_from_polyQ_deriv` at `n = 3, r = 0`);
4. `IsXRHPSolution` (Theorem 5) at `(m = 1, s = 0)` and `(m = 2, s = 0)`. -/
theorem joint_nonvacuity_witness :
    (∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖witnessWeight ζ - witnessWeight η‖ ≤ H * ‖ζ - η‖ ^ ((1 : ℝ) / 2)) ∧
    (∀ ζ ∈ sphere (0 : ℂ) 1, 3 ≤ ‖witnessWeight ζ‖) ∧
    IsYRHPSolution witnessWeight 1 0 (matrixY witnessWeight 0 1) ∧
    IsYRHPSolution witnessWeight 2 0 (matrixY witnessWeight 0 2) ∧
    (matrixY witnessWeight 0 1 0 2 2 ≠ 0 ∧
      matrixY witnessWeight 0 1 0 1 2 *
          ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY witnessWeight 0 1 z 2 2) 0) -
        ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY witnessWeight 0 1 z 1 2) 0) *
          matrixY witnessWeight 0 1 0 2 2 ≠ 0) ∧
    (matrixY witnessWeight 0 2 0 2 2 ≠ 0 ∧
      matrixY witnessWeight 0 2 0 1 2 *
          ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY witnessWeight 0 2 z 2 2) 0) -
        ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY witnessWeight 0 2 z 1 2) 0) *
          matrixY witnessWeight 0 2 0 2 2 ≠ 0) ∧
    (∀ z ∉ sphere (0 : ℂ) 1,
      matrixPsi (matrixY witnessWeight 0 2) (matrixY witnessWeight 0 1) z =
        matrixPsiPoly (matrixY2Exact witnessWeight 0 2) (matrixY2Exact witnessWeight 0 1) z) ∧
    (detD (circleMoment witnessWeight) 0 0 ≠ 0 ∧
      detD (circleMoment witnessWeight) 0 1 ≠ 0 ∧
      detD (circleMoment witnessWeight) 0 2 ≠ 0 ∧
      detD (circleMoment witnessWeight) 0 3 ≠ 0 ∧
      detD (circleMoment witnessWeight) 0 4 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-1) 0 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-1) 1 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-1) 2 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-2) 0 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-2) 1 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-2) 2 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-2) 3 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-3) 1 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-3) 2 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-4) 0 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-4) 1 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-4) 2 ≠ 0 ∧
      detD (circleMoment witnessWeight) (-4) 3 ≠ 0) ∧
    IsXRHPSolution witnessWeight 1 0 (matrixX witnessWeight 0 1) ∧
    IsXRHPSolution witnessWeight 2 0 (matrixX witnessWeight 0 2) := by
  have hD00 : detD (circleMoment witnessWeight) 0 0 ≠ 0 := by rw [wdetD_0_0]; norm_num
  have hD01 : detD (circleMoment witnessWeight) 0 1 ≠ 0 := by rw [wdetD_0_1]; norm_num
  have hD02 : detD (circleMoment witnessWeight) 0 2 ≠ 0 := by rw [wdetD_0_2]; norm_num
  have hD03 : detD (circleMoment witnessWeight) 0 3 ≠ 0 := by rw [wdetD_0_3]; norm_num
  have hD04 : detD (circleMoment witnessWeight) 0 4 ≠ 0 := by
    rw [detD_circleMoment_witnessWeight, detD_witnessCoeff_0_4]; norm_num
  have hDm10 : detD (circleMoment witnessWeight) (-1) 0 ≠ 0 := by rw [wdetD_m1_0]; norm_num
  have hDm11 : detD (circleMoment witnessWeight) (-1) 1 ≠ 0 := by rw [wdetD_m1_1]; norm_num
  have hDm12 : detD (circleMoment witnessWeight) (-1) 2 ≠ 0 := by rw [wdetD_m1_2]; norm_num
  have hDm20 : detD (circleMoment witnessWeight) (-2) 0 ≠ 0 := by rw [wdetD_m2_0]; norm_num
  have hDm21 : detD (circleMoment witnessWeight) (-2) 1 ≠ 0 := by rw [wdetD_m2_1]; norm_num
  have hDm22 : detD (circleMoment witnessWeight) (-2) 2 ≠ 0 := by rw [wdetD_m2_2]; norm_num
  have hDm23 : detD (circleMoment witnessWeight) (-2) 3 ≠ 0 := by rw [wdetD_m2_3]; norm_num
  have hDm31 : detD (circleMoment witnessWeight) (-3) 1 ≠ 0 := by rw [wdetD_m3_1]; norm_num
  have hDm32 : detD (circleMoment witnessWeight) (-3) 2 ≠ 0 := by rw [wdetD_m3_2]; norm_num
  have hDm40 : detD (circleMoment witnessWeight) (-4) 0 ≠ 0 := by rw [wdetD_m4_0]; norm_num
  have hDm41 : detD (circleMoment witnessWeight) (-4) 1 ≠ 0 := by rw [wdetD_m4_1]; norm_num
  have hDm42 : detD (circleMoment witnessWeight) (-4) 2 ≠ 0 := by rw [wdetD_m4_2]; norm_num
  have hDm43 : detD (circleMoment witnessWeight) (-4) 3 ≠ 0 := by rw [wdetD_m4_3]; norm_num
  have hE00 : detE (circleMoment witnessWeight) 0 0 ≠ 0 := by
    rw [detE_circleMoment_witnessWeight, detE_witnessCoeff_0_0]; norm_num
  have hE01 : detE (circleMoment witnessWeight) 0 1 ≠ 0 := by
    rw [detE_circleMoment_witnessWeight, detE_witnessCoeff_0_1]; norm_num
  have hE02 : detE (circleMoment witnessWeight) 0 2 ≠ 0 := by
    rw [detE_circleMoment_witnessWeight, detE_witnessCoeff_0_2]; norm_num
  have hE03 : detE (circleMoment witnessWeight) 0 3 ≠ 0 := by
    rw [detE_circleMoment_witnessWeight, detE_witnessCoeff_0_3]; norm_num
  have hE04 : detE (circleMoment witnessWeight) 0 4 ≠ 0 := by
    rw [detE_circleMoment_witnessWeight, detE_witnessCoeff_0_4]; norm_num
  have hgen1 : genericWeightDet (circleMoment witnessWeight) 0 1 ≠ 0 := by
    rw [genericWeightDet_witnessWeight_1]; norm_num
  have hgen2 : genericWeightDet (circleMoment witnessWeight) 0 2 ≠ 0 := by
    rw [genericWeightDet_witnessWeight_2]; norm_num
  obtain ⟨H, hH⟩ := witnessWeight_holder
  have hY1 : IsYRHPSolution witnessWeight 1 0 (matrixY witnessWeight 0 1) :=
    matrixY_isYRHPSolution (m := 1) le_rfl (by norm_num) (by norm_num) hH
      (by simpa only [Nat.mul_one] using hD02)
      (by simpa only [Nat.mul_one, Nat.reduceSub] using hD01)
      (by simpa only [Nat.mul_one, Nat.reduceSub] using hD00)
      (by simpa only [Nat.mul_one, Nat.reduceSub, zero_sub] using hDm21)
  have hY2 : IsYRHPSolution witnessWeight 2 0 (matrixY witnessWeight 0 2) :=
    matrixY_isYRHPSolution (m := 2) (by omega) (by norm_num) (by norm_num) hH
      (by simpa only [Nat.reduceMul] using hD04)
      (by simpa only [Nat.reduceMul, Nat.reduceSub] using hD03)
      (by simpa only [Nat.reduceMul, Nat.reduceSub] using hD02)
      (by simpa only [Nat.reduceMul, Nat.reduceSub, zero_sub] using hDm23)
  have hOrig1 := matrixY_origin_nondegeneracy (w := witnessWeight) (r := 0) (m := 1) le_rfl
    circleIntegrable_witnessWeight
    (by simpa only [Nat.mul_one] using hD02)
    (by simpa only [Nat.mul_one, Nat.reduceSub] using hD01)
    (by simpa only [Nat.mul_one, Nat.reduceSub] using hD00)
    (by simpa only [Nat.mul_one, Nat.reduceSub, zero_sub] using hDm21)
  have hOrig2 := matrixY_origin_nondegeneracy (w := witnessWeight) (r := 0) (m := 2) (by omega)
    circleIntegrable_witnessWeight
    (by simpa only [Nat.reduceMul] using hD04)
    (by simpa only [Nat.reduceMul, Nat.reduceSub] using hD03)
    (by simpa only [Nat.reduceMul, Nat.reduceSub] using hD02)
    (by simpa only [Nat.reduceMul, Nat.reduceSub, zero_sub] using hDm23)
  have hO1 := matrixY_asymptotic_with_Y2 circleIntegrable_witnessWeight (r := 0) (m := 1) le_rfl
    (by simpa only [Nat.mul_one] using hD02)
    (by simpa only [Nat.mul_one, Nat.reduceSub] using hD01)
    (by simpa only [Nat.mul_one, Nat.reduceSub] using hD00)
    (by simpa only [Nat.mul_one, Nat.reduceSub, zero_sub] using hDm21)
  have hO2 := matrixY_asymptotic_with_Y2 circleIntegrable_witnessWeight (r := 0) (m := 2) (by omega)
    (by simpa only [Nat.reduceMul] using hD04)
    (by simpa only [Nat.reduceMul, Nat.reduceSub] using hD03)
    (by simpa only [Nat.reduceMul, Nat.reduceSub] using hD02)
    (by simpa only [Nat.reduceMul, Nat.reduceSub, zero_sub] using hDm23)
  have hPsi : ∀ z ∉ sphere (0 : ℂ) 1,
      matrixPsi (matrixY witnessWeight 0 2) (matrixY witnessWeight 0 1) z =
        matrixPsiPoly (matrixY2Exact witnessWeight 0 2) (matrixY2Exact witnessWeight 0 1) z :=
    matrixPsi_eq_matrixPsiPoly hY1.toCore hY2.toCore hO1 hO2
  have hX1 : IsXRHPSolution witnessWeight 1 0 (matrixX witnessWeight 0 1) :=
    matrixX_isXRHPSolution (m := 1) le_rfl (by norm_num) (by norm_num) hH
      (by simpa only [Nat.mul_one] using hE02)
      (by simpa only [Nat.mul_one, Nat.reduceSub] using hE01)
      (by simpa only [Nat.mul_one, Nat.reduceSub] using hE00) hgen1
  have hX2 : IsXRHPSolution witnessWeight 2 0 (matrixX witnessWeight 0 2) :=
    matrixX_isXRHPSolution (m := 2) (by omega) (by norm_num) (by norm_num) hH
      (by simpa only [Nat.reduceMul] using hE04)
      (by simpa only [Nat.reduceMul, Nat.reduceSub] using hE03)
      (by simpa only [Nat.reduceMul, Nat.reduceSub] using hE02) hgen2
  exact ⟨witnessWeight_holder, witnessWeight_norm_ge_three, hY1, hY2,
    ⟨hOrig1.2.1, hOrig1.2.2.2⟩, ⟨hOrig2.2.1, hOrig2.2.2.2⟩, hPsi,
    ⟨hD00, hD01, hD02, hD03, hD04, hDm10, hDm11, hDm12, hDm20, hDm21, hDm22, hDm23,
      hDm31, hDm32, hDm40, hDm41, hDm42, hDm43⟩, hX1, hX2⟩

end Erratum2AndJointWitness

end Papers.arxiv_2607_00231
