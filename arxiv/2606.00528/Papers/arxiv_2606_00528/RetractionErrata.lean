module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markjoe O. Uba, "Perturbation-resilient
   inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings",
   arXiv:2606.00528, https://arxiv.org/abs/2606.00528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00528.InertialHybridRetraction
public import Papers.arxiv_2606_00528.PowerGenerator

/-!
# Counterexample to the Literal Generalized Nonexpansive Retraction Condition

This module formalizes an explicit counterexample on the uniformly smooth, uniformly convex,
reflexive real Banach space $\ell^4_2 = (\mathbb{R}^2, \|\cdot\|_4)$ showing that the literal
inequality $\phi(R_D x, R_D y) \le \phi(x, y)$ (`IsPaperLiteralSunnyGenNonexpRetract`) fails
for `lem:retract-characterization`, `lem:common-retract`, and `thm:main`, whereas the standard
Kohsaka–Takahashi condition $\phi(R_D x, z) \le \phi(x, z)$ for $z \in D$
(`IsSunnyGenNonexpRetract`) holds.

## Main declarations

- `dualityMap_piLp_eq`, `dualityMap_piLp_single`: explicit formulas for `NormedSpace.dualityMap ℝ`
  on finite-dimensional $\ell^r_d$ spaces (`1 < r`).
- `axisZero`, `reflectSecond`: the horizontal coordinate axis $D = \mathbb{R} \times \{0\}$ and
  vertical reflection $(x_0, x_1) \mapsto (x_0, -x_1)$ on $\ell^4_2$.
- `counterexample_lem_retract_characterization`, `counterexample_lem_common_retract`,
  `counterexample_thm_main_literal`: existential counterexamples witnessing the failure of the
  literal inequality in a uniformly smooth, uniformly convex, reflexive Banach space.

## Source correspondence

- `Inertial_Bregman-Fejer__Arxiv_v2.tex` (`arXiv:2606.00528v3`),
  Section 2,
  Section 3.
-/

public section

namespace Papers.arxiv_2606_00528

open Filter Set
open scoped ENNReal Topology

/-! ### Explicit Normalized Duality Map on Finite-Dimensional $\ell^r$ Spaces -/

section PiLpDualityMap

private lemma powerGradCLM_apply_self' {r : ℝ} (hr : 1 < r) {d : ℕ}
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    powerGradCLM r x x = ‖x‖ ^ r := by
  rw [powerGradCLM_apply, piLp_norm_rpow_eq_sum hr x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne (x j) 0 with h0 | hne
  · simp [h0, Real.zero_rpow (by linarith : r ≠ 0)]
  · have hpos : 0 < |x j| := abs_pos.mpr hne
    have hsq : x j * x j = |x j| ^ (2 : ℝ) := by rw [← sq, ← sq_abs, Real.rpow_two]
    rw [mul_assoc, hsq, ← Real.rpow_add hpos]
    ring_nf

/-- Explicit formula for the normalized duality map on finite-dimensional `ℓ^r_d` (`1 < r`):
`dualityMap ℝ x = (‖x‖ ^ (2 - r)) • powerGradCLM r x`. -/
theorem dualityMap_piLp_eq {r : ℝ} (hr : 1 < r) {d : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    [NormedSpace.IsSmoothNorm (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))]
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    NormedSpace.dualityMap ℝ x = (‖x‖ ^ (2 - r)) • powerGradCLM r x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hgrad : powerGradCLM r (0 : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) = 0 := by
      ext y
      simp [powerGradCLM_apply]
    simp [hgrad]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmem : (‖x‖ ^ (2 - r)) • powerGradCLM r x ∈ TauCeti.dualitySet ℝ x := by
      rw [TauCeti.mem_dualitySet_iff]
      refine ⟨?_, ?_⟩
      · simp only [smul_apply, smul_eq_mul,
          powerGradCLM_apply_self' hr x, RCLike.ofReal_real_eq_id, id_eq]
        rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_two]
      · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
          norm_powerGradCLM hr x, ← Real.rpow_add hx_pos]
        norm_num
    exact (NormedSpace.eq_dualityMap_of_mem_dualitySet hmem).symm

/-- Coordinate-axis evaluation of the normalized duality map on finite-dimensional `ℓ^r_d`:
`dualityMap ℝ (PiLp.single (ENNReal.ofReal r) j t) = t • PiLp.proj (ENNReal.ofReal r) _ j`. -/
theorem dualityMap_piLp_single {r : ℝ} (hr : 1 < r) {d : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    [NormedSpace.IsSmoothNorm (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))]
    (j : Fin d) (t : ℝ) :
    NormedSpace.dualityMap ℝ
        (PiLp.single (ENNReal.ofReal r) j t : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) =
      t • PiLp.proj (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) j := by
  have hsingle : (PiLp.single (ENNReal.ofReal r) j t :
      PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) =
      t • (PiLp.single (ENNReal.ofReal r) j (1 : ℝ) :
        PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) := by
    ext i
    simp [PiLp.smul_apply, PiLp.single_apply]
  rw [hsingle, NormedSpace.dualityMap_smul, star_trivial]
  congr 1
  ext y
  rw [dualityMap_piLp_eq hr]
  have hnorm : ‖(PiLp.single (ENNReal.ofReal r) j (1 : ℝ) :
      PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))‖ = 1 := by
    simp [PiLp.norm_single]
  rw [hnorm, Real.one_rpow, one_smul, powerGradCLM_apply]
  simp [PiLp.single_apply]

end PiLpDualityMap

/-! ### Horizontal Axis and Vertical Reflection on $\ell^4_2$ -/

section L4Objects

/-- Horizontal coordinate axis `{z | z 1 = 0}` in `PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)`.
-/
def axisZero : Set (PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)) :=
  {z | z 1 = 0}

/-- Defining set expression for `axisZero`. -/
theorem axisZero_def :
    axisZero = {z : PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ) | z 1 = 0} := by
  rfl

/-- Membership characterization for `axisZero`. -/
@[simp, grind =]
theorem mem_axisZero_iff {z : PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)} :
    z ∈ axisZero ↔ z 1 = 0 :=
  Iff.rfl

/-- `axisZero` is nonempty. -/
theorem axisZero_nonempty : axisZero.Nonempty :=
  ⟨0, by simp [mem_axisZero_iff]⟩

/-- `axisZero` is convex. -/
theorem convex_axisZero : Convex ℝ axisZero := by
  intro x hx y hy a b _ _ _
  rw [mem_axisZero_iff] at hx hy ⊢
  simp [PiLp.add_apply, PiLp.smul_apply, hx, hy]

/-- Reflection `(x 0, x 1) ↦ (x 0, -x 1)` on `PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)`. -/
def reflectSecond (x : PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)) :
    PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal 4) fun i : Fin 2 ↦ if i = 0 then x 0 else -x 1

/-- Defining expression for `reflectSecond`. -/
theorem reflectSecond_def (x : PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)) :
    reflectSecond x =
      WithLp.toLp (ENNReal.ofReal 4) fun i : Fin 2 ↦ if i = 0 then x 0 else -x 1 := by
  rfl

/-- Coordinate evaluation formula for `reflectSecond`. -/
@[simp, grind =]
theorem reflectSecond_apply (x : PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    reflectSecond x i = if i = 0 then x 0 else -x 1 := by
  rw [reflectSecond_def]

/-- The fixed-point set of `reflectSecond` is `axisZero`. -/
@[simp]
theorem fixedPoints_reflectSecond : Function.fixedPoints reflectSecond = axisZero := by
  ext x
  rw [Function.mem_fixedPoints, Function.IsFixedPt, mem_axisZero_iff, PiLp.ext_iff,
    Fin.forall_fin_two]
  simp only [reflectSecond_apply, ↓reduceIte, true_and]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  constructor <;> intro h <;> linarith

end L4Objects

/-! ### $\ell^4_2$ Calculations and Existential Counterexample Theorems -/

section L4Counterexamples

private abbrev L4 : Type := PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)

private local instance instFactL4 : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) :=
  fact_one_le_ofReal (by norm_num)

private local instance instUniformConvexL4 : UniformConvexSpace L4 :=
  uniformConvexSpace_piLp (by norm_num) 2

private local instance instIsUniformlySmoothL4 : NormedSpace.IsUniformlySmooth L4 :=
  isUniformlySmooth_piLp (by norm_num) 2

private lemma abs_rpow_four_eq (u : ℝ) : |u| ^ (4 : ℝ) = u ^ 4 := by
  calc
    |u| ^ (4 : ℝ) = |u| ^ ((4 : ℕ) : ℝ) := by norm_num
    _ = |u| ^ (4 : ℕ) := Real.rpow_natCast _ 4
    _ = (|u| ^ 2) ^ 2 := by ring
    _ = (u ^ 2) ^ 2 := by rw [sq_abs]
    _ = u ^ 4 := by ring

private lemma abs_rpow_two_mul_eq (u : ℝ) : |u| ^ ((4 : ℝ) - 2) * u = u ^ 3 := by
  calc
    |u| ^ ((4 : ℝ) - 2) * u = |u| ^ ((2 : ℕ) : ℝ) * u := by norm_num
    _ = |u| ^ (2 : ℕ) * u := by rw [Real.rpow_natCast]
    _ = u ^ 2 * u := by rw [sq_abs]
    _ = u ^ 3 := by ring

private lemma l4_norm_rpow_four (x : L4) : ‖x‖ ^ (4 : ℝ) = x 0 ^ 4 + x 1 ^ 4 := by
  rw [piLp_norm_rpow_eq_sum (by norm_num : (1 : ℝ) < 4) x, Fin.sum_univ_two,
    abs_rpow_four_eq, abs_rpow_four_eq]

private lemma l4_dualityMap_apply (x y : L4) :
    NormedSpace.dualityMap ℝ x y = ‖x‖ ^ (-2 : ℝ) * (x 0 ^ 3 * y 0 + x 1 ^ 3 * y 1) := by
  rw [dualityMap_piLp_eq (by norm_num : (1 : ℝ) < 4) x, smul_apply,
    smul_eq_mul, powerGradCLM_apply, Fin.sum_univ_two, abs_rpow_two_mul_eq, abs_rpow_two_mul_eq]
  norm_num

private def l4E0 : L4 := PiLp.single (ENNReal.ofReal 4) (0 : Fin 2) (1 : ℝ)
private def l4E1 : L4 := PiLp.single (ENNReal.ofReal 4) (1 : Fin 2) (1 : ℝ)
private def l4X0 : L4 := l4E0 + l4E1
private def l4Y0 : L4 := l4E1

private lemma l4_eq_sum_single (y : L4) : y = y 0 • l4E0 + y 1 • l4E1 := by
  ext i
  fin_cases i <;> simp [l4E0, l4E1, PiLp.add_apply, PiLp.smul_apply]

private lemma isClosed_axisZero : IsClosed axisZero := by
  rw [axisZero_def]
  exact isClosed_eq (PiLp.continuous_apply (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ) 1)
    continuous_const

private lemma image_dualityMap_axisZero :
    NormedSpace.dualityMap ℝ '' axisZero = {xStar : StrongDual ℝ L4 | xStar l4E1 = 0} := by
  ext xStar
  simp only [mem_image, mem_axisZero_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz1, rfl⟩
    have hz : z = z 0 • l4E0 := by
      conv_lhs => rw [l4_eq_sum_single z]
      simp [hz1]
    rw [hz, NormedSpace.dualityMap_smul, star_trivial, smul_apply,
      l4E0, dualityMap_piLp_single (by norm_num : (1 : ℝ) < 4) 0 1, one_smul]
    simp [l4E1]
  · intro hxStar
    refine ⟨xStar l4E0 • l4E0, ?_, ?_⟩
    · simp [l4E0, PiLp.smul_apply]
    · rw [NormedSpace.dualityMap_smul, star_trivial, l4E0,
        dualityMap_piLp_single (by norm_num : (1 : ℝ) < 4) 0 1, one_smul]
      ext y
      conv_rhs => rw [l4_eq_sum_single y]
      simp [l4E0, map_add, map_smul, hxStar, smul_eq_mul, mul_comm]

private lemma isClosed_image_dualityMap_axisZero :
    IsClosed (NormedSpace.dualityMap ℝ '' axisZero) := by
  rw [image_dualityMap_axisZero]
  exact isClosed_eq (ContinuousLinearMap.apply ℝ ℝ l4E1).continuous continuous_const

private lemma convex_image_dualityMap_axisZero :
    Convex ℝ (NormedSpace.dualityMap ℝ '' axisZero) := by
  rw [image_dualityMap_axisZero]
  intro uStar hu vStar hv a b _ _ _
  rw [mem_ofPred_eq] at hu hv ⊢
  simp [hu, hv]

private lemma continuous_reflectSecond : Continuous reflectSecond := by
  have hpi : Continuous (fun x : L4 ↦ fun i : Fin 2 ↦ reflectSecond x i) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simpa using PiLp.continuous_apply (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ) 0
    · simpa using (PiLp.continuous_apply (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ) 1).neg
  exact (PiLp.continuous_toLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)).comp hpi

private lemma isGenNonexpansive_reflectSecond : IsGenNonexpansive reflectSecond := by
  rw [isGenNonexpansive_iff, fixedPoints_reflectSecond]
  refine ⟨axisZero_nonempty, fun x p hp ↦ ?_⟩
  rw [mem_axisZero_iff] at hp
  have hnorm : ‖reflectSecond x‖ = ‖x‖ := by
    have h4 : ‖reflectSecond x‖ ^ (4 : ℝ) = ‖x‖ ^ (4 : ℝ) := by
      rw [l4_norm_rpow_four, l4_norm_rpow_four]
      simp [reflectSecond_apply]
      ring
    calc
      ‖reflectSecond x‖ = (‖reflectSecond x‖ ^ (4 : ℝ)) ^ ((4 : ℝ)⁻¹) :=
        (Real.rpow_rpow_inv (norm_nonneg _) (by norm_num)).symm
      _ = (‖x‖ ^ (4 : ℝ)) ^ ((4 : ℝ)⁻¹) := by rw [h4]
      _ = ‖x‖ := Real.rpow_rpow_inv (norm_nonneg _) (by norm_num)
  have hdual : NormedSpace.dualityMap ℝ p (reflectSecond x) = NormedSpace.dualityMap ℝ p x := by
    rw [l4_dualityMap_apply, l4_dualityMap_apply]
    simp [hp, reflectSecond_apply]
  rw [phi_def, phi_def, hnorm, hdual]

private lemma norm_l4E0 : ‖l4E0‖ = 1 := by
  simp [l4E0, PiLp.norm_single]

private lemma norm_l4E1 : ‖l4E1‖ = 1 := by
  simp [l4E1, PiLp.norm_single]

private lemma norm_sq_l4X0 : ‖l4X0‖ ^ 2 = √2 := by
  have h4 : 2 = (‖l4X0‖ ^ 2) ^ 2 := by
    have h4' : ‖l4X0‖ ^ (4 : ℝ) = 2 := by
      rw [l4_norm_rpow_four]
      simp [l4X0, l4E0, l4E1, PiLp.add_apply]
      norm_num
    calc
      (2 : ℝ) = ‖l4X0‖ ^ (4 : ℝ) := h4'.symm
      _ = ‖l4X0‖ ^ ((4 : ℕ) : ℝ) := by norm_num
      _ = ‖l4X0‖ ^ (4 : ℕ) := Real.rpow_natCast _ 4
      _ = (‖l4X0‖ ^ 2) ^ 2 := by ring
  exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (sq_nonneg _)).mpr h4).symm

private lemma phi_l4X0_l4Y0 : phi l4X0 l4Y0 = √2 - 1 := by
  rw [phi_def, norm_sq_l4X0, l4Y0, norm_l4E1, l4E1,
    dualityMap_piLp_single (by norm_num : (1 : ℝ) < 4) 1 1, one_smul]
  simp [l4X0, l4E0, l4E1, PiLp.add_apply]
  ring

private lemma phi_l4X0_l4E0 : phi l4X0 l4E0 = √2 - 1 := by
  rw [phi_def, norm_sq_l4X0, norm_l4E0, l4E0,
    dualityMap_piLp_single (by norm_num : (1 : ℝ) < 4) 0 1, one_smul]
  simp [l4X0, l4E0, l4E1, PiLp.add_apply]
  ring

private lemma phi_l4E0_zero : phi l4E0 (0 : L4) = 1 := by
  rw [phi_def, norm_l4E0]
  simp

private lemma phi_l4Y0_zero : phi l4Y0 (0 : L4) = 1 := by
  rw [phi_def, l4Y0, norm_l4E1]
  simp

private lemma phi_l4X0_l4Y0_lt_phi_l4E0_zero : phi l4X0 l4Y0 < phi l4E0 (0 : L4) := by
  rw [phi_l4X0_l4Y0, phi_l4E0_zero]
  have hsqrt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

private lemma axisZero_subset_halfspace :
    axisZero ⊆ {v : L4 | NormedSpace.dualityMap ℝ v l4E1 ≤ 0} := by
  intro z hz
  rw [mem_axisZero_iff] at hz
  rw [mem_ofPred_eq, l4_dualityMap_apply]
  simp [hz, l4E1]

private lemma coord_one_nonpos_of_dualityMap_l4E1_le {z : L4}
    (hz : NormedSpace.dualityMap ℝ z l4E1 ≤ 0) : z 1 ≤ 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hpos : 0 < ‖z‖ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _
    have h0 : l4E1 0 = 0 := by simp [l4E1]
    have h1 : l4E1 1 = 1 := by simp [l4E1]
    rw [l4_dualityMap_apply, h0, h1, mul_zero, mul_one, zero_add] at hz
    by_contra hgt
    push Not at hgt
    exact hz.not_gt (mul_pos hpos (pow_pos hgt 3))

private lemma isMinOn_phi_l4X0_halfspace :
    IsMinOn (fun w : L4 ↦ phi l4X0 w) {v : L4 | NormedSpace.dualityMap ℝ v l4E1 ≤ 0} l4E0 := by
  rw [isMinOn_iff]
  intro z hz
  rw [phi_l4X0_l4E0, phi_def, norm_sq_l4X0]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hz1 : z 1 ≤ 0 := coord_one_nonpos_of_dualityMap_l4E1_le hz
    have hz1_cube : z 1 ^ 3 ≤ 0 := by
      have hsq : 0 ≤ z 1 ^ 2 := sq_nonneg _
      nlinarith
    have hz0_abs : z 0 ^ 3 ≤ |z 0| ^ 3 := (le_abs_self _).trans_eq (abs_pow (z 0) 3)
    have hz0_norm : |z 0| ^ 3 ≤ ‖z‖ ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le z 0) 3
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hrpow_nn : 0 ≤ ‖z‖ ^ (-2 : ℝ) := Real.rpow_nonneg hz_pos.le _
    have hdual_le : NormedSpace.dualityMap ℝ z l4X0 ≤ ‖z‖ := by
      rw [l4_dualityMap_apply]
      have hx00 : l4X0 0 = 1 := by simp [l4X0, l4E0, l4E1, PiLp.add_apply]
      have hx01 : l4X0 1 = 1 := by simp [l4X0, l4E0, l4E1, PiLp.add_apply]
      rw [hx00, hx01, mul_one, mul_one]
      have hmul : ‖z‖ ^ (-2 : ℝ) * (z 0 ^ 3 + z 1 ^ 3) ≤ ‖z‖ ^ (-2 : ℝ) * ‖z‖ ^ 3 :=
        mul_le_mul_of_nonneg_left (by linarith) hrpow_nn
      calc
        ‖z‖ ^ (-2 : ℝ) * (z 0 ^ 3 + z 1 ^ 3) ≤ ‖z‖ ^ (-2 : ℝ) * ‖z‖ ^ (3 : ℝ) := by
          simpa [Real.rpow_natCast] using hmul
        _ = ‖z‖ := by
          rw [← Real.rpow_add hz_pos]
          norm_num
    nlinarith [sq_nonneg (‖z‖ - 1)]

private lemma isMinOn_phi_l4Y0_halfspace :
    IsMinOn (fun w : L4 ↦ phi l4Y0 w) {v : L4 | NormedSpace.dualityMap ℝ v l4E1 ≤ 0} 0 := by
  rw [isMinOn_iff]
  intro z hz
  rw [mem_ofPred_eq] at hz
  rw [phi_l4Y0_zero, phi_def, l4Y0, norm_l4E1]
  nlinarith [sq_nonneg ‖z‖]

private lemma isSunnyGenNonexpRetract_axisZero : IsSunnyGenNonexpRetract axisZero := by
  have hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ L4) :=
    NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth
  exact (isSunnyGenNonexpRetract_iff_isClosed_convex_image_dualityMap hRefl axisZero_nonempty).mpr
    ⟨isClosed_image_dualityMap_axisZero, convex_image_dualityMap_axisZero⟩

private lemma phiProj_axisZero_l4X0 : phiProj axisZero l4X0 = l4E0 := by
  have hR := isSunnyGenNonexpRetractionOnto_phiProj isSunnyGenNonexpRetract_axisZero
  have hmin : IsMinOn (fun w ↦ phi l4X0 w) axisZero l4E0 :=
    isMinOn_iff.mpr fun z hz ↦ isMinOn_iff.mp isMinOn_phi_l4X0_halfspace z
      (axisZero_subset_halfspace hz)
  have hl4E0_mem : l4E0 ∈ axisZero := by simp [mem_axisZero_iff, l4E0]
  exact ((retraction_uniqueMin hR l4X0).2 l4E0 hl4E0_mem hmin).symm

private lemma phiProj_axisZero_l4Y0 : phiProj axisZero l4Y0 = 0 := by
  have hR := isSunnyGenNonexpRetractionOnto_phiProj isSunnyGenNonexpRetract_axisZero
  have hmin : IsMinOn (fun w ↦ phi l4Y0 w) axisZero 0 :=
    isMinOn_iff.mpr fun z hz ↦ isMinOn_iff.mp isMinOn_phi_l4Y0_halfspace z
      (axisZero_subset_halfspace hz)
  exact ((retraction_uniqueMin hR l4Y0).2 0 (by simp [mem_axisZero_iff]) hmin).symm

private lemma not_isPaperLiteral_of_phiProj {D : Set L4}
    (hx0 : phiProj D l4X0 = l4E0) (hy0 : phiProj D l4Y0 = 0) :
    ¬ IsPaperLiteralSunnyGenNonexpRetract D := by
  intro hlit
  obtain ⟨R, hR⟩ := isPaperLiteralSunnyGenNonexpRetract_iff.mp hlit
  have hR' := isPaperLiteralSunnyGenNonexpRetraction_iff.mp hR
  have hR_std := hR.toIsSunnyGenNonexpRetractionOnto
  have hRx : R l4X0 = l4E0 := (eq_phiProj_of_isSunnyGenNonexpRetractionOnto hR_std l4X0).trans hx0
  have hRy : R l4Y0 = 0 := (eq_phiProj_of_isSunnyGenNonexpRetractionOnto hR_std l4Y0).trans hy0
  have hle := hR'.2 l4X0 l4Y0
  rw [hRx, hRy] at hle
  exact phi_l4X0_l4Y0_lt_phi_l4E0_zero.not_ge hle

private lemma inertialHybridC_two_eq_halfspace :
    inertialHybridC (fun _ : ℕ ↦ reflectSecond) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) l4E1 2 =
      {v : L4 | NormedSpace.dualityMap ℝ v l4E1 ≤ 0} := by
  rw [inertialHybridC_succ _ _ _ _ _ (by norm_num : 1 ≤ 1), inertialHybridC_one,
    inertialHybridY_eq, inertialHybridW_one]
  have hrefl : reflectSecond l4E1 = -l4E1 := by
    ext i
    fin_cases i <;> simp [reflectSecond_apply, l4E1]
  have hy_eq : (0 : ℝ) • l4E1 + (1 - (0 : ℝ)) • reflectSecond l4E1 = -l4E1 := by
    simp [hrefl]
  rw [hy_eq]
  ext v
  simp only [mem_univ, true_and, sub_zero, mul_zero, mem_ofPred_eq]
  rw [phi_cut_iff_dualityMap_le]
  have hdiff : l4E1 - (-l4E1) = (2 : ℝ) • l4E1 := by
    rw [sub_neg_eq_add, two_smul]
  rw [hdiff, map_smul, smul_eq_mul, norm_neg, sub_self, add_zero, zero_div]
  constructor <;> intro h <;> linarith

/-- **Counterexample to the literal retract characterization**: there exist a uniformly smooth,
uniformly convex, reflexive real Banach space `E` and a nonempty closed subset `D` such that
`dualityMap ℝ '' D` is closed and convex (and `D` satisfies `IsSunnyGenNonexpRetract`), yet `D`
fails `IsPaperLiteralSunnyGenNonexpRetract`. -/
theorem counterexample_lem_retract_characterization :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedSpace.IsUniformlySmooth E) (_ : UniformConvexSpace E) (D : Set E),
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
        D.Nonempty ∧ IsClosed D ∧
        IsClosed (NormedSpace.dualityMap ℝ '' D) ∧ Convex ℝ (NormedSpace.dualityMap ℝ '' D) ∧
        IsSunnyGenNonexpRetract D ∧ ¬ IsPaperLiteralSunnyGenNonexpRetract D := by
  refine ⟨L4, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    axisZero, NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth,
    axisZero_nonempty, isClosed_axisZero, isClosed_image_dualityMap_axisZero,
    convex_image_dualityMap_axisZero, isSunnyGenNonexpRetract_axisZero, ?_⟩
  exact not_isPaperLiteral_of_phiProj phiProj_axisZero_l4X0 phiProj_axisZero_l4Y0

/-- **Counterexample to the literal common fixed-point retract lemma**: there exist a uniformly
smooth, uniformly convex, reflexive real Banach space `E` and a nonempty family `Γ` of closed
generalized nonexpansive self-maps with nonempty common fixed-point set `commonFixedPoints Γ`
such that `commonFixedPoints Γ` satisfies `IsSunnyGenNonexpRetract` yet fails
`IsPaperLiteralSunnyGenNonexpRetract`. -/
theorem counterexample_lem_common_retract :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedSpace.IsUniformlySmooth E) (_ : UniformConvexSpace E) (Γ : Set (E → E)),
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
        Γ.Nonempty ∧ (∀ T ∈ Γ, HasClosedGraph T) ∧ (∀ T ∈ Γ, IsGenNonexpansive T) ∧
        (commonFixedPoints Γ).Nonempty ∧
        IsSunnyGenNonexpRetract (commonFixedPoints Γ) ∧
        ¬ IsPaperLiteralSunnyGenNonexpRetract (commonFixedPoints Γ) := by
  let Γ : Set (L4 → L4) := {reflectSecond}
  have hF_eq : commonFixedPoints Γ = axisZero := by
    simp [Γ, commonFixedPoints_def]
  refine ⟨L4, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Γ, NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth,
    ⟨reflectSecond, Set.mem_singleton _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    rw [Set.mem_singleton_iff] at hT
    subst hT
    exact HasClosedGraph.of_continuous continuous_reflectSecond
  · intro T hT
    rw [Set.mem_singleton_iff] at hT
    subst hT
    exact isGenNonexpansive_reflectSecond
  · rw [hF_eq]
    exact axisZero_nonempty
  · rw [hF_eq]
    exact isSunnyGenNonexpRetract_axisZero
  · rw [hF_eq]
    exact not_isPaperLiteral_of_phiProj phiProj_axisZero_l4X0 phiProj_axisZero_l4Y0

/-- **Counterexample to the literal inertial hybrid retraction theorem**: all hypotheses of
`inertialHybridRetraction_main` hold on `ℓ^4_2` with `T_k = reflectSecond`, `Γ = {reflectSecond}`,
`ε_k = 0`, `α_k = 0`, `β_k = 0`, and `v₀ = (0, 1)`, yet both `inertialHybridC T ε α β v₀ 2` and
`commonFixedPoints Γ` fail `IsPaperLiteralSunnyGenNonexpRetract`. -/
theorem counterexample_thm_main_literal :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedSpace.IsUniformlySmooth E) (_ : UniformConvexSpace E)
      (T : ℕ → E → E) (Γ : Set (E → E)) (ε α β : ℕ → ℝ) (αBar : ℝ) (v₀ : E),
      (∀ T₀ ∈ Γ, HasClosedGraph T₀) ∧
        (∀ T₀ ∈ Γ, IsGenNonexpansive T₀) ∧
        SatisfiesNSTCondition T Γ ∧
        HasVanishingPhiFejerError T (commonFixedPoints Γ) ε ∧
        αBar < 1 ∧
        (∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar) ∧
        Bornology.IsBounded (β '' Set.Ici 1) ∧
        ¬ IsPaperLiteralSunnyGenNonexpRetract (inertialHybridC T ε α β v₀ 2) ∧
        ¬ IsPaperLiteralSunnyGenNonexpRetract (commonFixedPoints Γ) := by
  let T : ℕ → L4 → L4 := fun _ ↦ reflectSecond
  let Γ : Set (L4 → L4) := {reflectSecond}
  let ε : ℕ → ℝ := fun _ ↦ 0
  let α : ℕ → ℝ := fun _ ↦ 0
  let β : ℕ → ℝ := fun _ ↦ 0
  have hF_eq : commonFixedPoints Γ = axisZero := by
    simp [Γ, commonFixedPoints_def]
  have hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε := by
    rw [hasVanishingPhiFejerError_iff, hF_eq]
    refine ⟨axisZero_nonempty, fun _ _ ↦ le_rfl, tendsto_const_nhds, fun _ _ x p hp ↦ ?_⟩
    have hnonexp := (isGenNonexpansive_iff.mp isGenNonexpansive_reflectSecond).2
    rw [add_zero]
    exact hnonexp x p (by simpa [fixedPoints_reflectSecond] using hp)
  have hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ (0 : ℝ) := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hα_one : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1 := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hC2_ret : IsSunnyGenNonexpRetract (inertialHybridC T ε α β l4E1 2) :=
    (inertialHybridC_props hErr hα_one (by norm_num : 1 ≤ 2)).2.2.2.2.2
  have hC2_eq : inertialHybridC T ε α β l4E1 2 =
      {v : L4 | NormedSpace.dualityMap ℝ v l4E1 ≤ 0} :=
    inertialHybridC_two_eq_halfspace
  have hx0 : phiProj (inertialHybridC T ε α β l4E1 2) l4X0 = l4E0 := by
    have hR := isSunnyGenNonexpRetractionOnto_phiProj hC2_ret
    rw [hC2_eq] at hR ⊢
    exact ((retraction_uniqueMin hR l4X0).2 l4E0
      (axisZero_subset_halfspace (by simp [mem_axisZero_iff, l4E0]))
      isMinOn_phi_l4X0_halfspace).symm
  have hy0 : phiProj (inertialHybridC T ε α β l4E1 2) l4Y0 = 0 := by
    have hR := isSunnyGenNonexpRetractionOnto_phiProj hC2_ret
    rw [hC2_eq] at hR ⊢
    exact ((retraction_uniqueMin hR l4Y0).2 0
      (axisZero_subset_halfspace (by simp [mem_axisZero_iff]))
      isMinOn_phi_l4Y0_halfspace).symm
  refine ⟨L4, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    T, Γ, ε, α, β, 0, l4E1, ?_, ?_, ?_, hErr, zero_lt_one, hα, ?_, ?_, ?_⟩
  · intro T₀ hT₀
    rw [Set.mem_singleton_iff] at hT₀
    subst hT₀
    exact HasClosedGraph.of_continuous continuous_reflectSecond
  · intro T₀ hT₀
    rw [Set.mem_singleton_iff] at hT₀
    subst hT₀
    exact isGenNonexpansive_reflectSecond
  · rw [satisfiesNSTCondition_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [mem_iInter, Function.mem_fixedPoints, Function.IsFixedPt, T,
        mem_commonFixedPoints_iff, Γ, Set.mem_singleton_iff]
      exact ⟨fun h _ hT₀ ↦ hT₀ ▸ h 1 le_rfl, fun h k _ ↦ h reflectSecond rfl⟩
    · rw [hF_eq]
      exact axisZero_nonempty
    · intro x _ hres T₀ hT₀
      rw [Set.mem_singleton_iff] at hT₀
      subst hT₀
      exact hres
  · exact Bornology.isBounded_singleton.subset
      (by rintro _ ⟨_, _, rfl⟩; exact Set.mem_singleton 0)
  · exact not_isPaperLiteral_of_phiProj hx0 hy0
  · rw [hF_eq]
    exact not_isPaperLiteral_of_phiProj phiProj_axisZero_l4X0 phiProj_axisZero_l4Y0

end L4Counterexamples

end Papers.arxiv_2606_00528
