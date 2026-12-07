module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Wang, Zhaoyang Yin, "Normalized
   solutions to critical and supercritical Schrödinger equations in a ball", arXiv:2610.04935,
   https://arxiv.org/abs/2610.04935v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_04935.Defs
public import Papers.arxiv_2610_04935.OscillationAndZeros
public import Papers.arxiv_2610_04935.RadialReduction
public import Papers.arxiv_2610_04935.RadialShootingODE
public import Papers.arxiv_2610_04935.SupercriticalEstimates
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2610_04935.RadialShootingEnergy

/-!
# Supercritical Nodal Oscillation, Bessel Small-Amplitude Limit, and Attainable Mass Interval

This module completes the supercritical radial analysis on the Euclidean unit ball `B₁ ⊂ ℝ^N`
(`N ≥ 3`, `p > (N + 2) / (N - 2)`): infinite simple positive zeros of `superShootSol`, the unique
`(A, j)` nodal branch parametrization under `u(0) > 0`, continuity and uniform boundedness of the
ordered zero and mass branches `S_j(A)` and `M_j(A)`, the small-amplitude `C¹_loc` Bessel limit
`S_j(A) → ζ_j` and `M_j(A) → 0` as `A → 0⁺`, the interval dichotomy `(0, ρ_rad^*(p))` or
`(0, ρ_rad^*(p)]` for the attainable radial mass set `ℛ_rad(p)`, and concrete `N = 3, p = 6`
non-vacuity theorems on `B₁ ⊂ ℝ³`.

## Main declarations

* `Papers.arxiv_2610_04935.hasSimpleInfinitePosZeros_superShootSol`: Prüfer oscillation and
  simplicity of all positive zeros of `superShootSol N p A` for `A > 0`.
* `Papers.arxiv_2610_04935.superZeroBranch`,
  `Papers.arxiv_2610_04935.superMassBranch`: ordered `j`-th positive zero branch `S_j(A)` and
  associated radial `L²` mass branch `M_j(A)`.
* `Papers.arxiv_2610_04935.existsUnique_superBranch_params_of_pos`,
  `Papers.arxiv_2610_04935.radialAttainableMassSet_eq_iUnion`,
  `Papers.arxiv_2610_04935.continuousOn_superZeroBranch`,
  `Papers.arxiv_2610_04935.continuousOn_superMassBranch`,
  `Papers.arxiv_2610_04935.exists_superMassBranch_upper_bound`: unique `(A, j)` representation
  for positive-origin solutions, branch decomposition of `ℛ_rad(p)`, continuity on `(0, ∞)`, and
  uniform upper bound.
* `Papers.arxiv_2610_04935.radialShootSol_linear_eq_besselRadialProfile`,
  `Papers.arxiv_2610_04935.tendsto_superZeroBranch_nhdsGT_zero`,
  `Papers.arxiv_2610_04935.tendsto_superMassBranch_nhdsGT_zero`: identification of the linear
  shooting profile with `besselRadialProfile` and small-amplitude limits `S_j(A) → ζ_j` and
  `M_j(A) → 0` as `A → 0⁺`.
* `Papers.arxiv_2610_04935.superRadialMassThreshold`,
  `Papers.arxiv_2610_04935.thm_superradial_mass_set`: supercritical radial mass threshold
  `ρ_rad^*(p)` and complete interval characterization of `ℛ_rad(p)`.
* `Papers.arxiv_2610_04935.exists_nodal_radialDirichletSol_dim3_p6`,
  `Papers.arxiv_2610_04935.nonempty_and_bddAbove_radialAttainableMassSet_dim3_p6`: concrete
  `N = 3, p = 6` (`p_c = 5 < 6`) non-vacuity theorems on `B₁ ⊂ ℝ³` for every nodal index `j ≥ 1`.

## Source correspondence

* Source: `arXiv:2610.04935v2` (`arXiv:2610.04935`,
  `nlsballradopen20261003.tex`, lines 230–247
  `\label{thm:superradial}`, lines 765–801
  `\label{eq:supermass}`, lines 940–978
  `\label{lem:superoscillation}`, lines 1016–1101 `\label{eq:superbessel}`).
* Built under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04935

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Prüfer Oscillation and Simple Infinite Positive Zeros -/

private lemma two_lt_liouville_exp {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    2 < liouvilleM N * (p - 1) := by
  have hN2 : 0 < (N : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hp_sub : 4 / ((N : ℝ) - 2) < p - 1 := by
    linarith [sobolevCritPower_sub_one hN]
  have hm_gt : ((N : ℝ) - 2) / 2 < liouvilleM N := by
    rw [liouvilleM_def]; linarith
  calc
    (2 : ℝ) = (((N : ℝ) - 2) / 2) * (4 / ((N : ℝ) - 2)) := by field_simp; ring
    _ < liouvilleM N * (p - 1) :=
      mul_lt_mul'' hm_gt hp_sub (by positivity) (by positivity)

/-- For every `A > 0` in the supercritical regime (`N ≥ 3`, `p > p_c`), `superShootSol N p A` has
infinitely many positive zeros, all of which are simple. -/
theorem hasSimpleInfinitePosZeros_superShootSol {N : ℕ} (hN : 3 ≤ N) {p A : ℝ}
    (hp : sobolevCritPower N < p) (hA : 0 < A) :
    HasSimpleInfinitePosZeros (superShootSol N p A) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  let z := superShootSol N p A
  have hz_c2 := contDiff_two_superShootSol hN hp1 A
  have hz_c1 : ContDiff ℝ 1 z := hz_c2.of_le one_le_two
  rw [hasSimpleInfinitePosZeros_iff]
  refine ⟨hz_c1, ?_, ?_, ?_⟩
  · rw [superShootSol_zero hN hp1 A]
    exact hA
  · intro r hr hzr
    rw [superShootSol_def]
    rw [superShootSol_apply] at hzr
    exact deriv_radialShootSol_ne_zero_of_eq_zero hN hp1 zero_lt_one zero_le_one hA.ne' hr hzr
  · obtain ⟨R₀, hR₀_pos, C, hC_pos, hout⟩ := lem_outer_energy_decay hN hp
    let R₁ : ℝ := max 1 R₀
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let m := liouvilleM N
    let k := liouvilleK N
    let a := m * (p - 1)
    have ha_gt2 : 2 < a := two_lt_liouville_exp hN hp
    let ψ := liouvilleTransform N z
    have hψ_c2 : ContDiffOn ℝ 2 ψ (Ioi 0) :=
      contDiffOn_two_liouvilleTransform N hz_c2.contDiffOn
    let Q : ℝ → ℝ := fun r ↦ -k / r ^ 2 + r ^ (-a) * |ψ r| ^ (p - 1)
    have hQ_cont : ContinuousOn Q (Ici R₁) := by
      have hr_ne : ∀ r ∈ Ici R₁, r ≠ 0 := fun r hr ↦ (lt_of_lt_of_le hR₁_pos hr).ne'
      have hc1 : ContinuousOn (fun r : ℝ ↦ -k / r ^ 2) (Ici R₁) :=
        continuousOn_const.div (continuousOn_id.pow 2) fun r hr ↦ pow_ne_zero 2 (hr_ne r hr)
      have hc_rp : ContinuousOn (fun r : ℝ ↦ r ^ (-a)) (Ici R₁) :=
        continuousOn_id.rpow_const fun r hr ↦ Or.inl (hr_ne r hr)
      have hc_ψ : ContinuousOn ψ (Ici R₁) :=
        hψ_c2.continuousOn.mono fun r (hr : R₁ ≤ r) ↦ lt_of_lt_of_le hR₁_pos hr
      have hc_abs : ContinuousOn (fun r : ℝ ↦ |ψ r| ^ (p - 1)) (Ici R₁) :=
        (continuous_abs.comp_continuousOn hc_ψ).rpow_const fun _ _ ↦ Or.inr (by linarith)
      exact hc1.add (hc_rp.mul hc_abs)
    have hQ_int : IntegrableOn Q (Ici R₁) volume := by
      have hsub : Ici R₁ ⊆ Ioi (R₁ / 2) :=
        fun r (hr : R₁ ≤ r) ↦ show R₁ / 2 < r by linarith [hR₁_pos]
      have hi1 : IntegrableOn (fun r : ℝ ↦ |k| * r ^ (-2 : ℝ)) (Ici R₁) volume :=
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
          (half_pos hR₁_pos)).mono_set hsub).const_mul |k|
      have hi2 : IntegrableOn (fun r : ℝ ↦ C ^ (p - 1) * r ^ (-a)) (Ici R₁) volume :=
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -a < -1)
          (half_pos hR₁_pos)).mono_set hsub).const_mul (C ^ (p - 1))
      refine (hi1.add hi2).mono' (hQ_cont.aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with r (hr : R₁ ≤ r)
      have hr_pos : 0 < r := lt_of_lt_of_le hR₁_pos hr
      have hr_R₀ : R₀ ≤ r := (le_max_right _ _).trans hr
      have hz_bd : |z r| ≤ C * r ^ (-m) := by
        have ho := hout A hA r hr_R₀
        dsimp [z, m]; linarith [abs_nonneg (deriv (superShootSol N p A) r)]
      have hψ_bd : |ψ r| ≤ C := by
        dsimp [ψ]
        rw [liouvilleTransform_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos m)]
        calc
          r ^ m * |z r| ≤ r ^ m * (C * r ^ (-m)) :=
            mul_le_mul_of_nonneg_left hz_bd (Real.rpow_nonneg hr_pos.le _)
          _ = C * (r ^ m * r ^ (-m)) := by ring
          _ = C := by rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have hψ_pow : |ψ r| ^ (p - 1) ≤ C ^ (p - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) hψ_bd (by linarith)
      have hr2_eq : |-k / r ^ 2| = |k| * r ^ (-2 : ℝ) := by
        rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hr_pos), div_eq_mul_inv,
          ← Real.rpow_natCast r 2, ← Real.rpow_neg hr_pos.le]
        norm_num
      rw [Real.norm_eq_abs]
      calc
        |Q r| ≤ |-k / r ^ 2| + |r ^ (-a) * |ψ r| ^ (p - 1)| := abs_add_le _ _
        _ = |k| * r ^ (-2 : ℝ) + r ^ (-a) * |ψ r| ^ (p - 1) := by
            rw [hr2_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        _ ≤ |k| * r ^ (-2 : ℝ) + C ^ (p - 1) * r ^ (-a) := by
            linarith [mul_le_mul_of_nonneg_left hψ_pow (Real.rpow_nonneg hr_pos.le (-a))]
    have hode_ψ : ∀ r ≥ R₁, deriv (deriv ψ) r + (1 ^ 2 + Q r) * ψ r = 0 := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hR₁_pos hr
      have hode_z : deriv (deriv z) r + ((N : ℝ) - 1) / r * deriv z r +
          1 * z r + 1 * powerNonlin p (z r) = 0 := by
        dsimp [z]; linarith [superShootSol_ode hN hp1 A hr_pos]
      have hlio := liouvilleTransform_ode hp1 hz_c2 hr_pos hode_z
      have hexp_a : -liouvilleM N * (p - 1) = -a := by dsimp [a, m]; ring
      rw [hexp_a, one_mul, powerNonlin_def] at hlio
      dsimp [Q, ψ, k, z] at hlio ⊢
      linear_combination hlio
    have hne_ψ : ∀ r ≥ R₁, ψ r ≠ 0 ∨ deriv ψ r ≠ 0 := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hR₁_pos hr
      have hne_z : z r ≠ 0 ∨ deriv z r ≠ 0 := by
        dsimp [z]
        rw [superShootSol_def]
        exact radialShootSol_ne_zero_or_deriv_ne_zero hN hp1 zero_lt_one zero_le_one hA.ne' hr_pos
      exact liouvilleTransform_ne_zero_or_deriv_ne_zero N hr_pos
        (hz_c1.differentiable one_ne_zero r) hne_z
    have hinf_ψ := infinite_pos_zeros_of_liouville_perturbation hR₁_pos zero_lt_one hψ_c2
      hQ_cont hQ_int hode_ψ hne_ψ
    refine hinf_ψ.mono fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_of_lt_of_le hR₁_pos hr.1
    exact ⟨hr_pos, (liouvilleTransform_eq_zero_iff N hr_pos).mp hr.2⟩

/-! ### 2. Supercritical Zero and Mass Branches, Unique Parametrization, and Continuity -/

/-- The `j`-th positive zero `S_j(A)` of `superShootSol N p A`, anchored at `0` for `j = 0`. -/
noncomputable def superZeroBranch (N : ℕ) (p : ℝ) (j : ℕ) (A : ℝ) : ℝ :=
  nthPosZero (superShootSol N p A) j

theorem superZeroBranch_def (N : ℕ) (p : ℝ) (j : ℕ) :
    superZeroBranch N p j = fun A ↦ nthPosZero (superShootSol N p A) j := by rfl

@[simp]
theorem superZeroBranch_apply (N : ℕ) (p : ℝ) (j : ℕ) (A : ℝ) :
    superZeroBranch N p j A = nthPosZero (superShootSol N p A) j := by rfl

/-- The `L²` mass branch
`M_j(A) = |𝕊^(N - 1)| S_j(A)^(2α - N) ∫₀^{S_j(A)} z_A(s)² s^(N - 1) ds`. -/
noncomputable def superMassBranch (N : ℕ) (p : ℝ) (j : ℕ) (A : ℝ) : ℝ :=
  unitSphereArea N * superZeroBranch N p j A ^ (2 * superAlpha p - (N : ℝ)) *
    ∫ s in (0 : ℝ)..superZeroBranch N p j A, (superShootSol N p A s) ^ 2 * s ^ (N - 1)

theorem superMassBranch_def (N : ℕ) (p : ℝ) (j : ℕ) :
    superMassBranch N p j = fun A ↦
      unitSphereArea N * superZeroBranch N p j A ^ (2 * superAlpha p - (N : ℝ)) *
        ∫ s in (0 : ℝ)..superZeroBranch N p j A, (superShootSol N p A s) ^ 2 * s ^ (N - 1) := by
  rfl

@[simp]
theorem superMassBranch_apply (N : ℕ) (p : ℝ) (j : ℕ) (A : ℝ) :
    superMassBranch N p j A =
      unitSphereArea N * superZeroBranch N p j A ^ (2 * superAlpha p - (N : ℝ)) *
        ∫ s in (0 : ℝ)..superZeroBranch N p j A, (superShootSol N p A s) ^ 2 * s ^ (N - 1) := by
  rfl

/-- Strict monotonicity `j ↦ S_j(A)` of the ordered supercritical zero branches (`A > 0`). -/
theorem strictMono_superZeroBranch {N : ℕ} (hN : 3 ≤ N) {p A : ℝ}
    (hp : sobolevCritPower N < p) (hA : 0 < A) :
    StrictMono (fun j ↦ superZeroBranch N p j A) :=
  strictMono_nthPosZero (hasSimpleInfinitePosZeros_superShootSol hN hp hA)

/-- Strict positivity `0 < S_j(A)` for `j ≥ 1` and `A > 0`. -/
theorem superZeroBranch_pos {N : ℕ} (hN : 3 ≤ N) {p A : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) (hA : 0 < A) :
    0 < superZeroBranch N p j A :=
  nthPosZero_pos (hasSimpleInfinitePosZeros_superShootSol hN hp hA) hj

/-- Vanishing `z_A(S_j(A)) = 0` for `j ≥ 1` and `A > 0`. -/
theorem superShootSol_superZeroBranch {N : ℕ} (hN : 3 ≤ N) {p A : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) (hA : 0 < A) :
    superShootSol N p A (superZeroBranch N p j A) = 0 :=
  eval_nthPosZero (hasSimpleInfinitePosZeros_superShootSol hN hp hA) hj

/-- Simplicity `z_A'(S_j(A)) ≠ 0` of every ordered zero branch `S_j(A)` (`j ≥ 1`, `A > 0`). -/
theorem deriv_superShootSol_superZeroBranch_ne_zero {N : ℕ} (hN : 3 ≤ N) {p A : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) (hA : 0 < A) :
    deriv (superShootSol N p A) (superZeroBranch N p j A) ≠ 0 :=
  deriv_nthPosZero_ne_zero (hasSimpleInfinitePosZeros_superShootSol hN hp hA) hj

/-- `superMassBranch N p j A` equals the Euclidean unit-ball `L²` mass of the rescaled solution
`superRescaleProfile N p A (superZeroBranch N p j A)`. -/
theorem superMassBranch_eq_ballMass {N : ℕ} (hN : 3 ≤ N) {p A : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) (hA : 0 < A) :
    superMassBranch N p j A =
      ballMass (superRescaleProfile N p A (superZeroBranch N p j A)) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  rw [ballMass_superRescaleProfile hN hp1 (superZeroBranch_pos hN hp hj hA),
    superMassBranch_apply]

/-- Every supercritical mass branch `M_j(A)` (`j ≥ 1`, `A > 0`) is strictly positive. -/
theorem superMassBranch_pos {N : ℕ} (hN : 3 ≤ N) {p A : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) (hA : 0 < A) :
    0 < superMassBranch N p j A := by
  rw [superMassBranch_eq_ballMass hN hp hj hA]
  rcases isRadialDirichletSol_superRescaleProfile hN hp hA (superZeroBranch_pos hN hp hj hA)
    (superShootSol_superZeroBranch hN hp hj hA) with ⟨hsol, hnt⟩
  exact ballMass_pos_of_isNontrivialOnUnitBall
    (isRadialDirichletSol_iff.mp hsol).2.2.1.continuousOn hnt

/-- Every `superMassBranch N p j A` (`j ≥ 1`, `A > 0`) belongs to `radialAttainableMassSet N p`. -/
theorem superMassBranch_mem_radialAttainableMassSet {N : ℕ} (hN : 3 ≤ N) {p A : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) (hA : 0 < A) :
    superMassBranch N p j A ∈ radialAttainableMassSet N p := by
  rcases isRadialDirichletSol_superRescaleProfile hN hp hA (superZeroBranch_pos hN hp hj hA)
    (superShootSol_superZeroBranch hN hp hj hA) with ⟨hsol, hnt⟩
  rw [mem_radialAttainableMassSet_iff]
  exact ⟨superRescaleProfile N p A (superZeroBranch N p j A),
    -(superZeroBranch N p j A) ^ 2, hsol, hnt, (superMassBranch_eq_ballMass hN hp hj hA).symm⟩

/-- Unique `(A, j)` branch parametrization under the positive origin normalization `u(0) > 0`:
for every classical radial Dirichlet solution `(u, λ)` on `B₁` with `u(0) > 0`, there exists a
unique pair `(A, j)` with `A > 0` and `j ≥ 1` representing `(u, λ)` via `S_j(A)`. -/
theorem existsUnique_superBranch_params_of_pos {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hsol : IsRadialDirichletSol N p u lam) (hu0 : 0 < u 0) :
    ∃! q : ℝ × ℕ, 0 < q.1 ∧ 1 ≤ q.2 ∧
      lam = -(superZeroBranch N p q.2 q.1) ^ 2 ∧
      (∀ x ∈ Metric.closedBall 0 1,
        u x = superRescaleProfile N p q.1 (superZeroBranch N p q.2 q.1) x) ∧
      ballMass u = superMassBranch N p q.2 q.1 := by
  obtain ⟨⟨A, S⟩, ⟨hA, hS, hlam, hz, heq⟩, huniq_AS⟩ :=
    existsUnique_superRescaleProfile_of_pos hN hp hsol hu0
  dsimp only at hA hS hlam hz heq
  have hzeros := hasSimpleInfinitePosZeros_superShootSol hN hp hA
  obtain ⟨j, hj, hS_eq⟩ := (pos_zero_iff_exists_nthPosZero hzeros hS).mp hz
  rw [← superZeroBranch_apply] at hS_eq
  have hmass : ballMass u = superMassBranch N p j A := by
    rw [superMassBranch_eq_ballMass hN hp hj hA, ← hS_eq, ballMass_def, ballMass_def]
    exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
      rw [heq x (Metric.ball_subset_closedBall hx)]
  refine ⟨(A, j), ⟨hA, hj, hS_eq ▸ hlam, fun x hx ↦ hS_eq ▸ heq x hx, hmass⟩, ?_⟩
  rintro ⟨A', j'⟩ ⟨hA', hj', hlam', heq', _⟩
  dsimp only at hA' hj' hlam' heq'
  let S' := superZeroBranch N p j' A'
  have hS'_pos : 0 < S' := superZeroBranch_pos hN hp hj' hA'
  have hz' : superShootSol N p A' S' = 0 := superShootSol_superZeroBranch hN hp hj' hA'
  have hAS_eq : (A', S') = (A, S) := huniq_AS (A', S') ⟨hA', hS'_pos, hlam', hz', heq'⟩
  have hA_eq : A' = A := congrArg Prod.fst hAS_eq
  have hS_branch_eq : superZeroBranch N p j' A = superZeroBranch N p j A := by
    have h2 : S' = S := congrArg Prod.snd hAS_eq
    dsimp [S'] at h2
    rwa [hA_eq, hS_eq] at h2
  have hj_eq : j' = j := (strictMono_superZeroBranch hN hp hA).injective hS_branch_eq
  exact Prod.ext hA_eq hj_eq

/-- Signed `(A, j)` classification of all nontrivial classical radial Dirichlet solutions on `B₁`:
without fixing the sign of `u(0)`, the only additional freedom is the global symmetry `u ↦ -u`. -/
theorem exists_superBranch_params_of_isRadialDirichletSol {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hsol : IsRadialDirichletSol N p u lam) (hnt : IsNontrivialOnUnitBall u) :
    ∃ A > 0, ∃ j ≥ 1, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      lam = -(superZeroBranch N p j A) ^ 2 ∧
      (∀ x ∈ Metric.closedBall 0 1,
        u x = σ * superRescaleProfile N p A (superZeroBranch N p j A) x) ∧
      ballMass u = superMassBranch N p j A := by
  rcases exists_superShootSol_of_isRadialDirichletSol hN hp hsol hnt with
    ⟨hlam, _, hS, hA, hz, heq, hmass⟩
  set S := √(-lam)
  set A := S ^ (-superAlpha p) * |u 0|
  set σ : ℝ := if 0 < u 0 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hzeros := hasSimpleInfinitePosZeros_superShootSol hN hp hA
  obtain ⟨j, hj, hS_eq⟩ := (pos_zero_iff_exists_nthPosZero hzeros hS).mp hz
  rw [← superZeroBranch_apply] at hS_eq
  have hlam_eq : lam = -(superZeroBranch N p j A) ^ 2 := by
    rw [← hS_eq]
    have hsq : S ^ 2 = -lam := Real.sq_sqrt (neg_nonneg.mpr hlam.le)
    linarith
  refine ⟨A, hA, j, hj, σ, hσ, hlam_eq, fun x hx ↦ hS_eq ▸ heq x hx, ?_⟩
  rw [hmass, hS_eq, superMassBranch_eq_ballMass hN hp hj hA]

/-- Complete branch union representation `ℛ_rad(p) = ⋃_{j ≥ 1} M_j((0, ∞))`. -/
theorem radialAttainableMassSet_eq_iUnion {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    radialAttainableMassSet N p =
      ⋃ (j : ℕ) (_ : 1 ≤ j), superMassBranch N p j '' Ioi 0 := by
  ext ρ
  simp only [mem_iUnion, mem_image, mem_Ioi]
  refine ⟨fun hρ ↦ ?_, ?_⟩
  · rcases mem_radialAttainableMassSet_iff.mp hρ with ⟨u, lam, hsol, hnt, rfl⟩
    obtain ⟨A, hA, j, hj, _, _, _, _, hmass⟩ :=
      exists_superBranch_params_of_isRadialDirichletSol hN hp hsol hnt
    exact ⟨j, hj, A, hA, hmass.symm⟩
  · rintro ⟨j, hj, A, hA, rfl⟩
    exact superMassBranch_mem_radialAttainableMassSet hN hp hj hA

/-- Continuity of `A ↦ superZeroBranch N p j A` on `(0, ∞)` (`j ≥ 1`). -/
theorem continuousOn_superZeroBranch {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) :
    ContinuousOn (superZeroBranch N p j) (Ioi 0) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  intro A₀ (hA₀ : 0 < A₀)
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, superZeroBranch_def]
  refine tendsto_nthPosZero_of_tendstoUniformlyOn_c1
    (hasSimpleInfinitePosZeros_superShootSol hN hp hA₀)
    ((lt_mem_nhds hA₀).mono fun A hA ↦ hasSimpleInfinitePosZeros_superShootSol hN hp hA)
    (fun L hL ↦ ?_) (fun L hL ↦ ?_) hj
  · simp_rw [superShootSol_def]
    exact (tendstoUniformlyOn_radialShootSol_c1 (γ₀ := 1) (κ₀ := 1) (y₀ := A₀)
      (Γ := fun _ ↦ 1) (K := fun _ ↦ 1) (Y₀ := fun A : ℝ ↦ A) hN hp1 zero_lt_one zero_le_one
      tendsto_const_nhds tendsto_const_nhds tendsto_id
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hL.le).1
  · simp_rw [superShootSol_def]
    exact (tendstoUniformlyOn_radialShootSol_c1 (γ₀ := 1) (κ₀ := 1) (y₀ := A₀)
      (Γ := fun _ ↦ 1) (K := fun _ ↦ 1) (Y₀ := fun A : ℝ ↦ A) hN hp1 zero_lt_one zero_le_one
      tendsto_const_nhds tendsto_const_nhds tendsto_id
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hL.le).2

private lemma tendstoUniformlyOn_sq_mul_pow {ι : Type*} {l : Filter ι} {N : ℕ}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f) {L : ℝ} (hL : 0 ≤ L)
    (hunif : TendstoUniformlyOn F f l (Icc 0 L)) :
    TendstoUniformlyOn (fun i s ↦ (F i s) ^ 2 * s ^ (N - 1))
      (fun s ↦ (f s) ^ 2 * s ^ (N - 1)) l (Icc 0 L) := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  let B : ℝ := max 0 B₀
  have hB_nn : 0 ≤ B := le_max_left _ _
  have hf_bd : ∀ s ∈ Icc 0 L, |f s| ≤ B := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hB₀ s hs).trans (le_max_right _ _)
  let M : ℝ := (2 * B + 1) * (L ^ (N - 1) + 1)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := min 1 (ε / M)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hM_pos)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) δ hδ_pos] with i hi s hs
  have hdiff : |F i s - f s| < δ := by
    rw [abs_sub_comm]; exact Real.dist_eq _ _ ▸ hi s hs
  have hdiff_le1 : |F i s - f s| ≤ 1 := hdiff.le.trans (min_le_left _ _)
  have hsum_le : |F i s + f s| ≤ 2 * B + 1 := by
    have htri : |F i s + f s| ≤ |F i s - f s| + 2 * |f s| := by
      calc
        |F i s + f s| = |(F i s - f s) + 2 * f s| := by ring_nf
        _ ≤ |F i s - f s| + |2 * f s| := abs_add_le _ _
        _ = |F i s - f s| + 2 * |f s| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hf_bd s hs]
  have hpow_le : s ^ (N - 1) ≤ L ^ (N - 1) + 1 :=
    (pow_le_pow_left₀ hs.1 hs.2 (N - 1)).trans (by linarith)
  rw [Real.dist_eq, show (f s) ^ 2 * s ^ (N - 1) - (F i s) ^ 2 * s ^ (N - 1) =
    -(F i s - f s) * (F i s + f s) * s ^ (N - 1) by ring,
    abs_mul, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hs.1 _)]
  calc
    |F i s - f s| * |F i s + f s| * s ^ (N - 1)
      ≤ |F i s - f s| * ((2 * B + 1) * (L ^ (N - 1) + 1)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hsum_le hpow_le (pow_nonneg hs.1 _) (by positivity)) (abs_nonneg _)
    _ < δ * M := mul_lt_mul_of_pos_right hdiff hM_pos
    _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {G : ι → ℝ → ℝ} {g : ℝ → ℝ} {b : ι → ℝ} {b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : Tendsto b l (𝓝 b₀)) (hg_cont : Continuous g)
    (hG_cont : ∀ᶠ i in l, Continuous (G i))
    (hunif : TendstoUniformlyOn G g l (Icc 0 (b₀ + 1))) :
    Tendsto (fun i ↦ ∫ s in (0 : ℝ)..(b i), G i s) l (𝓝 (∫ s in (0 : ℝ)..b₀, g s)) := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Icc 0 (b₀ + 1)))
  let B : ℝ := max 0 B₀ + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η₁ : ℝ := (ε / 2) / (b₀ + 1)
  have hη₁_pos : 0 < η₁ := div_pos (half_pos hε) (by positivity)
  let δ_b : ℝ := min (b₀ / 2) (min 1 ((ε / 2) / B))
  have hδ_b_pos : 0 < δ_b :=
    lt_min (half_pos hb₀) (lt_min zero_lt_one (div_pos (half_pos hε) hB_pos))
  filter_upwards [hG_cont,
    (Metric.tendstoUniformlyOn_iff.mp hunif) (min 1 η₁) (lt_min zero_lt_one hη₁_pos),
    (Metric.tendsto_nhds.mp hb) δ_b hδ_b_pos] with i hGi hGi_unif hbi_dist
  rw [Real.dist_eq] at hbi_dist ⊢
  have hbi_Icc : b i ∈ Icc (0 : ℝ) (b₀ + 1) := by
    have h1 : |b i - b₀| < b₀ / 2 := lt_of_lt_of_le hbi_dist (min_le_left _ _)
    have h2 : |b i - b₀| < 1 := lt_of_lt_of_le hbi_dist ((min_le_right _ _).trans (min_le_left _ _))
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hsplit : (∫ s in (0 : ℝ)..(b i), G i s) - (∫ s in (0 : ℝ)..b₀, g s) =
      (∫ s in (0 : ℝ)..b₀, (G i s - g s)) + ∫ s in b₀..(b i), G i s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hGi.intervalIntegrable 0 b₀) (hGi.intervalIntegrable b₀ (b i))
    have h2 := intervalIntegral.integral_sub (μ := volume) (hGi.intervalIntegrable 0 b₀)
      (hg_cont.intervalIntegrable 0 b₀)
    linarith
  have hI1 : |∫ s in (0 : ℝ)..b₀, (G i s - g s)| < ε / 2 := by
    have hbd : ∀ s ∈ uIoc 0 b₀, ‖G i s - g s‖ ≤ η₁ := fun s hs ↦ by
      rw [uIoc_of_le hb₀.le] at hs
      have hs_mem : s ∈ Icc 0 (b₀ + 1) := ⟨hs.1.le, hs.2.trans (by linarith)⟩
      have hd := hGi_unif s hs_mem
      rw [Real.dist_eq, abs_sub_comm] at hd
      rw [Real.norm_eq_abs]
      exact hd.le.trans (min_le_right _ _)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hb₀] at hnorm
    have hlt : η₁ * b₀ < ε / 2 := by
      dsimp [η₁]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < b₀ + 1)]
      linarith [half_pos hε]
    exact lt_of_le_of_lt hnorm hlt
  have hI2 : |∫ s in b₀..(b i), G i s| < ε / 2 := by
    have hbd : ∀ s ∈ uIoc b₀ (b i), ‖G i s‖ ≤ B := fun s hs ↦ by
      have hs_uIcc : s ∈ uIcc b₀ (b i) := uIoc_subset_uIcc hs
      have hs_mem : s ∈ Icc 0 (b₀ + 1) :=
        uIcc_subset_Icc ⟨hb₀.le, by linarith⟩ hbi_Icc hs_uIcc
      have hd := hGi_unif s hs_mem
      rw [Real.dist_eq] at hd
      have hd1 : |g s - G i s| ≤ 1 := hd.le.trans (min_le_left _ _)
      have hgs : |g s| ≤ max 0 B₀ :=
        (Real.norm_eq_abs _ ▸ hB₀ s hs_mem).trans (le_max_right _ _)
      rw [Real.norm_eq_abs]
      have htri : |G i s| ≤ |g s| + |g s - G i s| := by
        calc
          |G i s| = |g s - (g s - G i s)| := by ring_nf
          _ ≤ |g s| + |g s - G i s| := abs_sub _ _
      dsimp [B]; linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at hnorm
    have hlt_b : |b i - b₀| < (ε / 2) / B :=
      lt_of_lt_of_le hbi_dist ((min_le_right _ _).trans (min_le_right _ _))
    calc
      |∫ s in b₀..(b i), G i s| ≤ B * |b i - b₀| := hnorm
      _ < B * ((ε / 2) / B) := mul_lt_mul_of_pos_left hlt_b hB_pos
      _ = ε / 2 := mul_div_cancel₀ _ hB_pos.ne'
  rw [hsplit]
  calc
    |(∫ s in (0 : ℝ)..b₀, (G i s - g s)) + ∫ s in b₀..(b i), G i s|
      ≤ |∫ s in (0 : ℝ)..b₀, (G i s - g s)| + |∫ s in b₀..(b i), G i s| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hI1 hI2
    _ = ε := add_halves ε

/-- Continuity of the mass branch `A ↦ superMassBranch N p j A` on `(0, ∞)` (`j ≥ 1`). -/
theorem continuousOn_superMassBranch {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) :
    ContinuousOn (superMassBranch N p j) (Ioi 0) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  intro A₀ (hA₀ : 0 < A₀)
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt]
  have hS_tend : Tendsto (superZeroBranch N p j) (𝓝 A₀) (𝓝 (superZeroBranch N p j A₀)) :=
    ((continuousOn_superZeroBranch hN hp hj A₀ hA₀).continuousAt (Ioi_mem_nhds hA₀)).tendsto
  have hS₀_pos : 0 < superZeroBranch N p j A₀ := superZeroBranch_pos hN hp hj hA₀
  have hpow_tend : Tendsto
      (fun A ↦ superZeroBranch N p j A ^ (2 * superAlpha p - (N : ℝ))) (𝓝 A₀)
      (𝓝 (superZeroBranch N p j A₀ ^ (2 * superAlpha p - (N : ℝ)))) :=
    hS_tend.rpow_const (Or.inl hS₀_pos.ne')
  have hunif_z : TendstoUniformlyOn (fun A s ↦ superShootSol N p A s)
      (superShootSol N p A₀) (𝓝 A₀) (Icc 0 (superZeroBranch N p j A₀ + 1)) := by
    simp_rw [superShootSol_def]
    exact (tendstoUniformlyOn_radialShootSol_c1 (γ₀ := 1) (κ₀ := 1) (y₀ := A₀)
      (Γ := fun _ ↦ 1) (K := fun _ ↦ 1) (Y₀ := fun A : ℝ ↦ A) hN hp1 zero_lt_one zero_le_one
      tendsto_const_nhds tendsto_const_nhds tendsto_id
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one) (by positivity)).1
  have hunif_int := tendstoUniformlyOn_sq_mul_pow (N := N)
    (contDiff_two_superShootSol hN hp1 A₀).continuous (by positivity) hunif_z
  have hint_tend := tendsto_intervalIntegral_of_tendstoUniformlyOn hS₀_pos hS_tend
    (((contDiff_two_superShootSol hN hp1 A₀).continuous.pow 2).mul (continuous_pow (N - 1)))
    (Filter.Eventually.of_forall fun A ↦
      (((contDiff_two_superShootSol hN hp1 A).continuous.pow 2).mul (continuous_pow (N - 1))))
    hunif_int
  rw [superMassBranch_def]
  exact (hpow_tend.const_mul (unitSphereArea N)).mul hint_tend

/-- Uniform upper bound `M_j(A) ≤ M` across all nodal indices `j ≥ 1` and amplitudes `A > 0`. -/
theorem exists_superMassBranch_upper_bound {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    ∃ M > 0, ∀ j ≥ 1, ∀ A > 0, superMassBranch N p j A ≤ M := by
  obtain ⟨C, hC_pos, hint_bd⟩ := superShootSol_weighted_integral_bound hN hp
  have hω_pos : 0 < unitSphereArea N := unitSphereArea_pos (by omega)
  refine ⟨unitSphereArea N * C, mul_pos hω_pos hC_pos, fun j hj A hA ↦ ?_⟩
  let S := superZeroBranch N p j A
  have hS_pos : 0 < S := superZeroBranch_pos hN hp hj hA
  rw [superMassBranch_apply]
  calc
    unitSphereArea N * S ^ (2 * superAlpha p - (N : ℝ)) *
        ∫ s in (0 : ℝ)..S, (superShootSol N p A s) ^ 2 * s ^ (N - 1)
      ≤ unitSphereArea N * S ^ (2 * superAlpha p - (N : ℝ)) *
          (C * S ^ ((N : ℝ) - 2 * superAlpha p)) :=
        mul_le_mul_of_nonneg_left (hint_bd A hA S hS_pos)
          (mul_nonneg hω_pos.le (Real.rpow_nonneg hS_pos.le _))
    _ = unitSphereArea N * C *
          (S ^ (2 * superAlpha p - (N : ℝ)) * S ^ ((N : ℝ) - 2 * superAlpha p)) := by ring
    _ = unitSphereArea N * C := by
        rw [← Real.rpow_add hS_pos,
          show (2 * superAlpha p - (N : ℝ)) + ((N : ℝ) - 2 * superAlpha p) = 0 by ring,
          Real.rpow_zero, mul_one]

/-! ### 3. Small-Amplitude Bessel Limit as `A → 0⁺` -/

/-- At zero nonlinearity `κ = 0`, unit frequency `γ = 1`, and unit initial value `y₀ = 1`,
`radialShootSol N p 1 0 1` coincides globally with `besselRadialProfile N`. -/
theorem radialShootSol_linear_eq_besselRadialProfile {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : 1 < p) :
    radialShootSol N p 1 0 1 = besselRadialProfile N := by
  symm
  refine eq_radialShootSol_of_isGlobalRadialShootSol hN hp zero_lt_one le_rfl
    (isGlobalRadialShootSol_iff.mpr ?_)
  refine ⟨(contDiff_besselRadialProfile N).of_le (by simp), even_besselRadialProfile N,
    besselRadialProfile_zero hN, fun r hr ↦ ?_⟩
  linarith [besselRadialProfile_ode (N := N) hr]

private lemma tendstoUniformlyOn_normalized_superShootSol_c1 {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : 1 < p) {L : ℝ} (hL : 0 ≤ L) :
    TendstoUniformlyOn (fun A s ↦ radialShootSol N p 1 (A ^ (p - 1)) 1 s)
      (besselRadialProfile N) (𝓝[>] 0) (Icc 0 L) ∧
    TendstoUniformlyOn (fun A s ↦ deriv (radialShootSol N p 1 (A ^ (p - 1)) 1) s)
      (deriv (besselRadialProfile N)) (𝓝[>] 0) (Icc 0 L) := by
  have ht_K : Tendsto (fun A : ℝ ↦ A ^ (p - 1)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero (by linarith)
  have hK_nn : ∀ᶠ A : ℝ in 𝓝[>] 0, 0 ≤ A ^ (p - 1) := by
    filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
    exact Real.rpow_nonneg hA.le _
  have hc1 := tendstoUniformlyOn_radialShootSol_c1 (γ₀ := 1) (κ₀ := 0) (y₀ := 1)
    (Γ := fun _ ↦ 1) (K := fun A : ℝ ↦ A ^ (p - 1)) (Y₀ := fun _ ↦ 1) hN hp zero_lt_one le_rfl
    tendsto_const_nhds ht_K tendsto_const_nhds hK_nn hL
  rwa [radialShootSol_linear_eq_besselRadialProfile hN hp] at hc1

/-- Small-amplitude zero convergence: `superZeroBranch N p j A → besselPosZero N j` as `A → 0⁺`
(`j ≥ 1`). -/
theorem tendsto_superZeroBranch_nhdsGT_zero {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (superZeroBranch N p j) (𝓝[>] 0) (𝓝 (besselPosZero N j)) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  let F : ℝ → ℝ → ℝ := fun A ↦ radialShootSol N p 1 (A ^ (p - 1)) 1
  have hF_eq : ∀ {A : ℝ}, 0 < A → F A = fun s ↦ A⁻¹ * superShootSol N p A s := by
    intro A hA
    have hdiv := radialShootSol_div_pos hN hp1 zero_lt_one zero_le_one hA
    rw [one_mul] at hdiv
    ext s
    dsimp only [F]
    rw [← congrFun hdiv s, superShootSol_apply, div_eq_inv_mul]
  have hF_zeros : ∀ᶠ A in 𝓝[>] (0 : ℝ), HasSimpleInfinitePosZeros (F A) := by
    filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
    rw [hF_eq hA]
    exact hasSimpleInfinitePosZeros_const_mul (inv_pos.mpr hA)
      (hasSimpleInfinitePosZeros_superShootSol hN hp hA)
  have ht := tendsto_nthPosZero_of_tendstoUniformlyOn_c1
    (hasSimpleInfinitePosZeros_besselRadialProfile hN) hF_zeros
    (fun L hL ↦ (tendstoUniformlyOn_normalized_superShootSol_c1 hN hp1 hL.le).1)
    (fun L hL ↦ (tendstoUniformlyOn_normalized_superShootSol_c1 hN hp1 hL.le).2) hj
  rw [nthPosZero_besselRadialProfile hN j] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
  rw [hF_eq hA, nthPosZero_const_mul (inv_pos.mpr hA)
    (hasSimpleInfinitePosZeros_superShootSol hN hp hA) j, ← superZeroBranch_apply]

/-- Small-amplitude mass degeneration: `superMassBranch N p j A → 0` as `A → 0⁺` (`j ≥ 1`). -/
theorem tendsto_superMassBranch_nhdsGT_zero {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (superMassBranch N p j) (𝓝[>] 0) (𝓝 0) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  let F : ℝ → ℝ → ℝ := fun A ↦ radialShootSol N p 1 (A ^ (p - 1)) 1
  let ζ := besselPosZero N j
  have hζ_pos : 0 < ζ := besselPosZero_pos hN hj
  have hS_tend : Tendsto (superZeroBranch N p j) (𝓝[>] 0) (𝓝 ζ) :=
    tendsto_superZeroBranch_nhdsGT_zero hN hp hj
  have hpow_tend : Tendsto
      (fun A ↦ superZeroBranch N p j A ^ (2 * superAlpha p - (N : ℝ))) (𝓝[>] 0)
      (𝓝 (ζ ^ (2 * superAlpha p - (N : ℝ)))) :=
    hS_tend.rpow_const (Or.inl hζ_pos.ne')
  have hunif_F := (tendstoUniformlyOn_normalized_superShootSol_c1 hN hp1
    (by positivity : 0 ≤ ζ + 1)).1
  have hunif_int := tendstoUniformlyOn_sq_mul_pow (N := N)
    (contDiff_besselRadialProfile N).continuous (by positivity) hunif_F
  have hF_cont : ∀ᶠ A in 𝓝[>] (0 : ℝ),
      Continuous (fun s ↦ (F A s) ^ 2 * s ^ (N - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
    exact (((contDiff_two_radialShootSol hN hp1 zero_lt_one
      (Real.rpow_nonneg hA.le _) 1).continuous.pow 2).mul (continuous_pow (N - 1)))
  have hint_tend := tendsto_intervalIntegral_of_tendstoUniformlyOn hζ_pos hS_tend
    (((contDiff_besselRadialProfile N).continuous.pow 2).mul (continuous_pow (N - 1)))
    hF_cont hunif_int
  have hA2_tend : Tendsto (fun A : ℝ ↦ A ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hprod := (((hpow_tend.const_mul (unitSphereArea N)).mul hA2_tend).mul hint_tend)
  rw [mul_zero, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
  have hz_eq : ∀ s : ℝ, superShootSol N p A s = A * F A s := by
    intro s
    have hdiv := congrFun (radialShootSol_div_pos hN hp1 zero_lt_one zero_le_one hA) s
    rw [one_mul] at hdiv
    dsimp [F]
    rw [← hdiv, superShootSol_apply, mul_div_cancel₀ _ hA.ne']
  have hint_scale : (∫ s in (0 : ℝ)..superZeroBranch N p j A,
      (superShootSol N p A s) ^ 2 * s ^ (N - 1)) =
      A ^ 2 * ∫ s in (0 : ℝ)..superZeroBranch N p j A, (F A s) ^ 2 * s ^ (N - 1) := by
    have hcongr : (fun s : ℝ ↦ (superShootSol N p A s) ^ 2 * s ^ (N - 1)) =
        fun s ↦ A ^ 2 * ((F A s) ^ 2 * s ^ (N - 1)) := by
      ext s; rw [hz_eq s]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [superMassBranch_apply, hint_scale]
  ring

/-! ### 4. Supercritical Radial Mass Threshold and Interval Characterization -/

/-- Supercritical radial mass threshold `ρ_rad^*(p) = sup ℛ_rad(p)`. -/
noncomputable def superRadialMassThreshold (N : ℕ) (p : ℝ) : ℝ :=
  sSup (radialAttainableMassSet N p)

theorem superRadialMassThreshold_def (N : ℕ) (p : ℝ) :
    superRadialMassThreshold N p = sSup (radialAttainableMassSet N p) := by rfl

/-- In the supercritical regime (`N ≥ 3`, `p > p_c`), `radialAttainableMassSet N p` is nonempty. -/
theorem radialAttainableMassSet_nonempty {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    (radialAttainableMassSet N p).Nonempty :=
  ⟨superMassBranch N p 1 1, superMassBranch_mem_radialAttainableMassSet hN hp le_rfl zero_lt_one⟩

/-- In the supercritical regime (`N ≥ 3`, `p > p_c`), `radialAttainableMassSet N p` is bounded
above. -/
theorem bddAbove_radialAttainableMassSet {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    BddAbove (radialAttainableMassSet N p) := by
  obtain ⟨M, _, hM⟩ := exists_superMassBranch_upper_bound hN hp
  refine ⟨M, fun ρ hρ ↦ ?_⟩
  rw [radialAttainableMassSet_eq_iUnion hN hp] at hρ
  simp only [mem_iUnion, mem_image, mem_Ioi] at hρ
  rcases hρ with ⟨j, hj, A, hA, rfl⟩
  exact hM j hj A hA

/-- Complete characterization of the supercritical radial attainable mass set `ℛ_rad(p)`:
`0 < ρ_rad^*(p) < ∞`, either `ℛ_rad(p) = (0, ρ_rad^*(p))` or `ℛ_rad(p) = (0, ρ_rad^*(p)]`, every
mass `ρ ∈ (0, ρ_rad^*(p))` is attained by a nontrivial normalized radial solution, and no radial
normalized solution exists for `ρ > ρ_rad^*(p)`. -/
theorem thm_superradial_mass_set {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    0 < superRadialMassThreshold N p ∧
      (radialAttainableMassSet N p = Ioo 0 (superRadialMassThreshold N p) ∨
        radialAttainableMassSet N p = Ioc 0 (superRadialMassThreshold N p)) ∧
      (∀ ρ ∈ Ioo 0 (superRadialMassThreshold N p),
        ∃ u lam, IsNormalizedRadialSol N p ρ u lam ∧ IsNontrivialOnUnitBall u) ∧
      (∀ ρ > superRadialMassThreshold N p,
        ¬ ∃ u lam, IsNormalizedRadialSol N p ρ u lam) := by
  have hne := radialAttainableMassSet_nonempty hN hp
  have hbdd := bddAbove_radialAttainableMassSet hN hp
  have hthresh_pos : 0 < superRadialMassThreshold N p := by
    rw [superRadialMassThreshold_def]
    exact lt_of_lt_of_le (superMassBranch_pos hN hp le_rfl zero_lt_one)
      (le_csSup hbdd (superMassBranch_mem_radialAttainableMassSet hN hp le_rfl zero_lt_one))
  have hIoo_sub : Ioo 0 (superRadialMassThreshold N p) ⊆ radialAttainableMassSet N p := by
    intro ρ hρ
    rw [superRadialMassThreshold_def] at hρ
    obtain ⟨m, hm_mem, hρ_lt_m⟩ := exists_lt_of_lt_csSup hne hρ.2
    rw [radialAttainableMassSet_eq_iUnion hN hp] at hm_mem
    simp only [mem_iUnion, mem_image, mem_Ioi] at hm_mem
    rcases hm_mem with ⟨j, hj, A₀, hA₀, rfl⟩
    have ht0 := tendsto_superMassBranch_nhdsGT_zero hN hp hj
    have hev_lt : ∀ᶠ A in 𝓝[>] (0 : ℝ), superMassBranch N p j A < ρ :=
      ht0.eventually (gt_mem_nhds hρ.1)
    have hev_Ioo : ∀ᶠ A in 𝓝[>] (0 : ℝ), A ∈ Ioo 0 A₀ :=
      Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hA₀)
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨A₁, ⟨hA₁_pos, hA₁_lt⟩, hM₁_lt⟩ := (hev_Ioo.and hev_lt).exists
    have hcont : ContinuousOn (superMassBranch N p j) (Icc A₁ A₀) :=
      (continuousOn_superMassBranch hN hp hj).mono fun A hA ↦ lt_of_lt_of_le hA₁_pos hA.1
    obtain ⟨A_star, hA_star_Icc, hM_star⟩ := intermediate_value_Icc hA₁_lt.le hcont
      ⟨hM₁_lt.le, hρ_lt_m.le⟩
    rw [← hM_star]
    exact superMassBranch_mem_radialAttainableMassSet hN hp hj
      (lt_of_lt_of_le hA₁_pos hA_star_Icc.1)
  have hsub_Ioc : radialAttainableMassSet N p ⊆ Ioc 0 (superRadialMassThreshold N p) := by
    intro ρ hρ
    rw [superRadialMassThreshold_def]
    exact ⟨pos_of_mem_radialAttainableMassSet hρ, le_csSup hbdd hρ⟩
  have hdichot : radialAttainableMassSet N p = Ioo 0 (superRadialMassThreshold N p) ∨
      radialAttainableMassSet N p = Ioc 0 (superRadialMassThreshold N p) := by
    by_cases hmem : superRadialMassThreshold N p ∈ radialAttainableMassSet N p
    · right
      refine Subset.antisymm hsub_Ioc fun ρ hρ ↦ ?_
      rcases lt_or_eq_of_le hρ.2 with hlt | rfl
      · exact hIoo_sub ⟨hρ.1, hlt⟩
      · exact hmem
    · left
      refine Subset.antisymm (fun ρ hρ ↦ ?_) hIoo_sub
      have h_ioc := hsub_Ioc hρ
      exact ⟨h_ioc.1, lt_of_le_of_ne h_ioc.2 fun heq ↦ hmem (heq ▸ hρ)⟩
  refine ⟨hthresh_pos, hdichot, ?_, ?_⟩
  · intro ρ hρ
    rcases mem_radialAttainableMassSet_iff.mp (hIoo_sub hρ) with ⟨u, lam, hsol, hnt, hbm⟩
    exact ⟨u, lam, isNormalizedRadialSol_iff.mpr ⟨hsol, hbm⟩, hnt⟩
  · intro ρ hρ ⟨u, lam, hnorm⟩
    rcases isNormalizedRadialSol_iff.mp hnorm with ⟨hsol, hbm⟩
    have hρ_pos : 0 < ρ := hthresh_pos.trans hρ
    have hnt : IsNontrivialOnUnitBall u :=
      isNontrivialOnUnitBall_of_ballMass_pos (hbm.symm ▸ hρ_pos)
    have hmem : ρ ∈ radialAttainableMassSet N p :=
      mem_radialAttainableMassSet_iff.mpr ⟨u, lam, hsol, hnt, hbm⟩
    exact hρ.not_ge (hsub_Ioc hmem).2

/-! ### 5. Intended-Domain Non-Vacuity on `B₁ ⊂ ℝ³` (`N = 3`, `p = 6`) -/

/-- In dimension `N = 3`, the Sobolev critical power equals `5`, so `p = 6` is strictly
supercritical. -/
theorem sobolevCritPower_three_eq_five :
    sobolevCritPower 3 = 5 ∧ sobolevCritPower 3 < 6 := by
  rw [sobolevCritPower_def]
  norm_num

/-- Non-vacuity on `B₁ ⊂ ℝ³` at `p = 6`: for every nodal index `j ≥ 1`, there exists a genuine
classical radial Dirichlet solution `(u, λ)` on `B₁ ⊂ ℝ³` with `u(0) > 0`, `λ < 0`, and interior
radial nodal radii `{r ∈ (0, 1) | u(r e₀) = 0}` given by the `j - 1` strictly ordered ratios
`S_k(1) / S_j(1)` (`1 ≤ k < j`). -/
theorem exists_nodal_radialDirichletSol_dim3_p6 {j : ℕ} (hj : 1 ≤ j) :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ) (lam : ℝ),
      IsRadialDirichletSol 3 6 u lam ∧
      IsNontrivialOnUnitBall u ∧
      0 < u 0 ∧
      lam < 0 ∧
      {r : ℝ | r ∈ Ioo (0 : ℝ) 1 ∧ radialSlice (by decide) u r = 0} =
        (fun k : ℕ ↦ superZeroBranch 3 6 k 1 / superZeroBranch 3 6 j 1) '' Ico 1 j := by
  have hN : 3 ≤ (3 : ℕ) := le_rfl
  have hp : sobolevCritPower 3 < 6 := sobolevCritPower_three_eq_five.2
  have hp1 : (1 : ℝ) < 6 := by norm_num
  let S_j := superZeroBranch 3 6 j 1
  have hSj_pos : 0 < S_j := superZeroBranch_pos hN hp hj zero_lt_one
  let u := superRescaleProfile 3 6 1 S_j
  let lam := -S_j ^ 2
  rcases isRadialDirichletSol_superRescaleProfile hN hp zero_lt_one hSj_pos
    (superShootSol_superZeroBranch hN hp hj zero_lt_one) with ⟨hsol, hnt⟩
  have hu0 : 0 < u 0 := by
    dsimp [u]
    rw [superRescaleProfile_apply, norm_zero, mul_zero, superShootSol_zero hN hp1 1, mul_one]
    exact Real.rpow_pos_of_pos hSj_pos _
  have hlam : lam < 0 := neg_lt_zero.mpr (sq_pos_of_pos hSj_pos)
  refine ⟨u, lam, hsol, hnt, hu0, hlam, ?_⟩
  ext r
  simp only [Set.mem_ofPred_eq, mem_image, mem_Ico]
  have hzeros := hasSimpleInfinitePosZeros_superShootSol hN hp (p := 6) (A := 1) zero_lt_one
  have hmono := strictMono_superZeroBranch hN hp (p := 6) (A := 1) zero_lt_one
  refine ⟨fun ⟨hr_Ioo, hur⟩ ↦ ?_, ?_⟩
  · rw [radialSlice_def] at hur
    dsimp [u] at hur
    rw [superRescaleProfile_apply, norm_smul, norm_radialBasisZero, mul_one,
      Real.norm_eq_abs, abs_of_pos hr_Ioo.1] at hur
    have hz : superShootSol 3 6 1 (S_j * r) = 0 :=
      (mul_eq_zero.mp hur).resolve_left (Real.rpow_pos_of_pos hSj_pos _).ne'
    obtain ⟨k, hk1, hkr⟩ := (pos_zero_iff_exists_nthPosZero hzeros (mul_pos hSj_pos hr_Ioo.1)).mp hz
    rw [← superZeroBranch_apply] at hkr
    have hkj : k < j := by
      by_contra! hge
      have hle : S_j ≤ superZeroBranch 3 6 k 1 := hmono.monotone hge
      have hlt : S_j * r < S_j := mul_lt_of_lt_one_right hSj_pos hr_Ioo.2
      linarith
    exact ⟨k, ⟨hk1, hkj⟩, (div_eq_iff hSj_pos.ne').mpr (by linarith [hkr])⟩
  · rintro ⟨k, ⟨hk1, hkj⟩, rfl⟩
    have hSk_pos : 0 < superZeroBranch 3 6 k 1 := superZeroBranch_pos hN hp hk1 zero_lt_one
    have hSk_lt : superZeroBranch 3 6 k 1 < S_j := hmono hkj
    have hr_Ioo : superZeroBranch 3 6 k 1 / S_j ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hSk_pos hSj_pos, (div_lt_one hSj_pos).mpr hSk_lt⟩
    refine ⟨hr_Ioo, ?_⟩
    rw [radialSlice_def]
    dsimp [u]
    rw [superRescaleProfile_apply, norm_smul, norm_radialBasisZero, mul_one,
      Real.norm_eq_abs, abs_of_pos hr_Ioo.1, mul_div_cancel₀ _ hSj_pos.ne',
      superShootSol_superZeroBranch hN hp hk1 zero_lt_one, mul_zero]

/-- Non-vacuity of the attainable radial mass set on `B₁ ⊂ ℝ³` at `p = 6`:
`radialAttainableMassSet 3 6` is nonempty and bounded above with `0 < superRadialMassThreshold 3 6`,
and every mass `ρ ∈ (0, superRadialMassThreshold 3 6)` is realized by a nontrivial classical
normalized radial solution on `B₁ ⊂ ℝ³`. -/
theorem nonempty_and_bddAbove_radialAttainableMassSet_dim3_p6 :
    0 < superRadialMassThreshold 3 6 ∧
      (radialAttainableMassSet 3 6).Nonempty ∧
      BddAbove (radialAttainableMassSet 3 6) ∧
      ∀ ρ ∈ Ioo 0 (superRadialMassThreshold 3 6),
        ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ) (lam : ℝ),
          IsNormalizedRadialSol 3 6 ρ u lam ∧ IsNontrivialOnUnitBall u := by
  have hN : 3 ≤ (3 : ℕ) := le_rfl
  have hp : sobolevCritPower 3 < 6 := sobolevCritPower_three_eq_five.2
  rcases thm_superradial_mass_set hN hp with ⟨hpos, _, hattain, _⟩
  exact ⟨hpos, radialAttainableMassSet_nonempty hN hp,
    bddAbove_radialAttainableMassSet hN hp, hattain⟩

end Papers.arxiv_2610_04935
