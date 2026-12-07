module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Upadhyay, Siddhartha Ganguly,
   Debasish Chatterjee, "Exact Solutions to a Class of Constrained Optimal Control Problems via
   Lossless Convexification for Digital Control", arXiv:2607.12109v1,
   https://arxiv.org/abs/2607.12109, DOI: https://doi.org/10.1016/j.automatica.2026.113169.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12109.CSIPFormulation
public import Papers.arxiv_2607_12109.MainResults
public import Papers.arxiv_2607_12109.PlanetaryLanding

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Lossless Convexification and CSIP Sampling

Constructs concrete `AnnularLinearOCP` counterexamples satisfying every standing hypothesis
`(4-a)`–`(4-c)` and every explicit local hypothesis of the corresponding source statement in
`arXiv:2607.12109v1`, refuting the unguarded statements of Assumption 2.1 / Theorem 2.2,
Assumption 2.4 / Theorems 3.2(i) and 3.5(a), and Assumption 2.1 on the 3-DoF planetary landing
subspace (`Numerics.tex`). (The half-open parametrization endpoint counterexample and repair
for `Problem_Setup.tex:97-104` live in `BasisEndpointRepair.lean`.)

## Main declarations

- `Papers.arxiv_2607_12109.erratum1aOCP`, `Papers.arxiv_2607_12109.erratum1aOCP_isRegular`,
  `Papers.arxiv_2607_12109.erratum1aOCP_hasFriendSubspace`,
  `Papers.arxiv_2607_12109.erratum1aOCP_interior_feasible`,
  `Papers.arxiv_2607_12109.erratum1aOCP_counterexample`: 1D counterexample with `𝕏 = ℝ`, `cF = 0`,
  feedback friends `(F, G) = (0, 1)`, nonempty interior feasible control set, and relaxed optimum
  `(0, 1)` violating the lower annular control bound.
- `Papers.arxiv_2607_12109.erratum1bOCP`, `Papers.arxiv_2607_12109.erratum1bOCP_isRegular`,
  `Papers.arxiv_2607_12109.erratum1bOCP_cF_linear_ne_zero`,
  `Papers.arxiv_2607_12109.erratum1bOCP_hasFriendSubspace`,
  `Papers.arxiv_2607_12109.erratum1bOCP_feasible`,
  `Papers.arxiv_2607_12109.erratum1bOCP_counterexample`: 2D counterexample with proper subspace
  `𝕏 = span{e₁}`, nonzero terminal cost gradient `cF.linear ≠ 0`, feedback friends
  `(0, diag(0, 1))`, feasible strictly interior control, and relaxed optimum `(0, 1)`.
- `Papers.arxiv_2607_12109.erratum2OCP`, `Papers.arxiv_2607_12109.erratum2OCP_isRegular`,
  `Papers.arxiv_2607_12109.erratum2OCP_hasRelativeSlater`,
  `Papers.arxiv_2607_12109.erratum2OCP_feasible`,
  `Papers.arxiv_2607_12109.erratum2OCP_not_hasStrictSlater`: 2D double-integrator counterexample
  with proper subspace `𝕏 = span{e₀}` satisfying relative Slater feasibility while failing ambient
  strict Slater feasibility for every `(x0, N)`.
- `Papers.arxiv_2607_12109.erratum2OCP_paramStateFun_one`,
  `Papers.arxiv_2607_12109.erratum2OCP_sampledValueFn_zero`,
  `Papers.arxiv_2607_12109.erratum2OCP_sampledValueFn_pos`,
  `Papers.arxiv_2607_12109.erratum2OCP_not_continuousOn_sampledValueFn`,
  `Papers.arxiv_2607_12109.erratum2OCP_regSampledValueFn_jump`,
  `Papers.arxiv_2607_12109.erratum2OCP_not_continuousOn_regSampledValueFn`: explicit jump
  discontinuities of both `sampledValueFn` and `regSampledValueFn` at `Tseq = 0` under relative
  Slater feasibility.
- `Papers.arxiv_2607_12109.not_hasFriendSubspace_of_landingSubspace`,
  `Papers.arxiv_2607_12109.landingEnergyCaseI_not_hasFriendSubspace`,
  `Papers.arxiv_2607_12109.landingFuel_not_hasFriendSubspace`,
  `Papers.arxiv_2607_12109.landingEnergyCaseII_not_hasFriendSubspace`,
  `Papers.arxiv_2607_12109.landingInvariantSubspace`,
  `Papers.arxiv_2607_12109.hasFriendSubspace_of_landingInvariantSubspace`,
  `Papers.arxiv_2607_12109.stateTrajectory_mem_landingInvariantSubspace_of_mem_landingSubspace`,
  `Papers.arxiv_2607_12109.landingInvariant_lossless_witness`:
  failure of `HasFriendSubspace` on the literal 5D landing subspace `r₁ = r₂` (`Numerics.tex:29`),
  restoration of `HasFriendSubspace` on the 4D invariant subspace `r₁ = r₂ ∧ v₁ = v₂`, and
  instantiation of unified derived-PMP lossless recovery (`rF = landingRF`, `cF = 0`).

## Source correspondence

Anchored to `arXiv:2607.12109v1`:
- `Problem_Setup.tex`: Assumption 2.1, Theorem 2.2 (citing `[MWHBA-14b, Theorem 2]`),
  Assumption 2.4, Remark 2.5.
- `main_results.tex`: Theorem 3.2, Theorem 3.5.
- `Numerics.tex`: Eq. (52) and line 29 asserting Assumption 2.1.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2607_12109

/-! ### Shared Regularity, Lower-Bound, and Discontinuity Helpers -/

private lemma isRegular_of_norm_id {dx du dr m : ℕ} (P : AnnularLinearOCP dx du dr m)
    (hdims : 0 < dx ∧ 0 < du ∧ 0 < dr ∧ 0 < m) (hT : P.T = 1) (hkappa : P.kappa = norm)
    (hrho1 : P.rho1 = 1) (hrho2 : P.rho2 = 2) (hc : P.c = id)
    (hne : P.controlConstraintSet.Nonempty) :
    P.IsRegular := by
  rw [AnnularLinearOCP.isRegular_iff]
  refine ⟨hdims, hT ▸ zero_lt_one, ?_, ?_, ?_, ?_, ?_, ⟨hrho1 ▸ zero_lt_one, ?_⟩, hne, ?_, ?_,
    ?_, ?_⟩
  · rw [hkappa]; exact fun M ↦ ⟨M, fun _ hx ↦ hx⟩
  · rw [hkappa]
    refine ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  · rw [hkappa]; exact convexOn_norm convex_univ
  · rw [hkappa]; exact norm_nonneg
  · rw [hkappa]; exact fun _ hu ↦ norm_pos_iff.mpr hu
  · rw [hrho1, hrho2]; norm_num
  · rw [hc]; exact convexOn_id (convex_Ici 0)
  · rw [hc]; exact fun _ hs ↦ hs
  · rw [hc]; exact fun _ hs ↦ hs
  · rw [hc]
    exact fun _ _ ↦ ⟨1, Set.Ici 0, self_mem_nhdsWithin, LipschitzWith.id.lipschitzOnWith⟩

private lemma one_le_integral_c_of_isRelaxedFeasible {dx du dr m : ℕ}
    {P : AnnularLinearOCP dx du dr m} {x0 : EuclideanSpace ℝ (Fin dx)}
    {u : ℝ → EuclideanSpace ℝ (Fin du)} {s : ℝ → ℝ}
    (hT : P.T = 1) (hrho1 : P.rho1 = 1) (hc : P.c = id)
    (hfeas : P.IsRelaxedFeasible x0 u s) :
    1 ≤ ∫ t in (0 : ℝ)..P.T, P.c (s t) := by
  rw [AnnularLinearOCP.isRelaxedFeasible_iff] at hfeas
  rcases hfeas with ⟨_, hs_pc, _, _, hs_pt⟩
  have hs_int : IntervalIntegrable s volume 0 P.T := hs_pc.intervalIntegrable (hT ▸ zero_le_one)
  rw [hT] at hs_int hs_pt ⊢
  rw [hc]
  have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hs_int
    fun t ht ↦ by
      have hmem : P.rho1 ≤ s t := (hs_pt t ht).1.1
      rwa [hrho1] at hmem
  dsimp only [id]
  simpa using hmono

private lemma not_continuousOn_pi_Icc_of_jump_at_zero {Ntilde : ℕ}
    {g : (Fin Ntilde → ℝ) → ℝ} {a b : ℝ} (hab : a < b)
    (hg0 : g (fun _ ↦ 0) ≤ a) (hgpos : ∀ δ ∈ Ioc (0 : ℝ) 1, b ≤ g (fun _ ↦ δ)) :
    ¬ ContinuousOn g (Set.pi univ (fun _ : Fin Ntilde ↦ Icc (0 : ℝ) 1)) := by
  intro hcont
  let S : Set (Fin Ntilde → ℝ) := Set.pi univ (fun _ : Fin Ntilde ↦ Icc (0 : ℝ) 1)
  have h0_mem : (fun _ : Fin Ntilde ↦ (0 : ℝ)) ∈ S :=
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hε_pos : 0 < (b - a) / 2 := by linarith
  obtain ⟨r, hr_pos, hr⟩ := (Metric.continuousOn_iff.mp hcont) (fun _ ↦ 0) h0_mem _ hε_pos
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  let y : Fin Ntilde → ℝ := fun _ ↦ δ
  have hy_mem : y ∈ S := fun _ _ ↦ ⟨hδ_pos.le, hδ_le_one⟩
  have hy_dist : dist y (fun _ : Fin Ntilde ↦ (0 : ℝ)) < r := by
    rw [dist_pi_lt_iff hr_pos]
    intro _
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hdist_val : dist (g y) (g (fun _ ↦ 0)) < (b - a) / 2 := hr y hy_mem hy_dist
  have hgy : b ≤ g y := hgpos δ ⟨hδ_pos, hδ_le_one⟩
  have hsub : b - a ≤ dist (g y) (g (fun _ ↦ 0)) := by
    rw [Real.dist_eq]
    exact le_trans (by linarith) (le_abs_self _)
  linarith

private lemma norm_single_eq_abs {d : ℕ} (i : Fin d) (r : ℝ) :
    ‖EuclideanSpace.single i r‖ = |r| := by
  rw [PiLp.norm_single, Real.norm_eq_abs]

private lemma toLp_zero_three_halves_norm :
    ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖ = 3 / 2 := by
  have heq : WithLp.toLp 2 ![(0 : ℝ), 3 / 2] = EuclideanSpace.single 1 (3 / 2 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [heq, norm_single_eq_abs, abs_of_pos (by norm_num)]

/-! ### 1. Erratum 1(a): 1D Counterexample on `𝕏 = ℝ` with `cF = 0` -/

section Erratum1a

/-- One-dimensional regular `AnnularLinearOCP` with full state space `𝕏 = ℝ`, `A = 0`, `B = 1`,
`κ = ‖·‖`, `ρ₁ = 1`, `ρ₂ = 2`, `C = 0`, `c = id`, and `cF = 0`. -/
@[expose]
noncomputable def erratum1aOCP : AnnularLinearOCP 1 1 1 1 where
  T := 1
  A := 0
  B := 1
  v := 0
  rF := 0
  stateSubspace := ⊤
  kappa := norm
  rho1 := 1
  rho2 := 2
  C := 0
  d := fun _ ↦ 1
  c := id
  cF := 0

/-- Standing data assumptions `(4-a)`–`(4-c)` hold for `erratum1aOCP`. -/
theorem erratum1aOCP_isRegular : erratum1aOCP.IsRegular := by
  refine isRegular_of_norm_id erratum1aOCP (by decide) rfl rfl rfl rfl rfl ?_
  refine ⟨EuclideanSpace.single 0 (3 / 2 : ℝ), ?_⟩
  rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
  change 1 ≤ ‖EuclideanSpace.single 0 (3 / 2 : ℝ)‖ ∧
    ‖EuclideanSpace.single 0 (3 / 2 : ℝ)‖ ≤ 2 ∧
    ∀ j : Fin 1, ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ _) j ≤ 1
  rw [norm_single_eq_abs, abs_of_pos (by norm_num)]
  exact ⟨by norm_num, by norm_num, fun _ ↦ by simp⟩

/-- `erratum1aOCP` satisfies the friend-subspace criterion via `(F, G) = (0, 1)`. -/
theorem erratum1aOCP_hasFriendSubspace : erratum1aOCP.HasFriendSubspace := by
  rw [AnnularLinearOCP.hasFriendSubspace_iff]
  refine ⟨0, 1, ?_⟩
  have hreach : Matrix.reachableSubmodule (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmul : ((0 : Matrix (Fin 1) (Fin 1) ℝ) ^ 0 * (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ x =
        x := by simp
    exact hmul ▸ Matrix.pow_mul_mulVec_mem_reachableSubmodule
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 x
  have hsc :
      Matrix.stronglyControllableSubspace
          (erratum1aOCP.A + erratum1aOCP.B * 0)
          (erratum1aOCP.B * 1)
          (erratum1aOCP.C * 0)
          (erratum1aOCP.C * 1) = ⊤ := by
    change Matrix.stronglyControllableSubspace
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * 0)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1)
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0)
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 1) = ⊤
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul]
    rw [Matrix.stronglyControllableSubspace_zero_output]
    exact hreach
  have hsub : erratum1aOCP.stateSubspace = ⊤ := rfl
  rw [hsub, eq_top_iff]
  intro x _
  rw [Matrix.mem_stronglyControllableSubspaceEuclidean_iff, hsc]
  exact Submodule.mem_top

/-- `erratum1aOCP` admits a strictly interior feasible control `u₀ ≡ 3/2` for the original OCP:
every piecewise-continuous perturbation within `ε = 1/4` in `L^∞` remains feasible. -/
theorem erratum1aOCP_interior_feasible :
    ∃ u₀ : ℝ → EuclideanSpace ℝ (Fin 1),
      erratum1aOCP.IsFeasibleControl 0 u₀ ∧
      (∀ t ∈ Icc 0 erratum1aOCP.T,
        erratum1aOCP.rho1 < erratum1aOCP.kappa (u₀ t) ∧
        erratum1aOCP.kappa (u₀ t) < erratum1aOCP.rho2 ∧
        ∀ j : Fin 1, (erratum1aOCP.C *ᵥ (u₀ t).ofLp) j < erratum1aOCP.d j) ∧
      ∃ ε > 0, ∀ u : ℝ → EuclideanSpace ℝ (Fin 1),
        IsPiecewiseContinuousOn u 0 erratum1aOCP.T →
        (∀ t ∈ Icc 0 erratum1aOCP.T, dist (u t) (u₀ t) < ε) →
        erratum1aOCP.IsFeasibleControl 0 u := by
  let u₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (3 / 2 : ℝ)
  have hu₀_norm : ∀ t : ℝ, ‖u₀ t‖ = 3 / 2 := fun _ ↦ by
    simp [u₀]
  have hfeas_ball : ∀ u : ℝ → EuclideanSpace ℝ (Fin 1),
      IsPiecewiseContinuousOn u 0 erratum1aOCP.T →
      (∀ t ∈ Icc 0 erratum1aOCP.T, dist (u t) (u₀ t) < 1 / 4) →
      erratum1aOCP.IsFeasibleControl 0 u := by
    intro u hu_pc hdist
    rw [AnnularLinearOCP.isFeasibleControl_iff, AnnularLinearOCP.isAdmissibleControl_iff]
    refine ⟨⟨hu_pc, fun t ht ↦ ?_⟩, rfl, fun _ _ ↦ Submodule.mem_top⟩
    rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
    have hdiff := abs_norm_sub_norm_le (u t) (u₀ t)
    have hlt : |‖u t‖ - ‖u₀ t‖| < 1 / 4 := by
      simpa [dist_eq_norm] using hdiff.trans_lt (hdist t ht)
    rw [hu₀_norm t, abs_lt] at hlt
    change 1 ≤ ‖u t‖ ∧ ‖u t‖ ≤ 2 ∧ ∀ j : Fin 1, ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ _) j ≤ 1
    exact ⟨by linarith, by linarith, fun _ ↦ by simp⟩
  refine ⟨u₀, hfeas_ball u₀ (isPiecewiseContinuousOn_const _ _ _) fun t _ ↦ by simp,
    fun t _ ↦ ?_, 1 / 4, by norm_num, hfeas_ball⟩
  change 1 < ‖u₀ t‖ ∧ ‖u₀ t‖ < 2 ∧ ∀ j : Fin 1, ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ _) j < 1
  rw [hu₀_norm t]
  exact ⟨by norm_num, by norm_num, fun _ ↦ by simp⟩

/-- Counterexample to unguarded lossless convexification on `erratum1aOCP`: `(u*, s*) = (0, 1)` is
optimal for the convexified OCP while `u* = 0` is neither admissible nor optimal for the original
OCP. -/
theorem erratum1aOCP_counterexample :
    erratum1aOCP.IsRelaxedOptimal 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ¬ erratum1aOCP.IsAdmissibleControl (fun _ ↦ 0) ∧
      ¬ erratum1aOCP.IsOptimalControl 0 (fun _ ↦ 0) := by
  let u_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let s_star : ℝ → ℝ := fun _ ↦ 1
  have hrel_feas : erratum1aOCP.IsRelaxedFeasible 0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff]
    refine ⟨isPiecewiseContinuousOn_const _ _ _, isPiecewiseContinuousOn_const _ _ _, rfl,
      fun _ _ ↦ Submodule.mem_top, fun _ _ ↦ ?_⟩
    change (1 : ℝ) ∈ Icc 1 2 ∧ (∀ j : Fin 1, ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ _) j ≤ 1) ∧
      ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ≤ 1
    exact ⟨⟨le_rfl, by norm_num⟩, fun _ ↦ by simp, by norm_num⟩
  have hcost_star : erratum1aOCP.relaxedCost 0 u_star s_star = 1 := by
    rw [AnnularLinearOCP.relaxedCost_def]
    change (0 : ℝ) + ∫ t in (0 : ℝ)..1, (1 : ℝ) = 1
    simp
  have hrel_opt : erratum1aOCP.IsRelaxedOptimal 0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedOptimal_iff]
    refine ⟨hrel_feas, fun u s hfeas ↦ ?_⟩
    rw [hcost_star, AnnularLinearOCP.relaxedCost_def]
    have hcF0 : erratum1aOCP.cF (erratum1aOCP.stateTrajectory 0 u erratum1aOCP.T) = 0 := rfl
    rw [hcF0, zero_add]
    exact one_le_integral_c_of_isRelaxedFeasible rfl rfl rfl hfeas
  have hnot_adm : ¬ erratum1aOCP.IsAdmissibleControl u_star := by
    intro hadm
    rw [AnnularLinearOCP.isAdmissibleControl_iff] at hadm
    have hmem := hadm.2 0 ⟨le_rfl, zero_le_one⟩
    rw [AnnularLinearOCP.mem_controlConstraintSet_iff] at hmem
    have hnorm : (1 : ℝ) ≤ ‖(0 : EuclideanSpace ℝ (Fin 1))‖ := hmem.1
    simp at hnorm
    linarith
  have hnot_opt : ¬ erratum1aOCP.IsOptimalControl 0 u_star := fun hopt ↦ by
    rw [AnnularLinearOCP.isOptimalControl_iff, AnnularLinearOCP.isFeasibleControl_iff] at hopt
    exact hnot_adm hopt.1.1
  exact ⟨hrel_opt, hnot_adm, hnot_opt⟩

end Erratum1a

/-! ### 2. Erratum 1(b): 2D Counterexample on `𝕏 = span{e₁}` with `cF.linear ≠ 0` -/

section Erratum1b

/-- Two-dimensional regular `AnnularLinearOCP` with proper state subspace `𝕏 = span{e₁}`,
`A = 0`, `B = I₂`, `C = [1, 0]`, `d = 1`, `c = id`, and `cF(x) = x₀` (`cF.linear ≠ 0`). -/
@[expose]
noncomputable def erratum1bOCP : AnnularLinearOCP 2 2 1 1 where
  T := 1
  A := 0
  B := 1
  v := 0
  rF := 0
  stateSubspace := Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)}
  kappa := norm
  rho1 := 1
  rho2 := 2
  C := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0
  d := fun _ ↦ 1
  c := id
  cF :=
    { toFun := fun x ↦ x 0
      linear :=
        { toFun := fun x ↦ x 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_vadd' := fun _ _ ↦ rfl }

private lemma erratum1bOCP_C_mulVec (u : Fin 2 → ℝ) (j : Fin 1) :
    (erratum1bOCP.C *ᵥ u) j = u 0 := by
  fin_cases j
  simp [erratum1bOCP, Matrix.mulVec, dotProduct]

/-- Standing data assumptions `(4-a)`–`(4-c)` hold for `erratum1bOCP`. -/
theorem erratum1bOCP_isRegular : erratum1bOCP.IsRegular := by
  refine isRegular_of_norm_id erratum1bOCP (by decide) rfl rfl rfl rfl rfl ?_
  refine ⟨WithLp.toLp 2 ![0, 3 / 2], ?_⟩
  rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · change 1 ≤ ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖
    rw [toLp_zero_three_halves_norm]; norm_num
  · change ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖ ≤ 2
    rw [toLp_zero_three_halves_norm]; norm_num
  · rw [erratum1bOCP_C_mulVec]; simp [erratum1bOCP]

/-- The terminal cost `erratum1bOCP.cF` has nonzero linear part. -/
theorem erratum1bOCP_cF_linear_ne_zero : erratum1bOCP.cF.linear ≠ 0 := by
  intro hzero
  have heval := DFunLike.congr_fun hzero (EuclideanSpace.single 0 (1 : ℝ))
  have h1 : erratum1bOCP.cF.linear (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    change (EuclideanSpace.single 0 (1 : ℝ)) 0 = 1
    simp
  rw [heval] at h1
  simp at h1

/-- `erratum1bOCP` satisfies the friend-subspace criterion via `(F, G) = (0, diag(0, 1))`. -/
theorem erratum1bOCP_hasFriendSubspace : erratum1bOCP.HasFriendSubspace := by
  rw [AnnularLinearOCP.hasFriendSubspace_iff]
  refine ⟨0, Matrix.diagonal ![(0 : ℝ), 1], ?_⟩
  have hsc :
      Matrix.stronglyControllableSubspace
          (erratum1bOCP.A + erratum1bOCP.B * (0 : Matrix (Fin 2) (Fin 2) ℝ))
          (erratum1bOCP.B * Matrix.diagonal ![(0 : ℝ), 1])
          (erratum1bOCP.C * (0 : Matrix (Fin 2) (Fin 2) ℝ))
          (erratum1bOCP.C * Matrix.diagonal ![(0 : ℝ), 1]) =
        Submodule.span ℝ {![(0 : ℝ), 1]} := by
    simpa [erratum1bOCP] using Matrix.stronglyControllableSubspace_feedbackFriend_fin_two
  rw [Matrix.stronglyControllableSubspaceEuclidean_def, hsc, Submodule.map_span,
    Set.image_singleton]
  have hvec : (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![(0 : ℝ), 1] =
      EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  simp only [LinearEquiv.coe_coe, hvec]
  rfl

private lemma mem_span_e1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)} ↔ x 0 = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨?_, fun hx0 ↦ ⟨x 1, ?_⟩⟩
  · rintro ⟨r, rfl⟩
    simp
  · ext i; fin_cases i <;> simp [hx0]

private lemma erratum1bOCP_stateTrajectory_const_u0 (t : ℝ) :
    erratum1bOCP.stateTrajectory 0 (fun _ ↦ WithLp.toLp 2 ![0, 3 / 2]) t =
      WithLp.toLp 2 ![0, 3 * t / 2] := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  rw [WithLp.equiv_apply, WithLp.equiv_apply, AnnularLinearOCP.stateTrajectory_ofLp,
    Matrix.linearVariationOfConstants_def]
  change NormedSpace.exp ((t - 0) • (0 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ 0 +
      ∫ _ in (0 : ℝ)..t, NormedSpace.exp ((t - _) • (0 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![(0 : ℝ), 3 / 2] + 0) =
    ![0, 3 * t / 2]
  simp only [smul_zero, NormedSpace.exp_zero, Matrix.mulVec_zero, zero_add, Matrix.one_mulVec,
    add_zero, intervalIntegral.integral_const, sub_zero]
  ext i; fin_cases i <;> simp
  ring

/-- `erratum1bOCP` is feasible for the original OCP via the constant control `u₀ ≡ (0, 3/2)`,
satisfying strict control bounds `1 < κ(u₀) < 2`, `C u₀ < d` and state trajectory
`x(t) = (0, 3t/2) ∈ 𝕏`. -/
theorem erratum1bOCP_feasible :
    ∃ u₀ : ℝ → EuclideanSpace ℝ (Fin 2),
      erratum1bOCP.IsFeasibleControl 0 u₀ ∧
      (∀ t ∈ Icc 0 erratum1bOCP.T,
        erratum1bOCP.rho1 < erratum1bOCP.kappa (u₀ t) ∧
        erratum1bOCP.kappa (u₀ t) < erratum1bOCP.rho2 ∧
        ∀ j : Fin 1, (erratum1bOCP.C *ᵥ (u₀ t).ofLp) j < erratum1bOCP.d j) ∧
      ∀ t ∈ Icc 0 erratum1bOCP.T,
        erratum1bOCP.stateTrajectory 0 u₀ t = WithLp.toLp 2 ![0, 3 * t / 2] := by
  let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 3 / 2]
  refine ⟨u₀, ?_, fun t _ ↦ ?_, fun t _ ↦ erratum1bOCP_stateTrajectory_const_u0 t⟩
  · rw [AnnularLinearOCP.isFeasibleControl_iff, AnnularLinearOCP.isAdmissibleControl_iff]
    refine ⟨⟨isPiecewiseContinuousOn_const _ _ _, fun t _ ↦ ?_⟩, rfl, fun t _ ↦ ?_⟩
    · rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
      refine ⟨?_, ?_, fun j ↦ ?_⟩
      · change 1 ≤ ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖
        rw [toLp_zero_three_halves_norm]; norm_num
      · change ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖ ≤ 2
        rw [toLp_zero_three_halves_norm]; norm_num
      · rw [erratum1bOCP_C_mulVec]; simp [erratum1bOCP, u₀]
    · rw [erratum1bOCP_stateTrajectory_const_u0 t]
      change WithLp.toLp 2 ![(0 : ℝ), 3 * t / 2] ∈
        Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)}
      rw [mem_span_e1_iff]
      simp
  · refine ⟨?_, ?_, fun j ↦ ?_⟩
    · change 1 < ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖
      rw [toLp_zero_three_halves_norm]; norm_num
    · change ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖ < 2
      rw [toLp_zero_three_halves_norm]; norm_num
    · rw [erratum1bOCP_C_mulVec]; simp [erratum1bOCP, u₀]

/-- Counterexample to unguarded lossless convexification on `erratum1bOCP` even with
`cF.linear ≠ 0`: `(u*, s*) = (0, 1)` is optimal for the convexified OCP while `u* = 0` is neither
admissible nor optimal for the original OCP. -/
theorem erratum1bOCP_counterexample :
    erratum1bOCP.IsRelaxedOptimal 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ¬ erratum1bOCP.IsAdmissibleControl (fun _ ↦ 0) ∧
      ¬ erratum1bOCP.IsOptimalControl 0 (fun _ ↦ 0) := by
  let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let s_star : ℝ → ℝ := fun _ ↦ 1
  have hx0_zero : ∀ t : ℝ, erratum1bOCP.stateTrajectory 0 u_star t = 0 := fun t ↦ by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    rw [WithLp.equiv_apply, WithLp.equiv_apply, AnnularLinearOCP.stateTrajectory_ofLp,
      Matrix.linearVariationOfConstants_def]
    change NormedSpace.exp ((t - 0) • (0 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ 0 +
        ∫ _ in (0 : ℝ)..t, NormedSpace.exp ((t - _) • (0 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ 0 + 0) = 0
    simp
  have hrel_feas : erratum1bOCP.IsRelaxedFeasible 0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff]
    refine ⟨isPiecewiseContinuousOn_const _ _ _, isPiecewiseContinuousOn_const _ _ _, rfl,
      fun t _ ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [hx0_zero t]; exact Submodule.zero_mem _
    · refine ⟨⟨le_rfl, by simp [erratum1bOCP, s_star]⟩, fun j ↦ ?_, ?_⟩
      · rw [erratum1bOCP_C_mulVec]; simp [erratum1bOCP, u_star]
      · change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1; norm_num
  have hcost_star : erratum1bOCP.relaxedCost 0 u_star s_star = 1 := by
    rw [AnnularLinearOCP.relaxedCost_def]
    change (erratum1bOCP.stateTrajectory 0 u_star 1) 0 +
        ∫ t in (0 : ℝ)..1, (1 : ℝ) = 1
    rw [hx0_zero 1]
    simp
  have hrel_opt : erratum1bOCP.IsRelaxedOptimal 0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedOptimal_iff]
    refine ⟨hrel_feas, fun u s hfeas ↦ ?_⟩
    have hx_mem : erratum1bOCP.stateTrajectory 0 u erratum1bOCP.T ∈ erratum1bOCP.stateSubspace :=
      (AnnularLinearOCP.isRelaxedFeasible_iff.mp hfeas).2.2.2.1 erratum1bOCP.T
        ⟨zero_le_one, le_rfl⟩
    change erratum1bOCP.stateTrajectory 0 u 1 ∈
      Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)} at hx_mem
    have hx_coord0 : (erratum1bOCP.stateTrajectory 0 u 1) 0 = 0 := mem_span_e1_iff.mp hx_mem
    have hcF_zero : erratum1bOCP.cF (erratum1bOCP.stateTrajectory 0 u erratum1bOCP.T) = 0 :=
      hx_coord0
    rw [hcost_star, AnnularLinearOCP.relaxedCost_def, hcF_zero, zero_add]
    exact one_le_integral_c_of_isRelaxedFeasible rfl rfl rfl hfeas
  have hnot_adm : ¬ erratum1bOCP.IsAdmissibleControl u_star := by
    intro hadm
    rw [AnnularLinearOCP.isAdmissibleControl_iff] at hadm
    have hmem := hadm.2 0 ⟨le_rfl, zero_le_one⟩
    rw [AnnularLinearOCP.mem_controlConstraintSet_iff] at hmem
    have hnorm : (1 : ℝ) ≤ ‖(0 : EuclideanSpace ℝ (Fin 2))‖ := hmem.1
    simp at hnorm
    linarith
  have hnot_opt : ¬ erratum1bOCP.IsOptimalControl 0 u_star := fun hopt ↦ by
    rw [AnnularLinearOCP.isOptimalControl_iff, AnnularLinearOCP.isFeasibleControl_iff] at hopt
    exact hnot_adm hopt.1.1
  exact ⟨hrel_opt, hnot_adm, hnot_opt⟩

end Erratum1b

/-! ### 3. Erratum 2(a)–(b): Proper-Subspace Slater Failure and CSIP Sampling Discontinuity -/

section Erratum2

/-- Two-dimensional double-integrator `AnnularLinearOCP` with proper state subspace `𝕏 = span{e₀}`,
`A = [[0, 0], [1, 0]]`, `B = [[1, 0], [0, 0]]`, `κ = ‖·‖`, `ρ₁ = 1`, `ρ₂ = 2`, `C = 0`, `c = id`,
and `cF(x) = -2 x₀`. -/
@[expose]
noncomputable def erratum2OCP : AnnularLinearOCP 2 2 1 1 where
  T := 1
  A := Matrix.of fun (i j : Fin 2) ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0
  B := Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
  v := 0
  rF := 0
  stateSubspace := Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}
  kappa := norm
  rho1 := 1
  rho2 := 2
  C := 0
  d := fun _ ↦ 1
  c := id
  cF :=
    { toFun := fun x ↦ -2 * x 0
      linear :=
        { toFun := fun x ↦ -2 * x 0
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp [smul_eq_mul]; ring }
      map_vadd' := fun _ _ ↦ by simp [mul_add] }

private lemma erratum2OCP_A_sq : erratum2OCP.A ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [erratum2OCP, pow_two, Matrix.mul_apply]

private lemma exp_smul_erratum2OCP_A (c : ℝ) :
    NormedSpace.exp (c • erratum2OCP.A) = 1 + c • erratum2OCP.A := by
  have hvanish : ∀ i : ℕ, i ∉ Finset.range 2 →
      (Nat.factorial i : ℝ)⁻¹ • (c • erratum2OCP.A) ^ i = 0 := by
    intro i hi
    have hle : 2 ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
    have hpow : (c • erratum2OCP.A) ^ i = 0 := by
      rw [smul_pow, ← Nat.add_sub_cancel' hle, pow_add erratum2OCP.A, erratum2OCP_A_sq,
        zero_mul, smul_zero]
    rw [hpow, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · intro i hi
    simpa [NormedSpace.expSeries_apply_eq] using hvanish i hi

private lemma mem_span_e0_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)} ↔ x 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨?_, fun hx1 ↦ ⟨x 0, ?_⟩⟩
  · rintro ⟨r, rfl⟩
    simp
  · ext i; fin_cases i <;> simp [hx1]

/-- Standing data assumptions `(4-a)`–`(4-c)` hold for `erratum2OCP`. -/
theorem erratum2OCP_isRegular : erratum2OCP.IsRegular := by
  refine isRegular_of_norm_id erratum2OCP (by decide) rfl rfl rfl rfl rfl ?_
  refine ⟨WithLp.toLp 2 ![0, 3 / 2], ?_⟩
  rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
  change 1 ≤ ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖ ∧
    ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖ ≤ 2 ∧
    ∀ j : Fin 1, ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ _) j ≤ 1
  rw [toLp_zero_three_halves_norm]
  exact ⟨by norm_num, by norm_num, fun _ ↦ by simp⟩

/-- Closed-form `N = 1` parametrized state trajectory of `erratum2OCP` from `x₀ = 0`:
`x(t; 0, α) = (t α₀, (t² / 2) α₀)`. -/
theorem erratum2OCP_paramStateFun_one (α : Fin 1 → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    erratum2OCP.paramStateFun 0 1 α t =
      WithLp.toLp 2 ![t * (α 0) 0, (t ^ 2 / 2) * (α 0) 0] := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  rw [WithLp.equiv_apply, WithLp.equiv_apply, AnnularLinearOCP.paramStateFun_def,
    AnnularLinearOCP.stateTrajectory_ofLp, Matrix.linearVariationOfConstants_def]
  change NormedSpace.exp ((t - 0) • erratum2OCP.A) *ᵥ 0 + ∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((t - s) • erratum2OCP.A) *ᵥ
        (erratum2OCP.B *ᵥ (paramControlFun 1 1 α s).ofLp + 0) =
    ![t * (α 0) 0, (t ^ 2 / 2) * (α 0) 0]
  simp_rw [paramControlFun_one, add_zero, Matrix.mulVec_zero, zero_add]
  let f : ℝ → Fin 2 → ℝ := fun s ↦ ![(α 0) 0, (t - s) * (α 0) 0]
  have hf_eq : ∀ s : ℝ,
      NormedSpace.exp ((t - s) • erratum2OCP.A) *ᵥ (erratum2OCP.B *ᵥ (α 0).ofLp) = f s :=
    fun s ↦ by
      rw [exp_smul_erratum2OCP_A]
      ext i
      fin_cases i <;>
        simp [f, erratum2OCP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [intervalIntegral.integral_congr (a := (0 : ℝ)) (b := t) (μ := volume) fun s _ ↦ hf_eq s]
  have hf_cont : Continuous f := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact (continuous_const.sub continuous_id).mul continuous_const
  have hf_int : IntervalIntegrable f volume 0 t := hf_cont.intervalIntegrable 0 t
  ext i
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcomm := L.intervalIntegral_comp_comm hf_int
  change L (∫ s in (0 : ℝ)..t, f s) = _
  rw [← hcomm]
  fin_cases i
  · change ∫ _ in (0 : ℝ)..t, (α 0) 0 = t * (α 0) 0
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · change ∫ s in (0 : ℝ)..t, (t - s) * (α 0) 0 = (t ^ 2 / 2) * (α 0) 0
    have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 t :=
      continuous_id.intervalIntegrable 0 t
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id, smul_eq_mul, sub_zero,
      zero_pow two_ne_zero, sub_zero]
    ring

/-- `erratum2OCP` satisfies relative Slater feasibility at `(x₀, N) = (0, 1)` via
`α₀ = (0, 3/2)` and `β₀ = 7/4`. -/
theorem erratum2OCP_hasRelativeSlater : erratum2OCP.HasRelativeSlater 0 1 := by
  rw [AnnularLinearOCP.hasRelativeSlater_def]
  let w : ParamSpace 2 1 := (fun _ ↦ WithLp.toLp 2 ![0, 3 / 2], fun _ ↦ 7 / 4)
  refine ⟨w, rfl, fun t _ ↦ ?_, fun k ↦ ?_⟩
  · rw [erratum2OCP_paramStateFun_one]
    change WithLp.toLp 2 ![t * (WithLp.toLp 2 ![(0 : ℝ), 3 / 2]) 0,
        (t ^ 2 / 2) * (WithLp.toLp 2 ![(0 : ℝ), 3 / 2]) 0] ∈
      Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}
    rw [mem_span_e0_iff]
    simp
  · change 1 < (7 / 4 : ℝ) ∧ (7 / 4 : ℝ) < 2 ∧
      (∀ j : Fin 1, ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ _) j < 1) ∧
      ‖WithLp.toLp 2 ![(0 : ℝ), 3 / 2]‖ < 7 / 4
    rw [toLp_zero_three_halves_norm]
    exact ⟨by norm_num, by norm_num, fun _ ↦ by simp, by norm_num⟩

/-- `erratum2OCP` is feasible for the original OCP from `x₀ = 0` via the strictly interior
control `u₀ ≡ (0, 3/2)`. -/
theorem erratum2OCP_feasible :
    ∃ u₀ : ℝ → EuclideanSpace ℝ (Fin 2),
      erratum2OCP.IsFeasibleControl 0 u₀ ∧
      (∀ t ∈ Icc 0 erratum2OCP.T,
        erratum2OCP.rho1 < erratum2OCP.kappa (u₀ t) ∧
        erratum2OCP.kappa (u₀ t) < erratum2OCP.rho2 ∧
        ∀ j : Fin 1, (erratum2OCP.C *ᵥ (u₀ t).ofLp) j < erratum2OCP.d j) := by
  let α : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 3 / 2]
  let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := paramControlFun erratum2OCP.T 1 α
  refine ⟨u₀, ?_, fun t _ ↦ ?_⟩
  · rw [AnnularLinearOCP.isFeasibleControl_iff, AnnularLinearOCP.isAdmissibleControl_iff]
    refine ⟨⟨isPiecewiseContinuousOn_paramControlFun zero_lt_one zero_lt_one α, fun t _ ↦ ?_⟩,
      rfl, fun t _ ↦ ?_⟩
    · rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
      change 1 ≤ ‖paramControlFun 1 1 α t‖ ∧ ‖paramControlFun 1 1 α t‖ ≤ 2 ∧
        ∀ j : Fin 1, ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ _) j ≤ 1
      rw [paramControlFun_one]
      simp only [α, toLp_zero_three_halves_norm]
      exact ⟨by norm_num, by norm_num, fun _ ↦ by simp⟩
    · have hx : erratum2OCP.stateTrajectory 0 u₀ t = erratum2OCP.paramStateFun 0 1 α t := by
        rw [AnnularLinearOCP.paramStateFun_def]
      rw [hx, erratum2OCP_paramStateFun_one]
      change WithLp.toLp 2 ![t * (α 0) 0, (t ^ 2 / 2) * (α 0) 0] ∈
        Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}
      rw [mem_span_e0_iff]
      simp [α]
  · change 1 < ‖paramControlFun 1 1 α t‖ ∧ ‖paramControlFun 1 1 α t‖ < 2 ∧
      ∀ j : Fin 1, ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ _) j < 1
    rw [paramControlFun_one]
    simp only [α, toLp_zero_three_halves_norm]
    exact ⟨by norm_num, by norm_num, fun _ ↦ by simp⟩

/-- Ambient strict Slater feasibility fails on `erratum2OCP` for every horizon `N` and every
initial state `x0`, because `𝕏` is a proper subspace and therefore has empty interior. -/
theorem erratum2OCP_not_hasStrictSlater :
    ∀ N x0, ¬ erratum2OCP.HasStrictSlater x0 N := by
  intro N x0 hstrict
  have htop := AnnularLinearOCP.stateSubspace_eq_top_of_hasStrictSlater hstrict
  have hmem : EuclideanSpace.single 1 (1 : ℝ) ∈ erratum2OCP.stateSubspace :=
    htop ▸ Submodule.mem_top
  change EuclideanSpace.single 1 (1 : ℝ) ∈
    Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)} at hmem
  have hcoord := mem_span_e0_iff.mp hmem
  simp at hcoord

private lemma erratum2OCP_paramObjective_one (w : ParamSpace 2 1) :
    erratum2OCP.paramObjective 0 1 w = -2 * (w.1 0) 0 + w.2 0 := by
  rw [AnnularLinearOCP.paramObjective_def, erratum2OCP_paramStateFun_one]
  change -2 * (WithLp.toLp 2 ![erratum2OCP.T * (w.1 0) 0,
      (erratum2OCP.T ^ 2 / 2) * (w.1 0) 0]) 0 +
      (erratum2OCP.T / (1 : ℕ)) * ∑ k : Fin 1, id (w.2 k) =
    -2 * (w.1 0) 0 + w.2 0
  simp [erratum2OCP]

private lemma erratum2OCP_sampledCsipFeasSet_iff (Tseq : Fin 3 → ℝ) (w : ParamSpace 2 1) :
    w ∈ erratum2OCP.sampledCsipFeasSet 0 1 Tseq ↔
      w.2 0 ∈ Icc 1 2 ∧ ‖w.1 0‖ ≤ w.2 0 ∧
        ∀ i : Fin 3, (Tseq i ^ 2 / 2) * (w.1 0) 0 = 0 := by
  rw [AnnularLinearOCP.mem_sampledCsipFeasSet_iff, AnnularLinearOCP.mem_paramFeasSet_iff,
    Fin.forall_fin_one]
  refine ⟨fun ⟨hw1, _, hw3⟩ ↦ ⟨hw1.1, hw1.2.2, fun i ↦ ?_⟩, fun ⟨hIcc, hnorm, hT⟩ ↦ ?_⟩
  · have hmem := hw3 i
    rw [erratum2OCP_paramStateFun_one] at hmem
    change WithLp.toLp 2 ![Tseq i * (w.1 0) 0, (Tseq i ^ 2 / 2) * (w.1 0) 0] ∈
      Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)} at hmem
    simpa using mem_span_e0_iff.mp hmem
  · refine ⟨⟨hIcc, fun j ↦ by simp [erratum2OCP], hnorm⟩, rfl, fun i ↦ ?_⟩
    rw [erratum2OCP_paramStateFun_one]
    change WithLp.toLp 2 ![Tseq i * (w.1 0) 0, (Tseq i ^ 2 / 2) * (w.1 0) 0] ∈
      Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}
    rw [mem_span_e0_iff]
    simpa using hT i

private lemma erratum2OCP_paramObjective_ge_neg_two {w : ParamSpace 2 1}
    (hw : w ∈ erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ 0)) :
    -2 ≤ erratum2OCP.paramObjective 0 1 w := by
  rw [erratum2OCP_sampledCsipFeasSet_iff] at hw
  rw [erratum2OCP_paramObjective_one]
  have hcoord : (w.1 0) 0 ≤ ‖w.1 0‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (w.1 0) 0))
  linarith [hw.1.2, hw.2.1]

private noncomputable def erratum2W0 : ParamSpace 2 1 :=
  (fun _ ↦ WithLp.toLp 2 ![2, 0], fun _ ↦ 2)

private noncomputable def erratum2W1 : ParamSpace 2 1 :=
  (fun _ ↦ WithLp.toLp 2 ![0, 1], fun _ ↦ 1)

private lemma erratum2W0_norm : ‖erratum2W0.1 0‖ = 2 := by
  have heq : erratum2W0.1 0 = EuclideanSpace.single 0 (2 : ℝ) := by
    ext i; fin_cases i <;> simp [erratum2W0]
  rw [heq, norm_single_eq_abs, abs_of_pos (by norm_num)]

private lemma erratum2W1_norm : ‖erratum2W1.1 0‖ = 1 := by
  have heq : erratum2W1.1 0 = EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [erratum2W1]
  rw [heq, norm_single_eq_abs, abs_of_pos zero_lt_one]

private lemma erratum2W0_mem_zero :
    erratum2W0 ∈ erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ 0) := by
  rw [erratum2OCP_sampledCsipFeasSet_iff]
  refine ⟨⟨by simp [erratum2W0], by simp [erratum2W0]⟩, ?_, fun _ ↦ by simp⟩
  rw [erratum2W0_norm]
  simp [erratum2W0]

private lemma erratum2W1_mem (Tseq : Fin 3 → ℝ) :
    erratum2W1 ∈ erratum2OCP.sampledCsipFeasSet 0 1 Tseq := by
  rw [erratum2OCP_sampledCsipFeasSet_iff]
  refine ⟨⟨by simp [erratum2W1], by simp [erratum2W1]⟩, ?_, fun _ ↦ ?_⟩
  · rw [erratum2W1_norm]
    simp [erratum2W1]
  · simp [erratum2W1]

private lemma erratum2OCP_paramObjective_ge_one_of_pos {δ : ℝ} (hδ : 0 < δ)
    {w : ParamSpace 2 1} (hw : w ∈ erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ δ)) :
    1 ≤ erratum2OCP.paramObjective 0 1 w := by
  rw [erratum2OCP_sampledCsipFeasSet_iff] at hw
  have hmul := hw.2.2 0
  have hsq : δ ^ 2 / 2 ≠ 0 := by positivity
  have hα0 : (w.1 0) 0 = 0 := (mul_eq_zero.mp hmul).resolve_left hsq
  rw [erratum2OCP_paramObjective_one, hα0]
  linarith [hw.1.1]

/-- At the collapsed sample tuple `Tseq = (0, 0, 0)`, the sampled value `𝒢(0; 0)` equals `-2`. -/
theorem erratum2OCP_sampledValueFn_zero :
    erratum2OCP.sampledValueFn 0 1 (fun _ ↦ 0) = -2 := by
  rw [AnnularLinearOCP.sampledValueFn_def]
  have hw0_val : erratum2OCP.paramObjective 0 1 erratum2W0 = -2 := by
    rw [erratum2OCP_paramObjective_one]
    simp [erratum2W0]
    norm_num
  have hbdd : BddBelow (erratum2OCP.paramObjective 0 1 ''
      erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ 0)) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact erratum2OCP_paramObjective_ge_neg_two hw
  have hne : (erratum2OCP.paramObjective 0 1 ''
      erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ 0)).Nonempty :=
    ⟨-2, erratum2W0, erratum2W0_mem_zero, hw0_val⟩
  refine le_antisymm ?_ (le_csInf hne ?_)
  · exact csInf_le hbdd ⟨erratum2W0, erratum2W0_mem_zero, hw0_val⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact erratum2OCP_paramObjective_ge_neg_two hw

/-- For every positive sample tuple `Tseq = (δ, δ, δ)` (`δ ∈ (0, 1]`), the sampled value
`𝒢(Tseq; 0)` jumps to `1`. -/
theorem erratum2OCP_sampledValueFn_pos :
    ∀ δ ∈ Ioc (0 : ℝ) 1, erratum2OCP.sampledValueFn 0 1 (fun _ ↦ δ) = 1 := by
  intro δ hδ
  rw [AnnularLinearOCP.sampledValueFn_def]
  have hw1_val : erratum2OCP.paramObjective 0 1 erratum2W1 = 1 := by
    rw [erratum2OCP_paramObjective_one]
    simp [erratum2W1]
  have hw1_mem : erratum2W1 ∈ erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ δ) :=
    erratum2W1_mem (fun _ ↦ δ)
  have hbdd : BddBelow (erratum2OCP.paramObjective 0 1 ''
      erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ δ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact erratum2OCP_paramObjective_ge_one_of_pos hδ.1 hw
  have hne : (erratum2OCP.paramObjective 0 1 ''
      erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ δ)).Nonempty :=
    ⟨1, erratum2W1, hw1_mem, hw1_val⟩
  refine le_antisymm ?_ (le_csInf hne ?_)
  · exact csInf_le hbdd ⟨erratum2W1, hw1_mem, hw1_val⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact erratum2OCP_paramObjective_ge_one_of_pos hδ.1 hw

/-- Under relative Slater feasibility alone, `erratum2OCP.sampledValueFn 0 1` is discontinuous on
`[0, 1]³`. -/
theorem erratum2OCP_not_continuousOn_sampledValueFn :
    ¬ ContinuousOn (erratum2OCP.sampledValueFn 0 1)
      (Set.pi univ (fun _ : Fin 3 ↦ Icc 0 1)) :=
  not_continuousOn_pi_Icc_of_jump_at_zero (by norm_num) erratum2OCP_sampledValueFn_zero.le
    fun δ hδ ↦ (erratum2OCP_sampledValueFn_pos δ hδ).ge

/-- Under Tikhonov regularization with `η = canonicalRegularizer 2 1` and `ε = 1/16`, the
regularized sampled value function still exhibits a strict jump from `≤ -23/16` at `0` to `≥ 1`
at every `(δ, δ, δ)` with `δ ∈ (0, 1]`. -/
theorem erratum2OCP_regSampledValueFn_jump :
    erratum2OCP.regSampledValueFn 0 1 (canonicalRegularizer 2 1) (1 / 16) (fun _ ↦ 0) ≤
        -23 / 16 ∧
      ∀ δ ∈ Ioc (0 : ℝ) 1,
        1 ≤ erratum2OCP.regSampledValueFn 0 1 (canonicalRegularizer 2 1) (1 / 16)
          (fun _ ↦ δ) := by
  let η := canonicalRegularizer 2 1
  refine ⟨?_, fun δ hδ ↦ ?_⟩
  · rw [AnnularLinearOCP.regSampledValueFn_def]
    have hbdd : BddBelow (erratum2OCP.regParamObjective 0 1 η (1 / 16) ''
        erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ 0)) := by
      refine ⟨-2, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      rw [AnnularLinearOCP.regParamObjective_def]
      have h1 := erratum2OCP_paramObjective_ge_neg_two hw
      have h2 := canonicalRegularizer_pos 2 1 w
      linarith
    have hval : erratum2OCP.regParamObjective 0 1 η (1 / 16) erratum2W0 = -23 / 16 := by
      rw [AnnularLinearOCP.regParamObjective_def, erratum2OCP_paramObjective_one]
      have hη : η erratum2W0 = 9 := by
        dsimp [η]
        rw [canonicalRegularizer_def, Fin.sum_univ_one, Fin.sum_univ_one, erratum2W0_norm]
        simp [erratum2W0]
        norm_num
      rw [hη]
      simp [erratum2W0]
      norm_num
    exact csInf_le hbdd ⟨erratum2W0, erratum2W0_mem_zero, hval⟩
  · rw [AnnularLinearOCP.regSampledValueFn_def]
    have hne : (erratum2OCP.regParamObjective 0 1 η (1 / 16) ''
        erratum2OCP.sampledCsipFeasSet 0 1 (fun _ ↦ δ)).Nonempty :=
      ⟨_, erratum2W1, erratum2W1_mem (fun _ ↦ δ), rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [AnnularLinearOCP.regParamObjective_def]
    have h1 := erratum2OCP_paramObjective_ge_one_of_pos hδ.1 hw
    have h2 := canonicalRegularizer_pos 2 1 w
    linarith

/-- Under relative Slater feasibility alone,
`erratum2OCP.regSampledValueFn 0 1 (canonicalRegularizer 2 1) (1 / 16)` is discontinuous on
`[0, 1]³`. -/
theorem erratum2OCP_not_continuousOn_regSampledValueFn :
    ¬ ContinuousOn (erratum2OCP.regSampledValueFn 0 1 (canonicalRegularizer 2 1) (1 / 16))
      (Set.pi univ (fun _ : Fin 3 ↦ Icc 0 1)) :=
  not_continuousOn_pi_Icc_of_jump_at_zero (by norm_num) erratum2OCP_regSampledValueFn_jump.1
    erratum2OCP_regSampledValueFn_jump.2

end Erratum2

/-! ### 4. Erratum 3: Assumption 1 (`HasFriendSubspace`) on the Landing Subspace (`Numerics.tex:29`)
-/

section Erratum3

/-- Any `AnnularLinearOCP 6 3 dr m` with planetary landing matrices `(landingA, landingB)` and
planar descent subspace `landingSubspace` (`r₁ = r₂`) fails Assumption 1 (`HasFriendSubspace`),
regardless of `P.C`, `P.rF`, `P.c`, or `P.cF`. -/
theorem not_hasFriendSubspace_of_landingSubspace {dr m : ℕ}
    (P : AnnularLinearOCP 6 3 dr m) (hA : P.A = landingA) (hB : P.B = landingB)
    (hsub : P.stateSubspace = landingSubspace) :
    ¬ P.HasFriendSubspace := by
  classical
  rw [AnnularLinearOCP.hasFriendSubspace_iff]
  rintro ⟨F, G, hFG⟩
  let A' := P.A + P.B * F
  let B' := P.B * G
  let C' := P.C * F
  let D' := P.C * G
  let S := Matrix.stronglyControllableSubspace A' B' C' D'
  have hS_iff : ∀ x : Fin 6 → ℝ, x ∈ S ↔ x 0 = x 1 := fun x ↦ by
    have hmem : WithLp.toLp 2 x ∈
        Matrix.stronglyControllableSubspaceEuclidean A' B' C' D' ↔
        WithLp.toLp 2 x ∈ landingSubspace := by rw [hFG, hsub]
    simpa [Matrix.mem_stronglyControllableSubspaceEuclidean_iff, mem_landingSubspace_iff] using
      hmem
  have hfix : Matrix.stronglyReachableStepOp A' B' C' D' S = S :=
    Matrix.stronglyReachableStepOp_stronglyControllableSubspace A' B' C' D'
  have hC_zero : P.C = 0 := by
    ext i j
    let w : Fin 6 → ℝ := fun r ↦ if r.1 = j.1 + 3 then 1 else 0
    have hwS : w ∈ S := (hS_iff w).mpr (by simp [w])
    rw [← hfix, Matrix.mem_stronglyReachableStepOp_iff] at hwS
    rcases hwS with ⟨x, -, u, hCD, hAB⟩
    let v : Fin 3 → ℝ := F *ᵥ x + G *ᵥ u
    have hv_eq : ∀ k : Fin 3, v k = if k = j then 1 else 0 := fun k ↦ by
      have hA_row : (landingA *ᵥ x) ⟨k.1 + 3, by omega⟩ = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : ¬ (k.1 + 3 + 3 = r.1) := by omega
        simp [landingA_apply, hne]
      have hB_row : (landingB *ᵥ v) ⟨k.1 + 3, by omega⟩ = v k := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
        · simp
        · intro r _ hr; have hne : k.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm); simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hAB' : landingA *ᵥ x + landingB *ᵥ v = w := by
        simpa [A', B', v, hA, hB, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          add_assoc] using hAB
      have hrow' := congrFun hAB' ⟨k.1 + 3, by omega⟩
      simp only [Pi.add_apply, hA_row, zero_add, hB_row] at hrow'
      rw [hrow']
      simp only [w, Fin.ext_iff]
      split_ifs with h1 h2 h2 <;> simp_all
    have hCv : P.C *ᵥ v = 0 := by
      simpa [C', D', v, Matrix.mulVec_add, Matrix.mulVec_mulVec] using hCD
    have hCi := congrFun hCv i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] at hCi
    · simpa [hv_eq j] using hCi
    · intro r _ hr; simp [hv_eq r, hr]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  let x₀ : Fin 6 → ℝ := fun r ↦ if r = 3 then 1 else 0
  have hx₀S : x₀ ∈ S := (hS_iff x₀).mpr (by simp [x₀])
  have hy₀S : A' *ᵥ x₀ + B' *ᵥ 0 ∈ S := by
    rw [← hfix, Matrix.mem_stronglyReachableStepOp_iff]
    exact ⟨x₀, hx₀S, 0, by simp [C', D', hC_zero], rfl⟩
  have hy₀_eq := (hS_iff _).mp hy₀S
  have hy₀_simp : A' *ᵥ x₀ + B' *ᵥ 0 = landingA *ᵥ x₀ + landingB *ᵥ (F *ᵥ x₀) := by
    simp [A', B', hA, hB, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  rw [hy₀_simp] at hy₀_eq
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, landingA_apply, landingB_apply,
    Fin.sum_univ_six, Fin.sum_univ_three, x₀] at hy₀_eq
  norm_num at hy₀_eq

/-- Case I energy-optimal planetary landing fails Assumption 1 (`HasFriendSubspace`) on the 5D
subspace `landingSubspace` (`Numerics.tex:28–29`). -/
theorem landingEnergyCaseI_not_hasFriendSubspace : ¬ landingEnergyCaseI.HasFriendSubspace :=
  not_hasFriendSubspace_of_landingSubspace landingEnergyCaseI rfl rfl rfl

/-- Fuel-optimal planetary landing fails Assumption 1 (`HasFriendSubspace`) on the 5D subspace
`landingSubspace` (`Numerics.tex:28–29`). -/
theorem landingFuel_not_hasFriendSubspace : ¬ landingFuel.HasFriendSubspace :=
  not_hasFriendSubspace_of_landingSubspace landingFuel rfl rfl rfl

/-- Case II energy-optimal planetary landing fails Assumption 1 (`HasFriendSubspace`) on the 5D
subspace `landingSubspace` (`Numerics.tex:28–29`). -/
theorem landingEnergyCaseII_not_hasFriendSubspace : ¬ landingEnergyCaseII.HasFriendSubspace :=
  not_hasFriendSubspace_of_landingSubspace landingEnergyCaseII rfl rfl rfl

/-- Velocity-augmented 45-degree glide-slope subspace `{x ∈ ℝ⁶ | x₀ = x₁ ∧ x₃ = x₄}`
(`r₁ = r₂` and `v₁ = v₂`), restoring conditioned invariance and `HasFriendSubspace`. -/
@[expose]
def landingInvariantSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 6)) where
  carrier := { x : EuclideanSpace ℝ (Fin 6) | x 0 = x 1 ∧ x 3 = x 4 }
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {x y} hx hy := by
    change (x + y) 0 = (x + y) 1 ∧ (x + y) 3 = (x + y) 4
    simp only [PiLp.add_apply]
    exact ⟨congrArg₂ (· + ·) hx.1 hy.1, congrArg₂ (· + ·) hx.2 hy.2⟩
  smul_mem' c {x} hx := by
    change (c • x) 0 = (c • x) 1 ∧ (c • x) 3 = (c • x) 4
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨congrArg (c * ·) hx.1, congrArg (c * ·) hx.2⟩

theorem landingInvariantSubspace_def :
    (landingInvariantSubspace : Set (EuclideanSpace ℝ (Fin 6))) =
      { x | x 0 = x 1 ∧ x 3 = x 4 } := rfl

@[simp, grind =]
theorem mem_landingInvariantSubspace_iff {x : EuclideanSpace ℝ (Fin 6)} :
    x ∈ landingInvariantSubspace ↔ x 0 = x 1 ∧ x 3 = x 4 := Iff.rfl

/-- Replacing `landingSubspace` with the 4D velocity-augmented subspace
`landingInvariantSubspace` restores Assumption 1 (`HasFriendSubspace`) when `P.C = 0`. -/
theorem hasFriendSubspace_of_landingInvariantSubspace {dr m : ℕ}
    (P : AnnularLinearOCP 6 3 dr m) (hA : P.A = landingA) (hB : P.B = landingB)
    (hC : P.C = 0) (hsub : P.stateSubspace = landingInvariantSubspace) :
    P.HasFriendSubspace := by
  rw [AnnularLinearOCP.hasFriendSubspace_iff]
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    if j = 0 then (if i = 2 then 0 else 1) else if i = 2 ∧ j = 2 then 1 else 0
  refine ⟨0, G, ?_⟩
  have hreach_eq : ∀ x : Fin 6 → ℝ,
      x ∈ Matrix.reachableSubmodule landingA (landingB * G) ↔ x 0 = x 1 ∧ x 3 = x 4 := by
    let T : Submodule ℝ (Fin 6 → ℝ) :=
      { carrier := { x | x 0 = x 1 ∧ x 3 = x 4 }
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' {x y} hx hy := by
          change x 0 + y 0 = x 1 + y 1 ∧ x 3 + y 3 = x 4 + y 4
          exact ⟨congrArg₂ (· + ·) hx.1 hy.1, congrArg₂ (· + ·) hx.2 hy.2⟩
        smul_mem' c {x} hx := by
          change c * x 0 = c * x 1 ∧ c * x 3 = c * x 4
          exact ⟨congrArg (c * ·) hx.1, congrArg (c * ·) hx.2⟩ }
    have hle : Matrix.reachableSubmodule landingA (landingB * G) ≤ T := by
      rw [Matrix.reachableSubmodule_def]
      refine iSup_le fun k ↦ ?_
      rintro y ⟨u, rfl⟩
      rcases k with _ | _ | k
      · simp [T, G, landingB_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
      · simp [T, G, landingA_apply, landingB_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three]
      · rw [show k + 1 + 1 = k + 2 by omega, pow_add, landingA_sq_eq_zero]
        simp [T]
    refine fun x ↦ ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
    have hdecomp : x = (landingA ^ 1 * (landingB * G)) *ᵥ ![x 0, 0, x 2] +
        (landingA ^ 0 * (landingB * G)) *ᵥ ![x 3, 0, x 5] := by
      ext i; fin_cases i <;>
        simp [G, landingA_apply, landingB_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, hx.1, hx.2]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Matrix.pow_mul_mulVec_mem_reachableSubmodule landingA (landingB * G) 1 _)
      (Matrix.pow_mul_mulVec_mem_reachableSubmodule landingA (landingB * G) 0 _)
  rw [hsub]
  ext x
  rw [Matrix.mem_stronglyControllableSubspaceEuclidean_iff]
  simp only [hA, hB, hC, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    Matrix.stronglyControllableSubspace_zero_output, hreach_eq]
  rfl

/-- Every piecewise-continuous landing trajectory remaining in `landingSubspace` on `[0, P.T]`
automatically remains in `landingInvariantSubspace` (`v₁ = v₂` as well as `r₁ = r₂`). -/
theorem stateTrajectory_mem_landingInvariantSubspace_of_mem_landingSubspace
    {dr m : ℕ} {P : AnnularLinearOCP 6 3 dr m} (hT : 0 < P.T)
    (hA : P.A = landingA) (hB : P.B = landingB)
    (hv : P.v ∈ landingSubspace) {x0 : EuclideanSpace ℝ (Fin 6)}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : IsPiecewiseContinuousOn u 0 P.T)
    (hx : ∀ t ∈ Icc 0 P.T, P.stateTrajectory x0 u t ∈ landingSubspace) :
    ∀ t ∈ Icc 0 P.T, P.stateTrajectory x0 u t ∈ landingInvariantSubspace := by
  intro t ht
  refine ⟨mem_landingSubspace_iff.mp (hx t ht), ?_⟩
  have hdiff_zero : ∀ s ∈ Ioo 0 P.T, ContinuousAt u s →
      (P.stateTrajectory x0 u s).ofLp 3 = (P.stateTrajectory x0 u s).ofLp 4 := by
    intro s hs hu_cont
    have hderiv := P.hasDerivAt_stateTrajectory_of_continuousAt x0 hT.le hu hs hu_cont
    let toFn : EuclideanSpace ℝ (Fin 6) →L[ℝ] (Fin 6 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    let p0 : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
    let p1 : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
    let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := (p0 - p1).comp toFn
    have hL_deriv := L.hasFDerivAt.comp_hasDerivAt s hderiv
    have hev : (fun r ↦ L (P.stateTrajectory x0 u r)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact sub_eq_zero.mpr (mem_landingSubspace_iff.mp (hx r (Ioo_subset_Icc_self hr)))
    have hzero := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    have heq := hL_deriv.unique hzero
    have hv01 : P.v.ofLp 0 = P.v.ofLp 1 := mem_landingSubspace_iff.mp hv
    have hL_eval :
        L (WithLp.toLp 2 (P.A *ᵥ (P.stateTrajectory x0 u s).ofLp +
          P.B *ᵥ (u s).ofLp + P.v.ofLp)) =
          (P.stateTrajectory x0 u s).ofLp 3 - (P.stateTrajectory x0 u s).ofLp 4 := by
      change (P.A *ᵥ (P.stateTrajectory x0 u s).ofLp + P.B *ᵥ (u s).ofLp + P.v.ofLp) 0 -
          (P.A *ᵥ (P.stateTrajectory x0 u s).ofLp + P.B *ᵥ (u s).ofLp + P.v.ofLp) 1 =
        (P.stateTrajectory x0 u s).ofLp 3 - (P.stateTrajectory x0 u s).ofLp 4
      rw [hA, hB]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, landingA_apply, landingB_apply,
        Fin.sum_univ_six, Fin.sum_univ_three]
      norm_num [hv01]
    rw [hL_eval] at heq
    exact sub_eq_zero.mp heq
  have ⟨_, F, hu_on⟩ := hu
  have ho : IsOpen (Ioo 0 P.T \ (F : Set ℝ)) := isOpen_Ioo.sdiff F.finite_toSet.isClosed
  have hdense : ∀ n : ℕ, ∃ s ∈ Ioo 0 P.T \ (F : Set ℝ), |s - t| < 1 / ((n : ℝ) + 1) := by
    intro n
    let a := max 0 (t - 1 / ((n : ℝ) + 1))
    let b := min P.T (t + 1 / ((n : ℝ) + 1))
    have hab : a < b := by
      dsimp only [a, b]
      simp only [lt_min_iff, max_lt_iff]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨⟨hT, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    obtain ⟨s, hs⟩ := ((Ioo_infinite hab).sdiff F.finite_toSet).nonempty
    refine ⟨s, ⟨⟨(le_max_left _ _).trans_lt hs.1.1, hs.1.2.trans_le (min_le_left _ _)⟩, hs.2⟩,
      abs_lt.mpr ⟨by linarith [le_max_right (0 : ℝ) (t - 1 / ((n : ℝ) + 1)), hs.1.1],
        by linarith [min_le_right P.T (t + 1 / ((n : ℝ) + 1)), hs.1.2]⟩⟩
  choose s hs_mem hs_dist using hdense
  have hs_tend : Tendsto s atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hN' : 1 / ((n : ℝ) + 1) < ε := by
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      rw [div_lt_iff₀ (by positivity)]
      have hN1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact (hs_dist n).trans hN'
  have hs_cont : ∀ n, ContinuousAt u (s n) := fun n ↦
    (hu_on.mono (Set.sdiff_subset_sdiff_left Ioo_subset_Icc_self)).continuousAt
      (ho.mem_nhds (hs_mem n))
  have hs_eq : ∀ n,
      (P.stateTrajectory x0 u (s n)).ofLp 3 - (P.stateTrajectory x0 u (s n)).ofLp 4 = 0 := fun n ↦
    sub_eq_zero.mpr (hdiff_zero (s n) (hs_mem n).1 (hs_cont n))
  have hcont_diff : ContinuousOn
      (fun r ↦ (P.stateTrajectory x0 u r).ofLp 3 - (P.stateTrajectory x0 u r).ofLp 4)
      (Icc 0 P.T) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) 3).sub
      (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) 4)).comp_continuousOn
        (P.continuousOn_stateTrajectory x0 hT.le hu)
  have h_tend_diff : Tendsto
      (fun n ↦ (P.stateTrajectory x0 u (s n)).ofLp 3 - (P.stateTrajectory x0 u (s n)).ofLp 4)
      atTop (𝓝 ((P.stateTrajectory x0 u t).ofLp 3 - (P.stateTrajectory x0 u t).ofLp 4)) :=
    (hcont_diff t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hs_tend, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hs_mem n).1⟩)
  have h_tend_zero : Tendsto
      (fun n ↦ (P.stateTrajectory x0 u (s n)).ofLp 3 - (P.stateTrajectory x0 u (s n)).ofLp 4)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ (hs_eq n).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique h_tend_diff h_tend_zero)

private lemma locallyLipschitzOn_sq_errata :
    LocallyLipschitzOn (Set.Ici 0) (fun x : ℝ ↦ x ^ 2) := by
  intro x _
  refine ⟨⟨2 * (|x| + 1), by positivity⟩, Metric.ball x 1,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x one_pos),
    lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy hz
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
  have h1 : |y| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub y x]
  have h2 : |z| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub z x]
  have hsum : |y + z| ≤ 2 * (|x| + 1) := (abs_add_le y z).trans (by linarith)
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

private noncomputable def landingInvWitnessOCP : AnnularLinearOCP 6 3 6 1 where
  T := 1
  A := landingA
  B := landingB
  v := 0
  rF := landingRF
  stateSubspace := landingInvariantSubspace
  kappa := norm
  rho1 := 1
  rho2 := 2
  C := 0
  d := fun _ ↦ 1
  c := fun s ↦ s ^ 2
  cF := 0

private lemma landingInvWitnessOCP_isRegular : landingInvWitnessOCP.IsRegular := by
  rw [AnnularLinearOCP.isRegular_iff]
  refine ⟨by norm_num, zero_lt_one, fun M ↦ ⟨M, fun _ hx ↦ hx⟩,
    ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    convexOn_norm convex_univ, norm_nonneg, fun _ ↦ norm_pos_iff.mpr, ⟨one_pos, one_lt_two⟩, ?_,
    convexOn_pow 2, fun _ _ ↦ sq_nonneg _, fun _ hs ↦ sq_pos_of_pos hs,
    locallyLipschitzOn_sq_errata⟩
  · change |‖x‖ - ‖y‖| ≤ (1 : ℝ) * dist x y
    rw [one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  · let u0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    have hnorm : ‖u0‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [u0, Fin.sum_univ_three]
    refine ⟨u0, ?_⟩
    rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
    simp [landingInvWitnessOCP, hnorm]

/-- Instantiates the unified derived-PMP lossless recovery theorem
`lossless_convexification_of_friend_isRelaxedOptimal` on the repaired 4D planetary-landing
invariant subspace `landingInvariantSubspace` with nontrivial terminal constraint
`rF = landingRF` (`cF = 0`) and nonlinear running cost `c(s) = s²`. -/
theorem landingInvariant_lossless_witness :
    ∃ (P : AnnularLinearOCP 6 3 6 1) (G : Matrix (Fin 3) (Fin 3) ℝ)
      (x0 : EuclideanSpace ℝ (Fin 6))
      (u_star : ℝ → EuclideanSpace ℝ (Fin 3)) (s_star : ℝ → ℝ) (p₀ : ℝ) (η : Fin 6 → ℝ),
      P.IsRegular ∧ P.stateSubspace = landingInvariantSubspace ∧ P.rF = landingRF ∧ P.cF = 0 ∧
      P.HasFriendSubspace ∧
      Submodule.map (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toLinearMap
        (Matrix.reachableSubmodule P.A (P.B * G)) ≤ P.stateSubspace ∧
      P.IsRelaxedOptimal x0 u_star s_star ∧ 0 ≤ p₀ ∧ η ≠ 0 ∧
      ({t ∈ Icc 0 P.T | (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η) = 0}).Finite ∧
      (∀ t ∈ Icc 0 P.T, P.kappa (u_star t) = s_star t) ∧
      P.IsOptimalControl x0 u_star := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    if j = 0 then (if i = 2 then 0 else 1) else if i = 2 ∧ j = 2 then 1 else 0
  have hfriend_sub : landingInvWitnessOCP.HasFriendSubspace :=
    hasFriendSubspace_of_landingInvariantSubspace landingInvWitnessOCP rfl rfl rfl rfl
  have hsub : Submodule.map (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule landingInvWitnessOCP.A (landingInvWitnessOCP.B * G)) ≤
      landingInvWitnessOCP.stateSubspace := by
    rintro _ ⟨z, hz, rfl⟩
    change z 0 = z 1 ∧ z 3 = z 4
    let T : Submodule ℝ (Fin 6 → ℝ) :=
      { carrier := { x | x 0 = x 1 ∧ x 3 = x 4 }
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' {x y} hx hy := ⟨congrArg₂ (· + ·) hx.1 hy.1, congrArg₂ (· + ·) hx.2 hy.2⟩
        smul_mem' c {x} hx := ⟨congrArg (c * ·) hx.1, congrArg (c * ·) hx.2⟩ }
    have hle : Matrix.reachableSubmodule landingA (landingB * G) ≤ T := by
      rw [Matrix.reachableSubmodule_def]
      refine iSup_le fun k ↦ ?_
      rintro y ⟨v, rfl⟩
      rcases k with _ | _ | k
      · simp [T, G, landingB_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [T, G, landingA_apply, landingB_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three]
      · rw [show k + 1 + 1 = k + 2 by omega, pow_add, landingA_sq_eq_zero]
        simp [T]
    exact hle hz
  let x0 : EuclideanSpace ℝ (Fin 6) := landingState ![0, 0, -3 / 4] ![0, 0, 3 / 2]
  let u_star : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![0, 0, -3 / 2]
  let s_star : ℝ → ℝ := fun _ ↦ 3 / 2
  have hcont_B : Continuous (fun v : Fin 3 → ℝ ↦ landingB *ᵥ v) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have huB_int : ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3)}, IsPiecewiseContinuousOn u 0 1 →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      IntervalIntegrable (fun s ↦ landingB *ᵥ (u s).ofLp) volume 0 t := by
    intro u hu t ht0 ht1
    have hu_sub : IsPiecewiseContinuousOn u 0 t :=
      ⟨hu.1.subset (Set.image_mono (Icc_subset_Icc_right ht1)),
        let ⟨F, hF⟩ := hu.2
        ⟨F, hF.mono (Set.sdiff_subset_sdiff_left (Icc_subset_Icc_right ht1))⟩⟩
    exact (hu_sub.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
      (hcont_B.comp (PiLp.continuous_ofLp 2 _)).continuousOn).intervalIntegrable ht0
  have hf0 : ∀ (u : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      (landingB *ᵥ (u s).ofLp) 0 = 0 ∧ (landingB *ᵥ (u s).ofLp) 1 = 0 ∧
      (landingB *ᵥ (u s).ofLp) 2 = 0 := fun u s ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mulVec, dotProduct]
  have hB_vel : ∀ (v : Fin 3 → ℝ) (j : Fin 3), (landingB *ᵥ v) ⟨j.1 + 3, by omega⟩ = v j := by
    intro v j; fin_cases j <;> simp [landingB_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have htraj_star : ∀ t ∈ Icc (0 : ℝ) 1,
      landingInvWitnessOCP.stateTrajectory x0 u_star t ∈ landingInvariantSubspace := by
    intro t ht
    have hpc : IsPiecewiseContinuousOn u_star 0 1 := isPiecewiseContinuousOn_const _ 0 1
    have hfor := huB_int hpc ht.1 ht.2
    have hpos : ∀ j : Fin 3,
        (landingInvWitnessOCP.stateTrajectory x0 u_star t).ofLp ⟨j.1, by omega⟩ =
          x0.ofLp ⟨j.1, by omega⟩ + t * x0.ofLp ⟨j.1 + 3, by omega⟩ +
            ∫ s in (0 : ℝ)..t, (t - s) * (u_star s).ofLp j := fun j ↦ by
      rw [AnnularLinearOCP.stateTrajectory_ofLp]
      simp only [landingInvWitnessOCP, WithLp.ofLp_zero, add_zero]
      rw [linearVariationOfConstants_landingA_pos _ (hf0 u_star) hfor j]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hB_vel]
    have hvel : ∀ j : Fin 3,
        (landingInvWitnessOCP.stateTrajectory x0 u_star t).ofLp ⟨j.1 + 3, by omega⟩ =
          x0.ofLp ⟨j.1 + 3, by omega⟩ + ∫ s in (0 : ℝ)..t, (u_star s).ofLp j := fun j ↦ by
      rw [AnnularLinearOCP.stateTrajectory_ofLp]
      simp only [landingInvWitnessOCP, WithLp.ofLp_zero, add_zero]
      rw [linearVariationOfConstants_landingA_vel _ hfor j]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hB_vel]
    have hp0 : (landingInvWitnessOCP.stateTrajectory x0 u_star t).ofLp 0 = 0 := by
      simpa [x0, u_star] using hpos 0
    have hp1 : (landingInvWitnessOCP.stateTrajectory x0 u_star t).ofLp 1 = 0 := by
      simpa [x0, u_star] using hpos 1
    have hv0 : (landingInvWitnessOCP.stateTrajectory x0 u_star t).ofLp 3 = 0 := by
      simpa [x0, u_star] using hvel 0
    have hv1 : (landingInvWitnessOCP.stateTrajectory x0 u_star t).ofLp 4 = 0 := by
      simpa [x0, u_star] using hvel 1
    exact ⟨hp0.trans hp1.symm, hv0.trans hv1.symm⟩
  have htraj_end : landingInvWitnessOCP.stateTrajectory x0 u_star 1 = 0 := by
    have hpc : IsPiecewiseContinuousOn u_star 0 1 := isPiecewiseContinuousOn_const _ 0 1
    have hfor := huB_int hpc zero_le_one le_rfl
    have hpos : ∀ j : Fin 3,
        (landingInvWitnessOCP.stateTrajectory x0 u_star 1).ofLp ⟨j.1, by omega⟩ =
          x0.ofLp ⟨j.1, by omega⟩ + 1 * x0.ofLp ⟨j.1 + 3, by omega⟩ +
            ∫ s in (0 : ℝ)..1, (1 - s) * (u_star s).ofLp j := fun j ↦ by
      rw [AnnularLinearOCP.stateTrajectory_ofLp]
      simp only [landingInvWitnessOCP, WithLp.ofLp_zero, add_zero]
      rw [linearVariationOfConstants_landingA_pos _ (hf0 u_star) hfor j]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hB_vel]
    have hvel : ∀ j : Fin 3,
        (landingInvWitnessOCP.stateTrajectory x0 u_star 1).ofLp ⟨j.1 + 3, by omega⟩ =
          x0.ofLp ⟨j.1 + 3, by omega⟩ + ∫ s in (0 : ℝ)..1, (u_star s).ofLp j := fun j ↦ by
      rw [AnnularLinearOCP.stateTrajectory_ofLp]
      simp only [landingInvWitnessOCP, WithLp.ofLp_zero, add_zero]
      rw [linearVariationOfConstants_landingA_vel _ hfor j]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hB_vel]
    ext i; fin_cases i
    · simpa [x0, u_star] using hpos 0
    · simpa [x0, u_star] using hpos 1
    · have hp2 := hpos 2
      have hfn : (fun s : ℝ ↦ (1 - s) * (u_star s).ofLp 2) =
          fun s ↦ (-3 / 2 : ℝ) + (3 / 2 : ℝ) * s := by
        ext s; simp [u_star]; ring
      have hid : IntervalIntegrable (fun s : ℝ ↦ (3 / 2 : ℝ) * s) volume 0 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 1
      rw [hfn, intervalIntegral.integral_add intervalIntegrable_const hid,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id] at hp2
      have hx2 : x0.ofLp ⟨(2 : Fin 3).1, by omega⟩ = -3 / 4 := rfl
      have hx5 : x0.ofLp ⟨(2 : Fin 3).1 + 3, by omega⟩ = 3 / 2 := rfl
      rw [hx2, hx5, smul_eq_mul] at hp2
      change (landingInvWitnessOCP.stateTrajectory x0 u_star 1).ofLp
        ⟨(2 : Fin 3).1, by omega⟩ = 0
      rw [hp2]; norm_num
    · simpa [x0, u_star] using hvel 0
    · simpa [x0, u_star] using hvel 1
    · have hv2 := hvel 2
      have hx5 : x0.ofLp ⟨(2 : Fin 3).1 + 3, by omega⟩ = 3 / 2 := rfl
      have hu2 : (fun s : ℝ ↦ (u_star s).ofLp 2) = fun _ ↦ (-3 / 2 : ℝ) := by
        ext s; simp [u_star]
      rw [hx5, hu2, intervalIntegral.integral_const, smul_eq_mul] at hv2
      change (landingInvWitnessOCP.stateTrajectory x0 u_star 1).ofLp
        ⟨(2 : Fin 3).1 + 3, by omega⟩ = 0
      rw [hv2]; norm_num
  have hnorm_star : ∀ t : ℝ, ‖u_star t‖ = s_star t := fun t ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by dsimp [s_star]; norm_num), EuclideanSpace.norm_sq_eq]
    simp [u_star, s_star, Fin.sum_univ_three]; norm_num
  have hfeas : landingInvWitnessOCP.IsRelaxedFeasible x0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff]
    refine ⟨isPiecewiseContinuousOn_const _ 0 1, isPiecewiseContinuousOn_const _ 0 1, ?_,
      htraj_star, fun t _ ↦ ?_⟩
    · change landingInvWitnessOCP.stateTrajectory x0 u_star 1 = 0
      exact htraj_end
    · exact ⟨⟨by dsimp [landingInvWitnessOCP, s_star]; norm_num,
        by dsimp [landingInvWitnessOCP, s_star]; norm_num⟩,
        fun _ ↦ by simp [landingInvWitnessOCP],
        by change ‖u_star t‖ ≤ s_star t; exact le_of_eq (hnorm_star t)⟩
  have hopt : landingInvWitnessOCP.IsRelaxedOptimal x0 u_star s_star := by
    refine ⟨hfeas, fun u s hus ↦ ?_⟩
    have hfor := huB_int hus.1 zero_le_one le_rfl
    have hvel2 : (landingInvWitnessOCP.stateTrajectory x0 u 1).ofLp 5 =
        (3 / 2 : ℝ) + ∫ t in (0 : ℝ)..1, (u t).ofLp 2 := by
      rw [AnnularLinearOCP.stateTrajectory_ofLp]
      simp only [landingInvWitnessOCP, WithLp.ofLp_zero, add_zero]
      have hvel := linearVariationOfConstants_landingA_vel
        (fun s ↦ landingB *ᵥ (u s).ofLp) (x0 := x0.ofLp) hfor 2
      change landingA.linearVariationOfConstants (fun s ↦ landingB *ᵥ (u s).ofLp) 0 x0.ofLp 1
        ⟨(2 : Fin 3).1 + 3, by omega⟩ = _
      rw [hvel]
      have hcongr : ∫ t in (0 : ℝ)..1, (landingB *ᵥ (u t).ofLp) ⟨(2 : Fin 3).1 + 3, by omega⟩ =
          ∫ t in (0 : ℝ)..1, (u t).ofLp 2 := by
        refine intervalIntegral.integral_congr fun t _ ↦ hB_vel (u t).ofLp 2
      have hx5 : x0.ofLp ⟨(2 : Fin 3).1 + 3, by omega⟩ = 3 / 2 := rfl
      rw [hcongr, hx5]
    have hterm0 : (landingInvWitnessOCP.stateTrajectory x0 u 1).ofLp 5 = 0 := by
      have h0 := hus.2.2.1
      change landingInvWitnessOCP.stateTrajectory x0 u 1 = 0 at h0
      rw [h0]; rfl
    have hu2_int_eq : ∫ t in (0 : ℝ)..1, (u t).ofLp 2 = -3 / 2 := by linarith
    have hu2_int : IntervalIntegrable (fun t ↦ (u t).ofLp 2) volume 0 1 :=
      (hus.1.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).continuousOn).intervalIntegrable
          zero_le_one
    have hs_sq_int : IntervalIntegrable (fun t ↦ s t ^ 2) volume 0 1 :=
      (hus.2.1.comp_continuousOn (fun _ _ ↦ mem_univ _) isClosed_univ
        (continuous_pow 2).continuousOn).intervalIntegrable zero_le_one
    have hlow_int : IntervalIntegrable (fun t ↦ -3 * (u t).ofLp 2 - 9 / 4) volume 0 1 :=
      (hu2_int.const_mul (-3)).sub intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on zero_le_one hlow_int hs_sq_int fun t ht ↦ by
      have hpt := hus.2.2.2.2 t ht
      have hs_nn : 0 ≤ s t := by linarith [hpt.1.1, landingInvWitnessOCP_isRegular.rho1_pos]
      have hn : ‖u t‖ ^ 2 ≤ s t ^ 2 := by
        rw [sq_le_sq₀ (norm_nonneg _) hs_nn]; exact hpt.2.2
      rw [EuclideanSpace.norm_sq_eq] at hn
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
      have hsq2 : (u t).ofLp 2 ^ 2 ≤ s t ^ 2 := by
        linarith [sq_nonneg ((u t).ofLp 0), sq_nonneg ((u t).ofLp 1)]
      have hneg_le : -(u t).ofLp 2 ≤ s t :=
        neg_le.mp (abs_le_of_sq_le_sq' hsq2 hs_nn).1
      nlinarith [sq_nonneg (s t - 3 / 2), hneg_le]
    rw [intervalIntegral.integral_sub (hu2_int.const_mul (-3)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hu2_int_eq, intervalIntegral.integral_const] at hmono
    rw [AnnularLinearOCP.relaxedCost_def, AnnularLinearOCP.relaxedCost_def]
    change landingInvWitnessOCP.cF (landingInvWitnessOCP.stateTrajectory x0 u_star 1) +
        ∫ t in (0 : ℝ)..1, landingInvWitnessOCP.c (s_star t) ≤
      landingInvWitnessOCP.cF (landingInvWitnessOCP.stateTrajectory x0 u 1) +
        ∫ t in (0 : ℝ)..1, landingInvWitnessOCP.c (s t)
    dsimp [landingInvWitnessOCP, s_star]
    rw [intervalIntegral.integral_const]
    norm_num at hmono ⊢
    linarith
  have htrans : ∀ (p₀ : ℝ) (ν : EuclideanSpace ℝ (Fin 6)), 0 ≤ p₀ →
      ν ∈ Submodule.map landingInvWitnessOCP.rF.linear
        (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toLinearMap
          (Matrix.reachableSubmodule landingInvWitnessOCP.A (landingInvWitnessOCP.B * G))) →
      (ν ≠ 0 ∨ 0 < p₀) →
      (let η_vec : Fin 6 → ℝ := fun i ↦
         inner ℝ ν (landingInvWitnessOCP.rF.linear (EuclideanSpace.single i 1)) +
           p₀ * landingInvWitnessOCP.cF.linear (EuclideanSpace.single i 1)
       let adj : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
         WithLp.toLp 2 (landingInvWitnessOCP.Bᵀ *ᵥ
           (NormedSpace.exp ((landingInvWitnessOCP.T - t) • landingInvWitnessOCP.Aᵀ) *ᵥ η_vec))
       (∀ u s, IsFriendControlSlackPair landingInvWitnessOCP G u_star u s →
         0 ≤ ∫ t in (0 : ℝ)..landingInvWitnessOCP.T,
           (inner ℝ (adj t) (u t - u_star t) +
             p₀ * (landingInvWitnessOCP.c (s t) - landingInvWitnessOCP.c (s_star t)))) →
       (∀ t₀ ∈ Ioo 0 landingInvWitnessOCP.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
         (Function.Surjective G.mulVec ∨ u_star =ᶠ[𝓝 t₀] fun _ ↦ u_star t₀) →
         IsMinOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
             inner ℝ (adj t₀) q.1 + p₀ * landingInvWitnessOCP.c q.2)
           { q : EuclideanSpace ℝ (Fin 3) × ℝ |
             (∃ v : Fin 3 → ℝ, q.1 = u_star t₀ + WithLp.toLp 2 (G *ᵥ v)) ∧
               landingInvWitnessOCP.kappa q.1 ≤ q.2 ∧ landingInvWitnessOCP.rho1 ≤ q.2 ∧
               q.2 ≤ landingInvWitnessOCP.rho2 ∧
               ∀ j : Fin 1, (landingInvWitnessOCP.C *ᵥ q.1.ofLp) j ≤
                 landingInvWitnessOCP.d j }
           (u_star t₀, s_star t₀)) →
       (∀ t₀ ∈ Ioo 0 landingInvWitnessOCP.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
         landingInvWitnessOCP.kappa (u_star t₀) < s_star t₀ →
         (landingInvWitnessOCP.C * G = 0 ∨
           ∀ j : Fin 1, (landingInvWitnessOCP.C *ᵥ (u_star t₀).ofLp) j <
             landingInvWitnessOCP.d j) →
         (landingInvWitnessOCP.B * G)ᵀ *ᵥ
           (NormedSpace.exp ((landingInvWitnessOCP.T - t₀) • landingInvWitnessOCP.Aᵀ) *ᵥ
             η_vec) = 0) →
       ∃ z ∈ Matrix.reachableSubmodule landingInvWitnessOCP.A
          (landingInvWitnessOCP.B * G), η_vec ⬝ᵥ z ≠ 0) := by
    intro p₀ ν hp₀ hν hntriv η_vec adj _ hmin _
    have hη_eq : η_vec = ν.ofLp := by
      ext i
      dsimp [η_vec, landingInvWitnessOCP]
      rw [landingRF_def]
      simp [PiLp.inner_apply, EuclideanSpace.single]
    have hν_reach : ν.ofLp ∈ Matrix.reachableSubmodule landingA (landingB * G) := by
      rcases hν with ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact hz
    have hν_ne : ν ≠ 0 := by
      intro hν0
      have hp_pos : 0 < p₀ := hntriv.resolve_left (not_not.mpr hν0)
      have hη0 : η_vec = 0 := by rw [hη_eq, hν0]; rfl
      have hmin_half := hmin (1 / 2)
        ⟨by norm_num [landingInvWitnessOCP], by norm_num [landingInvWitnessOCP]⟩
        continuous_const.continuousAt continuous_const.continuousAt
        (Or.inr (Eventually.of_forall fun _ ↦ rfl))
      have hGv : G *ᵥ ![0, 0, (1 / 2 : ℝ)] = ![0, 0, (1 / 2 : ℝ)] := by
        ext i; fin_cases i <;>
          simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hq_mem : (WithLp.toLp 2 ![0, 0, (-1 : ℝ)], (1 : ℝ)) ∈
          { q : EuclideanSpace ℝ (Fin 3) × ℝ |
            (∃ v : Fin 3 → ℝ, q.1 = u_star (1 / 2) + WithLp.toLp 2 (G *ᵥ v)) ∧
              landingInvWitnessOCP.kappa q.1 ≤ q.2 ∧ landingInvWitnessOCP.rho1 ≤ q.2 ∧
              q.2 ≤ landingInvWitnessOCP.rho2 ∧
              ∀ j : Fin 1, (landingInvWitnessOCP.C *ᵥ q.1.ofLp) j ≤
                landingInvWitnessOCP.d j } := by
        refine ⟨⟨![0, 0, 1 / 2], ?_⟩, ?_, by norm_num [landingInvWitnessOCP],
          by norm_num [landingInvWitnessOCP], fun _ ↦ by simp [landingInvWitnessOCP]⟩
        · apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
          rw [hGv]
          ext i; fin_cases i <;> simp [u_star]; norm_num
        · change ‖(WithLp.toLp 2 ![0, 0, (-1 : ℝ)] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1
          rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three]
      have hle := hmin_half hq_mem
      have hadj0 : adj (1 / 2) = 0 := by simp [adj, hη0]
      change inner ℝ (adj (1 / 2)) (u_star (1 / 2)) +
          p₀ * landingInvWitnessOCP.c (s_star (1 / 2)) ≤
        inner ℝ (adj (1 / 2)) (WithLp.toLp 2 ![0, 0, (-1 : ℝ)]) +
          p₀ * landingInvWitnessOCP.c 1 at hle
      rw [hadj0, inner_zero_left, inner_zero_left, zero_add, zero_add] at hle
      have hlt : p₀ * landingInvWitnessOCP.c 1 < p₀ * landingInvWitnessOCP.c (s_star (1 / 2)) := by
        dsimp [landingInvWitnessOCP, s_star]
        nlinarith [hp_pos]
      linarith
    refine ⟨ν.ofLp, hν_reach, ?_⟩
    rw [hη_eq]
    intro h0
    apply hν_ne
    have hnorm : ‖ν‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  obtain ⟨p₀, ν, hp₀, _, _, hη_trans, hZ_fin, _, _⟩ :=
    lossless_convexification_of_friend_isRelaxedOptimal landingInvWitnessOCP_isRegular G hsub hopt
      htrans
  have hη_ne : (fun i ↦ inner ℝ ν (landingInvWitnessOCP.rF.linear (EuclideanSpace.single i 1)) +
      p₀ * landingInvWitnessOCP.cF.linear (EuclideanSpace.single i 1)) ≠ 0 := by
    obtain ⟨z, _, hne⟩ := hη_trans
    intro h0; exact hne (by simp [h0])
  have hsat_all : ∀ t ∈ Icc 0 landingInvWitnessOCP.T,
      landingInvWitnessOCP.kappa (u_star t) = s_star t := fun t _ ↦ hnorm_star t
  have hopt_u : landingInvWitnessOCP.IsOptimalControl x0 u_star :=
    landingInvWitnessOCP.isOptimalControl_of_isRelaxedOptimal_of_ae_eq
      landingInvWitnessOCP_isRegular hopt
      (fun t ht ↦ by rw [hsat_all t ht]; exact (hfeas.2.2.2.2 t ht).1.1)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hsat_all t (Ioc_subset_Icc_self ht))
  exact ⟨landingInvWitnessOCP, G, x0, u_star, s_star, p₀, _,
    landingInvWitnessOCP_isRegular, rfl, rfl, rfl, hfriend_sub, hsub, hopt, hp₀, hη_ne, hZ_fin,
    hsat_all, hopt_u⟩

end Erratum3

end Papers.arxiv_2607_12109
