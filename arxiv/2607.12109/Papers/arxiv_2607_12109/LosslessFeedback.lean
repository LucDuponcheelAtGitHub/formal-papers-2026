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
public import Papers.arxiv_2607_12109.LosslessUnified
public import Papers.arxiv_2607_12109.ProblemSetup

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unified Lossless Convexification Recovery and Feedback-Friend Extensions

Completes the repaired Theorem 2.2 (`Problem_Setup.tex:72-80`, `arXiv:2607.12109v1`) on top of
`pontryagin_necessary_of_isRelaxedOptimal` (`LosslessUnified.lean`):

1. **Unified `IsRelaxedOptimal` + derived-PMP recovery**:
   - `saturation_of_coset_min`: pointwise boundary saturation from `G`-coset Hamiltonian
     minimization.
   - `modify_finite_coset_feasible`: finite-set `G`-coset modification yielding a strictly
     admissible optimal control `P.IsOptimalControl x0 u_feas` when `P.C * G = 0`.
   - `lossless_convexification_of_friend_isRelaxedOptimal` and
     `isOptimalControl_paramControlFun_of_friend_transversality`: single unified recovery
     combining proper `P.stateSubspace ≠ ⊤`, nontrivial `P.rF ≠ 0` (`cF = 0` included), general
     `P.C`, `P.kappa`, `P.c`, and `P.cF` directly from `P.IsRelaxedOptimal`.
   - `mainResults_lossless_pontryagin_derived_witness_fin_two` (in `LosslessWitnesses.lean`):
     concrete `Fin 2` nonlinear-cost fixed-endpoint `IsRelaxedOptimal` witness instantiating the
     derived-PMP pipeline.
2. **Nonzero feedback-friend (`F ≠ 0`) lossless recovery**:
   - `feedback_invariance_and_reachable_of_friend`: deduces `(P.A + P.B * F)`-invariance of
     `P.stateSubspace` and `reachableSubmodule (P.A + P.B * F) (P.B * G) = P.stateSubspace` from
     `HasFriendSubspace` when `P.C * F = 0` and `P.C * G = 0`.
   - `finite_zeros_analytic_switching`, `stateSubspace_orthogonal_adjoint_of_switching_zero`,
     `lossless_convexification_of_feedback_friend_transversality`, and
     `isOptimalControl_paramControlFun_of_feedback_friend_transversality`: handle nonzero feedback
     friends `F ≠ 0` with `P.stateSubspace ≠ ⊤`, `P.rF ≠ 0`, `P.C ≠ 0`, general `P.kappa`, `P.c`,
     and `P.cF` by deriving switching nonvanishing directly from the state-constrained adjoint ODE
     `-p'(t) = P.Aᵀ *ᵥ p t + μ t` (`μ t ∈ P.stateSubspace^⊥`), full-control Hamiltonian
     minimization, transversality `p(t)|_𝕏 ≠ 0`, and `feedback_invariance_and_reachable_of_friend`,
     witnessed by `mainResults_lossless_feedback_friend_witness_fin_three` (in
     `LosslessWitnesses.lean`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_12109

section LocalHelpers

private lemma continuous_matrix_mulVec_pair'' {p q : ℕ} :
    Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ z.1 *ᵥ z.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ ∑ j : Fin q, z.1 i j * z.2 j
  fun_prop

private lemma paramControlFun_and_paramSlackFun_apply_same_index' {du N : ℕ} (hN : 0 < N)
    (T : ℝ) (w : ParamSpace du N) (t : ℝ) :
    ∃ k : Fin N, paramControlFun T N w.1 t = w.1 k ∧ paramSlackFun T N w.2 t = w.2 k := by
  let idx := min ⌊(t - 0) / Dynamics.timeGridStep 0 T N⌋₊ (N - 1)
  have hidx : idx < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)
  refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
  · rw [paramControlFun_def, Dynamics.clampedPiecewiseConstFun_apply]
    exact dite_eq_left_of_eq_true (eq_true hidx)
  · rw [paramSlackFun_def, Dynamics.clampedPiecewiseConstFun_apply]
    exact dite_eq_left_of_eq_true (eq_true hidx)

end LocalHelpers

section UnifiedRecovery

/-- Pointwise saturation on a `G`-coset from minimization of `⟪adj_u, q.1⟫ + p₀ * P.c q.2`:
whenever `(u₀, s₀)` minimizes the Hamiltonian over the `G`-coset slice of `Ω̂` and
`Gᵀ *ᵥ adj_u.ofLp ≠ 0`, either `P.C * G = 0` or strict polyhedral slack `C u₀ < d` implies
boundary saturation `P.kappa u₀ = s₀`. -/
theorem saturation_of_coset_min {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (G : Matrix (Fin du) (Fin du) ℝ)
    {u₀ : EuclideanSpace ℝ (Fin du)} {s₀ : ℝ}
    (hs_mem : s₀ ∈ Icc P.rho1 P.rho2)
    (hC_mem : ∀ j : Fin m, (P.C *ᵥ u₀.ofLp) j ≤ P.d j)
    (hκ_le : P.kappa u₀ ≤ s₀)
    {p₀ : ℝ} {adj_u : EuclideanSpace ℝ (Fin du)}
    (hmin : IsMinOn (fun q : EuclideanSpace ℝ (Fin du) × ℝ ↦
        inner ℝ adj_u q.1 + p₀ * P.c q.2)
      { q : EuclideanSpace ℝ (Fin du) × ℝ |
        (∃ v : Fin du → ℝ, q.1 = u₀ + WithLp.toLp 2 (G *ᵥ v)) ∧
          P.kappa q.1 ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 ∧
          ∀ j : Fin m, (P.C *ᵥ q.1.ofLp) j ≤ P.d j }
      (u₀, s₀))
    (hsw_ne : Gᵀ *ᵥ adj_u.ofLp ≠ 0)
    (hCG : P.C * G = 0 ∨ ∀ j : Fin m, (P.C *ᵥ u₀.ofLp) j < P.d j) :
    P.kappa u₀ = s₀ := by
  by_contra hne
  have hκ_lt : P.kappa u₀ < s₀ := lt_of_le_of_ne hκ_le hne
  let w : Fin du → ℝ := Gᵀ *ᵥ adj_u.ofLp
  let v : Fin du → ℝ := -w
  let g : EuclideanSpace ℝ (Fin du) := WithLp.toLp 2 (G *ᵥ v)
  have hw_pos : 0 < w ⬝ᵥ w := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hsw_ne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hinner_neg : inner ℝ adj_u g < 0 := by
    have h1 : inner ℝ adj_u g = adj_u.ofLp ⬝ᵥ (G *ᵥ v) := by
      simp [g, PiLp.inner_apply, dotProduct, mul_comm]
    have h2 : adj_u.ofLp ⬝ᵥ (G *ᵥ v) = w ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, h2]
    change w ⬝ᵥ (-w) < 0
    rw [dotProduct_neg, neg_lt_zero]
    exact hw_pos
  have hev_κ : ∀ᶠ ε : ℝ in 𝓝 0, P.kappa (u₀ + ε • g) ≤ s₀ := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ P.kappa (u₀ + ε • g)) 0 :=
      hP.continuous_kappa.continuousAt.comp
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have h0 : P.kappa (u₀ + (0 : ℝ) • g) < s₀ := by simpa using hκ_lt
    exact hcont.tendsto.eventually (Iic_mem_nhds h0)
  have hev_C : ∀ᶠ ε : ℝ in 𝓝 0, ∀ j : Fin m, (P.C *ᵥ (u₀ + ε • g).ofLp) j ≤ P.d j := by
    rcases hCG with hCG0 | hC_lt
    · refine Eventually.of_forall fun ε j ↦ ?_
      have hCg : P.C *ᵥ g.ofLp = 0 := by
        change P.C *ᵥ (G *ᵥ v) = 0; rw [Matrix.mulVec_mulVec, hCG0, Matrix.zero_mulVec]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hCg,
        smul_zero, add_zero]
      exact hC_mem j
    · rw [Filter.eventually_all]
      intro j
      have hcont : ContinuousAt (fun ε : ℝ ↦ (P.C *ᵥ (u₀ + ε • g).ofLp) j) 0 := by
        have hlin : Continuous fun u : EuclideanSpace ℝ (Fin du) ↦ (P.C *ᵥ u.ofLp) j :=
          (continuous_apply j).comp (continuous_matrix_mulVec_pair''.comp
            ((continuous_const (y := P.C)).prodMk
              (PiLp.continuous_ofLp 2 (fun _ : Fin du ↦ ℝ))))
        exact hlin.continuousAt.comp
          (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      have h0 : (P.C *ᵥ (u₀ + (0 : ℝ) • g).ofLp) j < P.d j := by simpa using hC_lt j
      exact hcont.tendsto.eventually (Iic_mem_nhds h0)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hev_κ.and hev_C)
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  have hε_dist : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith
  have hε_sat := hr hε_dist
  have hq_mem : (u₀ + ε • g, s₀) ∈ { q : EuclideanSpace ℝ (Fin du) × ℝ |
      (∃ v : Fin du → ℝ, q.1 = u₀ + WithLp.toLp 2 (G *ᵥ v)) ∧
        P.kappa q.1 ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 ∧
        ∀ j : Fin m, (P.C *ᵥ q.1.ofLp) j ≤ P.d j } := by
    refine ⟨⟨ε • v, ?_⟩, hε_sat.1, hs_mem.1, hs_mem.2, hε_sat.2⟩
    ext i; simp [g, Matrix.mulVec_smul]
  have hle := hmin hq_mem
  change inner ℝ adj_u u₀ + p₀ * P.c s₀ ≤ inner ℝ adj_u (u₀ + ε • g) + p₀ * P.c s₀ at hle
  rw [inner_add_right, inner_smul_right] at hle
  have hneg : ε * inner ℝ adj_u g < 0 := mul_neg_of_pos_of_neg hε_pos hinner_neg
  linarith

/-- Finite-set `G`-coset modification: when `G ≠ 0`, `P.C * G = 0`, and a relaxed-feasible pair
`(u_star, s_star)` satisfies `P.kappa (u_star t) = s_star t` at all interior joint continuity
points outside a finite set `Z`, modifying `u_star` at finitely many points in `[0, P.T]` produces
an admissible control `u_feas` achieving exact saturation `P.kappa (u_feas t) = s_star t`
everywhere on `[0, P.T]`, identical trajectory/cost, and `P.IsFeasibleControl x0 u_feas`
(optimal whenever `(u_star, s_star)` is relaxed-optimal). -/
theorem modify_finite_coset_feasible {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (G : Matrix (Fin du) (Fin du) ℝ) (hG_ne : G ≠ 0)
    (hCG : P.C * G = 0) {x0 : EuclideanSpace ℝ (Fin dx)}
    {u_star : ℝ → EuclideanSpace ℝ (Fin du)} {s_star : ℝ → ℝ}
    (hfeas : P.IsRelaxedFeasible x0 u_star s_star)
    {Z : Set ℝ} (hZ_fin : Z.Finite)
    (hsat : ∀ t ∈ Ioo 0 P.T \ Z, ContinuousAt u_star t → ContinuousAt s_star t →
      P.kappa (u_star t) = s_star t) :
    ∃ u_feas : ℝ → EuclideanSpace ℝ (Fin du),
      (∀ t ∈ Ioo 0 P.T \ Z, ContinuousAt u_star t → ContinuousAt s_star t →
        u_feas t = u_star t) ∧
      ({t ∈ Icc 0 P.T | u_feas t ≠ u_star t}).Finite ∧
      P.IsFeasibleControl x0 u_feas ∧
      (∀ t ∈ Icc 0 P.T, P.kappa (u_feas t) = s_star t) ∧
      P.ocpCost x0 u_feas = P.relaxedCost x0 u_star s_star ∧
      (P.IsRelaxedOptimal x0 u_star s_star → P.IsOptimalControl x0 u_feas) := by
  classical
  have hT_le : 0 ≤ P.T := hP.T_pos.le
  obtain ⟨i₀, j₀, hGij⟩ : ∃ i₀ j₀ : Fin du, G i₀ j₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hG_ne (Matrix.ext h0)
  let v₀ : Fin du → ℝ := Pi.single j₀ (1 : ℝ)
  let g₀ : EuclideanSpace ℝ (Fin du) := WithLp.toLp 2 (G *ᵥ v₀)
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun x : EuclideanSpace ℝ (Fin du) ↦ x.ofLp i₀) h0
    exact hGij (by simpa [g₀, v₀, Matrix.mulVec, dotProduct, Pi.single_apply] using hval)
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀_ne
  have h_ex : ∀ t ∈ Icc 0 P.T, ∃ α : ℝ, P.kappa (u_star t + α • g₀) = s_star t := by
    intro t ht
    have hκ_le := (hfeas.2.2.2.2 t ht).2.2
    obtain ⟨R, hR⟩ := hP.nearMonotone_kappa (s_star t + 1)
    let M : ℝ := (max R 0 + ‖u_star t‖) / ‖g₀‖
    have hM_nn : 0 ≤ M := div_nonneg (add_nonneg (le_max_right R 0) (norm_nonneg _)) hg₀_pos.le
    have hnorm_ge : R ≤ ‖u_star t + M • g₀‖ := by
      have h1 : M * ‖g₀‖ = max R 0 + ‖u_star t‖ := div_mul_cancel₀ _ hg₀_pos.ne'
      have h2 : ‖M • g₀‖ - ‖u_star t‖ ≤ ‖u_star t + M • g₀‖ := by
        have := norm_sub_le (u_star t + M • g₀) (u_star t)
        rw [add_sub_cancel_left] at this
        linarith [norm_nonneg (u_star t + M • g₀)]
      rw [norm_smul, Real.norm_of_nonneg hM_nn, h1] at h2
      linarith [le_max_left R 0]
    have hκ_hi : s_star t ≤ P.kappa (u_star t + M • g₀) := by linarith [hR _ hnorm_ge]
    have hcont : ContinuousOn (fun α : ℝ ↦ P.kappa (u_star t + α • g₀)) (Icc 0 M) :=
      (hP.continuous_kappa.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hivt := intermediate_value_Icc hM_nn hcont ⟨by simpa using hκ_le, hκ_hi⟩
    exact ⟨hivt.choose, hivt.choose_spec.2⟩
  let D : Set ℝ := {t ∈ Icc 0 P.T | P.kappa (u_star t) ≠ s_star t}
  obtain ⟨F_u, hFu_cont⟩ := hfeas.1.2
  obtain ⟨F_s, hFs_cont⟩ := hfeas.2.1.2
  let F_Z : Finset ℝ := (hZ_fin.inter_of_left (Icc 0 P.T)).toFinset
  let S_fin : Finset ℝ := F_Z ∪ F_u ∪ F_s ∪ {0, P.T}
  have hD_sub : D ⊆ (S_fin : Set ℝ) := by
    intro t ⟨ht_Icc, hne⟩
    by_contra ht_nS
    have ht_nZ : t ∉ Z := fun hz ↦
      ht_nS (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ((hZ_fin.inter_of_left _).mem_toFinset.mpr ⟨hz, ht_Icc⟩)))))
    have ht_nFu : t ∉ (F_u : Set ℝ) := fun h ↦
      ht_nS (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ h))))
    have ht_nFs : t ∉ (F_s : Set ℝ) := fun h ↦
      ht_nS (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have ht_ne0 : t ≠ 0 := fun h ↦ ht_nS (Finset.mem_coe.mpr (by simp [S_fin, h]))
    have ht_neT : t ≠ P.T := fun h ↦ ht_nS (Finset.mem_coe.mpr (by simp [S_fin, h]))
    have ht_Ioo : t ∈ Ioo 0 P.T :=
      ⟨lt_of_le_of_ne ht_Icc.1 ht_ne0.symm, lt_of_le_of_ne ht_Icc.2 ht_neT⟩
    have hu_at : ContinuousAt u_star t := hFu_cont.continuousAt
      (Filter.mem_of_superset ((isOpen_Ioo.sdiff F_u.finite_toSet.isClosed).mem_nhds
        ⟨ht_Ioo, ht_nFu⟩) fun _ hs ↦ ⟨Ioo_subset_Icc_self hs.1, hs.2⟩)
    have hs_at : ContinuousAt s_star t := hFs_cont.continuousAt
      (Filter.mem_of_superset ((isOpen_Ioo.sdiff F_s.finite_toSet.isClosed).mem_nhds
        ⟨ht_Ioo, ht_nFs⟩) fun _ hs ↦ ⟨Ioo_subset_Icc_self hs.1, hs.2⟩)
    exact hne (hsat t ⟨ht_Ioo, ht_nZ⟩ hu_at hs_at)
  let u_feas : ℝ → EuclideanSpace ℝ (Fin du) := fun t ↦
    if ht : t ∈ D then u_star t + (Classical.choose (h_ex t ht.1)) • g₀ else u_star t
  have hu_diff_sub : {t ∈ Icc 0 P.T | u_feas t ≠ u_star t} ⊆ D := fun t ⟨_, hne⟩ ↦ by
    by_contra ht_nD
    exact hne (dite_eq_right ht_nD)
  have hD_fin : D.Finite := S_fin.finite_toSet.subset hD_sub
  have hu_diff_fin : ({t ∈ Icc 0 P.T | u_feas t ≠ u_star t}).Finite := hD_fin.subset hu_diff_sub
  have hu_eq_sat : ∀ t ∈ Ioo 0 P.T \ Z, ContinuousAt u_star t → ContinuousAt s_star t →
      u_feas t = u_star t := fun t ht hu_at hs_at ↦ by
    have ht_nD : t ∉ D := fun hD ↦ hD.2 (hsat t ht hu_at hs_at)
    exact dite_eq_right ht_nD
  have hu_κ : ∀ t ∈ Icc 0 P.T, P.kappa (u_feas t) = s_star t := fun t ht ↦ by
    by_cases hD : t ∈ D
    · simp only [u_feas, dite_eq_left hD]
      exact Classical.choose_spec (h_ex t ht)
    · simp only [u_feas, dite_eq_right hD]
      by_contra hne
      exact hD ⟨ht, hne⟩
  let F_diff : Finset ℝ := hD_fin.toFinset
  have hu_pc : IsPiecewiseContinuousOn u_feas 0 P.T := by
    rw [isPiecewiseContinuousOn_iff]
    refine ⟨?_, F_u ∪ F_diff, ?_⟩
    · refine (hfeas.1.1.union (S_fin.image u_feas).finite_toSet.isBounded).subset ?_
      rintro _ ⟨t, ht, rfl⟩
      by_cases hD : t ∈ D
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem u_feas (hD_sub hD)))
      · have hu_t : u_feas t = u_star t := dite_eq_right hD
        exact Or.inl ⟨t, ht, hu_t.symm⟩
    · refine (hFu_cont.mono (sdiff_le_sdiff_left fun x hx ↦
          Finset.mem_coe.mpr (Finset.mem_union_left _ hx))).congr fun t ⟨_, ht_n⟩ ↦ ?_
      have ht_nD : t ∉ D := fun hD ↦
        ht_n (Finset.mem_coe.mpr (Finset.mem_union_right _ (hD_fin.mem_toFinset.mpr hD)))
      exact dite_eq_right ht_nD
  have hnot_D : ∀ᵐ s ∂volume, s ∉ D := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hD_fin.measure_zero volume
  have htraj_eq : ∀ t ∈ Icc 0 P.T,
      P.stateTrajectory x0 u_feas t = P.stateTrajectory x0 u_star t := fun t _ ↦ by
    apply (WithLp.equiv 2 (Fin dx → ℝ)).injective
    simp only [WithLp.equiv_apply, AnnularLinearOCP.stateTrajectory_ofLp,
      Matrix.linearVariationOfConstants_def, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hnot_D] with s hsD _
    have hu_s : u_feas s = u_star s := dite_eq_right hsD
    rw [hu_s]
  have hfeas_u : P.IsFeasibleControl x0 u_feas := by
    refine ⟨⟨hu_pc, fun t ht ↦ ?_⟩, ?_, fun t ht ↦ ?_⟩
    · rw [AnnularLinearOCP.mem_controlConstraintSet_iff, hu_κ t ht]
      refine ⟨(hfeas.2.2.2.2 t ht).1.1, (hfeas.2.2.2.2 t ht).1.2, fun j ↦ ?_⟩
      by_cases hD : t ∈ D
      · simp only [u_feas, dite_eq_left hD, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
          Matrix.mulVec_smul]
        have hCg : P.C *ᵥ g₀.ofLp = 0 := by
          change P.C *ᵥ (G *ᵥ v₀) = 0; rw [Matrix.mulVec_mulVec, hCG, Matrix.zero_mulVec]
        rw [hCg]; simp [(hfeas.2.2.2.2 t ht).2.1 j]
      · simp only [u_feas, dite_eq_right hD]
        exact (hfeas.2.2.2.2 t ht).2.1 j
    · rw [htraj_eq P.T (right_mem_Icc.mpr hT_le)]; exact hfeas.2.2.1
    · rw [htraj_eq t ht]; exact hfeas.2.2.2.1 t ht
  have hcost_eq : P.ocpCost x0 u_feas = P.relaxedCost x0 u_star s_star := by
    rw [AnnularLinearOCP.ocpCost_def, AnnularLinearOCP.relaxedCost_def,
      htraj_eq P.T (right_mem_Icc.mpr hT_le)]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT_le] at ht
    rw [hu_κ t ht]
  refine ⟨u_feas, hu_eq_sat, hu_diff_fin, hfeas_u, hu_κ, hcost_eq, fun hopt ↦ ⟨hfeas_u, ?_⟩⟩
  intro u hu
  obtain ⟨hrel, hrel_cost⟩ := P.isRelaxedFeasible_of_isFeasibleControl hP hu
  rw [hcost_eq, ← hrel_cost]
  exact hopt.2 u (P.kappa ∘ u) hrel

/-- **Unified Repaired Theorem 2.2 (`Problem_Setup.tex:72-80`, `IsRelaxedOptimal` + Derived PMP)**:
for any regular `AnnularLinearOCP` (arbitrary proper or full linear `P.stateSubspace`, arbitrary
`P.rF`, `P.C`, `P.kappa`, `P.c`, `P.cF`) and friend `G` with `R_G ≤ P.stateSubspace`, if
`(u_star, s_star)` is relaxed-optimal and satisfies transversality on `R_G` for any derived
Pontryagin multiplier `(p₀, ν)`, then the switching-zero set `Z_G` is finite, boundary saturation
`P.kappa (u_star t₀) = s_star t₀` holds at all interior joint continuity points outside `Z_G`
(under `P.C * G = 0` or strict polyhedral slack), and when `P.C * G = 0`, finite-set `G`-coset
modification yields an optimal control `P.IsOptimalControl x0 u_feas`. -/
theorem lossless_convexification_of_friend_isRelaxedOptimal
    {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (G : Matrix (Fin du) (Fin du) ℝ)
    (hsub : Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * G)) ≤ P.stateSubspace)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} (hopt : P.IsRelaxedOptimal x0 u_star s_star)
    (htrans : ∀ (p₀ : ℝ) (ν : EuclideanSpace ℝ (Fin dr)),
      0 ≤ p₀ →
      ν ∈ Submodule.map P.rF.linear
        (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
          (Matrix.reachableSubmodule P.A (P.B * G))) →
      (ν ≠ 0 ∨ 0 < p₀) →
      (let η_vec : Fin dx → ℝ := fun i ↦
         inner ℝ ν (P.rF.linear (EuclideanSpace.single i 1)) +
           p₀ * P.cF.linear (EuclideanSpace.single i 1)
       let adj : ℝ → EuclideanSpace ℝ (Fin du) := fun t ↦
         WithLp.toLp 2 (P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η_vec))
       (∀ u s, IsFriendControlSlackPair P G u_star u s →
         0 ≤ ∫ t in (0 : ℝ)..P.T,
           (inner ℝ (adj t) (u t - u_star t) + p₀ * (P.c (s t) - P.c (s_star t)))) →
       (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
         (Function.Surjective G.mulVec ∨ u_star =ᶠ[𝓝 t₀] fun _ ↦ u_star t₀) →
         IsMinOn (fun q : EuclideanSpace ℝ (Fin du) × ℝ ↦
             inner ℝ (adj t₀) q.1 + p₀ * P.c q.2)
           { q : EuclideanSpace ℝ (Fin du) × ℝ |
             (∃ v : Fin du → ℝ, q.1 = u_star t₀ + WithLp.toLp 2 (G *ᵥ v)) ∧
               P.kappa q.1 ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 ∧
               ∀ j : Fin m, (P.C *ᵥ q.1.ofLp) j ≤ P.d j }
           (u_star t₀, s_star t₀)) →
       (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
         P.kappa (u_star t₀) < s_star t₀ →
         (P.C * G = 0 ∨ ∀ j : Fin m, (P.C *ᵥ (u_star t₀).ofLp) j < P.d j) →
         (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec) = 0) →
       ∃ z ∈ Matrix.reachableSubmodule P.A (P.B * G), η_vec ⬝ᵥ z ≠ 0)) :
    ∃ (p₀ : ℝ) (ν : EuclideanSpace ℝ (Fin dr)),
      0 ≤ p₀ ∧
      ν ∈ Submodule.map P.rF.linear
        (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
          (Matrix.reachableSubmodule P.A (P.B * G))) ∧
      (ν ≠ 0 ∨ 0 < p₀) ∧
      (let η_vec : Fin dx → ℝ := fun i ↦
         inner ℝ ν (P.rF.linear (EuclideanSpace.single i 1)) +
           p₀ * P.cF.linear (EuclideanSpace.single i 1)
       (∃ z ∈ Matrix.reachableSubmodule P.A (P.B * G), η_vec ⬝ᵥ z ≠ 0) ∧
       ({t ∈ Icc 0 P.T |
         (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η_vec) = 0}).Finite ∧
       (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
         (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec) ≠ 0 →
         (P.C * G = 0 ∨ ∀ j : Fin m, (P.C *ᵥ (u_star t₀).ofLp) j < P.d j) →
         P.kappa (u_star t₀) = s_star t₀ ∧ u_star t₀ ∈ P.controlConstraintSet) ∧
       (P.C * G = 0 →
         ∃ u_feas : ℝ → EuclideanSpace ℝ (Fin du),
           (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
             (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec) ≠ 0 →
             u_feas t₀ = u_star t₀) ∧
           ({t ∈ Icc 0 P.T | u_feas t ≠ u_star t}).Finite ∧
           P.IsFeasibleControl x0 u_feas ∧
           (∀ t ∈ Icc 0 P.T, P.kappa (u_feas t) = s_star t) ∧
           P.ocpCost x0 u_feas = P.relaxedCost x0 u_star s_star ∧
           P.IsOptimalControl x0 u_feas)) := by
  obtain ⟨p₀, ν, hp₀, hν, hntriv, hint, hmin, hsw⟩ :=
    pontryagin_necessary_of_isRelaxedOptimal hP G hsub hopt
  let η_vec : Fin dx → ℝ := fun i ↦
    inner ℝ ν (P.rF.linear (EuclideanSpace.single i 1)) +
      p₀ * P.cF.linear (EuclideanSpace.single i 1)
  have hη : ∃ z ∈ Matrix.reachableSubmodule P.A (P.B * G), η_vec ⬝ᵥ z ≠ 0 :=
    htrans p₀ ν hp₀ hν hntriv hint hmin hsw
  have hZ_fin := finite_zeros_friend_adjoint_switching hη 0 P.T
  have hG_ne : G ≠ 0 := by
    intro hG0
    obtain ⟨z, hz, hne⟩ := hη
    have hz0 : z = 0 := by
      have hle : Matrix.reachableSubmodule P.A (P.B * G) ≤ ⊥ := by
        rw [Matrix.reachableSubmodule_def]
        refine iSup_le fun k ↦ ?_
        rintro _ ⟨w, rfl⟩
        simp [hG0]
      exact (Submodule.mem_bot ℝ).mp (hle hz)
    exact hne (by simp [hz0])
  have hsat : ∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
      (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec) ≠ 0 →
      (P.C * G = 0 ∨ ∀ j : Fin m, (P.C *ᵥ (u_star t₀).ofLp) j < P.d j) →
      P.kappa (u_star t₀) = s_star t₀ ∧ u_star t₀ ∈ P.controlConstraintSet := by
    intro t₀ ht₀ hu_at hs_at hsw_ne hCG_or
    have hpt := hopt.1.2.2.2.2 t₀ (Ioo_subset_Icc_self ht₀)
    have hκ_eq : P.kappa (u_star t₀) = s_star t₀ := by
      by_contra hne
      exact hsw_ne (hsw t₀ ht₀ hu_at hs_at (lt_of_le_of_ne hpt.2.2 hne) hCG_or)
    exact ⟨hκ_eq, hκ_eq ▸ hpt.1.1, hκ_eq ▸ hpt.1.2, hpt.2.1⟩
  refine ⟨p₀, ν, hp₀, hν, hntriv, hη, hZ_fin, hsat, fun hCG0 ↦ ?_⟩
  obtain ⟨u_feas, hu_eq, hu_fin, hfeas_u, hu_κ, hcost_eq, hopt_u⟩ :=
    modify_finite_coset_feasible hP G hG_ne hCG0 hopt.1 hZ_fin fun t ht hu_at hs_at ↦
      (hsat t ht.1 hu_at hs_at (fun h0 ↦ ht.2 ⟨Ioo_subset_Icc_self ht.1, h0⟩)
        (Or.inl hCG0)).1
  exact ⟨u_feas, fun t ht hu_at hs_at hne ↦ hu_eq t ⟨ht, fun hmem ↦ hne hmem.2⟩ hu_at hs_at,
    hu_fin, hfeas_u, hu_κ, hcost_eq, hopt_u hopt⟩

/-- Piecewise-constant digital control corollary for
`lossless_convexification_of_friend_isRelaxedOptimal`: recovers exact saturation on every grid
interval `k : Fin N` and `P.IsOptimalControl x0 (paramControlFun P.T N w.1)` for arbitrary
`P.stateSubspace`, `P.rF`, `P.C`, `P.kappa`, `P.c`, and `P.cF` (both when `P.C * G = 0` and
under strict polyhedral slack on each bin). -/
theorem isOptimalControl_paramControlFun_of_friend_transversality
    {dx du dr m N : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (G : Matrix (Fin du) (Fin du) ℝ)
    (hsub : Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule P.A (P.B * G)) ≤ P.stateSubspace)
    (hN : 0 < N) {x0 : EuclideanSpace ℝ (Fin dx)} {w : ParamSpace du N}
    (hopt : P.IsRelaxedOptimal x0 (paramControlFun P.T N w.1) (paramSlackFun P.T N w.2))
    (hCG : P.C * G = 0 ∨ ∀ k : Fin N, ∀ j : Fin m, (P.C *ᵥ (w.1 k).ofLp) j < P.d j)
    (htrans : ∀ (p₀ : ℝ) (ν : EuclideanSpace ℝ (Fin dr)),
      0 ≤ p₀ →
      ν ∈ Submodule.map P.rF.linear
        (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
          (Matrix.reachableSubmodule P.A (P.B * G))) →
      (ν ≠ 0 ∨ 0 < p₀) →
      (let η_vec : Fin dx → ℝ := fun i ↦
         inner ℝ ν (P.rF.linear (EuclideanSpace.single i 1)) +
           p₀ * P.cF.linear (EuclideanSpace.single i 1)
       let adj : ℝ → EuclideanSpace ℝ (Fin du) := fun t ↦
         WithLp.toLp 2 (P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η_vec))
       (∀ u s, IsFriendControlSlackPair P G (paramControlFun P.T N w.1) u s →
         0 ≤ ∫ t in (0 : ℝ)..P.T,
           (inner ℝ (adj t) (u t - paramControlFun P.T N w.1 t) +
             p₀ * (P.c (s t) - P.c (paramSlackFun P.T N w.2 t)))) →
       (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt (paramControlFun P.T N w.1) t₀ →
         ContinuousAt (paramSlackFun P.T N w.2) t₀ →
         (Function.Surjective G.mulVec ∨
           paramControlFun P.T N w.1 =ᶠ[𝓝 t₀] fun _ ↦ paramControlFun P.T N w.1 t₀) →
         IsMinOn (fun q : EuclideanSpace ℝ (Fin du) × ℝ ↦
             inner ℝ (adj t₀) q.1 + p₀ * P.c q.2)
           { q : EuclideanSpace ℝ (Fin du) × ℝ |
             (∃ v : Fin du → ℝ,
               q.1 = paramControlFun P.T N w.1 t₀ + WithLp.toLp 2 (G *ᵥ v)) ∧
               P.kappa q.1 ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 ∧
               ∀ j : Fin m, (P.C *ᵥ q.1.ofLp) j ≤ P.d j }
           (paramControlFun P.T N w.1 t₀, paramSlackFun P.T N w.2 t₀)) →
       (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt (paramControlFun P.T N w.1) t₀ →
         ContinuousAt (paramSlackFun P.T N w.2) t₀ →
         P.kappa (paramControlFun P.T N w.1 t₀) < paramSlackFun P.T N w.2 t₀ →
         (P.C * G = 0 ∨
           ∀ j : Fin m, (P.C *ᵥ (paramControlFun P.T N w.1 t₀).ofLp) j < P.d j) →
         (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ η_vec) = 0) →
       ∃ z ∈ Matrix.reachableSubmodule P.A (P.B * G), η_vec ⬝ᵥ z ≠ 0)) :
    (∀ k : Fin N, P.kappa (w.1 k) = w.2 k) ∧
    (∀ t ∈ Icc 0 P.T, P.kappa (paramControlFun P.T N w.1 t) = paramSlackFun P.T N w.2 t) ∧
    P.IsOptimalControl x0 (paramControlFun P.T N w.1) := by
  obtain ⟨p₀, ν, _, _, _, _, hZ_fin, hsat, _⟩ :=
    lossless_convexification_of_friend_isRelaxedOptimal hP G hsub hopt htrans
  have hk_eq : ∀ k : Fin N, P.kappa (w.1 k) = w.2 k := fun k ↦ by
    let a := Dynamics.timeGridNode 0 P.T N k.1
    let b := Dynamics.timeGridNode 0 P.T N (k.1 + 1)
    have hab : a < b := Dynamics.strictMono_timeGridNode hP.T_pos hN (Nat.lt_succ_self k.1)
    have ha0 : 0 ≤ a := by
      have h0 := Dynamics.monotone_timeGridNode hP.T_pos.le N (Nat.zero_le k.1)
      rwa [Dynamics.timeGridNode_zero] at h0
    have hbT : b ≤ P.T := by
      have hT := Dynamics.monotone_timeGridNode hP.T_pos.le N k.2
      rwa [Dynamics.timeGridNode_eq_right 0 P.T hN.ne'] at hT
    have hdiff_inf : (Ioo a b \ {t ∈ Icc 0 P.T |
        (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ
          (fun i ↦ inner ℝ ν (P.rF.linear (EuclideanSpace.single i 1)) +
            p₀ * P.cF.linear (EuclideanSpace.single i 1))) = 0}).Nonempty :=
      ((Set.Ioo_infinite hab).sdiff hZ_fin).nonempty
    obtain ⟨t₀, ht₀_ab, ht₀_nZ⟩ := hdiff_inf
    have ht₀_PT : t₀ ∈ Ioo 0 P.T := ⟨by linarith [ha0, ht₀_ab.1], by linarith [hbT, ht₀_ab.2]⟩
    have hsw_ne : (P.B * G)ᵀ *ᵥ (NormedSpace.exp ((P.T - t₀) • P.Aᵀ) *ᵥ
        (fun i ↦ inner ℝ ν (P.rF.linear (EuclideanSpace.single i 1)) +
          p₀ * P.cF.linear (EuclideanSpace.single i 1))) ≠ 0 :=
      fun h0 ↦ ht₀_nZ ⟨Ioo_subset_Icc_self ht₀_PT, h0⟩
    have hu_ev : paramControlFun P.T N w.1 =ᶠ[𝓝 t₀] fun _ ↦ w.1 k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_ab) fun _ hs ↦
        paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self hs)
    have hs_ev : paramSlackFun P.T N w.2 =ᶠ[𝓝 t₀] fun _ ↦ w.2 k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_ab) fun _ hs ↦
        paramSlackFun_eq_of_mem_Ico hP.T_pos hN k.2 w.2 (Ioo_subset_Ico_self hs)
    have hCG_t₀ : P.C * G = 0 ∨
        ∀ j : Fin m, (P.C *ᵥ (paramControlFun P.T N w.1 t₀).ofLp) j < P.d j := by
      rcases hCG with hCG0 | hC_lt
      · exact Or.inl hCG0
      · refine Or.inr fun j ↦ ?_
        rw [paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self ht₀_ab)]
        exact hC_lt k j
    have hloss := (hsat t₀ ht₀_PT (continuousAt_const.congr hu_ev.symm)
      (continuousAt_const.congr hs_ev.symm) hsw_ne hCG_t₀).1
    rwa [paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self ht₀_ab),
      paramSlackFun_eq_of_mem_Ico hP.T_pos hN k.2 w.2 (Ioo_subset_Ico_self ht₀_ab)] at hloss
  have h_all_eq : ∀ t : ℝ,
      P.kappa (paramControlFun P.T N w.1 t) = paramSlackFun P.T N w.2 t := fun t ↦ by
    obtain ⟨k, hk1, hk2⟩ := paramControlFun_and_paramSlackFun_apply_same_index' hN P.T w t
    rw [hk1, hk2, hk_eq k]
  refine ⟨hk_eq, fun t _ ↦ h_all_eq t, P.isOptimalControl_of_isRelaxedOptimal_of_ae_eq hP hopt
    (fun t ht ↦ ?_) (ae_of_all _ h_all_eq)⟩
  rw [h_all_eq t]; exact ((AnnularLinearOCP.isRelaxedFeasible_iff.mp hopt.1).2.2.2.2 t ht).1.1

end UnifiedRecovery

section FeedbackFriend

/-- For any feedback friend `(F, G)` satisfying `P.C * F = 0`, `P.C * G = 0`, and
`Matrix.stronglyControllableSubspaceEuclidean (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) =
P.stateSubspace`:
1. `P.stateSubspace` is `(P.A + P.B * F)`-invariant; and
2. `reachableSubmoduleEuclidean (P.A + P.B * F) (P.B * G) = P.stateSubspace`. -/
theorem feedback_invariance_and_reachable_of_friend {dx du dr m : ℕ}
    (P : AnnularLinearOCP dx du dr m)
    (F : Matrix (Fin du) (Fin dx) ℝ) (G : Matrix (Fin du) (Fin du) ℝ)
    (hCF : P.C * F = 0) (hCG : P.C * G = 0)
    (hfriend : Matrix.stronglyControllableSubspaceEuclidean
      (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) = P.stateSubspace) :
    (∀ x ∈ P.stateSubspace, WithLp.toLp 2 ((P.A + P.B * F) *ᵥ x.ofLp) ∈ P.stateSubspace) ∧
    Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule (P.A + P.B * F) (P.B * G)) = P.stateSubspace := by
  have hzero : Matrix.stronglyControllableSubspace (P.A + P.B * F) (P.B * G)
      (P.C * F) (P.C * G) = Matrix.reachableSubmodule (P.A + P.B * F) (P.B * G) := by
    rw [hCF, hCG, Matrix.stronglyControllableSubspace_zero_output]
  have hreach_eq :
      Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
        (Matrix.reachableSubmodule (P.A + P.B * F) (P.B * G)) = P.stateSubspace := by
    rw [← hfriend]
    change Submodule.map _ (Matrix.reachableSubmodule _ _) =
      Submodule.map _ (Matrix.stronglyControllableSubspace _ _ _ _)
    rw [hzero]
  refine ⟨fun x hx ↦ ?_, hreach_eq⟩
  have hx' : x.ofLp ∈ Matrix.stronglyControllableSubspace
      (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) := by
    rw [← Matrix.mem_stronglyControllableSubspaceEuclidean_iff, hfriend]
    exact hx
  have hstep := Matrix.stronglyReachableStepOp_stronglyControllableSubspace
    (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G)
  have hmem : (P.A + P.B * F) *ᵥ x.ofLp ∈
      Matrix.stronglyReachableStepOp (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G)
        (Matrix.stronglyControllableSubspace (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G)) := by
    rw [Matrix.mem_stronglyReachableStepOp_iff]
    refine ⟨x.ofLp, hx', 0, by simp [hCF, hCG], by simp⟩
  rw [hstep] at hmem
  rw [← hfriend, Matrix.mem_stronglyControllableSubspaceEuclidean_iff]
  exact hmem

/-- Real-analytic switching nonvanishing for arbitrary analytic adjoint trajectories `p`:
if `p : ℝ → Fin dx → ℝ` is real-analytic on `ℝ` and `(B * G)ᵀ *ᵥ p` does not vanish identically
on `ℝ`, then `{t ∈ Icc a b | (B * G)ᵀ *ᵥ p t = 0}` is finite. -/
theorem finite_zeros_analytic_switching {dx du : ℕ}
    (B : Matrix (Fin dx) (Fin du) ℝ) (G : Matrix (Fin du) (Fin du) ℝ)
    {p : ℝ → (Fin dx → ℝ)} (hp_an : AnalyticOnNhd ℝ p Set.univ)
    (hp_nontriv : ∃ t : ℝ, (B * G)ᵀ *ᵥ p t ≠ 0) (a b : ℝ) :
    ({t ∈ Set.Icc a b | (B * G)ᵀ *ᵥ p t = 0}).Finite := by
  let f : ℝ → (Fin du → ℝ) := fun t ↦ (B * G)ᵀ *ᵥ p t
  let L : (Fin dx → ℝ) →L[ℝ] (Fin du → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (B * G)ᵀ *ᵥ v
        map_add' := fun _ _ ↦ Matrix.mulVec_add _ _ _
        map_smul' := fun _ _ ↦ Matrix.mulVec_smul _ _ _ }
  have hf_an : AnalyticOnNhd ℝ f Set.univ := fun t ht ↦
    (L.analyticAt _).comp (hp_an t ht)
  rcases hf_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hne
  · obtain ⟨t₀, ht₀⟩ := hp_nontriv
    exact False.elim (ht₀ (hzero (Set.mem_univ t₀)))
  · have hcod : {t : ℝ | f t ≠ 0} ∈ Filter.codiscreteWithin (Set.Icc a b) :=
      Filter.codiscreteWithin_mono (Set.subset_univ (Set.Icc a b)) hne
    have hfin : (Set.Icc a b \ {t : ℝ | f t ≠ 0}).Finite :=
      isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hcod
    have heq : {t ∈ Set.Icc a b | f t = 0} = Set.Icc a b \ {t : ℝ | f t ≠ 0} := by
      ext t; simp
    simpa only [f] using heq ▸ hfin

/-- Under feedback-friend hypotheses `P.C * F = 0`, `P.C * G = 0`, and
`stronglyControllableSubspaceEuclidean (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) =
P.stateSubspace`, if a state-constrained adjoint `(p, μ)` satisfies
`-p'(t) = P.Aᵀ *ᵥ p t + μ t` with `μ t ∈ P.stateSubspace^⊥` on an open interval `Ioo a b`,
and both `(P.B * F)ᵀ *ᵥ p t = 0` and `(P.B * G)ᵀ *ᵥ p t = 0` identically on `Ioo a b`, then
`p(t)` annihilates `P.stateSubspace` on `Ioo a b`. -/
theorem stateSubspace_orthogonal_adjoint_of_switching_zero {dx du dr m : ℕ}
    (P : AnnularLinearOCP dx du dr m)
    (F : Matrix (Fin du) (Fin dx) ℝ) (G : Matrix (Fin du) (Fin du) ℝ)
    (hCF : P.C * F = 0) (hCG : P.C * G = 0)
    (hfriend : Matrix.stronglyControllableSubspaceEuclidean
      (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) = P.stateSubspace)
    {a b : ℝ} {p μ : ℝ → (Fin dx → ℝ)}
    (hadj : ∀ t ∈ Ioo a b, HasDerivAt p (-P.Aᵀ *ᵥ p t - μ t) t ∧
      (∀ x ∈ P.stateSubspace, inner ℝ x (WithLp.toLp 2 (μ t)) = 0))
    (hBF : ∀ t ∈ Ioo a b, (P.B * F)ᵀ *ᵥ p t = 0)
    (hBG : ∀ t ∈ Ioo a b, (P.B * G)ᵀ *ᵥ p t = 0) :
    ∀ t ∈ Ioo a b, ∀ x ∈ P.stateSubspace, x.ofLp ⬝ᵥ p t = 0 := by
  obtain ⟨_, hreach⟩ := feedback_invariance_and_reachable_of_friend P F G hCF hCG hfriend
  let A_F : Matrix (Fin dx) (Fin dx) ℝ := P.A + P.B * F
  let B_G : Matrix (Fin dx) (Fin du) ℝ := P.B * G
  have hiter : ∀ k : ℕ, ∀ (v : Fin du → ℝ), ∀ t ∈ Ioo a b,
      ((A_F ^ k * B_G) *ᵥ v) ⬝ᵥ p t = 0 := by
    intro k
    induction k with
    | zero =>
        intro v t ht
        rw [pow_zero, Matrix.one_mul, dotProduct_comm, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hBG t ht, zero_dotProduct]
    | succ k ih =>
        intro v t ht
        let z : Fin dx → ℝ := (A_F ^ k * B_G) *ᵥ v
        have hz_reach : z ∈ Matrix.reachableSubmodule A_F B_G :=
          Matrix.pow_mul_mulVec_mem_reachableSubmodule A_F B_G k v
        have hz_sub : WithLp.toLp 2 z ∈ P.stateSubspace := by
          rw [← hreach]
          exact Submodule.mem_map_of_mem hz_reach
        let φ : ℝ → ℝ := fun s ↦ z ⬝ᵥ p s
        let Lz : (Fin dx → ℝ) →L[ℝ] ℝ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun y ↦ z ⬝ᵥ y
              map_add' := fun _ _ ↦ dotProduct_add _ _ _
              map_smul' := fun _ _ ↦ dotProduct_smul _ _ _ }
        have hderiv1 : HasDerivAt φ (z ⬝ᵥ (-P.Aᵀ *ᵥ p t - μ t)) t :=
          Lz.hasFDerivAt.comp_hasDerivAt t (hadj t ht).1
        have hev0 : φ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ih v s hs
        have hderiv0 : HasDerivAt φ 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev0
        have hsum0 : z ⬝ᵥ (-P.Aᵀ *ᵥ p t - μ t) = 0 := hderiv1.unique hderiv0
        have hz_μ : z ⬝ᵥ μ t = 0 := by
          have hinner := (hadj t ht).2 (WithLp.toLp 2 z) hz_sub
          simpa [PiLp.inner_apply, dotProduct, mul_comm] using hinner
        have hz_A : (P.A *ᵥ z) ⬝ᵥ p t = 0 := by
          have h1 : z ⬝ᵥ (-P.Aᵀ *ᵥ p t - μ t) =
              -(z ⬝ᵥ (P.Aᵀ *ᵥ p t)) - z ⬝ᵥ μ t := by
            simp [dotProduct_sub, dotProduct_neg, Matrix.neg_mulVec]
          rw [h1, hz_μ, sub_zero, neg_eq_zero] at hsum0
          rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose] at hsum0
        have hz_BF : ((P.B * F) *ᵥ z) ⬝ᵥ p t = 0 := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hBF t ht, zero_dotProduct]
        have hstep : (A_F ^ (k + 1) * B_G) *ᵥ v = A_F *ᵥ z := by
          rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [hstep]
        change ((P.A + P.B * F) *ᵥ z) ⬝ᵥ p t = 0
        rw [Matrix.add_mulVec, add_dotProduct, hz_A, hz_BF, add_zero]
  intro t ht x hx
  have hx_reach : x.ofLp ∈ Matrix.reachableSubmodule A_F B_G := by
    have hx' : x ∈ Submodule.map (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toLinearMap
        (Matrix.reachableSubmodule A_F B_G) := by
      rwa [hreach]
    obtain ⟨y, hy, hyx⟩ := hx'
    have hy_eq : y = x.ofLp := congrArg WithLp.ofLp hyx
    rwa [← hy_eq]
  have hle : Matrix.reachableSubmodule A_F B_G ≤
      LinearMap.ker (LinearMap.mk₂ ℝ (fun u v : Fin dx → ℝ ↦ u ⬝ᵥ v)
        (fun _ _ _ ↦ add_dotProduct _ _ _)
        (fun _ _ _ ↦ smul_dotProduct _ _ _)
        (fun _ _ _ ↦ dotProduct_add _ _ _)
        (fun _ _ _ ↦ dotProduct_smul _ _ _) (p t)) := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.mk₂_apply, dotProduct_comm]
    exact hiter k v t ht
  rw [dotProduct_comm]
  exact hle hx_reach

/-- **Repaired Theorem 2.2 (Feedback-Friend `F ≠ 0` State-Constrained Form)**:
for arbitrary regular `P`, feedback friend `(F, G)` (`F ≠ 0` allowed) satisfying
`P.C * F = 0`, `P.C * G = 0`, and
`stronglyControllableSubspaceEuclidean (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) =
P.stateSubspace`, arbitrary `P.rF`, `P.kappa`, `P.c`, `P.cF`, and a state-constrained Pontryagin
adjoint `(p₀, p, μ)` satisfying `-p'(t) = P.Aᵀ *ᵥ p t + μ t` (`μ t ∈ P.stateSubspace^⊥`),
transversality `p(t)|_𝕏 ≠ 0` on `(0, P.T)`, and full-control Hamiltonian minimization on `Ω̂` at
interior joint continuity points:
1. Boundary saturation `P.kappa (u_star t₀) = s_star t₀` holds at **every** interior joint
   continuity point `t₀ ∈ Ioo 0 P.T` (switching nonvanishing is derived from `F`, `G`, `hfriend`,
   `hadj`, and `htrans`); and
2. Finite-set `G`-coset modification at the finitely many discontinuities yields an admissible
   control `u_feas` with `P.IsFeasibleControl x0 u_feas`, `P.kappa (u_feas t) = s_star t`
   everywhere, identical cost, and `P.IsOptimalControl x0 u_feas` whenever `(u_star, s_star)` is
   relaxed-optimal. -/
theorem lossless_convexification_of_feedback_friend_transversality
    {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (F : Matrix (Fin du) (Fin dx) ℝ) (G : Matrix (Fin du) (Fin du) ℝ)
    (hCF : P.C * F = 0) (hCG : P.C * G = 0)
    (hfriend : Matrix.stronglyControllableSubspaceEuclidean
      (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) = P.stateSubspace)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} (hfeas_star : P.IsRelaxedFeasible x0 u_star s_star)
    (p₀ : ℝ) (p μ : ℝ → (Fin dx → ℝ))
    (hadj : ∀ t ∈ Ioo 0 P.T, HasDerivAt p (-P.Aᵀ *ᵥ p t - μ t) t ∧
      (∀ x ∈ P.stateSubspace, inner ℝ x (WithLp.toLp 2 (μ t)) = 0))
    (htrans : ∀ t ∈ Ioo 0 P.T, ∃ x ∈ P.stateSubspace, x.ofLp ⬝ᵥ p t ≠ 0)
    (hmin : ∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
      IsMinOn (fun q : EuclideanSpace ℝ (Fin du) × ℝ ↦
          inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ p t₀)) q.1 + p₀ * P.c q.2)
        { q : EuclideanSpace ℝ (Fin du) × ℝ |
          P.kappa q.1 ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 ∧
            ∀ j : Fin m, (P.C *ᵥ q.1.ofLp) j ≤ P.d j }
        (u_star t₀, s_star t₀)) :
    (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
      P.kappa (u_star t₀) = s_star t₀ ∧ u_star t₀ ∈ P.controlConstraintSet) ∧
    ∃ u_feas : ℝ → EuclideanSpace ℝ (Fin du),
      (∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
        u_feas t₀ = u_star t₀) ∧
      ({t ∈ Icc 0 P.T | u_feas t ≠ u_star t}).Finite ∧
      P.IsFeasibleControl x0 u_feas ∧
      (∀ t ∈ Icc 0 P.T, P.kappa (u_feas t) = s_star t) ∧
      P.ocpCost x0 u_feas = P.relaxedCost x0 u_star s_star ∧
      (P.IsRelaxedOptimal x0 u_star s_star → P.IsOptimalControl x0 u_feas) := by
  have hsat : ∀ t₀ ∈ Ioo 0 P.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
      P.kappa (u_star t₀) = s_star t₀ ∧ u_star t₀ ∈ P.controlConstraintSet := by
    intro t₀ ht₀ hu_at hs_at
    have hpt := hfeas_star.2.2.2.2 t₀ (Ioo_subset_Icc_self ht₀)
    have hκ_eq : P.kappa (u_star t₀) = s_star t₀ := by
      by_contra hne
      have hκ_lt : P.kappa (u_star t₀) < s_star t₀ := lt_of_le_of_ne hpt.2.2 hne
      have hgap_cont : ContinuousAt (fun t ↦ s_star t - P.kappa (u_star t)) t₀ :=
        hs_at.sub (hP.continuous_kappa.continuousAt.comp hu_at)
      have hev_gap : ∀ᶠ t in 𝓝 t₀, P.kappa (u_star t) < s_star t ∧ t ∈ Ioo 0 P.T := by
        have h1 : ∀ᶠ t in 𝓝 t₀, 0 < s_star t - P.kappa (u_star t) :=
          hgap_cont.tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hκ_lt))
        exact (h1.mono fun _ h ↦ sub_pos.mp h).and (isOpen_Ioo.mem_nhds ht₀)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_gap
      obtain ⟨F_u, hFu_cont⟩ := hfeas_star.1.2
      obtain ⟨F_s, hFs_cont⟩ := hfeas_star.2.1.2
      let S_fin : Finset ℝ := F_u ∪ F_s
      have hU_inf : (Ioo (t₀ - δ) (t₀ + δ)).Infinite :=
        Set.Ioo_infinite (by linarith)
      obtain ⟨t₁, ht₁_ball, ht₁_nS⟩ := (hU_inf.sdiff S_fin.finite_toSet).nonempty
      have hopen_sub : IsOpen (Ioo (t₀ - δ) (t₀ + δ) \ (S_fin : Set ℝ)) :=
        isOpen_Ioo.sdiff S_fin.finite_toSet.isClosed
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_sub t₁ ⟨ht₁_ball, ht₁_nS⟩
      let a : ℝ := t₁ - r
      let b : ℝ := t₁ + r
      have hab : a < b := by dsimp [a, b]; linarith
      have hab_sub : Ioo a b ⊆ Ioo (t₀ - δ) (t₀ + δ) \ (S_fin : Set ℝ) := fun t ht ↦
        hr_sub (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hab_PT : Ioo a b ⊆ Ioo 0 P.T := fun t ht ↦ by
        have ht_U := (hab_sub ht).1
        exact (hδ (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [ht_U.1], by linarith [ht_U.2]⟩)).2
      have hker_on : ∀ t ∈ Ioo a b, ∀ w : Fin du → ℝ, P.C *ᵥ w = 0 →
          (P.Bᵀ *ᵥ p t) ⬝ᵥ w = 0 := by
        intro t ht w hCw
        have ht_PT : t ∈ Ioo 0 P.T := hab_PT ht
        have ht_U := (hab_sub ht).1
        have hlt_t : P.kappa (u_star t) < s_star t := (hδ (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [ht_U.1], by linarith [ht_U.2]⟩)).1
        have ht_nFu : t ∉ (F_u : Set ℝ) := fun h ↦
          (hab_sub ht).2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
        have ht_nFs : t ∉ (F_s : Set ℝ) := fun h ↦
          (hab_sub ht).2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))
        have hu_t : ContinuousAt u_star t := hFu_cont.continuousAt
          (Filter.mem_of_superset ((isOpen_Ioo.sdiff F_u.finite_toSet.isClosed).mem_nhds
            ⟨ht_PT, ht_nFu⟩) fun _ hs ↦ ⟨Ioo_subset_Icc_self hs.1, hs.2⟩)
        have hs_t : ContinuousAt s_star t := hFs_cont.continuousAt
          (Filter.mem_of_superset ((isOpen_Ioo.sdiff F_s.finite_toSet.isClosed).mem_nhds
            ⟨ht_PT, ht_nFs⟩) fun _ hs ↦ ⟨Ioo_subset_Icc_self hs.1, hs.2⟩)
        let g : EuclideanSpace ℝ (Fin du) := WithLp.toLp 2 w
        have hκ_ev : ∀ᶠ ε : ℝ in 𝓝 0, P.kappa (u_star t + ε • g) ≤ s_star t := by
          have hc : ContinuousAt (fun ε : ℝ ↦ P.kappa (u_star t + ε • g)) 0 :=
            hP.continuous_kappa.continuousAt.comp
              (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
          exact hc.tendsto.eventually (Iic_mem_nhds (by simpa using hlt_t))
        obtain ⟨rε, hrε_pos, hrε⟩ := Metric.eventually_nhds_iff.mp hκ_ev
        let ε : ℝ := rε / 2
        have hε_pos : 0 < ε := half_pos hrε_pos
        have hε_dist : dist ε 0 < rε := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith
        have hnε_dist : dist (-ε) 0 < rε := by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]; dsimp [ε]; linarith
        have hpt_t := hfeas_star.2.2.2.2 t (Ioo_subset_Icc_self ht_PT)
        have hC_shift : ∀ c : ℝ, ∀ j : Fin m, (P.C *ᵥ (u_star t + c • g).ofLp) j ≤ P.d j :=
          fun c j ↦ by
            simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
              g, hCw, smul_zero, add_zero]
            exact hpt_t.2.1 j
        have hmin_t := hmin t ht_PT hu_t hs_t
        have hle_pos := hmin_t (show (u_star t + ε • g, s_star t) ∈ _ from
          ⟨hrε hε_dist, hpt_t.1.1, hpt_t.1.2, hC_shift ε⟩)
        have hle_neg := hmin_t (show (u_star t + (-ε) • g, s_star t) ∈ _ from
          ⟨hrε hnε_dist, hpt_t.1.1, hpt_t.1.2, hC_shift (-ε)⟩)
        change inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ p t)) (u_star t) + p₀ * P.c (s_star t) ≤
          inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ p t)) (u_star t + ε • g) + p₀ * P.c (s_star t)
          at hle_pos
        change inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ p t)) (u_star t) + p₀ * P.c (s_star t) ≤
          inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ p t)) (u_star t + (-ε) • g) + p₀ * P.c (s_star t)
          at hle_neg
        rw [inner_add_right, inner_smul_right] at hle_pos hle_neg
        have hinner0 : inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ p t)) g = 0 := by nlinarith
        simpa [g, PiLp.inner_apply, dotProduct, mul_comm] using hinner0
      have hBF_zero : ∀ t ∈ Ioo a b, (P.B * F)ᵀ *ᵥ p t = 0 := fun t ht ↦ by
        ext i
        have hCw : P.C *ᵥ (F *ᵥ Pi.single i (1 : ℝ)) = 0 := by
          rw [Matrix.mulVec_mulVec, hCF, Matrix.zero_mulVec]
        have h0 := hker_on t ht (F *ᵥ Pi.single i 1) hCw
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          ← Matrix.transpose_mul] at h0
        simpa [dotProduct, Pi.single_apply] using h0
      have hBG_zero : ∀ t ∈ Ioo a b, (P.B * G)ᵀ *ᵥ p t = 0 := fun t ht ↦ by
        ext j
        have hCw : P.C *ᵥ (G *ᵥ Pi.single j (1 : ℝ)) = 0 := by
          rw [Matrix.mulVec_mulVec, hCG, Matrix.zero_mulVec]
        have h0 := hker_on t ht (G *ᵥ Pi.single j 1) hCw
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          ← Matrix.transpose_mul] at h0
        simpa [dotProduct, Pi.single_apply] using h0
      have horth := stateSubspace_orthogonal_adjoint_of_switching_zero P F G hCF hCG hfriend
        (fun t ht ↦ hadj t (hab_PT ht)) hBF_zero hBG_zero
      have ht_mid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
      obtain ⟨x, hx, hx_ne⟩ := htrans ((a + b) / 2) (hab_PT ht_mid)
      exact hx_ne (horth ((a + b) / 2) ht_mid x hx)
    exact ⟨hκ_eq, hκ_eq ▸ hpt.1.1, hκ_eq ▸ hpt.1.2, hpt.2.1⟩
  have hG_ne : G ≠ 0 := by
    intro hG0
    obtain ⟨_, hreach⟩ := feedback_invariance_and_reachable_of_friend P F G hCF hCG hfriend
    have hbot : Matrix.reachableSubmodule (P.A + P.B * F) (P.B * G) = ⊥ := by
      rw [Matrix.reachableSubmodule_def, eq_bot_iff]
      refine iSup_le fun k ↦ ?_
      rintro _ ⟨w, rfl⟩
      simp [hG0]
    have hsub_bot : P.stateSubspace = ⊥ := by
      rw [← hreach, hbot, Submodule.map_bot]
    have hmid : P.T / 2 ∈ Ioo 0 P.T := ⟨half_pos hP.T_pos, half_lt_self hP.T_pos⟩
    obtain ⟨x, hx, hx_ne⟩ := htrans (P.T / 2) hmid
    rw [hsub_bot, Submodule.mem_bot] at hx
    exact hx_ne (by simp [hx])
  obtain ⟨u_feas, hu_eq, hu_fin, hfeas_u, hu_κ, hcost_eq, hopt_u⟩ :=
    modify_finite_coset_feasible hP G hG_ne hCG hfeas_star Set.finite_empty
      fun t ht hu_at hs_at ↦ (hsat t ht.1 hu_at hs_at).1
  exact ⟨hsat, u_feas, fun t ht hu_at hs_at ↦ hu_eq t ⟨ht, Set.notMem_empty t⟩ hu_at hs_at,
    hu_fin, hfeas_u, hu_κ, hcost_eq, hopt_u⟩

/-- Piecewise-constant digital control corollary for
`lossless_convexification_of_feedback_friend_transversality`: handles nonzero `F ≠ 0`, proper
`P.stateSubspace ≠ ⊤`, nontrivial `P.rF ≠ 0`, `P.C ≠ 0`, and general `P.kappa`, `P.c`, `P.cF`. -/
theorem isOptimalControl_paramControlFun_of_feedback_friend_transversality
    {dx du dr m N : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (F : Matrix (Fin du) (Fin dx) ℝ) (G : Matrix (Fin du) (Fin du) ℝ)
    (hCF : P.C * F = 0) (hCG : P.C * G = 0)
    (hfriend : Matrix.stronglyControllableSubspaceEuclidean
      (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) = P.stateSubspace)
    (hN : 0 < N) {x0 : EuclideanSpace ℝ (Fin dx)} {w : ParamSpace du N}
    (hopt : P.IsRelaxedOptimal x0 (paramControlFun P.T N w.1) (paramSlackFun P.T N w.2))
    (p₀ : ℝ) (p μ : ℝ → (Fin dx → ℝ))
    (hadj : ∀ t ∈ Ioo 0 P.T, HasDerivAt p (-P.Aᵀ *ᵥ p t - μ t) t ∧
      (∀ x ∈ P.stateSubspace, inner ℝ x (WithLp.toLp 2 (μ t)) = 0))
    (htrans : ∀ t ∈ Ioo 0 P.T, ∃ x ∈ P.stateSubspace, x.ofLp ⬝ᵥ p t ≠ 0)
    (hmin : ∀ t₀ ∈ Ioo 0 P.T, ContinuousAt (paramControlFun P.T N w.1) t₀ →
      ContinuousAt (paramSlackFun P.T N w.2) t₀ →
      IsMinOn (fun q : EuclideanSpace ℝ (Fin du) × ℝ ↦
          inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ p t₀)) q.1 + p₀ * P.c q.2)
        { q : EuclideanSpace ℝ (Fin du) × ℝ |
          P.kappa q.1 ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 ∧
            ∀ j : Fin m, (P.C *ᵥ q.1.ofLp) j ≤ P.d j }
        (paramControlFun P.T N w.1 t₀, paramSlackFun P.T N w.2 t₀)) :
    (∀ k : Fin N, P.kappa (w.1 k) = w.2 k) ∧
    (∀ t ∈ Icc 0 P.T, P.kappa (paramControlFun P.T N w.1 t) = paramSlackFun P.T N w.2 t) ∧
    P.IsOptimalControl x0 (paramControlFun P.T N w.1) := by
  obtain ⟨hsat, _⟩ := lossless_convexification_of_feedback_friend_transversality
    hP F G hCF hCG hfriend hopt.1 p₀ p μ hadj htrans hmin
  have hk_eq : ∀ k : Fin N, P.kappa (w.1 k) = w.2 k := fun k ↦ by
    let a := Dynamics.timeGridNode 0 P.T N k.1
    let b := Dynamics.timeGridNode 0 P.T N (k.1 + 1)
    let t₀ := (a + b) / 2
    have hab : a < b := Dynamics.strictMono_timeGridNode hP.T_pos hN (Nat.lt_succ_self k.1)
    have ha0 : 0 ≤ a := by
      have h0 := Dynamics.monotone_timeGridNode hP.T_pos.le N (Nat.zero_le k.1)
      rwa [Dynamics.timeGridNode_zero] at h0
    have hbT : b ≤ P.T := by
      have hT := Dynamics.monotone_timeGridNode hP.T_pos.le N k.2
      rwa [Dynamics.timeGridNode_eq_right 0 P.T hN.ne'] at hT
    have ht₀_ab : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have ht₀_PT : t₀ ∈ Ioo 0 P.T := ⟨by linarith [ha0, ht₀_ab.1], by linarith [hbT, ht₀_ab.2]⟩
    have hu_ev : paramControlFun P.T N w.1 =ᶠ[𝓝 t₀] fun _ ↦ w.1 k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_ab) fun _ hs ↦
        paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self hs)
    have hs_ev : paramSlackFun P.T N w.2 =ᶠ[𝓝 t₀] fun _ ↦ w.2 k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_ab) fun _ hs ↦
        paramSlackFun_eq_of_mem_Ico hP.T_pos hN k.2 w.2 (Ioo_subset_Ico_self hs)
    have hloss := (hsat t₀ ht₀_PT (continuousAt_const.congr hu_ev.symm)
      (continuousAt_const.congr hs_ev.symm)).1
    rwa [paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self ht₀_ab),
      paramSlackFun_eq_of_mem_Ico hP.T_pos hN k.2 w.2 (Ioo_subset_Ico_self ht₀_ab)] at hloss
  have h_all_eq : ∀ t : ℝ,
      P.kappa (paramControlFun P.T N w.1 t) = paramSlackFun P.T N w.2 t := fun t ↦ by
    obtain ⟨k, hk1, hk2⟩ := paramControlFun_and_paramSlackFun_apply_same_index' hN P.T w t
    rw [hk1, hk2, hk_eq k]
  refine ⟨hk_eq, fun t _ ↦ h_all_eq t, P.isOptimalControl_of_isRelaxedOptimal_of_ae_eq hP hopt
    (fun t ht ↦ ?_) (ae_of_all _ h_all_eq)⟩
  rw [h_all_eq t]; exact ((AnnularLinearOCP.isRelaxedFeasible_iff.mp hopt.1).2.2.2.2 t ht).1.1

end FeedbackFriend

end Papers.arxiv_2607_12109
