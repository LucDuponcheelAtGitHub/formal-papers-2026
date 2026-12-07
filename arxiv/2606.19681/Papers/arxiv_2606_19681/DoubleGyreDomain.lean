module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzWellPosedness.GlobalExistence
public import Papers.arxiv_2606_19681.AnisotropicBenchmark
public import Papers.arxiv_2606_19681.Benchmarks
public import Papers.arxiv_2606_19681.SmallNoiseConsistency

import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Probability.StochasticDifferentialEquation.LipschitzWellPosedness.MomentBounds
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Untruncated Double-Gyre Domain Regularity, Trajectory Invariance, and SDE Consistency

Formalization of the untruncated double-gyre examples (Section 5.2 Example 2 and Section 5.3
Example 3, lines 785–910) of Shingyu Leung's preprint *A Moment-Based Eulerian Method for
Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows* (`arXiv:2606.19681v1`)
under the faithful domain-local Assumption 3.8 (`DomainSmoothSmallNoiseFlowData`,
`IsLocalDetTrajectory`, `HasLinearGrowthOn`) on the open double-gyre domain
`Ω = (0, 2) × (0, 1) ⊂ ℝ²`:

1. **Interior trajectory invariance** (`doubleGyreVel_trajectory_in_domain`,
   `hasDetTrajectoryInDomain_doubleGyre`): free-slip boundary tangency and backward Grönwall along
   the rectangle faces show that every deterministic trajectory starting in `doubleGyreDomain`
   remains strictly inside `doubleGyreDomain` on `[0, T]`.
2. **Untruncated domain regularity and global linear growth**:
   `domainSmoothSmallNoiseFlowData_doubleGyre_iso`,
   `domainSmoothSmallNoiseFlowData_doubleGyre_aniso`, `hasLinearGrowthOn_doubleGyre_iso`,
   `hasLinearGrowthOn_doubleGyre_aniso`, and `doubleGyreVel_lipschitzOn_ball`.
3. **Variational, characteristic covariance, and Example 3 pipeline equivalence**:
   `doubleGyreVel_variational_and_charCov_eq_trunc`, `posDef_charCovSol_doubleGyreVel_iso`,
   `posDef_charCovSol_doubleGyreVel_aniso`, and `exists_doubleGyreVel_aniso_pipeline_witness`.
4. **Global untruncated SDE realization and `O(ε)` moment-vFTLE consistency witnesses**:
   `exists_multiSDESolution_doubleGyreVel_iso`, `exists_multiSDESolution_doubleGyreVel_aniso`,
   `exists_doubleGyreVel_iso_consistency_witness`, and
   `exists_doubleGyreVel_aniso_consistency_witness`.

All results are proved under standard Lean axioms.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 3.5 (Assumption 3.8, Theorem 3.9, Corollary 3.10),
  Section 5.2 (Example 2), and Section 5.3 (Example 3).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ComplexOrder ENNReal InnerProductSpace Interval Matrix MatrixOrder
  Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Open Double-Gyre Domain and Interior Trajectory Invariance -/

section DomainInvariance

/-- The open double-gyre spatial domain `Ω = (0, 2) × (0, 1) ⊂ ℝ²` (Sections 5.2–5.3). -/
@[expose] def doubleGyreDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Ioo (0 : ℝ) 2 ∧ p 1 ∈ Ioo (0 : ℝ) 1}

/-- Unfolded definition of `doubleGyreDomain`. -/
theorem doubleGyreDomain_def :
    doubleGyreDomain =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo (0 : ℝ) 2 ∧ p 1 ∈ Ioo (0 : ℝ) 1} := rfl

/-- Membership characterization for `doubleGyreDomain`. -/
@[grind =]
theorem mem_doubleGyreDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ doubleGyreDomain ↔ p 0 ∈ Ioo (0 : ℝ) 2 ∧ p 1 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- `doubleGyreDomain` is an open subset of `ℝ²`. -/
theorem isOpen_doubleGyreDomain : IsOpen doubleGyreDomain := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

private lemma norm_lt_five_halves_of_mem_dgBox {p : EuclideanSpace ℝ (Fin 2)}
    (hx : p 0 ∈ Icc (0 : ℝ) 2) (hy : p 1 ∈ Icc (0 : ℝ) 1) : ‖p‖ < 5 / 2 := by
  have hsq : ‖p‖ ^ 2 ≤ 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hx2 : p 0 ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hy2 : p 1 ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    linarith
  nlinarith [norm_nonneg p]

private lemma norm_fin2_le_sum_abs (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (v 0), ← sq_abs (v 1)]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]

private lemma eq_zero_of_backward_gronwall {φ φ' : ℝ → ℝ} {t₁ K : ℝ}
    (ht₁ : 0 < t₁) (hK : 0 ≤ K)
    (hφ_cont : ContinuousOn φ (Icc 0 t₁))
    (hφ'_cont : ContinuousOn φ' (Icc 0 t₁))
    (hφ_int : ∀ t ∈ Icc 0 t₁, φ t = φ 0 + ∫ s in (0 : ℝ)..t, φ' s)
    (hφ_bound : ∀ t ∈ Icc 0 t₁, |φ' t| ≤ K * |φ t|)
    (hφ_end : φ t₁ = 0) : φ 0 = 0 := by
  let ψ : ℝ → ℝ := fun τ ↦ |φ (t₁ - τ)|
  have hmap : ∀ τ ∈ Icc 0 t₁, t₁ - τ ∈ Icc 0 t₁ := fun τ hτ ↦
    ⟨sub_nonneg.mpr hτ.2, sub_le_self t₁ hτ.1⟩
  have hψ_cont : ContinuousOn ψ (Icc 0 t₁) :=
    (hφ_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).abs
  have hφ'_ii : IntervalIntegrable φ' volume 0 t₁ :=
    hφ'_cont.intervalIntegrable_of_Icc ht₁.le
  have hψ_ineq : ∀ τ ∈ Icc 0 t₁, ψ τ ≤ 0 + K * ∫ v in (0 : ℝ)..τ, ψ v := by
    intro τ hτ
    let s : ℝ := t₁ - τ
    have hs : s ∈ Icc 0 t₁ := hmap τ hτ
    have hsub : φ t₁ - φ s = ∫ r in s..t₁, φ' r := by
      rw [hφ_int t₁ ⟨ht₁.le, le_rfl⟩, hφ_int s hs]
      have hsub_eq : (φ 0 + ∫ r in (0 : ℝ)..t₁, φ' r) - (φ 0 + ∫ r in (0 : ℝ)..s, φ' r) =
          (∫ r in (0 : ℝ)..t₁, φ' r) - ∫ r in (0 : ℝ)..s, φ' r := by ring
      rw [hsub_eq]
      have hsub_ii : IntervalIntegrable φ' volume 0 s :=
        hφ'_ii.mono_set (by
          rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le ht₁.le]
          exact Set.Icc_subset_Icc_right hs.2)
      exact intervalIntegral.integral_interval_sub_left hφ'_ii hsub_ii
    have hs_le : s ≤ t₁ := hs.2
    have hKψ_ii : IntervalIntegrable (fun r ↦ K * |φ r|) volume s t₁ :=
      ((hφ_cont.abs.const_mul K).mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs_le
    have hφ'_ii_s : IntervalIntegrable φ' volume s t₁ :=
      hφ'_ii.mono_set (by
        rw [Set.uIcc_of_le hs_le, Set.uIcc_of_le ht₁.le]
        exact Set.Icc_subset_Icc_left hs.1)
    have habs : ψ τ ≤ ∫ r in s..t₁, K * |φ r| := by
      calc ψ τ = |-(φ t₁ - φ s)| := by simp [ψ, s, hφ_end]
        _ = |∫ r in s..t₁, φ' r| := by rw [abs_neg, hsub]
        _ ≤ ∫ r in s..t₁, ‖φ' r‖ := by
            rw [← Real.norm_eq_abs]
            exact intervalIntegral.norm_integral_le_integral_norm hs_le
        _ ≤ ∫ r in s..t₁, K * |φ r| := by
            refine intervalIntegral.integral_mono_on hs_le hφ'_ii_s.norm hKψ_ii fun r hr ↦ ?_
            rw [Real.norm_eq_abs]
            exact hφ_bound r ⟨hs.1.trans hr.1, hr.2⟩
    have hchg : (∫ r in s..t₁, K * |φ r|) = K * ∫ v in (0 : ℝ)..τ, ψ v := by
      have h1 : (∫ v in (0 : ℝ)..τ, ψ v) = ∫ r in (t₁ - τ)..t₁, |φ r| := by
        simpa only [ψ, sub_zero] using
          intervalIntegral.integral_comp_sub_left (fun r ↦ |φ r|) t₁ (a := 0) (b := τ)
      rw [intervalIntegral.integral_const_mul, ← h1]
    linarith [habs, hchg]
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont hK hψ_ineq t₁ ⟨ht₁.le, le_rfl⟩
  have h0 : |φ 0| ≤ 0 := by simpa [ψ] using hgr
  exact abs_nonpos_iff.mp h0

private lemma dg_face_contradiction {A eg ω t₁ K : ℝ} (ht₁ : 0 < t₁) (hK : 0 ≤ K)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (hu_cont : Continuous (uncurry u))
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_cont : ContinuousOn γ (Icc 0 t₁))
    (hγ_int : ∀ t ∈ Icc 0 t₁, γ t = γ 0 + ∫ s in (0 : ℝ)..t, u (γ s) s)
    (hu_lip : ∀ τ ∈ Icc 0 t₁, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    {k : Fin 2} {c : ℝ}
    (hproj_box : ∀ t ∈ Icc 0 t₁, ∃ p : EuclideanSpace ℝ (Fin 2),
      p 0 ∈ Icc (0 : ℝ) 2 ∧ p 1 ∈ Icc (0 : ℝ) 1 ∧
      ‖γ t - p‖ = |γ t k - c| ∧ doubleGyreVel A eg ω p t k = 0 ∧
      u p t = doubleGyreVel A eg ω p t)
    (hγ_end : γ t₁ k = c) : γ 0 k = c := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj k
  let φ : ℝ → ℝ := fun t ↦ γ t k - c
  let φ' : ℝ → ℝ := fun t ↦ u (γ t) t k
  have hφ_cont : ContinuousOn φ (Icc 0 t₁) :=
    (L.continuous.comp_continuousOn hγ_cont).sub continuousOn_const
  have hpair : ContinuousOn (fun t : ℝ ↦ (γ t, t)) (Icc 0 t₁) :=
    hγ_cont.prodMk continuousOn_id
  have huγ_cont : ContinuousOn (fun t ↦ u (γ t) t) (Icc 0 t₁) :=
    hu_cont.continuousOn.comp hpair fun _ _ ↦ mem_univ _
  have hφ'_cont : ContinuousOn φ' (Icc 0 t₁) := L.continuous.comp_continuousOn huγ_cont
  have hφ_int : ∀ t ∈ Icc 0 t₁, φ t = φ 0 + ∫ s in (0 : ℝ)..t, φ' s := fun t ht ↦ by
    have hii : IntervalIntegrable (fun s ↦ u (γ s) s) volume 0 t :=
      (huγ_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hcomm : ∫ s in (0 : ℝ)..t, L (u (γ s) s) = L (∫ s in (0 : ℝ)..t, u (γ s) s) :=
      L.intervalIntegral_comp_comm hii
    have hproj := congr_arg L (hγ_int t ht)
    rw [map_add, ← hcomm] at hproj
    change γ t k = γ 0 k + ∫ s in (0 : ℝ)..t, u (γ s) s k at hproj
    dsimp only [φ, φ']
    rw [hproj]
    ring
  have hφ_bound : ∀ t ∈ Icc 0 t₁, |φ' t| ≤ K * |φ t| := fun t ht ↦ by
    obtain ⟨p, _, _, hnorm_eq, hvel_p, heq_p⟩ := hproj_box t ht
    have hsub : |φ' t| = |u (γ t) t k - u p t k| := by
      dsimp only [φ']; rw [heq_p, hvel_p, sub_zero]
    rw [hsub]
    calc |u (γ t) t k - u p t k|
        ≤ ‖u (γ t) t - u p t‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (u (γ t) t - u p t) k
      _ ≤ K * ‖γ t - p‖ := hu_lip t ht (γ t) p
      _ = K * |φ t| := by rw [hnorm_eq]
  have hφ0 := eq_zero_of_backward_gronwall ht₁ hK hφ_cont hφ'_cont hφ_int hφ_bound
    (by simp [φ, hγ_end])
  exact sub_eq_zero.mp hφ0

/-- **Interior trajectory invariance for the untruncated double-gyre flow**: for any `A, eg, ω`,
any `0 ≤ T`, and any interior starting point `x₀ ∈ doubleGyreDomain = (0, 2) × (0, 1)`, the
trajectory `γ := detFlow (doubleGyreVelTrunc A eg ω) 0 T 0 x₀` remains strictly inside
`doubleGyreDomain` for all `t ∈ [0, T]` and solves the untruncated `doubleGyreVel` integral
equation (`IsLocalDetTrajectory doubleGyreDomain (doubleGyreVel A eg ω) T x₀ γ`). -/
theorem doubleGyreVel_trajectory_in_domain (A eg ω : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreDomain) :
    let γ := detFlow (doubleGyreVelTrunc A eg ω) 0 T 0 x₀
    (∀ t ∈ Icc 0 T, γ t ∈ doubleGyreDomain) ∧
      IsLocalDetTrajectory doubleGyreDomain (doubleGyreVel A eg ω) T x₀ γ := by
  intro γ
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨huT_cont, _, K, hK_nn, huT_lip⟩ := doubleGyreVelTrunc_regularity A eg ω 0 T
  have hγ_cont : ContinuousOn γ (Icc 0 T) := continuousOn_detFlow ht₀ huT_cont huT_lip x₀
  have hγ0 : γ 0 = x₀ := detFlow_init (doubleGyreVelTrunc A eg ω) ht₀ x₀
  have hγ0_0 : γ 0 0 = x₀ 0 := congrArg (fun v ↦ v 0) hγ0
  have hγ0_1 : γ 0 1 = x₀ 1 := congrArg (fun v ↦ v 1) hγ0
  have hmem : ∀ t ∈ Icc 0 T, γ t ∈ doubleGyreDomain := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Icc 0 T | γ t ∉ doubleGyreDomain}
    have hS_ne : S.Nonempty := hnot
    have hS_closed : IsClosed S :=
      hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_doubleGyreDomain.isClosed_compl
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_icc : t₁ ∈ Icc 0 T := ht₁_mem.1
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_icc.1 with h0 | hpos
      · exfalso; apply ht₁_mem.2; rw [← h0, hγ0]; exact hx₀
      · exact hpos
    have hIco_mem : ∀ s ∈ Ico 0 t₁, γ s ∈ doubleGyreDomain := fun s hs ↦ by
      by_contra hns
      have hs_S : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁_icc.2⟩, hns⟩
      exact hs.2.not_ge (csInf_le hS_bdd hs_S)
    have hbox : ∀ t ∈ Icc 0 t₁, γ t 0 ∈ Icc (0 : ℝ) 2 ∧ γ t 1 ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have ht1_cl : t₁ ∈ closure (Ico (0 : ℝ) t₁) := by
          rw [closure_Ico ht₁_pos.ne]; exact ⟨ht₁_pos.le, le_rfl⟩
        have hnhds : (𝓝[Ico (0 : ℝ) t₁] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht1_cl
        have htend : Tendsto γ (𝓝[Ico (0 : ℝ) t₁] t₁) (𝓝 (γ t₁)) :=
          (hγ_cont t₁ ht₁_icc).mono_left (nhdsWithin_mono t₁ fun s hs ↦
            ⟨hs.1, hs.2.le.trans ht₁_icc.2⟩)
        have hbox_closed : IsClosed {p : EuclideanSpace ℝ (Fin 2) |
            p 0 ∈ Icc (0 : ℝ) 2 ∧ p 1 ∈ Icc (0 : ℝ) 1} :=
          (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
            (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
        exact hbox_closed.mem_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦
          ⟨⟨(hIco_mem s hs).1.1.le, (hIco_mem s hs).1.2.le⟩,
           ⟨(hIco_mem s hs).2.1.le, (hIco_mem s hs).2.2.le⟩⟩)
      · exact ⟨⟨(hIco_mem t ⟨ht.1, hlt⟩).1.1.le, (hIco_mem t ⟨ht.1, hlt⟩).1.2.le⟩,
               ⟨(hIco_mem t ⟨ht.1, hlt⟩).2.1.le, (hIco_mem t ⟨ht.1, hlt⟩).2.2.le⟩⟩
    have hγ_int₁ : ∀ t ∈ Icc 0 t₁,
        γ t = γ 0 + ∫ s in (0 : ℝ)..t, doubleGyreVelTrunc A eg ω (γ s) s := fun t ht ↦ by
      simpa [hγ0] using detFlow_eq_integral ht₀ huT_cont huT_lip x₀
        ⟨ht.1, ht.2.trans ht₁_icc.2⟩
    have hu_lip₁ : ∀ τ ∈ Icc 0 t₁, ∀ x y,
        ‖doubleGyreVelTrunc A eg ω x τ - doubleGyreVelTrunc A eg ω y τ‖ ≤ K * ‖x - y‖ :=
      fun τ hτ x y ↦ huT_lip τ ⟨hτ.1, hτ.2.trans ht₁_icc.2⟩ x y
    have hbox_t₁ := hbox t₁ ⟨ht₁_pos.le, le_rfl⟩
    have hnot_dom := ht₁_mem.2
    rw [mem_doubleGyreDomain_iff] at hnot_dom hx₀
    have hcases : γ t₁ 0 = 0 ∨ γ t₁ 0 = 2 ∨ γ t₁ 1 = 0 ∨ γ t₁ 1 = 1 := by
      rcases eq_or_lt_of_le hbox_t₁.1.1 with h0 | h0'
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le hbox_t₁.1.2 with h2 | h2'
        · exact Or.inr (Or.inl h2)
        · rcases eq_or_lt_of_le hbox_t₁.2.1 with h10 | h10'
          · exact Or.inr (Or.inr (Or.inl h10.symm))
          · rcases eq_or_lt_of_le hbox_t₁.2.2 with h11 | h11'
            · exact Or.inr (Or.inr (Or.inr h11))
            · exact False.elim (hnot_dom ⟨⟨h0', h2'⟩, ⟨h10', h11'⟩⟩)
    have hu_cont_full : Continuous (uncurry (doubleGyreVelTrunc A eg ω)) :=
      (contDiff_uncurry_doubleGyreVelTrunc A eg ω 1).continuous
    rcases hcases with h0 | h2 | h10 | h11
    · have hzero := dg_face_contradiction ht₁_pos hK_nn (doubleGyreVelTrunc A eg ω) hu_cont_full
        (hγ_cont.mono (Icc_subset_Icc_right ht₁_icc.2)) hγ_int₁ hu_lip₁
        (k := 0) (c := 0) (fun t ht ↦ ⟨WithLp.toLp 2 ![0, γ t 1],
          ⟨le_rfl, by norm_num⟩, (hbox t ht).2,
          by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs],
          (doubleGyreVel_boundary_tangency A eg ω (γ t 0) (γ t 1) t).1,
          doubleGyreVelTrunc_eq_on_dgDomain (p := WithLp.toLp 2 ![0, γ t 1])
            (by simp) (by simpa using (hbox t ht).2) A eg ω t⟩) h0
      linarith [hγ0_0, hx₀.1.1]
    · have hzero := dg_face_contradiction ht₁_pos hK_nn (doubleGyreVelTrunc A eg ω) hu_cont_full
        (hγ_cont.mono (Icc_subset_Icc_right ht₁_icc.2)) hγ_int₁ hu_lip₁
        (k := 0) (c := 2) (fun t ht ↦ ⟨WithLp.toLp 2 ![2, γ t 1],
          ⟨by norm_num, le_rfl⟩, (hbox t ht).2,
          by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs],
          (doubleGyreVel_boundary_tangency A eg ω (γ t 0) (γ t 1) t).2.1,
          doubleGyreVelTrunc_eq_on_dgDomain (p := WithLp.toLp 2 ![2, γ t 1])
            (by simp) (by simpa using (hbox t ht).2) A eg ω t⟩) h2
      linarith [hγ0_0, hx₀.1.2]
    · have hzero := dg_face_contradiction ht₁_pos hK_nn (doubleGyreVelTrunc A eg ω) hu_cont_full
        (hγ_cont.mono (Icc_subset_Icc_right ht₁_icc.2)) hγ_int₁ hu_lip₁
        (k := 1) (c := 0) (fun t ht ↦ ⟨WithLp.toLp 2 ![γ t 0, 0],
          (hbox t ht).1, ⟨le_rfl, zero_le_one⟩,
          by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs],
          (doubleGyreVel_boundary_tangency A eg ω (γ t 0) (γ t 1) t).2.2.1,
          doubleGyreVelTrunc_eq_on_dgDomain (p := WithLp.toLp 2 ![γ t 0, 0])
            (by simpa using (hbox t ht).1) (by simp) A eg ω t⟩) h10
      linarith [hγ0_1, hx₀.2.1]
    · have hzero := dg_face_contradiction ht₁_pos hK_nn (doubleGyreVelTrunc A eg ω) hu_cont_full
        (hγ_cont.mono (Icc_subset_Icc_right ht₁_icc.2)) hγ_int₁ hu_lip₁
        (k := 1) (c := 1) (fun t ht ↦ ⟨WithLp.toLp 2 ![γ t 0, 1],
          (hbox t ht).1, ⟨zero_le_one, le_rfl⟩,
          by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs],
          (doubleGyreVel_boundary_tangency A eg ω (γ t 0) (γ t 1) t).2.2.2,
          doubleGyreVelTrunc_eq_on_dgDomain (p := WithLp.toLp 2 ![γ t 0, 1])
            (by simpa using (hbox t ht).1) (by simp) A eg ω t⟩) h11
      linarith [hγ0_1, hx₀.2.2]
  refine ⟨hmem, isLocalDetTrajectory_iff.mpr ⟨hT, hγ_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rw [isOpen_doubleGyreDomain.interior_eq]; exact hmem t ht
  · have hdet_eq := detFlow_eq_integral ht₀ huT_cont huT_lip x₀ ht
    dsimp only [γ]
    rw [hdet_eq]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 T := uIcc_subset_Icc ht₀ ht hs
    have hsm := hmem s hs_mem
    exact doubleGyreVelTrunc_eq_on_dgDomain ⟨hsm.1.1.le, hsm.1.2.le⟩
      ⟨hsm.2.1.le, hsm.2.2.le⟩ A eg ω s

/-- Every point `x₀ ∈ doubleGyreDomain` admits an interior deterministic trajectory on `[0, T]`
for the untruncated `doubleGyreVel`. -/
theorem hasDetTrajectoryInDomain_doubleGyre (A eg ω : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreDomain) :
    HasDetTrajectoryInDomain doubleGyreDomain (doubleGyreVel A eg ω) T x₀ :=
  hasDetTrajectoryInDomain_iff.mpr
    ⟨detFlow (doubleGyreVelTrunc A eg ω) 0 T 0 x₀,
      (doubleGyreVel_trajectory_in_domain A eg ω hT hx₀).2⟩

end DomainInvariance

/-! ### 2. Untruncated Regularity, Linear Growth, and Local Lipschitz Bounds -/

section UntruncatedRegularity

/-- Global joint continuity of the first spatial Fréchet derivative of `doubleGyreVel`. -/
theorem doubleGyreVel_fderiv_continuous (A eg ω : ℝ) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun x ↦ doubleGyreVel A eg ω x p.1) p.2 := by
  let u := doubleGyreVel A eg ω
  have hu2 : ContDiff ℝ 2 (uncurry u) := contDiff_uncurry_doubleGyreVel A eg ω 2
  let inlCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  let compInl := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) × ℝ) (EuclideanSpace ℝ (Fin 2))).flip inlCLM
  have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) =
      fun p ↦ compInl (fderiv ℝ (uncurry u) (p.2, p.1)) := by
    funext p
    have hinl : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w, p.1)) inlCLM p.2 :=
      (hasFDerivAt_id p.2).prodMk (hasFDerivAt_const p.1 p.2)
    exact (((hu2.differentiable (by decide)) (p.2, p.1)).hasFDerivAt.comp p.2 hinl).fderiv
  rw [hfn]
  have hDf_cont : Continuous (fderiv ℝ (uncurry u)) :=
    hu2.continuous_fderiv (by decide : (2 : WithTop ℕ∞) ≠ 0)
  exact compInl.continuous.comp (hDf_cont.comp (continuous_snd.prodMk continuous_fst))

/-- Global joint continuity of the second spatial Fréchet derivative of `doubleGyreVel`. -/
theorem doubleGyreVel_second_fderiv_continuous (A eg ω : ℝ) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ doubleGyreVel A eg ω w p.1) z) p.2 := by
  let u := doubleGyreVel A eg ω
  have hu3 : ContDiff ℝ 3 (uncurry u) := contDiff_uncurry_doubleGyreVel A eg ω 3
  let inlCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  let compInl := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) × ℝ) (EuclideanSpace ℝ (Fin 2))).flip inlCLM
  have hD2_eq : ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x =
        compInl.comp ((fderiv ℝ (fderiv ℝ (uncurry u)) (x, τ)).comp inlCLM) := fun τ x ↦ by
    have h1 : (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) =
        fun z ↦ compInl (fderiv ℝ (uncurry u) (z, τ)) := by
      funext z
      have hinl : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w, τ)) inlCLM z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const τ z)
      exact (((hu3.differentiable (by decide)) (z, τ)).hasFDerivAt.comp z hinl).fderiv
    rw [h1]
    have hDf_at : HasFDerivAt (fderiv ℝ (uncurry u))
        (fderiv ℝ (fderiv ℝ (uncurry u)) (x, τ)) (x, τ) :=
      ((hu3.fderiv_right (by decide)).differentiable one_ne_zero (x, τ)).hasFDerivAt
    have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z, τ)) inlCLM x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
    exact (compInl.hasFDerivAt.comp x (hDf_at.comp x hinl)).fderiv
  have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w p.1) z) p.2) =
      fun p ↦ compInl.comp ((fderiv ℝ (fderiv ℝ (uncurry u)) (p.2, p.1)).comp inlCLM) := by
    funext p; exact hD2_eq p.1 p.2
  rw [hfn]
  have hDf_cont : Continuous (fderiv ℝ (fderiv ℝ (uncurry u))) :=
    (hu3.fderiv_right (by decide)).continuous_fderiv one_ne_zero
  let postComp := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    ((EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) compInl
  let preInl := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) × ℝ)
    ((EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))).flip inlCLM
  exact postComp.continuous.comp
    (preInl.continuous.comp (hDf_cont.comp (continuous_snd.prodMk continuous_fst)))

private lemma exists_time_in_Icc_one_sin_eq (r : ℝ) :
    ∃ t ∈ Icc (0 : ℝ) 1, Real.sin (2 * Real.pi * t) = Real.sin r := by
  let f : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * t)
  have hf_cont : ContinuousOn f (Icc (1 / 4 : ℝ) (3 / 4)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hf1 : f (1 / 4) = 1 := by
    dsimp only [f]
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hf3 : f (3 / 4) = -1 := by
    dsimp only [f]
    rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi + Real.pi / 2 by ring,
      Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
    ring
  have hmem : Real.sin r ∈ Icc (f (3 / 4)) (f (1 / 4)) := by
    rw [hf1, hf3]; exact ⟨Real.neg_one_le_sin r, Real.sin_le_one r⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) hf_cont hmem
  exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hft⟩

private lemma abs_example3DiffSqrt_le_two (T_b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (i k : Fin 2) : |example3DiffSqrt T_b p τ i k| ≤ 2 := by
  have hsin_sq (u : ℝ) : Real.sin u ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one u)
  have hcos_sq (u : ℝ) : Real.cos u ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (Real.abs_cos_le_one u)
  have he1 : 0 ≤ example3Eig1 p ∧ example3Eig1 p ≤ 2 := by
    rw [example3Eig1_apply]
    have h01 : 0 ≤ Real.sin (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2 ∧
        Real.sin (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2 ≤ 1 :=
      ⟨by positivity, (mul_le_mul (hsin_sq _) (hsin_sq _)
        (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
    constructor <;> linarith
  have he2 : 0 ≤ example3Eig2 p ∧ example3Eig2 p ≤ 1 := by
    rw [example3Eig2_apply]
    have h01 : 0 ≤ Real.cos (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2 ∧
        Real.cos (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2 ≤ 1 :=
      ⟨by positivity, (mul_le_mul (hcos_sq _) (hsin_sq _)
        (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
    constructor <;> linarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hs1 : Real.sqrt (example3Eig1 p) ≤ 2 :=
    (Real.sqrt_le_sqrt (he1.2.trans (by norm_num : (2 : ℝ) ≤ 4))).trans_eq hsqrt4
  have hs2 : Real.sqrt (example3Eig2 p) ≤ 2 :=
    (Real.sqrt_le_sqrt (he2.2.trans (by norm_num : (1 : ℝ) ≤ 4))).trans_eq hsqrt4
  have hc : |Real.cos (example3Angle T_b p τ)| ≤ 1 := Real.abs_cos_le_one _
  have hs : |Real.sin (example3Angle T_b p τ)| ≤ 1 := Real.abs_sin_le_one _
  rw [example3DiffSqrt_apply]
  fin_cases i <;> fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_diagonal, rotMat2D_zero_zero,
      Matrix.cons_val_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hc hs1 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 2)
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_diagonal, rotMat2D_zero_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, abs_neg, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hs hs2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 2)
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_diagonal, rotMat2D_one_zero,
      Matrix.cons_val_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hs hs1 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 2)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_diagonal, rotMat2D_one_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hc hs2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 2)

private lemma example3DiffSqrt_global_lip (T_b : ℝ) :
    ∃ L_B : ℝ, 0 ≤ L_B ∧ ∀ τ : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 2), ∀ i k : Fin 2,
      |example3DiffSqrt T_b x τ i k - example3DiffSqrt T_b y τ i k| ≤ L_B * ‖x - y‖ := by
  obtain ⟨hglob⟩ := smoothSmallNoiseFlowData_doubleGyre_aniso 0 0 0 1
  refine ⟨hglob.LB, hglob.LB_nonneg, fun τ x y i k ↦ ?_⟩
  obtain ⟨t, ht, hsin⟩ := exists_time_in_Icc_one_sin_eq (2 * Real.pi * τ / T_b)
  have hangle : ∀ p : EuclideanSpace ℝ (Fin 2), example3Angle T_b p τ = example3Angle 1 p t :=
    fun p ↦ by simp only [example3Angle_apply, div_one, hsin]
  have hdiff : ∀ p : EuclideanSpace ℝ (Fin 2),
      example3DiffSqrt T_b p τ = example3DiffSqrt 1 p t := fun p ↦ by
    simp only [example3DiffSqrt_apply, hangle p]
  rw [hdiff x, hdiff y]
  exact hglob.B_entry_lip t ht x y i k

private theorem domainSmoothSmallNoiseFlowData_doubleGyre_of_B
    (A eg ω T : ℝ) (B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hB_cont : ContinuousOn (uncurry B) (doubleGyreDomain ×ˢ Icc 0 T))
    (hB_lip : ∀ K ⊆ doubleGyreDomain, IsCompact K → ∃ L_B : ℝ, 0 ≤ L_B ∧
      ∀ τ ∈ Icc 0 T, ∀ x ∈ K, ∀ y ∈ K, ∀ i k, |B x τ i k - B y τ i k| ≤ L_B * ‖x - y‖) :
    Nonempty (DomainSmoothSmallNoiseFlowData 2 2 doubleGyreDomain (doubleGyreVel A eg ω) B T) :=
  ⟨{ Ω_open := isOpen_doubleGyreDomain
     u_continuousOn := (contDiff_uncurry_doubleGyreVel A eg ω 1).continuous.continuousOn
     u_contDiff_space := fun τ _ ↦ (contDiff_doubleGyreVel A eg ω τ 2).contDiffOn
     fderiv_u_continuousOn := (doubleGyreVel_fderiv_continuous A eg ω).continuousOn
     second_fderiv_u_loc_bound := fun K _ hK ↦ by
       obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
         (doubleGyreVel_second_fderiv_continuous A eg ω).norm.continuousOn (s := Icc 0 T ×ˢ K)
       refine ⟨max M₀ 0, le_max_right M₀ 0, fun x hx τ hτ ↦ ?_⟩
       exact (le_abs_self _).trans ((hM₀ (τ, x) ⟨hτ, hx⟩).trans (le_max_left M₀ 0))
     B_continuousOn := hB_cont
     B_loc_lip := hB_lip }⟩

/-- Domain-local Assumption 3.8 regularity (`DomainSmoothSmallNoiseFlowData`) for the
**untruncated** isotropic double-gyre flow (`B ≡ 1`) on `doubleGyreDomain`. -/
theorem domainSmoothSmallNoiseFlowData_doubleGyre_iso (A eg ω T : ℝ) :
    Nonempty (DomainSmoothSmallNoiseFlowData 2 2 doubleGyreDomain (doubleGyreVel A eg ω)
      (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) T) :=
  domainSmoothSmallNoiseFlowData_doubleGyre_of_B A eg ω T _ continuousOn_const
    fun _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ ↦ by simp⟩

/-- Domain-local Assumption 3.8 regularity (`DomainSmoothSmallNoiseFlowData`) for the
**untruncated** anisotropic double-gyre flow (`B = example3DiffSqrt T_b`) on `doubleGyreDomain`. -/
theorem domainSmoothSmallNoiseFlowData_doubleGyre_aniso (A eg ω T_b T : ℝ) :
    Nonempty (DomainSmoothSmallNoiseFlowData 2 2 doubleGyreDomain (doubleGyreVel A eg ω)
      (example3DiffSqrt T_b) T) := by
  obtain ⟨L_B, hL_nn, hL_lip⟩ := example3DiffSqrt_global_lip T_b
  exact domainSmoothSmallNoiseFlowData_doubleGyre_of_B A eg ω T (example3DiffSqrt T_b)
    (continuous_uncurry_example3DiffSqrt T_b).continuousOn
    fun _ _ _ ↦ ⟨L_B, hL_nn, fun τ _ x _ y _ i k ↦ hL_lip τ x y i k⟩

/-- Global linear drift growth bound for `doubleGyreVel A eg ω` on `ℝ² × ℝ`. -/
theorem norm_doubleGyreVel_le (A eg ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    ‖doubleGyreVel A eg ω x τ‖ ≤ (|A| * Real.pi * (2 + 2 * |eg|)) * (1 + ‖x‖) := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hc0 : |doubleGyreVel A eg ω x τ 0| ≤ |A| * Real.pi := by
    rw [doubleGyreVel_zero, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hpi]
    calc |A| * Real.pi * |Real.sin (Real.pi * dgPolyF eg ω (x 0) τ)| * |Real.cos (Real.pi * x 1)|
        ≤ |A| * Real.pi * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = |A| * Real.pi := by ring
  have hdx : |dgPolyFDerivX eg ω (x 0) τ| ≤ (1 + 2 * |eg|) * (1 + ‖x‖) := by
    rw [dgPolyFDerivX_def]
    have hx0 : |x 0| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x 0)
    have htri : |2 * eg * Real.sin (ω * τ) * x 0 + (1 - 2 * eg * Real.sin (ω * τ))| ≤
        |2 * eg * Real.sin (ω * τ) * x 0| + |1 - 2 * eg * Real.sin (ω * τ)| := abs_add_le _ _
    have h1 : |2 * eg * Real.sin (ω * τ) * x 0| ≤ 2 * |eg| * ‖x‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |eg| * |Real.sin (ω * τ)| * |x 0|
          ≤ 2 * |eg| * 1 * ‖x‖ := by gcongr; exact Real.abs_sin_le_one _
        _ = 2 * |eg| * ‖x‖ := by ring
    have h2 : |1 - 2 * eg * Real.sin (ω * τ)| ≤ 1 + 2 * |eg| := by
      refine (abs_sub 1 (2 * eg * Real.sin (ω * τ))).trans ?_
      rw [abs_one, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : 2 * |eg| * |Real.sin (ω * τ)| ≤ 2 * |eg| * 1 := by gcongr; exact Real.abs_sin_le_one _
      linarith
    have hsum : 2 * |eg| * ‖x‖ + (1 + 2 * |eg|) ≤ (1 + 2 * |eg|) * (1 + ‖x‖) := by
      nlinarith [norm_nonneg x, abs_nonneg eg]
    linarith
  have hc1 : |doubleGyreVel A eg ω x τ 1| ≤
      |A| * Real.pi * ((1 + 2 * |eg|) * (1 + ‖x‖)) := by
    rw [doubleGyreVel_one, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hpi]
    calc |A| * Real.pi * |dgPolyFDerivX eg ω (x 0) τ| *
            |Real.cos (Real.pi * dgPolyF eg ω (x 0) τ)| * |Real.sin (Real.pi * x 1)|
        ≤ |A| * Real.pi * ((1 + 2 * |eg|) * (1 + ‖x‖)) * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = |A| * Real.pi * ((1 + 2 * |eg|) * (1 + ‖x‖)) := by ring
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hc0' : |doubleGyreVel A eg ω x τ 0| ≤ |A| * Real.pi * (1 + ‖x‖) :=
    hc0.trans (le_mul_of_one_le_right (by positivity) h1x)
  exact (norm_fin2_le_sum_abs _).trans (by linarith [hc0', hc1])

/-- Global linear growth and diffusion boundedness (`HasLinearGrowthOn`) for the untruncated
isotropic double-gyre flow (`B ≡ 1`). -/
theorem hasLinearGrowthOn_doubleGyre_iso (A eg ω T : ℝ) :
    HasLinearGrowthOn (doubleGyreVel A eg ω)
      (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) T
      (max (|A| * Real.pi * (2 + 2 * |eg|)) 1) := by
  refine hasLinearGrowthOn_iff.mpr
    ⟨le_trans zero_le_one (le_max_right _ _), fun x _ _ ↦ ?_, fun _ _ _ i k ↦ ?_⟩
  · exact (norm_doubleGyreVel_le A eg ω x _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [norm_nonneg x]))
  · fin_cases i <;> fin_cases k <;> simp

/-- Global linear growth and diffusion boundedness (`HasLinearGrowthOn`) for the untruncated
anisotropic double-gyre flow (`B = example3DiffSqrt T_b`). -/
theorem hasLinearGrowthOn_doubleGyre_aniso (A eg ω T_b T : ℝ) :
    HasLinearGrowthOn (doubleGyreVel A eg ω) (example3DiffSqrt T_b) T
      (max (|A| * Real.pi * (2 + 2 * |eg|)) 2) := by
  refine hasLinearGrowthOn_iff.mpr
    ⟨le_trans (by norm_num) (le_max_right _ _), fun x _ _ ↦ ?_, fun x τ _ i k ↦ ?_⟩
  · exact (norm_doubleGyreVel_le A eg ω x _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [norm_nonneg x]))
  · exact (abs_example3DiffSqrt_le_two T_b x τ i k).trans (le_max_right _ _)

/-- Uniform spatial Lipschitz bound for the untruncated `doubleGyreVel A eg ω` on any ball
`closedBall 0 r` and compact time interval `[0, T]`. -/
theorem doubleGyreVel_lipschitzOn_ball (A eg ω : ℝ) {T r : ℝ} (_hT : 0 ≤ T) (_hr : 0 ≤ r) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ≤ r → ‖y‖ ≤ r → ‖doubleGyreVel A eg ω x τ - doubleGyreVel A eg ω y τ‖ ≤ L * ‖x - y‖ := by
  have hc_ball : IsCompact (Icc 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    isCompact_Icc.prod (isCompact_closedBall 0 r)
  obtain ⟨L₀, hL₀⟩ := hc_ball.exists_bound_of_continuousOn
    (doubleGyreVel_fderiv_continuous A eg ω).norm.continuousOn
  refine ⟨max L₀ 0, le_max_right L₀ 0, fun τ hτ x y hx hy ↦ ?_⟩
  have hdiff : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      DifferentiableAt ℝ (fun w ↦ doubleGyreVel A eg ω w τ) z := fun z _ ↦
    (contDiff_doubleGyreVel A eg ω τ 1).differentiable one_ne_zero z
  have hbound : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      ‖fderiv ℝ (fun w ↦ doubleGyreVel A eg ω w τ) z‖ ≤ max L₀ 0 := fun z hz ↦
    (le_abs_self _).trans ((hL₀ (τ, z) ⟨hτ, hz⟩).trans (le_max_left L₀ 0))
  have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun w ↦ doubleGyreVel A eg ω w τ) hdiff hbound
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) hy_mem hx_mem

end UntruncatedRegularity

/-! ### 3. Untruncated Variational, Characteristic Covariance, and Pipeline Equivalence -/

section UntruncatedCovariance

/-- **Exact equivalence on `doubleGyreDomain`**: for any `0 ≤ T`, any `x₀ ∈ doubleGyreDomain`, and
any diffusion matrix field `B`, `detFlow`, `variationalGen`, `variationalMat`, `charCovSol`, and
`charCovPullback` for the untruncated `doubleGyreVel A eg ω` coincide identically with those for
the truncated `doubleGyreVelTrunc A eg ω`. -/
theorem doubleGyreVel_variational_and_charCov_eq_trunc (A eg ω : ℝ)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreDomain) :
    let u := doubleGyreVel A eg ω
    let uT := doubleGyreVelTrunc A eg ω
    EqOn (detFlow u 0 T 0 x₀) (detFlow uT 0 T 0 x₀) (Icc 0 T) ∧
    variationalGen u 0 T hT 0 x₀ = variationalGen uT 0 T hT 0 x₀ ∧
    variationalMat u 0 T hT 0 x₀ = variationalMat uT 0 T hT 0 x₀ ∧
    EqOn (charCovSol u B 0 T hT 0 0 x₀) (charCovSol uT B 0 T hT 0 0 x₀) (Icc 0 T) ∧
    charCovPullback (eulerianCovField u B 0 T hT 0 (fun _ ↦ 0)) u 0 T 0 T x₀ =
      charCovPullback (eulerianCovField uT B 0 T hT 0 (fun _ ↦ 0)) uT 0 T 0 T x₀ := by
  intro u uT
  let γ := detFlow uT 0 T 0 x₀
  obtain ⟨hmem, hloc⟩ := doubleGyreVel_trajectory_in_domain A eg ω hT hx₀
  obtain ⟨_, hγ_cont, _, hγ_int⟩ := isLocalDetTrajectory_iff.mp hloc
  obtain ⟨huT_cont, _, K, hK_nn, huT_lip⟩ := doubleGyreVelTrunc_regularity A eg ω 0 T
  have hagree : ∀ t ∈ Icc 0 T, ∀ z ∈ Metric.closedBall (γ t) (1 / 2), u z t = uT z t := by
    intro t ht z hz
    have hmt := hmem t ht
    rw [mem_doubleGyreDomain_iff] at hmt
    have hγ_norm : ‖γ t‖ < 5 / 2 :=
      norm_lt_five_halves_of_mem_dgBox ⟨hmt.1.1.le, hmt.1.2.le⟩ ⟨hmt.2.1.le, hmt.2.2.le⟩
    have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hzp : dist z (γ t) ≤ 1 / 2 := hz
      rw [dist_eq_norm] at hzp
      have : ‖z‖ ≤ ‖z - γ t‖ + ‖γ t‖ := norm_le_norm_sub_add z (γ t)
      linarith
    exact (doubleGyreVelTrunc_eq_of_mem_closedBall hz_ball A eg ω t).symm
  have hγ0 : γ 0 = x₀ := by
    have h0 := hγ_int 0 ⟨le_rfl, hT⟩
    simpa only [intervalIntegral.integral_same, add_zero] using h0
  have hγ_int' : ∀ t ∈ Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, u (γ s) s := by
    rw [hγ0]; exact hγ_int
  have hdet_0_raw := eq_detFlow_of_isLocalDetTrajectory_aux (by norm_num : (0 : ℝ) < 1 / 2)
    ⟨le_rfl, hT⟩ hK_nn huT_cont huT_lip hγ_cont hagree hγ_int'
  have hdet_0 : EqOn (detFlow u 0 T 0 x₀) γ (Icc 0 T) ∧
      EqOn (detFlow uT 0 T 0 x₀) γ (Icc 0 T) := by
    change EqOn (detFlow u 0 T 0 (γ 0)) γ (Icc 0 T) ∧
      EqOn (detFlow uT 0 T 0 (γ 0)) γ (Icc 0 T) at hdet_0_raw
    rwa [hγ0] at hdet_0_raw
  have hdet_eqOn : EqOn (detFlow u 0 T 0 x₀) (detFlow uT 0 T 0 x₀) (Icc 0 T) := fun t ht ↦
    (hdet_0.1 ht).trans (hdet_0.2 ht).symm
  have hdet_T_raw := eq_detFlow_of_isLocalDetTrajectory_aux (by norm_num : (0 : ℝ) < 1 / 2)
    ⟨hT, le_rfl⟩ hK_nn huT_cont huT_lip hγ_cont hagree hγ_int'
  have hdet_T : EqOn (detFlow u 0 T T (γ T)) γ (Icc 0 T) ∧
      EqOn (detFlow uT 0 T T (γ T)) γ (Icc 0 T) := hdet_T_raw
  have hbwd_u : backwardLabel u 0 T 0 T (γ T) = x₀ := by
    rw [backwardLabel_def, hdet_T.1 ⟨le_rfl, hT⟩, hγ0]
  have hbwd_uT : backwardLabel uT 0 T 0 T (γ T) = x₀ := by
    rw [backwardLabel_def, hdet_T.2 ⟨le_rfl, hT⟩, hγ0]
  have hvarGen : variationalGen u 0 T hT 0 x₀ = variationalGen uT 0 T hT 0 x₀ := by
    ext τ i j
    simp only [variationalGen_def]
    let s : ℝ := Set.projIcc 0 T hT τ
    have hs : s ∈ Icc 0 T := (Set.projIcc 0 T hT τ).2
    change jacMatrix (fun x ↦ u x s) (detFlow u 0 T 0 x₀ s) i j =
      jacMatrix (fun x ↦ uT x s) (detFlow uT 0 T 0 x₀ s) i j
    rw [hdet_0.1 hs, hdet_0.2 hs]
    have hev : (fun x ↦ u x s) =ᶠ[𝓝 (γ s)] (fun x ↦ uT x s) := by
      filter_upwards [Metric.ball_mem_nhds (γ s) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      exact hagree s hs z (Metric.ball_subset_closedBall hz)
    simp only [jacMatrix_def]; rw [hev.fderiv_eq]
  have hvarMat : variationalMat u 0 T hT 0 x₀ = variationalMat uT 0 T hT 0 x₀ := by
    ext t s i j; simp only [variationalMat_def, hvarGen]
  have hchar : EqOn (charCovSol u B 0 T hT 0 0 x₀) (charCovSol uT B 0 T hT 0 0 x₀) (Icc 0 T) := by
    intro t ht
    simp only [charCovSol_def, hvarMat]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hs
    rw [hdet_eqOn hs_mem]
  have hpb :
      charCovPullback (eulerianCovField u B 0 T hT 0 (fun _ ↦ 0)) u 0 T 0 T x₀ =
        charCovPullback (eulerianCovField uT B 0 T hT 0 (fun _ ↦ 0)) uT 0 T 0 T x₀ := by
    have hdet_u_T : detFlow u 0 T 0 x₀ T = γ T := hdet_0.1 ⟨hT, le_rfl⟩
    have hdet_uT_T : detFlow uT 0 T 0 x₀ T = γ T := hdet_0.2 ⟨hT, le_rfl⟩
    rw [charCovPullback_def, charCovPullback_def, eulerianCovField_def, eulerianCovField_def,
      hdet_u_T, hdet_uT_T, hbwd_u, hbwd_uT, hchar ⟨hT, le_rfl⟩]
  exact ⟨hdet_eqOn, hvarGen, hvarMat, hchar, hpb⟩

/-- Strict positive definiteness of `charCovSol` for the **untruncated** isotropic double-gyre flow
(`B ≡ 1`) from any `x₀ ∈ doubleGyreDomain` with `0 < T`. -/
theorem posDef_charCovSol_doubleGyreVel_iso (A eg ω : ℝ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreDomain) :
    (charCovSol (doubleGyreVel A eg ω) (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      0 T hT.le 0 0 x₀ T).PosDef := by
  have heq := (doubleGyreVel_variational_and_charCov_eq_trunc A eg ω
    (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) hT.le hx₀).2.2.2.1 ⟨hT.le, le_rfl⟩
  rw [heq]
  exact posDef_charCovSol_doubleGyre_iso A eg ω hT x₀

/-- Strict positive definiteness of `charCovSol` for the **untruncated** anisotropic double-gyre
flow (`B = example3DiffSqrt T_b`) from any `x₀ ∈ doubleGyreDomain` with `0 < T`. -/
theorem posDef_charCovSol_doubleGyreVel_aniso (A eg ω T_b : ℝ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreDomain) :
    (charCovSol (doubleGyreVel A eg ω) (example3DiffSqrt T_b)
      0 T hT.le 0 0 x₀ T).PosDef := by
  have heq := (doubleGyreVel_variational_and_charCov_eq_trunc A eg ω
    (example3DiffSqrt T_b) hT.le hx₀).2.2.2.1 ⟨hT.le, le_rfl⟩
  rw [heq]
  obtain ⟨hu_cont, hFu_cont, K, _, hu_lip⟩ := doubleGyreVelTrunc_regularity A eg ω 0 T
  obtain ⟨c, hc, hle⟩ := charCovSol_smul_one_le_of_loewner (B := example3DiffSqrt T_b) hT
    (by norm_num : (0 : ℝ) < 1 / 20) hu_cont hFu_cont hu_lip
    (continuous_uncurry_example3DiffSqrt T_b).continuousOn x₀ fun s _ ↦ by
      rw [diffusionTensor_example3DiffSqrt]
      exact (example3DiffTensor_loewner_sandwich T_b _ s).1
  exact (posDef_and_eigenvalues₀_pos_of_smul_one_le
    (isHermitian_charCovSol (doubleGyreVelTrunc A eg ω) (example3DiffSqrt T_b)
      0 T hT.le 0 Matrix.isSymm_zero x₀ T)
    hc hle).1

/-- **Unconditional joint pipeline witness for untruncated Example 3**: for the untruncated
double-gyre flow `u := doubleGyreVel dgA dgEps dgOmega` with anisotropic diffusion
`B := example3DiffSqrt 10`, horizon `T = 10`, and interior initial point `x₀ = (1, 1 / 2)`, all
conclusions of `exists_doubleGyre_aniso_pipeline_witness` hold for `u` itself. -/
theorem exists_doubleGyreVel_aniso_pipeline_witness :
    let u := doubleGyreVel dgA dgEps dgOmega
    let B := example3DiffSqrt 10
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0.5]
    let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := charCovSol u B 0 10 (by norm_num) 0 0 x₀
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      eulerianCovField u B 0 10 (by norm_num) 0 (fun _ ↦ 0)
    ∃ (hH : (C 10).IsHermitian) (e_max : EuclideanSpace ℝ (Fin 2)),
      (C 10).PosDef ∧
      IsCharacteristicCovSolution u B 0 10 (by norm_num) 0 0 x₀ C ∧
      C 10 = charCovPullback Q u 0 10 0 10 x₀ ∧
      ‖e_max‖ = 1 ∧
      (C 10).toEuclideanLin e_max = (hH.eigenvalues₀ ⟨0, by decide⟩) • e_max ∧
      unorientedAngleDiff e_max (example3DomDir 10 (detFlow u 0 10 0 x₀ 10) 10) ∈
        Icc 0 (Real.pi / 2) := by
  intro u B x₀ C Q
  have hx₀ : x₀ ∈ doubleGyreDomain := by
    rw [mem_doubleGyreDomain_iff]; simp only [x₀]; constructor <;> norm_num
  have hT : (0 : ℝ) < 10 := by norm_num
  obtain ⟨hdet, hvar, _, hchar, hpb⟩ :=
    doubleGyreVel_variational_and_charCov_eq_trunc dgA dgEps dgOmega B hT.le hx₀
  let uT := doubleGyreVelTrunc dgA dgEps dgOmega
  let CT : ℝ → Matrix (Fin 2) (Fin 2) ℝ := charCovSol uT B 0 10 hT.le 0 0 x₀
  obtain ⟨hHT, e_max, hpdT, hodeT, hpullT, he_norm, he_eig, hangT⟩ :=
    exists_doubleGyre_aniso_pipeline_witness
  have hC10 : C 10 = CT 10 := hchar ⟨hT.le, le_rfl⟩
  have hdet10 : detFlow u 0 10 0 x₀ 10 = detFlow uT 0 10 0 x₀ 10 := hdet ⟨hT.le, le_rfl⟩
  have hH : (C 10).IsHermitian := by rw [hC10]; exact hHT
  refine ⟨hH, e_max, by rw [hC10]; exact hpdT, ?_, ?_, he_norm, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact hodeT.continuousOn.congr (fun t ht ↦ hchar ht)
    · have h0 : CT 0 = 0 := hodeT.init
      have hc0 : C 0 = CT 0 := hchar ⟨le_rfl, hT.le⟩
      exact hc0.trans h0
    · intro t ht
      have ht_icc : t ∈ Icc (0 : ℝ) 10 := ⟨ht.1.le, ht.2.le⟩
      have hev : C =ᶠ[𝓝 t] CT := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hchar ⟨hs.1.le, hs.2.le⟩
      have hd := (hodeT.hasDerivAt t ht).congr_of_eventuallyEq hev
      dsimp only [C] at hd ⊢
      rwa [← hvar, ← hchar ht_icc, ← hdet ht_icc] at hd
  · have hpullT' : CT 10 = charCovPullback (eulerianCovField uT B 0 10 hT.le 0 (fun _ ↦ 0))
        uT 0 10 0 10 x₀ := hpullT
    exact hC10.trans (hpullT'.trans hpb.symm)
  · simpa only [hC10] using he_eig
  · simpa only [hdet10] using hangT

end UntruncatedCovariance

/-! ### 4. Global Untruncated SDE Realization and Consistency Witnesses -/

section UntruncatedSDEAndConsistency

private lemma integral_Iic_nnvolume_eq_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) (t : ℝ≥0) :
    ∫ s in Set.Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  have hunion : Set.Iic t = Set.Ioc 0 t ∪ {(0 : ℝ≥0)} := by
    ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · intro hs
      rcases eq_or_lt_of_le (zero_le (a := s)) with h0 | hpos
      · exact Or.inr h0.symm
      · exact Or.inl ⟨hpos, hs⟩
    · rintro (⟨_, hs⟩ | rfl)
      · exact hs
      · exact zero_le (a := t)
  have hnull : (nnvolume : Measure ℝ≥0) {(0 : ℝ≥0)} = 0 := measure_singleton 0
  have hae : (Set.Ioc 0 t ∪ {(0 : ℝ≥0)} : Set ℝ≥0) =ᵐ[nnvolume] Set.Ioc 0 t := by
    refine MeasureTheory.ae_iff.mpr ?_
    have hdiff :
        {a : ℝ≥0 | ¬(a ∈ Set.Ioc 0 t ∪ {(0 : ℝ≥0)} ↔ a ∈ Set.Ioc 0 t)} ⊆ {(0 : ℝ≥0)} := by
      intro a ha
      by_contra ha0
      apply ha
      simp only [Set.mem_union, ha0, or_false]
    exact measure_mono_null hdiff hnull
  rw [hunion]
  exact MeasureTheory.setIntegral_congr_set hae

private lemma doubleGyre_sde_growth
    (A eg ω : ℝ) (T : ℝ≥0)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {B_max : ℝ} (hBm_nn : 0 ≤ B_max)
    (hB_bd : ∀ x, ∀ τ ∈ Icc (0 : ℝ) (T : ℝ), ∀ i k : Fin 2, |B x τ i k| ≤ B_max)
    (ε : ℝ) :
    let K_lin : ℝ := max (|A| * Real.pi * (2 + 2 * |eg|)) (2 * |ε| * B_max)
    0 ≤ K_lin ∧
    (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)),
      ‖smallNoiseDrift (doubleGyreVel A eg ω) T t x‖ ≤ K_lin * (1 + ‖x‖)) ∧
    (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)),
      ∑ i : Fin 2, ∑ k : Fin 2, (smallNoiseDiff B T ε t x i k) ^ 2 ≤
        K_lin ^ 2 * (1 + ‖x‖) ^ 2) := by
  intro K_lin
  have hK_nn : 0 ≤ K_lin := le_trans (by positivity) (le_max_right _ _)
  refine ⟨hK_nn, fun t x ↦ ?_, fun t x ↦ ?_⟩
  · rw [smallNoiseDrift_def]
    exact (norm_doubleGyreVel_le A eg ω x _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [norm_nonneg x]))
  · have hent : ∀ i k : Fin 2,
        (smallNoiseDiff B T ε t x i k) ^ 2 ≤ (|ε| * B_max) ^ 2 := fun i k ↦ by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simp only [smallNoiseDiff_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hB_bd x _ (Set.projIcc 0 (T : ℝ) T.coe_nonneg t).2 i k) (abs_nonneg _)
    have hsum : ∑ i : Fin 2, ∑ k : Fin 2, (smallNoiseDiff B T ε t x i k) ^ 2 ≤
        (2 * |ε| * B_max) ^ 2 := by
      calc ∑ i : Fin 2, ∑ k : Fin 2, (smallNoiseDiff B T ε t x i k) ^ 2
          ≤ ∑ _i : Fin 2, ∑ _k : Fin 2, (|ε| * B_max) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hent i k
        _ = (2 * |ε| * B_max) ^ 2 := by simp; ring
    have h1x : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    calc ∑ i : Fin 2, ∑ k : Fin 2, (smallNoiseDiff B T ε t x i k) ^ 2
        ≤ (2 * |ε| * B_max) ^ 2 := hsum
      _ ≤ K_lin ^ 2 * 1 := by
          rw [mul_one]
          exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
      _ ≤ K_lin ^ 2 * (1 + ‖x‖) ^ 2 := mul_le_mul_of_nonneg_left h1x (sq_nonneg _)

private lemma doubleGyre_sde_lip
    (A eg ω : ℝ) (T : ℝ≥0)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {L_B : ℝ} (hLB_nn : 0 ≤ L_B)
    (hB_lip : ∀ τ ∈ Icc (0 : ℝ) (T : ℝ), ∀ x y : EuclideanSpace ℝ (Fin 2), ∀ i k : Fin 2,
      |B x τ i k - B y τ i k| ≤ L_B * ‖x - y‖)
    (ε r : ℝ) (hr : 1 ≤ r) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin 2)),
        ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖smallNoiseDrift (doubleGyreVel A eg ω) T t x -
          smallNoiseDrift (doubleGyreVel A eg ω) T t y‖ ≤ L * ‖x - y‖) ∧
      (∀ (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin 2)),
        ∑ i : Fin 2, ∑ k : Fin 2,
          (smallNoiseDiff B T ε t x i k - smallNoiseDiff B T ε t y i k) ^ 2 ≤
          L ^ 2 * ‖x - y‖ ^ 2) := by
  obtain ⟨L_u, hLu_nn, hLu⟩ := doubleGyreVel_lipschitzOn_ball A eg ω T.coe_nonneg
    (zero_le_one.trans hr)
  let L : ℝ := L_u + 2 * |ε| * L_B
  refine ⟨L, by positivity, fun t x y hx hy ↦ ?_, fun t x y ↦ ?_⟩
  · simp only [smallNoiseDrift_def]
    refine (hLu _ (Set.projIcc 0 (T : ℝ) T.coe_nonneg t).2 x y hx hy).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
  · have hent : ∀ i k : Fin 2,
        (smallNoiseDiff B T ε t x i k - smallNoiseDiff B T ε t y i k) ^ 2 ≤
          (|ε| * L_B) ^ 2 * ‖x - y‖ ^ 2 := fun i k ↦ by
      rw [← sq_abs]
      have h1 : |smallNoiseDiff B T ε t x i k - smallNoiseDiff B T ε t y i k| ≤
          |ε| * L_B * ‖x - y‖ := by
        simp only [smallNoiseDiff_apply, ← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hB_lip _ (Set.projIcc 0 (T : ℝ) T.coe_nonneg t).2 x y i k) (abs_nonneg _)
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)
    calc ∑ i : Fin 2, ∑ k : Fin 2,
          (smallNoiseDiff B T ε t x i k - smallNoiseDiff B T ε t y i k) ^ 2
        ≤ ∑ _i : Fin 2, ∑ _k : Fin 2, (|ε| * L_B) ^ 2 * ‖x - y‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hent i k
      _ = (2 * |ε| * L_B) ^ 2 * ‖x - y‖ ^ 2 := by simp; ring
      _ ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hLu_nn) 2

private theorem exists_multiSDESolution_doubleGyreVel_of_boundedLip
    (A eg ω : ℝ) (T : ℝ≥0)
    (B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hB_cont : Continuous (uncurry B))
    {B_max L_B : ℝ} (hBm_nn : 0 ≤ B_max) (hLB_nn : 0 ≤ L_B)
    (hB_bd : ∀ x, ∀ τ ∈ Icc (0 : ℝ) (T : ℝ), ∀ i k : Fin 2, |B x τ i k| ≤ B_max)
    (hB_lip : ∀ τ ∈ Icc (0 : ℝ) (T : ℝ), ∀ x y : EuclideanSpace ℝ (Fin 2), ∀ i k : Fin 2,
      |B x τ i k - B y τ i k| ≤ L_B * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    ∃ Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsMultiSDESolution
        ((multiWienerFiltration (Fin 2)).ambientNullAugmentation (multiWienerMeasure (Fin 2)))
        (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
        (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 2)).ambientNullAugmentation
        x₀ (smallNoiseDrift (doubleGyreVel A eg ω) T) (smallNoiseDiff B T ε) Xε := by
  let Ω := MultiWienerSpace (Fin 2)
  let P : Measure Ω := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let ℱ_aug := ℱ.ambientNullAugmentation P
  let W := multiWienerCoord (κ := Fin 2)
  let hW := isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 2)
  let hW_aug := hW.ambientNullAugmentation
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω
  let b : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    smallNoiseDrift (doubleGyreVel A eg ω) T
  let σ : ℝ≥0 → EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2 → ℝ :=
    fun t x i k ↦ smallNoiseDiff B T ε t x i k
  have hproj : Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦
      (p.2, (Set.projIcc 0 (T : ℝ) T.coe_nonneg p.1 : ℝ)) :=
    continuous_snd.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp
      (NNReal.continuous_coe.comp continuous_fst)))
  have hb_cont : Continuous (uncurry b) := by
    have h1 : uncurry b = fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦
        uncurry (doubleGyreVel A eg ω) (p.2, Set.projIcc 0 (T : ℝ) T.coe_nonneg p.1) := by
      ext p i; simp [b, uncurry, smallNoiseDrift_apply]
    rw [h1]
    exact (contDiff_uncurry_doubleGyreVel A eg ω 1).continuous.comp hproj
  have hσ_cont : ∀ i k : Fin 2, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦
      σ p.1 p.2 i k := fun i k ↦ by
    have h1 : (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦ σ p.1 p.2 i k) = fun p ↦
        ε * (uncurry B (p.2, Set.projIcc 0 (T : ℝ) T.coe_nonneg p.1)) i k := by
      ext p; simp [σ, smallNoiseDiff_apply]
    rw [h1]
    exact continuous_const.mul ((hB_cont.comp hproj).matrix_elem i k)
  have hb_meas : ∀ x, Measurable (fun t : ℝ≥0 ↦ b t x) := fun x ↦
    (hb_cont.comp (continuous_id.prodMk continuous_const)).measurable
  have hσ_meas : ∀ x i k, Measurable (fun t : ℝ≥0 ↦ σ t x i k) := fun x i k ↦
    ((hσ_cont i k).comp (continuous_id.prodMk continuous_const)).measurable
  obtain ⟨hK_nn, hgb, hgσ⟩ := doubleGyre_sde_growth A eg ω T B hBm_nn hB_bd ε
  have h_growth : ∀ T' : ℝ≥0, ∃ K : ℝ, 0 ≤ K ∧
      (∀ t ≤ T', ∀ x, ‖b t x‖ ≤ K * (1 + ‖x‖)) ∧
      (∀ t ≤ T', ∀ x, ∑ i : Fin 2, ∑ k : Fin 2, (σ t x i k) ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ 2) :=
    fun _ ↦ ⟨_, hK_nn, fun t _ x ↦ hgb t x, fun t _ x ↦ hgσ t x⟩
  have h_lip : ∀ T' : ℝ≥0, ∀ r : ℝ, 1 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      (∀ t ≤ T', ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖b t x - b t y‖ ≤ L * ‖x - y‖) ∧
      (∀ t ≤ T', ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ∑ i : Fin 2, ∑ k : Fin 2, (σ t x i k - σ t y i k) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) := by
    intro _ r hr
    obtain ⟨L, hL_nn, hlb, hlσ⟩ := doubleGyre_sde_lip A eg ω T B hLB_nn hB_lip ε r hr
    exact ⟨L, hL_nn, fun t _ x y hx hy ↦ hlb t x y hx hy, fun t _ x y _ _ ↦ hlσ t x y⟩
  obtain ⟨Xε, hX_loc, _⟩ := existsUnique_strongItoSDESolution_of_localLipschitz_linearGrowth
    hW hW_cont (ξ := fun _ : Ω ↦ x₀) stronglyMeasurable_const hb_meas hσ_meas h_growth h_lip
  obtain ⟨hX_sup, hX_bd, hσ_bi, hX_eq⟩ := hasContinuousSupMoment_and_integral_sq_sSup_le_of_global
    hW hW_cont hX_loc (memLp_const x₀) h_growth
  have hX_ad : ∀ i : Fin 2, StronglyAdapted ℱ_aug (fun t ω ↦ Xε t ω i) := fun i t ↦
    (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hX_loc.stronglyAdapted t)
  have hX_coord_pred : ∀ i : Fin 2, IsStronglyPredictable ℱ_aug (fun t ω ↦ Xε t ω i) := fun i ↦
    (hX_ad i).isStronglyPredictable_of_continuous fun ω ↦
      (EuclideanSpace.proj i).continuous.comp (hX_loc.continuous_path ω)
  have hX_memLp : ∀ t : ℝ≥0, MemLp (Xε t) 2 P := fun t ↦ by
    refine (hX_sup t).memLp_sSup_norm.mono
      ((hX_loc.stronglyAdapted t).mono (ℱ_aug.le t)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hle := norm_le_sSup_image_Iic_of_le (le_rfl : t ≤ t) ((hX_sup t).continuousOn_path ω)
    have hsup_nn : 0 ≤ sSup ((fun s : ℝ≥0 ↦ ‖Xε s ω‖) '' Set.Iic t) :=
      (norm_nonneg (Xε t ω)).trans hle
    rwa [Real.norm_of_nonneg hsup_nn]
  have hb_bi : ∀ i : Fin 2, BrownianIntegrable ℱ_aug P (fun t ω ↦ b t (Xε t ω) i) := fun i ↦ by
    have hpred := (isStronglyPredictable_comp_continuous (σ := smallNoiseDiff B T ε)
      hb_cont hσ_cont hX_coord_pred).1 i
    refine brownianIntegrable_of_sq_le_growth (Z := Xε) hpred ?_ ?_
    · intro T'
      obtain ⟨K, hK, hbK, hσK⟩ := h_growth T'
      refine ⟨(3 * ∫ ω, ‖x₀‖ ^ 2 ∂P + 6 * K ^ 2 * (T' : ℝ) * ((T' : ℝ) + 4)) *
        Real.exp (6 * K ^ 2 * ((T' : ℝ) + 4) * (T' : ℝ)), by positivity, fun t ht ↦ ?_⟩
      refine ⟨hX_memLp t, ?_⟩
      have hpt : ∀ ω, ‖Xε t ω‖ ^ 2 ≤
          (sSup ((fun s : ℝ≥0 ↦ ‖Xε s ω‖) '' Set.Iic T')) ^ 2 := fun ω ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_sSup_image_Iic_of_le ht ((hX_sup T').continuousOn_path ω)) 2
      have hs_int : Integrable
          (fun ω ↦ (sSup ((fun s : ℝ≥0 ↦ ‖Xε s ω‖) '' Set.Iic T')) ^ 2) P :=
        (hX_sup T').memLp_sSup_norm.integrable_sq
      exact (integral_mono (hX_memLp t).norm.integrable_sq hs_int hpt).trans
        (hX_bd T' hK hbK hσK)
    · intro T'
      obtain ⟨K, hK, hbK, _⟩ := h_growth T'
      refine ⟨2 * K ^ 2, 2 * K ^ 2, by positivity, by positivity, fun t ht ω ↦ ?_⟩
      have h1 : (b t (Xε t ω) i) ^ 2 ≤ ‖b t (Xε t ω)‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)) 2
      have h2 : ‖b t (Xε t ω)‖ ^ 2 ≤ (K * (1 + ‖Xε t ω‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbK t ht (Xε t ω)) 2
      have h3 : (K * (1 + ‖Xε t ω‖)) ^ 2 ≤ 2 * K ^ 2 + 2 * K ^ 2 * ‖Xε t ω‖ ^ 2 := by
        nlinarith [sq_nonneg (1 - ‖Xε t ω‖), sq_nonneg K]
      exact h1.trans (h2.trans h3)
  refine ⟨Xε, hX_coord_pred, .of_forall hX_loc.continuous_path, hX_memLp, hb_bi, hσ_bi,
    fun t i ↦ hX_eq.mono fun ω hω ↦ ?_⟩
  have h1 := hω t i
  rw [setIntegral_Icc_real_eq_nnvolume_Iic (fun s ↦ b s (Xε s ω) i) t,
    integral_Iic_nnvolume_eq_Ioc] at h1
  exact h1

/-- Global strong SDE realization on `MultiWienerSpace (Fin 2)` (with `ambientNullAugmentation`)
for the **untruncated** isotropic double-gyre flow (`B ≡ 1`) for every `ε : ℝ`. -/
theorem exists_multiSDESolution_doubleGyreVel_iso (A eg ω : ℝ) (T : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    ∃ Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsMultiSDESolution
        ((multiWienerFiltration (Fin 2)).ambientNullAugmentation (multiWienerMeasure (Fin 2)))
        (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
        (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 2)).ambientNullAugmentation
        x₀ (smallNoiseDrift (doubleGyreVel A eg ω) T)
        (smallNoiseDiff (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) T ε) Xε :=
  exists_multiSDESolution_doubleGyreVel_of_boundedLip A eg ω T _ continuous_const
    zero_le_one le_rfl
    (fun _ _ _ i k ↦ by fin_cases i <;> fin_cases k <;> norm_num)
    (fun _ _ _ _ _ _ ↦ by simp) x₀ ε

/-- Global strong SDE realization on `MultiWienerSpace (Fin 2)` (with `ambientNullAugmentation`)
for the **untruncated** anisotropic double-gyre flow (`B = example3DiffSqrt T_b`) for every
`ε : ℝ`. -/
theorem exists_multiSDESolution_doubleGyreVel_aniso (A eg ω T_b : ℝ) (T : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    ∃ Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsMultiSDESolution
        ((multiWienerFiltration (Fin 2)).ambientNullAugmentation (multiWienerMeasure (Fin 2)))
        (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
        (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 2)).ambientNullAugmentation
        x₀ (smallNoiseDrift (doubleGyreVel A eg ω) T)
        (smallNoiseDiff (example3DiffSqrt T_b) T ε) Xε := by
  obtain ⟨L_B, hLB_nn, hLB⟩ := example3DiffSqrt_global_lip T_b
  exact exists_multiSDESolution_doubleGyreVel_of_boundedLip A eg ω T (example3DiffSqrt T_b)
    (continuous_uncurry_example3DiffSqrt T_b) (by norm_num : (0 : ℝ) ≤ 2) hLB_nn
    (fun x τ _ i k ↦ abs_example3DiffSqrt_le_two T_b x τ i k)
    (fun τ _ x y i k ↦ hLB τ x y i k) x₀ ε

/-- **Untruncated Example 2 consistency witness (Section 5.2)**: for the untruncated double-gyre
velocity `doubleGyreVel A eg ω` with isotropic diffusion `B ≡ 1` on `doubleGyreDomain = (0, 2) ×
(0, 1)`, any `T > 0` and any interior starting point `x₀ ∈ doubleGyreDomain`,
`DomainSmoothSmallNoiseFlowData`, `HasDetTrajectoryInDomain`, `HasLinearGrowthOn`, strict
positivity of `C_T(x₀)`, global SDE existence for every `ε`, and `O(ε)` vFTLE consistency all
hold simultaneously. -/
theorem exists_doubleGyreVel_iso_consistency_witness (A eg ω : ℝ) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreDomain) :
    let u := doubleGyreVel A eg ω
    let B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let Q := eulerianCovField u B 0 (T : ℝ) hT.le 0 (fun _ ↦ 0)
    Nonempty (DomainSmoothSmallNoiseFlowData 2 2 doubleGyreDomain u B (T : ℝ)) ∧
    HasDetTrajectoryInDomain doubleGyreDomain u (T : ℝ) x₀ ∧
    (∃ C_lin : ℝ, HasLinearGrowthOn u B (T : ℝ) C_lin) ∧
    (charCovPullback Q u 0 (T : ℝ) 0 (T : ℝ) x₀).PosDef ∧
    (∀ ε : ℝ, ∃ Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsMultiSDESolution
        ((multiWienerFiltration (Fin 2)).ambientNullAugmentation (multiWienerMeasure (Fin 2)))
        (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
        (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 2)).ambientNullAugmentation
        x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε) ∧
    ∃ ε₀ > 0, ∃ C_vftle : ℝ, 0 ≤ C_vftle ∧
      ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₀ →
      ∀ {Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        IsMultiSDESolution
          ((multiWienerFiltration (Fin 2)).ambientNullAugmentation (multiWienerMeasure (Fin 2)))
          (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
          (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 2)).ambientNullAugmentation
          x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        |covMatrixVFTLE (TauCeti.covMatrix ((multiWienerMeasure (Fin 2)).map (Xε T))) (T : ℝ) -
          momentVFTLE ε (charCovPullback Q u 0 (T : ℝ) 0 (T : ℝ) x₀) (T : ℝ)| ≤
          C_vftle * ε := by
  intro u B Q
  obtain ⟨hdata⟩ := domainSmoothSmallNoiseFlowData_doubleGyre_iso A eg ω (T : ℝ)
  obtain ⟨_, hγ⟩ := doubleGyreVel_trajectory_in_domain A eg ω hT.le hx₀
  have hlin := hasLinearGrowthOn_doubleGyre_iso A eg ω (T : ℝ)
  have heq := doubleGyreVel_variational_and_charCov_eq_trunc A eg ω B hT.le hx₀
  let uT := doubleGyreVelTrunc A eg ω
  obtain ⟨huT_cont, _, _, _, huT_lip⟩ := doubleGyreVelTrunc_regularity A eg ω 0 (T : ℝ)
  have hpb_eq : charCovPullback Q u 0 (T : ℝ) 0 (T : ℝ) x₀ =
      charCovSol u B 0 (T : ℝ) hT.le 0 0 x₀ (T : ℝ) := by
    rw [heq.2.2.2.2]
    rw [charCovPullback_eulerianCovField B ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ huT_cont huT_lip
      (fun _ ↦ 0) x₀]
    exact (heq.2.2.2.1 ⟨hT.le, le_rfl⟩).symm
  have hpd : (charCovPullback Q u 0 (T : ℝ) 0 (T : ℝ) x₀).PosDef := by
    rw [hpb_eq]; exact posDef_charCovSol_doubleGyreVel_iso A eg ω hT hx₀
  have hpd_sol : (charCovSol u B 0 (T : ℝ) hT.le 0 0 x₀ (T : ℝ)).PosDef := by
    rwa [← hpb_eq]
  let hC := isHermitian_charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 Matrix.isSymm_zero x₀ (T : ℝ)
  have hc_pos : 0 < hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    rw [← hC.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
    exact hpd_sol.eigenvalues_pos (e ⟨0, Fintype.card_pos⟩)
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      Continuous (fun t ↦ multiWienerCoord (κ := Fin 2) k t ω) :=
    fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω
  obtain ⟨ε₀, hε₀, C_vftle, hC_nn, hbound⟩ :=
    covMatrixVFTLE_smallNoise_sub_momentVFTLE_le_onDomain hW_cont hdata hlin hγ hT hc_pos le_rfl
  refine ⟨⟨hdata⟩, hasDetTrajectoryInDomain_iff.mpr ⟨_, hγ⟩, ⟨_, hlin⟩, hpd,
    exists_multiSDESolution_doubleGyreVel_iso A eg ω T x₀, ε₀, hε₀, C_vftle, hC_nn,
    fun {ε} hε {Xε} hXε ↦ ?_⟩
  simpa only [hpb_eq] using hbound hε hXε

/-- **Untruncated Example 3 consistency witness (Section 5.3)**: for the untruncated double-gyre
velocity `u := doubleGyreVel dgA dgEps dgOmega` with anisotropic diffusion
`B := example3DiffSqrt 10` on `doubleGyreDomain = (0, 2) × (0, 1)`, horizon `T = 10`, and interior
initial point `x₀ = (1, 1 / 2)`, `DomainSmoothSmallNoiseFlowData`, `HasDetTrajectoryInDomain`,
`HasLinearGrowthOn`, strict positive definiteness of `C_10(x₀)`, global SDE existence for every `ε`,
and `O(ε)` vFTLE consistency all hold simultaneously. -/
theorem exists_doubleGyreVel_aniso_consistency_witness :
    let u := doubleGyreVel dgA dgEps dgOmega
    let B := example3DiffSqrt 10
    let T : ℝ≥0 := 10
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0.5]
    let Q := eulerianCovField u B 0 10 (by norm_num) 0 (fun _ ↦ 0)
    Nonempty (DomainSmoothSmallNoiseFlowData 2 2 doubleGyreDomain u B 10) ∧
    HasDetTrajectoryInDomain doubleGyreDomain u 10 x₀ ∧
    (∃ C_lin : ℝ, HasLinearGrowthOn u B 10 C_lin) ∧
    (charCovPullback Q u 0 10 0 10 x₀).PosDef ∧
    (∀ ε : ℝ, ∃ Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsMultiSDESolution
        ((multiWienerFiltration (Fin 2)).ambientNullAugmentation (multiWienerMeasure (Fin 2)))
        (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
        (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 2)).ambientNullAugmentation
        x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε) ∧
    ∃ ε₀ > 0, ∃ C_vftle : ℝ, 0 ≤ C_vftle ∧
      ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₀ →
      ∀ {Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        IsMultiSDESolution
          ((multiWienerFiltration (Fin 2)).ambientNullAugmentation (multiWienerMeasure (Fin 2)))
          (multiWienerCoord (κ := Fin 2)) (multiWienerMeasure (Fin 2))
          (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 2)).ambientNullAugmentation
          x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        |covMatrixVFTLE (TauCeti.covMatrix ((multiWienerMeasure (Fin 2)).map (Xε T))) T -
          momentVFTLE ε (charCovPullback Q u 0 10 0 10 x₀) T| ≤ C_vftle * ε := by
  intro u B T x₀ Q
  have hx₀ : x₀ ∈ doubleGyreDomain := by
    rw [mem_doubleGyreDomain_iff]; simp only [x₀]; constructor <;> norm_num
  have hT_pos : (0 : ℝ) < ((10 : ℝ≥0) : ℝ) := by norm_num
  obtain ⟨hdata⟩ := domainSmoothSmallNoiseFlowData_doubleGyre_aniso dgA dgEps dgOmega 10 10
  obtain ⟨_, hγ⟩ := doubleGyreVel_trajectory_in_domain dgA dgEps dgOmega hT_pos.le hx₀
  have hlin := hasLinearGrowthOn_doubleGyre_aniso dgA dgEps dgOmega 10 10
  have heq := doubleGyreVel_variational_and_charCov_eq_trunc dgA dgEps dgOmega B hT_pos.le hx₀
  let uT := doubleGyreVelTrunc dgA dgEps dgOmega
  obtain ⟨huT_cont, _, _, _, huT_lip⟩ := doubleGyreVelTrunc_regularity dgA dgEps dgOmega 0 10
  have hpb_eq : charCovPullback Q u 0 10 0 10 x₀ =
      charCovSol u B 0 ((10 : ℝ≥0) : ℝ) (NNReal.coe_nonneg 10) 0 0 x₀ ((10 : ℝ≥0) : ℝ) := by
    have heq1 := heq.2.2.2.2
    have hpbT := charCovPullback_eulerianCovField B ⟨le_rfl, (by norm_num : (0 : ℝ) ≤ 10)⟩
      ⟨(by norm_num : (0 : ℝ) ≤ 10), le_rfl⟩ huT_cont huT_lip (fun _ ↦ 0) x₀
    have hce := (heq.2.2.2.1 ⟨(by norm_num : (0 : ℝ) ≤ 10), le_rfl⟩).symm
    exact heq1.trans (hpbT.trans hce)
  have hpd_sol :
      (charCovSol u B 0 ((10 : ℝ≥0) : ℝ) (NNReal.coe_nonneg 10) 0 0 x₀ ((10 : ℝ≥0) : ℝ)).PosDef :=
    posDef_charCovSol_doubleGyreVel_aniso dgA dgEps dgOmega 10 hT_pos hx₀
  have hpd : (charCovPullback Q u 0 10 0 10 x₀).PosDef := by rw [hpb_eq]; exact hpd_sol
  let hC := isHermitian_charCovSol u B 0 ((10 : ℝ≥0) : ℝ) (NNReal.coe_nonneg 10)
    0 Matrix.isSymm_zero x₀ ((10 : ℝ≥0) : ℝ)
  have hc_pos : 0 < hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    rw [← hC.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
    exact hpd_sol.eigenvalues_pos (e ⟨0, Fintype.card_pos⟩)
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      Continuous (fun t ↦ multiWienerCoord (κ := Fin 2) k t ω) :=
    fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω
  obtain ⟨ε₀, hε₀, C_vftle, hC_nn, hbound⟩ :=
    covMatrixVFTLE_smallNoise_sub_momentVFTLE_le_onDomain (T := (10 : ℝ≥0))
      hW_cont hdata hlin hγ hT_pos hc_pos le_rfl
  refine ⟨⟨hdata⟩, hasDetTrajectoryInDomain_iff.mpr ⟨_, hγ⟩, ⟨_, hlin⟩, hpd,
    exists_multiSDESolution_doubleGyreVel_aniso dgA dgEps dgOmega 10 T x₀,
    ε₀, hε₀, C_vftle, hC_nn, fun {ε} hε {Xε} hXε ↦ ?_⟩
  simpa only [T, hpb_eq] using hbound hε (by simpa only [T] using hXε)

end UntruncatedSDEAndConsistency

end Papers.arxiv_2606_19681
