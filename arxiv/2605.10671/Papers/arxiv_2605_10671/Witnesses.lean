module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phalguni Nanda, Zaiwei Chen, "Natural
   Policy Gradient as Doubly Smoothed Policy Iteration: A Bellman-Operator Framework",
   arXiv:2605.10671 (v1), https://arxiv.org/abs/2605.10671. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10671.DiscountedConvergence
public import Papers.arxiv_2605_10671.DualAveragedPI
public import Papers.arxiv_2605_10671.LinearApprox
public import Papers.arxiv_2605_10671.SSPConvergence

import Mathlib.Analysis.Complex.Exponential
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Non-Degenerate Intended-Domain Joint Satisfiability Witnesses

Concrete multi-state, multi-action witnesses confirming joint satisfiability and non-trivial
suboptimality across all major theorem families of `arXiv:2605.10671v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- Discounted tabular DSPI, NPG, and PDA (`exists_nontrivial_discounted_dspi_npg_witness`);
- Unrestarted constant-`β` Dual-Averaged Policy Iteration
  (`exists_nontrivial_unrestarted_dpi_witness`) and Epoch-Reset Dual-Averaged Policy Iteration
  (`exists_nontrivial_epochResetDPI_witness`);
- Linear Function Approximation Q-NPG and DSPI-LFA with genuinely lower-dimensional full-column-rank
  features and strictly positive approximation error (`exists_nontrivial_lfa_dspi_qnpg_witness`);
- Stochastic Shortest Path DSPI and NPG under `AllProper`
  (`exists_nontrivial_ssp_dspi_npg_witness`);
- Strict separation between `ProperInitialAssumption` and `AllProper`
  (`exists_nontrivial_ssp_weak_proper_witness`).

## Main declarations

- `exists_nontrivial_discounted_dspi_npg_witness`: two-state, two-action discounted MDP jointly
  inhabiting `IsDiscountedMDP`, `IsNPG`, `IsPDA`, `IsDSPIExplicit`, and `IsDSPIBellman` with
  `vFunc (π 0) ≠ vStar` and convergence to optimality.
- `exists_nontrivial_unrestarted_dpi_witness`: two-state, two-action unrestarted constant-`β` DPI
  witness jointly inhabiting the standing hypotheses of Theorem 3 (`IsDiscountedMDP`, `β 0 = 1`,
  `∀ j ≥ 1, β j = 1 / 2`, `IsDPIExplicit`, `IsDPIBellman`, `vFunc (π 0) ≠ vStar`) together with
  eventual optimality.
- `exists_nontrivial_epochResetDPI_witness`: two-state, two-action Epoch-Reset DPI witness reaching
  exact optimality within `|S| * (|A| - 1) * dpiKStar γ β` iterations from a suboptimal policy.
- `exists_nontrivial_lfa_dspi_qnpg_witness`: two-state, two-action discounted MDP with `d = 3 < 4`
  linearly independent features `Φ`, full-support initial distribution `ρ`, and strictly positive
  uniform approximation error `1 / 4`, jointly inhabiting `IsDiscountedMDP`, `IsQNPG`,
  `IsDSPILFAAlg`, and `vFunc (π 0) ≠ vStar`.
- `exists_nontrivial_ssp_dspi_npg_witness`: three-state (`2` non-terminal states + terminal state),
  two-action SSP MDP jointly inhabiting `IsSSP`, `AllProper`, `ProperInitialAssumption`, `IsSSPNPG`,
  `IsSSPDSPIExplicit`, and `IsSSPDSPIBellman` with `sspVFunc (π 0) ≠ sspVStar`.
- `exists_nontrivial_ssp_weak_proper_witness`: three-state, two-action SSP MDP proving
  `¬ AllProper ∧ ProperInitialAssumption` with proper, monotonically improving SSP NPG/DSPI
  iterates.

## Source correspondence

Accompanies `Paper.tex` (`arXiv:2605.10671v1`), Sections 2–5 and
Appendices B–D, verifying joint non-vacuity of the standing hypothesis bundles.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2605_10671

section Helpers

private lemma sum_pure_toReal_wit {α : Type*} [Fintype α] (a₀ : α) (f : α → ℝ) :
    ∑ a : α, (PMF.pure a₀ a).toReal * f a = f a₀ := by
  classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]

private lemma vFunc_eq_of_fixed_wit {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (v : S → ℝ)
    (hv : ∀ s : S,
      ∑ a : A, (π s a).toReal * (r s a + γ * ∑ s' : S, (P s a s').toReal * v s') = v s) :
    vFunc P r hγ₀ hγ₁ π = v := by
  rw [vFunc_def]
  symm
  refine ProbabilityTheory.randPolicyValue_unique P r hγ₀ hγ₁ π ?_
  ext s
  rw [ProbabilityTheory.randPolicyBellmanOp_apply]
  simpa only [ProbabilityTheory.bellmanActionVal_def] using hv s

private lemma vStar_eq_of_fixed_wit {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v : S → ℝ)
    (hv : ∀ s : S,
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ r s a + γ * ∑ s' : S, (P s a s').toReal * v s') = v s) :
    vStar P r hγ₀ hγ₁ = v := by
  rw [vStar_def]
  symm
  refine ProbabilityTheory.optValue_unique P r hγ₀ hγ₁ ?_
  ext s
  rw [ProbabilityTheory.optBellmanOp_apply]
  simpa only [ProbabilityTheory.bellmanActionVal_def] using hv s

private lemma bool_sup'_eq_wit (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty f fun b _ ↦ ?_
    cases b <;> [exact le_max_left _ _; exact le_max_right _ _]
  · exact max_le (Finset.le_sup' f (Finset.mem_univ false))
      (Finset.le_sup' f (Finset.mem_univ true))

private lemma pmf_bool_sum_toReal_wit (μ : PMF Bool) :
    (μ true).toReal + (μ false).toReal = 1 := by
  simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one μ

private lemma uniformFintype_bool_toReal_wit (b : Bool) :
    (PMF.uniformFintype Bool b).toReal = 1 / 2 := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
  norm_num

private lemma nonTerm_fin3_cases_wit (u : NonTerm (Fin 3) 2) :
    u = ⟨0, by decide⟩ ∨ u = ⟨1, by decide⟩ := by
  rcases u with ⟨val, hne⟩
  fin_cases val
  · left; rfl
  · right; rfl
  · exact absurd rfl hne

private lemma sum_nonTerm_fin3_wit (f : NonTerm (Fin 3) 2 → ℝ) :
    ∑ w : NonTerm (Fin 3) 2, f w = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have hset : (Finset.univ : Finset (NonTerm (Fin 3) 2)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact nonTerm_fin3_cases_wit w
  rw [hset, Finset.sum_pair (by decide)]

private def witP : Bool → Bool → PMF Bool
  | false, _ => PMF.pure false
  | true, false => PMF.pure false
  | true, true => PMF.pure true

private def witR : Bool → Bool → ℝ
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => 1 / 4

private def witAlpha (j : ℕ) : ℝ :=
  if j = 0 then Real.log (Fintype.card Bool) else Real.log (Fintype.card Bool) * 2 ^ (j - 1)

private def witBeta (k : ℕ) : ℝ :=
  witAlpha k / ∑ i ∈ Finset.range (k + 1), witAlpha i

private lemma witAlpha_zero : witAlpha 0 = Real.log (Fintype.card Bool) := rfl

private lemma witAlpha_pos : 0 < witAlpha 0 := by
  rw [witAlpha_zero, Fintype.card_bool]
  exact Real.log_pos one_lt_two

private lemma witAlpha_ge_one {j : ℕ} (hj : j ≥ 1) :
    witAlpha j = Real.log (Fintype.card Bool) * 2 ^ (j - 1) := by
  simp [witAlpha, Nat.ne_of_gt hj]

private lemma witAlpha_nonneg (k : ℕ) : 0 ≤ witAlpha k := by
  cases k with
  | zero => exact witAlpha_pos.le
  | succ m => rw [witAlpha_ge_one (Nat.succ_pos m)]; positivity

private lemma witBeta_zero : witBeta 0 = 1 := by
  simp [witBeta, div_self witAlpha_pos.ne']

private lemma witBeta_half {j : ℕ} (hj : j ≥ 1) : witBeta j = 1 / 2 := by
  refine alpha_schedule_beta_eq witAlpha_pos.ne' (by norm_num) (fun i hi ↦ ?_) hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [witAlpha_ge_one hi, witAlpha_zero, Nat.add_sub_cancel,
    show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, pow_succ', inv_pow, one_div]
  field_simp

private lemma witBeta_le_one (j : ℕ) : witBeta j ≤ 1 := by
  cases j with
  | zero => rw [witBeta_zero]
  | succ m => rw [witBeta_half (Nat.succ_pos m)]; norm_num

private lemma witBeta_pos_and_le_one (j : ℕ) : 0 < witBeta j ∧ witBeta j ≤ 1 := by
  cases j with
  | zero => rw [witBeta_zero]; exact ⟨zero_lt_one, le_rfl⟩
  | succ m => rw [witBeta_half (Nat.succ_pos m)]; norm_num

private lemma witBeta_not_summable : ¬ Summable witBeta := by
  intro hsum
  have ht := hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hconst : (fun k ↦ witBeta (k + 1)) = fun _ ↦ (1 / 2 : ℝ) :=
    funext fun k ↦ witBeta_half (Nat.succ_pos k)
  rw [Function.comp_def, hconst] at ht
  have h12 : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at h12

private lemma witMDP : IsDiscountedMDP witP witR (1 / 2) := by
  rw [isDiscountedMDP_iff]
  refine ⟨fun s a ↦ ?_, by norm_num, by norm_num⟩
  cases s <;> cases a <;> dsimp only [witR] <;> norm_num

private lemma witP_ne : witP false false ≠ witP true true := by
  intro h
  have h1 := congr_arg (fun μ : PMF Bool ↦ μ false) h
  simp [witP, PMF.pure_apply] at h1

private lemma witR_ne : witR false false ≠ witR false true := by
  simp [witR]

private lemma witVStar :
    vStar witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one = fun s ↦ if s then 1 else 2 := by
  refine vStar_eq_of_fixed_wit witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one
    (fun s ↦ if s then 1 else 2) fun s ↦ ?_
  rw [bool_sup'_eq_wit]
  cases s <;> dsimp only [witP, witR] <;> simp only [sum_pure_toReal_wit] <;> norm_num

private lemma witV0_detTrue_ne_vStar (β : ℕ → ℝ) :
    vFunc witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one
        (dpiSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one β (fun _ ↦ true) 0).2 ≠
      vStar witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one := by
  have hv0 : vFunc witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one
      (dpiSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one β (fun _ ↦ true) 0).2 =
      fun s ↦ if s then 1 / 2 else 0 := by
    refine vFunc_eq_of_fixed_wit witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one _
      (fun s ↦ if s then 1 / 2 else 0) fun s ↦ ?_
    have hπ0_eq :
        (dpiSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one β (fun _ ↦ true) 0).2 s =
          PMF.pure true := by
      simp [dpiSeq_zero, detPolicy_apply]
    rw [hπ0_eq, sum_pure_toReal_wit]
    cases s <;> dsimp only [witP, witR] <;> simp only [sum_pure_toReal_wit] <;> norm_num
  intro heq
  have h := congr_fun heq false
  rw [hv0, witVStar] at h
  norm_num at h

end Helpers

section NonVacuityWitnesses

/-- Non-degenerate two-state, two-action discounted MDP (`|S| = 2`, `|A| = 2`, non-constant
transitions and rewards, `γ = 1 / 2`) jointly inhabiting `IsDiscountedMDP`, `IsNPG`, `IsPDA`,
`IsDSPIExplicit`, and `IsDSPIBellman` with a strictly suboptimal initial policy
`vFunc (π 0) ≠ vStar` and geometric convergence `‖vStar - vFunc (π k)‖ → 0`. -/
theorem exists_nontrivial_discounted_dspi_npg_witness :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 2))
      (α β : ℕ → ℝ) (θ : ℕ → Bool → Bool → ℝ) (π : ℕ → Bool → PMF Bool),
      P false false ≠ P true true ∧ r false false ≠ r false true ∧
      α 0 = Real.log (Fintype.card Bool) ∧
      (∀ j ≥ 1, α j = Real.log (Fintype.card Bool) * 2 ^ (j - 1)) ∧
      β 0 = 1 ∧ (∀ j ≥ 1, β j = 1 / 2) ∧
      IsNPG P r hmdp.gamma_nonneg hmdp.gamma_lt_one α θ π ∧
      IsPDA P r hmdp.gamma_nonneg hmdp.gamma_lt_one
        (fun μ ↦ -InformationTheory.pmfShannonEntropyReal μ) α θ π ∧
      IsDSPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one
        InformationTheory.pmfShannonEntropyReal (α 0)⁻¹ β π ∧
      IsDSPIBellman P r hmdp.gamma_nonneg hmdp.gamma_lt_one
        InformationTheory.pmfShannonEntropyReal (α 0)⁻¹ β π ∧
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) ≠
        vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one ∧
      Tendsto (fun k ↦ ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
        vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖) atTop (𝓝 0) := by
  let θ : ℕ → Bool → Bool → ℝ :=
    fun k ↦ (npgSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one witAlpha k).1
  let π : ℕ → Bool → PMF Bool :=
    fun k ↦ (npgSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one witAlpha k).2
  have hnpg : IsNPG witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one witAlpha θ π :=
    isNPG_npgSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one witAlpha
  have hpda : IsPDA witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one
      (fun μ ↦ -InformationTheory.pmfShannonEntropyReal μ) witAlpha θ π := by
    rw [isPDA_iff]
    exact ⟨fun s μ ↦ neg_le_neg (hnpg.1 s μ), hnpg.2.1, hnpg.2.2.1,
      fun k s μ ↦ by simpa [sub_neg_eq_add] using hnpg.2.2.2 k s μ⟩
  have hdspi_e : IsDSPIExplicit witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one
      InformationTheory.pmfShannonEntropyReal (witAlpha 0)⁻¹ witBeta π :=
    isDSPIExplicit_of_isNPG witP witR witAlpha_pos witAlpha_nonneg hnpg
  have hν_bdd : BddAbove (Set.range (InformationTheory.pmfShannonEntropyReal : PMF Bool → ℝ)) :=
    ⟨Real.log (Fintype.card Bool), fun _ ⟨μ, hμ⟩ ↦
      hμ ▸ InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩
  have hdspi_b :=
    isDSPIBellman_of_isDSPIExplicit witP witR (inv_nonneg.mpr witAlpha_pos.le) witBeta_le_one
      hν_bdd hdspi_e
  have hv0 : vFunc witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one (π 0) =
      fun s ↦ if s then 1 / 2 else 1 := by
    refine vFunc_eq_of_fixed_wit witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one (π 0)
      (fun s ↦ if s then 1 / 2 else 1) fun s ↦ ?_
    have hπ0_eq : π 0 s = PMF.uniformFintype Bool := by simp [π, npgSeq_zero]
    rw [hπ0_eq, Fintype.sum_bool, uniformFintype_bool_toReal_wit, uniformFintype_bool_toReal_wit]
    cases s <;> dsimp only [witP, witR] <;> simp only [sum_pure_toReal_wit] <;> norm_num
  have hnonopt : vFunc witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one (π 0) ≠
      vStar witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one := fun heq ↦ by
    have h := congr_fun heq false; rw [hv0, witVStar] at h; norm_num at h
  have htend : Tendsto (fun k ↦ ‖vStar witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one -
      vFunc witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one (π k)‖) atTop (𝓝 0) :=
    dspi_asymptotic_convergence witP witR witMDP
      (ν_max := Real.log (Fintype.card Bool))
      (fun μ ↦ ⟨InformationTheory.pmfShannonEntropyReal_nonneg μ,
        InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩)
      (inv_nonneg.mpr witAlpha_pos.le) witBeta_pos_and_le_one witBeta_not_summable hdspi_e
  exact ⟨witP, witR, witMDP, witAlpha, witBeta, θ, π, witP_ne, witR_ne, witAlpha_zero,
    fun _ hj ↦ witAlpha_ge_one hj, witBeta_zero, fun _ hj ↦ witBeta_half hj,
    hnpg, hpda, hdspi_e, hdspi_b, hnonopt, htend⟩

/-- Non-degenerate two-state, two-action unrestarted constant-`β` Dual-Averaged Policy Iteration
witness (`S = Bool`, `A = Bool`, `γ = 1 / 2`, `β 0 = 1`, `∀ j ≥ 1, β j = 1 / 2`) jointly
inhabiting all standing hypotheses of Theorem 3 (:
`IsDiscountedMDP`, `IsDPIExplicit`, `IsDPIBellman`, `vFunc (π 0) ≠ vStar`) together with eventual
optimality. -/
theorem exists_nontrivial_unrestarted_dpi_witness :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 2)) (β : ℕ → ℝ) (π : ℕ → Bool → PMF Bool),
      P false false ≠ P true true ∧ r false false ≠ r false true ∧
      β 0 = 1 ∧ (∀ j ≥ 1, β j = 1 / 2) ∧
      IsDPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π ∧
      IsDPIBellman P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π ∧
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) ≠
        vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one ∧
      ∃ K : ℕ, ∀ k ≥ K,
        vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) =
          vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one ∧
        qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) =
          qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := by
  let π : ℕ → Bool → PMF Bool :=
    fun k ↦ (dpiSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one witBeta (fun _ ↦ true) k).2
  have hdpi_e : IsDPIExplicit witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one witBeta π :=
    isDPIExplicit_dpiSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one witBeta (fun _ ↦ true)
  have hdpi_b : IsDPIBellman witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one witBeta π :=
    isDPIBellman_of_isDPIExplicit witP witR hdpi_e
  have hevent :=
    dpi_eventually_optimal witP witR witBeta_zero witBeta_pos_and_le_one witBeta_not_summable hdpi_e
  exact ⟨witP, witR, witMDP, witBeta, π, witP_ne, witR_ne, witBeta_zero,
    fun _ hj ↦ witBeta_half hj, hdpi_e, hdpi_b, witV0_detTrue_ne_vStar witBeta, hevent⟩

/-- Non-degenerate two-state, two-action Epoch-Reset Dual-Averaged Policy Iteration witness
(`S = Bool`, `A = Bool`, `γ = 1 / 2`, `β = 1 / 2`) starting from a strictly suboptimal policy
`vFunc (π 0) ≠ vStar` and reaching exact optimality within `|S| * (|A| - 1) * dpiKStar γ β`
iterations. -/
theorem exists_nontrivial_epochResetDPI_witness :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 2)) (π : ℕ → Bool → PMF Bool),
      P false false ≠ P true true ∧ r false false ≠ r false true ∧
      IsDPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one
        (epochResetBeta (dpiKStar (1 / 2) (1 / 2)) (1 / 2)) π ∧
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) ≠
        vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one ∧
      ∀ k ≥ Fintype.card Bool * (Fintype.card Bool - 1) * dpiKStar (1 / 2) (1 / 2),
        vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) =
          vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one ∧
        qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) =
          qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := by
  let sched := epochResetBeta (dpiKStar (1 / 2) (1 / 2)) (1 / 2)
  let π : ℕ → Bool → PMF Bool :=
    fun k ↦ (dpiSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one sched (fun _ ↦ true) k).2
  have hdpi : IsDPIExplicit witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one sched π :=
    isDPIExplicit_dpiSeq witP witR witMDP.gamma_nonneg witMDP.gamma_lt_one sched (fun _ ↦ true)
  exact ⟨witP, witR, witMDP, π, witP_ne, witR_ne, hdpi, witV0_detTrue_ne_vStar sched, fun k hk ↦
    epochResetDPI_strong_polynomial witP witR (by norm_num) (by norm_num) hdpi hk⟩

/-- Non-degenerate two-state, two-action discounted MDP with genuinely lower-dimensional linear
function approximation (`d = 3 < 4 = |S| |A|`, full-column-rank feature map `Φ`, full-support
initial state distribution `ρ`, strictly positive uniform approximation error `1 / 4`), jointly
inhabiting `IsDiscountedMDP`, `Function.Injective (linEval Φ)`, `∀ s, 0 < ρ s`, `IsQNPG`,
`IsDSPILFAAlg`, and `vFunc (π 0) ≠ vStar`. -/
theorem exists_nontrivial_lfa_dspi_qnpg_witness :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 2))
      (Φ : Bool → Bool → Fin 3 → ℝ) (ρ : PMF Bool)
      (α β : ℕ → ℝ) (θ wStar : ℕ → Fin 3 → ℝ) (π : ℕ → Bool → PMF Bool),
      P false false ≠ P true true ∧ r false false ≠ r false true ∧
      Fintype.card (Fin 3) < Fintype.card (Bool × Bool) ∧
      Function.Injective (linEval Φ) ∧
      (∀ s, 0 < ρ s) ∧
      α 0 = Real.log (Fintype.card Bool) ∧
      (∀ j ≥ 1, α j = Real.log (Fintype.card Bool) * 2 ^ (j - 1)) ∧
      β 0 = 1 ∧ (∀ j ≥ 1, β j = 1 / 2) ∧
      IsQNPG P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ α θ wStar π ∧
      IsDSPILFAAlg P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ
        InformationTheory.pmfShannonEntropyReal (α 0)⁻¹ β wStar π ∧
      (∀ k, ‖linEval Φ (wStar k) - qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖ = 1 / 4) ∧
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) ≠
        vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := by
  let P : Bool → Bool → PMF Bool := fun s a ↦
    if s = false ∧ a = false then PMF.pure false else PMF.pure true
  let r : Bool → Bool → ℝ := fun s a ↦
    match s, a with
    | false, false => 0
    | false, true => 1
    | true, false => 1 / 4
    | true, true => 3 / 4
  have hmdp : IsDiscountedMDP P r (1 / 2) := by
    rw [isDiscountedMDP_iff]
    refine ⟨fun s a ↦ ?_, by norm_num, by norm_num⟩
    cases s <;> cases a <;> dsimp only [r] <;> norm_num
  have hP_ne : P false false ≠ P true true := by
    intro h
    have h1 := congr_arg (fun μ : PMF Bool ↦ μ false) h
    simp [P, PMF.pure_apply] at h1
  let Φ : Bool → Bool → Fin 3 → ℝ := fun s a ↦
    match s, a with
    | false, false => ![1, 0, 0]
    | false, true => ![0, 1, 0]
    | true, _ => ![0, 0, 1]
  have hlin_eval : ∀ w : Fin 3 → ℝ,
      linEval Φ w false false = w 0 ∧ linEval Φ w false true = w 1 ∧
      linEval Φ w true false = w 2 ∧ linEval Φ w true true = w 2 := fun w ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [linEval_apply, Φ, Fin.sum_univ_three]
  have hΦ : Function.Injective (linEval Φ) := fun w₁ w₂ heq ↦ by
    funext j
    fin_cases j
    · have h := congr_fun (congr_fun heq false) false
      rwa [(hlin_eval w₁).1, (hlin_eval w₂).1] at h
    · have h := congr_fun (congr_fun heq false) true
      rwa [(hlin_eval w₁).2.1, (hlin_eval w₂).2.1] at h
    · have h := congr_fun (congr_fun heq true) false
      rwa [(hlin_eval w₁).2.2.1, (hlin_eval w₂).2.2.1] at h
  let ρ : PMF Bool := PMF.uniformFintype Bool
  have hρ : ∀ s, 0 < ρ s := fun s ↦ by
    simp [ρ, PMF.uniformFintype_apply]
  let seq := qnpgSeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ witAlpha
  let θ : ℕ → Fin 3 → ℝ := fun k ↦ (seq k).1
  let π : ℕ → Bool → PMF Bool := fun k ↦ (seq k).2
  let wStar : ℕ → Fin 3 → ℝ :=
    fun k ↦ lfaMinWeight P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ (π k)
  have hqnpg : IsQNPG P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ witAlpha θ wStar π :=
    isQNPG_qnpgSeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ witAlpha
  have hdspi : IsDSPILFAAlg P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ
      InformationTheory.pmfShannonEntropyReal (witAlpha 0)⁻¹ witBeta wStar π :=
    isDSPILFAExplicit_of_isQNPG witAlpha_pos witAlpha_nonneg hqnpg
  have hqnpg_ll := (isQNPG_iff_logLinearPolicy P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ
    witAlpha θ wStar π).mp hqnpg
  have hπ_true : ∀ k, π k true = PMF.uniformFintype Bool := fun k ↦ by
    cases k with
    | zero => exact hqnpg_ll.2.1 true
    | succ k =>
      ext a
      rw [hqnpg_ll.2.2.2.2 k true]
      refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (PMF.apply_ne_top _ a)).mp ?_
      rw [toReal_logLinearPolicy_apply, uniformFintype_bool_toReal_wit, Fintype.sum_bool]
      have h1 : ∀ b : Bool, ∑ j : Fin 3, Φ true b j * θ (k + 1) j = θ (k + 1) 2 := fun b ↦ by
        simp [Φ, Fin.sum_univ_three]
      simp only [h1]
      have hpos := Real.exp_pos (θ (k + 1) 2)
      field_simp [hpos.ne']
      ring
  have hπ_pos : ∀ k s a, 0 < (π k s a).toReal := fun k s a ↦ by
    cases k with
    | zero => rw [hqnpg_ll.2.1 s, uniformFintype_bool_toReal_wit]; norm_num
    | succ k =>
      rw [hqnpg_ll.2.2.2.2 k s, toReal_logLinearPolicy_apply]
      exact div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  have hQ_true : ∀ k, qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) true false = 3 / 4 ∧
      qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) true true = 5 / 4 := fun k ↦ by
    have hq_eq : ∀ a : Bool, qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) true a =
        r true a + (1 / 2) * vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) true := fun a ↦ by
      have h := congr_fun (congr_fun (bellmanQ_qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one
        (π k)) true) a
      rw [bellmanQ_apply] at h
      have hsum : ∑ s' : Bool, (P true a s').toReal *
          ∑ b : Bool, (π k s' b).toReal * qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) s' b =
          vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) true := by
        simp only [P, Bool.true_eq_false, false_and, ↓reduceIte, sum_pure_toReal_wit]
        exact (vFunc_eq_sum_qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) true).symm
      rw [hsum] at h
      exact h.symm
    have hv : vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) true = 1 := by
      have hv_sum := vFunc_eq_sum_qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) true
      rw [Fintype.sum_bool, hπ_true k, uniformFintype_bool_toReal_wit,
        uniformFintype_bool_toReal_wit, hq_eq true, hq_eq false] at hv_sum
      dsimp only [r] at hv_sum
      linarith
    rw [hq_eq false, hq_eq true, hv]; dsimp only [r]; norm_num
  have herr : ∀ k, ‖linEval Φ (wStar k) -
      qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖ = 1 / 4 := fun k ↦ by
    let Q := qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)
    let w₀ : Fin 3 → ℝ := ![Q false false, Q false true, 1]
    have hw₀_min : IsLFARegressionMin P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ (π k) w₀ := by
      rw [isLFARegressionMin_iff]
      intro w
      rw [lfaRegressionLoss_apply, lfaRegressionLoss_apply]
      simp only [Fintype.sum_bool, (hlin_eval w₀).1, (hlin_eval w₀).2.1, (hlin_eval w₀).2.2.1,
        (hlin_eval w₀).2.2.2, (hlin_eval w).1, (hlin_eval w).2.1, (hlin_eval w).2.2.1,
        (hlin_eval w).2.2.2, hπ_true k, uniformFintype_bool_toReal_wit]
      have hQf : Q true false = 3 / 4 := (hQ_true k).1
      have hQt : Q true true = 5 / 4 := (hQ_true k).2
      have hd_f := visitationDist_nonneg P hmdp.gamma_nonneg hmdp.gamma_lt_one ρ (π k) false
      have hd_t := visitationDist_nonneg P hmdp.gamma_nonneg hmdp.gamma_lt_one ρ (π k) true
      have hp_f : 0 ≤ (π k false false).toReal := ENNReal.toReal_nonneg
      have hp_t : 0 ≤ (π k false true).toReal := ENNReal.toReal_nonneg
      have h1 : 0 ≤ visitationDist P hmdp.gamma_nonneg hmdp.gamma_lt_one ρ (π k) false *
          (π k false false).toReal * (Q false false - w 0) ^ 2 := by positivity
      have h2 : 0 ≤ visitationDist P hmdp.gamma_nonneg hmdp.gamma_lt_one ρ (π k) false *
          (π k false true).toReal * (Q false true - w 1) ^ 2 := by positivity
      have h3 : (3 / 4 - (1 : ℝ)) ^ 2 + (5 / 4 - (1 : ℝ)) ^ 2 ≤
          (3 / 4 - w 2) ^ 2 + (5 / 4 - w 2) ^ 2 := by nlinarith [sq_nonneg (w 2 - 1)]
      have h4 : visitationDist P hmdp.gamma_nonneg hmdp.gamma_lt_one ρ (π k) true * (1 / 2) *
            ((3 / 4 - (1 : ℝ)) ^ 2 + (5 / 4 - (1 : ℝ)) ^ 2) ≤
          visitationDist P hmdp.gamma_nonneg hmdp.gamma_lt_one ρ (π k) true * (1 / 2) *
            ((3 / 4 - w 2) ^ 2 + (5 / 4 - w 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have hw0_0 : w₀ 0 = Q false false := rfl
      have hw0_1 : w₀ 1 = Q false true := rfl
      have hw0_2 : w₀ 2 = 1 := rfl
      rw [hw0_0, hw0_1, hw0_2]
      dsimp only [Q] at h1 h2 hQf hQt ⊢
      rw [hQf, hQt]
      linarith
    have hw_eq : wStar k = w₀ := eq_of_isLFARegressionMin P r hmdp.gamma_nonneg hmdp.gamma_lt_one hΦ
      (fun s a ↦ mul_pos (visitationDist_pos P hmdp.gamma_nonneg hmdp.gamma_lt_one hρ (π k) s)
        (hπ_pos k s a))
      (hqnpg_ll.2.2.1 k) hw₀_min
    have hdiff : ∀ s a, |linEval Φ (wStar k) s a - Q s a| ≤ 1 / 4 := fun s a ↦ by
      rw [hw_eq]
      cases s <;> cases a
      · rw [(hlin_eval w₀).1]; simp [w₀]
      · rw [(hlin_eval w₀).2.1]; simp [w₀]
      · rw [(hlin_eval w₀).2.2.1]; dsimp only [Q]; rw [(hQ_true k).1]; simp [w₀]; norm_num
      · rw [(hlin_eval w₀).2.2.2]; dsimp only [Q]; rw [(hQ_true k).2]; simp [w₀]; norm_num
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro s
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro a
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hdiff s a
    · have h1 := norm_le_pi_norm (linEval Φ (wStar k) - Q) true
      have h2 := norm_le_pi_norm ((linEval Φ (wStar k) - Q) true) false
      rw [Pi.sub_apply, hw_eq] at h1
      rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, hw_eq, (hlin_eval w₀).2.2.1] at h2
      dsimp only [Q] at h1 h2
      rw [(hQ_true k).1] at h2
      have h3 : |(w₀ 2 : ℝ) - 3 / 4| = 1 / 4 := by simp [w₀]; norm_num
      rw [hw_eq]
      linarith
  have hvStar :
      vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one = fun s ↦ if s then 3 / 2 else 7 / 4 :=
    vStar_eq_of_fixed_wit P r hmdp.gamma_nonneg hmdp.gamma_lt_one
      (fun s ↦ if s then 3 / 2 else 7 / 4) fun s ↦ by
      rw [bool_sup'_eq_wit]
      cases s <;> dsimp only [P, r] <;> simp only [Bool.true_eq_false, false_and, true_and,
        ↓reduceIte, sum_pure_toReal_wit] <;> norm_num
  have hnonopt : vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) ≠
      vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := fun heq ↦ by
    have h := congr_fun heq true
    have hv0_t : vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) true = 1 := by
      have hv_sum := vFunc_eq_sum_qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) true
      rw [Fintype.sum_bool, hπ_true 0, uniformFintype_bool_toReal_wit,
        uniformFintype_bool_toReal_wit, (hQ_true 0).1, (hQ_true 0).2] at hv_sum
      linarith
    rw [hv0_t, hvStar] at h
    norm_num at h
  exact ⟨P, r, hmdp, Φ, ρ, witAlpha, witBeta, θ, wStar, π, hP_ne, by simp [r], by decide, hΦ, hρ,
    witAlpha_zero, fun _ hj ↦ witAlpha_ge_one hj, witBeta_zero, fun _ hj ↦ witBeta_half hj,
    hqnpg, hdspi, herr, hnonopt⟩

/-- Non-degenerate three-state (`2` non-terminal states + `s_tm`), two-action SSP MDP with
multi-step non-terminal transitions jointly inhabiting `IsSSP`, `AllProper`,
`ProperInitialAssumption`, `IsSSPNPG`, `IsSSPDSPIExplicit`, and `IsSSPDSPIBellman` with
`sspVFunc (π 0) ≠ sspVStar`. -/
theorem exists_nontrivial_ssp_dspi_npg_witness :
    ∃ (P : Fin 3 → Bool → PMF (Fin 3)) (r : Fin 3 → Bool → ℝ)
      (hAll : AllProper (2 : Fin 3) P)
      (α β : ℕ → ℝ) (θ : ℕ → NonTerm (Fin 3) 2 → Bool → ℝ)
      (π : ℕ → NonTerm (Fin 3) 2 → PMF Bool),
      have _ : Nonempty (NonTerm (Fin 3) 2) := ⟨⟨0, by decide⟩⟩
      IsSSP (2 : Fin 3) P r ∧
      P 0 false ≠ P 0 true ∧ r 0 false ≠ r 0 true ∧
      α 0 = Real.log (Fintype.card Bool) ∧
      (∀ j ≥ 1, α j = Real.log (Fintype.card Bool) * 2 ^ (j - 1)) ∧
      ProperInitialAssumption (2 : Fin 3) P r (π 0) ∧
      IsSSPNPG (2 : Fin 3) P r α θ π ∧
      IsSSPDSPIExplicit (2 : Fin 3) P r InformationTheory.pmfShannonEntropyReal (α 0)⁻¹ β π ∧
      IsSSPDSPIBellman (2 : Fin 3) P r InformationTheory.pmfShannonEntropyReal (α 0)⁻¹ β π ∧
      sspVFunc (2 : Fin 3) P r (π 0) ≠ sspVStar (2 : Fin 3) P r hAll := by
  let P : Fin 3 → Bool → PMF (Fin 3) := fun s a ↦
    if s = 0 then (if a then PMF.pure 2 else PMF.pure 1) else PMF.pure 2
  let r : Fin 3 → Bool → ℝ := fun s a ↦
    if s = 2 then 0 else if a then -1 / 2 else -1
  have hSSP : IsSSP (2 : Fin 3) P r := by
    rw [isSSP_iff]
    refine ⟨fun s a ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    by_cases hs : s = 2 <;> cases a <;> norm_num [r, hs]
  have hcard : Fintype.card (NonTerm (Fin 3) 2) = 2 := by decide
  let s₀ : NonTerm (Fin 3) 2 := ⟨0, by decide⟩
  let s₁ : NonTerm (Fin 3) 2 := ⟨1, by decide⟩
  have hAll : AllProper (2 : Fin 3) P := by
    rw [allProper_iff]; intro σ; rw [isProper_iff_pow_sum_lt_one, hcard]; intro s
    have hpow0 : ∀ u v : NonTerm (Fin 3) 2, ((sspSubMatrix (2 : Fin 3) P σ) ^ 2) u v = 0 := by
      intro u v
      rw [sq, Matrix.mul_apply, sum_nonTerm_fin3_wit]
      have h0 : sspSubMatrix (2 : Fin 3) P σ u s₀ = 0 := by
        rw [sspSubMatrix_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rcases nonTerm_fin3_cases_wit u with rfl | rfl <;> cases a <;> simp [s₀, P, PMF.pure_apply]
      have h1 : sspSubMatrix (2 : Fin 3) P σ s₁ v = 0 := by
        rw [sspSubMatrix_apply]
        exact Finset.sum_eq_zero fun a _ ↦ by simp [s₁, P, PMF.pure_apply]
      rw [h0, h1, zero_mul, mul_zero, add_zero]
    simp [hpow0]
  have hP_ne : P 0 false ≠ P 0 true := by
    intro h
    have h1 := congr_arg (fun μ : PMF (Fin 3) ↦ μ 1) h
    simp [P, PMF.pure_apply] at h1
  let θ : ℕ → NonTerm (Fin 3) 2 → Bool → ℝ := fun k ↦ (sspNpgSeq (2 : Fin 3) P r witAlpha k).1
  let π : ℕ → NonTerm (Fin 3) 2 → PMF Bool := fun k ↦ (sspNpgSeq (2 : Fin 3) P r witAlpha k).2
  have hnpg : IsSSPNPG (2 : Fin 3) P r witAlpha θ π := isSSPNPG_sspNpgSeq (2 : Fin 3) P r witAlpha
  have hdspi_e := isSSPDSPIExplicit_of_isSSPNPG (2 : Fin 3) P r witAlpha_pos witAlpha_nonneg hnpg
  have hν_bdd : BddAbove (Set.range (InformationTheory.pmfShannonEntropyReal : PMF Bool → ℝ)) :=
    ⟨Real.log (Fintype.card Bool), fun _ ⟨μ, hμ⟩ ↦
      hμ ▸ InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩
  have hdspi_b :=
    isSSPDSPIBellman_of_isSSPDSPIExplicit (2 : Fin 3) P r (inv_nonneg.mpr witAlpha_pos.le)
      witBeta_le_one hν_bdd hdspi_e
  have hInit : ProperInitialAssumption (2 : Fin 3) P r (π 0) :=
    (properInitialAssumption_iff (2 : Fin 3) P r (π 0)).mpr
      ⟨hAll (π 0), (improperUnboundedCost_iff (2 : Fin 3) P r).mpr fun σ hnot ↦
        absurd (hAll σ) hnot⟩
  let _ : Nonempty (NonTerm (Fin 3) 2) := ⟨s₀⟩
  have hp0_s1 : ∀ (a : Bool) (s' : NonTerm (Fin 3) 2), (P s₁.1 a s'.1).toReal = 0 :=
    fun a s' ↦ by simp [s₁, P, PMF.pure_apply]
  have hQstar_s1 : ∀ a : Bool, sspQStar (2 : Fin 3) P r hAll s₁ a = r 1 a := fun a ↦ by
    have hfp := congr_fun (congr_fun (sspOptBellmanQ_sspQStar P r hAll) s₁) a
    rw [sspOptBellmanQ_apply] at hfp
    have hsum0 : ∑ s' : NonTerm (Fin 3) 2, (P s₁.1 a s'.1).toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ sspQStar (2 : Fin 3) P r hAll s' b) = 0 :=
      Finset.sum_eq_zero fun s' _ ↦ by rw [hp0_s1 a s', zero_mul]
    rw [hsum0, add_zero] at hfp
    exact hfp.symm
  have hVstar_s1 : sspVStar (2 : Fin 3) P r hAll s₁ = -1 / 2 := by
    rw [sspVStar_apply, bool_sup'_eq_wit, hQstar_s1 false, hQstar_s1 true]
    norm_num [r]
  have hQ0_s1 : ∀ a : Bool, sspQFunc (2 : Fin 3) P r (π 0) s₁ a = r 1 a := fun a ↦ by
    have hfp := congr_fun (congr_fun (sspBellmanQ_sspQFunc hSSP (hAll (π 0))) s₁) a
    rw [sspBellmanQ_apply] at hfp
    have hsum0 : ∑ s' : NonTerm (Fin 3) 2, (P s₁.1 a s'.1).toReal *
        (∑ b : Bool, (π 0 s' b).toReal * sspQFunc (2 : Fin 3) P r (π 0) s' b) = 0 :=
      Finset.sum_eq_zero fun s' _ ↦ by rw [hp0_s1 a s', zero_mul]
    rw [hsum0, add_zero] at hfp
    exact hfp.symm
  have hV0_s1 : sspVFunc (2 : Fin 3) P r (π 0) s₁ = -3 / 4 := by
    rw [sspVFunc_apply, Fintype.sum_bool, hQ0_s1 true, hQ0_s1 false]
    have hπ0_eq : π 0 s₁ = PMF.uniformFintype Bool := by simp [π, sspNpgSeq_zero]
    rw [hπ0_eq, uniformFintype_bool_toReal_wit, uniformFintype_bool_toReal_wit]
    norm_num [r]
  have hnonopt : sspVFunc (2 : Fin 3) P r (π 0) ≠ sspVStar (2 : Fin 3) P r hAll := fun heq ↦ by
    have h := congr_fun heq s₁; rw [hV0_s1, hVstar_s1] at h; norm_num at h
  exact ⟨P, r, hAll, witAlpha, witBeta, θ, π, hSSP, hP_ne, by norm_num [r], witAlpha_zero,
    fun _ hj ↦ witAlpha_ge_one hj, hInit, hnpg, hdspi_e, hdspi_b, hnonopt⟩

/-- Three-state, two-action SSP MDP demonstrating that `ProperInitialAssumption` is strictly
weaker than `AllProper`: `¬ AllProper` holds (an improper looping policy exists with infinite
expected cost), while the uniform initial NPG policy satisfies `ProperInitialAssumption` and every
SSP NPG / DSPI iterate remains proper and monotonically improves `sspQFunc`. -/
theorem exists_nontrivial_ssp_weak_proper_witness :
    ∃ (P : Fin 3 → Bool → PMF (Fin 3)) (r : Fin 3 → Bool → ℝ)
      (α β : ℕ → ℝ) (θ : ℕ → NonTerm (Fin 3) 2 → Bool → ℝ)
      (π : ℕ → NonTerm (Fin 3) 2 → PMF Bool),
      IsSSP (2 : Fin 3) P r ∧
      ¬ AllProper (2 : Fin 3) P ∧
      ProperInitialAssumption (2 : Fin 3) P r (π 0) ∧
      IsSSPNPG (2 : Fin 3) P r α θ π ∧
      IsSSPDSPIBellman (2 : Fin 3) P r InformationTheory.pmfShannonEntropyReal (α 0)⁻¹ β π ∧
      ∀ k : ℕ, IsProper (2 : Fin 3) P (π k) ∧
        sspQFunc (2 : Fin 3) P r (π k) ≤ sspQFunc (2 : Fin 3) P r (π (k + 1)) := by
  let P : Fin 3 → Bool → PMF (Fin 3) := fun s a ↦
    if s = 0 then (if a then PMF.pure 2 else PMF.pure 0) else PMF.pure 2
  let r : Fin 3 → Bool → ℝ := fun s _ ↦ if s = 2 then 0 else -1
  have hSSP : IsSSP (2 : Fin 3) P r := by
    rw [isSSP_iff]
    refine ⟨fun s _ ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    by_cases hs : s = 2 <;> simp [r, hs]
  let s₀ : NonTerm (Fin 3) 2 := ⟨0, by decide⟩
  let s₁ : NonTerm (Fin 3) 2 := ⟨1, by decide⟩
  have hcard : Fintype.card (NonTerm (Fin 3) 2) = 2 := by decide
  have hsub_sq : ∀ σ : NonTerm (Fin 3) 2 → PMF Bool,
      (∀ v : NonTerm (Fin 3) 2, ((sspSubMatrix (2 : Fin 3) P σ) ^ 2) s₁ v = 0) ∧
      ((sspSubMatrix (2 : Fin 3) P σ) ^ 2) s₀ s₀ = ((σ s₀ false).toReal) ^ 2 ∧
      ((sspSubMatrix (2 : Fin 3) P σ) ^ 2) s₀ s₁ = 0 := fun σ ↦ by
    have hm_s1 : ∀ v : NonTerm (Fin 3) 2, sspSubMatrix (2 : Fin 3) P σ s₁ v = 0 := fun v ↦ by
      rw [sspSubMatrix_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [s₁, P, PMF.pure_apply]
    have hm_s01 : sspSubMatrix (2 : Fin 3) P σ s₀ s₁ = 0 := by
      rw [sspSubMatrix_apply, Fintype.sum_bool]
      simp [s₀, s₁, P, PMF.pure_apply]
    have hm_s00 : sspSubMatrix (2 : Fin 3) P σ s₀ s₀ = (σ s₀ false).toReal := by
      rw [sspSubMatrix_apply, Fintype.sum_bool]
      simp [s₀, P, PMF.pure_apply]
    refine ⟨fun v ↦ ?_, ?_, ?_⟩
    · rw [sq, Matrix.mul_apply, sum_nonTerm_fin3_wit, hm_s1 s₀, hm_s1 s₁]; ring
    · rw [sq, Matrix.mul_apply, sum_nonTerm_fin3_wit, hm_s00, hm_s01, hm_s1 s₀]; ring
    · rw [sq, Matrix.mul_apply, sum_nonTerm_fin3_wit, hm_s01, hm_s1 s₁]; ring
  have hnotAll : ¬ AllProper (2 : Fin 3) P := by
    rw [allProper_iff]; push Not
    refine ⟨fun _ ↦ PMF.pure false, ?_⟩
    rw [isProper_iff_pow_sum_lt_one, hcard]; push Not
    refine ⟨s₀, ?_⟩
    obtain ⟨_, h00, h01⟩ := hsub_sq (fun _ ↦ PMF.pure false)
    rw [sum_nonTerm_fin3_wit, h00, h01]
    simp [PMF.pure_apply]
  have hImp : ImproperUnboundedCost (2 : Fin 3) P r := by
    rw [improperUnboundedCost_iff]
    intro σ hnot
    rw [isProper_iff_pow_sum_lt_one, hcard] at hnot
    push Not at hnot
    obtain ⟨u, hu⟩ := hnot
    obtain ⟨hs1, h00, h01⟩ := hsub_sq σ
    have hp_one : (σ s₀ false).toReal = 1 := by
      rcases nonTerm_fin3_cases_wit u with rfl | rfl
      · rw [sum_nonTerm_fin3_wit, h00, h01, add_zero] at hu
        have hle1 : (σ s₀ false).toReal ≤ 1 :=
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
        have hnn : 0 ≤ (σ s₀ false).toReal := ENNReal.toReal_nonneg
        nlinarith
      · rw [sum_nonTerm_fin3_wit, hs1 s₀, hs1 s₁] at hu
        norm_num at hu
    have hp_zero : (σ s₀ true).toReal = 0 := by linarith [pmf_bool_sum_toReal_wit (σ s₀)]
    refine ⟨s₀, false, ?_⟩
    by_contra hne_top
    have hsumm := (sspCostSeries_ne_top_iff_summable hSSP σ s₀ false).mp hne_top
    have hterm_const : ∀ k : ℕ, sspQTerm (2 : Fin 3) P r σ k s₀ false = -1 := fun k ↦ by
      rw [← sspPolicyTransition_iterate_reward_eq_sspQTerm hSSP]
      induction k with
      | zero => simp [s₀, r]
      | succ k ih =>
        rw [Function.iterate_succ_apply', sspPolicyTransition_apply, sum_nonTerm_fin3_wit]
        have hp_s1 : (P s₀.1 false s₁.1).toReal = 0 := by simp [s₀, s₁, P, PMF.pure_apply]
        have hp_s0 : (P s₀.1 false s₀.1).toReal = 1 := by simp [s₀, P, PMF.pure_apply]
        change (P s₀.1 false s₀.1).toReal *
            (∑ b : Bool, (σ s₀ b).toReal * ((sspPolicyTransition (2 : Fin 3) P σ)^[k] _ s₀ b)) +
          (P s₀.1 false s₁.1).toReal * (∑ b : Bool,
            (σ s₁ b).toReal * ((sspPolicyTransition (2 : Fin 3) P σ)^[k] _ s₁ b)) = -1
        rw [hp_s0, hp_s1, zero_mul, add_zero, one_mul, Fintype.sum_bool, hp_zero, hp_one,
          zero_mul, zero_add, one_mul, ih]
    simp_rw [hterm_const] at hsumm
    have hlim := hsumm.tendsto_atTop_zero
    have hm1 : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at hm1
  let α : ℕ → ℝ := fun _ ↦ Real.log 2
  have hα0 : 0 < α 0 := Real.log_pos one_lt_two
  have hα_nn : ∀ k, 0 ≤ α k := fun _ ↦ hα0.le
  let β : ℕ → ℝ := fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i
  have hβ_bounds : ∀ k, 0 < β k ∧ β k ≤ 1 := fun k ↦ by
    have hS : 0 < ∑ i ∈ Finset.range (k + 1), α i := by
      induction k with
      | zero => simpa using hα0
      | succ k ih => rw [Finset.sum_range_succ]; linarith [hα_nn (k + 1)]
    exact ⟨div_pos hα0 hS, (div_le_one hS).mpr
      (Finset.single_le_sum (fun i _ ↦ hα_nn i) (Finset.self_mem_range_succ k))⟩
  let θ : ℕ → NonTerm (Fin 3) 2 → Bool → ℝ := fun k ↦ (sspNpgSeq (2 : Fin 3) P r α k).1
  let π : ℕ → NonTerm (Fin 3) 2 → PMF Bool := fun k ↦ (sspNpgSeq (2 : Fin 3) P r α k).2
  have hnpg : IsSSPNPG (2 : Fin 3) P r α θ π := isSSPNPG_sspNpgSeq (2 : Fin 3) P r α
  have hdspi_e := isSSPDSPIExplicit_of_isSSPNPG (2 : Fin 3) P r hα0 hα_nn hnpg
  have hν_bdd : BddAbove (Set.range (InformationTheory.pmfShannonEntropyReal : PMF Bool → ℝ)) :=
    ⟨Real.log (Fintype.card Bool), fun _ ⟨μ, hμ⟩ ↦
      hμ ▸ InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩
  have hdspi_b := isSSPDSPIBellman_of_isSSPDSPIExplicit (2 : Fin 3) P r (inv_nonneg.mpr hα0.le)
    (fun k ↦ (hβ_bounds k).2) hν_bdd hdspi_e
  have hprop0 : IsProper (2 : Fin 3) P (π 0) := by
    rw [isProper_iff_pow_sum_lt_one, hcard]
    intro u
    obtain ⟨hs1, h00, h01⟩ := hsub_sq (π 0)
    rcases nonTerm_fin3_cases_wit u with rfl | rfl
    · rw [sum_nonTerm_fin3_wit, h00, h01]
      have hπ0_eq : π 0 s₀ = PMF.uniformFintype Bool := by simp [π, sspNpgSeq_zero]
      rw [hπ0_eq, uniformFintype_bool_toReal_wit]
      norm_num
    · rw [sum_nonTerm_fin3_wit, hs1 s₀, hs1 s₁]; norm_num
  have hInit : ProperInitialAssumption (2 : Fin 3) P r (π 0) :=
    (properInitialAssumption_iff (2 : Fin 3) P r (π 0)).mpr ⟨hprop0, hImp⟩
  refine ⟨P, r, α, β, θ, π, hSSP, hnotAll, hInit, hnpg, hdspi_b, fun k ↦
    ssp_dspi_proper_and_mono_of_weak hSSP (inv_nonneg.mpr hα0.le) hβ_bounds hν_bdd hInit
      hdspi_b k⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_10671
end
end
