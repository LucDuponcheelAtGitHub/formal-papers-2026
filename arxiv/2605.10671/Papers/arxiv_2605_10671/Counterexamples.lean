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
public import Papers.arxiv_2605_10671.SSPConvergence

import Mathlib.Analysis.Complex.Exponential
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples and Refutations for Statement Discrepancies

Genuine-carrier counterexamples and refutations verifying every statement discrepancy documented in
`README.md#formalization-notes` under all standing assumptions of the paper (`IsDiscountedMDP`
with rewards in $[0, 1]$ and $\gamma \in (0, 1)$, or `IsSSP` and `AllProper` with rewards in
$[-1, 0]$), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `counterexample_isPIBellman_unreachable`: two-state discounted MDP satisfying `IsDiscountedMDP`
  and `IsPIBellman` (as well as `IsDSPIBellman` with $\nu = 0, \tau = 0, \beta \equiv 1$) where an
  unreachable state prevents $\|V^* - V^{\pi_k}\|_\infty \le \gamma^k \|V^* - V^{\pi_0}\|_\infty$
  for all $k \ge 2$ and violates the unshifted translation bound under `IsDSPIBellman` alone.
- `counterexample_isSSPDSPIBellman_unreachable`: three-state SSP MDP satisfying `IsSSP` and
  `AllProper` where an unreachable non-terminal state admits an `IsSSPDSPIBellman` sequence
  diverging from the unique `IsSSPNPG` trajectory.
- `counterexample_dspi_complexity_off_by_one`: two-state, two-action discounted MDP with a
  concave, nonnegative, $[0, 1]$-bounded regularizer $\nu$ ($\tau = 1, \nu_{\max} = 1$) refuting
  the unshifted iteration threshold $k \ge 2(1 - \gamma)^{-1}\log(\epsilon^{-1}(1 - \gamma)^{-1})$
  at $k = 1$.
- `counterexample_npg_complexity_off_by_one`: two-state, $1296$-action discounted MDP refuting
  the unshifted Natural Policy Gradient complexity threshold at $k = 1$ with Shannon entropy.
- `counterexample_unrestarted_dpi_arbitrary_horizon`,
  `counterexample_unrestarted_dpi_strong_polynomial`: two-state, two-action discounted MDP family
  ($\gamma = 1/2, \beta = 1/2$) proving that unrestarted deterministic DPI (`IsDPIBellman`,
  `IsDPIExplicit`, and `dpiSeq` under any tie-breaking linear order) can remain strictly
  suboptimal for arbitrarily many iterations $k \le K + 1$, refuting Theorem 3 as literally
  stated for unrestarted $\beta \in (0, 1)$.
- `counterexample_dpi_certificate_optimal_init`: equality case showing necessity of
  $\mathcal{H}^{\pi_0}(Q^*) \ne Q^*$ for strict Bellman-residual decrease.
- `counterexample_weightedNorm_strict_lt_at_optimal`: equality case $\|Q^* - Q^{\pi_0}\|_\xi =
  \|Q^* - Q^{\pi_0}\|_\infty = 0$ when $\pi_0$ is optimal in an SSP MDP.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2605.10671v1`):
- Section 4.1 ( and its unlabeled complexity corollary, `Paper.tex:247–249`).
- Section 4.2 (, `Paper.tex:271–273`).
- Section 4.3 and Appendix B.5 (, ,
  , `Paper.tex:292–296, 745–748, 801–806`).
- Appendices B.1 and B.4 (, , `Paper.tex:508–510, 622–628`).
- Appendices D.2 and D.6 (, ,
  , `Paper.tex:1262–1264, 1411, 1435–1441`).

## Formalization Notes

Provides the compiling counterexamples and refutations cited in `README.md#formalization-notes`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2605_10671

section SharedHelpers

private lemma sum_pure_toReal {α : Type*} [Fintype α] (a₀ : α) (f : α → ℝ) :
    ∑ a : α, (PMF.pure a₀ a).toReal * f a = f a₀ := by
  classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]

private lemma vFunc_eq_of_fixed {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)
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

private lemma vStar_eq_of_fixed {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v : S → ℝ)
    (hv : ∀ s : S, Finset.univ.sup' Finset.univ_nonempty
      (fun a : A ↦ r s a + γ * ∑ s' : S, (P s a s').toReal * v s') = v s) :
    vStar P r hγ₀ hγ₁ = v := by
  rw [vStar_def]
  symm
  refine ProbabilityTheory.optValue_unique P r hγ₀ hγ₁ ?_
  ext s
  rw [ProbabilityTheory.optBellmanOp_apply]
  simpa only [ProbabilityTheory.bellmanActionVal_def] using hv s

private lemma bool_sup'_eq (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty f fun b _ ↦ ?_
    cases b <;> [exact le_max_left _ _; exact le_max_right _ _]
  · exact max_le (Finset.le_sup' f (Finset.mem_univ false))
      (Finset.le_sup' f (Finset.mem_univ true))

private lemma pmf_bool_sum_toReal (μ : PMF Bool) :
    (μ false).toReal + (μ true).toReal = 1 := by
  simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal_eq_one μ

private lemma norm_bool_eq {f : Bool → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf0 : |f false| ≤ c) (hf1 : |f true| ≤ c)
    (hge : |f false| = c ∨ |f true| = c) : ‖f‖ = c := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg hc).mpr fun b ↦ ?_
    cases b <;> simpa only [Real.norm_eq_abs]
  · rcases hge with h | h
    · rw [← h]; simpa only [Real.norm_eq_abs] using norm_le_pi_norm f false
    · rw [← h]; simpa only [Real.norm_eq_abs] using norm_le_pi_norm f true

end SharedHelpers

/-! ### 1. Unreachable-State Ambiguity in Bellman-Operator Formulations -/

section UnreachableStateCounterexamples

/-- In a two-state, two-action discounted MDP (`S = Bool`, `A = Bool`, `γ = 1 / 2`) where state
`true` has zero incoming transition probability, there exists a policy sequence `π` satisfying
both `IsPIBellman` and `IsDSPIBellman` (with `ν = 0, τ = 0, β ≡ 1`) whose value suboptimality
remains `‖V^* - V^{π_k}‖ = 1 > (1 / 2)^k ‖V^* - V^{π_0}‖` for every `k ≥ 2`, while
`‖Q^* - Q̄_2‖ = 0 < 1 = ‖V^* - V^{π_2}‖`. -/
theorem counterexample_isPIBellman_unreachable :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 2)) (π : ℕ → Bool → PMF Bool),
      IsPIBellman P r (1 / 2) hmdp.gamma_nonneg hmdp.gamma_lt_one π ∧
      IsDSPIBellman P r hmdp.gamma_nonneg hmdp.gamma_lt_one 0 0 (fun _ ↦ 1) π ∧
      ‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ 1) π 2‖ = 0 ∧
      ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 2)‖ = 1 ∧
      ∀ k ≥ 2,
        (1 / 2 : ℝ) ^ k * ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
            vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0)‖ <
          ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
            vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖ := by
  let P : Bool → Bool → PMF Bool := fun _ _ ↦ PMF.pure false
  let r : Bool → Bool → ℝ := fun _ a ↦ if a then 1 else 0
  have hmdp : IsDiscountedMDP P r (1 / 2) := by
    rw [isDiscountedMDP_iff]
    exact ⟨fun _ a ↦ by cases a <;> norm_num [r], by norm_num, by norm_num⟩
  let π : ℕ → Bool → PMF Bool
    | 0 => fun _ ↦ PMF.pure false
    | _ + 1 => fun s ↦ if s then PMF.pure false else PMF.pure true
  have hvStar : vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one = fun _ ↦ 2 := by
    refine vStar_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ 2) fun s ↦ ?_
    rw [bool_sup'_eq]
    dsimp only [P, r]
    rw [sum_pure_toReal]
    norm_num
  have hv0 : vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) = fun _ ↦ 0 := by
    refine vFunc_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) (fun _ ↦ 0) fun s ↦ ?_
    simp [π, P, r]
  have hvk : ∀ m : ℕ, vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π (m + 1)) =
      fun s ↦ if s then 1 else 2 := fun m ↦ by
    refine vFunc_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π (m + 1))
      (fun s ↦ if s then 1 else 2) fun s ↦ ?_
    dsimp only [π, P, r]
    simp only [sum_pure_toReal]
    cases s <;> simp [PMF.pure_apply]; norm_num
  have hq0 : ∀ s a, qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) s a = r s a :=
    fun s a ↦ by
      rw [qFunc_apply, ProbabilityTheory.bellmanActionVal_def, hv0]
      simp
  have hqk : ∀ m s a, qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π (m + 1)) s a =
      qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s a := fun m s a ↦ by
    rw [qFunc_apply, qStar_apply, ProbabilityTheory.bellmanActionVal_def,
      ProbabilityTheory.bellmanActionVal_def, hvk m, hvStar]
    dsimp only [P]
    rw [sum_pure_toReal, sum_pure_toReal]
    simp
  have hpi : IsPIBellman P r (1 / 2) hmdp.gamma_nonneg hmdp.gamma_lt_one π := by
    rw [isPIBellman_iff]
    intro k; ext s a
    rw [bellmanQ_apply, optBellmanQ_apply, sum_pure_toReal false, sum_pure_toReal false,
      bool_sup'_eq]
    cases k with
    | zero =>
      have hπ1 : π 1 false = PMF.pure true := rfl
      rw [hπ1, sum_pure_toReal, hq0, hq0]; norm_num [r]
    | succ m =>
      have hπs : π (m + 2) false = PMF.pure true := rfl
      rw [hπs, sum_pure_toReal, hqk m, hqk m, qStar_apply, qStar_apply,
        ProbabilityTheory.bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def,
        hvStar, sum_pure_toReal false]
      norm_num [r]
  have hdspi : IsDSPIBellman P r hmdp.gamma_nonneg hmdp.gamma_lt_one 0 0 (fun _ ↦ 1) π := by
    refine isDSPIBellman_zero_of_isDPIBellman P r ((isDPIBellman_iff P r hmdp.gamma_nonneg
      hmdp.gamma_lt_one (fun _ ↦ 1) π).mpr ⟨fun k ↦ (isDeterministicPolicy_iff _).mpr fun s ↦ ?_,
        fun k ↦ ?_⟩)
    · cases k with
      | zero => exact ⟨false, rfl⟩
      | succ m => cases s <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]
    · have hbar : dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ 1) π (k + 1) =
          qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) := by
        ext s a; simp [dspiQbar_apply]
      rw [hbar]; exact hpi k
  have hnorm0 : ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0)‖ = 2 := by
    rw [hvStar, hv0]
    refine norm_bool_eq (by norm_num) ?_ ?_ (Or.inl ?_) <;> norm_num
  have hnormk : ∀ m : ℕ, ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π (m + 1))‖ = 1 := fun m ↦ by
    rw [hvStar, hvk m]
    refine norm_bool_eq zero_le_one ?_ ?_ (Or.inr ?_) <;> simp <;> norm_num
  have hbar2 : qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ 1) π 2 = 0 := by
    ext s a
    rw [Pi.sub_apply, Pi.sub_apply, dspiQbar_apply, hqk 0]
    simp
  refine ⟨P, r, hmdp, π, hpi, hdspi, by rw [hbar2, norm_zero], hnormk 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  rw [hnorm0, hnormk m]
  have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

/-- In a three-state SSP MDP (`S₀ = Fin 3`, `s_tm = 2`, `A = Bool`) satisfying `IsSSP` and
`AllProper` where every transition enters `s_tm` in one step (so non-terminal states have zero
incoming probability from non-terminal states), there exist the canonical `IsSSPNPG` trajectory
`(θ', π')` and a distinct policy sequence `π ≠ π'` satisfying `IsSSPDSPIBellman` with Shannon
entropy, `τ = (α 0)⁻¹`, and `β_k = α_k / ∑_{i=0}^k α_i` whose value gap remains `1` for all
`k ≥ 1`. -/
theorem counterexample_isSSPDSPIBellman_unreachable :
    ∃ (P : Fin 3 → Bool → PMF (Fin 3)) (r : Fin 3 → Bool → ℝ)
      (hAll : AllProper (2 : Fin 3) P)
      (α : ℕ → ℝ) (θ' : ℕ → NonTerm (Fin 3) 2 → Bool → ℝ)
      (π π' : ℕ → NonTerm (Fin 3) 2 → PMF Bool),
      have _ : Nonempty (NonTerm (Fin 3) 2) := ⟨⟨0, by decide⟩⟩
      IsSSP (2 : Fin 3) P r ∧
      0 < α 0 ∧ (∀ k, 0 ≤ α k) ∧
      IsSSPNPG (2 : Fin 3) P r α θ' π' ∧
      IsSSPDSPIBellman (2 : Fin 3) P r InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
        (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π ∧
      π ≠ π' ∧
      ∀ k ≥ 1, ‖sspVStar (2 : Fin 3) P r hAll - sspVFunc (2 : Fin 3) P r (π k)‖ = 1 := by
  let P : Fin 3 → Bool → PMF (Fin 3) := fun _ _ ↦ PMF.pure 2
  let r : Fin 3 → Bool → ℝ := fun s a ↦ if s = 2 then 0 else if a then 0 else -1
  have hSSP : IsSSP (2 : Fin 3) P r := by
    rw [isSSP_iff]
    refine ⟨fun s a ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    by_cases hs : s = 2 <;> cases a <;> simp [r, hs]
  have hSubZero : ∀ σ : NonTerm (Fin 3) 2 → PMF Bool, sspSubMatrix (2 : Fin 3) P σ = 0 :=
    fun σ ↦ by
      ext s s'
      rw [sspSubMatrix_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [P, PMF.pure_apply]
  have hAll : AllProper (2 : Fin 3) P := by
    rw [allProper_iff]
    intro σ
    rw [isProper_iff_pow_sum_lt_one]
    intro s
    have hcard : Fintype.card (NonTerm (Fin 3) 2) ≠ 0 := by
      have : Nonempty (NonTerm (Fin 3) 2) := ⟨⟨0, by decide⟩⟩
      exact Fintype.card_ne_zero
    rw [hSubZero σ, zero_pow hcard]
    simp
  let α : ℕ → ℝ := fun _ ↦ Real.log 2
  have hα0 : 0 < α 0 := Real.log_pos one_lt_two
  have hα : ∀ k, 0 ≤ α k := fun _ ↦ hα0.le
  let θ' : ℕ → NonTerm (Fin 3) 2 → Bool → ℝ := fun k ↦ (sspNpgSeq (2 : Fin 3) P r α k).1
  let π' : ℕ → NonTerm (Fin 3) 2 → PMF Bool := fun k ↦ (sspNpgSeq (2 : Fin 3) P r α k).2
  have hnpg : IsSSPNPG (2 : Fin 3) P r α θ' π' := isSSPNPG_sspNpgSeq (2 : Fin 3) P r α
  obtain ⟨hnpg_init, _, _, hnpg_step⟩ := (isSSPNPG_iff (2 : Fin 3) P r α θ' π').mp hnpg
  obtain ⟨_, _, _, hgibbs⟩ := (isSSPNPG_iff_gibbs (2 : Fin 3) P r α θ' π').mp hnpg
  let π : ℕ → NonTerm (Fin 3) 2 → PMF Bool
    | 0 => π' 0
    | _ + 1 => fun _ ↦ PMF.pure false
  have hdspi : IsSSPDSPIBellman (2 : Fin 3) P r InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π := by
    rw [isSSPDSPIBellman_iff]
    refine ⟨hnpg_init, fun k ↦ ?_⟩
    ext s a
    rw [sspSmoothBellmanQ_apply, sspSmoothOptBellmanQ_apply]
    have hp0 : ∀ s' : NonTerm (Fin 3) 2, (P s.1 a s'.1).toReal = 0 := fun s' ↦ by
      simp [P, PMF.pure_apply]
    simp [hp0]
  let s₀ : NonTerm (Fin 3) 2 := ⟨0, by decide⟩
  have hne : π ≠ π' := by
    intro heq
    have h1 : (π 1 s₀ true).toReal = (π' 1 s₀ true).toReal := by rw [heq]
    have hlhs : (π 1 s₀ true).toReal = 0 := by simp [π, PMF.pure_apply]
    have hrhs : 0 < (π' 1 s₀ true).toReal := by
      rw [hgibbs 0 s₀, ProbabilityTheory.toReal_gibbsPMF_apply]
      exact ProbabilityTheory.gibbsWeight_pos 1 (θ' 1 s₀) true
    linarith
  let _ : Nonempty (NonTerm (Fin 3) 2) := ⟨s₀⟩
  have hQstar : sspQStar (2 : Fin 3) P r hAll = fun s a ↦ r s.1 a := by
    symm
    refine sspQStar_unique P r hAll ?_
    ext s a
    rw [sspOptBellmanQ_apply]
    have hp0 : ∀ s' : NonTerm (Fin 3) 2, (P s.1 a s'.1).toReal = 0 := fun s' ↦ by
      simp [P, PMF.pure_apply]
    simp [hp0]
  have hVstar : ∀ s : NonTerm (Fin 3) 2, sspVStar (2 : Fin 3) P r hAll s = 0 := fun s ↦ by
    rw [sspVStar_apply, hQstar, bool_sup'_eq]
    simp [r, s.2]
  have hQfalse : sspQFunc (2 : Fin 3) P r (fun _ ↦ PMF.pure false) = fun s a ↦ r s.1 a := by
    symm
    refine sspQFunc_unique hSSP (hAll _) ?_
    ext s a
    rw [sspBellmanQ_apply]
    have hp0 : ∀ s' : NonTerm (Fin 3) 2, (P s.1 a s'.1).toReal = 0 := fun s' ↦ by
      simp [P, PMF.pure_apply]
    simp [hp0]
  have hVfalse : ∀ s : NonTerm (Fin 3) 2,
      sspVFunc (2 : Fin 3) P r (fun _ ↦ PMF.pure false) s = -1 := fun s ↦ by
    rw [sspVFunc_apply, hQfalse, sum_pure_toReal]
    simp [r, s.2]
  refine ⟨P, r, hAll, α, θ', π, π', hSSP, hα0, hα, hnpg, hdspi, hne, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hv_diff : sspVStar (2 : Fin 3) P r hAll - sspVFunc (2 : Fin 3) P r (π (m + 1)) =
      fun _ ↦ 1 := by
    ext s
    dsimp only [Pi.sub_apply, π]
    rw [hVstar s, hVfalse s]
    norm_num
  rw [hv_diff]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  · simp

end UnreachableStateCounterexamples

/-! ### 2. Off-by-One Iteration Threshold in DSPI and NPG Complexity Corollaries -/

section OffByOneComplexityCounterexamples

private def nineTenthsPMF : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal (1 / 10) else ENNReal.ofReal (9 / 10)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private lemma nineTenthsPMF_false_toReal : (nineTenthsPMF false).toReal = 9 / 10 := by
  rw [nineTenthsPMF, PMF.ofFintype_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ENNReal.toReal_ofReal (by norm_num)

private lemma nineTenthsPMF_true_toReal : (nineTenthsPMF true).toReal = 1 / 10 := by
  rw [nineTenthsPMF, PMF.ofFintype_apply]
  simp only [↓reduceIte]
  exact ENNReal.toReal_ofReal (by norm_num)

private def piecewiseNu (μ : PMF Bool) : ℝ :=
  min ((10 / 9 : ℝ) * (μ false).toReal) 1

private def piecewiseObj (q : Bool → ℝ) (η : ℝ) (μ : PMF Bool) : ℝ :=
  (∑ a : Bool, (μ a).toReal * q a) + η * piecewiseNu μ

private def piecewiseGreedy (q : Bool → ℝ) (η : ℝ) : PMF Bool :=
  let u0 := PMF.pure true
  let u1 := nineTenthsPMF
  let u2 := PMF.pure false
  if piecewiseObj q η u0 ≤ piecewiseObj q η u1 ∧ piecewiseObj q η u2 ≤ piecewiseObj q η u1 then u1
  else if piecewiseObj q η u0 ≤ piecewiseObj q η u2 then u2
  else u0

private lemma piecewiseObj_le_greedy (q : Bool → ℝ) (η : ℝ) (μ : PMF Bool) :
    piecewiseObj q η μ ≤ piecewiseObj q η (piecewiseGreedy q η) := by
  let u0 := PMF.pure true
  let u1 := nineTenthsPMF
  let u2 := PMF.pure false
  have hge : piecewiseObj q η u0 ≤ piecewiseObj q η (piecewiseGreedy q η) ∧
      piecewiseObj q η u1 ≤ piecewiseObj q η (piecewiseGreedy q η) ∧
      piecewiseObj q η u2 ≤ piecewiseObj q η (piecewiseGreedy q η) := by
    dsimp only [piecewiseGreedy]
    split_ifs with h1 h2
    · exact ⟨h1.1, le_rfl, h1.2⟩
    · push Not at h1
      refine ⟨h2, ?_, le_rfl⟩
      rcases le_total (piecewiseObj q η u0) (piecewiseObj q η u1) with h01 | h10
      · linarith [h1 h01]
      · exact h10.trans h2
    · push Not at h1 h2
      refine ⟨le_rfl, ?_, h2.le⟩
      by_contra hlt; push Not at hlt
      exact (h1 hlt.le).not_gt (h2.trans hlt)
  have hu0 : piecewiseObj q η u0 = q true := by
    simp [piecewiseObj, piecewiseNu, u0, PMF.pure_apply]
  have hu1 : piecewiseObj q η u1 = (9 / 10 : ℝ) * q false + (1 / 10 : ℝ) * q true + η := by
    simp only [piecewiseObj, piecewiseNu, u1, Fintype.sum_bool, nineTenthsPMF_false_toReal,
      nineTenthsPMF_true_toReal]
    norm_num; ring
  have hu2 : piecewiseObj q η u2 = q false + η := by
    simp only [piecewiseObj, piecewiseNu, u2, Fintype.sum_bool, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, zero_mul, zero_add,
      ENNReal.toReal_one, one_mul]
    norm_num
  set x : ℝ := (μ false).toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hxt : (μ true).toReal = 1 - x := by linarith [pmf_bool_sum_toReal μ]
  have hx1 : x ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := μ true), hxt]
  have hμ_exp : piecewiseObj q η μ =
      x * q false + (1 - x) * q true + η * min ((10 / 9 : ℝ) * x) 1 := by
    simp only [piecewiseObj, piecewiseNu, Fintype.sum_bool, hxt]
    ring
  rw [hμ_exp]
  rcases le_total x (9 / 10) with hlow | hhigh
  · have hmin : min ((10 / 9 : ℝ) * x) 1 = (10 / 9 : ℝ) * x :=
      min_eq_left (by linarith)
    rw [hmin]
    have hcomb : x * q false + (1 - x) * q true + η * ((10 / 9 : ℝ) * x) =
        (1 - (10 / 9 : ℝ) * x) * piecewiseObj q η u0 +
          ((10 / 9 : ℝ) * x) * piecewiseObj q η u1 := by
      rw [hu0, hu1]; ring
    rw [hcomb]
    nlinarith [hge.1, hge.2.1]
  · have hmin : min ((10 / 9 : ℝ) * x) 1 = 1 :=
      min_eq_right (by linarith)
    rw [hmin, mul_one]
    have hcomb : x * q false + (1 - x) * q true + η =
        (10 * (1 - x)) * piecewiseObj q η u1 + (10 * x - 9) * piecewiseObj q η u2 := by
      rw [hu1, hu2]; ring
    rw [hcomb]
    nlinarith [hge.2.1, hge.2.2]

private def piecewiseDSPISeq (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) :
    ℕ → (Bool → Bool → ℝ) × (Bool → PMF Bool)
  | 0 => (0, fun _ ↦ PMF.pure false)
  | k + 1 =>
      let prev := piecewiseDSPISeq P r hγ₀ hγ₁ β k
      let Qnext : Bool → Bool → ℝ := fun s a ↦
        (1 - β k) * prev.1 s a + β k * qFunc P r hγ₀ hγ₁ prev.2 s a
      (Qnext, fun s ↦ piecewiseGreedy (Qnext s) (dspiEta 1 β k))

/-- Off-by-one counterexample to the unshifted DSPI iteration-complexity corollary on `S = Bool`,
`A = Bool`: there exist a discounted MDP (`γ = 1 / 10`), a nonnegative `[0, 1]`-bounded concave
regularizer `ν` with `sSup (range ν) = 1`, `τ = 1` (`τ * ν_max = 1 ≤ 1`), stepsizes `β 0 = 1` and
`β k = 1 / 2` (`k ≥ 1`), an `IsDSPIExplicit` trajectory `π`, and `ε = 4 / 5 > 0` such that at
`k = 1`, `2 * (1 - γ)⁻¹ * log(ε⁻¹ * (1 - γ)⁻¹) ≤ (k : ℝ)` holds, yet
`‖V^* - V^{π_1}‖ = 1 > ε`. -/
theorem counterexample_dspi_complexity_off_by_one :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 10))
      (ν : PMF Bool → ℝ) (β : ℕ → ℝ) (π : ℕ → Bool → PMF Bool) (ε : ℝ),
      (∀ μ : PMF Bool, 0 ≤ ν μ ∧ ν μ ≤ 1) ∧
      sSup (Set.range ν) = 1 ∧
      (∀ (a b : ℝ≥0) (hab : a + b = 1) (p q : PMF Bool),
        (a : ℝ) * ν p + (b : ℝ) * ν q ≤ ν (p.mix hab q)) ∧
      β 0 = 1 ∧ (∀ j ≥ 1, β j = 1 / 2) ∧
      IsDSPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one ν 1 β π ∧
      0 < ε ∧
      2 * (1 - (1 / 10 : ℝ))⁻¹ * Real.log (ε⁻¹ * (1 - (1 / 10 : ℝ))⁻¹) ≤ ((1 : ℕ) : ℝ) ∧
      ε < ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1)‖ := by
  let P : Bool → Bool → PMF Bool := fun _ _ ↦ PMF.pure false
  let r : Bool → Bool → ℝ := fun _ a ↦ if a then 1 else 0
  have hmdp : IsDiscountedMDP P r (1 / 10) := by
    rw [isDiscountedMDP_iff]
    exact ⟨fun _ a ↦ by cases a <;> norm_num [r], by norm_num, by norm_num⟩
  let β : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 / 2
  have hβ0 : β 0 = 1 := rfl
  have hβ_half : ∀ j ≥ 1, β j = 1 / 2 := fun j hj ↦ by simp [β, Nat.ne_of_gt hj]
  have hν_bounds : ∀ μ : PMF Bool, 0 ≤ piecewiseNu μ ∧ piecewiseNu μ ≤ 1 := fun μ ↦
    ⟨le_min (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) zero_le_one, min_le_right _ _⟩
  have hν_pure_false : piecewiseNu (PMF.pure false) = 1 := by
    simp only [piecewiseNu, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one]
    norm_num
  have hν_sup : sSup (Set.range piecewiseNu) = 1 := by
    apply le_antisymm
    · exact csSup_le ⟨_, ⟨PMF.pure false, rfl⟩⟩ fun _ ⟨μ, hμ⟩ ↦ hμ ▸ (hν_bounds μ).2
    · exact hν_pure_false ▸ le_csSup ⟨1, fun _ ⟨μ, hμ⟩ ↦ hμ ▸ (hν_bounds μ).2⟩
        ⟨PMF.pure false, rfl⟩
  have hν_conc : ∀ (a b : ℝ≥0) (hab : a + b = 1) (p q : PMF Bool),
      (a : ℝ) * piecewiseNu p + (b : ℝ) * piecewiseNu q ≤ piecewiseNu (p.mix hab q) := by
    intro a b hab p q
    have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have ha0 : 0 ≤ (a : ℝ) := a.coe_nonneg
    have hb0 : 0 ≤ (b : ℝ) := b.coe_nonneg
    have hmix_val : ((p.mix hab q) false).toReal =
        (a : ℝ) * (p false).toReal + (b : ℝ) * (q false).toReal := by
      rw [PMF.mix_apply, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    change _ ≤ min ((10 / 9 : ℝ) * ((p.mix hab q) false).toReal) 1
    rw [hmix_val]
    refine le_min ?_ ?_
    · have hp : piecewiseNu p ≤ (10 / 9 : ℝ) * (p false).toReal := min_le_left _ _
      have hq : piecewiseNu q ≤ (10 / 9 : ℝ) * (q false).toReal := min_le_left _ _
      nlinarith
    · have hp : piecewiseNu p ≤ 1 := min_le_right _ _
      have hq : piecewiseNu q ≤ 1 := min_le_right _ _
      nlinarith
  let π : ℕ → Bool → PMF Bool :=
    fun k ↦ (piecewiseDSPISeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one β k).2
  have hbar_eq : ∀ k : ℕ,
      (piecewiseDSPISeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one β k).1 =
        dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      ext s a
      change (1 - β k) * (piecewiseDSPISeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one β k).1 s a +
          β k * qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) s a =
        dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (k + 1) s a
      rw [ih, dspiQbar_apply]
  have hπ_succ : ∀ k s, π (k + 1) s = piecewiseGreedy
      (dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (k + 1) s) (dspiEta 1 β k) :=
    fun k s ↦ by
      change piecewiseGreedy
        (fun a ↦ (1 - β k) *
            (piecewiseDSPISeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one β k).1 s a +
          β k * qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) s a) (dspiEta 1 β k) = _
      congr 1; ext a; rw [hbar_eq k, dspiQbar_apply]
  have hdspi : IsDSPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one piecewiseNu 1 β π := by
    rw [isDSPIExplicit_iff]
    refine ⟨fun s μ ↦ ?_, fun k s μ ↦ ?_⟩
    · change piecewiseNu μ ≤ piecewiseNu (PMF.pure false)
      rw [hν_pure_false]; exact (hν_bounds μ).2
    · rw [hπ_succ k s]
      exact piecewiseObj_le_greedy _ (dspiEta 1 β k) μ
  have hv0 : vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) = fun _ ↦ 0 := by
    refine vFunc_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) (fun _ ↦ 0) fun s ↦ ?_
    simp [π, piecewiseDSPISeq, P, r]
  have hqbar1 : dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 = r := by
    ext s a
    rw [dspiQbar_apply, dspiQbar_zero, qFunc_apply, ProbabilityTheory.bellmanActionVal_def, hv0]
    simp [β]
  have hπ1 : π 1 = fun _ ↦ nineTenthsPMF := by
    ext s b : 2
    rw [hπ_succ 0 s, hqbar1, dspiEta_zero]
    have h01 : piecewiseObj (r s) 1 (PMF.pure true) ≤ piecewiseObj (r s) 1 nineTenthsPMF ∧
        piecewiseObj (r s) 1 (PMF.pure false) ≤ piecewiseObj (r s) 1 nineTenthsPMF := by
      simp only [piecewiseObj, piecewiseNu, Fintype.sum_bool, PMF.pure_apply,
        nineTenthsPMF_false_toReal, nineTenthsPMF_true_toReal, r]
      norm_num
    simp [piecewiseGreedy, h01]
  have hvStar : vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one = fun _ ↦ 10 / 9 := by
    refine vStar_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ 10 / 9) fun s ↦ ?_
    rw [bool_sup'_eq]
    dsimp only [P, r]
    rw [sum_pure_toReal]
    norm_num
  have hv1 : vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1) = fun _ ↦ 1 / 9 := by
    refine vFunc_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1) (fun _ ↦ 1 / 9)
      fun s ↦ ?_
    rw [hπ1, Fintype.sum_bool, nineTenthsPMF_true_toReal, nineTenthsPMF_false_toReal]
    dsimp only [P, r]
    rw [sum_pure_toReal]
    norm_num
  have hnorm1 : ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1)‖ = 1 := by
    rw [hvStar, hv1]
    refine norm_bool_eq zero_le_one ?_ ?_ (Or.inl ?_) <;> norm_num
  refine ⟨P, r, hmdp, piecewiseNu, β, π, 4 / 5, hν_bounds, hν_sup, hν_conc, hβ0, hβ_half,
    hdspi, by norm_num, ?_, by rw [hnorm1]; norm_num⟩
  have harg : (4 / 5 : ℝ)⁻¹ * (1 - (1 / 10 : ℝ))⁻¹ = 25 / 18 := by norm_num
  rw [harg]
  have hlog : Real.log (25 / 18 : ℝ) ≤ 7 / 18 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 18)]
  have hfac : 2 * (1 - (1 / 10 : ℝ))⁻¹ = 20 / 9 := by norm_num
  rw [hfac, Nat.cast_one]
  linarith

private lemma sum_fin_ite_zero {n : ℕ} (X Y : ℝ) :
    (∑ a : Fin (n + 1), if a = 0 then X else Y) = X + (n : ℝ) * Y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.univ.filter fun a : Fin (n + 1) ↦ a = 0) = {0} := by
    ext a; simp
  have h2 : (Finset.univ.filter fun a : Fin (n + 1) ↦ ¬a = 0) = Finset.univ.erase 0 := by
    ext a; simp [Finset.mem_erase]
  rw [h1, h2, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, Fintype.card_fin]
  simp [nsmul_eq_mul]

/-- Off-by-one counterexample to the unshifted Natural Policy Gradient complexity corollary on
`S = Fin 2`, `A = Fin 1296` with Shannon entropy: under `IsDiscountedMDP` (`γ = 1 / 100`) and the
exact geometric stepsize schedule `α 0 = log |A|`, `α j = log(|A|) * 2^(j - 1)` (`j ≥ 1`), there
exists `ε > 0` satisfying `2 * (1 - γ)⁻¹ * log(ε⁻¹ * (1 - γ)⁻¹) ≤ (1 : ℝ)` while the canonical NPG
policy `π 1` has `‖V^* - V^{π_1}‖ > ε`. -/
theorem counterexample_npg_complexity_off_by_one :
    ∃ (P : Fin 2 → Fin 1296 → PMF (Fin 2)) (r : Fin 2 → Fin 1296 → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 100))
      (α : ℕ → ℝ) (θ : ℕ → Fin 2 → Fin 1296 → ℝ) (π : ℕ → Fin 2 → PMF (Fin 1296)) (ε : ℝ),
      α 0 = Real.log (Fintype.card (Fin 1296)) ∧
      (∀ j ≥ 1, α j = Real.log (Fintype.card (Fin 1296)) * 2 ^ (j - 1)) ∧
      IsNPG P r hmdp.gamma_nonneg hmdp.gamma_lt_one α θ π ∧
      0 < ε ∧
      2 * (1 - (1 / 100 : ℝ))⁻¹ * Real.log (ε⁻¹ * (1 - (1 / 100 : ℝ))⁻¹) ≤ ((1 : ℕ) : ℝ) ∧
      ε < ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1)‖ := by
  let P : Fin 2 → Fin 1296 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  let r : Fin 2 → Fin 1296 → ℝ := fun _ a ↦ if a = 0 then 1 else 1 / 4
  let γ : ℝ := 1 / 100
  have hmdp : IsDiscountedMDP P r γ := by
    rw [isDiscountedMDP_iff]
    refine ⟨fun _ a ↦ ?_, by norm_num [γ], by norm_num [γ]⟩
    by_cases ha : a = 0 <;> norm_num [r, ha]
  let α : ℕ → ℝ := fun j ↦
    if j = 0 then Real.log (Fintype.card (Fin 1296))
    else Real.log (Fintype.card (Fin 1296)) * 2 ^ (j - 1)
  have hα0 : α 0 = Real.log (Fintype.card (Fin 1296)) := rfl
  have hα_sched : ∀ j ≥ 1, α j = Real.log (Fintype.card (Fin 1296)) * 2 ^ (j - 1) :=
    fun j hj ↦ by simp [α, Nat.ne_of_gt hj]
  let θ : ℕ → Fin 2 → Fin 1296 → ℝ :=
    fun k ↦ (npgSeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one α k).1
  let π : ℕ → Fin 2 → PMF (Fin 1296) :=
    fun k ↦ (npgSeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one α k).2
  have hnpg : IsNPG P r hmdp.gamma_nonneg hmdp.gamma_lt_one α θ π :=
    isNPG_npgSeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one α
  obtain ⟨_, hθ0_eq, hθ_step, hgibbs⟩ :=
    (isNPG_iff_gibbs P r hmdp.gamma_nonneg hmdp.gamma_lt_one α θ π).mp hnpg
  have hvStar : vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one = fun _ ↦ (1 - γ)⁻¹ := by
    refine vStar_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ (1 - γ)⁻¹)
      fun s ↦ ?_
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      dsimp only [P]
      rw [sum_pure_toReal]
      by_cases ha : a = 0 <;> simp [r, ha, γ] <;> norm_num
    · have h0_le : (1 - γ)⁻¹ ≤ r s 0 + γ * ∑ s' : Fin 2, (P s 0 s').toReal * (1 - γ)⁻¹ := by
        dsimp only [P, r]
        rw [sum_pure_toReal]
        norm_num [γ]
      exact h0_le.trans (Finset.le_sup' (fun a : Fin 1296 ↦
        r s a + γ * ∑ s' : Fin 2, (P s a s').toReal * (1 - γ)⁻¹) (Finset.mem_univ 0))
  set v0 : ℝ := vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) 0
  set C : ℝ := Real.exp (Real.log 1296 * (γ * v0))
  have hC_pos : 0 < C := Real.exp_pos _
  have hexp_θ1 : ∀ (s : Fin 2) (a : Fin 1296),
      Real.exp (θ 1 s a / 1) = if a = 0 then 1296 * C else 6 * C := fun s a ↦ by
    have hθ1 : θ 1 s a = Real.log 1296 * (r s a + γ * v0) := by
      rw [hθ_step 0 s a, hθ0_eq, Pi.zero_apply, Pi.zero_apply, zero_add, hα0, Fintype.card_fin,
        Nat.cast_ofNat, qFunc_apply, ProbabilityTheory.bellmanActionVal_def]
      dsimp only [P]
      rw [sum_pure_toReal]
    rw [div_one, hθ1, mul_add, Real.exp_add]
    change Real.exp (Real.log 1296 * r s a) * C = _
    by_cases ha : a = 0
    · simp only [r, ha, ↓reduceIte, mul_one]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 1296)]
    · simp only [r, ha, ↓reduceIte]
      have hlog6 : Real.log 1296 * (1 / 4 : ℝ) = Real.log 6 := by
        rw [show (1296 : ℝ) = (6 : ℝ) ^ 4 by norm_num, Real.log_pow]
        push_cast; ring
      rw [hlog6, Real.exp_log (by norm_num : (0 : ℝ) < 6)]
  have hsum_exp : ∀ s : Fin 2, (∑ b : Fin 1296, Real.exp (θ 1 s b / 1)) = 9066 * C := fun s ↦ by
    simp_rw [hexp_θ1 s]
    have h := sum_fin_ite_zero (n := 1295) (1296 * C) (6 * C)
    push_cast at h
    linarith
  have hπ1_prob : ∀ (s : Fin 2) (a : Fin 1296),
      (π 1 s a).toReal = if a = 0 then 216 / 1511 else 1 / 1511 := fun s a ↦ by
    rw [hgibbs 0 s, ProbabilityTheory.toReal_gibbsPMF_apply, ProbabilityTheory.gibbsWeight_def,
      hexp_θ1 s a, hsum_exp s]
    have hC_ne : C ≠ 0 := hC_pos.ne'
    by_cases ha : a = 0 <;> simp [ha] <;> field_simp [hC_ne] <;> ring
  have hv1 : vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1) =
      fun _ ↦ (2159 / 6044 : ℝ) * (1 - γ)⁻¹ := by
    refine vFunc_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1)
      (fun _ ↦ (2159 / 6044 : ℝ) * (1 - γ)⁻¹) fun s ↦ ?_
    have hterm : ∀ a : Fin 1296,
        (π 1 s a).toReal * (r s a + γ * ∑ s' : Fin 2, (P s a s').toReal *
          ((2159 / 6044 : ℝ) * (1 - γ)⁻¹)) =
        if a = 0 then (216 / 1511 : ℝ) * (1 + γ * ((2159 / 6044 : ℝ) * (1 - γ)⁻¹))
        else (1 / 1511 : ℝ) * (1 / 4 + γ * ((2159 / 6044 : ℝ) * (1 - γ)⁻¹)) := fun a ↦ by
      dsimp only [P]
      rw [sum_pure_toReal, hπ1_prob s a]
      by_cases ha : a = 0 <;> simp [r, ha]
    simp_rw [hterm]
    rw [sum_fin_ite_zero (n := 1295)]
    norm_num [γ]
  let ε : ℝ := (1 - γ)⁻¹ * Real.exp (-(1 - γ) / 2)
  have h1γ_pos : 0 < 1 - γ := by norm_num [γ]
  have h1γ_inv_pos : 0 < (1 - γ)⁻¹ := inv_pos.mpr h1γ_pos
  have hε_pos : 0 < ε := mul_pos h1γ_inv_pos (Real.exp_pos _)
  have hk_cond : 2 * (1 - γ)⁻¹ * Real.log (ε⁻¹ * (1 - γ)⁻¹) ≤ ((1 : ℕ) : ℝ) := by
    have harg : ε⁻¹ * (1 - γ)⁻¹ = Real.exp ((1 - γ) / 2) := by
      dsimp only [ε]
      rw [mul_inv, inv_inv, mul_right_comm, mul_inv_cancel₀ h1γ_pos.ne', one_mul,
        ← Real.exp_neg]
      ring_nf
    rw [harg, Real.log_exp, Nat.cast_one]
    have hne : 1 - γ ≠ 0 := h1γ_pos.ne'
    field_simp [hne]
    exact le_rfl
  have hexp_lb : (129401 / 80000 : ℝ) ≤ Real.exp (99 / 200) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 200) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    norm_num [Nat.factorial] at hsum
    exact hsum
  have hexp_ub : Real.exp (-(1 - γ) / 2) < 3885 / 6044 := by
    have hrew : -(1 - γ) / 2 = -(99 / 200 : ℝ) := by norm_num [γ]
    rw [hrew, Real.exp_neg]
    have hinv : (Real.exp (99 / 200))⁻¹ ≤ (129401 / 80000 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hexp_lb
    linarith [show (129401 / 80000 : ℝ)⁻¹ < 3885 / 6044 by norm_num]
  have herr_gt : ε < ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1)‖ := by
    have hv_at_0 : (3885 / 6044 : ℝ) * (1 - γ)⁻¹ ≤
        ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1)‖ := by
      calc (3885 / 6044 : ℝ) * (1 - γ)⁻¹
          = |((vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
              vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1)) 0)| := by
            rw [Pi.sub_apply, hvStar, hv1]
            have hval : (1 - γ)⁻¹ - (2159 / 6044 : ℝ) * (1 - γ)⁻¹ =
                (3885 / 6044 : ℝ) * (1 - γ)⁻¹ := by ring
            rw [hval, abs_of_pos (mul_pos (by norm_num) h1γ_inv_pos)]
        _ ≤ ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
              vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1)‖ := by
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm
              (vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
                vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 1)) (0 : Fin 2)
    have hε_lt : ε < (3885 / 6044 : ℝ) * (1 - γ)⁻¹ := by
      dsimp only [ε]
      nlinarith [mul_lt_mul_of_pos_left hexp_ub h1γ_inv_pos]
    exact hε_lt.trans_le hv_at_0
  exact ⟨P, r, hmdp, α, θ, π, ε, hα0, hα_sched, hnpg, hε_pos, hk_cond, herr_gt⟩

end OffByOneComplexityCounterexamples

/-! ### 3. Unrestarted Dual-Averaged Policy Iteration and Certificate Sharpness -/

section UnrestartedDPICounterexamples

private def dpiSlowP : Bool → Bool → PMF Bool
  | false, _ => PMF.pure false
  | true, false => PMF.pure false
  | true, true => PMF.pure true

private def dpiSlowR (ε : ℝ) : Bool → Bool → ℝ
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => (1 - ε) / 2

/-- For every horizon `K : ℕ`, there exists a `[0, 1]`-reward discounted MDP on `S = Bool`,
`A = Bool` with `γ = 1 / 2` such that under unrestarted constant-`β` Dual-Averaged Policy
Iteration (`β 0 = 1`, `β k = 1 / 2` for `k ≥ 1`) initialized at `d₀ = fun _ ↦ true`, every
`IsDPIBellman` trajectory `π` remains strictly suboptimal (`vFunc (π k) ≠ vStar`) for all
`k ≤ K + 1`. -/
theorem counterexample_unrestarted_dpi_arbitrary_horizon (K : ℕ) :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 2)) (β : ℕ → ℝ),
      β 0 = 1 ∧ (∀ j ≥ 1, β j = 1 / 2) ∧
      ∀ π : ℕ → Bool → PMF Bool,
        π 0 = detPolicy (fun _ ↦ true) →
        IsDPIBellman P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π →
        ∀ k ≤ K + 1,
          vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) ≠
            vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := by
  let ε : ℝ := (1 / 2 : ℝ) ^ (K + 2)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ K + 2)).trans_eq
      (by norm_num)
  let r := dpiSlowR ε
  have hmdp : IsDiscountedMDP dpiSlowP r (1 / 2) := by
    rw [isDiscountedMDP_iff]
    refine ⟨fun s a ↦ ?_, by norm_num, by norm_num⟩
    cases s <;> cases a <;> dsimp only [r, dpiSlowR] <;> constructor <;> linarith
  let β : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 / 2
  have hβ0 : β 0 = 1 := rfl
  have hβ_half : ∀ j ≥ 1, β j = 1 / 2 := fun j hj ↦ by simp [β, Nat.ne_of_gt hj]
  have hvStar : vStar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one =
      fun s ↦ if s then 1 else 2 := by
    refine vStar_eq_of_fixed dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one
      (fun s ↦ if s then 1 else 2) fun s ↦ ?_
    rw [bool_sup'_eq]
    cases s
    · dsimp only [dpiSlowP, r, dpiSlowR]; simp only [sum_pure_toReal]; norm_num
    · dsimp only [dpiSlowP, r, dpiSlowR]
      simp only [sum_pure_toReal, ↓reduceIte, Bool.false_eq_true]
      exact (max_eq_left (by linarith)).trans (by norm_num)
  let π_init : Bool → PMF Bool := detPolicy (fun _ ↦ true)
  let π_mid : Bool → PMF Bool := detPolicy (fun s ↦ s)
  have hv_init : vFunc dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one π_init =
      fun s ↦ if s then 1 - ε else 0 := by
    refine vFunc_eq_of_fixed dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one π_init
      (fun s ↦ if s then 1 - ε else 0) fun s ↦ ?_
    dsimp only [π_init, dpiSlowP, r, dpiSlowR]; rw [detPolicy_apply]
    cases s <;> simp only [sum_pure_toReal] <;> norm_num; ring
  have hv_mid : vFunc dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one π_mid =
      fun s ↦ if s then 1 - ε else 2 := by
    refine vFunc_eq_of_fixed dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one π_mid
      (fun s ↦ if s then 1 - ε else 2) fun s ↦ ?_
    dsimp only [π_mid, dpiSlowP, r, dpiSlowR]; rw [detPolicy_apply]
    cases s <;> simp only [sum_pure_toReal] <;> norm_num; ring
  refine ⟨dpiSlowP, r, hmdp, β, hβ0, hβ_half, fun π hπ0 hdpi ↦ ?_⟩
  obtain ⟨hdet, hbell⟩ :=
    (isDPIBellman_iff dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π).mp hdpi
  have hgreedy_forced : ∀ (m : ℕ),
      dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (m + 1) false true <
        dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (m + 1) false false →
      dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (m + 1) true false <
        dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (m + 1) true true →
      π (m + 1) = π_mid := fun m hfalse htrue ↦ by
    set Q := dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (m + 1)
    ext s b : 2
    cases s
    · obtain ⟨a_sel, ha_sel⟩ := (isDeterministicPolicy_iff _).mp (hdet (m + 1)) false
      have heq := congr_fun (congr_fun (hbell m) false) false
      rw [bellmanQ_apply, optBellmanQ_apply] at heq
      dsimp only [dpiSlowP] at heq
      rw [sum_pure_toReal, sum_pure_toReal, ha_sel, sum_pure_toReal, bool_sup'_eq] at heq
      have hsel_max : Q false a_sel = max (Q false false) (Q false true) := by linarith
      cases a_sel
      · simp [ha_sel, π_mid, detPolicy_apply]
      · exfalso; rw [max_eq_left hfalse.le] at hsel_max; linarith
    · obtain ⟨a_sel, ha_sel⟩ := (isDeterministicPolicy_iff _).mp (hdet (m + 1)) true
      have heq := congr_fun (congr_fun (hbell m) true) true
      rw [bellmanQ_apply, optBellmanQ_apply] at heq
      dsimp only [dpiSlowP] at heq
      rw [sum_pure_toReal, sum_pure_toReal, ha_sel, sum_pure_toReal, bool_sup'_eq] at heq
      have hsel_max : Q true a_sel = max (Q true false) (Q true true) := by linarith
      cases a_sel
      · exfalso; rw [max_eq_right htrue.le] at hsel_max; linarith
      · simp [ha_sel, π_mid, detPolicy_apply]
  have hind : ∀ j ≤ K,
      dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 1) false true <
        dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 1) false false ∧
      dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 1) true false =
        1 - (1 / 2 : ℝ) ^ j ∧
      dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 1) true true = 1 - ε ∧
      π (j + 1) = π_mid := by
    intro j hj
    induction j with
    | zero =>
      have hqb1 : ∀ s a, dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 s a =
          r s a + (1 / 2 : ℝ) * ∑ s' : Bool, (dpiSlowP s a s').toReal *
            (if s' then 1 - ε else 0) := fun s a ↦ by
        rw [dspiQbar_apply, dspiQbar_zero, hβ0, sub_self, zero_mul, zero_add, one_mul, hπ0,
          qFunc_apply, ProbabilityTheory.bellmanActionVal_def, hv_init]
      have hqf : dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 false true <
          dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 false false := by
        rw [hqb1, hqb1]; dsimp only [dpiSlowP, r, dpiSlowR]
        simp only [sum_pure_toReal]; norm_num
      have hqtf : dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 true false =
          1 - (1 / 2 : ℝ) ^ 0 := by
        rw [hqb1]; dsimp only [dpiSlowP, r, dpiSlowR]
        simp only [sum_pure_toReal]; norm_num
      have hqtt : dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 true true =
          1 - ε := by
        rw [hqb1]; dsimp only [dpiSlowP, r, dpiSlowR]
        simp only [sum_pure_toReal]; norm_num; ring
      have hlt_t : dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 true false <
          dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 true true := by
        rw [hqtf, hqtt]; linarith
      exact ⟨hqf, hqtf, hqtt, hgreedy_forced 0 hqf hlt_t⟩
    | succ j ih =>
      obtain ⟨ih_f, ih_tf, ih_tt, ih_π⟩ := ih (Nat.le_of_succ_le hj)
      have hβj : β (j + 1) = 1 / 2 := hβ_half (j + 1) (Nat.succ_pos j)
      have hqb_step : ∀ s a,
          dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 2) s a =
            (1 - 1 / 2) *
                dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 1) s a +
              (1 / 2 : ℝ) * (r s a + (1 / 2 : ℝ) * ∑ s' : Bool, (dpiSlowP s a s').toReal *
                (if s' then 1 - ε else 2)) := fun s a ↦ by
        rw [dspiQbar_apply, hβj, ih_π, qFunc_apply, ProbabilityTheory.bellmanActionVal_def,
          hv_mid]
      have hqf : dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 2) false true <
          dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 2) false false := by
        rw [hqb_step, hqb_step]; dsimp only [dpiSlowP, r, dpiSlowR]
        simp only [sum_pure_toReal, Bool.false_eq_true, ↓reduceIte]; linarith
      have hqtf : dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 2) true false =
          1 - (1 / 2 : ℝ) ^ (j + 1) := by
        rw [hqb_step, ih_tf]; dsimp only [dpiSlowP, r, dpiSlowR]
        simp only [sum_pure_toReal, pow_succ]; norm_num; ring
      have hqtt : dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 2) true true =
          1 - ε := by
        rw [hqb_step, ih_tt]; dsimp only [dpiSlowP, r, dpiSlowR]
        simp only [sum_pure_toReal]; norm_num; ring
      have hpow_gt : ε < (1 / 2 : ℝ) ^ (j + 1) := by
        dsimp only [ε]
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hlt_t :
          dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 2) true false <
            dspiQbar dpiSlowP r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (j + 2) true true := by
        rw [hqtf, hqtt]; linarith
      exact ⟨hqf, hqtf, hqtt, hgreedy_forced (j + 1) hqf hlt_t⟩
  intro k hk heq
  have hv_true := congr_fun heq true
  cases k with
  | zero => rw [hπ0, hv_init, hvStar] at hv_true; norm_num at hv_true; linarith
  | succ j =>
    rw [(hind j (by omega)).2.2.2, hv_mid, hvStar] at hv_true; norm_num at hv_true; linarith

/-- Failure of the unrestarted strongly polynomial `|S| * (|A| - 1) * dpiKStar γ β` bound for
constant-`β` Dual-Averaged Policy Iteration (`β = 1 / 2 ∈ (0, 1)`) on `S = Bool`, `A = Bool`:
there exists a discounted MDP (`γ = 1 / 2`) such that for every tie-breaking `LinearOrder Bool`,
the constructive `dpiSeq` policy sequence remains non-optimal at every iteration up to and
including `|S| * (|A| - 1) * dpiKStar (1 / 2) (1 / 2) + 1`. -/
theorem counterexample_unrestarted_dpi_strong_polynomial :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 2)) (β : ℕ → ℝ) (d₀ : Bool → Bool),
      β 0 = 1 ∧ (∀ j ≥ 1, β j = 1 / 2) ∧
      ∀ (_ : LinearOrder Bool)
        (k : ℕ),
        k ≤ Fintype.card Bool * (Fintype.card Bool - 1) * dpiKStar (1 / 2) (1 / 2) + 1 →
        vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one
          (dpiSeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one β d₀ k).2 ≠
          vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := by
  let K := Fintype.card Bool * (Fintype.card Bool - 1) * dpiKStar (1 / 2) (1 / 2)
  obtain ⟨P, r, hmdp, β, hβ0, hβ_half, hsubopt⟩ :=
    counterexample_unrestarted_dpi_arbitrary_horizon K
  refine ⟨P, r, hmdp, β, (fun _ ↦ true), hβ0, hβ_half, fun instLO k hk ↦ ?_⟩
  let _ := instLO
  have hexp := isDPIExplicit_dpiSeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one β (fun _ ↦ true)
  exact hsubopt (fun n ↦ (dpiSeq P r hmdp.gamma_nonneg hmdp.gamma_lt_one β (fun _ ↦ true) n).2)
    (by rw [dpiSeq_zero]) (isDPIBellman_of_isDPIExplicit P r hexp) k hk

/-- Necessity of `bellmanQ P r γ (π 0) qStar ≠ qStar` for strict Bellman-residual decrease: when
`π 0` is already optimal on `S = Bool`, `A = Bool`, both Bellman residuals equal `0` for all
`k ≥ dpiKStar γ β_c`, so strict `<` fails. -/
theorem counterexample_dpi_certificate_optimal_init :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ)
      (hmdp : IsDiscountedMDP P r (1 / 2)) (β : ℕ → ℝ) (π : ℕ → Bool → PMF Bool),
      β 0 = 1 ∧ (∀ j ≥ 1, β j = 1 / 2) ∧
      IsDPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π ∧
      IsDPIBellman P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π ∧
      ∀ k ≥ dpiKStar (1 / 2) (1 / 2),
        ¬ (‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
              bellmanQ P r (1 / 2) (π k) (qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one)‖ <
            ‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
              bellmanQ P r (1 / 2) (π 0) (qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one)‖) := by
  let P : Bool → Bool → PMF Bool := fun _ _ ↦ PMF.pure false
  let r : Bool → Bool → ℝ := fun _ a ↦ if a then 1 else 0
  have hmdp : IsDiscountedMDP P r (1 / 2) := by
    rw [isDiscountedMDP_iff]
    exact ⟨fun _ a ↦ by cases a <;> norm_num [r], by norm_num, by norm_num⟩
  let β : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 / 2
  have hβ0 : β 0 = 1 := rfl
  let π : ℕ → Bool → PMF Bool := fun _ _ ↦ PMF.pure true
  have hvStar : vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one = fun _ ↦ 2 := by
    refine vStar_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ 2) fun s ↦ ?_
    rw [bool_sup'_eq]; dsimp only [P, r]; rw [sum_pure_toReal]; norm_num
  have hvπ : vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ PMF.pure true) =
      fun _ ↦ 2 := by
    refine vFunc_eq_of_fixed P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ PMF.pure true)
      (fun _ ↦ 2) fun s ↦ ?_
    dsimp only [P, r]; rw [sum_pure_toReal, sum_pure_toReal]; norm_num
  have hqeq : qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (fun _ ↦ PMF.pure true) =
      qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := by
    ext s a
    rw [qFunc_apply, qStar_apply, ProbabilityTheory.bellmanActionVal_def,
      ProbabilityTheory.bellmanActionVal_def, hvπ, hvStar]
  have hbar : ∀ k : ℕ, dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (k + 1) =
      qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := fun k ↦ by
    induction k with
    | zero =>
      ext s a
      rw [dspiQbar_apply, dspiQbar_zero, hβ0]
      dsimp only [π, Pi.zero_apply]; rw [hqeq]; ring
    | succ k ih =>
      ext s a; rw [dspiQbar_apply, ih]; dsimp only [π]; rw [hqeq]; ring
  have hqStar_val : ∀ (s a : Bool),
      qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s a = if a then 2 else 1 := fun s a ↦ by
    rw [qStar_apply, ProbabilityTheory.bellmanActionVal_def, hvStar]
    dsimp only [P, r]
    rw [sum_pure_toReal]
    cases a <;> norm_num
  have hdpi_e : IsDPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π := by
    rw [isDPIExplicit_iff]
    refine ⟨fun _ ↦ (isDeterministicPolicy_iff _).mpr fun _ ↦ ⟨true, rfl⟩, fun k s μ ↦ ?_⟩
    rw [hbar k]
    dsimp only [π]
    rw [sum_pure_toReal, Fintype.sum_bool, hqStar_val s true, hqStar_val s false]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hsum := pmf_bool_sum_toReal μ
    have h0 : 0 ≤ (μ false).toReal := ENNReal.toReal_nonneg
    linarith
  have hbell_opt : bellmanQ P r (1 / 2) (fun _ ↦ PMF.pure true)
      (qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one) =
      qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := by
    rw [← hqeq, bellmanQ_qFunc]
  refine ⟨P, r, hmdp, β, π, rfl, fun j hj ↦ by simp [β, Nat.ne_of_gt hj],
    hdpi_e, isDPIBellman_of_isDPIExplicit P r hdpi_e, fun k _ ↦ ?_⟩
  dsimp only [π]
  rw [hbell_opt, sub_self, norm_zero]
  exact lt_irrefl 0

end UnrestartedDPICounterexamples

/-! ### 4. Non-Strict Weighted-Norm Equality at an Optimal Initial SSP Policy -/

section SSPWeightedNormEquality

/-- In an SSP MDP satisfying `IsSSP` and `AllProper`, when `π₀` is an optimal initial policy
(`sspQFunc = sspQStar`), both `weightedNorm ξ (sspQStar - sspQFunc π₀)` and
`‖sspQStar - sspQFunc π₀‖` vanish for every weight `ξ > 1`, so strict `<` does not hold at
`Q = sspQStar - sspQFunc π₀`. -/
theorem counterexample_weightedNorm_strict_lt_at_optimal :
    ∃ (P : Fin 3 → Bool → PMF (Fin 3)) (r : Fin 3 → Bool → ℝ)
      (hAll : AllProper (2 : Fin 3) P) (π₀ : NonTerm (Fin 3) 2 → PMF Bool),
      have _ : Nonempty (NonTerm (Fin 3) 2) := ⟨⟨0, by decide⟩⟩
      IsSSP (2 : Fin 3) P r ∧
      sspQFunc (2 : Fin 3) P r π₀ = sspQStar (2 : Fin 3) P r hAll ∧
      ∀ ξ : NonTerm (Fin 3) 2 → Bool → ℝ, (∀ s a, 1 < ξ s a) →
        ¬ (weightedNorm ξ (sspQStar (2 : Fin 3) P r hAll - sspQFunc (2 : Fin 3) P r π₀) <
            ‖sspQStar (2 : Fin 3) P r hAll - sspQFunc (2 : Fin 3) P r π₀‖) := by
  let P : Fin 3 → Bool → PMF (Fin 3) := fun _ _ ↦ PMF.pure 2
  let r : Fin 3 → Bool → ℝ := fun s a ↦ if s = 2 then 0 else if a then 0 else -1
  have hSSP : IsSSP (2 : Fin 3) P r := by
    rw [isSSP_iff]
    refine ⟨fun s a ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    by_cases hs : s = 2 <;> cases a <;> simp [r, hs]
  have hAll : AllProper (2 : Fin 3) P := by
    rw [allProper_iff]; intro σ; rw [isProper_iff_pow_sum_lt_one]; intro s
    have hSub : sspSubMatrix (2 : Fin 3) P σ = 0 := by
      ext u v; rw [sspSubMatrix_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [P, PMF.pure_apply]
    have hcard : Fintype.card (NonTerm (Fin 3) 2) ≠ 0 := by
      have : Nonempty (NonTerm (Fin 3) 2) := ⟨⟨0, by decide⟩⟩
      exact Fintype.card_ne_zero
    rw [hSub, zero_pow hcard]; simp
  let _ : Nonempty (NonTerm (Fin 3) 2) := ⟨⟨0, by decide⟩⟩
  obtain ⟨d, hdQ, _⟩ := exists_optimal_det_policy hSSP hAll
  refine ⟨P, r, hAll, fun s ↦ PMF.pure (d s), hSSP, hdQ, fun ξ _ ↦ ?_⟩
  rw [hdQ, sub_self, weightedNorm_zero, norm_zero]
  exact lt_irrefl 0

end SSPWeightedNormEquality

end Papers.arxiv_2605_10671
end
end
