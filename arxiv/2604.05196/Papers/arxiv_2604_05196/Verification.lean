module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Aneesh Raghavan, Michael T.
   Schaub, Karl H. Johansson, "Approximate Simulation-Based Verification of Compatibility of the
   Friedkin-Johnsen Model with Binary Observations", arXiv:2604.05196 (v3),
   https://arxiv.org/abs/2604.05196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05196.Abstraction

/-!
# Section III (Part 2) and Section IV: Verification of FJ Observation Compatibility

This module formalizes the second half of Section III (*Main Results*: configuration sets
$\Pi_1, \Pi_2(\delta), \Pi_3, \Pi$, Proposition 1, the covering abstraction set
$[\Pi_*]_{(d_x, d_\lambda)}$, and Proposition 2), the mathematical formulations from Section IV
(*Numerical Experiments*), and concrete intended-domain non-vacuity witnesses of Yu Xing, Aneesh
Raghavan, Michael T. Schaub, and Karl H. Johansson, *Approximate Simulation-Based Verification of
Compatibility of the Friedkin–Johnsen Model with Binary Observations* (arXiv:2604.05196v3), in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_05196.FJConfig`, `Papers.arxiv_2604_05196.AdmissibleConfigs`:
  initial-state and parameter configurations $(\check{x}_{\mathrm{init}}, \theta)$ and the
  admissible configuration domain $\mathrm{dup}(\mathcal{I}^n) \times (\mathcal{I}^n \times
  \mathcal{S}_n)$.
* `Papers.arxiv_2604_05196.Pi1`, `Papers.arxiv_2604_05196.Pi2`,
  `Papers.arxiv_2604_05196.Pi3`, `Papers.arxiv_2604_05196.Pi`: the contraction configuration
  set $\Pi_1$, the threshold-margin configuration set $\Pi_2(\delta)$, the abstraction
  neighborhood $\Pi_3(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$,
  and their intersection $\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}},
  \delta) = \Pi_1 \cap \Pi_2(\delta) \cap
  \Pi_3(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$.
* `Papers.arxiv_2604_05196.approxSimulates_of_mem_pi`,
  `Papers.arxiv_2604_05196.prop_trans`: Proposition 1 establishing that refutation
  $\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})
  \not\models \Phi^{\kappa + \delta}$ on the abstract system implies refutation
  $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \not\models \Phi^\kappa$ for all concrete
  configurations in $\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$.
* `Papers.arxiv_2604_05196.absCoverSet`,
  `Papers.arxiv_2604_05196.finite_absCoverSet`,
  `Papers.arxiv_2604_05196.exists_mem_absCoverSet_of_mem`,
  `Papers.arxiv_2604_05196.eps_w_lt_of_apprx_condition`,
  `Papers.arxiv_2604_05196.eps_w_lt_sInf_of_apprx_condition`,
  `Papers.arxiv_2604_05196.prop_verification_part1`,
  `Papers.arxiv_2604_05196.prop_verification_part2`,
  `Papers.arxiv_2604_05196.prop_verification`,
  `Papers.arxiv_2604_05196.not_prop_verification_without_fixed_W`,
  `Papers.arxiv_2604_05196.not_prop_verification_without_stochastic_W_ab`: the finite abstract
  covering set $[\Pi_*]_{(d_x, d_\lambda)}$, Proposition 2 establishing both sound refutation over
  $[\Pi_*]_{(d_x, d_\lambda)}$ and witness transfer under $\Phi^{\kappa - \delta}$, and
  counterexamples proving necessity of fixing $c.2.2 = W$ in $\Pi_*$ and requiring
  $W^{\mathrm{ab}} \in \mathcal{S}_n$.
* `Papers.arxiv_2604_05196.interpState`, `Papers.arxiv_2604_05196.interpStubborn`,
  `Papers.arxiv_2604_05196.constrainedSolutionSet`,
  `Papers.arxiv_2604_05196.finite_constrainedSolutionSet`,
  `Papers.arxiv_2604_05196.constrainedSolutionSet_mono`,
  `Papers.arxiv_2604_05196.constrainedSolutionSet_ncard_mono`,
  `Papers.arxiv_2604_05196.fjTrajectory_apply_eq_init_of_stubborn_eq_one`: Section IV
  mathematical formulations for linear state/parameter interpolation, stubbornness-constrained
  solution set finiteness and cardinality monotonicity, and stationarity of totally stubborn agents
  ($\lambda_i = 1$).
* `Papers.arxiv_2604_05196.concrete_intended_domain_nonvacuity`: concrete non-stationary
  interacting 2-agent polarized Friedkin–Johnsen model witness with distinct perturbed
  $W^{\mathrm{ab}} \ne W$ demonstrating joint satisfiability of `AbsDiscretization`,
  $\Pi_1 \cap \Pi_2(\delta)$, $\Pi$, $[\{c\}]_{(d_x, d_\lambda)}$, `ThresholdMargin` for both
  concrete and abstract systems, and bidirectional $\delta$-approximate simulation.

## Source correspondence

* Section III, Configuration Sets and Proposition 1 (`root.tex`, lines 436–460):
  `FJConfig`, `AdmissibleConfigs`, `Pi1`, `Pi2`, `Pi3`, `Pi`, `approxSimulates_of_mem_pi`,
  `prop_trans`.
* Section III, Covering Set and Proposition 2 (`root.tex`, lines 473–491):
  `absCoverSet`, `finite_absCoverSet`, `exists_mem_absCoverSet_of_mem`,
  `eps_w_lt_of_apprx_condition`, `eps_w_lt_sInf_of_apprx_condition`, `prop_verification_part1`,
  `prop_verification_part2`, `prop_verification`, `not_prop_verification_without_fixed_W`,
  `not_prop_verification_without_stochastic_W_ab`.
* Section IV, Numerical Experiments (`root.tex`, lines 495–577):
  `interpState`, `interpStubborn`, `norm_fstHalf_interpState_sub_le`,
  `norm_diagonal_interpStubborn_sub_le`, `constrainedSolutionSet`, `finite_constrainedSolutionSet`,
  `constrainedSolutionSet_mono`, `constrainedSolutionSet_ncard_mono`,
  `fjTrajectory_apply_eq_init_of_stubborn_eq_one`.

## Formalization Notes

* In Proposition 2 (`root.tex`, lines 473–488), two assumptions that are implicit from
  Assumption 1 and the fixed-$W$ formulation are made explicit in `prop_verification_part1`,
  `prop_verification_part2`, and `prop_verification`:
  1. $W^{\mathrm{ab}} \in \mathcal{S}_n$ (`hW_ab : W_ab ∈ StochasticMatrices n`), required by
     Assumption 1 (`root.tex`, line 322, item 3) for $\mathcal{T}^{\mathrm{ab}}$ to remain in
     $\mathcal{I}^n$ and for Proposition 1 (`prop_trans`) and the reverse simulation transfer
     (`approxSimulates_abs_to_concrete_of_mem_pi`) to apply. Without $W^{\mathrm{ab}} \in
     \mathcal{S}_n$, the abstract trajectory can leave $\mathcal{I}^n$, breaking Theorem 1 even at
     $\gamma = 1/2$ (`not_thm_apprx_simul_without_stochastic_W_ab`) and breaking Part 1 of
     Proposition 2 over general real thresholds $\gamma \in \mathbb{R}$
     (`not_prop_verification_without_stochastic_W_ab`, at $\gamma = 2$).
  2. fixing the influence matrix of every configuration in $\Pi_*$ to $W$ (`c.2.2 = W` in
     `hPi_star`), matching "Let $W \in \mathcal{S}_n$ be a fixed influence matrix $W$" and
     $\inf_{\Pi_*} \|(I - \Lambda) W\|$ in Proposition 2. Dropping `c.2.2 = W` from `hPi_star`
     renders Part 1 false even at $\gamma = 1/2$, as established by
     `not_prop_verification_without_fixed_W`.
* Conversely, `prop_verification` omits three redundant conditions from Proposition 2:
  $W \in \mathcal{S}_n$ (already implied by `hPi_star` whenever $\Pi_*$ is nonempty, while empty
  $\Pi_*$ is vacuous), $\delta \le \kappa$ (unused in either implication), and the strict upper
  bound $\varepsilon_w < (1 - \inf_{\Pi_*} \|(I - \Lambda) W\|)\delta$ (proved redundant for every
  nonempty $\Pi_*$ in `eps_w_lt_sInf_of_apprx_condition` from $d_x, d_\lambda \ge 1$, $\delta > 0$,
  and Equation (11), while empty $\Pi_*$ is vacuous).
-/

public section

namespace Papers.arxiv_2604_05196

open Finset
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Configuration Sets $\Pi_1, \Pi_2(\delta), \Pi_3, \Pi$ -/

/-- A state-parameter configuration $(\check{x}_{\mathrm{init}}, \theta)$ of the lifted $n$-agent
Friedkin–Johnsen model, consisting of an initial lifted state
$\check{x}_{\mathrm{init}} \in \mathbb{R}^{2n}$ and a parameter pair
$\theta = (\lambda, W) \in \mathbb{R}^n \times \mathbb{R}^{n \times n}$. -/
abbrev FJConfig (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n ⊕ Fin n) × FJParams n

/-- The set $\mathrm{dup}(\mathcal{I}^n) \times (\mathcal{I}^n \times \mathcal{S}_n)$ of admissible
state-parameter configurations of the $n$-agent Friedkin–Johnsen transition model. -/
@[expose] def AdmissibleConfigs (n : ℕ) : Set (FJConfig n) :=
  dupSet (UnitCube n) ×ˢ FJParamSet n

theorem admissibleConfigs_def (n : ℕ) :
    AdmissibleConfigs n = dupSet (UnitCube n) ×ˢ FJParamSet n := rfl

@[simp, grind =]
theorem mem_admissibleConfigs_iff {n : ℕ} {c : FJConfig n} :
    c ∈ AdmissibleConfigs n ↔ c.1 ∈ dupSet (UnitCube n) ∧ c.2 ∈ FJParamSet n := Iff.rfl

/-- The set $\Pi_1 = \{(\check{x}_{\mathrm{init}}, \theta) \in \mathrm{dup}(\mathcal{I}^n) \times
(\mathcal{I}^n \times \mathcal{S}_n) : \|(I - \Lambda) W\| < 1\}$ of admissible FJ configurations
satisfying the contraction condition $\|(I - \Lambda) W\| < 1$. -/
@[expose] def Pi1 (n : ℕ) : Set (FJConfig n) :=
  {c ∈ AdmissibleConfigs n | ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖ < 1}

theorem pi1_def (n : ℕ) :
    Pi1 n = {c ∈ AdmissibleConfigs n | ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖ < 1} := rfl

@[simp, grind =]
theorem mem_pi1_iff {n : ℕ} {c : FJConfig n} :
    c ∈ Pi1 n ↔ c ∈ AdmissibleConfigs n ∧ ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖ < 1 := Iff.rfl

/-- The set $\Pi_2(\delta) = \{(\check{x}_{\mathrm{init}}, \theta) \in \mathrm{dup}(\mathcal{I}^n)
\times (\mathcal{I}^n \times \mathcal{S}_n) : \mathcal{T}(\check{x}_{\mathrm{init}}, \theta)
\text{ satisfies the threshold margin condition}\}$ of admissible FJ configurations whose reachable
trajectories satisfy the near-threshold cardinality bound at tolerance $\delta$. -/
@[expose] def Pi2 {n : ℕ} (γ δ : ℝ) : Set (FJConfig n) :=
  {c ∈ AdmissibleConfigs n | ThresholdMargin γ c.1 c.2 δ}

theorem pi2_def {n : ℕ} (γ δ : ℝ) :
    Pi2 γ δ = {c ∈ AdmissibleConfigs n | ThresholdMargin γ c.1 c.2 δ} := rfl

@[simp, grind =]
theorem mem_pi2_iff {n : ℕ} {γ δ : ℝ} {c : FJConfig n} :
    c ∈ Pi2 γ δ ↔ c ∈ AdmissibleConfigs n ∧ ThresholdMargin γ c.1 c.2 δ := Iff.rfl

/-- The set $\Pi_3(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$ of
admissible concrete FJ configurations $(\check{x}_{\mathrm{init}}, \theta)$ that are represented
within resolution $(d_x, d_\lambda, \varepsilon_w)$ by the abstract configuration
$(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$ at precision $\delta$. -/
@[expose] def Pi3 {n : ℕ} (xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ_ab : FJParams n)
    (δ : ℝ) : Set (FJConfig n) :=
  {c ∈ AdmissibleConfigs n |
    ∃ dx dlambda : ℕ, ∃ eps_w : ℝ,
      1 / (2 * δ) ≤ (dx : ℝ) ∧
      1 ≤ dlambda ∧
      0 ≤ eps_w ∧
      epsX c.2.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖) * δ ∧
      ‖θ_ab.2 - c.2.2‖ ≤ eps_w ∧
      ‖fstHalf c.1 - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
      ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ))}

theorem pi3_def {n : ℕ} (xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ_ab : FJParams n)
    (δ : ℝ) :
    Pi3 xchk_ab_init θ_ab δ =
      {c ∈ AdmissibleConfigs n |
        ∃ dx dlambda : ℕ, ∃ eps_w : ℝ,
          1 / (2 * δ) ≤ (dx : ℝ) ∧
          1 ≤ dlambda ∧
          0 ≤ eps_w ∧
          epsX c.2.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖) * δ ∧
          ‖θ_ab.2 - c.2.2‖ ≤ eps_w ∧
          ‖fstHalf c.1 - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
          ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
            1 / (2 * (dlambda : ℝ))} := rfl

@[simp, grind =]
theorem mem_pi3_iff {n : ℕ} {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ_ab : FJParams n} {δ : ℝ} {c : FJConfig n} :
    c ∈ Pi3 xchk_ab_init θ_ab δ ↔
      c ∈ AdmissibleConfigs n ∧
      ∃ dx dlambda : ℕ, ∃ eps_w : ℝ,
        1 / (2 * δ) ≤ (dx : ℝ) ∧
        1 ≤ dlambda ∧
        0 ≤ eps_w ∧
        epsX c.2.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖) * δ ∧
        ‖θ_ab.2 - c.2.2‖ ≤ eps_w ∧
        ‖fstHalf c.1 - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
        ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
          1 / (2 * (dlambda : ℝ)) := Iff.rfl

/-- The combined configuration set
$\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta) =
\Pi_1 \cap \Pi_2(\delta) \cap
\Pi_3(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$ of concrete FJ
configurations $\delta$-approximately simulated by
$(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$. -/
@[expose] def Pi {n : ℕ} (γ : ℝ) (xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ_ab : FJParams n) (δ : ℝ) : Set (FJConfig n) :=
  Pi1 n ∩ Pi2 γ δ ∩ Pi3 xchk_ab_init θ_ab δ

theorem pi_def {n : ℕ} (γ : ℝ) (xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ_ab : FJParams n) (δ : ℝ) :
    Pi γ xchk_ab_init θ_ab δ = Pi1 n ∩ Pi2 γ δ ∩ Pi3 xchk_ab_init θ_ab δ := rfl

@[simp, grind =]
theorem mem_pi_iff {n : ℕ} {γ : ℝ} {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ_ab : FJParams n} {δ : ℝ} {c : FJConfig n} :
    c ∈ Pi γ xchk_ab_init θ_ab δ ↔
      (c ∈ Pi1 n ∧ c ∈ Pi2 γ δ) ∧ c ∈ Pi3 xchk_ab_init θ_ab δ := Iff.rfl

/-! ### Proposition 1: Observation Refutation Transfer via $\Pi$ -/

/-- Any abstract configuration $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \in
\mathcal{X}^{\mathrm{ab}}_0(d_{x,0}) \times \Theta^{\mathrm{ab}}(d_{\lambda,0}, W^{\mathrm{ab}})$
with $d_{\lambda,0} \ge 1$ and $W^{\mathrm{ab}} \in \mathcal{S}_n$ belongs to the admissible
configuration set $\mathrm{dup}(\mathcal{I}^n) \times (\mathcal{I}^n \times \mathcal{S}_n)$. -/
theorem mem_admissibleConfigs_of_mem_abs {n dx₀ dlambda₀ : ℕ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {W_ab : Matrix (Fin n) (Fin n) ℝ}
    (hxchk_ab : xchk_ab_init ∈ absInitStates n dx₀)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda₀ W_ab)
    (hdlambda₀ : 1 ≤ dlambda₀)
    (hW_ab : W_ab ∈ StochasticMatrices n) :
    (xchk_ab_init, θ_ab) ∈ AdmissibleConfigs n :=
  ⟨absInitStates_subset_dupSet_unitCube hxchk_ab,
    absParamSet_subset_fjParamSet hdlambda₀ hW_ab hθ_ab⟩

/-- For any admissible abstract configuration
$(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$ and any concrete configuration
$c = (\check{x}_{\mathrm{init}}, \theta) \in
\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$, the concrete and
abstract opinion trajectories remain within $\delta \sqrt{n}$ at all times $t \in \mathbb{N}$. -/
theorem norm_fstHalf_fjStatePath_sub_le_of_mem_pi {n : ℕ} {γ δ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {c : FJConfig n}
    (hab : (xchk_ab_init, θ_ab) ∈ AdmissibleConfigs n)
    (hc : c ∈ Pi γ xchk_ab_init θ_ab δ) (t : ℕ) :
    ‖fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖ ≤
      δ * Real.sqrt (n : ℝ) := by
  rcases hc with ⟨⟨⟨hc_adm, h_contr⟩, ⟨_, hmargin⟩⟩,
    ⟨_, dx, dlambda, eps_w, hdx_δ, _, _, heps_δ, hW_dist, hx0_dist, hlam_dist⟩⟩
  have hδ : 0 < δ := hmargin.1
  rw [fstHalf_fjStatePath_of_mem_dupSet c.2.1 c.2.2 hc_adm.1 t,
    fstHalf_fjStatePath_of_mem_dupSet θ_ab.1 θ_ab.2 hab.1 t]
  induction t with
  | zero =>
    simp only [fjTrajectory_zero]
    have h2δ_pos : 0 < 2 * δ := by positivity
    have hdx_pos : (0 : ℝ) < (dx : ℝ) := lt_of_lt_of_le (by positivity) hdx_δ
    have h2dx_pos : (0 : ℝ) < 2 * (dx : ℝ) := by positivity
    have hinv : 1 / (2 * (dx : ℝ)) ≤ δ := by
      rw [div_le_iff₀ h2dx_pos]
      have h1 : 1 ≤ (dx : ℝ) * (2 * δ) := (div_le_iff₀ h2δ_pos).mp hdx_δ
      linarith
    calc ‖fstHalf c.1 - fstHalf xchk_ab_init‖
        ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) := hx0_dist
      _ = (1 / (2 * (dx : ℝ))) * Real.sqrt (n : ℝ) := by ring
      _ ≤ δ * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)
  | succ t ih =>
    have hstep := norm_fjTrajectory_succ_sub_le
      (fstHalf_mem_of_mem_dupSet hc_adm.1)
      (fstHalf_mem_of_mem_dupSet hab.1)
      hab.2.1 hab.2.2 hW_dist hx0_dist hlam_dist t
    calc ‖fjTrajectory c.2.1 c.2.2 (fstHalf c.1) (t + 1) -
            fjTrajectory θ_ab.1 θ_ab.2 (fstHalf xchk_ab_init) (t + 1)‖
        ≤ ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖ * (δ * Real.sqrt (n : ℝ)) +
            Real.sqrt (n : ℝ) * ((1 - ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖) * δ) := by
          refine hstep.trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_left heps_δ (Real.sqrt_nonneg _)
      _ = δ * Real.sqrt (n : ℝ) := by ring

/-- Every concrete configuration $c = (\check{x}_{\mathrm{init}}, \theta) \in
\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$ is
$\delta$-approximately simulated by any admissible abstract configuration
$(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$. -/
theorem approxSimulates_of_mem_pi_admissible {n : ℕ} {γ δ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {c : FJConfig n}
    (hab : (xchk_ab_init, θ_ab) ∈ AdmissibleConfigs n)
    (hc : c ∈ Pi γ xchk_ab_init θ_ab δ) :
    ApproxSimulates (fjTransition γ c.1 c.2) (fjTransition γ xchk_ab_init θ_ab) δ := by
  have hmargin : ThresholdMargin γ c.1 c.2 δ := hc.1.2.2
  rcases (thresholdMargin_iff_forall_time γ c.1 c.2 δ).mp hmargin with ⟨hδ, hV⟩
  let R : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    Set.range fun t : ℕ ↦
      (fjStatePath c.2.1 c.2.2 c.1 t, fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)
  refine ⟨R, le_of_lt hδ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩
  · intro xchka0 ha0
    rw [fjTransition_initStates, Set.mem_singleton_iff] at ha0
    subst ha0
    exact ⟨xchk_ab_init, rfl, ⟨0, rfl⟩⟩
  · rintro _ ⟨t, rfl⟩
    have hdist := norm_fstHalf_fjStatePath_sub_le_of_mem_pi hab hc t
    exact ⟨hdist, normHammingDist_quantize_le_of_norm_sub_le hδ (hV t) hdist⟩
  · rintro _ ⟨t, rfl⟩ xchka' hrel
    rw [fjTransition_rel, fjRel_iff] at hrel
    subst hrel
    exact ⟨fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init (t + 1), rfl, ⟨t + 1, rfl⟩⟩

/-- If $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \in
\mathcal{X}^{\mathrm{ab}}_0(d_{x,0}) \times \Theta^{\mathrm{ab}}(d_{\lambda,0}, W^{\mathrm{ab}})$
with $d_{\lambda,0} \ge 1$ and $W^{\mathrm{ab}} \in \mathcal{S}_n$, then every concrete
configuration $c \in \Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$
satisfies $\mathcal{T}(c.1, c.2) \preceq_\delta
\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$. -/
theorem approxSimulates_of_mem_pi {n dx₀ dlambda₀ : ℕ} {γ δ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {c : FJConfig n}
    (hxchk_ab : xchk_ab_init ∈ absInitStates n dx₀)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda₀ W_ab)
    (hdlambda₀ : 1 ≤ dlambda₀)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hc : c ∈ Pi γ xchk_ab_init θ_ab δ) :
    ApproxSimulates (fjTransition γ c.1 c.2) (fjTransition γ xchk_ab_init θ_ab) δ :=
  approxSimulates_of_mem_pi_admissible
    (mem_admissibleConfigs_of_mem_abs hxchk_ab hθ_ab hdlambda₀ hW_ab) hc

/-- Reverse $\delta$-approximate simulation for configurations in $\Pi$: if the abstract
configuration $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$ satisfies the
threshold margin condition `ThresholdMargin γ xchk_ab_init θ_ab δ` and
$c \in \Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$, then
$\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})
\preceq_\delta \mathcal{T}(c.1, c.2)$. -/
theorem approxSimulates_abs_to_concrete_of_mem_pi {n dx₀ dlambda₀ : ℕ} {γ δ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {c : FJConfig n}
    (hxchk_ab : xchk_ab_init ∈ absInitStates n dx₀)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda₀ W_ab)
    (hdlambda₀ : 1 ≤ dlambda₀)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hmargin_ab : ThresholdMargin γ xchk_ab_init θ_ab δ)
    (hc : c ∈ Pi γ xchk_ab_init θ_ab δ) :
    ApproxSimulates (fjTransition γ xchk_ab_init θ_ab) (fjTransition γ c.1 c.2) δ := by
  have hab := mem_admissibleConfigs_of_mem_abs hxchk_ab hθ_ab hdlambda₀ hW_ab
  rcases (thresholdMargin_iff_forall_time γ xchk_ab_init θ_ab δ).mp hmargin_ab with ⟨hδ, hV_ab⟩
  let R : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    Set.range fun t : ℕ ↦
      (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t, fjStatePath c.2.1 c.2.2 c.1 t)
  refine ⟨R, le_of_lt hδ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩
  · intro xchka0 ha0
    rw [fjTransition_initStates, Set.mem_singleton_iff] at ha0
    subst ha0
    exact ⟨c.1, rfl, ⟨0, rfl⟩⟩
  · rintro _ ⟨t, rfl⟩
    have hdist : ‖fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t) -
        fstHalf (fjStatePath c.2.1 c.2.2 c.1 t)‖ ≤ δ * Real.sqrt (n : ℝ) := by
      rw [norm_sub_rev]
      exact norm_fstHalf_fjStatePath_sub_le_of_mem_pi hab hc t
    exact ⟨hdist, normHammingDist_quantize_le_of_norm_sub_le hδ (hV_ab t) hdist⟩
  · rintro _ ⟨t, rfl⟩ xchka' hrel
    rw [fjTransition_rel, fjRel_iff] at hrel
    subst hrel
    exact ⟨fjStatePath c.2.1 c.2.2 c.1 (t + 1), rfl, ⟨t + 1, rfl⟩⟩

/-- If the abstract transition model
$\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$ fails
to satisfy the relaxed observation specification $\Phi^{\kappa + \delta}$, then no concrete
system $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$ with
$(\check{x}_{\mathrm{init}}, \theta) \in
\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$ satisfies
$\Phi^\kappa$. -/
theorem prop_trans {n dx₀ dlambda₀ : ℕ} {γ δ κ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {y_obs : ℕ → Fin n → ℝ} {T : ℕ}
    (hxchk_ab : xchk_ab_init ∈ absInitStates n dx₀)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda₀ W_ab)
    (hdlambda₀ : 1 ≤ dlambda₀)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (h_not_sat : ¬ sysSatObs γ xchk_ab_init θ_ab y_obs T (κ + δ)) :
    ∀ c ∈ Pi γ xchk_ab_init θ_ab δ, ¬ sysSatObs γ c.1 c.2 y_obs T κ := by
  intro c hc hsat
  apply h_not_sat
  rw [sysSatObs_iff] at hsat ⊢
  have hsim := approxSimulates_of_mem_pi hxchk_ab hθ_ab hdlambda₀ hW_ab hc
  intro t ht
  have h_out := (approxSimulates_fjTransition_bound γ c.1 xchk_ab_init c.2 θ_ab δ hsim t).2
  have h_obs := hsat t ht
  calc normHammingDist (fjOutputSeq γ xchk_ab_init θ_ab t) (y_obs t)
      ≤ normHammingDist (fjOutputSeq γ xchk_ab_init θ_ab t) (fjOutputSeq γ c.1 c.2 t) +
          normHammingDist (fjOutputSeq γ c.1 c.2 t) (y_obs t) :=
        normHammingDist_triangle _ _ _
    _ = normHammingDist (fjOutputSeq γ c.1 c.2 t) (fjOutputSeq γ xchk_ab_init θ_ab t) +
          normHammingDist (fjOutputSeq γ c.1 c.2 t) (y_obs t) := by
        rw [normHammingDist_comm]
    _ ≤ δ + κ := add_le_add h_out h_obs
    _ = κ + δ := add_comm δ κ

/-! ### Covering Set $[\Pi_*]_{(d_x, d_\lambda)}$ and Proposition 2 -/

/-- The discretized covering configuration set $[\Pi_*]_{(d_x, d_\lambda)} \subseteq
\mathcal{X}^{\mathrm{ab}}_0(d_x) \times (\mathcal{L}(d_\lambda)^n \times \{W^{\mathrm{ab}}\})$
consisting of all abstract configurations $(\check{x}^{\mathrm{ab}}_{\mathrm{init}},
\theta^{\mathrm{ab}})$ that lie within the grid discretization bounds of at least one concrete
configuration $(\check{x}_{\mathrm{init}}, \theta) \in \Pi_*$. -/
@[expose] def absCoverSet {n : ℕ} (Pi_star : Set (FJConfig n)) (dx dlambda : ℕ)
    (W_ab : Matrix (Fin n) (Fin n) ℝ) : Set (FJConfig n) :=
  {c_ab ∈ absInitStates n dx ×ˢ absParamSet n dlambda W_ab |
    ∃ c ∈ Pi_star,
      ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
      ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
        1 / (2 * (dlambda : ℝ))}

theorem absCoverSet_def {n : ℕ} (Pi_star : Set (FJConfig n)) (dx dlambda : ℕ)
    (W_ab : Matrix (Fin n) (Fin n) ℝ) :
    absCoverSet Pi_star dx dlambda W_ab =
      {c_ab ∈ absInitStates n dx ×ˢ absParamSet n dlambda W_ab |
        ∃ c ∈ Pi_star,
          ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
          ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
            1 / (2 * (dlambda : ℝ))} := rfl

@[simp, grind =]
theorem mem_absCoverSet_iff {n : ℕ} {Pi_star : Set (FJConfig n)} {dx dlambda : ℕ}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {c_ab : FJConfig n} :
    c_ab ∈ absCoverSet Pi_star dx dlambda W_ab ↔
      (c_ab.1 ∈ absInitStates n dx ∧ c_ab.2 ∈ absParamSet n dlambda W_ab) ∧
      ∃ c ∈ Pi_star,
        ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
        ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
          1 / (2 * (dlambda : ℝ)) := Iff.rfl

/-- The discretized covering abstraction set $[\Pi_*]_{(d_x, d_\lambda)}$ is finite. -/
theorem finite_absCoverSet {n : ℕ} (Pi_star : Set (FJConfig n)) (dx dlambda : ℕ)
    (W_ab : Matrix (Fin n) (Fin n) ℝ) :
    (absCoverSet Pi_star dx dlambda W_ab).Finite :=
  ((finite_absInitStates n dx).prod (finite_absParamSet n dlambda W_ab)).subset fun _ hc ↦ hc.1

/-- Every concrete configuration $c \in \Pi_* \subseteq \mathrm{dup}(\mathcal{I}^n) \times
(\mathcal{I}^n \times \mathcal{S}_n)$ is covered by some abstract configuration
$c^{\mathrm{ab}} \in [\Pi_*]_{(d_x, d_\lambda)}$ whenever $d_x, d_\lambda \ge 1$. -/
theorem exists_mem_absCoverSet_of_mem {n dx dlambda : ℕ} {Pi_star : Set (FJConfig n)}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {c : FJConfig n}
    (hdx : 1 ≤ dx) (hdlambda : 1 ≤ dlambda)
    (hPi_star : Pi_star ⊆ AdmissibleConfigs n) (hc : c ∈ Pi_star) :
    ∃ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
      ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
      ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
        1 / (2 * (dlambda : ℝ)) := by
  have hc_adm := hPi_star hc
  obtain ⟨xchk_ab, hxchk_ab, hx0_dist⟩ :=
    exists_mem_absInitStates_norm_sub_le hdx hc_adm.1
  obtain ⟨lam_ab, hlam_ab, hlam_dist⟩ :=
    exists_mem_absStubbornSet_norm_diagonal_sub_le hdlambda hc_adm.2.1
  refine ⟨(xchk_ab, (lam_ab, W_ab)), ?_, hx0_dist, hlam_dist⟩
  exact ⟨⟨hxchk_ab, hlam_ab, rfl⟩, ⟨c, hc, hx0_dist, hlam_dist⟩⟩

/-- For $\delta > 0$ and $(d_x : \mathbb{R}) \ge \frac{1}{2\delta}$, the resolution parameter $d_x$
satisfies $d_x \ge 1$. -/
theorem one_le_dx_of_one_div_two_mul_le {dx : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ)) : 1 ≤ dx := by
  have hpos : (0 : ℝ) < (dx : ℝ) := lt_of_lt_of_le (by positivity) hdx_δ
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)

/-- If $d_x, d_\lambda \ge 1$ and $\varepsilon_x \le (1 - \|(I - \Lambda) W\|)\delta$, then the
matrix perturbation bound satisfies $\varepsilon_w < (1 - \|(I - \Lambda) W\|)\delta$. -/
theorem eps_w_lt_of_apprx_condition {n dx dlambda : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {eps_w δ : ℝ}
    (hdx : 1 ≤ dx) (hdlambda : 1 ≤ dlambda)
    (heps_δ : epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal lam) * W‖) * δ) :
    eps_w < (1 - ‖(1 - Matrix.diagonal lam) * W‖) * δ := by
  have hdx_pos : (0 : ℝ) < 1 / (2 * (dx : ℝ)) := by positivity
  have hdlambda_pos : (0 : ℝ) < (‖W‖ + 1) / (2 * (dlambda : ℝ)) := by
    have : 0 ≤ ‖W‖ := norm_nonneg W
    positivity
  rw [epsX_def] at heps_δ
  linarith

/-- For any nonempty configuration set $\Pi_*$, if $d_x, d_\lambda \ge 1$, $\delta > 0$, and
$\varepsilon_x \le (1 - \|(I - \Lambda) W\|)\delta$ holds for all configurations in $\Pi_*$, then
$\varepsilon_w < (1 - \inf_{\Pi_*} \|(I - \Lambda) W\|)\delta$. -/
theorem eps_w_lt_sInf_of_apprx_condition {n dx dlambda : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {Pi_star : Set (FJConfig n)} {eps_w δ : ℝ}
    (hne : Pi_star.Nonempty) (hdx : 1 ≤ dx) (hdlambda : 1 ≤ dlambda) (hδ : 0 < δ)
    (h_apprx : ∀ c ∈ Pi_star,
      epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ) :
    eps_w < (1 - sInf ((fun c : FJConfig n ↦ ‖(1 - Matrix.diagonal c.2.1) * W‖) '' Pi_star)) *
      δ := by
  obtain ⟨c₀, hc₀⟩ := hne
  have hbdd : BddBelow ((fun c : FJConfig n ↦ ‖(1 - Matrix.diagonal c.2.1) * W‖) '' Pi_star) :=
    ⟨0, by rintro _ ⟨c, _, rfl⟩; exact norm_nonneg _⟩
  have hinf_le : sInf ((fun c : FJConfig n ↦ ‖(1 - Matrix.diagonal c.2.1) * W‖) '' Pi_star) ≤
      ‖(1 - Matrix.diagonal c₀.2.1) * W‖ :=
    csInf_le hbdd ⟨c₀, hc₀, rfl⟩
  have hlt := eps_w_lt_of_apprx_condition hdx hdlambda (h_apprx c₀ hc₀)
  nlinarith

/-- Any concrete configuration $c \in \Pi_*$ that lies within the grid distance bounds of an
abstract configuration $c^{\mathrm{ab}}$ with $c^{\mathrm{ab}}.2.2 = W^{\mathrm{ab}}$ belongs to
$\Pi(c^{\mathrm{ab}}.1, c^{\mathrm{ab}}.2, \delta)$ under the hypotheses of Proposition 2. -/
theorem mem_pi_of_mem_pi_star {n dx dlambda : ℕ} {γ δ eps_w : ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {Pi_star : Set (FJConfig n)}
    {c c_ab : FJConfig n}
    (heps_w : 0 ≤ eps_w)
    (hW_dist : ‖W - W_ab‖ ≤ eps_w)
    (hPi_star : Pi_star ⊆ {c ∈ AdmissibleConfigs n | c.2.2 = W} ∩ Pi1 n ∩ Pi2 γ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (hdlambda : 1 ≤ dlambda)
    (h_apprx : ∀ c ∈ Pi_star,
      epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ)
    (hc : c ∈ Pi_star)
    (hc_ab_W : c_ab.2.2 = W_ab)
    (hx0_dist : ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
        1 / (2 * (dlambda : ℝ))) :
    c ∈ Pi γ c_ab.1 c_ab.2 δ := by
  rcases hPi_star hc with ⟨⟨⟨hc_adm, hc_W⟩, hc_pi1⟩, hc_pi2⟩
  refine ⟨⟨hc_pi1, hc_pi2⟩, hc_adm, dx, dlambda, eps_w, hdx_δ, hdlambda, heps_w, ?_, ?_,
    hx0_dist, hlam_dist⟩
  · rw [hc_W]
    exact h_apprx c hc
  · rw [hc_ab_W, hc_W, norm_sub_rev]
    exact hW_dist

/-- Sound refutation of observation compatibility over a configuration set $\Pi_*$: if every
abstract configuration in the discretized covering set $[\Pi_*]_{(d_x, d_\lambda)}$ fails to
satisfy $\Phi^{\kappa + \delta}$, then no concrete configuration in $\Pi_*$ satisfies
$\Phi^\kappa$. -/
theorem prop_verification_part1 {n dx dlambda : ℕ} {γ δ κ eps_w : ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {Pi_star : Set (FJConfig n)}
    {y_obs : ℕ → Fin n → ℝ} {T : ℕ}
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (heps_w : 0 ≤ eps_w)
    (hW_dist : ‖W - W_ab‖ ≤ eps_w)
    (hδ : 0 < δ)
    (hPi_star : Pi_star ⊆ {c ∈ AdmissibleConfigs n | c.2.2 = W} ∩ Pi1 n ∩ Pi2 γ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (hdlambda : 1 ≤ dlambda)
    (h_apprx : ∀ c ∈ Pi_star,
      epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ)
    (h_not_sat : ∀ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
      ¬ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ + δ)) :
    ∀ c ∈ Pi_star, ¬ sysSatObs γ c.1 c.2 y_obs T κ := by
  intro c hc
  have hdx : 1 ≤ dx := one_le_dx_of_one_div_two_mul_le hδ hdx_δ
  have hPi_adm : Pi_star ⊆ AdmissibleConfigs n :=
    fun x hx ↦ (hPi_star hx).1.1.1
  obtain ⟨c_ab, hc_ab, hx0_dist, hlam_dist⟩ :=
    exists_mem_absCoverSet_of_mem hdx hdlambda hPi_adm hc
  have hc_pi : c ∈ Pi γ c_ab.1 c_ab.2 δ :=
    mem_pi_of_mem_pi_star heps_w hW_dist hPi_star hdx_δ hdlambda h_apprx hc
      hc_ab.1.2.2 hx0_dist hlam_dist
  exact prop_trans hc_ab.1.1 hc_ab.1.2 hdlambda hW_ab (h_not_sat c_ab hc_ab) c hc_pi

/-- Witness transfer from the covering abstraction $[\Pi_*]_{(d_x, d_\lambda)}$ to $\Pi_*$: if some
abstract configuration $c^{\mathrm{ab}} \in [\Pi_*]_{(d_x, d_\lambda)}$ satisfies the threshold
margin condition and the tightened specification $\Phi^{\kappa - \delta}$, then there exists a
concrete configuration $c \in \Pi_*$ satisfying $\Phi^\kappa$. -/
theorem prop_verification_part2 {n dx dlambda : ℕ} {γ δ κ eps_w : ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {Pi_star : Set (FJConfig n)}
    {y_obs : ℕ → Fin n → ℝ} {T : ℕ}
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (heps_w : 0 ≤ eps_w)
    (hW_dist : ‖W - W_ab‖ ≤ eps_w)
    (hPi_star : Pi_star ⊆ {c ∈ AdmissibleConfigs n | c.2.2 = W} ∩ Pi1 n ∩ Pi2 γ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (hdlambda : 1 ≤ dlambda)
    (h_apprx : ∀ c ∈ Pi_star,
      epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ)
    (h_ex : ∃ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
      ThresholdMargin γ c_ab.1 c_ab.2 δ ∧ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ - δ)) :
    ∃ c ∈ Pi_star, sysSatObs γ c.1 c.2 y_obs T κ := by
  rcases h_ex with ⟨c_ab, ⟨⟨hc_ab_init, hc_ab_param⟩, ⟨c, hc, hx0_dist, hlam_dist⟩⟩,
    hmargin_ab, hsat_ab⟩
  have hc_pi : c ∈ Pi γ c_ab.1 c_ab.2 δ :=
    mem_pi_of_mem_pi_star heps_w hW_dist hPi_star hdx_δ hdlambda h_apprx hc
      hc_ab_param.2 hx0_dist hlam_dist
  have hsim := approxSimulates_abs_to_concrete_of_mem_pi hc_ab_init hc_ab_param
    hdlambda hW_ab hmargin_ab hc_pi
  refine ⟨c, hc, ?_⟩
  rw [sysSatObs_iff] at hsat_ab ⊢
  intro t ht
  have h_out := (approxSimulates_fjTransition_bound γ c_ab.1 c.1 c_ab.2 c.2 δ hsim t).2
  have h_obs := hsat_ab t ht
  calc normHammingDist (fjOutputSeq γ c.1 c.2 t) (y_obs t)
      ≤ normHammingDist (fjOutputSeq γ c.1 c.2 t) (fjOutputSeq γ c_ab.1 c_ab.2 t) +
          normHammingDist (fjOutputSeq γ c_ab.1 c_ab.2 t) (y_obs t) :=
        normHammingDist_triangle _ _ _
    _ = normHammingDist (fjOutputSeq γ c_ab.1 c_ab.2 t) (fjOutputSeq γ c.1 c.2 t) +
          normHammingDist (fjOutputSeq γ c_ab.1 c_ab.2 t) (y_obs t) := by
        rw [normHammingDist_comm]
    _ ≤ δ + (κ - δ) := add_le_add h_out h_obs
    _ = κ := by ring

/-- Combined simulation-based verification theorem over a configuration set $\Pi_*$ covered by
$[\Pi_*]_{(d_x, d_\lambda)}$:
1. if $\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})
   \not\models \Phi^{\kappa + \delta}$ for all
   $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \in [\Pi_*]_{(d_x, d_\lambda)}$,
   then $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \not\models \Phi^\kappa$ for all
   $(\check{x}_{\mathrm{init}}, \theta) \in \Pi_*$;
2. if some $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \in
   [\Pi_*]_{(d_x, d_\lambda)}$ satisfies the threshold margin condition and
   $\mathcal{T}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \models
   \Phi^{\kappa - \delta}$, then some $(\check{x}_{\mathrm{init}}, \theta) \in \Pi_*$ satisfies
   $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \models \Phi^\kappa$. -/
theorem prop_verification {n dx dlambda : ℕ} {γ δ κ eps_w : ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {Pi_star : Set (FJConfig n)}
    {y_obs : ℕ → Fin n → ℝ} {T : ℕ}
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (heps_w : 0 ≤ eps_w)
    (hW_dist : ‖W - W_ab‖ ≤ eps_w)
    (hδ : 0 < δ)
    (hPi_star : Pi_star ⊆ {c ∈ AdmissibleConfigs n | c.2.2 = W} ∩ Pi1 n ∩ Pi2 γ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (hdlambda : 1 ≤ dlambda)
    (h_apprx : ∀ c ∈ Pi_star,
      epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ) :
    ((∀ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
        ¬ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ + δ)) →
      ∀ c ∈ Pi_star, ¬ sysSatObs γ c.1 c.2 y_obs T κ) ∧
    ((∃ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
        ThresholdMargin γ c_ab.1 c_ab.2 δ ∧ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ - δ)) →
      ∃ c ∈ Pi_star, sysSatObs γ c.1 c.2 y_obs T κ) :=
  ⟨prop_verification_part1 hW_ab heps_w hW_dist hδ hPi_star hdx_δ hdlambda h_apprx,
    prop_verification_part2 hW_ab heps_w hW_dist hPi_star hdx_δ hdlambda h_apprx⟩

private theorem one_mem_stochasticMatrices_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ StochasticMatrices 2 := by
  rw [mem_stochasticMatrices_iff]
  exact ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
    fun i ↦ by simp [Matrix.one_apply]⟩

private theorem norm_one_matrix_two_le :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
  have h : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro _; simp

private theorem norm_one_sub_const_diag_two_le {c : ℝ} (hc : 0 ≤ 1 - c) :
    ‖(1 - Matrix.diagonal (fun _ : Fin 2 ↦ c) : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 - c := by
  have h : (1 - Matrix.diagonal (fun _ : Fin 2 ↦ c) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal (fun _ : Fin 2 ↦ 1 - c) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
  intro _; simp [abs_of_nonneg hc]

private theorem exists_pow_lt_of_lt_one_verif {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hε : 0 < ε) : ∃ t : ℕ, a ^ t < ε := by
  have hr : 0 < (1 - a) / a := by positivity
  obtain ⟨t, ht⟩ := exists_nat_gt ((1 / ε) / ((1 - a) / a))
  refine ⟨t, ?_⟩
  have h1 : 1 / ε < (t : ℝ) * ((1 - a) / a) := (div_lt_iff₀ hr).mp ht
  have hbern : 1 + (t : ℝ) * ((1 - a) / a) ≤ (1 + (1 - a) / a) ^ t :=
    one_add_mul_le_pow (by linarith) t
  have hinv : 1 + (1 - a) / a = a⁻¹ := by field_simp [ne_of_gt ha0]; ring
  rw [hinv, inv_pow] at hbern
  have hlt : 1 / ε < (a ^ t)⁻¹ := by linarith
  rw [one_div, inv_lt_inv₀ hε (pow_pos ha0 t)] at hlt
  exact hlt

/-- Counterexample showing that the fixed-$W$ constraint `c.2.2 = W` inside `hPi_star` is
mathematically necessary for Proposition 2 (`prop_verification_part1`): if $\Pi_*$ is only
assumed to satisfy `Pi_star ⊆ AdmissibleConfigs n ∩ Pi1 n ∩ Pi2 γ δ` (allowing concrete
configurations with $c.2.2 \ne W$), then Part 1 fails even at $\gamma = 1/2$ with
$W^{\mathrm{ab}} = W \in \mathcal{S}_n$, $\varepsilon_w = 0$, binary observations, and both
$W$- and $c.2.2$-indexed versions of Equation (11) plus the infimum bound satisfied. -/
theorem not_prop_verification_without_fixed_W :
    ∃ (n dx dlambda : ℕ) (γ δ κ eps_w : ℝ)
      (W W_ab : Matrix (Fin n) (Fin n) ℝ) (Pi_star : Set (FJConfig n))
      (y_obs : ℕ → Fin n → ℝ) (T : ℕ),
      0 < n ∧ γ = 1 / 2 ∧
      (∀ t : ℕ, y_obs t ∈ BinaryOutputs n) ∧
      W ∈ StochasticMatrices n ∧
      W_ab ∈ StochasticMatrices n ∧
      0 ≤ eps_w ∧
      ‖W - W_ab‖ ≤ eps_w ∧
      δ ≤ κ ∧ 0 < δ ∧
      Pi_star ⊆ AdmissibleConfigs n ∩ Pi1 n ∩ Pi2 γ δ ∧
      1 / (2 * δ) ≤ (dx : ℝ) ∧
      1 ≤ dlambda ∧
      (∀ c ∈ Pi_star,
        epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ) ∧
      (∀ c ∈ Pi_star,
        epsX c.2.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖) * δ) ∧
      eps_w < (1 - sInf ((fun c : FJConfig n ↦ ‖(1 - Matrix.diagonal c.2.1) * W‖) '' Pi_star)) *
        δ ∧
      (∀ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
        ¬ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ + δ)) ∧
      ¬ (∀ c ∈ Pi_star, ¬ sysSatObs γ c.1 c.2 y_obs T κ) := by
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let lam : Fin 2 → ℝ := fun _ ↦ 1 / 3
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 1]]
  let c : FJConfig 2 := (dupVec x0, (lam, W'))
  let y_obs : ℕ → Fin 2 → ℝ := fjOutputSeq (1 / 2) c.1 c.2
  refine ⟨2, 8192, 8192, 1 / 2, 1 / 128, 1 / 128, 0, W, W, {c}, y_obs, 1, ?_⟩
  have hW'_stoch : W' ∈ StochasticMatrices 2 := by
    rw [mem_stochasticMatrices_iff]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W'],
      fun i ↦ by fin_cases i <;> simp [W', Fin.sum_univ_two]⟩
  have hc_adm : c ∈ AdmissibleConfigs 2 :=
    ⟨⟨x0, fun i ↦ by fin_cases i <;> simp [x0, Set.mem_Icc], rfl⟩,
      fun _ ↦ by simp only [Set.mem_Icc]; norm_num, hW'_stoch⟩
  have hW'_norm : ‖W'‖ ≤ Real.sqrt 2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun v ↦ ?_
    have hv_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hWv_sq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) W') v‖ ^ 2 =
        2 * (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) W') v 0 = v 1 := by
        simp [W', Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) W') v 1 = v 1 := by
        simp [W', Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1, Real.norm_eq_abs, sq_abs]; ring
    have hsq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) W') v‖ ^ 2 ≤
        (Real.sqrt 2 * ‖v‖) ^ 2 := by
      rw [hWv_sq, mul_pow, Real.sq_sqrt (by norm_num), hv_sq]; nlinarith [sq_nonneg (v 0)]
    nlinarith [norm_nonneg (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) W') v),
      mul_nonneg (Real.sqrt_nonneg (2 : ℝ)) (norm_nonneg v)]
  have hdiag_norm : ‖(1 - Matrix.diagonal lam : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 / 3 :=
    (norm_one_sub_const_diag_two_le (c := (1 / 3 : ℝ)) (by norm_num)).trans (by norm_num)
  have hmul_W' : ‖(1 - Matrix.diagonal lam) * W'‖ ≤ (2 / 3 : ℝ) * Real.sqrt 2 :=
    (norm_mul_le _ _).trans (mul_le_mul hdiag_norm hW'_norm (norm_nonneg W') (by norm_num))
  have hsqrt2_bound : Real.sqrt (2 : ℝ) < 142 / 100 := by
    have : Real.sqrt (2 : ℝ) ^ 2 < (142 / 100 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hc_pi1 : c ∈ Pi1 2 := ⟨hc_adm, by linarith⟩
  have htraj_step : ∀ t : ℕ, (fjTrajectory lam W' x0 t 1 = 1) ∧
      (t = 0 → fjTrajectory lam W' x0 t 0 = 0) ∧
      (1 ≤ t → fjTrajectory lam W' x0 t 0 = 2 / 3) := by
    intro t; induction t with
    | zero => exact ⟨by simp [x0], fun _ ↦ by simp [x0], fun h ↦ by omega⟩
    | succ t ih =>
      rcases ih with ⟨ih1, _, _⟩
      have h1 : fjTrajectory lam W' x0 (t + 1) 1 = 1 := by
        rw [fjTrajectory_succ, fjStep_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lam, W', x0,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (1 - 1 / 3) * (0 * fjTrajectory lam W' x0 t 0 + 1 * fjTrajectory lam W' x0 t 1) +
          1 / 3 * 1 = 1
        rw [ih1]; ring
      have h0 : fjTrajectory lam W' x0 (t + 1) 0 = 2 / 3 := by
        rw [fjTrajectory_succ, fjStep_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lam, W', x0,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (1 - 1 / 3) * (0 * fjTrajectory lam W' x0 t 0 + 1 * fjTrajectory lam W' x0 t 1) +
          1 / 3 * 0 = 2 / 3
        rw [ih1]; ring
      exact ⟨h1, fun h ↦ by omega, fun _ ↦ h0⟩
  have hsqrt_val : Real.sqrt (2 * (1 / 128 : ℝ)) = 1 / 8 := by
    rw [show (2 * (1 / 128 : ℝ)) = (1 / 8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc_pi2 : c ∈ Pi2 (1 / 2) (1 / 128) := by
    refine ⟨hc_adm, (thresholdMargin_iff_forall_time _ _ _ _).mpr ⟨by norm_num, fun t ↦ ?_⟩⟩
    rw [fstHalf_fjStatePath_dupVec]
    have hempty : nearThresholdFinset (1 / 2) (fjTrajectory lam W' x0 t)
        (Real.sqrt (2 * (1 / 128))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i
      rw [mem_nearThresholdFinset_iff, hsqrt_val, not_le]
      rcases htraj_step t with ⟨ht1, ht0_0, ht0_pos⟩
      fin_cases i <;> dsimp
      · rcases Nat.eq_zero_or_pos t with rfl | hpos
        · rw [ht0_0 rfl]; norm_num
        · rw [ht0_pos hpos]; norm_num
      · rw [ht1]; norm_num
    rw [hempty]; simp
  have h_apprx_W : ∀ z ∈ ({c} : Set (FJConfig 2)),
      epsX W 8192 8192 0 ≤ (1 - ‖(1 - Matrix.diagonal z.2.1) * W‖) * (1 / 128) := by
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    have hW_norm : ‖W‖ ≤ 1 := norm_one_matrix_two_le
    have hcontr : ‖(1 - Matrix.diagonal lam) * W‖ ≤ 2 / 3 := by simpa [W] using hdiag_norm
    rw [epsX_def]; nlinarith
  refine ⟨by omega, rfl, fun t ↦ fjOutputSeq_mem_binaryOutputs _ _ _ t,
    one_mem_stochasticMatrices_two, one_mem_stochasticMatrices_two, le_rfl, by simp, by norm_num,
    by norm_num, ?_, by norm_num, by norm_num, h_apprx_W, ?_, ?_, ?_, ?_⟩
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact ⟨⟨hc_adm, hc_pi1⟩, hc_pi2⟩
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    rw [epsX_def]; nlinarith [hW'_norm, hmul_W', hsqrt2_bound]
  · exact eps_w_lt_sInf_of_apprx_condition (Set.singleton_nonempty c) (by omega) (by omega)
      (by norm_num) h_apprx_W
  · intro c_ab hc_ab hsat
    rcases hc_ab with ⟨⟨hc_ab_init, _, hc_ab_W⟩, ⟨z, hz, hx0_dist, _⟩⟩
    rw [Set.mem_singleton_iff] at hz; subst hz
    have hstat_ab : ∀ t : ℕ, fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) = fstHalf c_ab.1 := by
      intro t
      rw [fstHalf_fjStatePath_of_mem_dupSet c_ab.2.1 c_ab.2.2
        (absInitStates_subset_dupSet_unitCube hc_ab_init) t]
      induction t with
      | zero => rfl
      | succ t ih => rw [fjTrajectory_succ, ih, hc_ab_W]; ext i; rw [fjStep_apply]; simp [W]; ring
    have hcoord_le : ∀ i : Fin 2, |fstHalf c.1 i - fstHalf c_ab.1 i| < 1 / 8192 := fun i ↦ by
      have hle := PiLp.norm_apply_le (fstHalf c.1 - fstHalf c_ab.1) i
      rw [Real.norm_eq_abs] at hle
      have hbd : Real.sqrt (2 : ℝ) / (2 * (8192 : ℝ)) < 1 / 8192 := by linarith
      exact lt_of_le_of_lt (hle.trans (by simpa using hx0_dist)) hbd
    have h0_ab : fstHalf c_ab.1 0 < 1 / 2 := by
      have h0 := abs_lt.mp (hcoord_le 0)
      have hc0 : fstHalf c.1 0 = 0 := by simp [c, x0]
      linarith
    have h1_ab : 1 / 2 ≤ fstHalf c_ab.1 1 := by
      have h1 := abs_lt.mp (hcoord_le 1)
      have hc1 : fstHalf c.1 1 = 1 := by simp [c, x0]
      linarith
    have h_ab_0 : fjOutputSeq (1 / 2) c_ab.1 c_ab.2 1 0 = 0 := by
      rw [fjOutputSeq_apply, fjOutputMap_apply, hstat_ab 1]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt h0_ab)
    have h_ab_1 : fjOutputSeq (1 / 2) c_ab.1 c_ab.2 1 1 = 1 := by
      rw [fjOutputSeq_apply, fjOutputMap_apply, hstat_ab 1]
      exact ite_eq_left_iff.mpr fun h ↦ absurd h1_ab h
    have h_y1 : y_obs 1 0 = 1 ∧ y_obs 1 1 = 1 := by
      rcases htraj_step 1 with ⟨ht1, _, ht0_pos⟩
      have hx10 : fstHalf (fjStatePath c.2.1 c.2.2 c.1 1) 0 = 2 / 3 := by
        rw [fstHalf_fjStatePath_dupVec]; exact ht0_pos le_rfl
      have hx11 : fstHalf (fjStatePath c.2.1 c.2.2 c.1 1) 1 = 1 := by
        rw [fstHalf_fjStatePath_dupVec]; exact ht1
      exact ⟨by simp only [y_obs, fjOutputSeq_apply, fjOutputMap_apply, hx10]; norm_num,
        by simp only [y_obs, fjOutputSeq_apply, fjOutputMap_apply, hx11]; norm_num⟩
    have hdist_1 : normHammingDist (fjOutputSeq (1 / 2) c_ab.1 c_ab.2 1) (y_obs 1) = 1 / 2 := by
      rw [normHammingDist_def, Fin.sum_univ_two, h_ab_0, h_ab_1, h_y1.1, h_y1.2]; norm_num
    have hle := (sysSatObs_iff _ _ _ _ _ _).mp hsat 1 le_rfl
    rw [hdist_1] at hle; norm_num at hle
  · push Not; refine ⟨c, rfl, ?_⟩; rw [sysSatObs_iff]; intro t _; simp [y_obs]

/-- Counterexample showing that $W^{\mathrm{ab}} \in \mathcal{S}_n$ (Assumption 1, item 3) is
mathematically necessary for Proposition 2 (`prop_verification_part1`) over general real
thresholds $\gamma \in \mathbb{R}$: even with $W = I_2 \in \mathcal{S}_2$, the fixed-$W$
constraint $c.2.2 = W$ satisfied for all $c \in \Pi_*$, binary observations, and all other
hypotheses of Proposition 2 satisfied, dropping `hW_ab : W_ab ∈ StochasticMatrices n` allows the
abstract trajectory to leave $\mathcal{I}^2$ and cross $\gamma = 2$, refuting Part 1. -/
theorem not_prop_verification_without_stochastic_W_ab :
    ∃ (n dx dlambda : ℕ) (γ δ κ eps_w : ℝ)
      (W W_ab : Matrix (Fin n) (Fin n) ℝ) (Pi_star : Set (FJConfig n))
      (y_obs : ℕ → Fin n → ℝ) (T : ℕ),
      0 < n ∧
      (∀ t : ℕ, y_obs t ∈ BinaryOutputs n) ∧
      W ∈ StochasticMatrices n ∧
      0 ≤ eps_w ∧
      ‖W - W_ab‖ ≤ eps_w ∧
      δ ≤ κ ∧ 0 < δ ∧
      Pi_star ⊆ {c ∈ AdmissibleConfigs n | c.2.2 = W} ∩ Pi1 n ∩ Pi2 γ δ ∧
      1 / (2 * δ) ≤ (dx : ℝ) ∧
      1 ≤ dlambda ∧
      (∀ c ∈ Pi_star,
        epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ) ∧
      eps_w < (1 - sInf ((fun c : FJConfig n ↦ ‖(1 - Matrix.diagonal c.2.1) * W‖) '' Pi_star)) *
        δ ∧
      (∀ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
        ¬ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ + δ)) ∧
      ¬ (∀ c ∈ Pi_star, ¬ sysSatObs γ c.1 c.2 y_obs T κ) := by
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let lam : Fin 2 → ℝ := fun _ ↦ 1 / 128
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4 / 5, 3 / 5], ![0, 0]]
  let eps_w : ℝ := 30 / 8192
  let W_ab : Matrix (Fin 2) (Fin 2) ℝ := W + eps_w • Q
  let c : FJConfig 2 := (dupVec x0, (lam, W))
  let y_obs : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let lam_max : ℝ := 1 / 128 + 1 / (2 * (65536 : ℝ))
  let lam_min : ℝ := 1 / 128 - 1 / (2 * (65536 : ℝ))
  let x_min : ℝ := 1 - 1 / (65536 : ℝ)
  let a_min : ℝ := (1 - lam_max) * (1 + eps_w * (4 / 5))
  let b_min : ℝ := (1 - lam_max) * (eps_w * (3 / 5)) * x_min + lam_min * x_min
  let ustar : ℝ := b_min / (1 - a_min)
  have ha_pos : 0 < a_min := by norm_num [a_min, lam_max, eps_w]
  have ha_lt : a_min < 1 := by norm_num [a_min, lam_max, eps_w]
  have hustar_gt : 2 < ustar := by norm_num [ustar, a_min, b_min, lam_max, lam_min, x_min, eps_w]
  have hgap_pos : 0 < ustar - x_min := by
    norm_num [ustar, a_min, b_min, lam_max, lam_min, x_min, eps_w]
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one_verif ha_pos ha_lt
    (show 0 < (ustar - 2) / (ustar - x_min) by positivity)
  have hT_ge : 2 ≤ ustar - a_min ^ T * (ustar - x_min) := by
    have := (lt_div_iff₀ hgap_pos).mp hT; linarith
  have hM_norm : ‖(1 - Matrix.diagonal lam) * W‖ ≤ 127 / 128 := by
    rw [show W = 1 from rfl, mul_one]
    exact (norm_one_sub_const_diag_two_le (c := (1 / 128 : ℝ)) (by norm_num)).trans (by norm_num)
  have h_apprx_W : ∀ z ∈ ({c} : Set (FJConfig 2)),
      epsX W 65536 65536 eps_w ≤ (1 - ‖(1 - Matrix.diagonal z.2.1) * W‖) * (31 / 64) := by
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    have hW_norm : ‖W‖ ≤ 1 := norm_one_matrix_two_le
    rw [epsX_def]
    dsimp only [c, eps_w]
    linarith [hW_norm, hM_norm]
  have hstat : ∀ t : ℕ, fjTrajectory lam W x0 t = x0 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ k ih => ext i; rw [fjTrajectory_succ, ih, fjStep_apply]; simp [W]; ring
  refine ⟨2, 65536, 65536, 2, 31 / 64, 1 / 2, eps_w, W, W_ab, {c}, y_obs, T, by omega,
    fun _ i ↦ by fin_cases i <;> simp [y_obs], one_mem_stochasticMatrices_two,
    by norm_num [eps_w], ?_, by norm_num, by norm_num, ?_, by norm_num, by omega, h_apprx_W,
    eps_w_lt_sInf_of_apprx_condition (Set.singleton_nonempty c) (by omega) (by omega)
      (by norm_num) h_apprx_W, ?_, ?_⟩
  · have hQ_norm : ‖Q‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      have hsq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Q) v‖ ^ 2 ≤
          ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        have h0 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Q) v 0 =
            4 / 5 * v 0 + 3 / 5 * v 1 := by
          simp [Q, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have h1 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Q) v 1 = 0 := by
          simp [Q, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (3 / 5 * v 0 - 4 / 5 * v 1)]
      nlinarith [norm_nonneg (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Q) v),
        norm_nonneg v]
    have hsub : W - W_ab = -(eps_w • Q) := by simp [W_ab]
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num [eps_w])]
    nlinarith [show (0 : ℝ) ≤ eps_w by norm_num [eps_w]]
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    have hadm : c ∈ AdmissibleConfigs 2 :=
      ⟨⟨x0, fun i ↦ by fin_cases i <;> simp [x0], rfl⟩,
        fun _ ↦ by simp only [Set.mem_Icc]; norm_num, one_mem_stochasticMatrices_two⟩
    have hpi2 : c ∈ Pi2 2 (31 / 64) := by
      refine ⟨hadm, (thresholdMargin_iff_forall_time _ _ _ _).mpr ⟨by norm_num, fun t ↦ ?_⟩⟩
      rw [fstHalf_fjStatePath_dupVec, hstat t]
      have hempty : nearThresholdFinset 2 x0 (Real.sqrt (2 * (31 / 64 : ℝ))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi; rw [mem_nearThresholdFinset_iff] at hi
        have hsq : Real.sqrt (2 * (31 / 64 : ℝ)) ^ 2 = 31 / 32 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        have hlt : Real.sqrt (2 * (31 / 64 : ℝ)) < 1 := by
          nlinarith [Real.sqrt_nonneg (2 * (31 / 64 : ℝ))]
        have hx : |x0 i - 2| = 1 := by fin_cases i <;> simp [x0] <;> norm_num
        linarith
      rw [hempty]; simp; norm_num
    exact ⟨⟨⟨hadm, rfl⟩, hadm, by linarith⟩, hpi2⟩
  · intro c_ab hc_ab hsat
    rcases hc_ab with ⟨⟨hc_ab_init, _, hc_ab_W⟩, ⟨z, hz, hx0_dist, hlam_dist⟩⟩
    rw [Set.mem_singleton_iff] at hz; subst hz
    have hsqrt2 : Real.sqrt (2 : ℝ) < 2 := by
      have : Real.sqrt (2 : ℝ) ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    have hx_lo : ∀ i : Fin 2, x_min ≤ fstHalf c_ab.1 i := fun i ↦ by
      have hle := PiLp.norm_apply_le (fstHalf c.1 - fstHalf c_ab.1) i
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hle
      have hbd : Real.sqrt (2 : ℝ) / (2 * (65536 : ℝ)) < 1 / (65536 : ℝ) := by linarith
      have habs := abs_lt.mp (lt_of_le_of_lt (hle.trans (by simpa using hx0_dist)) hbd)
      have hci : fstHalf c.1 i = 1 := by fin_cases i <;> simp [c, x0]
      dsimp only [x_min]; linarith
    have hx_hi : fstHalf c_ab.1 1 ≤ 1 :=
      (fstHalf_mem_of_mem_dupSet (absInitStates_subset_dupSet_unitCube hc_ab_init) 1).2
    have hlam0_bounds : -(1 / (2 * (65536 : ℝ))) ≤ 1 / 128 - c_ab.2.1 0 ∧
        1 / 128 - c_ab.2.1 0 ≤ 1 / (2 * (65536 : ℝ)) := by
      have hdiag : (Matrix.diagonal lam : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal c_ab.2.1 =
          Matrix.diagonal (fun i : Fin 2 ↦ lam i - c_ab.2.1 i) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [show c.2.1 = lam from rfl, hdiag, Matrix.l2_opNorm_diagonal] at hlam_dist
      have h0 := (norm_le_pi_norm (fun i : Fin 2 ↦ lam i - c_ab.2.1 i) 0).trans hlam_dist
      exact abs_le.mp (by simpa [lam, Real.norm_eq_abs] using h0)
    have htraj1 : ∀ t : ℕ, fjTrajectory c_ab.2.1 W_ab (fstHalf c_ab.1) t 1 = fstHalf c_ab.1 1 := by
      intro t; induction t with
      | zero => rfl
      | succ k ih =>
        rw [fjTrajectory_succ, fjStep_apply]
        have hmul : (W_ab *ᵥ (fjTrajectory c_ab.2.1 W_ab (fstHalf c_ab.1) k).ofLp) 1 =
            fjTrajectory c_ab.2.1 W_ab (fstHalf c_ab.1) k 1 := by
          simp [W_ab, W, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hmul, ih]; ring
    have htraj0 : ∀ t : ℕ,
        ustar - a_min ^ t * (ustar - x_min) ≤
          fjTrajectory c_ab.2.1 W_ab (fstHalf c_ab.1) t 0 := by
      intro t; induction t with
      | zero => simpa only [fjTrajectory_zero, pow_zero, one_mul, sub_sub_cancel] using hx_lo 0
      | succ k ih =>
        rw [fjTrajectory_succ, fjStep_apply]
        have hmul : (W_ab *ᵥ (fjTrajectory c_ab.2.1 W_ab (fstHalf c_ab.1) k).ofLp) 0 =
            (1 + eps_w * (4 / 5)) * fjTrajectory c_ab.2.1 W_ab (fstHalf c_ab.1) k 0 +
              eps_w * (3 / 5) * fstHalf c_ab.1 1 := by
          simp only [W_ab, W, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, htraj1 k]
          norm_num [eps_w]
        have hu_nonneg : 0 ≤ ustar - a_min ^ k * (ustar - x_min) := by
          have hpow : a_min ^ k ≤ 1 := pow_le_one₀ (le_of_lt ha_pos) (le_of_lt ha_lt)
          have hx_nonneg : 0 ≤ x_min := by norm_num [x_min]
          nlinarith [hgap_pos, hpow, hx_nonneg]
        have hfix : a_min * ustar + b_min = ustar := by
          dsimp only [ustar]; field_simp [ne_of_gt (sub_pos.mpr ha_lt)]; ring
        have hstep_u : a_min * (ustar - a_min ^ k * (ustar - x_min)) + b_min =
            ustar - a_min ^ (k + 1) * (ustar - x_min) := by
          calc a_min * (ustar - a_min ^ k * (ustar - x_min)) + b_min
              = (a_min * ustar + b_min) - (a_min * a_min ^ k) * (ustar - x_min) := by ring
            _ = ustar - a_min ^ (k + 1) * (ustar - x_min) := by rw [hfix, ← pow_succ']
        rw [hmul, ← hstep_u]
        have h1 : 1 - lam_max ≤ 1 - c_ab.2.1 0 := by dsimp only [lam_max]; linarith
        have h2 : lam_min ≤ c_ab.2.1 0 := by dsimp only [lam_min]; linarith
        have h3 : 0 ≤ 1 - lam_max := by norm_num [lam_max]
        have h4 : 0 ≤ eps_w * (3 / 5) := by norm_num [eps_w]
        have h5 : 0 ≤ 1 + eps_w * (4 / 5) := by norm_num [eps_w]
        have h6 : 0 ≤ x_min := by norm_num [x_min]
        have h7 : 0 ≤ lam_min := by norm_num [lam_min]
        have hx1 := hx_lo 1
        have hx0 := hx_lo 0
        have hlin : (1 + eps_w * (4 / 5)) * (ustar - a_min ^ k * (ustar - x_min)) +
              eps_w * (3 / 5) * x_min ≤
            (1 + eps_w * (4 / 5)) * fjTrajectory c_ab.2.1 W_ab (fstHalf c_ab.1) k 0 +
              eps_w * (3 / 5) * fstHalf c_ab.1 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ih h5) (mul_le_mul_of_nonneg_left hx1 h4)
        have hlin_nonneg : 0 ≤ (1 + eps_w * (4 / 5)) * (ustar - a_min ^ k * (ustar - x_min)) +
            eps_w * (3 / 5) * x_min := by positivity
        have hmul_le : (1 - lam_max) *
            ((1 + eps_w * (4 / 5)) * (ustar - a_min ^ k * (ustar - x_min)) +
              eps_w * (3 / 5) * x_min) ≤
            (1 - c_ab.2.1 0) *
              ((1 + eps_w * (4 / 5)) * fjTrajectory c_ab.2.1 W_ab (fstHalf c_ab.1) k 0 +
                eps_w * (3 / 5) * fstHalf c_ab.1 1) :=
          mul_le_mul h1 hlin hlin_nonneg (by linarith)
        have hlam_le : lam_min * x_min ≤ c_ab.2.1 0 * fstHalf c_ab.1 0 :=
          mul_le_mul h2 hx0 h6 (by linarith)
        have hrewrite : a_min * (ustar - a_min ^ k * (ustar - x_min)) + b_min =
            (1 - lam_max) *
              ((1 + eps_w * (4 / 5)) * (ustar - a_min ^ k * (ustar - x_min)) +
                eps_w * (3 / 5) * x_min) + lam_min * x_min := by
          dsimp only [a_min, b_min]; ring
        rw [hrewrite]
        exact add_le_add hmul_le hlam_le
    have hfst_T : fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 T) =
        fjTrajectory c_ab.2.1 W_ab (fstHalf c_ab.1) T := by
      rw [hc_ab_W]
      exact fstHalf_fjStatePath_of_mem_dupSet c_ab.2.1 W_ab
        (absInitStates_subset_dupSet_unitCube hc_ab_init) T
    have h_ab_0 : fjOutputSeq 2 c_ab.1 c_ab.2 T 0 = 1 := by
      rw [fjOutputSeq_apply, fjOutputMap_apply, hfst_T]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (hT_ge.trans (htraj0 T)) h
    have h_ab_1 : fjOutputSeq 2 c_ab.1 c_ab.2 T 1 = 0 := by
      rw [fjOutputSeq_apply, fjOutputMap_apply, hfst_T, htraj1 T]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (by linarith))
    have hdist_T : normHammingDist (fjOutputSeq 2 c_ab.1 c_ab.2 T) (y_obs T) = 1 := by
      rw [normHammingDist_def, Fin.sum_univ_two, h_ab_0, h_ab_1]; simp [y_obs]; norm_num
    have hle := (sysSatObs_iff _ _ _ _ _ _).mp hsat T le_rfl
    rw [hdist_T] at hle; norm_num at hle
  · push Not; refine ⟨c, rfl, ?_⟩; rw [sysSatObs_iff]; intro t _
    have hout : ∀ i : Fin 2, fjOutputSeq 2 c.1 c.2 t i = 0 := fun i ↦ by
      rw [fjOutputSeq_apply, fjOutputMap_apply, fstHalf_fjStatePath_dupVec, hstat]
      fin_cases i <;> simp [x0]
    rw [normHammingDist_def, Fin.sum_univ_two, hout 0, hout 1]; simp [y_obs]

/-! ### Section IV: Mathematical Formulations for Numerical Experiments -/

/-- Linear convex combination $\check{x}(\alpha) = (1 - \alpha)\check{x}^{\mathrm{ab}} +
\alpha \check{x}$ interpolating between an abstract initial state $\check{x}^{\mathrm{ab}}$ and a
concrete initial state $\check{x}$ for $\alpha \in [0, 1]$. -/
@[expose] noncomputable def interpState {n : ℕ} (α : ℝ)
    (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  (1 - α) • xchk_ab + α • xchk

theorem interpState_def {n : ℕ} (α : ℝ)
    (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    interpState α xchk_ab xchk = (1 - α) • xchk_ab + α • xchk := rfl

@[simp]
theorem interpState_zero {n : ℕ} (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    interpState 0 xchk_ab xchk = xchk_ab := by
  simp [interpState]

@[simp]
theorem interpState_one {n : ℕ} (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    interpState 1 xchk_ab xchk = xchk := by
  simp [interpState]

/-- Linear convex combination $\lambda^{\mathrm{ab}}(\alpha) = (1 - \alpha)\lambda^{\mathrm{ab}} +
\alpha \lambda$ interpolating between an abstract stubbornness vector $\lambda^{\mathrm{ab}}$ and
a concrete stubbornness vector $\lambda$ for $\alpha \in [0, 1]$. -/
@[expose] def interpStubborn {n : ℕ} (α : ℝ) (lam_ab lam : Fin n → ℝ) : Fin n → ℝ :=
  (1 - α) • lam_ab + α • lam

theorem interpStubborn_def {n : ℕ} (α : ℝ) (lam_ab lam : Fin n → ℝ) :
    interpStubborn α lam_ab lam = (1 - α) • lam_ab + α • lam := rfl

@[simp]
theorem interpStubborn_zero {n : ℕ} (lam_ab lam : Fin n → ℝ) :
    interpStubborn 0 lam_ab lam = lam_ab := by
  simp [interpStubborn]

@[simp]
theorem interpStubborn_one {n : ℕ} (lam_ab lam : Fin n → ℝ) :
    interpStubborn 1 lam_ab lam = lam := by
  simp [interpStubborn]

/-- For $\alpha \in [0, 1]$, the initial-opinion distance between the interpolated state
$\check{x}(\alpha)$ and the abstract initial state $\check{x}^{\mathrm{ab}}$ scales linearly as
$\alpha \|\check{x}_{1:n} - \check{x}^{\mathrm{ab}}_{1:n}\|$. -/
theorem norm_fstHalf_interpState_sub_le {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖fstHalf (interpState α xchk_ab xchk) - fstHalf xchk_ab‖ =
      α * ‖fstHalf xchk - fstHalf xchk_ab‖ := by
  have hsub : fstHalf (interpState α xchk_ab xchk) - fstHalf xchk_ab =
      α • (fstHalf xchk - fstHalf xchk_ab) := by
    ext i
    change ((1 - α) * xchk_ab (Sum.inl i) + α * xchk (Sum.inl i)) - xchk_ab (Sum.inl i) =
      α * (xchk (Sum.inl i) - xchk_ab (Sum.inl i))
    ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα.1]

/-- For $\alpha \in [0, 1]$, the $L^2$ operator norm distance between the interpolated diagonal
stubbornness matrix $\mathrm{diag}(\lambda^{\mathrm{ab}}(\alpha))$ and
$\mathrm{diag}(\lambda^{\mathrm{ab}})$ scales linearly as
$\alpha \|\mathrm{diag}(\lambda) - \mathrm{diag}(\lambda^{\mathrm{ab}})\|$. -/
theorem norm_diagonal_interpStubborn_sub_le {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (lam_ab lam : Fin n → ℝ) :
    ‖(Matrix.diagonal (interpStubborn α lam_ab lam) : Matrix (Fin n) (Fin n) ℝ) -
        Matrix.diagonal lam_ab‖ =
      α * ‖(Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab‖ := by
  have hsub : (Matrix.diagonal (interpStubborn α lam_ab lam) : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.diagonal lam_ab =
      α • ((Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [interpStubborn, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα.1]

/-- The set of discretized abstract configurations $(\check{x}, \hat{\theta}) \in
\mathcal{X}^{\mathrm{ab}}_0(d_x) \times \Theta^{\mathrm{ab}}(d_\lambda, W)$ that both satisfy the
binary observation specification $\Phi^\kappa$ over horizon $T$ and satisfy the parameter proximity
constraint $\|\Lambda - \hat{\Lambda}\| \le \varepsilon_\Lambda$ relative to the true stubbornness
matrix $\Lambda = \mathrm{diag}(\lambda_{\mathrm{true}})$. -/
@[expose] def constrainedSolutionSet {n : ℕ} (γ : ℝ) (dx dlambda : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ) (lam_true : Fin n → ℝ)
    (eps_Lambda : ℝ) : Set (FJConfig n) :=
  {c ∈ absInitStates n dx ×ˢ absParamSet n dlambda W |
    sysSatObs γ c.1 c.2 y_obs T κ ∧
    ‖(Matrix.diagonal lam_true : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c.2.1‖ ≤ eps_Lambda}

theorem constrainedSolutionSet_def {n : ℕ} (γ : ℝ) (dx dlambda : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ)
    (lam_true : Fin n → ℝ) (eps_Lambda : ℝ) :
    constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps_Lambda =
      {c ∈ absInitStates n dx ×ˢ absParamSet n dlambda W |
        sysSatObs γ c.1 c.2 y_obs T κ ∧
        ‖(Matrix.diagonal lam_true : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c.2.1‖ ≤
          eps_Lambda} := rfl

@[simp, grind =]
theorem mem_constrainedSolutionSet_iff {n : ℕ} {γ : ℝ} {dx dlambda : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {y_obs : ℕ → Fin n → ℝ} {T : ℕ} {κ : ℝ}
    {lam_true : Fin n → ℝ} {eps_Lambda : ℝ} {c : FJConfig n} :
    c ∈ constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps_Lambda ↔
      (c.1 ∈ absInitStates n dx ∧ c.2 ∈ absParamSet n dlambda W) ∧
      sysSatObs γ c.1 c.2 y_obs T κ ∧
      ‖(Matrix.diagonal lam_true : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c.2.1‖ ≤
        eps_Lambda := Iff.rfl

/-- The constrained discretized verification solution set is finite. -/
theorem finite_constrainedSolutionSet {n : ℕ} (γ : ℝ) (dx dlambda : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ)
    (lam_true : Fin n → ℝ) (eps_Lambda : ℝ) :
    (constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps_Lambda).Finite :=
  ((finite_absInitStates n dx).prod (finite_absParamSet n dlambda W)).subset fun _ hc ↦ hc.1

/-- Monotonicity of the constrained verification solution set with respect to the stubbornness
constraint bound $\varepsilon_\Lambda$: relaxing $\varepsilon_1 \le \varepsilon_2$ enlarges the set
of admissible solutions. -/
theorem constrainedSolutionSet_mono {n : ℕ} {γ : ℝ} {dx dlambda : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {y_obs : ℕ → Fin n → ℝ} {T : ℕ} {κ : ℝ}
    {lam_true : Fin n → ℝ} {eps₁ eps₂ : ℝ} (heps : eps₁ ≤ eps₂) :
    constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₁ ⊆
      constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₂ := by
  rintro c ⟨hgrid, hsat, hdist⟩
  exact ⟨hgrid, hsat, hdist.trans heps⟩

/-- Cardinality monotonicity of the constrained verification solution set: the number of valid
abstract solutions is nondecreasing in the stubbornness constraint radius $\varepsilon_\Lambda$. -/
theorem constrainedSolutionSet_ncard_mono {n : ℕ} {γ : ℝ} {dx dlambda : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {y_obs : ℕ → Fin n → ℝ} {T : ℕ} {κ : ℝ}
    {lam_true : Fin n → ℝ} {eps₁ eps₂ : ℝ} (heps : eps₁ ≤ eps₂) :
    (constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₁).ncard ≤
      (constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₂).ncard :=
  Set.ncard_le_ncard (constrainedSolutionSet_mono heps)
    (finite_constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₂)

/-- Any totally stubborn agent ($\lambda_i = 1$) in the Friedkin–Johnsen model maintains its
initial opinion $x_i(t) = x_i(0)$ for all time steps $t \in \mathbb{N}$, justifying the state-space
dimension reduction for known opinion leaders. -/
theorem fjTrajectory_apply_eq_init_of_stubborn_eq_one {n : ℕ} {lam : Fin n → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hlam : lam i = 1) (t : ℕ) :
    fjTrajectory lam W x0 t i = x0 i := by
  induction t with
  | zero => rfl
  | succ t _ =>
    rw [fjTrajectory_succ, fjStep_apply, hlam]
    ring

/-! ### Concrete Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

/-- Spectral ($L^2$ operator) norm bound for a $2 \times 2$ symmetric matrix
$\begin{pmatrix} a & b \\ b & a \end{pmatrix}$: $\|A\| \le |a| + |b|$. -/
private theorem norm_symm_two_by_two_le (a b : ℝ) :
    ‖(Matrix.of ![![a, b], ![b, a]] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ |a| + |b| := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, a]]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hAv_sq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v‖ ^ 2 =
      (a * v 0 + b * v 1) ^ 2 + (b * v 0 + a * v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v 0 =
        a * v 0 + b * v 1 := by
      simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v 1 =
        b * v 0 + a * v 1 := by
      simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hcross : 4 * a * b * v 0 * v 1 ≤ 2 * |a| * |b| * ((v 0) ^ 2 + (v 1) ^ 2) := by
    have h1 : a * b * (v 0 * v 1) ≤ |a * b * (v 0 * v 1)| := le_abs_self _
    have h2 : |a * b * (v 0 * v 1)| = |a| * |b| * (|v 0| * |v 1|) := by
      rw [abs_mul, abs_mul, abs_mul]
    have h3 : 2 * (|v 0| * |v 1|) ≤ (v 0) ^ 2 + (v 1) ^ 2 := by
      have : 0 ≤ (|v 0| - |v 1|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (v 0), sq_abs (v 1)]
    have hab : 0 ≤ |a| * |b| := by positivity
    nlinarith
  have hsq_le : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v‖ ^ 2 ≤
      ((|a| + |b|) * ‖v‖) ^ 2 := by
    rw [hAv_sq, mul_pow, hv_sq]
    nlinarith [sq_abs a, sq_abs b, hcross]
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v),
    mul_nonneg (show 0 ≤ |a| + |b| by positivity) (norm_nonneg v)]

/-- Concrete non-degenerate interacting 2-agent polarized Friedkin–Johnsen system ($n = 2$,
threshold $\gamma = 1/2$, initial opinions $x_0 = (0, 1)$, stubbornness $\lambda = (3/4, 3/4)$,
non-identity symmetric mixing influence matrix
$W = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$, distinct perturbed abstract matrix
$W^{\mathrm{ab}} = \begin{pmatrix} 767/1024 & 257/1024 \\ 257/1024 & 767/1024 \end{pmatrix} \ne W$
with $\varepsilon_w = 1/512 > 0$, error tolerance $\delta = 1/128$, and grid resolutions
$d_x = 512$, $d_\lambda = 1024$). This witness has a genuinely non-stationary trajectory
($x(0) \ne x(1)$) and jointly inhabits `AbsDiscretization`, $\Pi_1 \cap \Pi_2(\delta)$,
$\Pi$, $[\{c\}]_{(d_x, d_\lambda)}$, `ThresholdMargin` for both concrete and abstract trajectories,
and bidirectional $\delta$-approximate simulation. -/
theorem concrete_intended_domain_nonvacuity :
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let lam : Fin 2 → ℝ := fun _ ↦ 3 / 4
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let W_ab : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![767 / 1024, 257 / 1024], ![257 / 1024, 767 / 1024]]
    let c : FJConfig 2 := (dupVec x0, (lam, W))
    W_ab ≠ W ∧
    fjTrajectory lam W x0 1 ≠ fjTrajectory lam W x0 0 ∧
    AbsDiscretization 512 1024 (1 / 512) W W_ab (absInitStates 2 512) ∧
    c ∈ Pi1 2 ∩ Pi2 (1 / 2) (1 / 128) ∧
    ∃ c_ab ∈ absCoverSet {c} 512 1024 W_ab,
      c ∈ Pi (1 / 2) c_ab.1 c_ab.2 (1 / 128) ∧
      ThresholdMargin (1 / 2) c_ab.1 c_ab.2 (1 / 128) ∧
      ApproxSimulates (fjTransition (1 / 2) c.1 c.2)
        (fjTransition (1 / 2) c_ab.1 c_ab.2) (1 / 128) ∧
      ApproxSimulates (fjTransition (1 / 2) c_ab.1 c_ab.2)
        (fjTransition (1 / 2) c.1 c.2) (1 / 128) := by
  intro x0 lam W W_ab c
  have hW_ne : W_ab ≠ W := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [W, W_ab] at h00
    norm_num at h00
  have hnonstat : fjTrajectory lam W x0 1 ≠ fjTrajectory lam W x0 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [fjTrajectory_succ, fjTrajectory_zero, fjStep_apply, lam, W, x0, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  have hx0 : x0 ∈ UnitCube 2 := by
    intro i
    fin_cases i <;> simp [x0, Set.mem_Icc]
  have hlam : ∀ i : Fin 2, lam i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    simp only [lam, Set.mem_Icc]
    norm_num
  have hW : W ∈ StochasticMatrices 2 := by
    rw [mem_stochasticMatrices_iff]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
    · intro i
      fin_cases i <;> simp [W, Fin.sum_univ_two] <;> norm_num
  have hW_ab : W_ab ∈ StochasticMatrices 2 := by
    rw [mem_stochasticMatrices_iff]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [W_ab] <;> norm_num
    · intro i
      fin_cases i <;> simp [W_ab, Fin.sum_univ_two] <;> norm_num
  have hW_norm : ‖W‖ ≤ 1 :=
    (norm_symm_two_by_two_le (3 / 4) (1 / 4)).trans (by norm_num)
  have hW_dist : ‖W_ab - W‖ ≤ 1 / 512 := by
    have hdiff : W_ab - W =
        Matrix.of ![![-(1 / 1024 : ℝ), (1 / 1024 : ℝ)], ![(1 / 1024 : ℝ), -(1 / 1024 : ℝ)]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [W, W_ab] <;> norm_num
    rw [hdiff]
    exact (norm_symm_two_by_two_le (-(1 / 1024 : ℝ)) (1 / 1024 : ℝ)).trans (by norm_num)
  have hAbs : AbsDiscretization 512 1024 (1 / 512) W W_ab (absInitStates 2 512) :=
    ⟨by norm_num, by norm_num, by norm_num, Set.Subset.rfl, hW_ab, hW_dist⟩
  have hc_adm : c ∈ AdmissibleConfigs 2 :=
    ⟨⟨x0, hx0, rfl⟩, hlam, hW⟩
  have h_norm_contr : ‖(1 - Matrix.diagonal lam) * W‖ ≤ 1 / 4 := by
    have hdiag : (1 - Matrix.diagonal lam : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lam] <;> norm_num
    have hdn : ‖(1 - Matrix.diagonal lam : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 / 4 := by
      rw [hdiag, Matrix.l2_opNorm_diagonal,
        pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      intro i
      simp
    calc ‖(1 - Matrix.diagonal lam) * W‖
        ≤ ‖(1 - Matrix.diagonal lam : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ (1 / 4) * 1 := mul_le_mul hdn hW_norm (norm_nonneg W) (by norm_num)
      _ = 1 / 4 := mul_one _
  have hc_pi1 : c ∈ Pi1 2 := ⟨hc_adm, lt_of_le_of_lt h_norm_contr (by norm_num)⟩
  have htraj_polar : ∀ t : ℕ,
      (0 ≤ fjTrajectory lam W x0 t 0 ∧ fjTrajectory lam W x0 t 0 ≤ 1 / 8) ∧
      (7 / 8 ≤ fjTrajectory lam W x0 t 1 ∧ fjTrajectory lam W x0 t 1 ≤ 1) := by
    intro t
    induction t with
    | zero =>
      simp only [fjTrajectory_zero, x0]
      norm_num
    | succ t ih =>
      rcases ih with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
      have hs0 : fjTrajectory lam W x0 (t + 1) 0 =
          (1 / 4) * ((3 / 4) * fjTrajectory lam W x0 t 0 +
            (1 / 4) * fjTrajectory lam W x0 t 1) := by
        rw [fjTrajectory_succ, fjStep_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lam, W, x0,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (1 - 3 / 4) * (3 / 4 * fjTrajectory lam W x0 t 0 +
            1 / 4 * fjTrajectory lam W x0 t 1) + 3 / 4 * 0 = _
        ring
      have hs1 : fjTrajectory lam W x0 (t + 1) 1 =
          (1 / 4) * ((1 / 4) * fjTrajectory lam W x0 t 0 +
            (3 / 4) * fjTrajectory lam W x0 t 1) + 3 / 4 := by
        rw [fjTrajectory_succ, fjStep_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lam, W, x0,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (1 - 3 / 4) * (1 / 4 * fjTrajectory lam W x0 t 0 +
            3 / 4 * fjTrajectory lam W x0 t 1) + 3 / 4 * 1 = _
        ring
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsqrt_val : Real.sqrt (2 * (1 / 128 : ℝ)) = 1 / 8 := by
    have : (2 * (1 / 128 : ℝ)) = (1 / 8 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hmargin : ThresholdMargin (1 / 2) c.1 c.2 (1 / 128) := by
    rw [thresholdMargin_iff_forall_time]
    refine ⟨by norm_num, fun t ↦ ?_⟩
    have hpath : fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) = fjTrajectory lam W x0 t :=
      fstHalf_fjStatePath_dupVec lam W x0 t
    rw [hpath]
    have hempty : nearThresholdFinset (1 / 2) (fjTrajectory lam W x0 t)
        (Real.sqrt (2 * (1 / 128))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      rw [mem_nearThresholdFinset_iff, hsqrt_val, not_le]
      rcases htraj_polar t with ⟨⟨_, h0u⟩, ⟨h1l, _⟩⟩
      fin_cases i
      · rw [lt_abs]; right; change 1 / 8 < -(fjTrajectory lam W x0 t 0 - 1 / 2); linarith
      · rw [lt_abs]; left; change 1 / 8 < fjTrajectory lam W x0 t 1 - 1 / 2; linarith
    rw [hempty]
    simp
  have hc_pi2 : c ∈ Pi2 (1 / 2) (1 / 128) := ⟨hc_adm, hmargin⟩
  refine ⟨hW_ne, hnonstat, hAbs, ⟨hc_pi1, hc_pi2⟩, ?_⟩
  obtain ⟨xchk_ab, hxchk_ab, hx0_dist⟩ :=
    exists_mem_absInitStates_norm_sub_le (by norm_num : 1 ≤ 512) hc_adm.1
  obtain ⟨lam_ab, hlam_ab, hlam_dist⟩ :=
    exists_mem_absStubbornSet_norm_diagonal_sub_le (by norm_num : 1 ≤ 1024) hlam
  let c_ab : FJConfig 2 := (xchk_ab, (lam_ab, W_ab))
  have hc_ab_cover : c_ab ∈ absCoverSet {c} 512 1024 W_ab :=
    ⟨⟨hxchk_ab, hlam_ab, rfl⟩, ⟨c, rfl, hx0_dist, hlam_dist⟩⟩
  have heps_δ : epsX W 512 1024 (1 / 512) ≤
      (1 - ‖(1 - Matrix.diagonal lam) * W‖) * (1 / 128) := by
    rw [epsX_def]
    nlinarith [hW_norm, h_norm_contr]
  have hc_pi : c ∈ Pi (1 / 2) c_ab.1 c_ab.2 (1 / 128) :=
    ⟨⟨hc_pi1, hc_pi2⟩, hc_adm, 512, 1024, 1 / 512, by norm_num, by norm_num, by norm_num,
      heps_δ, hW_dist, hx0_dist, hlam_dist⟩
  have hab_adm : (c_ab.1, c_ab.2) ∈ AdmissibleConfigs 2 :=
    mem_admissibleConfigs_of_mem_abs hxchk_ab hc_ab_cover.1.2 (by norm_num) hW_ab
  have hmargin_ab : ThresholdMargin (1 / 2) c_ab.1 c_ab.2 (1 / 128) := by
    rw [thresholdMargin_iff_forall_time]
    refine ⟨by norm_num, fun t ↦ ?_⟩
    have hdist_t := norm_fstHalf_fjStatePath_sub_le_of_mem_pi hab_adm hc_pi t
    have hsqrt2_lt : Real.sqrt (2 : ℝ) < 2 := by
      have hsq : Real.sqrt (2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    have hdist_lt : ‖fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) -
        fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t)‖ < 1 / 64 := by
      have : (1 / 128 : ℝ) * Real.sqrt (2 : ℝ) < 1 / 64 := by linarith
      exact lt_of_le_of_lt (by simpa using hdist_t) this
    have hempty : nearThresholdFinset (1 / 2)
        (fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t))
        (Real.sqrt (2 * (1 / 128))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      rw [mem_nearThresholdFinset_iff, hsqrt_val, not_le]
      have hcoord : |fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) i -
          fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) i| < 1 / 64 := by
        have hle := PiLp.norm_apply_le
          (fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) -
            fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t)) i
        rw [Real.norm_eq_abs] at hle
        exact lt_of_le_of_lt hle hdist_lt
      have hpath : fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) = fjTrajectory lam W x0 t :=
        fstHalf_fjStatePath_dupVec lam W x0 t
      rw [hpath, abs_lt] at hcoord
      rcases htraj_polar t with ⟨⟨_, h0u⟩, ⟨h1l, _⟩⟩
      fin_cases i
      · rw [lt_abs]
        right
        change 1 / 8 < -(fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) 0 - 1 / 2)
        have hc0 : fjTrajectory lam W x0 t 0 -
            fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) 0 > -(1 / 64) := hcoord.1
        linarith
      · rw [lt_abs]
        left
        change 1 / 8 < fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) 1 - 1 / 2
        have hc1 : fjTrajectory lam W x0 t 1 -
            fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) 1 < 1 / 64 := hcoord.2
        linarith
    rw [hempty]
    simp
  refine ⟨c_ab, hc_ab_cover, hc_pi, hmargin_ab, ?_, ?_⟩
  · exact approxSimulates_of_mem_pi hxchk_ab hc_ab_cover.1.2 (by norm_num) hW_ab hc_pi
  · exact approxSimulates_abs_to_concrete_of_mem_pi hxchk_ab hc_ab_cover.1.2 (by norm_num) hW_ab
      hmargin_ab hc_pi

end Papers.arxiv_2604_05196
