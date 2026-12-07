module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mar Gonzàlez I Català, Haitz Sáez de Ocáriz
   Borde, Davide Murari, Carola Bibiane-Schönlieb, Pietro Liò, George Montañez,
   "Answer-Distribution Trajectories: A Stochastic-Dynamics View of LLM Reasoning",
   arXiv:2609.09030 (v2), https://arxiv.org/abs/2609.09030. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2609_09030.Trajectories

/-!
# Trajectory-Level Dynamical Reasoning Profiles, Mechanisms, and Variance Decomposition

This module formalizes Section 4 and Appendix B of *Answer-Distribution Trajectories: A
Stochastic-Dynamics View of LLM Reasoning* (`arXiv:2609.09030v2`) over an arbitrary discrete
answer space $\mathcal{A}$:

- **Dynamical reasoning profiles (Section 4.1)**:
  1. *Exploration*: effective support $S_k^{\mathrm{eff}} = \exp(H(p_k))$ in $[1, \infty]$ and mean
     effective support $S_{\mathrm{eff}}$ across checkpoints, with $1 \le S_k^{\mathrm{eff}}$
     and $S_k^{\mathrm{eff}} \le |\mathcal{A}|$ on finite answer spaces.
  2. *Revision*: dominance switch count $N_{\mathrm{switch}}$ and dominance recurrence count
     $N_{\mathrm{return}}$.
  3. *Motion*: consecutive total-variation step size $J_k = \mathrm{TV}(p_k, p_{k+1})$, total
     path length $V = \sum_{k=0}^{K-1} J_k$, participation ratio
     $\mathrm{PR} = (\sum_k J_k)^2 / (K \sum_k J_k^2)$ with $1/K \le \mathrm{PR} \le 1$ for
     $V > 0$, and movement directness $R_{\mathrm{direct}} = \mathrm{TV}(p_0, p_K) / V$ with
     $R_{\mathrm{direct}} \in [0, 1]$ for $V > 0$.
  4. *Commitment*: commitment step $k_{\mathrm{commit}}(\tau)$ and normalized commitment time
     $t_{\mathrm{commit}}(\tau) = k_{\mathrm{commit}}(\tau) / K$ for $\tau \in (0.5, 1]$,
     proving that the committed dominant answer is unique for all
     $j \ge k_{\mathrm{commit}}(\tau)$.
- **Mechanisms of success and failure (Section 4.2)**:
  Mutual exclusivity and exhaustiveness of the four success mechanisms (stable success, rescue,
  detour success, fragile success) and four failure mechanisms (never discovered, escape, failed
  rescue, stochastic miss).
- **Balanced two-way ANOVA variance decomposition (Appendix B)**:
  Exact orthogonal decomposition $\sigma^2_{\mathrm{total}} = \sigma^2_{\mathrm{model}} +
  \sigma^2_{\mathrm{task}} + \sigma^2_{\mathrm{interaction}} + \sigma^2_{\mathrm{within}}$.

## Main declarations

- `effectiveSupport`, `one_le_effectiveSupport`, `effectiveSupport_le_card`,
  `meanEffectiveSupportOn`, `one_le_meanEffectiveSupportOn`, `meanEffectiveSupportOn_le_card`,
  `meanEffectiveSupport`, `one_le_meanEffectiveSupport`,
  `meanEffectiveSupport_le_card`: exploration diagnostics and bounds.
- `switchCount`, `switchCount_le`, `returnCount`, `returnCount_eq_sum_visited`, `returnCount_le`:
  revision diagnostics.
- `tvDistDiscrete`, `stepTvDist`, `totalPathLength`, `totalPathLength_eq_zero_iff`,
  `tvDistDiscrete_endpoint_le_totalPathLength`, `tvDistVec_endpoint_le_totalPathLength`,
  `participationRatio`, `participationRatio_mem_Icc`,
  `movementDirectness`, `movementDirectness_mem_Icc`: motion diagnostics and range bounds.
- `IsCommittedFrom`, `commitStep`, `commitTime`, `commitStep_isSome_iff`,
  `commitTime_eq_none_of_zero`, `commitTime_isSome_iff`, `commitTime_mem_Icc`,
  `dominantSet_eq_singleton_of_committed`, `DynamicalProfile`, `AnswerTrajectory.dynamicalProfile`:
  commitment diagnostics and bundled dynamical profile.
- `SuccessMechanism`, `classifySuccess`, `success_mechanisms_exhaustive`,
  `success_mechanisms_pairwise_disjoint`, `FailureMechanism`, `classifyFailure`,
  `failure_mechanisms_exhaustive`, `failure_mechanisms_pairwise_disjoint`: success and failure
  mechanism classifications.
- `modelVariance`, `taskVariance`, `interactionVariance`, `withinVariance`, `totalVariance`,
  `anova_variance_decomposition`: balanced two-way ANOVA variance decomposition.

## Source correspondence

- `main.tex` Section 4.1 (Exploration, `main.tex:180-192`): `effectiveSupport`,
  `one_le_effectiveSupport`, `effectiveSupport_le_card`, `meanEffectiveSupportOn`,
  `one_le_meanEffectiveSupportOn`, `meanEffectiveSupportOn_le_card`,
  `meanEffectiveSupport`, `one_le_meanEffectiveSupport`, `meanEffectiveSupport_le_card`.
- `main.tex` Section 4.1 (Revision, `main.tex:194-213`): `switchCount`, `switchCount_le`,
  `returnCount`, `returnCount_eq_sum_visited`, `returnCount_le`.
- `main.tex` Section 4.1 (Motion, `main.tex:215-234`): `tvDistDiscrete`, `stepTvDist`,
  `totalPathLength`, `totalPathLength_eq_zero_iff`, `tvDistDiscrete_endpoint_le_totalPathLength`,
  `tvDistVec_endpoint_le_totalPathLength`, `participationRatio`, `participationRatio_mem_Icc`,
  `movementDirectness`, `movementDirectness_mem_Icc`.
- `main.tex` Section 4.1 (Commitment, `main.tex:236-250`): `IsCommittedFrom`, `commitStep`,
  `commitTime`, `commitStep_isSome_iff`, `commitTime_eq_none_of_zero`,
  `commitTime_isSome_iff`, `commitTime_mem_Icc`, `dominantSet_eq_singleton_of_committed`,
  `DynamicalProfile`, `AnswerTrajectory.dynamicalProfile`.
- `main.tex` Section 4.2 (`main.tex:252-276`): `IsStableSuccess`, `IsRescue`,
  `IsDetourSuccess`, `IsFragileSuccess`, `SuccessMechanism`, `classifySuccess`,
  `success_mechanisms_exhaustive`, `success_mechanisms_pairwise_disjoint`, `IsNeverDiscovered`,
  `IsEscape`, `IsFailedRescue`, `IsStochasticMiss`, `FailureMechanism`, `classifyFailure`,
  `failure_mechanisms_exhaustive`, `failure_mechanisms_pairwise_disjoint`.
- `AppendixB_reproduction_figures_and_tables.tex` Appendix B:
  `modelMarginalMean`, `taskMarginalMean`, `grandMean`, `modelVariance`, `taskVariance`,
  `interactionVariance`, `withinVariance`, `totalVariance`, `anova_variance_decomposition`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2609_09030

/-! ### 1. Exploration: effective support $S_k^{\mathrm{eff}}$ and mean effective support -/

section Exploration

variable {𝒜 : Type*}

/-- Effective support $S^{\mathrm{eff}}(p) = \exp(H(p)) \in [0, \infty]$ (base-$e$ perplexity)
of a predictive answer distribution $p : \mathcal{A} \to \mathbb{R}$ on an arbitrary discrete
space $\mathcal{A}$. -/
@[expose]
def effectiveSupport (p : 𝒜 → ℝ) : ℝ≥0∞ :=
  EReal.exp (discreteShannonEntropy p)

/-- Unfolding formula for `effectiveSupport`. -/
lemma effectiveSupport_def (p : 𝒜 → ℝ) :
    effectiveSupport p = EReal.exp (discreteShannonEntropy p) :=
  rfl

/-- On any finite type $\mathcal{A}$, `effectiveSupport p` equals
`ENNReal.ofReal (Real.exp (finiteShannonEntropy p))`. -/
lemma effectiveSupport_fintype [Fintype 𝒜] (p : 𝒜 → ℝ) :
    effectiveSupport p = ENNReal.ofReal (Real.exp (finiteShannonEntropy p)) := by
  rw [effectiveSupport_def, discreteShannonEntropy_fintype, EReal.exp_coe]

/-- For every discrete probability distribution $p$, the effective support satisfies
$1 \le S^{\mathrm{eff}}(p)$. -/
theorem one_le_effectiveSupport {p : 𝒜 → ℝ} (hp : IsDiscreteProbDist p) :
    1 ≤ effectiveSupport p := by
  simpa [effectiveSupport_def, EReal.exp_zero] using
    EReal.exp_monotone (discreteShannonEntropy_nonneg hp)

/-- For every discrete probability distribution $p$ on a finite answer space $\mathcal{A}$, the
effective support is bounded above by the cardinality $|\mathcal{A}|$. -/
theorem effectiveSupport_le_card [Fintype 𝒜] {p : 𝒜 → ℝ} (hp : IsDiscreteProbDist p) :
    effectiveSupport p ≤ (Fintype.card 𝒜 : ℝ≥0∞) := by
  have : Nonempty 𝒜 := hp.nonempty
  have hcard : (0 : ℝ) < (Fintype.card 𝒜 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [effectiveSupport_fintype]
  calc
    ENNReal.ofReal (Real.exp (finiteShannonEntropy p))
      ≤ ENNReal.ofReal (Real.exp (Real.log (Fintype.card 𝒜 : ℝ))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (finiteShannonEntropy_le_log_card hp.to_isProbDist))
    _ = (Fintype.card 𝒜 : ℝ≥0∞) := by
      rw [Real.exp_log hcard, ENNReal.ofReal_natCast]

/-- A Dirac point mass has effective support equal to $1$. -/
@[simp, grind =]
lemma effectiveSupport_pi_single [DecidableEq 𝒜] (a : 𝒜) :
    effectiveSupport (Pi.single a (1 : ℝ)) = 1 := by
  simp [effectiveSupport_def]

/-- Mean effective support $S_{\mathrm{eff}} = \frac{1}{m} \sum_{j=1}^m S_{k_j}^{\mathrm{eff}}$
evaluated over a checkpoint list `checkpoints` (Section 4.1, Appendix A.5). -/
@[expose]
def meanEffectiveSupportOn {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    (checkpoints : List (Fin (K + 1))) : ℝ≥0∞ :=
  (checkpoints.map fun k ↦ effectiveSupport (𝒯.states k)).sum / (checkpoints.length : ℝ≥0∞)

/-- Unfolding formula for `meanEffectiveSupportOn`. -/
lemma meanEffectiveSupportOn_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    (checkpoints : List (Fin (K + 1))) :
    meanEffectiveSupportOn 𝒯 checkpoints =
      (checkpoints.map fun k ↦ effectiveSupport (𝒯.states k)).sum / (checkpoints.length : ℝ≥0∞) :=
  rfl

/-- Across any nonempty checkpoint list, mean effective support is at least $1$. -/
theorem one_le_meanEffectiveSupportOn {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    {checkpoints : List (Fin (K + 1))} (hcp : checkpoints ≠ []) :
    1 ≤ meanEffectiveSupportOn 𝒯 checkpoints := by
  have hne0 : (checkpoints.length : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hcp).ne'
  have hnetop : (checkpoints.length : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum_ge : ∀ l : List (Fin (K + 1)),
      (l.length : ℝ≥0∞) ≤ (l.map fun k ↦ effectiveSupport (𝒯.states k)).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons k ks ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      exact (add_le_add ih (one_le_effectiveSupport (𝒯.isDiscreteProbDist k))).trans_eq
        (add_comm _ _)
  rw [meanEffectiveSupportOn_def, ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop),
    one_mul]
  exact hsum_ge checkpoints

/-- Across any nonempty checkpoint list on a finite answer space, mean effective support is at
most $|\mathcal{A}|$. -/
theorem meanEffectiveSupportOn_le_card [Fintype 𝒜] {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    {checkpoints : List (Fin (K + 1))} (hcp : checkpoints ≠ []) :
    meanEffectiveSupportOn 𝒯 checkpoints ≤ (Fintype.card 𝒜 : ℝ≥0∞) := by
  have hne0 : (checkpoints.length : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hcp).ne'
  have hnetop : (checkpoints.length : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum_le : ∀ l : List (Fin (K + 1)),
      (l.map fun k ↦ effectiveSupport (𝒯.states k)).sum ≤
        (Fintype.card 𝒜 : ℝ≥0∞) * (l.length : ℝ≥0∞) := fun l ↦ by
    induction l with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one]
      exact (add_le_add (effectiveSupport_le_card (𝒯.isDiscreteProbDist k)) ih).trans_eq
        (add_comm _ _)
  rw [meanEffectiveSupportOn_def, ENNReal.div_le_iff hne0 hnetop]
  exact hsum_le checkpoints

/-- Mean effective support across all prefix positions $k \in \{0, \dots, K\}$ of a trajectory. -/
@[expose]
def meanEffectiveSupport {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℝ≥0∞ :=
  (∑ k : Fin (K + 1), effectiveSupport (𝒯.states k)) / ((K + 1 : ℕ) : ℝ≥0∞)

/-- Unfolding formula for `meanEffectiveSupport`. -/
lemma meanEffectiveSupport_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    meanEffectiveSupport 𝒯 =
      (∑ k : Fin (K + 1), effectiveSupport (𝒯.states k)) / ((K + 1 : ℕ) : ℝ≥0∞) :=
  rfl

/-- Across all trajectory steps, mean effective support is at least $1$. -/
theorem one_le_meanEffectiveSupport {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    1 ≤ meanEffectiveSupport 𝒯 := by
  have hne0 : ((K + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  have hnetop : ((K + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [meanEffectiveSupport_def, ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), one_mul]
  calc
    ((K + 1 : ℕ) : ℝ≥0∞) = ∑ _k : Fin (K + 1), (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ k : Fin (K + 1), effectiveSupport (𝒯.states k) :=
      Finset.sum_le_sum fun k _ ↦ one_le_effectiveSupport (𝒯.isDiscreteProbDist k)

/-- Across all trajectory steps on a finite answer space, mean effective support is at most
$|\mathcal{A}|$. -/
theorem meanEffectiveSupport_le_card [Fintype 𝒜] {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    meanEffectiveSupport 𝒯 ≤ (Fintype.card 𝒜 : ℝ≥0∞) := by
  have hne0 : ((K + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  have hnetop : ((K + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [meanEffectiveSupport_def, ENNReal.div_le_iff hne0 hnetop]
  calc
    ∑ k : Fin (K + 1), effectiveSupport (𝒯.states k)
      ≤ ∑ _k : Fin (K + 1), (Fintype.card 𝒜 : ℝ≥0∞) :=
        Finset.sum_le_sum fun k _ ↦ effectiveSupport_le_card (𝒯.isDiscreteProbDist k)
    _ = (Fintype.card 𝒜 : ℝ≥0∞) * ((K + 1 : ℕ) : ℝ≥0∞) := by simp [mul_comm]

end Exploration

/-! ### 2. Revision: dominance switches $N_{\mathrm{switch}}$ and returns $N_{\mathrm{return}}$ -/

section Revision

variable {𝒜 : Type*}

/-- Number of dominance switches
$N_{\mathrm{switch}} = \sum_{k=0}^{K-1} \mathbf{1}[D_{k+1} \neq D_k]$ along an
answer-distribution trajectory of horizon $K$. -/
@[expose]
def switchCount {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℕ :=
  let p : Fin K → Prop := fun k ↦
    dominantSet (𝒯.states k.succ) ≠ dominantSet (𝒯.states k.castSucc)
  have := Classical.decPred p
  ((Finset.univ : Finset (Fin K)).filter p).card

/-- Unfolding formula for `switchCount`. -/
lemma switchCount_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    switchCount 𝒯 =
      let p : Fin K → Prop := fun k ↦
        dominantSet (𝒯.states k.succ) ≠ dominantSet (𝒯.states k.castSucc)
      have := Classical.decPred p
      ((Finset.univ : Finset (Fin K)).filter p).card :=
  rfl

/-- The number of dominance switches is bounded above by the horizon $K$. -/
theorem switchCount_le {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    switchCount 𝒯 ≤ K := by
  let p : Fin K → Prop := fun k ↦
    dominantSet (𝒯.states k.succ) ≠ dominantSet (𝒯.states k.castSucc)
  have := Classical.decPred p
  simpa [switchCount_def, p] using Finset.card_filter_le (Finset.univ : Finset (Fin K)) p

/-- Recurrence / return count
$N_{\mathrm{return}} = \sum_{a \in \mathcal{A}} \#\{k \in \{1, \dots, K\} : a \in D_k,\;
a \notin D_{k-1},\; \exists j < k,\, a \in D_j\}$. Because each `dominantSet (𝒯.states k)` is
finite, the sum has finite support on any discrete answer space $\mathcal{A}$. -/
@[expose]
def returnCount {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℕ :=
  ∑' a : 𝒜,
    let p : Fin K → Prop := fun k ↦
      a ∈ dominantSet (𝒯.states k.succ) ∧
      a ∉ dominantSet (𝒯.states k.castSucc) ∧
      ∃ j : Fin (K + 1), j < k.succ ∧ a ∈ dominantSet (𝒯.states j)
    have := Classical.decPred p
    ((Finset.univ : Finset (Fin K)).filter p).card

/-- Unfolding formula for `returnCount`. -/
lemma returnCount_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    returnCount 𝒯 =
      ∑' a : 𝒜,
        let p : Fin K → Prop := fun k ↦
          a ∈ dominantSet (𝒯.states k.succ) ∧
          a ∉ dominantSet (𝒯.states k.castSucc) ∧
          ∃ j : Fin (K + 1), j < k.succ ∧ a ∈ dominantSet (𝒯.states j)
        have := Classical.decPred p
        ((Finset.univ : Finset (Fin K)).filter p).card :=
  rfl

/-- On an arbitrary discrete answer space $\mathcal{A}$, `returnCount 𝒯` reduces to a finite sum
over the finite set of answers that are dominant at some step of `𝒯`. -/
theorem returnCount_eq_sum_visited [DecidableEq 𝒜] {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    let visited : Finset 𝒜 :=
      Finset.univ.biUnion fun k : Fin (K + 1) ↦
        (𝒯.isDiscreteProbDist k).dominantSet_finite.toFinset
    returnCount 𝒯 =
      ∑ a ∈ visited,
        let p : Fin K → Prop := fun k ↦
          a ∈ dominantSet (𝒯.states k.succ) ∧
          a ∉ dominantSet (𝒯.states k.castSucc) ∧
          ∃ j : Fin (K + 1), j < k.succ ∧ a ∈ dominantSet (𝒯.states j)
        have := Classical.decPred p
        ((Finset.univ : Finset (Fin K)).filter p).card := by
  dsimp only
  rw [returnCount_def, tsum_eq_sum]
  intro a ha
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
  intro k hk
  apply ha
  exact Finset.mem_biUnion.mpr
    ⟨k.succ, Finset.mem_univ _,
      ((𝒯.isDiscreteProbDist k.succ).dominantSet_finite).mem_toFinset.mpr hk.1⟩

/-- On a finite answer space $\mathcal{A}$, the recurrence count is bounded above by
$|\mathcal{A}| \cdot K$. -/
theorem returnCount_le [Fintype 𝒜] {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    returnCount 𝒯 ≤ Fintype.card 𝒜 * K := by
  rw [returnCount_def, tsum_fintype]
  calc
    ∑ a : 𝒜,
        (let p : Fin K → Prop := fun k ↦
          a ∈ dominantSet (𝒯.states k.succ) ∧
          a ∉ dominantSet (𝒯.states k.castSucc) ∧
          ∃ j : Fin (K + 1), j < k.succ ∧ a ∈ dominantSet (𝒯.states j)
         have := Classical.decPred p
         ((Finset.univ : Finset (Fin K)).filter p).card)
      ≤ ∑ _a : 𝒜, K :=
        Finset.sum_le_sum fun a _ ↦ by
          let p : Fin K → Prop := fun k ↦
            a ∈ dominantSet (𝒯.states k.succ) ∧
            a ∉ dominantSet (𝒯.states k.castSucc) ∧
            ∃ j : Fin (K + 1), j < k.succ ∧ a ∈ dominantSet (𝒯.states j)
          have := Classical.decPred p
          simpa [p] using Finset.card_filter_le (Finset.univ : Finset (Fin K)) p
    _ = Fintype.card 𝒜 * K := by simp

end Revision

/-! ### 3. Motion: step total variation, path length, participation ratio, and directness -/

section Motion

variable {𝒜 : Type*}

/-- Total variation distance $\mathrm{TV}(p, q) = \frac{1}{2} \sum_{a \in \mathcal{A}}
|p(a) - q(a)|$ between two functions $p, q : \mathcal{A} \to \mathbb{R}$ on an arbitrary discrete
space $\mathcal{A}$. -/
@[expose]
def tvDistDiscrete (p q : 𝒜 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' a : 𝒜, |p a - q a|

/-- Unfolding formula for `tvDistDiscrete`. -/
lemma tvDistDiscrete_def (p q : 𝒜 → ℝ) :
    tvDistDiscrete p q = (1 / 2 : ℝ) * ∑' a : 𝒜, |p a - q a| :=
  rfl

/-- For any finite answer space $\mathcal{A}$, `tvDistDiscrete` agrees with
`ProbabilityTheory.tvDistVec`. -/
lemma tvDistDiscrete_eq_tvDistVec [Fintype 𝒜] (p q : 𝒜 → ℝ) :
    tvDistDiscrete p q = tvDistVec p q := by
  rw [tvDistDiscrete_def, tvDistVec_apply, tsum_fintype]

/-- Pointwise absolute differences between two discrete probability distributions are summable. -/
lemma summable_abs_sub_of_isDiscreteProbDist {p q : 𝒜 → ℝ}
    (hp : IsDiscreteProbDist p) (hq : IsDiscreteProbDist q) :
    Summable (fun a : 𝒜 ↦ |p a - q a|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun a ↦ by
      calc |p a - q a| ≤ |p a| + |q a| := abs_sub _ _
        _ = p a + q a := by rw [abs_of_nonneg (hp.nonneg a), abs_of_nonneg (hq.nonneg a)])
    (hp.summable.add hq.summable)

/-- `tvDistDiscrete` is always nonnegative. -/
lemma tvDistDiscrete_nonneg (p q : 𝒜 → ℝ) : 0 ≤ tvDistDiscrete p q :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ abs_nonneg _)

/-- `tvDistDiscrete p p = 0`. -/
@[simp, grind =]
lemma tvDistDiscrete_self (p : 𝒜 → ℝ) : tvDistDiscrete p p = 0 := by
  simp [tvDistDiscrete_def]

/-- `tvDistDiscrete` is symmetric. -/
lemma tvDistDiscrete_comm (p q : 𝒜 → ℝ) : tvDistDiscrete p q = tvDistDiscrete q p := by
  simp only [tvDistDiscrete_def, abs_sub_comm]

/-- Between discrete probability distributions, `tvDistDiscrete p q = 0` iff `p = q`. -/
lemma tvDistDiscrete_eq_zero_iff {p q : 𝒜 → ℝ}
    (hp : IsDiscreteProbDist p) (hq : IsDiscreteProbDist q) :
    tvDistDiscrete p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsum : ∑' a : 𝒜, |p a - q a| = 0 := by
    rw [tvDistDiscrete_def] at h
    linarith
  have hzero : ∀ a : 𝒜, |p a - q a| = 0 := fun a ↦
    le_antisymm (((summable_abs_sub_of_isDiscreteProbDist hp hq).le_tsum a
      fun _ _ ↦ abs_nonneg _).trans_eq hsum) (abs_nonneg _)
  ext a
  exact sub_eq_zero.mp (abs_eq_zero.mp (hzero a))

/-- Triangle inequality for `tvDistDiscrete` on discrete probability distributions. -/
lemma tvDistDiscrete_triangle {p r q : 𝒜 → ℝ}
    (hp : IsDiscreteProbDist p) (hr : IsDiscreteProbDist r) (hq : IsDiscreteProbDist q) :
    tvDistDiscrete p q ≤ tvDistDiscrete p r + tvDistDiscrete r q := by
  have hs1 := summable_abs_sub_of_isDiscreteProbDist hp hr
  have hs2 := summable_abs_sub_of_isDiscreteProbDist hr hq
  have hs3 := summable_abs_sub_of_isDiscreteProbDist hp hq
  simp only [tvDistDiscrete_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← hs1.tsum_add hs2]
  exact Summable.tsum_le_tsum (fun a ↦ abs_sub_le (p a) (r a) (q a)) hs3 (hs1.add hs2)

/-- `tvDistDiscrete` between two discrete probability distributions is at most `1`. -/
lemma tvDistDiscrete_le_one {p q : 𝒜 → ℝ}
    (hp : IsDiscreteProbDist p) (hq : IsDiscreteProbDist q) :
    tvDistDiscrete p q ≤ 1 := by
  have hs := summable_abs_sub_of_isDiscreteProbDist hp hq
  have hle : ∑' a : 𝒜, |p a - q a| ≤ 2 := by
    calc
      ∑' a : 𝒜, |p a - q a| ≤ ∑' a : 𝒜, (p a + q a) :=
        Summable.tsum_le_tsum (fun a ↦ by
          calc |p a - q a| ≤ |p a| + |q a| := abs_sub _ _
            _ = p a + q a := by rw [abs_of_nonneg (hp.nonneg a), abs_of_nonneg (hq.nonneg a)])
          hs (hp.summable.add hq.summable)
      _ = (∑' a : 𝒜, p a) + ∑' a : 𝒜, q a := hp.summable.tsum_add hq.summable
      _ = 2 := by rw [hp.tsum_eq_one, hq.tsum_eq_one]; norm_num
  rw [tvDistDiscrete_def]
  linarith

/-- Consecutive distributional change $J_k = \mathrm{TV}(p_k, p_{k+1})$ at step
$k \in \{0, \dots, K-1\}$. -/
@[expose]
def stepTvDist {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin K) : ℝ :=
  tvDistDiscrete (𝒯.states k.castSucc) (𝒯.states k.succ)

/-- Unfolding formula for `stepTvDist`. -/
lemma stepTvDist_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin K) :
    stepTvDist 𝒯 k = tvDistDiscrete (𝒯.states k.castSucc) (𝒯.states k.succ) :=
  rfl

/-- Each step total-variation jump is nonnegative. -/
lemma stepTvDist_nonneg {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin K) :
    0 ≤ stepTvDist 𝒯 k :=
  tvDistDiscrete_nonneg _ _

/-- Each step total-variation jump between probability distributions is at most $1$. -/
lemma stepTvDist_le_one {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin K) :
    stepTvDist 𝒯 k ≤ 1 :=
  tvDistDiscrete_le_one (𝒯.isDiscreteProbDist k.castSucc) (𝒯.isDiscreteProbDist k.succ)

/-- Total path length $V = \sum_{k=0}^{K-1} J_k$ measuring cumulative distributional movement. -/
@[expose]
def totalPathLength {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℝ :=
  ∑ k : Fin K, stepTvDist 𝒯 k

/-- Unfolding formula for `totalPathLength`. -/
lemma totalPathLength_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    totalPathLength 𝒯 = ∑ k : Fin K, stepTvDist 𝒯 k :=
  rfl

/-- Total path length is always nonnegative. -/
lemma totalPathLength_nonneg {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    0 ≤ totalPathLength 𝒯 :=
  Finset.sum_nonneg fun k _ ↦ stepTvDist_nonneg 𝒯 k

/-- Total path length vanishes if and only if the trajectory is constant across all steps. -/
theorem totalPathLength_eq_zero_iff {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    totalPathLength 𝒯 = 0 ↔ ∀ k : Fin (K + 1), 𝒯.states k = 𝒯.states 0 := by
  rw [totalPathLength_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ stepTvDist_nonneg 𝒯 k]
  refine ⟨fun hzero k ↦ ?_, fun hconst k _ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := k
    induction m with
    | zero => rfl
    | succ m ih =>
      have hk : (⟨m, by omega⟩ : Fin K).succ = ⟨m + 1, hm⟩ := rfl
      have hcast : (⟨m, by omega⟩ : Fin K).castSucc = ⟨m, by omega⟩ := rfl
      have hstep := (tvDistDiscrete_eq_zero_iff
        (𝒯.isDiscreteProbDist _) (𝒯.isDiscreteProbDist _)).mp
        (hzero ⟨m, by omega⟩ (Finset.mem_univ _))
      rw [← hk, ← hstep, hcast]
      exact ih (by omega)
  · simp [stepTvDist, hconst k.succ, hconst k.castSucc]

/-- Triangle inequality along the trajectory: endpoint total-variation displacement is at most
the cumulative path length $V$. -/
theorem tvDistDiscrete_endpoint_le_totalPathLength {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    tvDistDiscrete (𝒯.states 0) (𝒯.states (Fin.last K)) ≤ totalPathLength 𝒯 := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ K),
      tvDistDiscrete (𝒯.states 0) (𝒯.states ⟨m, Nat.lt_succ_of_le hm⟩) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.val < m), stepTvDist 𝒯 k := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have htri := tvDistDiscrete_triangle
        (𝒯.isDiscreteProbDist 0)
        (𝒯.isDiscreteProbDist ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)
        (𝒯.isDiscreteProbDist ⟨m + 1, Nat.lt_succ_of_le hm⟩)
      have hsplit : Finset.univ.filter (fun k : Fin K ↦ k.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun k : Fin K ↦ k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hm⟩ : Fin K) ∉
          Finset.univ.filter (fun k : Fin K ↦ k.val < m) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hstep : stepTvDist 𝒯 ⟨m, hm⟩ =
          tvDistDiscrete (𝒯.states ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)
            (𝒯.states ⟨m + 1, Nat.lt_succ_of_le hm⟩) := rfl
      linarith [ih (Nat.le_of_succ_le hm)]
  have hfull : Finset.univ.filter (fun k : Fin K ↦ k.val < K) = Finset.univ := by
    ext k
    simp
  have h := hprefix K le_rfl
  rw [hfull] at h
  exact h

/-- On a finite answer space $\mathcal{A}$, endpoint `tvDistVec` displacement is at most
`totalPathLength 𝒯`. -/
theorem tvDistVec_endpoint_le_totalPathLength [Fintype 𝒜] {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    tvDistVec (𝒯.states 0) (𝒯.states (Fin.last K)) ≤ totalPathLength 𝒯 := by
  rw [← tvDistDiscrete_eq_tvDistVec]
  exact tvDistDiscrete_endpoint_le_totalPathLength 𝒯

/-- Participation ratio $\mathrm{PR} = \frac{(\sum_k J_k)^2}{K \sum_k J_k^2}$ measuring temporal
concentration of distributional movement. -/
@[expose]
def participationRatio {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℝ :=
  (totalPathLength 𝒯) ^ 2 / ((K : ℝ) * ∑ k : Fin K, (stepTvDist 𝒯 k) ^ 2)

/-- Unfolding formula for `participationRatio`. -/
lemma participationRatio_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    participationRatio 𝒯 =
      (totalPathLength 𝒯) ^ 2 / ((K : ℝ) * ∑ k : Fin K, (stepTvDist 𝒯 k) ^ 2) :=
  rfl

/-- For any non-constant trajectory ($V > 0$) with $K > 0$, $\mathrm{PR} \in [1/K, 1]$. -/
theorem participationRatio_mem_Icc {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    (hK : 0 < K) (hV : 0 < totalPathLength 𝒯) :
    participationRatio 𝒯 ∈ Set.Icc ((K : ℝ)⁻¹) 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsumsq_le : ∑ k : Fin K, (stepTvDist 𝒯 k) ^ 2 ≤ (totalPathLength 𝒯) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ stepTvDist_nonneg 𝒯 k
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin K)) (fun _ : Fin K ↦ (1 : ℝ)) (stepTvDist 𝒯)
  have hsq_le : (totalPathLength 𝒯) ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, (stepTvDist 𝒯 k) ^ 2 := by
    simpa [totalPathLength_def] using hcs
  have hden_pos : 0 < (K : ℝ) * ∑ k : Fin K, (stepTvDist 𝒯 k) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hV) hsq_le
  refine ⟨?_, ?_⟩
  · rw [participationRatio_def, inv_eq_one_div, div_le_div_iff₀ hKpos hden_pos, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hsumsq_le hKpos.le
  · rw [participationRatio_def, div_le_one hden_pos]
    exact hsq_le

/-- Movement directness $R_{\mathrm{direct}} = \frac{\mathrm{TV}(p_0, p_K)}{V}$ comparing
start-to-end displacement against total path length. -/
@[expose]
def movementDirectness {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : ℝ :=
  tvDistDiscrete (𝒯.states 0) (𝒯.states (Fin.last K)) / totalPathLength 𝒯

/-- Unfolding formula for `movementDirectness`. -/
lemma movementDirectness_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    movementDirectness 𝒯 =
      tvDistDiscrete (𝒯.states 0) (𝒯.states (Fin.last K)) / totalPathLength 𝒯 :=
  rfl

/-- **Range property (Section 4.1)**: For any trajectory with positive total
path length $V > 0$, movement directness satisfies $R_{\mathrm{direct}} \in [0, 1]$. -/
theorem movementDirectness_mem_Icc {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    (hV : 0 < totalPathLength 𝒯) :
    movementDirectness 𝒯 ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (tvDistDiscrete_nonneg _ _) hV.le, ?_⟩
  rw [movementDirectness_def, div_le_one hV]
  exact tvDistDiscrete_endpoint_le_totalPathLength 𝒯

end Motion

/-! ### 4. Commitment: $k_{\mathrm{commit}}(\tau)$, $t_{\mathrm{commit}}(\tau)$, and profile -/

section Commitment

variable {𝒜 : Type*}

/-- Predicate holding when some answer $a \in \mathcal{A}$ maintains predictive probability at
least $\tau$ for every step $j \ge k$ through the end of the trajectory. -/
@[expose]
def IsCommittedFrom {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) (k : Fin (K + 1)) : Prop :=
  ∃ a : 𝒜, ∀ j : Fin (K + 1), k ≤ j → τ ≤ 𝒯.states j a

/-- Unfolding formula for `IsCommittedFrom`. -/
lemma isCommittedFrom_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) (k : Fin (K + 1)) :
    IsCommittedFrom 𝒯 τ k = (∃ a : 𝒜, ∀ j : Fin (K + 1), k ≤ j → τ ≤ 𝒯.states j a) :=
  rfl

/-- Characterization of `IsCommittedFrom`. -/
lemma isCommittedFrom_iff {K : ℕ} {𝒯 : AnswerTrajectory 𝒜 K} {τ : ℝ} {k : Fin (K + 1)} :
    IsCommittedFrom 𝒯 τ k ↔ ∃ a : 𝒜, ∀ j : Fin (K + 1), k ≤ j → τ ≤ 𝒯.states j a :=
  Iff.rfl

/-- Commitment step $k_{\mathrm{commit}}(\tau) = \min \{k : \exists a \in \mathcal{A},\;
\forall j \ge k,\, p_j(a) \ge \tau\}$, returning `none` if no hypothesis remains above $\tau$
through the end of the trajectory (Section 4.1). -/
@[expose]
def commitStep {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) : Option (Fin (K + 1)) := by
  classical
  let S := (Finset.univ : Finset (Fin (K + 1))).filter (IsCommittedFrom 𝒯 τ)
  exact if hS : S.Nonempty then some (S.min' hS) else none

/-- Unfolding formula for `commitStep`. -/
lemma commitStep_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) :
    commitStep 𝒯 τ =
      by classical exact
        let S := (Finset.univ : Finset (Fin (K + 1))).filter (IsCommittedFrom 𝒯 τ)
        if hS : S.Nonempty then some (S.min' hS) else none :=
  rfl

/-- Normalized commitment time $t_{\mathrm{commit}}(\tau) = k_{\mathrm{commit}}(\tau) / K$,
returning `none` when commitment is undefined or when $K = 0$. -/
@[expose]
def commitTime {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) : Option ℝ :=
  if K = 0 then none else (commitStep 𝒯 τ).map fun k : Fin (K + 1) ↦ (k.val : ℝ) / (K : ℝ)

/-- Unfolding formula for `commitTime`. -/
lemma commitTime_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) :
    commitTime 𝒯 τ =
      if K = 0 then none else (commitStep 𝒯 τ).map fun k : Fin (K + 1) ↦ (k.val : ℝ) / (K : ℝ) :=
  rfl

/-- Commitment is defined (`isSome`) if and only if some hypothesis remains above $\tau$ from some
step $k$ onward. -/
theorem commitStep_isSome_iff {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) :
    (commitStep 𝒯 τ).isSome ↔ ∃ k : Fin (K + 1), IsCommittedFrom 𝒯 τ k := by
  classical
  simp only [commitStep_def]
  split_ifs with hS
  · obtain ⟨k, hk⟩ := hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨fun _ ↦ ⟨k, hk⟩, fun _ ↦ by simp⟩
  · refine ⟨by simp, fun ⟨k, hk⟩ ↦ False.elim (hS ⟨k, ?_⟩)⟩
    simp [hk]

/-- Normalized commitment time is `none` for zero-horizon trajectories ($K = 0$). -/
@[simp, grind =]
lemma commitTime_eq_none_of_zero (𝒯 : AnswerTrajectory 𝒜 0) (τ : ℝ) :
    commitTime 𝒯 τ = none := by
  simp [commitTime_def]

/-- Normalized commitment time is defined (`isSome`) if and only if $K > 0$ and commitment occurs
at some step $k$. -/
theorem commitTime_isSome_iff {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) :
    (commitTime 𝒯 τ).isSome ↔ 0 < K ∧ ∃ k : Fin (K + 1), IsCommittedFrom 𝒯 τ k := by
  by_cases hK : K = 0
  · subst hK
    simp
  · have hpos : 0 < K := Nat.pos_of_ne_zero hK
    simp only [commitTime_def, hK, ↓reduceIte, Option.isSome_map, hpos, true_and,
      commitStep_isSome_iff]

/-- Whenever `commitTime 𝒯 τ = some t`, we have $t \in [0, 1]$. -/
theorem commitTime_mem_Icc {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) {t : ℝ}
    (ht : commitTime 𝒯 τ = some t) :
    t ∈ Set.Icc 0 1 := by
  by_cases hK : K = 0
  · simp [commitTime_def, hK] at ht
  · have hpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    simp only [commitTime_def, hK, ↓reduceIte] at ht
    cases hcs : commitStep 𝒯 τ with
    | none => simp [hcs] at ht
    | some k =>
      simp only [hcs, Option.map_some, Option.some.injEq] at ht
      subst ht
      refine ⟨div_nonneg (Nat.cast_nonneg k.val) hpos.le, ?_⟩
      rw [div_le_one hpos]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)

/-- Characterization of `commitStep 𝒯 τ = some k` as the minimal commitment step. -/
theorem commitStep_eq_some_iff {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) (k : Fin (K + 1)) :
    commitStep 𝒯 τ = some k ↔
      IsCommittedFrom 𝒯 τ k ∧ ∀ k' : Fin (K + 1), IsCommittedFrom 𝒯 τ k' → k ≤ k' := by
  classical
  simp only [commitStep_def]
  split_ifs with hS
  · simp only [Option.some.injEq]
    refine ⟨fun heq ↦ ?_, fun ⟨hk, hmin⟩ ↦ ?_⟩
    · subst heq
      have hmem := Finset.min'_mem _ hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨hmem, fun k' hk' ↦ Finset.min'_le _ k' ?_⟩
      simp [hk']
    · refine le_antisymm (Finset.min'_le _ k (by simp [hk])) ?_
      have hmem := Finset.min'_mem _ hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmin _ hmem
  · refine ⟨by simp, fun ⟨hk, _⟩ ↦ False.elim (hS ⟨k, ?_⟩)⟩
    simp [hk]

/-- **Uniqueness of committed dominance**: For any threshold $\tau > 1/2$, if
`IsCommittedFrom 𝒯 τ k`, then there is a unique answer $a^\star \in \mathcal{A}$ that is the sole
dominant answer at every step $j \ge k$. -/
theorem dominantSet_eq_singleton_of_committed {K : ℕ}
    (𝒯 : AnswerTrajectory 𝒜 K) {τ : ℝ} (hτ : (1 / 2 : ℝ) < τ) {k : Fin (K + 1)}
    (hcomm : IsCommittedFrom 𝒯 τ k) :
    ∃ a : 𝒜, ∀ j : Fin (K + 1), k ≤ j → dominantSet (𝒯.states j) = {a} := by
  classical
  obtain ⟨a, ha⟩ := hcomm
  refine ⟨a, fun j hj ↦ dominantSet_eq_singleton fun b hba ↦ ?_⟩
  have hp := 𝒯.isDiscreteProbDist j
  have hsum_le : 𝒯.states j a + 𝒯.states j b ≤ 1 := by
    calc
      𝒯.states j a + 𝒯.states j b
        = ∑ x ∈ ({a, b} : Finset 𝒜), 𝒯.states j x := (Finset.sum_pair hba.symm).symm
      _ ≤ 1 := sum_le_hasSum ({a, b} : Finset 𝒜) (fun x _ ↦ hp.nonneg x) hp.hasSum
  linarith [ha j hj]

private def exampleDiagnosticsTraj : AnswerTrajectory (Fin 2) 2 where
  states k :=
    if k = 0 then binaryPrior (0.1 : ℝ)
    else if k = 1 then binaryPrior (0.4 : ℝ)
    else binaryPrior (0.9 : ℝ)
  isDiscreteProbDist k := by
    fin_cases k <;>
      exact isDiscreteProbDist_of_isProbDist (isProbDist_binaryPrior (by norm_num) (by norm_num))

/-- Non-vacuity and nonzero evaluation witness for motion and commitment diagnostics:
there exists a trajectory with positive path length, nonzero movement directness, threshold
commitment at $\tau = 3/4 > 1/2$, and nonzero normalized commitment time. -/
theorem exists_nontrivial_motion_and_commitment :
    ∃ (𝒯 : AnswerTrajectory (Fin 2) 2) (τ : ℝ) (k : Fin 3),
      (1 / 2 : ℝ) < τ ∧
      IsCommittedFrom 𝒯 τ k ∧
      0 < totalPathLength 𝒯 ∧
      movementDirectness 𝒯 ≠ 0 ∧
      ∃ t : ℝ, commitTime 𝒯 τ = some t ∧ t ≠ 0 := by
  refine ⟨exampleDiagnosticsTraj, (3 / 4 : ℝ), 2, by norm_num, ?_, ?_, ?_, (1 : ℝ), ?_,
    one_ne_zero⟩
  · refine ⟨0, fun j hj ↦ ?_⟩
    have hj2 : j = 2 := by fin_cases j <;> simp_all
    subst hj2
    simp [exampleDiagnosticsTraj]
    norm_num
  · simp only [totalPathLength_def, Fin.sum_univ_two, stepTvDist_def, tvDistDiscrete_eq_tvDistVec,
      tvDistVec_apply, exampleDiagnosticsTraj, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_one, Fin.succ_one_eq_two]
    norm_num
  · simp only [movementDirectness_def, totalPathLength_def, Fin.sum_univ_two, stepTvDist_def,
      tvDistDiscrete_eq_tvDistVec, tvDistVec_apply, exampleDiagnosticsTraj, Fin.isValue, Fin.last,
      Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two]
    norm_num
  · have hcs : commitStep exampleDiagnosticsTraj (3 / 4 : ℝ) = some 2 := by
      rw [commitStep_eq_some_iff]
      refine ⟨⟨0, fun j hj ↦ ?_⟩, fun k' hk' ↦ ?_⟩
      · have hj2 : j = 2 := by fin_cases j <;> simp_all
        subst hj2
        simp [exampleDiagnosticsTraj]
        norm_num
      · by_contra hlt
        push Not at hlt
        obtain ⟨a, ha⟩ := hk'
        have hk1 : k' ≤ 1 := by fin_cases k' <;> simp_all
        have h1 := ha 1 hk1
        fin_cases a <;> simp [exampleDiagnosticsTraj] at h1 <;> norm_num at h1
    simp [commitTime_def, hcs]

/-- Bundled dynamical reasoning profile along the four dimensions of exploration, revision,
motion, and commitment at threshold $\tau$ (Section 4.1). -/
structure DynamicalProfile where
  /-- Mean effective support $S_{\mathrm{eff}}$ (exploration). -/
  meanEffectiveSupport : ℝ≥0∞
  /-- Number of dominance switches $N_{\mathrm{switch}}$ (revision). -/
  switchCount : ℕ
  /-- Number of dominance returns $N_{\mathrm{return}}$ (revision). -/
  returnCount : ℕ
  /-- Total path length $V$ (motion). -/
  totalPathLength : ℝ
  /-- Participation ratio $\mathrm{PR}$ (motion). -/
  participationRatio : ℝ
  /-- Movement directness $R_{\mathrm{direct}}$ (motion). -/
  movementDirectness : ℝ
  /-- Normalized commitment time $t_{\mathrm{commit}}(\tau)$ (commitment). -/
  commitTime : Option ℝ

/-- Construct the full `DynamicalProfile` of an answer-distribution trajectory at threshold
$\tau$. -/
@[expose]
def AnswerTrajectory.dynamicalProfile {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) :
    DynamicalProfile where
  meanEffectiveSupport := meanEffectiveSupport 𝒯
  switchCount := switchCount 𝒯
  returnCount := returnCount 𝒯
  totalPathLength := totalPathLength 𝒯
  participationRatio := participationRatio 𝒯
  movementDirectness := movementDirectness 𝒯
  commitTime := commitTime 𝒯 τ

/-- Unfolding formula for `AnswerTrajectory.dynamicalProfile`. -/
lemma AnswerTrajectory.dynamicalProfile_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (τ : ℝ) :
    𝒯.dynamicalProfile τ =
      { meanEffectiveSupport := meanEffectiveSupport 𝒯
        switchCount := switchCount 𝒯
        returnCount := returnCount 𝒯
        totalPathLength := totalPathLength 𝒯
        participationRatio := participationRatio 𝒯
        movementDirectness := movementDirectness 𝒯
        commitTime := commitTime 𝒯 τ } :=
  rfl

end Commitment

/-! ### 5. Mechanisms of success and failure (Section 4.2) -/

section Mechanisms

variable {𝒜 : Type*}

/-- Gold answer $a^\star$ is dominant at step $k$ (`aStar ∈ dominantSet (𝒯.states k)`). -/
@[expose]
def IsGoldDominantAt {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) (k : Fin (K + 1)) : Prop :=
  aStar ∈ dominantSet (𝒯.states k)

/-- Unfolding formula for `IsGoldDominantAt`. -/
lemma isGoldDominantAt_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) (k : Fin (K + 1)) :
    IsGoldDominantAt 𝒯 aStar k = (aStar ∈ dominantSet (𝒯.states k)) :=
  rfl

/-- **Stable success**: the gold answer remains dominant throughout the observed trajectory. -/
@[expose]
def IsStableSuccess {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ∀ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k

/-- Unfolding formula for `IsStableSuccess`. -/
lemma isStableSuccess_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsStableSuccess 𝒯 aStar = (∀ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k) :=
  rfl

/-- **Rescue**: the gold answer is not initially dominant ($a^\star \notin D_0$), but is dominant
at the end of the trajectory ($a^\star \in D_K$). -/
@[expose]
def IsRescue {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ¬ IsGoldDominantAt 𝒯 aStar 0 ∧ IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- Unfolding formula for `IsRescue`. -/
lemma isRescue_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsRescue 𝒯 aStar = (¬ IsGoldDominantAt 𝒯 aStar 0 ∧ IsGoldDominantAt 𝒯 aStar (Fin.last K)) :=
  rfl

/-- **Detour success**: the gold answer is dominant initially and at the end of the trajectory,
but temporarily loses dominance at some intermediate step. -/
@[expose]
def IsDetourSuccess {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  IsGoldDominantAt 𝒯 aStar 0 ∧ IsGoldDominantAt 𝒯 aStar (Fin.last K) ∧
    ∃ k : Fin (K + 1), ¬ IsGoldDominantAt 𝒯 aStar k

/-- Unfolding formula for `IsDetourSuccess`. -/
lemma isDetourSuccess_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsDetourSuccess 𝒯 aStar =
      (IsGoldDominantAt 𝒯 aStar 0 ∧ IsGoldDominantAt 𝒯 aStar (Fin.last K) ∧
        ∃ k : Fin (K + 1), ¬ IsGoldDominantAt 𝒯 aStar k) :=
  rfl

/-- **Fragile success**: the realized answer is correct even though the gold answer is not
dominant at the end of the trajectory ($a^\star \notin D_K$). -/
@[expose]
def IsFragileSuccess {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- Unfolding formula for `IsFragileSuccess`. -/
lemma isFragileSuccess_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsFragileSuccess 𝒯 aStar = (¬ IsGoldDominantAt 𝒯 aStar (Fin.last K)) :=
  rfl

/-- Enumeration of the four success mechanisms (Section 4.2). -/
inductive SuccessMechanism
  | stableSuccess
  | rescue
  | detourSuccess
  | fragileSuccess
  deriving DecidableEq, Repr

/-- Classify a correct trajectory into its unique `SuccessMechanism`. -/
@[expose]
def classifySuccess {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : SuccessMechanism := by
  classical
  exact if ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K) then .fragileSuccess
    else if ¬ IsGoldDominantAt 𝒯 aStar 0 then .rescue
    else if ∀ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k then .stableSuccess
    else .detourSuccess

/-- Unfolding formula for `classifySuccess`. -/
lemma classifySuccess_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    classifySuccess 𝒯 aStar =
      by classical exact
        if ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K) then .fragileSuccess
        else if ¬ IsGoldDominantAt 𝒯 aStar 0 then .rescue
        else if ∀ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k then .stableSuccess
        else .detourSuccess :=
  rfl

/-- The four success mechanisms are exhaustive for every trajectory and gold answer. -/
theorem success_mechanisms_exhaustive {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsStableSuccess 𝒯 aStar ∨ IsRescue 𝒯 aStar ∨
      IsDetourSuccess 𝒯 aStar ∨ IsFragileSuccess 𝒯 aStar := by
  by_cases hlast : IsGoldDominantAt 𝒯 aStar (Fin.last K)
  · by_cases hzero : IsGoldDominantAt 𝒯 aStar 0
    · by_cases hall : ∀ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k
      · exact Or.inl hall
      · push Not at hall
        exact Or.inr (Or.inr (Or.inl ⟨hzero, hlast, hall⟩))
    · exact Or.inr (Or.inl ⟨hzero, hlast⟩)
  · exact Or.inr (Or.inr (Or.inr hlast))

/-- The four success mechanisms are pairwise mutually exclusive. -/
theorem success_mechanisms_pairwise_disjoint {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    (¬ (IsStableSuccess 𝒯 aStar ∧ IsRescue 𝒯 aStar)) ∧
    (¬ (IsStableSuccess 𝒯 aStar ∧ IsDetourSuccess 𝒯 aStar)) ∧
    (¬ (IsStableSuccess 𝒯 aStar ∧ IsFragileSuccess 𝒯 aStar)) ∧
    (¬ (IsRescue 𝒯 aStar ∧ IsDetourSuccess 𝒯 aStar)) ∧
    (¬ (IsRescue 𝒯 aStar ∧ IsFragileSuccess 𝒯 aStar)) ∧
    (¬ (IsDetourSuccess 𝒯 aStar ∧ IsFragileSuccess 𝒯 aStar)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, _⟩; exact h2 (h1 0)
  · rintro ⟨h1, _, _, k, hk⟩; exact hk (h1 k)
  · rintro ⟨h1, h2⟩; exact h2 (h1 (Fin.last K))
  · rintro ⟨⟨h1, _⟩, h2, _, _⟩; exact h1 h2
  · rintro ⟨⟨_, h1⟩, h2⟩; exact h2 h1
  · rintro ⟨⟨_, h1, _⟩, h2⟩; exact h2 h1

/-- **Never discovered**: the gold answer is never dominant throughout the observed trajectory. -/
@[expose]
def IsNeverDiscovered {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ∀ k : Fin (K + 1), ¬ IsGoldDominantAt 𝒯 aStar k

/-- Unfolding formula for `IsNeverDiscovered`. -/
lemma isNeverDiscovered_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsNeverDiscovered 𝒯 aStar = (∀ k : Fin (K + 1), ¬ IsGoldDominantAt 𝒯 aStar k) :=
  rfl

/-- **Escape**: the gold answer is initially dominant ($a^\star \in D_0$) but is not dominant at
the end of the trajectory ($a^\star \notin D_K$). -/
@[expose]
def IsEscape {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  IsGoldDominantAt 𝒯 aStar 0 ∧ ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- Unfolding formula for `IsEscape`. -/
lemma isEscape_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsEscape 𝒯 aStar = (IsGoldDominantAt 𝒯 aStar 0 ∧ ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K)) :=
  rfl

/-- **Failed rescue**: the gold answer is not initially dominant, becomes dominant at some point
during the trajectory, but is not dominant at the end. -/
@[expose]
def IsFailedRescue {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  ¬ IsGoldDominantAt 𝒯 aStar 0 ∧
    (∃ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k) ∧
    ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- Unfolding formula for `IsFailedRescue`. -/
lemma isFailedRescue_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsFailedRescue 𝒯 aStar =
      (¬ IsGoldDominantAt 𝒯 aStar 0 ∧
        (∃ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k) ∧
        ¬ IsGoldDominantAt 𝒯 aStar (Fin.last K)) :=
  rfl

/-- **Stochastic miss**: the realized answer is incorrect even though the gold answer is dominant
at the end of the trajectory ($a^\star \in D_K$). -/
@[expose]
def IsStochasticMiss {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : Prop :=
  IsGoldDominantAt 𝒯 aStar (Fin.last K)

/-- Unfolding formula for `IsStochasticMiss`. -/
lemma isStochasticMiss_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsStochasticMiss 𝒯 aStar = IsGoldDominantAt 𝒯 aStar (Fin.last K) :=
  rfl

/-- Enumeration of the four failure mechanisms (Section 4.2). -/
inductive FailureMechanism
  | neverDiscovered
  | escape
  | failedRescue
  | stochasticMiss
  deriving DecidableEq, Repr

/-- Classify an incorrect trajectory into its unique `FailureMechanism`. -/
@[expose]
def classifyFailure {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) : FailureMechanism := by
  classical
  exact if IsGoldDominantAt 𝒯 aStar (Fin.last K) then .stochasticMiss
    else if IsGoldDominantAt 𝒯 aStar 0 then .escape
    else if ∃ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k then .failedRescue
    else .neverDiscovered

/-- Unfolding formula for `classifyFailure`. -/
lemma classifyFailure_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    classifyFailure 𝒯 aStar =
      by classical exact
        if IsGoldDominantAt 𝒯 aStar (Fin.last K) then .stochasticMiss
        else if IsGoldDominantAt 𝒯 aStar 0 then .escape
        else if ∃ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k then .failedRescue
        else .neverDiscovered :=
  rfl

/-- The four failure mechanisms are exhaustive for every trajectory and gold answer. -/
theorem failure_mechanisms_exhaustive {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    IsNeverDiscovered 𝒯 aStar ∨ IsEscape 𝒯 aStar ∨
      IsFailedRescue 𝒯 aStar ∨ IsStochasticMiss 𝒯 aStar := by
  by_cases hlast : IsGoldDominantAt 𝒯 aStar (Fin.last K)
  · exact Or.inr (Or.inr (Or.inr hlast))
  · by_cases hzero : IsGoldDominantAt 𝒯 aStar 0
    · exact Or.inr (Or.inl ⟨hzero, hlast⟩)
    · by_cases hex : ∃ k : Fin (K + 1), IsGoldDominantAt 𝒯 aStar k
      · exact Or.inr (Or.inr (Or.inl ⟨hzero, hex, hlast⟩))
      · push Not at hex
        exact Or.inl hex

/-- The four failure mechanisms are pairwise mutually exclusive. -/
theorem failure_mechanisms_pairwise_disjoint {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (aStar : 𝒜) :
    (¬ (IsNeverDiscovered 𝒯 aStar ∧ IsEscape 𝒯 aStar)) ∧
    (¬ (IsNeverDiscovered 𝒯 aStar ∧ IsFailedRescue 𝒯 aStar)) ∧
    (¬ (IsNeverDiscovered 𝒯 aStar ∧ IsStochasticMiss 𝒯 aStar)) ∧
    (¬ (IsEscape 𝒯 aStar ∧ IsFailedRescue 𝒯 aStar)) ∧
    (¬ (IsEscape 𝒯 aStar ∧ IsStochasticMiss 𝒯 aStar)) ∧
    (¬ (IsFailedRescue 𝒯 aStar ∧ IsStochasticMiss 𝒯 aStar)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, _⟩; exact h1 0 h2
  · rintro ⟨h1, _, ⟨k, hk⟩, _⟩; exact h1 k hk
  · rintro ⟨h1, h2⟩; exact h1 (Fin.last K) h2
  · rintro ⟨⟨h1, _⟩, h2, _, _⟩; exact h2 h1
  · rintro ⟨⟨_, h1⟩, h2⟩; exact h1 h2
  · rintro ⟨⟨_, _, h1⟩, h2⟩; exact h1 h2

end Mechanisms

/-! ### 6. Balanced two-way ANOVA variance decomposition -/

section VarianceDecomposition

variable {M T : Type*} [Fintype M] [Fintype T]

/-- Model marginal mean $\mu_{m\cdot} = \frac{1}{|T|} \sum_t \mu_{mt}$. -/
@[expose]
def modelMarginalMean (μ : M → T → ℝ) (m : M) : ℝ :=
  (∑ t : T, μ m t) / (Fintype.card T : ℝ)

omit [Fintype M] in
/-- Unfolding formula for `modelMarginalMean`. -/
lemma modelMarginalMean_def (μ : M → T → ℝ) (m : M) :
    modelMarginalMean μ m = (∑ t : T, μ m t) / (Fintype.card T : ℝ) :=
  rfl

/-- Task marginal mean $\mu_{\cdot t} = \frac{1}{|M|} \sum_m \mu_{mt}$. -/
@[expose]
def taskMarginalMean (μ : M → T → ℝ) (t : T) : ℝ :=
  (∑ m : M, μ m t) / (Fintype.card M : ℝ)

omit [Fintype T] in
/-- Unfolding formula for `taskMarginalMean`. -/
lemma taskMarginalMean_def (μ : M → T → ℝ) (t : T) :
    taskMarginalMean μ t = (∑ m : M, μ m t) / (Fintype.card M : ℝ) :=
  rfl

/-- Grand mean $\mu = \frac{1}{|M||T|} \sum_{m, t} \mu_{mt}$ across all model-task cells. -/
@[expose]
def grandMean (μ : M → T → ℝ) : ℝ :=
  (∑ m : M, ∑ t : T, μ m t) / ((Fintype.card M : ℝ) * (Fintype.card T : ℝ))

/-- Unfolding formula for `grandMean`. -/
lemma grandMean_def (μ : M → T → ℝ) :
    grandMean μ = (∑ m : M, ∑ t : T, μ m t) / ((Fintype.card M : ℝ) * (Fintype.card T : ℝ)) :=
  rfl

/-- Model variance component
$\sigma^2_{\mathrm{model}} = \frac{1}{|M|} \sum_m (\mu_{m\cdot} - \mu)^2$. -/
@[expose]
def modelVariance (μ : M → T → ℝ) : ℝ :=
  (∑ m : M, (modelMarginalMean μ m - grandMean μ) ^ 2) / (Fintype.card M : ℝ)

/-- Unfolding formula for `modelVariance`. -/
lemma modelVariance_def (μ : M → T → ℝ) :
    modelVariance μ = (∑ m : M, (modelMarginalMean μ m - grandMean μ) ^ 2) / (Fintype.card M : ℝ) :=
  rfl

/-- Task variance component
$\sigma^2_{\mathrm{task}} = \frac{1}{|T|} \sum_t (\mu_{\cdot t} - \mu)^2$. -/
@[expose]
def taskVariance (μ : M → T → ℝ) : ℝ :=
  (∑ t : T, (taskMarginalMean μ t - grandMean μ) ^ 2) / (Fintype.card T : ℝ)

/-- Unfolding formula for `taskVariance`. -/
lemma taskVariance_def (μ : M → T → ℝ) :
    taskVariance μ = (∑ t : T, (taskMarginalMean μ t - grandMean μ) ^ 2) / (Fintype.card T : ℝ) :=
  rfl

/-- Model-task interaction variance component
$\sigma^2_{\mathrm{interaction}} = \frac{1}{|M||T|} \sum_{m, t}
(\mu_{mt} - \mu_{m\cdot} - \mu_{\cdot t} + \mu)^2$. -/
@[expose]
def interactionVariance (μ : M → T → ℝ) : ℝ :=
  (∑ m : M, ∑ t : T,
    (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) ^ 2) /
    ((Fintype.card M : ℝ) * (Fintype.card T : ℝ))

/-- Unfolding formula for `interactionVariance`. -/
lemma interactionVariance_def (μ : M → T → ℝ) :
    interactionVariance μ =
      (∑ m : M, ∑ t : T,
        (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) ^ 2) /
        ((Fintype.card M : ℝ) * (Fintype.card T : ℝ)) :=
  rfl

/-- Within-condition variance component
$\sigma^2_{\mathrm{within}} = \frac{1}{|M||T|} \sum_{m, t} v_{mt}$. -/
@[expose]
def withinVariance (v : M → T → ℝ) : ℝ :=
  (∑ m : M, ∑ t : T, v m t) / ((Fintype.card M : ℝ) * (Fintype.card T : ℝ))

/-- Unfolding formula for `withinVariance`. -/
lemma withinVariance_def (v : M → T → ℝ) :
    withinVariance v = (∑ m : M, ∑ t : T, v m t) / ((Fintype.card M : ℝ) * (Fintype.card T : ℝ)) :=
  rfl

/-- Total variance across equally weighted model-task cells:
$\sigma^2_{\mathrm{total}} = \frac{1}{|M||T|} \sum_{m, t} ((\mu_{mt} - \mu)^2 + v_{mt})$. -/
@[expose]
def totalVariance (μ v : M → T → ℝ) : ℝ :=
  (∑ m : M, ∑ t : T, ((μ m t - grandMean μ) ^ 2 + v m t)) /
    ((Fintype.card M : ℝ) * (Fintype.card T : ℝ))

/-- Unfolding formula for `totalVariance`. -/
lemma totalVariance_def (μ v : M → T → ℝ) :
    totalVariance μ v =
      (∑ m : M, ∑ t : T, ((μ m t - grandMean μ) ^ 2 + v m t)) /
        ((Fintype.card M : ℝ) * (Fintype.card T : ℝ)) :=
  rfl

/-- **Balanced two-way ANOVA identity (Appendix B)**:
For any nonempty finite sets of models $M$ and tasks $T$, total variance decomposes orthogonally as
$\sigma^2_{\mathrm{total}} = \sigma^2_{\mathrm{model}} + \sigma^2_{\mathrm{task}} +
\sigma^2_{\mathrm{interaction}} + \sigma^2_{\mathrm{within}}$. -/
theorem anova_variance_decomposition [Nonempty M] [Nonempty T] (μ v : M → T → ℝ) :
    totalVariance μ v =
      modelVariance μ + taskVariance μ + interactionVariance μ + withinVariance v := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hMT : (Fintype.card M : ℝ) * (Fintype.card T : ℝ) ≠ 0 := mul_ne_zero hM hT
  have hsum_m : ∀ m : M, ∑ t : T, (μ m t - modelMarginalMean μ m) = 0 := fun m ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      modelMarginalMean]
    field_simp [hT]
    ring
  have hsum_t : ∀ t : T, ∑ m : M, (μ m t - taskMarginalMean μ t) = 0 := fun t ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      taskMarginalMean]
    field_simp [hM]
    ring
  have hsum_m_grand : ∑ m : M, (modelMarginalMean μ m - grandMean μ) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      modelMarginalMean, grandMean, ← Finset.sum_div]
    field_simp [hM, hT]
    ring
  have hsum_t_grand : ∑ t : T, (taskMarginalMean μ t - grandMean μ) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      taskMarginalMean, grandMean, ← Finset.sum_div]
    rw [Finset.sum_comm]
    field_simp [hM, hT]
    ring
  have hbetween :
      (∑ m : M, ∑ t : T, (μ m t - grandMean μ) ^ 2) =
        (Fintype.card T : ℝ) * ∑ m : M, (modelMarginalMean μ m - grandMean μ) ^ 2 +
        (Fintype.card M : ℝ) * ∑ t : T, (taskMarginalMean μ t - grandMean μ) ^ 2 +
        ∑ m : M, ∑ t : T,
          (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) ^ 2 := by
    have hexp : ∀ m : M, ∀ t : T,
        (μ m t - grandMean μ) ^ 2 =
          (modelMarginalMean μ m - grandMean μ) ^ 2 +
          (taskMarginalMean μ t - grandMean μ) ^ 2 +
          (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) ^ 2 +
          2 * (modelMarginalMean μ m - grandMean μ) * (taskMarginalMean μ t - grandMean μ) +
          2 * (modelMarginalMean μ m - grandMean μ) *
            (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) +
          2 * (taskMarginalMean μ t - grandMean μ) *
            (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) := fun m t ↦ by
      ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hc1 :
        ∑ m : M, ∑ t : T,
          2 * (modelMarginalMean μ m - grandMean μ) * (taskMarginalMean μ t - grandMean μ) = 0 := by
      simp_rw [← Finset.mul_sum, hsum_t_grand, mul_zero, Finset.sum_const_zero]
    have hc2 :
        ∑ m : M, ∑ t : T,
          2 * (modelMarginalMean μ m - grandMean μ) *
            (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [← Finset.mul_sum]
      have hinner :
          ∑ t : T, (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) =
            (∑ t : T, (μ m t - modelMarginalMean μ m)) -
              ∑ t : T, (taskMarginalMean μ t - grandMean μ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hinner, hsum_m m, hsum_t_grand, sub_zero, mul_zero]
    have hc3 :
        ∑ m : M, ∑ t : T,
          2 * (taskMarginalMean μ t - grandMean μ) *
            (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [← Finset.mul_sum]
      have hinner :
          ∑ m : M, (μ m t - modelMarginalMean μ m - taskMarginalMean μ t + grandMean μ) =
            (∑ m : M, (μ m t - taskMarginalMean μ t)) -
              ∑ m : M, (modelMarginalMean μ m - grandMean μ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hinner, hsum_t t, hsum_m_grand, sub_zero, mul_zero]
    have hs1 :
        ∑ _m : M, ∑ t : T, (taskMarginalMean μ t - grandMean μ) ^ 2 =
          (Fintype.card M : ℝ) * ∑ t : T, (taskMarginalMean μ t - grandMean μ) ^ 2 := by
      simp
    have hs2 :
        ∑ m : M, ∑ _t : T, (modelMarginalMean μ m - grandMean μ) ^ 2 =
          (Fintype.card T : ℝ) * ∑ m : M, (modelMarginalMean μ m - grandMean μ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hc1, hc2, hc3, hs1, hs2]
    ring
  simp only [totalVariance, modelVariance, taskVariance, interactionVariance, withinVariance,
    Finset.sum_add_distrib, hbetween]
  field_simp [hM, hT, hMT]

/-- Nonzero evaluation witness for the balanced two-way ANOVA variance components on a concrete
$2 \times 2$ design. -/
theorem exists_nonzero_anova_variance :
    ∃ (μ v : Fin 2 → Fin 2 → ℝ),
      0 < modelVariance μ ∧ 0 < taskVariance μ ∧ 0 < interactionVariance μ ∧
        0 < withinVariance v ∧ 0 < totalVariance μ v := by
  refine ⟨fun m t ↦ if m = 1 ∧ t = 1 then (4 : ℝ) else 0, fun _ _ ↦ 1, ?_⟩
  simp only [modelVariance, taskVariance, interactionVariance, withinVariance, totalVariance,
    modelMarginalMean, taskMarginalMean, grandMean, Fintype.card_fin, Fin.sum_univ_two]
  norm_num

end VarianceDecomposition

end Papers.arxiv_2609_09030
