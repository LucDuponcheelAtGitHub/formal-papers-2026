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

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Answer-Distribution Trajectories and Strict Refinement over Endpoint and Entropy Summaries

This module formalizes Section 3 and Appendix A.4 of *Answer-Distribution Trajectories: A
Stochastic-Dynamics View of LLM Reasoning* (`arXiv:2609.09030v2`):

- Autoregressive reasoning models, prefix-conditioned predictive distributions over discrete
  answer labels (Definitions 1–2), and the induced answer-distribution trajectory
  $\mathcal{T}(q, c) = (p_0, p_1, \ldots, p_K)$ (Definition 3).
- Empirical Monte-Carlo prefix-conditioned answer distributions (Appendix A.4).
- Endpoint prediction $E(\mathcal{T}) = \arg\max_{a \in \mathcal{A}} p_K(a)$ (both the canonical
  set-valued maximizer `dominantSet` and any tie-breaking selector) and entropy trajectory
  $\mathcal{H}(\mathcal{T}) = (H(p_0), \ldots, H(p_K))$ over an arbitrary discrete answer space
  $\mathcal{A}$.
- Deterministic projection (Proposition 1), non-identifiability of both endpoint prediction and
  entropy trajectories (Proposition 2, with the binary answer witnesses of Appendix D and arbitrary
  discrete spaces with $|\mathcal{A}| \ge 2$), and strict representation refinement (Corollary 1).

## Main declarations

- `AutoregressiveReasoningModel`, `prefixPredictiveDist`, `isDiscreteProbDist_prefixPredictiveDist`,
  `isProbDist_prefixPredictiveDist`, `prefixPredictiveDist_eq_tsum`,
  `continuationDist_empty_eq_reasoningTraceProb`, `answerSeqDist_eq_answerSeqProb`,
  `prefixPredictivePMF_tower`, `prefixPredictivePMF_eq_tsum_firstToken`,
  `prefixPredictiveDist_eq_tsum_firstToken`, `exists_nontrivial_autoregressiveReasoningModel`:
  prefix-conditioned predictive distribution, autoregressive factorization and tower consistency,
  and non-vacuity witness.
- `IsDiscreteProbDist`, `AnswerTrajectory`, `inducedTrajectory`, `empiricalAnswerDist`,
  `isDiscreteProbDist_empiricalAnswerDist`, `isProbDist_empiricalAnswerDist`:
  discrete probability distributions, answer-distribution trajectories, and Monte-Carlo empirical
  estimators.
- `dominantSet`, `endpointDominantSet`, `IsValidEndpointSelector`, `discreteShannonEntropy`,
  `entropyTrajectory`: endpoint prediction and Shannon-entropy trajectory maps.
- `endpointDominantSet_deterministic`, `endpointPrediction_deterministic`,
  `entropyTrajectory_deterministic`: deterministic projection (Proposition 1).
- `endpointDominantSet_not_injective`, `endpointPrediction_not_injective`,
  `entropyTrajectory_not_injective_fin_two`, `entropyTrajectory_not_injective`:
  non-identifiability (Proposition 2).
- `trajectory_strictly_finer_than_endpoint`, `trajectory_strictly_finer_than_entropy`:
  strict refinement (Corollary 1).

## Source correspondence

- `main.tex` Definition 1 (`main.tex:51-73`): `AutoregressiveReasoningModel`,
  `AutoregressiveReasoningModel.reasoningTraceProb`,
  `AutoregressiveReasoningModel.answerSeqProb`,
  `AutoregressiveReasoningModel.continuationDist_empty_eq_reasoningTraceProb`,
  `AutoregressiveReasoningModel.answerSeqDist_eq_answerSeqProb`.
- `main.tex` Definition 2 (`main.tex:77-102`): `prefixPredictiveDist`,
  `isDiscreteProbDist_prefixPredictiveDist`, `isProbDist_prefixPredictiveDist`,
  `prefixPredictiveDist_eq_tsum`, `prefixPredictivePMF_tower`,
  `prefixPredictivePMF_eq_tsum_firstToken`, `prefixPredictiveDist_eq_tsum_firstToken`.
- `main.tex` Definition 3 (`main.tex:106-114`, Section 3.1): `AnswerTrajectory`,
  `inducedTrajectory`.
- `main.tex` Proposition 1 (`main.tex:140-143`): `endpointDominantSet_deterministic`,
  `endpointPrediction_deterministic`, `entropyTrajectory_deterministic`.
- `main.tex` Proposition 2 (`main.tex:147-159`) and `AppendixD_proofs.tex`:
  `endpointDominantSet_not_injective`, `endpointPrediction_not_injective`,
  `entropyTrajectory_not_injective_fin_two`, `entropyTrajectory_not_injective`.
- `main.tex` Corollary 1 (`main.tex:162-165`): `trajectory_strictly_finer_than_endpoint`,
  `trajectory_strictly_finer_than_entropy`.
- `AppendixA_experimental_setup.tex` Appendix A.4 (`AppendixA_experimental_setup.tex:53-87`):
  `empiricalAnswerDist`, `isDiscreteProbDist_empiricalAnswerDist`, `isProbDist_empiricalAnswerDist`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2609_09030

/-! ### 1. Autoregressive reasoning models and prefix-conditioned predictive distributions -/

/-- A generative reasoning model over query type `Q`, token vocabulary `V`, and discrete answer
space `𝒜`, equipped with token-level conditional probabilities, continuation distributions
conditioned on reasoning prefixes, conditional answer sequence distributions, a deterministic
answer parser `parse`, and autoregressive factorization and prefix-conditioning tower consistency
axioms (Definitions 1–2). -/
structure AutoregressiveReasoningModel (Q V 𝒜 : Type*) where
  /-- Next-token probability $p_\theta(c_k \mid q, c_{1:k-1})$ in the reasoning trace. -/
  reasoningTokenProb : Q → List V → V → ℝ
  /-- Next-token probability $p_\theta(a_t \mid q, c_{1:K}, a_{1:t-1})$ in the answer sequence. -/
  answerTokenProb : Q → List V → List V → V → ℝ
  /-- Conditional distribution $p_\theta(C_{>k} \mid q, c_{1:k})$ over future reasoning
  continuations after prefix $c_{1:k}$. -/
  continuationDist : Q → List V → PMF (List V)
  /-- Conditional distribution $p_\theta(A_{1:T} \mid q, c_{1:K})$ over answer token sequences
  given query $q$ and complete reasoning trace $c_{1:K}$. -/
  answerSeqDist : Q → List V → PMF (List V)
  /-- Deterministic parser mapping generated answer token sequences $A_{1:T}$ to discrete answer
  labels $Y \in \mathcal{A}$ (including any designated null category). -/
  parse : List V → 𝒜
  /-- Nonnegativity of next-token reasoning probabilities. -/
  reasoningTokenProb_nonneg : ∀ q u v, 0 ≤ reasoningTokenProb q u v
  /-- Nonnegativity of next-token answer probabilities. -/
  answerTokenProb_nonneg : ∀ q c u v, 0 ≤ answerTokenProb q c u v
  /-- Autoregressive factorization of continuation sequence probabilities over the support of
  `continuationDist` (Definition 1). -/
  continuationDist_factorizes :
    ∀ q u w, w ∈ (continuationDist q u).support →
      (continuationDist q u w).toReal =
        ∏ k : Fin w.length, reasoningTokenProb q (u ++ w.take k) w[k]
  /-- Autoregressive factorization of answer sequence probabilities over the support of
  `answerSeqDist` (Definition 1). -/
  answerSeqDist_factorizes :
    ∀ q c a, a ∈ (answerSeqDist q c).support →
      (answerSeqDist q c a).toReal =
        ∏ t : Fin a.length, answerTokenProb q c (a.take t) a[t]
  /-- Prefix-conditioning tower consistency for continuation distributions: whenever a continuation
  prefix $v$ has positive probability after prefix $u$, conditioning on $v$ yields the
  continuation distribution at `u ++ v`. -/
  continuationDist_tower :
    ∀ q u v w, (∑' w' : List V, continuationDist q u (v ++ w')) ≠ 0 →
      continuationDist q u (v ++ w) =
        (∑' w' : List V, continuationDist q u (v ++ w')) * continuationDist q (u ++ v) w

namespace AutoregressiveReasoningModel

variable {Q V 𝒜 : Type*} (M : AutoregressiveReasoningModel Q V 𝒜)

/-- Autoregressive product formula $\prod_{k=0}^{K-1} p_\theta(c_{k+1} \mid q, c_{1:k})$ for a
reasoning token sequence $c = [c_1, \dots, c_K]$. -/
@[expose]
def reasoningTraceProb (q : Q) (c : List V) : ℝ :=
  ∏ k : Fin c.length, M.reasoningTokenProb q (c.take k) c[k]

/-- Unfolding formula for `reasoningTraceProb`. -/
lemma reasoningTraceProb_def (q : Q) (c : List V) :
    M.reasoningTraceProb q c = ∏ k : Fin c.length, M.reasoningTokenProb q (c.take k) c[k] :=
  rfl

/-- Autoregressive product formula $\prod_{t=0}^{T-1} p_\theta(a_{t+1} \mid q, c, a_{1:t})$ for an
answer token sequence $a = [a_1, \dots, a_T]$ conditioned on reasoning trace $c$. -/
@[expose]
def answerSeqProb (q : Q) (c a : List V) : ℝ :=
  ∏ t : Fin a.length, M.answerTokenProb q c (a.take t) a[t]

/-- Unfolding formula for `answerSeqProb`. -/
lemma answerSeqProb_def (q : Q) (c a : List V) :
    M.answerSeqProb q c a = ∏ t : Fin a.length, M.answerTokenProb q c (a.take t) a[t] :=
  rfl

/-- The full-trace distribution `M.continuationDist q []` agrees with `M.reasoningTraceProb q` on
its support (Definition 1). -/
theorem continuationDist_empty_eq_reasoningTraceProb {q : Q} {c : List V}
    (hc : c ∈ (M.continuationDist q []).support) :
    (M.continuationDist q [] c).toReal = M.reasoningTraceProb q c := by
  simpa [reasoningTraceProb] using M.continuationDist_factorizes q [] c hc

/-- The conditional answer sequence distribution `M.answerSeqDist q c` agrees with
`M.answerSeqProb q c` on its support (Definition 1). -/
theorem answerSeqDist_eq_answerSeqProb {q : Q} {c a : List V}
    (ha : a ∈ (M.answerSeqDist q c).support) :
    (M.answerSeqDist q c a).toReal = M.answerSeqProb q c a :=
  M.answerSeqDist_factorizes q c a ha

/-- Prefix-conditioned predictive probability mass function $p_\theta(Y = \cdot \mid q, u)$ over
discrete answer labels obtained by marginalizing over future reasoning continuations $w$ and
pushing forward through the deterministic parser `M.parse`. -/
@[expose]
def prefixPredictivePMF (q : Q) (u : List V) : PMF 𝒜 :=
  (M.continuationDist q u).bind fun w ↦ (M.answerSeqDist q (u ++ w)).map M.parse

/-- Unfolding formula for `prefixPredictivePMF`. -/
lemma prefixPredictivePMF_def (q : Q) (u : List V) :
    M.prefixPredictivePMF q u =
      (M.continuationDist q u).bind fun w ↦ (M.answerSeqDist q (u ++ w)).map M.parse :=
  rfl

/-- Real-valued prefix-conditioned predictive distribution $p_u(a) = p_\theta(Y = a \mid q, u)$
on an arbitrary discrete answer space $\mathcal{A}$. -/
@[expose]
def prefixPredictiveDist (q : Q) (u : List V) (a : 𝒜) : ℝ :=
  (M.prefixPredictivePMF q u).toProbDist a

/-- Unfolding formula for `prefixPredictiveDist`. -/
lemma prefixPredictiveDist_def (q : Q) (u : List V) (a : 𝒜) :
    M.prefixPredictiveDist q u a = (M.prefixPredictivePMF q u).toProbDist a :=
  rfl

/-- For every query $q$ and reasoning prefix $u$, `M.prefixPredictiveDist q u` is a valid
probability distribution on any finite $\mathcal{A}$. -/
theorem isProbDist_prefixPredictiveDist [Fintype 𝒜] (q : Q) (u : List V) :
    IsProbDist (M.prefixPredictiveDist q u) :=
  (M.prefixPredictivePMF q u).isProbDist_toProbDist

/-- Marginalization expansion of the prefix-conditioned predictive distribution over all future
reasoning continuations $w = c_{>k}$ (Definition 2). -/
theorem prefixPredictiveDist_eq_tsum (q : Q) (u : List V) (a : 𝒜) :
    M.prefixPredictiveDist q u a =
      ∑' w : List V, (M.continuationDist q u w).toReal *
        ((M.answerSeqDist q (u ++ w)).map M.parse a).toReal := by
  have hne : ∀ w : List V,
      M.continuationDist q u w * (M.answerSeqDist q (u ++ w)).map M.parse a ≠ ⊤ := fun w ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [prefixPredictiveDist, PMF.toProbDist_apply, prefixPredictivePMF, PMF.bind_apply,
    ENNReal.tsum_toReal_eq hne]
  exact tsum_congr fun w ↦ ENNReal.toReal_mul

/-- Tower consistency for `prefixPredictivePMF`: restricting future continuations after prefix $u$
to those starting with $v$ recovers the prefix probability of $v$ times `prefixPredictivePMF` at
`u ++ v`. -/
theorem prefixPredictivePMF_tower (q : Q) (u v : List V) (a : 𝒜)
    (hv : (∑' w' : List V, M.continuationDist q u (v ++ w')) ≠ 0) :
    (∑' w : List V, M.continuationDist q u (v ++ w) *
        (M.answerSeqDist q (u ++ (v ++ w))).map M.parse a) =
      (∑' w' : List V, M.continuationDist q u (v ++ w')) *
        M.prefixPredictivePMF q (u ++ v) a := by
  have h1 : ∀ w : List V,
      M.continuationDist q u (v ++ w) * (M.answerSeqDist q (u ++ (v ++ w))).map M.parse a =
        (∑' w' : List V, M.continuationDist q u (v ++ w')) *
          (M.continuationDist q (u ++ v) w *
            (M.answerSeqDist q (u ++ v ++ w)).map M.parse a) := fun w ↦ by
    rw [M.continuationDist_tower q u v w hv, mul_assoc, List.append_assoc]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, prefixPredictivePMF, PMF.bind_apply]

/-- One-step tower expansion (martingale property) of `prefixPredictivePMF` when the continuation
distribution assigns zero mass to the empty continuation. -/
theorem prefixPredictivePMF_eq_tsum_firstToken (q : Q) (u : List V) (a : 𝒜)
    (h0 : M.continuationDist q u [] = 0) :
    M.prefixPredictivePMF q u a =
      ∑' v : V, (∑' w' : List V, M.continuationDist q u (v :: w')) *
        M.prefixPredictivePMF q (u ++ [v]) a := by
  let e : Unit ⊕ (V × List V) ≃ List V :=
    { toFun := Sum.elim (fun _ ↦ []) fun p ↦ p.1 :: p.2
      invFun := fun
        | [] => Sum.inl ()
        | v :: w => Sum.inr (v, w)
      left_inv := fun
        | Sum.inl () => rfl
        | Sum.inr (_, _) => rfl
      right_inv := fun
        | [] => rfl
        | _ :: _ => rfl }
  rw [prefixPredictivePMF, PMF.bind_apply, ← e.tsum_eq,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  have hu : (∑' i : Unit, M.continuationDist q u (e (Sum.inl i)) *
      (M.answerSeqDist q (u ++ e (Sum.inl i))).map M.parse a) = 0 := by
    simp [e, h0]
  rw [hu, zero_add, tsum_prod']
  dsimp only [e]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : (∑' w' : List V, M.continuationDist q u ([v] ++ w')) = 0
  · have hzero : ∀ w' : List V, M.continuationDist q u (v :: w') = 0 := fun w' ↦ by
      have hle : M.continuationDist q u (v :: w') ≤
          ∑' r : List V, M.continuationDist q u ([v] ++ r) :=
        le_tsum (fun r ↦ M.continuationDist q u ([v] ++ r)) w'
      rw [hv] at hle
      exact le_antisymm hle zero_le
    simp [hzero]
  · simpa using M.prefixPredictivePMF_tower q u [v] a hv

/-- Real-valued one-step tower expansion of `prefixPredictiveDist` when the continuation
distribution assigns zero mass to the empty continuation. -/
theorem prefixPredictiveDist_eq_tsum_firstToken (q : Q) (u : List V) (a : 𝒜)
    (h0 : M.continuationDist q u [] = 0) :
    M.prefixPredictiveDist q u a =
      ∑' v : V, (∑' w' : List V, M.continuationDist q u (v :: w')).toReal *
        M.prefixPredictiveDist q (u ++ [v]) a := by
  have hne : ∀ v : V,
      (∑' w' : List V, M.continuationDist q u (v :: w')) *
        M.prefixPredictivePMF q (u ++ [v]) a ≠ ⊤ := fun v ↦ by
    have hsum_le : ∑' w' : List V, M.continuationDist q u (v :: w') ≤
        ∑' w : List V, M.continuationDist q u w :=
      Summable.tsum_le_tsum_of_inj (fun w' ↦ v :: w') (fun _ _ h ↦ (List.cons.inj h).2)
        (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl) CompleteLattice.summable CompleteLattice.summable
    have hlt : (∑' w' : List V, M.continuationDist q u (v :: w')) < ⊤ :=
      lt_of_le_of_lt (hsum_le.trans_eq (M.continuationDist q u).tsum_coe) ENNReal.one_lt_top
    exact ENNReal.mul_ne_top hlt.ne (PMF.apply_ne_top _ _)
  rw [prefixPredictiveDist, PMF.toProbDist_apply, M.prefixPredictivePMF_eq_tsum_firstToken q u a h0,
    ENNReal.tsum_toReal_eq hne]
  exact tsum_congr fun _ ↦ ENNReal.toReal_mul

end AutoregressiveReasoningModel

/-! ### 2. Discrete probability distributions, trajectories, and empirical estimators -/

/-- A real-valued function $p : \mathcal{A} \to \mathbb{R}$ on an arbitrary discrete answer space
$\mathcal{A}$ is a discrete probability distribution if every coordinate is nonnegative and
$\sum_{a \in \mathcal{A}} p(a) = 1$ (`HasSum p 1`). -/
@[expose]
def IsDiscreteProbDist {𝒜 : Type*} (p : 𝒜 → ℝ) : Prop :=
  (∀ a : 𝒜, 0 ≤ p a) ∧ HasSum p 1

/-- Unfolding formula for `IsDiscreteProbDist`. -/
lemma isDiscreteProbDist_def {𝒜 : Type*} (p : 𝒜 → ℝ) :
    IsDiscreteProbDist p = ((∀ a : 𝒜, 0 ≤ p a) ∧ HasSum p 1) :=
  rfl

/-- Characterization of `IsDiscreteProbDist`. -/
lemma isDiscreteProbDist_iff {𝒜 : Type*} {p : 𝒜 → ℝ} :
    IsDiscreteProbDist p ↔ (∀ a : 𝒜, 0 ≤ p a) ∧ HasSum p 1 :=
  Iff.rfl

/-- On a finite type, `IsDiscreteProbDist p` agrees with `ProbabilityTheory.IsProbDist p`. -/
lemma isDiscreteProbDist_iff_isProbDist {𝒜 : Type*} [Fintype 𝒜] {p : 𝒜 → ℝ} :
    IsDiscreteProbDist p ↔ IsProbDist p :=
  ⟨fun ⟨h1, h2⟩ ↦ isProbDist_iff.mpr ⟨h1, (hasSum_fintype p).unique h2⟩,
   fun h ↦ ⟨h.nonneg, h.sum_eq_one ▸ hasSum_fintype p⟩⟩

/-- Every finite probability distribution satisfies `IsDiscreteProbDist`. -/
lemma isDiscreteProbDist_of_isProbDist {𝒜 : Type*} [Fintype 𝒜] {p : 𝒜 → ℝ}
    (hp : IsProbDist p) : IsDiscreteProbDist p :=
  isDiscreteProbDist_iff_isProbDist.mpr hp

namespace IsDiscreteProbDist

variable {𝒜 : Type*} {p : 𝒜 → ℝ}

/-- Every coordinate of a discrete probability distribution is nonnegative. -/
lemma nonneg (hp : IsDiscreteProbDist p) (a : 𝒜) : 0 ≤ p a :=
  hp.1 a

/-- A discrete probability distribution has sum `1`. -/
lemma hasSum (hp : IsDiscreteProbDist p) : HasSum p 1 :=
  hp.2

/-- A discrete probability distribution is summable. -/
lemma summable (hp : IsDiscreteProbDist p) : Summable p :=
  hp.hasSum.summable

/-- The total sum of a discrete probability distribution equals `1`. -/
lemma tsum_eq_one (hp : IsDiscreteProbDist p) : ∑' a : 𝒜, p a = 1 :=
  hp.hasSum.tsum_eq

/-- Every coordinate of a discrete probability distribution is at most `1`. -/
lemma le_one (hp : IsDiscreteProbDist p) (a : 𝒜) : p a ≤ 1 := by
  calc
    p a ≤ ∑' b : 𝒜, p b := hp.summable.le_tsum a (fun b _ ↦ hp.nonneg b)
    _ = 1 := hp.tsum_eq_one

/-- Every coordinate of a discrete probability distribution lies in `[0, 1]`. -/
lemma mem_Icc (hp : IsDiscreteProbDist p) (a : 𝒜) : p a ∈ Set.Icc 0 1 :=
  ⟨hp.nonneg a, hp.le_one a⟩

/-- On a finite type, `IsDiscreteProbDist p` implies `IsProbDist p`. -/
lemma to_isProbDist [Fintype 𝒜] (hp : IsDiscreteProbDist p) : IsProbDist p :=
  isDiscreteProbDist_iff_isProbDist.mp hp

/-- Every discrete probability distribution assigns strictly positive mass to some element. -/
lemma exists_pos (hp : IsDiscreteProbDist p) : ∃ a : 𝒜, 0 < p a := by
  by_contra h
  push Not at h
  have hzero : p = 0 := funext fun a ↦ le_antisymm (h a) (hp.nonneg a)
  have hsum0 : HasSum p 0 := hzero ▸ (hasSum_zero : HasSum (0 : 𝒜 → ℝ) 0)
  have h1 : (1 : ℝ) = 0 := hp.hasSum.unique hsum0
  norm_num at h1

/-- Any type carrying a discrete probability distribution is nonempty. -/
lemma nonempty (hp : IsDiscreteProbDist p) : Nonempty 𝒜 :=
  let ⟨a, _⟩ := hp.exists_pos
  ⟨a⟩

end IsDiscreteProbDist

/-- A Dirac point mass `Pi.single a₀ 1` is a discrete probability distribution on any type `𝒜`. -/
lemma isDiscreteProbDist_pi_single {𝒜 : Type*} [DecidableEq 𝒜] (a₀ : 𝒜) :
    IsDiscreteProbDist (Pi.single a₀ (1 : ℝ)) := by
  refine ⟨fun a ↦ ?_, hasSum_pi_single a₀ 1⟩
  rcases eq_or_ne a a₀ with rfl | hne
  · simp
  · simp [hne]

/-- For any `P : PMF 𝒜` on an arbitrary type `𝒜`, `P.toProbDist` is a discrete probability
distribution. -/
lemma isDiscreteProbDist_toProbDist {𝒜 : Type*} (P : PMF 𝒜) :
    IsDiscreteProbDist P.toProbDist := by
  refine ⟨P.toProbDist_nonneg, ?_⟩
  have hne : ∀ a : 𝒜, P a ≠ ⊤ := fun a ↦ PMF.apply_ne_top P a
  have hsum_ne_top : (∑' a : 𝒜, P a) ≠ ⊤ := by
    rw [P.tsum_coe]
    exact ENNReal.one_ne_top
  have hsumm : Summable P.toProbDist := by
    rw [PMF.toProbDist_def]
    exact ENNReal.summable_toReal hsum_ne_top
  have htsum : ∑' a : 𝒜, P.toProbDist a = 1 := by
    simp only [PMF.toProbDist_apply]
    rw [← ENNReal.tsum_toReal_eq hne, P.tsum_coe, ENNReal.toReal_one]
  exact htsum ▸ hsumm.hasSum

/-- For every query $q$ and reasoning prefix $u$, `M.prefixPredictiveDist q u` is a valid discrete
probability distribution on any discrete answer space $\mathcal{A}$. -/
theorem AutoregressiveReasoningModel.isDiscreteProbDist_prefixPredictiveDist {Q V 𝒜 : Type*}
    (M : AutoregressiveReasoningModel Q V 𝒜) (q : Q) (u : List V) :
    IsDiscreteProbDist (M.prefixPredictiveDist q u) :=
  isDiscreteProbDist_toProbDist (M.prefixPredictivePMF q u)

/-- An answer-distribution trajectory $\mathcal{T} = (p_0, p_1, \dots, p_K)$ of horizon $K$ over
an arbitrary discrete answer space $\mathcal{A}$, consisting of a sequence of $K + 1$ discrete
probability distributions indexed by reasoning prefix length $k \in \{0, \dots, K\}$. -/
@[ext]
structure AnswerTrajectory (𝒜 : Type*) (K : ℕ) where
  /-- Predictive answer distribution $p_k : \mathcal{A} \to \mathbb{R}$ after $k$ CoT tokens. -/
  states : Fin (K + 1) → 𝒜 → ℝ
  /-- Each state $p_k$ is a valid discrete probability distribution on $\mathcal{A}$. -/
  isDiscreteProbDist : ∀ k : Fin (K + 1), IsDiscreteProbDist (states k)

/-- On a finite answer space $\mathcal{A}$, every state of an `AnswerTrajectory` satisfies
`ProbabilityTheory.IsProbDist`. -/
lemma AnswerTrajectory.isProbDist {𝒜 : Type*} [Fintype 𝒜] {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K)
    (k : Fin (K + 1)) : IsProbDist (𝒯.states k) :=
  (𝒯.isDiscreteProbDist k).to_isProbDist

/-- The answer-distribution trajectory $\mathcal{T}(q, c) = (p_0, p_1, \dots, p_K)$ induced by a
model `M`, query `q`, and realized reasoning trace `c` of length $K = c.\mathrm{length}$
(Section 3.1, Definition 3). -/
@[expose]
def AutoregressiveReasoningModel.inducedTrajectory {Q V 𝒜 : Type*}
    (M : AutoregressiveReasoningModel Q V 𝒜) (q : Q) (c : List V) :
    AnswerTrajectory 𝒜 c.length where
  states k := M.prefixPredictiveDist q (c.take k)
  isDiscreteProbDist k := M.isDiscreteProbDist_prefixPredictiveDist q (c.take k)

/-- Unfolding formula for `AutoregressiveReasoningModel.inducedTrajectory` at step `k`. -/
lemma AutoregressiveReasoningModel.inducedTrajectory_states {Q V 𝒜 : Type*}
    (M : AutoregressiveReasoningModel Q V 𝒜) (q : Q) (c : List V) (k : Fin (c.length + 1)) :
    (M.inducedTrajectory q c).states k = M.prefixPredictiveDist q (c.take k) :=
  rfl

private def exampleContDist (u : List Bool) : PMF (List Bool) :=
  if u = [] then
    (PMF.uniformFintype Bool).map fun b ↦ if b then [true] else [false, true]
  else if u = [false] then
    PMF.pure [true]
  else
    PMF.pure []

private def exampleAnsDist (c : List Bool) : PMF (List Bool) :=
  if c = [true] then PMF.pure [true]
  else (PMF.uniformFintype Bool).map fun b ↦ [b]

private lemma exampleContDist_empty_apply (w : List Bool) :
    exampleContDist [] w =
      (if w = [true] then (2 : ℝ≥0∞)⁻¹ else 0) +
        (if w = [false, true] then (2 : ℝ≥0∞)⁻¹ else 0) := by
  simp [exampleContDist, PMF.map_apply, tsum_fintype]

private lemma exampleAnsDist_ne_apply {c : List Bool} (hc : c ≠ [true]) (a : List Bool) :
    exampleAnsDist c a =
      (if a = [true] then (2 : ℝ≥0∞)⁻¹ else 0) +
        (if a = [false] then (2 : ℝ≥0∞)⁻¹ else 0) := by
  by_cases h1 : a = [true] <;> by_cases h2 : a = [false] <;>
    simp [exampleAnsDist, hc, PMF.map_apply, tsum_fintype, h1, h2]

private lemma exampleContDist_empty_prefix_sum (v : List Bool) :
    (∑' w' : List Bool, exampleContDist [] (v ++ w')) =
      if v = [] then 1
      else if v = [true] ∨ v = [false] ∨ v = [false, true] then (2 : ℝ≥0∞)⁻¹
      else 0 := by
  have hterm : ∀ w' : List Bool,
      exampleContDist [] (v ++ w') =
        (if v ++ w' = [true] then (2 : ℝ≥0∞)⁻¹ else 0) +
          (if v ++ w' = [false, true] then (2 : ℝ≥0∞)⁻¹ else 0) := fun w' ↦
    exampleContDist_empty_apply (v ++ w')
  simp_rw [hterm, tsum_add]
  rcases v with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, rest⟩⟩⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · cases b₁ <;> simp
  · cases b₁ <;> cases b₂ <;> simp
  · simp

private def exampleReasoningModel : AutoregressiveReasoningModel Unit Bool (Fin 2) where
  reasoningTokenProb _ u v :=
    if u = [] then (1 / 2 : ℝ)
    else if u = [false] then (if v then 1 else 0)
    else 0
  answerTokenProb _ c u v :=
    if u = [] then (if c = [true] then (if v then 1 else 0) else (1 / 2 : ℝ))
    else 0
  continuationDist _ u := exampleContDist u
  answerSeqDist _ c := exampleAnsDist c
  parse l := if l = [true] then 0 else 1
  reasoningTokenProb_nonneg _ u v := by
    split_ifs <;> norm_num
  answerTokenProb_nonneg _ c u v := by
    split_ifs <;> norm_num
  continuationDist_factorizes _ u w hw := by
    rw [PMF.mem_support_iff] at hw
    by_cases hu0 : u = []
    · subst hu0
      rw [exampleContDist_empty_apply] at hw
      rcases eq_or_ne w [true] with rfl | h1
      · simp [exampleContDist_empty_apply]
      · rcases eq_or_ne w [false, true] with rfl | h2
        · simp [exampleContDist_empty_apply, Fin.prod_univ_two]
        · simp [h1, h2] at hw
    · by_cases hu1 : u = [false]
      · subst hu1
        have hw' : w = [true] := by
          by_contra hne
          simp [exampleContDist, hne] at hw
        subst hw'
        simp [exampleContDist]
      · have hw' : w = [] := by
          by_contra hne
          simp [exampleContDist, hu0, hu1, hne] at hw
        subst hw'
        simp [exampleContDist, hu0, hu1]
  answerSeqDist_factorizes _ c a ha := by
    rw [PMF.mem_support_iff] at ha
    by_cases hc : c = [true]
    · subst hc
      have ha' : a = [true] := by
        by_contra hne
        simp [exampleAnsDist, hne] at ha
      subst ha'
      simp [exampleAnsDist]
    · rw [exampleAnsDist_ne_apply hc] at ha ⊢
      rcases eq_or_ne a [true] with rfl | ha1
      · simp [hc]
      · rcases eq_or_ne a [false] with rfl | ha2
        · simp [hc]
        · simp [ha1, ha2] at ha
  continuationDist_tower _ u v w hv := by
    by_cases hu0 : u = []
    · subst hu0
      rw [exampleContDist_empty_prefix_sum] at hv ⊢
      rcases eq_or_ne v [] with rfl | hv0
      · simp
      · rcases eq_or_ne v [true] with rfl | hv1
        · rcases eq_or_ne w [] with rfl | hw0
          · simp [exampleContDist]
          · simp [exampleContDist, hw0]
        · rcases eq_or_ne v [false] with rfl | hv2
          · rcases eq_or_ne w [true] with rfl | hw1
            · simp [exampleContDist]
            · simp [exampleContDist, hw1]
          · rcases eq_or_ne v [false, true] with rfl | hv3
            · rcases eq_or_ne w [] with rfl | hw0
              · simp [exampleContDist]
              · simp [exampleContDist, hw0]
            · simp [hv0, hv1, hv2, hv3] at hv
    · by_cases hu1 : u = [false]
      · subst hu1
        have hsum : ∀ r : List Bool,
            (∑' w' : List Bool, exampleContDist [false] (r ++ w')) =
              if r = [] ∨ r = [true] then 1 else 0 := fun r ↦ by
          rcases r with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
          · have hf : ([false] : List Bool) ≠ [] := by decide
            simp only [List.nil_append, exampleContDist, hf, ↓reduceIte]
            rw [tsum_eq_single ([true] : List Bool) fun x hx ↦ by simp [hx]]
            simp
          · cases b₁ <;> simp [exampleContDist]
          · simp [exampleContDist]
        rw [hsum] at hv ⊢
        rcases eq_or_ne v [] with rfl | hv0
        · simp
        · rcases eq_or_ne v [true] with rfl | hv1
          · rcases eq_or_ne w [] with rfl | hw0
            · simp [exampleContDist]
            · simp [exampleContDist, hw0]
          · simp [hv0, hv1] at hv
      · have hsum : ∀ r : List Bool,
            (∑' w' : List Bool, exampleContDist u (r ++ w')) = if r = [] then 1 else 0 :=
          fun r ↦ by
          rcases r with _ | ⟨b₁, rest⟩
          · simp only [List.nil_append, exampleContDist, hu0, hu1, ↓reduceIte]
            rw [tsum_eq_single ([] : List Bool) fun x hx ↦ by simp [hx]]
            simp
          · simp [exampleContDist, hu0, hu1]
        rw [hsum] at hv ⊢
        rcases eq_or_ne v [] with rfl | hv0
        · simp
        · simp [hv0] at hv

/-- Non-vacuity witness for `AutoregressiveReasoningModel`: there exists a model satisfying all
autoregressive factorization and prefix-conditioning tower consistency axioms with nontrivial
variable-length continuations and non-constant prefix-conditioned trajectory states. -/
theorem exists_nontrivial_autoregressiveReasoningModel :
    ∃ M : AutoregressiveReasoningModel Unit Bool (Fin 2),
      M.continuationDist () [] ≠ PMF.pure [] ∧
      (M.inducedTrajectory () [false, true]).states 0 ≠
        (M.inducedTrajectory () [false, true]).states 1 := by
  refine ⟨exampleReasoningModel, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun p : PMF (List Bool) ↦ p [true]) heq
    have h1 : exampleContDist [] [true] = (2 : ℝ≥0∞)⁻¹ := by
      simp [exampleContDist_empty_apply]
    have h2 : (PMF.pure ([] : List Bool)) [true] = 0 := by simp
    change exampleContDist [] [true] = (PMF.pure ([] : List Bool)) [true] at h
    rw [h1, h2] at h
    norm_num at h
  · intro heq
    have h := congrFun heq 0
    have h0 : (exampleReasoningModel.inducedTrajectory () [false, true]).states 0 0 =
        (3 / 4 : ℝ) := by
      change exampleReasoningModel.prefixPredictiveDist () [] 0 = 3 / 4
      rw [AutoregressiveReasoningModel.prefixPredictiveDist_eq_tsum]
      dsimp only [exampleReasoningModel]
      have hterm : ∀ w : List Bool,
          (exampleContDist [] w).toReal *
              ((exampleAnsDist ([] ++ w)).map
                (fun l ↦ if l = [true] then (0 : Fin 2) else 1) 0).toReal =
            if w = [true] then (1 / 2 : ℝ) else if w = [false, true] then (1 / 4 : ℝ) else 0 :=
        fun w ↦ by
        rcases eq_or_ne w [true] with rfl | h1
        · simp [exampleContDist_empty_apply, exampleAnsDist]
        · rcases eq_or_ne w [false, true] with rfl | h2
          · simp [exampleContDist_empty_apply, h1, exampleAnsDist, PMF.map_apply, tsum_fintype]
            norm_num
          · simp [exampleContDist_empty_apply, h1, h2]
      simp_rw [hterm]
      rw [tsum_eq_sum (s := {[true], [false, true]})]
      · simp [Finset.sum_pair (by decide : ([true] : List Bool) ≠ [false, true])]
        norm_num
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [hw.1, hw.2]
    have h1 : (exampleReasoningModel.inducedTrajectory () [false, true]).states 1 0 =
        (1 / 2 : ℝ) := by
      change exampleReasoningModel.prefixPredictiveDist () [false] 0 = 1 / 2
      rw [AutoregressiveReasoningModel.prefixPredictiveDist_eq_tsum]
      dsimp only [exampleReasoningModel]
      have hterm : ∀ w : List Bool,
          (exampleContDist [false] w).toReal *
              ((exampleAnsDist ([false] ++ w)).map
                (fun l ↦ if l = [true] then (0 : Fin 2) else 1) 0).toReal =
            if w = [true] then (1 / 2 : ℝ) else 0 := fun w ↦ by
        rcases eq_or_ne w [true] with rfl | h1
        · simp [exampleContDist, exampleAnsDist, PMF.map_apply, tsum_fintype]
        · simp [exampleContDist, h1]
      simp_rw [hterm, tsum_ite_eq]
    rw [h0, h1] at h
    norm_num at h

/-- Empirical Monte-Carlo prefix-conditioned answer distribution
$\widehat{p}_k(a) = \frac{1}{N} \sum_{i=1}^N \mathbf{1}\{Y^{(i)} = a\}$ computed from $N$
independent parsed continuation samples $Y : \mathrm{Fin}\,N \to \mathcal{A}$
(Appendix A.4). -/
@[expose]
def empiricalAnswerDist {𝒜 : Type*} {N : ℕ} [DecidableEq 𝒜] (Y : Fin N → 𝒜) (a : 𝒜) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ Y i = a).card : ℝ) / (N : ℝ)

/-- Unfolding formula for `empiricalAnswerDist`. -/
lemma empiricalAnswerDist_def {𝒜 : Type*} {N : ℕ} [DecidableEq 𝒜] (Y : Fin N → 𝒜) (a : 𝒜) :
    empiricalAnswerDist Y a =
      ((Finset.univ.filter fun i : Fin N ↦ Y i = a).card : ℝ) / (N : ℝ) :=
  rfl

/-- For any positive sample count $N > 0$, the Monte-Carlo empirical distribution
`empiricalAnswerDist Y` is a valid discrete probability distribution on any discrete answer space
$\mathcal{A}$. -/
theorem isDiscreteProbDist_empiricalAnswerDist {𝒜 : Type*} {N : ℕ} [DecidableEq 𝒜]
    (hN : 0 < N) (Y : Fin N → 𝒜) :
    IsDiscreteProbDist (empiricalAnswerDist Y) := by
  refine ⟨fun a ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  let S : Finset 𝒜 := Finset.univ.image Y
  have hzero : ∀ a ∉ S, empiricalAnswerDist Y a = 0 := fun a ha ↦ by
    have hfilt : (Finset.univ.filter fun i : Fin N ↦ Y i = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    simp [empiricalAnswerDist_def, hfilt]
  have hsum_card : (∑ a ∈ S, (Finset.univ.filter fun i : Fin N ↦ Y i = a).card) = N := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := Y) (s := (Finset.univ : Finset (Fin N))) (t := S)
      (fun i _ ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    simpa using hcard.symm
  have hsum : ∑ a ∈ S, empiricalAnswerDist Y a = 1 := by
    simp only [empiricalAnswerDist_def, ← Finset.sum_div, ← Nat.cast_sum, hsum_card]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- For any positive sample count $N > 0$, the Monte-Carlo empirical distribution
`empiricalAnswerDist Y` is a valid probability distribution on any finite $\mathcal{A}$. -/
theorem isProbDist_empiricalAnswerDist {𝒜 : Type*} {N : ℕ} [Fintype 𝒜] [DecidableEq 𝒜]
    (hN : 0 < N) (Y : Fin N → 𝒜) :
    IsProbDist (empiricalAnswerDist Y) :=
  (isDiscreteProbDist_empiricalAnswerDist hN Y).to_isProbDist

/-! ### 3. Dominant answer sets, endpoint prediction, and entropy trajectories -/

section Summaries

variable {𝒜 : Type*}

/-- The set of dominant (probability-maximizing) answers $D(p) = \arg\max_{a \in \mathcal{A}} p(a)$
for a predictive distribution $p : \mathcal{A} \to \mathbb{R}$. -/
@[expose]
def dominantSet (p : 𝒜 → ℝ) : Set 𝒜 :=
  {a : 𝒜 | ∀ b : 𝒜, p b ≤ p a}

/-- Unfolding formula for `dominantSet`. -/
lemma dominantSet_def (p : 𝒜 → ℝ) :
    dominantSet p = {a : 𝒜 | ∀ b : 𝒜, p b ≤ p a} :=
  rfl

/-- Membership characterization for `dominantSet`. -/
@[simp, grind =]
lemma mem_dominantSet_iff {p : 𝒜 → ℝ} {a : 𝒜} :
    a ∈ dominantSet p ↔ ∀ b : 𝒜, p b ≤ p a :=
  Iff.rfl

/-- For any discrete probability distribution `p` on an arbitrary discrete space $\mathcal{A}$,
the set `dominantSet p` of probability-maximizing answers is finite. -/
theorem IsDiscreteProbDist.dominantSet_finite {p : 𝒜 → ℝ} (hp : IsDiscreteProbDist p) :
    (dominantSet p).Finite := by
  obtain ⟨a₀, ha₀⟩ := hp.exists_pos
  have hIio : Set.Iio (p a₀) ∈ nhds (0 : ℝ) := Iio_mem_nhds ha₀
  have hpre : (p ⁻¹' Set.Iio (p a₀))ᶜ.Finite :=
    Filter.mem_cofinite.mp (hp.summable.tendsto_cofinite_zero hIio)
  have hfin : Set.Finite {a : 𝒜 | p a₀ ≤ p a} := by
    convert hpre using 1
    ext a
    simp
  exact hfin.subset fun a ha ↦ ha a₀

/-- For any discrete probability distribution `p` on an arbitrary discrete space $\mathcal{A}$,
`dominantSet p` is nonempty. -/
theorem IsDiscreteProbDist.dominantSet_nonempty {p : 𝒜 → ℝ} (hp : IsDiscreteProbDist p) :
    (dominantSet p).Nonempty := by
  classical
  obtain ⟨a₀, ha₀⟩ := hp.exists_pos
  have hIio : Set.Iio (p a₀) ∈ nhds (0 : ℝ) := Iio_mem_nhds ha₀
  have hpre : (p ⁻¹' Set.Iio (p a₀))ᶜ.Finite :=
    Filter.mem_cofinite.mp (hp.summable.tendsto_cofinite_zero hIio)
  have hfin : Set.Finite {a : 𝒜 | p a₀ ≤ p a} := by
    convert hpre using 1
    ext a
    simp
  obtain ⟨a, haS, hmax⟩ := hfin.toFinset.exists_max_image p
    ⟨a₀, hfin.mem_toFinset.mpr (le_rfl : p a₀ ≤ p a₀)⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at haS hmax
  refine ⟨a, mem_dominantSet_iff.mpr fun b ↦ ?_⟩
  by_cases hb : p a₀ ≤ p b
  · exact hmax b hb
  · exact (not_le.mp hb).le.trans haS

/-- On any nonempty finite answer space, `dominantSet p` is nonempty. -/
theorem dominantSet_nonempty [Finite 𝒜] [Nonempty 𝒜] (p : 𝒜 → ℝ) :
    (dominantSet p).Nonempty := by
  let _ := Fintype.ofFinite 𝒜
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  exact ⟨a, mem_dominantSet_iff.mpr fun b ↦ hmax b (Finset.mem_univ b)⟩

/-- If $a^\star \in \mathcal{A}$ strictly exceeds every other answer under $p$, then
`dominantSet p = {a^\star}`. -/
theorem dominantSet_eq_singleton {p : 𝒜 → ℝ} {a : 𝒜}
    (hstrict : ∀ b : 𝒜, b ≠ a → p b < p a) :
    dominantSet p = {a} := by
  ext b
  simp only [mem_dominantSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hb ↦ ?_, fun hba c ↦ ?_⟩
  · by_contra hba
    linarith [hstrict b hba, hb a]
  · subst hba
    rcases eq_or_ne c b with rfl | hcb
    · exact le_rfl
    · exact (hstrict c hcb).le

/-- Set-valued endpoint prediction $E(\mathcal{T}) = \arg\max_{a \in \mathcal{A}} p_K(a)$ of an
answer-distribution trajectory $\mathcal{T} = (p_0, \dots, p_K)$. -/
@[expose]
def endpointDominantSet {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) : Set 𝒜 :=
  dominantSet (𝒯.states (Fin.last K))

/-- Unfolding formula for `endpointDominantSet`. -/
lemma endpointDominantSet_def {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) :
    endpointDominantSet 𝒯 = dominantSet (𝒯.states (Fin.last K)) :=
  rfl

/-- A single-valued endpoint tie-breaking selector `sel : (𝒜 → ℝ) → 𝒜` is valid if it always
selects a probability-maximizing answer `sel p ∈ dominantSet p`. -/
@[expose]
def IsValidEndpointSelector (sel : (𝒜 → ℝ) → 𝒜) : Prop :=
  ∀ p : 𝒜 → ℝ, IsDiscreteProbDist p → sel p ∈ dominantSet p

/-- Unfolding formula for `IsValidEndpointSelector`. -/
lemma isValidEndpointSelector_def (sel : (𝒜 → ℝ) → 𝒜) :
    IsValidEndpointSelector sel = (∀ p : 𝒜 → ℝ, IsDiscreteProbDist p → sel p ∈ dominantSet p) :=
  rfl

/-- Characterization of `IsValidEndpointSelector`. -/
lemma isValidEndpointSelector_iff {sel : (𝒜 → ℝ) → 𝒜} :
    IsValidEndpointSelector sel ↔ ∀ p : 𝒜 → ℝ, IsDiscreteProbDist p → sel p ∈ dominantSet p :=
  Iff.rfl

/-- On any nonempty discrete answer space, a valid endpoint selector exists. -/
theorem exists_isValidEndpointSelector [Nonempty 𝒜] :
    ∃ sel : (𝒜 → ℝ) → 𝒜, IsValidEndpointSelector sel := by
  classical
  refine ⟨fun p ↦ if hp : IsDiscreteProbDist p then hp.dominantSet_nonempty.choose
      else Classical.arbitrary 𝒜, fun p hp ↦ ?_⟩
  simp [hp, hp.dominantSet_nonempty.choose_spec]

/-- Single-valued endpoint prediction `sel p_K` induced by a valid selector `sel`. -/
@[expose]
def endpointPrediction {K : ℕ} (sel : (𝒜 → ℝ) → 𝒜) (𝒯 : AnswerTrajectory 𝒜 K) : 𝒜 :=
  sel (𝒯.states (Fin.last K))

/-- Unfolding formula for `endpointPrediction`. -/
lemma endpointPrediction_def {K : ℕ} (sel : (𝒜 → ℝ) → 𝒜) (𝒯 : AnswerTrajectory 𝒜 K) :
    endpointPrediction sel 𝒯 = sel (𝒯.states (Fin.last K)) :=
  rfl

/-- Extended-real discrete Shannon entropy $H(p) = -\sum_{a \in \mathcal{A}} p(a) \log p(a)$
for $p : \mathcal{A} \to \mathbb{R}$ on an arbitrary discrete space $\mathcal{A}$: equals the
convergent `tsum` when summable, `⊤` when all terms are nonnegative and divergent, and `⊥`
otherwise. -/
@[expose]
def discreteShannonEntropy (p : 𝒜 → ℝ) : EReal := by
  classical
  exact if Summable (fun a : 𝒜 ↦ Real.negMulLog (p a)) then
      ((∑' a : 𝒜, Real.negMulLog (p a) : ℝ) : EReal)
    else if ∀ a : 𝒜, 0 ≤ Real.negMulLog (p a) then ⊤ else ⊥

/-- Unfolding formula for `discreteShannonEntropy`. -/
lemma discreteShannonEntropy_def (p : 𝒜 → ℝ) :
    discreteShannonEntropy p =
      by classical exact
        if Summable (fun a : 𝒜 ↦ Real.negMulLog (p a)) then
          ((∑' a : 𝒜, Real.negMulLog (p a) : ℝ) : EReal)
        else if ∀ a : 𝒜, 0 ≤ Real.negMulLog (p a) then ⊤ else ⊥ :=
  rfl

/-- On any finite type $\mathcal{A}$, `discreteShannonEntropy p` agrees with
`InformationTheory.finiteShannonEntropy p`. -/
lemma discreteShannonEntropy_fintype [Fintype 𝒜] (p : 𝒜 → ℝ) :
    discreteShannonEntropy p = (finiteShannonEntropy p : EReal) := by
  classical
  simp only [discreteShannonEntropy_def, Summable.of_finite, ↓reduceIte, tsum_fintype,
    ← finiteShannonEntropy_eq_sum_negMulLog]

/-- For every discrete probability distribution `p`, `0 ≤ discreteShannonEntropy p`. -/
theorem discreteShannonEntropy_nonneg {p : 𝒜 → ℝ} (hp : IsDiscreteProbDist p) :
    0 ≤ discreteShannonEntropy p := by
  classical
  have hterm : ∀ a : 𝒜, 0 ≤ Real.negMulLog (p a) := fun a ↦
    Real.negMulLog_nonneg (hp.nonneg a) (hp.le_one a)
  rw [discreteShannonEntropy_def]
  split_ifs with hs
  · exact EReal.coe_nonneg.mpr (tsum_nonneg hterm)
  · exact le_top

/-- A Dirac point mass has discrete Shannon entropy `0` on any discrete space $\mathcal{A}$. -/
@[simp, grind =]
lemma discreteShannonEntropy_pi_single [DecidableEq 𝒜] (a₀ : 𝒜) :
    discreteShannonEntropy (Pi.single a₀ (1 : ℝ)) = 0 := by
  have hzero : (fun a : 𝒜 ↦ Real.negMulLog ((Pi.single a₀ (1 : ℝ) : 𝒜 → ℝ) a)) = 0 := by
    ext a
    rcases eq_or_ne a a₀ with rfl | hne
    · simp
    · simp [hne]
  rw [discreteShannonEntropy_def]
  split_ifs with h1 h2
  · simp [hzero, Pi.zero_def]
  · exact absurd (by rw [hzero]; exact summable_zero) h1
  · exact absurd (by rw [hzero]; exact summable_zero) h1

/-- Permutation invariance of `discreteShannonEntropy` along any bijection `e : ℬ ≃ 𝒜`. -/
theorem discreteShannonEntropy_comp_equiv {ℬ : Type*} (e : ℬ ≃ 𝒜) (p : 𝒜 → ℝ) :
    discreteShannonEntropy (p ∘ e) = discreteShannonEntropy p := by
  have hs : Summable (fun b : ℬ ↦ Real.negMulLog ((p ∘ e) b)) ↔
      Summable (fun a : 𝒜 ↦ Real.negMulLog (p a)) :=
    Equiv.summable_iff e (f := fun a : 𝒜 ↦ Real.negMulLog (p a))
  have hnn : (∀ b : ℬ, 0 ≤ Real.negMulLog ((p ∘ e) b)) ↔
      (∀ a : 𝒜, 0 ≤ Real.negMulLog (p a)) :=
    Equiv.forall_congr e fun _ ↦ Iff.rfl
  rw [discreteShannonEntropy_def, discreteShannonEntropy_def]
  split_ifs
  · congr 1
    exact Equiv.tsum_eq e (fun a : 𝒜 ↦ Real.negMulLog (p a))
  all_goals first
    | rfl
    | exact absurd (hs.mp ‹_›) ‹_›
    | exact absurd (hs.mpr ‹_›) ‹_›
    | exact absurd (hnn.mp ‹_›) ‹_›
    | exact absurd (hnn.mpr ‹_›) ‹_›

/-- The Shannon-entropy trajectory $\mathcal{H}(\mathcal{T}) = (H(p_0), H(p_1), \dots, H(p_K))$
of an answer-distribution trajectory $\mathcal{T} = (p_0, \dots, p_K)$ over an arbitrary discrete
answer space $\mathcal{A}$. -/
@[expose]
def entropyTrajectory {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin (K + 1)) : EReal :=
  discreteShannonEntropy (𝒯.states k)

/-- Unfolding formula for `entropyTrajectory`. -/
lemma entropyTrajectory_apply {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin (K + 1)) :
    entropyTrajectory 𝒯 k = discreteShannonEntropy (𝒯.states k) :=
  rfl

/-- On a finite answer space $\mathcal{A}$, `entropyTrajectory 𝒯 k` agrees with
`finiteShannonEntropy (𝒯.states k)`. -/
lemma entropyTrajectory_fintype [Fintype 𝒜] {K : ℕ} (𝒯 : AnswerTrajectory 𝒜 K) (k : Fin (K + 1)) :
    entropyTrajectory 𝒯 k = (finiteShannonEntropy (𝒯.states k) : EReal) :=
  discreteShannonEntropy_fintype (𝒯.states k)

/-! ### 4. Proposition 1: Trajectory determines endpoint and entropy -/

/-- **Proposition 1 (Endpoint determinism)**: Set-valued endpoint prediction
`endpointDominantSet 𝒯` is a deterministic function of the trajectory `𝒯` (depending only on its
terminal state `𝒯.states (Fin.last K)`). -/
theorem endpointDominantSet_deterministic {K : ℕ} {𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K}
    (h : 𝒯₁ = 𝒯₂) :
    endpointDominantSet 𝒯₁ = endpointDominantSet 𝒯₂ :=
  congrArg endpointDominantSet h

/-- **Proposition 1 (Single-valued endpoint determinism)**: Any single-valued endpoint prediction
`endpointPrediction sel 𝒯` is a deterministic function of `𝒯`. -/
theorem endpointPrediction_deterministic {K : ℕ} (sel : (𝒜 → ℝ) → 𝒜)
    {𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K} (h : 𝒯₁ = 𝒯₂) :
    endpointPrediction sel 𝒯₁ = endpointPrediction sel 𝒯₂ :=
  congrArg (endpointPrediction sel) h

/-- **Proposition 1 (Entropy trajectory determinism)**: The entropy
trajectory $\mathcal{H}(\mathcal{T}) = (H(p_0), \dots, H(p_K))$ is a deterministic function of
the answer-distribution trajectory `𝒯`. -/
theorem entropyTrajectory_deterministic {K : ℕ} {𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K}
    (h : 𝒯₁ = 𝒯₂) :
    entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂ :=
  congrArg entropyTrajectory h

end Summaries

/-! ### 5. Proposition 2 & Corollary 1: Non-identifiability and strict refinement -/

section NonIdentifiability

private def witnessTrajStable : AnswerTrajectory (Fin 2) 2 where
  states _ := binaryPrior (0.9 : ℝ)
  isDiscreteProbDist _ :=
    isDiscreteProbDist_of_isProbDist (isProbDist_binaryPrior (by norm_num) (by norm_num))

private def witnessTrajRevision : AnswerTrajectory (Fin 2) 2 where
  states k :=
    if k = 0 then binaryPrior (0.1 : ℝ)
    else if k = 1 then binaryPrior (0.4 : ℝ)
    else binaryPrior (0.9 : ℝ)
  isDiscreteProbDist k := by
    fin_cases k <;>
      exact isDiscreteProbDist_of_isProbDist (isProbDist_binaryPrior (by norm_num) (by norm_num))

private def witnessTrajFlipped : AnswerTrajectory (Fin 2) 2 where
  states _ := binaryPrior (0.1 : ℝ)
  isDiscreteProbDist _ :=
    isDiscreteProbDist_of_isProbDist (isProbDist_binaryPrior (by norm_num) (by norm_num))

private lemma dominantSet_binaryPrior_nine_tenths :
    dominantSet (binaryPrior (0.9 : ℝ)) = {0} := by
  refine dominantSet_eq_singleton fun b hb ↦ ?_
  fin_cases b
  · exact absurd rfl hb
  · simp only [binaryPrior_zero]
    norm_num

private lemma binaryPrior_one_tenth_eq_comp_swap :
    binaryPrior (0.1 : ℝ) = binaryPrior (0.9 : ℝ) ∘ Equiv.swap (0 : Fin 2) 1 := by
  ext i
  fin_cases i <;> simp <;> norm_num

/-- **Proposition 2(1) (Appendix D)**: Set-valued
endpoint prediction is non-injective: on the binary answer space $\mathrm{Fin}\,2$ and horizon
$K = 2$, there exist distinct trajectories $\mathcal{T}_1 \neq \mathcal{T}_2$ with identical
endpoint prediction $E(\mathcal{T}_1) = E(\mathcal{T}_2) = \{0\}$. -/
theorem endpointDominantSet_not_injective :
    ∃ 𝒯₁ 𝒯₂ : AnswerTrajectory (Fin 2) 2,
      𝒯₁ ≠ 𝒯₂ ∧ endpointDominantSet 𝒯₁ = endpointDominantSet 𝒯₂ := by
  refine ⟨witnessTrajStable, witnessTrajRevision, ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrFun (congrArg AnswerTrajectory.states heq) 0) 0
    simp [witnessTrajStable, witnessTrajRevision] at h0
    norm_num at h0
  · simp [endpointDominantSet, witnessTrajStable, witnessTrajRevision]

/-- **Proposition 2(1) (single-valued endpoint)**: For every
valid endpoint selector `sel`, `endpointPrediction sel` is non-injective on
`AnswerTrajectory (Fin 2) 2`. -/
theorem endpointPrediction_not_injective {sel : (Fin 2 → ℝ) → Fin 2}
    (hsel : IsValidEndpointSelector sel) :
    ∃ 𝒯₁ 𝒯₂ : AnswerTrajectory (Fin 2) 2,
      𝒯₁ ≠ 𝒯₂ ∧ endpointPrediction sel 𝒯₁ = endpointPrediction sel 𝒯₂ := by
  refine ⟨witnessTrajStable, witnessTrajRevision, ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrFun (congrArg AnswerTrajectory.states heq) 0) 0
    simp [witnessTrajStable, witnessTrajRevision] at h0
    norm_num at h0
  · have h1 := hsel _ (witnessTrajStable.isDiscreteProbDist (Fin.last 2))
    have h2 := hsel _ (witnessTrajRevision.isDiscreteProbDist (Fin.last 2))
    have hs1 : witnessTrajStable.states (Fin.last 2) = binaryPrior (0.9 : ℝ) := rfl
    have hs2 : witnessTrajRevision.states (Fin.last 2) = binaryPrior (0.9 : ℝ) := rfl
    rw [hs1, dominantSet_binaryPrior_nine_tenths, Set.mem_singleton_iff] at h1
    rw [hs2, dominantSet_binaryPrior_nine_tenths, Set.mem_singleton_iff] at h2
    exact h1.trans h2.symm

/-- **Proposition 2(2) (Appendix D)**: On the binary
answer space $\mathrm{Fin}\,2$ and horizon $K = 2$, the entropy trajectory map $\mathcal{H}$ is
non-injective: the constant trajectories $(0.9, 0.1)^{\otimes 3}$ and $(0.1, 0.9)^{\otimes 3}$
are distinct yet share the exact same entropy trajectory. -/
theorem entropyTrajectory_not_injective_fin_two :
    ∃ 𝒯₁ 𝒯₂ : AnswerTrajectory (Fin 2) 2,
      𝒯₁ ≠ 𝒯₂ ∧ entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂ := by
  refine ⟨witnessTrajStable, witnessTrajFlipped, ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrFun (congrArg AnswerTrajectory.states heq) 0) 0
    simp [witnessTrajStable, witnessTrajFlipped] at h0
    norm_num at h0
  · ext k
    simp only [entropyTrajectory_apply, witnessTrajStable, witnessTrajFlipped,
      binaryPrior_one_tenth_eq_comp_swap]
    exact (discreteShannonEntropy_comp_equiv (Equiv.swap (0 : Fin 2) 1)
      (binaryPrior (0.9 : ℝ))).symm

/-- **Proposition 2(2) (general $|\mathcal{A}| \ge 2$)**:
For every discrete answer space $\mathcal{A}$ with $|\mathcal{A}| \ge 2$ (`2 ≤ ENat.card 𝒜`) and
every horizon $K$, the entropy trajectory map $\mathcal{H}$ is non-injective. -/
theorem entropyTrajectory_not_injective {𝒜 : Type*}
    (hcard : 2 ≤ ENat.card 𝒜) (K : ℕ) :
    ∃ 𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K,
      𝒯₁ ≠ 𝒯₂ ∧ entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂ := by
  classical
  have h1lt : (1 : ℕ∞) < ENat.card 𝒜 := lt_of_lt_of_le (by norm_num) hcard
  have hnt : Nontrivial 𝒜 := (ENat.one_lt_card_iff_nontrivial 𝒜).mp h1lt
  obtain ⟨a, b, hab⟩ := exists_pair_ne 𝒜
  let p₁ : 𝒜 → ℝ := Pi.single a 1
  let p₂ : 𝒜 → ℝ := Pi.single b 1
  have hp₁ : IsDiscreteProbDist p₁ := isDiscreteProbDist_pi_single a
  have hp₂ : IsDiscreteProbDist p₂ := isDiscreteProbDist_pi_single b
  let 𝒯₁ : AnswerTrajectory 𝒜 K := ⟨fun _ ↦ p₁, fun _ ↦ hp₁⟩
  let 𝒯₂ : AnswerTrajectory 𝒜 K := ⟨fun _ ↦ p₂, fun _ ↦ hp₂⟩
  refine ⟨𝒯₁, 𝒯₂, ?_, ?_⟩
  · intro heq
    have h0 := congrFun (congrFun (congrArg AnswerTrajectory.states heq) 0) a
    simp [𝒯₁, 𝒯₂, p₁, p₂, hab.symm] at h0
  · ext k
    simp only [entropyTrajectory_apply, 𝒯₁, 𝒯₂, p₁, p₂, discreteShannonEntropy_pi_single]

/-- **Corollary 1 (strict refinement over endpoint prediction)**:
Equality of trajectories strictly refines equality of endpoint predictions, and there exists no
recovery map reconstructing a trajectory from its endpoint prediction alone. -/
theorem trajectory_strictly_finer_than_endpoint :
    (∀ {𝒜 : Type*} {K : ℕ} (𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K),
      𝒯₁ = 𝒯₂ → endpointDominantSet 𝒯₁ = endpointDominantSet 𝒯₂) ∧
    (¬ ∀ 𝒯₁ 𝒯₂ : AnswerTrajectory (Fin 2) 2,
      endpointDominantSet 𝒯₁ = endpointDominantSet 𝒯₂ → 𝒯₁ = 𝒯₂) ∧
    (¬ ∃ recover : Set (Fin 2) → AnswerTrajectory (Fin 2) 2,
      ∀ 𝒯 : AnswerTrajectory (Fin 2) 2, recover (endpointDominantSet 𝒯) = 𝒯) := by
  refine ⟨fun _ _ h ↦ endpointDominantSet_deterministic h, ?_, ?_⟩
  · intro hall
    obtain ⟨𝒯₁, 𝒯₂, hne, heq⟩ := endpointDominantSet_not_injective
    exact hne (hall 𝒯₁ 𝒯₂ heq)
  · rintro ⟨recover, hrec⟩
    obtain ⟨𝒯₁, 𝒯₂, hne, heq⟩ := endpointDominantSet_not_injective
    exact hne (by rw [← hrec 𝒯₁, ← hrec 𝒯₂, heq])

/-- **Corollary 1 (strict refinement over entropy trajectories)**:
Equality of trajectories strictly refines equality of entropy trajectories, and for any discrete
answer space with $|\mathcal{A}| \ge 2$, there exists no recovery map reconstructing a trajectory
from its entropy trajectory alone. -/
theorem trajectory_strictly_finer_than_entropy :
    (∀ {𝒜 : Type*} {K : ℕ} (𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K),
      𝒯₁ = 𝒯₂ → entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂) ∧
    (∀ {𝒜 : Type*}, 2 ≤ ENat.card 𝒜 → ∀ K : ℕ,
      (¬ ∀ 𝒯₁ 𝒯₂ : AnswerTrajectory 𝒜 K,
        entropyTrajectory 𝒯₁ = entropyTrajectory 𝒯₂ → 𝒯₁ = 𝒯₂) ∧
      (¬ ∃ recover : (Fin (K + 1) → EReal) → AnswerTrajectory 𝒜 K,
        ∀ 𝒯 : AnswerTrajectory 𝒜 K, recover (entropyTrajectory 𝒯) = 𝒯)) := by
  refine ⟨fun _ _ h ↦ entropyTrajectory_deterministic h, fun hcard K ↦ ?_⟩
  obtain ⟨𝒯₁, 𝒯₂, hne, heq⟩ := entropyTrajectory_not_injective hcard K
  refine ⟨fun hall ↦ hne (hall 𝒯₁ 𝒯₂ heq), ?_⟩
  rintro ⟨recover, hrec⟩
  exact hne (by rw [← hrec 𝒯₁, ← hrec 𝒯₂, heq])

end NonIdentifiability

end Papers.arxiv_2609_09030
