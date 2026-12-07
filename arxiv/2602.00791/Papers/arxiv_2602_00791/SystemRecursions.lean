module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.LossDescentStep

/-!
# Coupled Linear-System Recursions and Loss Expansion (`Eqs. (13), (36), (38)–(40)`)

Coupled matrix-vector consensus inequality, explicit unrolling via transition-matrix products,
recursive global-loss bounds, and step-size monotonicity/constancy lemmas for `arXiv:2602.00791v1`.

## Main declarations

* `matProdLeft`: left-ordered matrix transition product `A (hi - 1) * ⋯ * A lo`.
* `consensusErrVec_step`: coupled consensus recursion `ς^(k+1) ≤ Ψ'^(k) ς^(k) + E[‖∇F‖²] γ'^(k) +
  ω'^(k)` (`Eq. (13)`).
* `consensusErrVec_explicit`: explicit unrolled consensus bound (`Eq. (36)`).
* `globalF_step_le`, `globalF_explicit`, `globalF_expanded`: one-step, summed, and expanded
  expected global-loss upper bounds (`Eqs. (38)–(40)`).
* `psiMatSharp_le_of_eta_le`, `constLR_scalars_eq`: monotonicity under step-size domination and
  invariance under constant step sizes (`Corollaries D.1–D.2`).

## Source correspondence

Corresponds to `example_paper.tex` (`Eq. (13)`) and
`appendix.tex` (`Eqs. (36), (38)–(40)`, Appendix D).

## Formalization Notes

* Uses repaired `Sharp` scalars from `MainLemmas` and `LossDescentStep`.
* In `consensusErrVec_explicit` and `globalF_expanded`, transition products use exact half-open
  ranges `[r + 1, s)` (`Ψ'^(s-1) ⋯ Ψ'^(r+1)`), avoiding an off-by-one boundary index in
  `appendix.tex` `Eqs. (36)` and `(40)` (which coincide with `Ψ^(s - 1 - r)` for constant step
  sizes).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section MatrixProducts

/-- Left-ordered matrix product `A (hi - 1) * ⋯ * A lo`, equal to `1` when `hi ≤ lo`. -/
@[expose]
def matProdLeft {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) (lo : ℕ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | hi + 1 => if hi + 1 ≤ lo then 1 else A hi * matProdLeft A lo hi

lemma matProdLeft_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) {lo hi : ℕ} (h : hi ≤ lo) : matProdLeft A lo hi = 1 := by
  cases hi with
  | zero => rfl
  | succ n => simp [matProdLeft, h]

@[simp] lemma matProdLeft_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) (k : ℕ) : matProdLeft A k k = 1 :=
  matProdLeft_of_le A le_rfl

lemma matProdLeft_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    matProdLeft A lo (hi + 1) = A hi * matProdLeft A lo hi := by
  simp [matProdLeft, show ¬ (hi + 1 ≤ lo) by omega]

lemma matProdLeft_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (lo hi : ℕ) : matProdLeft (fun _ ↦ C) lo hi = C ^ (hi - lo) := by
  induction hi with
  | zero => simp [matProdLeft]
  | succ hi ih =>
    by_cases h : hi + 1 ≤ lo
    · rw [matProdLeft_of_le _ h, Nat.sub_eq_zero_of_le h, pow_zero]
    · rw [matProdLeft_succ (fun _ ↦ C) (by omega), ih,
        show hi + 1 - lo = hi - lo + 1 by omega, pow_succ']

lemma matProdLeft_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} (hA : ∀ t i j, 0 ≤ A t i j) (lo hi : ℕ) :
    ∀ i j, 0 ≤ matProdLeft A lo hi i j := by
  induction hi with
  | zero =>
    intro i j
    simp only [matProdLeft, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ hi ih =>
    intro i j
    by_cases h : hi + 1 ≤ lo
    · rw [matProdLeft_of_le A h]
      simp only [Matrix.one_apply]
      split_ifs <;> norm_num
    · rw [matProdLeft_succ A (by omega), Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA hi i l) (ih l j)

private lemma mulVec_le_mulVec_of_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {u v : ι → ℝ} (huv : u ≤ v) :
    A *ᵥ u ≤ A *ᵥ v := fun i ↦
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hA i j)

private lemma dotProduct_le_dotProduct_of_nonneg {ι : Type*} [Fintype ι]
    {w u v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (huv : u ≤ v) : w ⬝ᵥ u ≤ w ⬝ᵥ v :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (huv i) (hw i)

private lemma mulVec_finsetSum {ι α : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (s : Finset α) (f : α → ι → ℝ) :
    A *ᵥ ∑ a ∈ s, f a = ∑ a ∈ s, A *ᵥ f a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

end MatrixProducts

section SystemUnrolling

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Coupled consensus inequality `ς^(k+1) ≤ Ψ'^(k) ς^(k) + E[‖∇F(x̄^(k))‖²] γ'^(k) + ω'^(k)`
(`Eq. (13)` with repaired `Sharp` coefficients). -/
theorem consensusErrVec_step (G : GradDiversity P) (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1)
    (hB : rhoTildeB S R_B < 1) (k : ℕ) :
    consensusErrVec S (k + 1) ≤
      psiMatSharp S R_A R_B k *ᵥ consensusErrVec S k +
        (∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) • gammaVecSharp G S R_A R_B k +
        omegaVecSharp G S R_A R_B k := by
  intro i
  fin_cases i
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.zero_eta, consensusErrVec_zero, consensusErrVec_one,
      psiMatSharp_zero_zero, psiMatSharp_zero_one, gammaVecSharp_zero, omegaVecSharp_zero]
    linarith [modelConsensus_step S G R_A hA k]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.mk_one, consensusErrVec_zero, consensusErrVec_one,
      psiMatSharp_one_zero, psiMatSharp_one_one, gammaVecSharp_one, omegaVecSharp_one]
    linarith [trackingConsensus_step S G R_A R_B hA hB k]

private lemma linear_recurrence_unroll {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e b : ℕ → ι → ℝ) (A : ℕ → Matrix ι ι ℝ) (hA : ∀ t i j, 0 ≤ A t i j)
    (hstep : ∀ t, e (t + 1) ≤ A t *ᵥ e t + b t) (k : ℕ) :
    e k ≤ matProdLeft A 0 k *ᵥ e 0 + ∑ r ∈ Finset.range k, matProdLeft A (r + 1) k *ᵥ b r := by
  induction k with
  | zero => simp [matProdLeft_of_le]
  | succ k ih =>
    have hm := mulVec_le_mulVec_of_nonneg (hA k) ih
    have h1 : e (k + 1) ≤ A k *ᵥ (matProdLeft A 0 k *ᵥ e 0 +
        ∑ r ∈ Finset.range k, matProdLeft A (r + 1) k *ᵥ b r) + b k :=
      (hstep k).trans (add_le_add hm le_rfl)
    have hrew : A k *ᵥ (matProdLeft A 0 k *ᵥ e 0 +
          ∑ r ∈ Finset.range k, matProdLeft A (r + 1) k *ᵥ b r) + b k =
        matProdLeft A 0 (k + 1) *ᵥ e 0 +
          ∑ r ∈ Finset.range (k + 1), matProdLeft A (r + 1) (k + 1) *ᵥ b r := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← matProdLeft_succ A (Nat.zero_le k),
        mulVec_finsetSum, Finset.sum_range_succ, matProdLeft_self, Matrix.one_mulVec,
        add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Matrix.mulVec_mulVec, ← matProdLeft_succ A (Finset.mem_range.mp hr)]
    exact h1.trans_eq hrew

/-- Explicit unrolled consensus error bound (`Eq. (36)`). -/
theorem consensusErrVec_explicit (G : GradDiversity P) (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1)
    (hB : rhoTildeB S R_B < 1) (k : ℕ) :
    consensusErrVec S k ≤
      matProdLeft (psiMatSharp S R_A R_B) 0 k *ᵥ consensusErrVec S 0 +
        ∑ r ∈ Finset.range k, matProdLeft (psiMatSharp S R_A R_B) (r + 1) k *ᵥ
          ((∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) • gammaVecSharp G S R_A R_B r +
            omegaVecSharp G S R_A R_B r) :=
  linear_recurrence_unroll (consensusErrVec S)
    (fun r ↦ (∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) • gammaVecSharp G S R_A R_B r +
      omegaVecSharp G S R_A R_B r)
    (psiMatSharp S R_A R_B) (fun t ↦ psiMatSharp_nonneg S R_A R_B hA hB t)
    (fun t ↦ (consensusErrVec_step S G R_A R_B hA hB t).trans_eq (add_assoc _ _ _)) k

lemma xBar_zero (ω : Ω) : xBar S 0 ω = weightedAvg (phiHat S) S.x₀ := by
  simp only [xBar_def, S.X_zero, weightedAvg_def]

lemma integral_globalF_xBar_zero :
    ∫ ω, globalF P (xBar S 0 ω) ∂μ = globalF P (weightedAvg (phiHat S) S.x₀) := by
  have _ := S.prob
  simp_rw [xBar_zero]
  rw [integral_const, probReal_univ, one_smul]

lemma consensusErrVec_zero_zero_eq :
    consensusErrVec S 0 0 =
      weightedRowNormSq (phiHat S) (fun i ↦ S.x₀ i - weightedAvg (phiHat S) S.x₀) := by
  have _ := S.prob
  simp only [consensusErrVec_zero, S.X_zero, xBar_zero]
  rw [integral_const, probReal_univ, one_smul]

/-- One-step global loss inequality in consensus-vector form (`Eq. (38)`). -/
theorem globalF_step_le (G : GradDiversity P) (R_B : Matrix.DirectedRouting M.B) (k : ℕ) :
    ∫ ω, globalF P (xBar S (k + 1) ω) ∂μ ≤
      ∫ ω, globalF P (xBar S k ω) ∂μ -
        gamma0Sharp G S k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        psi0VecSharp S R_B k ⬝ᵥ consensusErrVec S k + omega0Sharp G S k := by
  have h := lossDescent_step S G R_B k
  have hdot : psi0VecSharp S R_B k ⬝ᵥ consensusErrVec S k =
      psi01Sharp S k * ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        psi02Sharp S R_B k * ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ := by
    simp only [dotProduct, Fin.sum_univ_two, psi0VecSharp_zero, psi0VecSharp_one,
      consensusErrVec_zero, consensusErrVec_one]
  linarith

/-- Summed explicit global loss bound (`Eq. (39)`). -/
theorem globalF_explicit (G : GradDiversity P) (R_B : Matrix.DirectedRouting M.B) (k : ℕ) :
    ∫ ω, globalF P (xBar S (k + 1) ω) ∂μ ≤
      globalF P (weightedAvg (phiHat S) S.x₀) -
        ∑ r ∈ Finset.range (k + 1),
          gamma0Sharp G S r * ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ +
        ∑ r ∈ Finset.range (k + 1), psi0VecSharp S R_B r ⬝ᵥ consensusErrVec S r +
        ∑ r ∈ Finset.range (k + 1), omega0Sharp G S r := by
  induction k with
  | zero =>
    have h := globalF_step_le S G R_B 0
    rw [integral_globalF_xBar_zero S] at h
    simpa [Finset.range_one] using h
  | succ k ih =>
    have h := globalF_step_le S G R_B (k + 1)
    rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1),
      Finset.sum_range_succ _ (k + 1)]
    linarith

private lemma sum_dotProduct_matProdLeft_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ℕ → ι → ℝ) (A : ℕ → Matrix ι ι ℝ) (b : ℕ → ι → ℝ) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), u s ⬝ᵥ (∑ r ∈ Finset.range s, matProdLeft A (r + 1) s *ᵥ b r) =
      ∑ r ∈ Finset.range k,
        (∑ s ∈ Finset.Icc (r + 1) k, (u s ᵥ* matProdLeft A (r + 1) s)) ⬝ᵥ b r := by
  simp_rw [dotProduct_sum, Matrix.dotProduct_mulVec, sum_dotProduct]
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty]
  | succ k ih =>
    have hsplit : ∑ r ∈ Finset.range k,
        ∑ s ∈ Finset.Icc (r + 1) (k + 1), (u s ᵥ* matProdLeft A (r + 1) s) ⬝ᵥ b r =
        (∑ r ∈ Finset.range k,
          ∑ s ∈ Finset.Icc (r + 1) k, (u s ᵥ* matProdLeft A (r + 1) s) ⬝ᵥ b r) +
        ∑ r ∈ Finset.range k, (u (k + 1) ᵥ* matProdLeft A (r + 1) (k + 1)) ⬝ᵥ b r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r + 1 ≤ k + 1 := by
        have := Finset.mem_range.mp hr
        omega
      rw [Finset.sum_Icc_succ_top hrk]
    have hlast : ∑ s ∈ Finset.Icc (k + 1) (k + 1),
        (u s ᵥ* matProdLeft A (k + 1) s) ⬝ᵥ b k =
        (u (k + 1) ᵥ* matProdLeft A (k + 1) (k + 1)) ⬝ᵥ b k := by
      rw [Finset.Icc_self, Finset.sum_singleton]
    calc ∑ s ∈ Finset.range (k + 1 + 1), ∑ r ∈ Finset.range s,
            (u s ᵥ* matProdLeft A (r + 1) s) ⬝ᵥ b r
        = (∑ s ∈ Finset.range (k + 1), ∑ r ∈ Finset.range s,
              (u s ᵥ* matProdLeft A (r + 1) s) ⬝ᵥ b r) +
            ∑ r ∈ Finset.range (k + 1),
              (u (k + 1) ᵥ* matProdLeft A (r + 1) (k + 1)) ⬝ᵥ b r :=
          Finset.sum_range_succ _ (k + 1)
      _ = (∑ r ∈ Finset.range k, ∑ s ∈ Finset.Icc (r + 1) k,
              (u s ᵥ* matProdLeft A (r + 1) s) ⬝ᵥ b r) +
            ((∑ r ∈ Finset.range k,
                (u (k + 1) ᵥ* matProdLeft A (r + 1) (k + 1)) ⬝ᵥ b r) +
              (u (k + 1) ᵥ* matProdLeft A (k + 1) (k + 1)) ⬝ᵥ b k) := by
          rw [ih, Finset.sum_range_succ
            (fun r ↦ (u (k + 1) ᵥ* matProdLeft A (r + 1) (k + 1)) ⬝ᵥ b r) k]
      _ = (∑ r ∈ Finset.range k, ∑ s ∈ Finset.Icc (r + 1) (k + 1),
              (u s ᵥ* matProdLeft A (r + 1) s) ⬝ᵥ b r) +
            ∑ s ∈ Finset.Icc (k + 1) (k + 1),
              (u s ᵥ* matProdLeft A (k + 1) s) ⬝ᵥ b k := by
          rw [hsplit, hlast]; ring
      _ = ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.Icc (r + 1) (k + 1),
            (u s ᵥ* matProdLeft A (r + 1) s) ⬝ᵥ b r :=
          (Finset.sum_range_succ (fun r ↦ ∑ s ∈ Finset.Icc (r + 1) (k + 1),
            (u s ᵥ* matProdLeft A (r + 1) s) ⬝ᵥ b r) k).symm

/-- Expanded expected global loss bound (`Eq. (40)`), separating the step-`k` gradient term and
unrolling all consensus error terms back to `ς^(0)`. -/
theorem globalF_expanded (G : GradDiversity P) (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1)
    (hB : rhoTildeB S R_B < 1) (k : ℕ) :
    ∫ ω, globalF P (xBar S (k + 1) ω) ∂μ ≤
      globalF P (weightedAvg (phiHat S) S.x₀) -
        gamma0Sharp G S k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ -
        ∑ r ∈ Finset.range k,
          (gamma0Sharp G S r -
            (∑ s ∈ Finset.Icc (r + 1) k,
              psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
              gammaVecSharp G S R_A R_B r) *
            ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ +
        (∑ s ∈ Finset.range (k + 1),
          psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) 0 s) ⬝ᵥ
          consensusErrVec S 0 +
        ∑ r ∈ Finset.range k,
          (∑ s ∈ Finset.Icc (r + 1) k,
            psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
            omegaVecSharp G S R_A R_B r +
        ∑ r ∈ Finset.range (k + 1), omega0Sharp G S r := by
  have hexp := globalF_explicit S G R_B k
  have hsum_err : ∑ s ∈ Finset.range (k + 1), psi0VecSharp S R_B s ⬝ᵥ consensusErrVec S s ≤
      (∑ s ∈ Finset.range (k + 1),
        psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) 0 s) ⬝ᵥ
        consensusErrVec S 0 +
      ∑ r ∈ Finset.range k,
        (∑ s ∈ Finset.Icc (r + 1) k,
          psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
          ((∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) • gammaVecSharp G S R_A R_B r +
            omegaVecSharp G S R_A R_B r) := by
    calc ∑ s ∈ Finset.range (k + 1), psi0VecSharp S R_B s ⬝ᵥ consensusErrVec S s
        ≤ ∑ s ∈ Finset.range (k + 1), psi0VecSharp S R_B s ⬝ᵥ
            (matProdLeft (psiMatSharp S R_A R_B) 0 s *ᵥ consensusErrVec S 0 +
              ∑ r ∈ Finset.range s, matProdLeft (psiMatSharp S R_A R_B) (r + 1) s *ᵥ
                ((∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) • gammaVecSharp G S R_A R_B r +
                  omegaVecSharp G S R_A R_B r)) :=
          Finset.sum_le_sum fun s _ ↦ dotProduct_le_dotProduct_of_nonneg
            (psi0VecSharp_nonneg S R_B s) (consensusErrVec_explicit S G R_A R_B hA hB s)
      _ = (∑ s ∈ Finset.range (k + 1),
              (psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) 0 s)) ⬝ᵥ
              consensusErrVec S 0 +
            ∑ s ∈ Finset.range (k + 1), psi0VecSharp S R_B s ⬝ᵥ
              (∑ r ∈ Finset.range s, matProdLeft (psiMatSharp S R_A R_B) (r + 1) s *ᵥ
                ((∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) • gammaVecSharp G S R_A R_B r +
                  omegaVecSharp G S R_A R_B r)) := by
          simp_rw [dotProduct_add, Finset.sum_add_distrib, Matrix.dotProduct_mulVec,
            ← sum_dotProduct]
      _ = _ := by
          congr 1
          exact sum_dotProduct_matProdLeft_swap (psi0VecSharp S R_B) (psiMatSharp S R_A R_B)
            (fun r ↦ (∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) • gammaVecSharp G S R_A R_B r +
              omegaVecSharp G S R_A R_B r) k
  have hsplit_g : ∑ r ∈ Finset.range (k + 1),
        gamma0Sharp G S r * ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ =
      (∑ r ∈ Finset.range k, gamma0Sharp G S r * ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) +
        gamma0Sharp G S k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ :=
    Finset.sum_range_succ _ k
  have hsplit_r : ∑ r ∈ Finset.range k,
        (∑ s ∈ Finset.Icc (r + 1) k,
          psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
          ((∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) • gammaVecSharp G S R_A R_B r +
            omegaVecSharp G S R_A R_B r) =
      (∑ r ∈ Finset.range k,
        ((∑ s ∈ Finset.Icc (r + 1) k,
          psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
            gammaVecSharp G S R_A R_B r) *
          ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) +
        ∑ r ∈ Finset.range k,
          (∑ s ∈ Finset.Icc (r + 1) k,
            psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
            omegaVecSharp G S R_A R_B r := by
    simp_rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hcomb_g :
      (∑ r ∈ Finset.range k, gamma0Sharp G S r * ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) -
        (∑ r ∈ Finset.range k,
          ((∑ s ∈ Finset.Icc (r + 1) k,
            psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
              gammaVecSharp G S R_A R_B r) *
            ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) =
      ∑ r ∈ Finset.range k,
        (gamma0Sharp G S r -
          (∑ s ∈ Finset.Icc (r + 1) k,
            psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
            gammaVecSharp G S R_A R_B r) *
          ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  linarith

end SystemUnrolling

section StepSizeMonotonicityAndConstancy

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

lemma maxEta_le_of_eta_le {j k : ℕ} (hη : ∀ i, S.η k i ≤ S.η j i) :
    maxEta S k ≤ maxEta S j := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  rw [maxEta_def, maxEta_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    (hη i).trans (Matrix.le_maxVecEntry (S.η j) i)

lemma maxPhiEta_le_of_eta_le {j k : ℕ} (hη : ∀ i, S.η k i ≤ S.η j i) :
    maxPhiEta S k ≤ maxPhiEta S j := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  rw [maxPhiEta_def, maxPhiEta_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    (mul_le_mul_of_nonneg_left (hη i) (phiHat_pos S i).le).trans
      (Matrix.le_maxVecEntry (fun l ↦ phiHat S l * S.η j l) i)

lemma psi11_le_of_eta_le (R_A : Matrix.DirectedRouting M.A) (hA : rhoTildeA S R_A < 1)
    {j k : ℕ} (hη : maxEta S k ≤ maxEta S j) : psi11 S R_A k ≤ psi11 S R_A j := by
  rw [psi11_def, psi11_def]
  have hk1 := (kappa1_pos S).le
  have hk6 := (kappa6_pos S R_A hA).le
  have hk3 := (kappa3_pos S).le
  have hsq : maxEta S k ^ 2 ≤ maxEta S j ^ 2 :=
    pow_le_pow_left₀ (maxEta_nonneg S k) hη 2
  gcongr

lemma psi12_le_of_eta_le (R_A : Matrix.DirectedRouting M.A) (hA : rhoTildeA S R_A < 1)
    {j k : ℕ} (hη : maxEta S k ≤ maxEta S j) : psi12 S R_A k ≤ psi12 S R_A j := by
  rw [psi12_def, psi12_def]
  have hk6 := (kappa6_pos S R_A hA).le
  have hk3 := (kappa3_pos S).le
  have hsq : maxEta S k ^ 2 ≤ maxEta S j ^ 2 :=
    pow_le_pow_left₀ (maxEta_nonneg S k) hη 2
  gcongr

lemma psi21_le_of_eta_le (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {j k : ℕ} (hη : maxEta S k ≤ maxEta S j) : psi21 G S R_A R_B k ≤ psi21 G S R_A R_B j := by
  rw [psi21_def, psi21_def]
  have hk7 := (kappa7_pos S R_B hB).le
  have hk4 := (kappa4_pos S).le
  have hk5 := (kappa5_pos G S).le
  have hk3 := (kappa3_pos S).le
  have hk1 := (kappa1_pos S).le
  have hp11 := psi11_le_of_eta_le S R_A hA hη
  have hsq : maxEta S k ^ 2 ≤ maxEta S j ^ 2 :=
    pow_le_pow_left₀ (maxEta_nonneg S k) hη 2
  gcongr

lemma psi22_le_of_eta_le (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {j k : ℕ} (hη : maxEta S k ≤ maxEta S j) : psi22 G S R_A R_B k ≤ psi22 G S R_A R_B j := by
  rw [psi22_def, psi22_def]
  have hk7 := (kappa7_pos S R_B hB).le
  have hk4 := (kappa4_pos S).le
  have hk5 := (kappa5_pos G S).le
  have hk3 := (kappa3_pos S).le
  have hp12 := psi12_le_of_eta_le S R_A hA hη
  have hsq : maxEta S k ^ 2 ≤ maxEta S j ^ 2 :=
    pow_le_pow_left₀ (maxEta_nonneg S k) hη 2
  gcongr

lemma psi21Sharp_le_of_eta_le (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1)
    (hB : rhoTildeB S R_B < 1) {j k : ℕ} (hη : maxEta S k ≤ maxEta S j) :
    psi21Sharp S R_A R_B k ≤ psi21Sharp S R_A R_B j := by
  rw [psi21Sharp_def, psi21Sharp_def]
  have hk7 := (kappa7Sharp_pos S R_B hB).le
  have hk4 := (kappa4Sharp_pos S).le
  have hk5 := (kappa5Sharp_pos S).le
  have hk3 := (kappa3_pos S).le
  have hk1 := (kappa1_pos S).le
  have hp11 := psi11_le_of_eta_le S R_A hA hη
  have hsq : maxEta S k ^ 2 ≤ maxEta S j ^ 2 :=
    pow_le_pow_left₀ (maxEta_nonneg S k) hη 2
  gcongr

lemma psi22Sharp_le_of_eta_le (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1)
    (hB : rhoTildeB S R_B < 1) {j k : ℕ} (hη : maxEta S k ≤ maxEta S j) :
    psi22Sharp S R_A R_B k ≤ psi22Sharp S R_A R_B j := by
  rw [psi22Sharp_def, psi22Sharp_def]
  have hk7 := (kappa7Sharp_pos S R_B hB).le
  have hk4 := (kappa4Sharp_pos S).le
  have hk5 := (kappa5Sharp_pos S).le
  have hk3 := (kappa3_pos S).le
  have hp12 := psi12_le_of_eta_le S R_A hA hη
  have hsq : maxEta S k ^ 2 ≤ maxEta S j ^ 2 :=
    pow_le_pow_left₀ (maxEta_nonneg S k) hη 2
  gcongr

lemma psiMat_le_of_eta_le (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {j k : ℕ} (hη : maxEta S k ≤ maxEta S j) :
    ∀ a b : Fin 2, psiMat G S R_A R_B k a b ≤ psiMat G S R_A R_B j a b := fun a b ↦ by
  fin_cases a <;> fin_cases b
  · exact psi11_le_of_eta_le S R_A hA hη
  · exact psi12_le_of_eta_le S R_A hA hη
  · exact psi21_le_of_eta_le G S R_A R_B hA hB hη
  · exact psi22_le_of_eta_le G S R_A R_B hA hB hη

lemma psiMatSharp_le_of_eta_le (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1)
    (hB : rhoTildeB S R_B < 1) {j k : ℕ} (hη : maxEta S k ≤ maxEta S j) :
    ∀ a b : Fin 2, psiMatSharp S R_A R_B k a b ≤ psiMatSharp S R_A R_B j a b := fun a b ↦ by
  fin_cases a <;> fin_cases b
  · exact psi11_le_of_eta_le S R_A hA hη
  · exact psi12_le_of_eta_le S R_A hA hη
  · exact psi21Sharp_le_of_eta_le S R_A R_B hA hB hη
  · exact psi22Sharp_le_of_eta_le S R_A R_B hA hB hη

lemma eta_le_zero_of_antitone (hanti : ∀ k i, S.η (k + 1) i ≤ S.η k i) (k : ℕ) (i : Fin m) :
    S.η k i ≤ S.η 0 i := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (hanti k i).trans ih

/-- Under constant learning rates `η_i^(k) = η_i^(0)`, all transition matrices and scalar
coefficients of `Lemmas C.1–C.3` are independent of `k` (`Corollary D.2` scalar invariance). -/
theorem constLR_scalars_eq (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)
    (hconst : ∀ k i, S.η k i = S.η 0 i) (k : ℕ) :
    maxEta S k = maxEta S 0 ∧
      maxPhiEta S k = maxPhiEta S 0 ∧
      psiMat G S R_A R_B k = psiMat G S R_A R_B 0 ∧
      psiMatSharp S R_A R_B k = psiMatSharp S R_A R_B 0 ∧
      gammaVec G S R_A R_B k = gammaVec G S R_A R_B 0 ∧
      gammaVecSharp G S R_A R_B k = gammaVecSharp G S R_A R_B 0 ∧
      omegaVec G S R_A R_B k = omegaVec G S R_A R_B 0 ∧
      omegaVecSharp G S R_A R_B k = omegaVecSharp G S R_A R_B 0 ∧
      psi0Vec S R_B k = psi0Vec S R_B 0 ∧
      psi0VecSharp S R_B k = psi0VecSharp S R_B 0 ∧
      gamma0 G S k = gamma0 G S 0 ∧
      gamma0Sharp G S k = gamma0Sharp G S 0 ∧
      omega0 G S k = omega0 G S 0 ∧
      omega0Sharp G S k = omega0Sharp G S 0 := by
  have heta : S.η k = S.η 0 := funext (hconst k)
  have hme : maxEta S k = maxEta S 0 := by simp only [maxEta_def, heta]
  have hmpe : maxPhiEta S k = maxPhiEta S 0 := by simp only [maxPhiEta_def, heta]
  have hp11 : psi11 S R_A k = psi11 S R_A 0 := by simp only [psi11_def, hme]
  have hp12 : psi12 S R_A k = psi12 S R_A 0 := by simp only [psi12_def, hme]
  have hg1 : gamma1 G S R_A k = gamma1 G S R_A 0 := by simp only [gamma1_def, hme]
  have ho1 : omega1 G S R_A k = omega1 G S R_A 0 := by simp only [omega1_def, hme]
  have hp21 : psi21 G S R_A R_B k = psi21 G S R_A R_B 0 := by
    simp only [psi21_def, hp11, hme]
  have hp21s : psi21Sharp S R_A R_B k = psi21Sharp S R_A R_B 0 := by
    simp only [psi21Sharp_def, hp11, hme]
  have hp22 : psi22 G S R_A R_B k = psi22 G S R_A R_B 0 := by
    simp only [psi22_def, hp12, hme]
  have hp22s : psi22Sharp S R_A R_B k = psi22Sharp S R_A R_B 0 := by
    simp only [psi22Sharp_def, hp12, hme]
  have hg2 : gamma2 G S R_A R_B k = gamma2 G S R_A R_B 0 := by
    simp only [gamma2_def, hg1, hme]
  have hg2s : gamma2Sharp G S R_A R_B k = gamma2Sharp G S R_A R_B 0 := by
    simp only [gamma2Sharp_def, hg1, hme]
  have ho2 : omega2 G S R_A R_B k = omega2 G S R_A R_B 0 := by
    simp only [omega2_def, ho1, hme]
  have ho2s : omega2Sharp G S R_A R_B k = omega2Sharp G S R_A R_B 0 := by
    simp only [omega2Sharp_def, ho1, hme]
  have hp01 : psi01 S k = psi01 S 0 := by simp only [psi01_def, hme]
  have hp01s : psi01Sharp S k = psi01Sharp S 0 := by simp only [psi01Sharp_def, hmpe, hme]
  have hp02 : psi02 S R_B k = psi02 S R_B 0 := by simp only [psi02_def, hme]
  have hp02s : psi02Sharp S R_B k = psi02Sharp S R_B 0 := by simp only [psi02Sharp_def, hmpe, hme]
  have hg0 : gamma0 G S k = gamma0 G S 0 := by simp only [gamma0_def, hconst k]
  have hg0s : gamma0Sharp G S k = gamma0Sharp G S 0 := by
    simp only [gamma0Sharp_def, hconst k, hmpe, hme]
  have ho0 : omega0 G S k = omega0 G S 0 := by simp only [omega0_def, hconst k]
  have ho0s : omega0Sharp G S k = omega0Sharp G S 0 := by
    simp only [omega0Sharp_def, hmpe, hme]
  refine ⟨hme, hmpe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg0, hg0s, ho0, ho0s⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [hp11, hp12, hp21, hp22]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [hp11, hp12, hp21s, hp22s]
  · ext a; fin_cases a <;> simp [hg1, hg2]
  · ext a; fin_cases a <;> simp [hg1, hg2s]
  · ext a; fin_cases a <;> simp [ho1, ho2]
  · ext a; fin_cases a <;> simp [ho1, ho2s]
  · ext a; fin_cases a <;> simp [hp01, hp02]
  · ext a; fin_cases a <;> simp [hp01s, hp02s]

end StepSizeMonotonicityAndConstancy

end

end Papers.arxiv_2602_00791
