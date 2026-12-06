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

public import Papers.arxiv_2605_10671.SSPOperators

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Trajectory Series, Summability, and Fixed-Point Characterization for SSP MDPs

Formalization of the trajectory-series / substochastic-matrix bridge, geometric summability of
expected total rewards and cost series under proper policies, and the Bellman fixed-point
characterization `widetilde{H}^π(Q^π) = Q^π` and uniqueness for stochastic shortest path MDPs.

## Main declarations

- `sspPolicyTransition_iterate_reward_eq_sspQTerm`, `abs_sspQTerm_succ_le`: trajectory-series and
  iterated-operator bridge.
- `summable_sspQTerm`, `tendsto_sum_sspQTerm`, `sspVTerm_eq_sum_sspQTerm`, `tendsto_sum_sspVTerm`:
  summability and partial-sum convergence under `IsSSP` and `IsProper`.
- `sspCostSeries_eq_tsum_ofReal`, `sspCostSeries_ne_top_iff_summable`,
  `sspQFunc_eq_neg_toReal_sspCostSeries`, `sspQFunc_le_zero`: cost-series equivalence and
  nonpositivity.
- `tendsto_sspPolicyTransition_iterate_zero`, `sspBellmanQ_sspQFunc`, `sspQFunc_unique`:
  fixed-point existence and uniqueness for `widetilde{H}^π(Q) = Q`.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2605.10671v1`):
- Appendix D: finiteness of expected total reward, equivalence of cost series and `Q^π`, and
  unique characterization of `Q^π` as the fixed point of `widetilde{H}^π` under `IsProper`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_10671

section Helpers
private lemma sum_pmf_mul_const {ι : Type*} [Fintype ι] (p : PMF ι) (c : ℝ) :
    ∑ i : ι, (p i).toReal * c = c := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma abs_sum_pmf_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, |f i| ≤ C) : |∑ i : ι, (p i).toReal * f i| ≤ C :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg).trans_eq
    (sum_pmf_mul_const p C)

private lemma pi_norm_q_le_iff {α β : Type*} [Fintype α] [Fintype β] {c : ℝ} (hc : 0 ≤ c)
    (Q : α → β → ℝ) : ‖Q‖ ≤ c ↔ ∀ s a, |Q s a| ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  exact forall_congr' fun _ ↦ by rw [pi_norm_le_iff_of_nonneg hc]; simp [Real.norm_eq_abs]

private lemma abs_q_le_pi_norm {α β : Type*} [Fintype α] [Fintype β] (Q : α → β → ℝ)
    (s : α) (a : β) : |Q s a| ≤ ‖Q‖ :=
  (pi_norm_q_le_iff (norm_nonneg Q) Q).mp le_rfl s a

private lemma sum_nonTerm_eq_sum_of_tm_zero {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {s_tm : S₀} {f : S₀ → ℝ} (htm : f s_tm = 0) :
    ∑ c : NonTerm S₀ s_tm, f c.1 = ∑ c : S₀, f c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : S₀ ↦ x ≠ s_tm) f]
  have hz : ∑ c : {x : S₀ // ¬x ≠ s_tm}, f c.1 = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by rw [not_not.mp c.2, htm]
  rw [hz, add_zero]

private lemma sum_nonTerm_le_sum {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {s_tm : S₀} {f : S₀ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ c : NonTerm S₀ s_tm, f c.1 ≤ ∑ c : S₀, f c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : S₀ ↦ x ≠ s_tm) f]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ hf c.1)

private lemma sum_nonTerm_prob_le_one {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀]
    (s_tm : S₀) (P : S₀ → A → PMF S₀) (s : S₀) (a : A) :
    ∑ s' : NonTerm S₀ s_tm, (P s a s'.1).toReal ≤ 1 :=
  (sum_nonTerm_le_sum fun _ ↦ ENNReal.toReal_nonneg).trans_eq (PMF.sum_toReal_eq_one (P s a))

private lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : ι) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (ih i u) (hM u j)

private lemma sum_range_mul_div_eq (n : ℕ) (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (M * n), f (k / n) = (n : ℝ) * ∑ m ∈ Finset.range M, f m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hc : ∑ x ∈ Finset.range n, f ((M * n + x) / n) = ∑ _x ∈ Finset.range n, f M :=
      Finset.sum_congr rfl fun x hx ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at hx
        · rw [add_comm, Nat.add_mul_div_right _ _ hn,
            Nat.div_eq_of_lt (Finset.mem_range.mp hx), zero_add]
    rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma summable_pow_div_of_nonneg_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {n : ℕ} (hn : 0 < n) : Summable (fun k : ℕ ↦ ρ ^ (k / n)) := by
  refine @summable_of_sum_range_le (fun k ↦ ρ ^ (k / n)) ((n : ℝ) * (1 - ρ)⁻¹)
    (fun k ↦ pow_nonneg hρ0 (k / n)) fun K ↦ ?_
  calc ∑ k ∈ Finset.range K, ρ ^ (k / n)
      ≤ ∑ k ∈ Finset.range (K * n), ρ ^ (k / n) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_mul_of_pos_right K hn)) fun _ _ _ ↦ pow_nonneg hρ0 _
    _ = (n : ℝ) * ∑ m ∈ Finset.range K, ρ ^ m := sum_range_mul_div_eq n (fun m ↦ ρ ^ m) K
    _ ≤ (n : ℝ) * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ0 K))
          (inv_nonneg.mpr (sub_pos.mpr hρ1).le)).trans_eq (one_mul _)) (Nat.cast_nonneg n)

private lemma tendsto_pow_div_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {n : ℕ} (hn : 0 < n) : Tendsto (fun k : ℕ ↦ ρ ^ (k / n)) atTop (𝓝 0) :=
  (summable_pow_div_of_nonneg_lt_one hρ0 hρ1 hn).tendsto_atTop_zero

private lemma kernel_pow_isMarkov {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (k : ℕ) : IsMarkovKernel (κ ^ k) := by
  induction k with
  | zero => rw [pow_zero]; change IsMarkovKernel Kernel.id; infer_instance
  | succ k _ => rw [pow_succ]; change IsMarkovKernel ((κ ^ k) ∘ₖ κ); infer_instance

private lemma kernel_pow_measure_ne_top {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (k : ℕ) (x : α) (E : Set α) : ((κ ^ k) x) E ≠ ⊤ := by
  have _ : IsMarkovKernel (κ ^ k) := kernel_pow_isMarkov κ k
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ E)).trans_eq measure_univ)
end Helpers

section QSeriesBridge
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

private lemma integral_eval_fintype_aux {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ]
    (k : ℕ) (f : α → ℝ) (hf : Measurable f) :
    ∫ x : ℕ → α, f (x k) ∂μ = ∑ y : α, ((μ.map (fun x ↦ x k)) {y}).toReal * f y := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable]
  have hint : Integrable f (μ.map (fun x ↦ x k)) := Integrable.of_finite
  rw [← setIntegral_univ,
    show (Set.univ : Set α) = ⋃ y ∈ (Finset.univ : Finset α), ({y} : Set α) by ext; simp,
    integral_biUnion_finset Finset.univ (fun y _ ↦ measurableSet_singleton y)
      (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h) (fun _ _ ↦ hint.integrableOn)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul]

private lemma sspSAKernel_pow_toReal_aux {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (π : NonTerm S₀ s_tm → PMF A)
    (mSA : MeasurableSpace (S₀ × A)) (msc : @MeasurableSingletonClass (S₀ × A) mSA)
    (m : ℕ) (s s' : NonTerm S₀ s_tm) (a a' : A) :
    (((@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) mSA mSA inferInstance msc
      (sspSAKernel s_tm P π) ^ (m + 1)) (s.1, a)) {(s'.1, a')}).toReal =
      (∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal * ((sspSubMatrix s_tm P π) ^ m) u s') *
        (π s' a').toReal := by
  let _mSA := mSA; let _msc := msc
  set κ := ProbabilityTheory.Kernel.ofPMF (sspSAKernel s_tm P π)
  induction m generalizing s' a' with
  | zero =>
    rw [pow_one, Kernel.ofPMF_apply_singleton, sspSAKernel_apply_nonTerm, ENNReal.toReal_mul]
    congr 1; simp [pow_zero, Matrix.one_apply]
  | succ m ih =>
    conv_lhs => rw [Kernel.pow_add_apply_singleton κ (m + 1) 1 (s.1, a) (s'.1, a'), pow_one]
    rw [tsum_fintype, ENNReal.toReal_sum]
    · rw [Fintype.sum_prod_type]
      have hsplit : ∑ x : S₀, ∑ b : A, ((κ ^ (m + 1)) (s.1, a) {(x, b)} *
            κ (x, b) {(s'.1, a')}).toReal =
          ∑ v : NonTerm S₀ s_tm, ∑ b : A, ((κ ^ (m + 1)) (s.1, a) {(v.1, b)} *
            κ (v.1, b) {(s'.1, a')}).toReal := by
        refine (sum_nonTerm_eq_sum_of_tm_zero (s_tm := s_tm) ?_).symm
        exact Finset.sum_eq_zero fun b _ ↦ by
          rw [show κ (s_tm, b) {(s'.1, a')} = 0 by
            rw [Kernel.ofPMF_apply_singleton]; exact sspSAKernel_tm_nonTerm hSSP π b a' s']
          simp
      have hbody : ∀ (v : NonTerm S₀ s_tm) (b : A),
          ((κ ^ (m + 1)) (s.1, a) {(v.1, b)} * κ (v.1, b) {(s'.1, a')}).toReal =
            (∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal * ((sspSubMatrix s_tm P π) ^ m) u v) *
              ((π v b).toReal * (P v.1 b s'.1).toReal) * (π s' a').toReal := fun v b ↦ by
        rw [ENNReal.toReal_mul, ih v b, Kernel.ofPMF_apply_singleton, sspSAKernel_apply_nonTerm,
          ENNReal.toReal_mul]; ring
      rw [hsplit]; simp_rw [hbody, ← Finset.sum_mul]; congr 1
      calc ∑ v : NonTerm S₀ s_tm, ∑ b : A,
            (∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal * ((sspSubMatrix s_tm P π) ^ m) u v) *
              ((π v b).toReal * (P v.1 b s'.1).toReal)
          = ∑ v : NonTerm S₀ s_tm,
              (∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal * ((sspSubMatrix s_tm P π) ^ m) u v) *
                sspSubMatrix s_tm P π v s' := Finset.sum_congr rfl fun v _ ↦ by
              rw [← Finset.mul_sum, sspSubMatrix_apply]
        _ = ∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal *
              ((sspSubMatrix s_tm P π) ^ (m + 1)) u s' := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ ↦ by rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    · exact fun p _ ↦ ENNReal.mul_ne_top (kernel_pow_measure_ne_top κ (m + 1) (s.1, a) {p})
        (measure_ne_top _ _)

omit [Fintype S₀] [Fintype A] in
private lemma sspQTerm_zero_aux [Finite S₀] [Finite A]
    (mSA : MeasurableSpace (S₀ × A)) (msc : @MeasurableSingletonClass (S₀ × A) mSA)
    {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) :
    @integral (ℕ → S₀ × A) ℝ _ _ (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ mSA))
      (@TauCeti.Probability.markovChainLaw (S₀ × A) mSA (@Measure.dirac (S₀ × A) mSA (s.1, a))
        (@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) mSA mSA inferInstance msc
          (sspSAKernel s_tm P π))
        (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (S₀ × A) (S₀ × A) mSA mSA
          inferInstance msc (sspSAKernel s_tm P π)))
      (fun x ↦ r (x 0).1 (x 0).2) = r s.1 a := by
  let _fS₀ : Fintype S₀ := Fintype.ofFinite S₀; let _fA : Fintype A := Fintype.ofFinite A
  let _mSA := mSA; let _msc := msc
  have hev := integral_eval_fintype_aux
    (TauCeti.Probability.markovChainLaw (Measure.dirac (s.1, a))
      (ProbabilityTheory.Kernel.ofPMF (sspSAKernel s_tm P π)))
    0 (fun p : S₀ × A ↦ r p.1 p.2) (measurable_of_countable _)
  rw [hev, TauCeti.Probability.markovChainLaw_map_eval_zero, Finset.sum_eq_single (s.1, a)]
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  · intro y _ hy; rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [hy.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

omit [Fintype S₀] [Fintype A] in
private lemma sspQTerm_zero [Finite S₀] [Finite A] {s_tm : S₀} {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) :
    sspQTerm s_tm P r π 0 s a = r s.1 a := by
  rw [sspQTerm_def, sspSALaw_def]
  exact sspQTerm_zero_aux ⊤ (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial) π s a

private lemma sspQTerm_succ_eq_aux
    (mSA : MeasurableSpace (S₀ × A)) (msc : @MeasurableSingletonClass (S₀ × A) mSA)
    {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (π : NonTerm S₀ s_tm → PMF A) (m : ℕ)
    (s : NonTerm S₀ s_tm) (a : A) :
    @integral (ℕ → S₀ × A) ℝ _ _ (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ mSA))
      (@TauCeti.Probability.markovChainLaw (S₀ × A) mSA (@Measure.dirac (S₀ × A) mSA (s.1, a))
        (@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) mSA mSA inferInstance msc
          (sspSAKernel s_tm P π))
        (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (S₀ × A) (S₀ × A) mSA mSA
          inferInstance msc (sspSAKernel s_tm P π)))
      (fun x ↦ r (x (m + 1)).1 (x (m + 1)).2) =
      ∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal *
        ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) u s' *
          ∑ a' : A, (π s' a').toReal * r s'.1 a' := by
  let _mSA := mSA; let _msc := msc
  set κ := ProbabilityTheory.Kernel.ofPMF (sspSAKernel s_tm P π)
  rw [integral_eval_fintype_aux (TauCeti.Probability.markovChainLaw (Measure.dirac (s.1, a)) κ)
    (m + 1) (fun p : S₀ × A ↦ r p.1 p.2) (measurable_of_countable _)]
  have hmap : ∀ y : S₀ × A,
      ((TauCeti.Probability.markovChainLaw (Measure.dirac (s.1, a)) κ).map
        (fun x ↦ x (m + 1))) {y} = ((κ ^ (m + 1)) (s.1, a)) {y} := fun y ↦ by
    rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
  simp_rw [hmap]; rw [Fintype.sum_prod_type]
  rw [(sum_nonTerm_eq_sum_of_tm_zero (s_tm := s_tm)
    (Finset.sum_eq_zero fun a' _ ↦ by simp [hSSP.reward_tm a'])).symm]
  have hterm : ∀ (s' : NonTerm S₀ s_tm) (a' : A),
      (((κ ^ (m + 1)) (s.1, a)) {(s'.1, a')}).toReal * r s'.1 a' =
      (∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal * ((sspSubMatrix s_tm P π) ^ m) u s') *
        ((π s' a').toReal * r s'.1 a') := fun s' a' ↦ by
    rw [sspSAKernel_pow_toReal_aux hSSP π mSA msc m s s' a a', mul_assoc]
  simp_rw [hterm]
  have hrow : ∀ s' : NonTerm S₀ s_tm,
      (∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal * ((sspSubMatrix s_tm P π) ^ m) u s') *
        (∑ a' : A, (π s' a').toReal * r s'.1 a') =
      ∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal *
        (((sspSubMatrix s_tm P π) ^ m) u s' * ∑ a' : A, (π s' a').toReal * r s'.1 a') :=
    fun s' ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  calc ∑ s' : NonTerm S₀ s_tm, ∑ a' : A,
        (∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal * ((sspSubMatrix s_tm P π) ^ m) u s') *
          ((π s' a').toReal * r s'.1 a')
      = ∑ s' : NonTerm S₀ s_tm,
          (∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal * ((sspSubMatrix s_tm P π) ^ m) u s') *
            ∑ a' : A, (π s' a').toReal * r s'.1 a' :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ s' : NonTerm S₀ s_tm, ∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal *
          (((sspSubMatrix s_tm P π) ^ m) u s' * ∑ a' : A, (π s' a').toReal * r s'.1 a') :=
        Finset.sum_congr rfl fun s' _ ↦ hrow s'
    _ = ∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal *
          ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) u s' *
            ∑ a' : A, (π s' a').toReal * r s'.1 a' := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sspQTerm_succ_eq {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (π : NonTerm S₀ s_tm → PMF A) (m : ℕ)
    (s : NonTerm S₀ s_tm) (a : A) :
    sspQTerm s_tm P r π (m + 1) s a =
      ∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal *
        ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) u s' *
          ∑ a' : A, (π s' a').toReal * r s'.1 a' := by
  rw [sspQTerm_def, sspSALaw_def]
  exact sspQTerm_succ_eq_aux ⊤ (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial)
    hSSP π m s a

/-- Under `IsSSP`, `sspQTerm s_tm P r π k` equals `(sspPolicyTransition s_tm P π)^[k] r`. -/
theorem sspPolicyTransition_iterate_reward_eq_sspQTerm {s_tm : S₀} {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r) (π : NonTerm S₀ s_tm → PMF A)
    (k : ℕ) (s : NonTerm S₀ s_tm) (a : A) :
    (sspPolicyTransition s_tm P π)^[k] (fun u b ↦ r u.1 b) s a = sspQTerm s_tm P r π k s a := by
  induction k generalizing s a with
  | zero => simp [sspQTerm_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', sspPolicyTransition_apply]; simp_rw [ih]
    rw [sspQTerm_succ_eq hSSP]
    cases k with
    | zero =>
      refine Finset.sum_congr rfl fun u _ ↦ congrArg _ ?_
      simp [pow_zero, Matrix.one_apply, sspQTerm_zero]
    | succ m =>
      simp_rw [sspQTerm_succ_eq hSSP]; refine Finset.sum_congr rfl fun u _ ↦ congrArg _ ?_
      have h1 : ∀ a' : A, (π u a').toReal *
          ∑ v : NonTerm S₀ s_tm, (P u.1 a' v.1).toReal *
            (∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) v s' *
              ∑ b : A, (π s' b).toReal * r s'.1 b) =
          ∑ v : NonTerm S₀ s_tm, ((π u a').toReal * (P u.1 a' v.1).toReal) *
            (∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) v s' *
              ∑ b : A, (π s' b).toReal * r s'.1 b) := fun a' ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : ∀ v : NonTerm S₀ s_tm, sspSubMatrix s_tm P π u v *
          ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) v s' *
            (∑ b : A, (π s' b).toReal * r s'.1 b) =
          ∑ s' : NonTerm S₀ s_tm,
            (sspSubMatrix s_tm P π u v * ((sspSubMatrix s_tm P π) ^ m) v s') *
              ∑ b : A, (π s' b).toReal * r s'.1 b := fun v ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      calc ∑ a' : A, (π u a').toReal * ∑ v : NonTerm S₀ s_tm, (P u.1 a' v.1).toReal *
            ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) v s' *
              ∑ b : A, (π s' b).toReal * r s'.1 b
          = ∑ v : NonTerm S₀ s_tm, sspSubMatrix s_tm P π u v *
              ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) v s' *
                ∑ b : A, (π s' b).toReal * r s'.1 b := by
            simp_rw [h1]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.sum_mul, sspSubMatrix_apply]
        _ = ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ (m + 1)) u s' *
              ∑ b : A, (π s' b).toReal * r s'.1 b := by
            simp_rw [h2]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s' _ ↦ by
              rw [← Finset.sum_mul, pow_succ', Matrix.mul_apply]

/-- Stage-`k` reward bound: under `IsSSP`, `|sspQTerm s_tm P r π (m + 1) s a|` is bounded by the
`m`-step survival sum. -/
lemma abs_sspQTerm_succ_le {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (π : NonTerm S₀ s_tm → PMF A) (m : ℕ)
    (s : NonTerm S₀ s_tm) (a : A) :
    |sspQTerm s_tm P r π (m + 1) s a| ≤
      ∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal *
        ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) u s' := by
  rw [sspQTerm_succ_eq hSSP]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s' _ ↦ ?_)) ENNReal.toReal_nonneg
  rw [abs_mul, abs_of_nonneg (matrix_pow_nonneg (sspSubMatrix_nonneg s_tm P π) m u s')]
  exact (mul_le_mul_of_nonneg_left
    (abs_sum_pmf_mul_le (π s') fun a' ↦ hSSP.abs_reward_le_one s'.1 a')
    (matrix_pow_nonneg (sspSubMatrix_nonneg s_tm P π) m u s')).trans_eq (mul_one _)
end QSeriesBridge

section QSeriesFinite
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Finite A]

/-- Under `IsSSP` and `IsProper`, `k ↦ sspQTerm s_tm P r π k s a` is summable. -/
theorem summable_sspQTerm {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r) {π : NonTerm S₀ s_tm → PMF A}
    (hπ : IsProper s_tm P π) (s : NonTerm S₀ s_tm) (a : A) :
    Summable fun k : ℕ ↦ sspQTerm s_tm P r π k s a := by
  let _fA : Fintype A := Fintype.ofFinite A
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hpow, _⟩ := sspSubMatrix_summable_of_isProper hπ
  set n := Fintype.card (NonTerm S₀ s_tm)
  refine (summable_nat_add_iff 1).mp (Summable.of_norm_bounded
    (summable_pow_div_of_nonneg_lt_one hρ0 hρ1 (Fintype.card_pos : 0 < n)) fun m ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |sspQTerm s_tm P r π (m + 1) s a|
      ≤ ∑ u : NonTerm S₀ s_tm, (P s.1 a u.1).toReal * ρ ^ (m / n) :=
        (abs_sspQTerm_succ_le hSSP π m s a).trans (Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hpow m u) ENNReal.toReal_nonneg)
    _ ≤ 1 * ρ ^ (m / n) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_nonTerm_prob_le_one s_tm P s.1 a) (pow_nonneg hρ0 _)
    _ = ρ ^ (m / n) := one_mul _

/-- Partial-sum convergence `∑_{k=0}^K sspQTerm k s a → sspQFunc s a`. -/
theorem tendsto_sum_sspQTerm {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r) {π : NonTerm S₀ s_tm → PMF A}
    (hπ : IsProper s_tm P π) (s : NonTerm S₀ s_tm) (a : A) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1), sspQTerm s_tm P r π k s a)
      atTop (𝓝 (sspQFunc s_tm P r π s a)) :=
  (summable_sspQTerm hSSP hπ s a).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
end QSeriesFinite

section QSeriesV
variable {S₀ A : Type*} [Finite S₀] [DecidableEq S₀] [Fintype A]

private lemma sspVTerm_eq_sum_sspQTerm_aux
    (mSA : MeasurableSpace (S₀ × A)) (msc : @MeasurableSingletonClass (S₀ × A) mSA)
    {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (π : NonTerm S₀ s_tm → PMF A) (k : ℕ) (s : NonTerm S₀ s_tm) :
    @integral (ℕ → S₀ × A) ℝ _ _ (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ mSA))
      (@TauCeti.Probability.markovChainLaw (S₀ × A) mSA
        (@PMF.toMeasure (S₀ × A) mSA ((π s).map fun a ↦ (s.1, a)))
        (@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) mSA mSA inferInstance msc
          (sspSAKernel s_tm P π))
        (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (S₀ × A) (S₀ × A) mSA mSA
          inferInstance msc (sspSAKernel s_tm P π)))
      (fun x ↦ r (x k).1 (x k).2) =
      ∑ a : A, (π s a).toReal *
        @integral (ℕ → S₀ × A) ℝ _ _ (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ mSA))
          (@TauCeti.Probability.markovChainLaw (S₀ × A) mSA (@Measure.dirac (S₀ × A) mSA (s.1, a))
            (@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) mSA mSA inferInstance msc
              (sspSAKernel s_tm P π))
            (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (S₀ × A) (S₀ × A) mSA mSA
              inferInstance msc (sspSAKernel s_tm P π)))
          (fun x ↦ r (x k).1 (x k).2) := by
  let _fS₀ : Fintype S₀ := Fintype.ofFinite S₀; let _mSA := mSA; let _msc := msc
  have hmeas : Measurable (fun p : S₀ × A ↦ r p.1 p.2) := measurable_of_countable _
  set κ := ProbabilityTheory.Kernel.ofPMF (sspSAKernel s_tm P π)
  set ν := ((π s).map fun a ↦ (s.1, a)).toMeasure
  change ∫ x : ℕ → S₀ × A, r (x k).1 (x k).2 ∂TauCeti.Probability.markovChainLaw ν κ =
    ∑ a : A, (π s a).toReal * ∫ x : ℕ → S₀ × A, r (x k).1 (x k).2
      ∂TauCeti.Probability.markovChainLaw (Measure.dirac (s.1, a)) κ
  have hlhs := integral_eval_fintype_aux (TauCeti.Probability.markovChainLaw ν κ) k _ hmeas
  have hrhs : ∀ a : A, ∫ x : ℕ → S₀ × A, r (x k).1 (x k).2
        ∂TauCeti.Probability.markovChainLaw (Measure.dirac (s.1, a)) κ =
      ∑ y : S₀ × A, (((κ ^ k) (s.1, a)) {y}).toReal * r y.1 y.2 := fun a ↦ by
    refine (integral_eval_fintype_aux _ k _ hmeas).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
  rw [hlhs]; simp_rw [hrhs]
  have hmarg : ∀ y : S₀ × A,
      (((TauCeti.Probability.markovChainLaw ν κ).map (fun x ↦ x k)) {y}).toReal =
        ∑ a : A, (π s a).toReal * (((κ ^ k) (s.1, a)) {y}).toReal := fun y ↦ by
    rw [Measure.markovChainLaw_map_eval, Measure.bind_apply (measurableSet_singleton y)
      (Kernel.aemeasurable _)]
    have hnu : ∀ p : S₀ × A, ν {p} = if p.1 = s.1 then π s p.2 else 0 := fun p ↦ by
      classical
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), PMF.map_apply,
        tsum_eq_single p.2]
      · simp [Prod.ext_iff, eq_comm]
      · intro b hb; simp [Prod.ext_iff, hb.symm]
    rw [lintegral_countable', tsum_fintype, ENNReal.toReal_sum]
    · rw [Fintype.sum_prod_type]; simp_rw [hnu]; rw [Finset.sum_eq_single s.1]
      · exact Finset.sum_congr rfl fun a _ ↦ by simp [ENNReal.toReal_mul, mul_comm]
      · intro x _ hx; exact Finset.sum_eq_zero fun a _ ↦ by simp [hx]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact fun p _ ↦ ENNReal.mul_ne_top (kernel_pow_measure_ne_top κ k p {y}) (measure_ne_top _ _)
  simp_rw [hmarg, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _

/-- Identity `sspVTerm s_tm P r π k s = ∑ a, π(a | s) * sspQTerm s_tm P r π k s a`. -/
lemma sspVTerm_eq_sum_sspQTerm (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (k : ℕ) (s : NonTerm S₀ s_tm) :
    sspVTerm s_tm P r π k s = ∑ a : A, (π s a).toReal * sspQTerm s_tm P r π k s a := by
  simp only [sspVTerm_def, sspQTerm_def, sspSALaw_def]
  exact sspVTerm_eq_sum_sspQTerm_aux ⊤
    (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial) π k s
end QSeriesV

section QSeriesVLim
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

/-- Partial-sum convergence `∑_{k=0}^K sspVTerm k s → sspVFunc s`. -/
theorem tendsto_sum_sspVTerm {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r) {π : NonTerm S₀ s_tm → PMF A}
    (hπ : IsProper s_tm P π) (s : NonTerm S₀ s_tm) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1), sspVTerm s_tm P r π k s)
      atTop (𝓝 (sspVFunc s_tm P r π s)) := by
  have hsum : ∑' k : ℕ, sspVTerm s_tm P r π k s = sspVFunc s_tm P r π s := by
    simp_rw [sspVTerm_eq_sum_sspQTerm, sspVFunc_apply, sspQFunc_apply]
    rw [Summable.tsum_finsetSum (fun a _ ↦ (summable_sspQTerm hSSP hπ s a).mul_left _)]
    exact Finset.sum_congr rfl fun a _ ↦ (summable_sspQTerm hSSP hπ s a).tsum_mul_left _
  have hsumm : Summable fun k : ℕ ↦ sspVTerm s_tm P r π k s := by
    simp_rw [sspVTerm_eq_sum_sspQTerm]
    exact summable_sum fun a _ ↦ (summable_sspQTerm hSSP hπ s a).mul_left _
  rw [← hsum]; exact hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
end QSeriesVLim

section QSeriesCost
variable {S₀ A : Type*} [Finite S₀] [DecidableEq S₀] [Finite A]

private lemma sspCostSeries_term_eq_ofReal_aux
    (mSA : MeasurableSpace (S₀ × A)) (msc : @MeasurableSingletonClass (S₀ × A) mSA)
    {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r)
    (π : NonTerm S₀ s_tm → PMF A) (k : ℕ) (s : NonTerm S₀ s_tm) (a : A) :
    @lintegral (ℕ → S₀ × A) (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ mSA))
      (@TauCeti.Probability.markovChainLaw (S₀ × A) mSA (@Measure.dirac (S₀ × A) mSA (s.1, a))
        (@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) mSA mSA inferInstance msc
          (sspSAKernel s_tm P π))
        (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (S₀ × A) (S₀ × A) mSA mSA
          inferInstance msc (sspSAKernel s_tm P π)))
      (fun x ↦ ENNReal.ofReal (-r (x k).1 (x k).2)) =
      ENNReal.ofReal (-@integral (ℕ → S₀ × A) ℝ _ _
        (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ mSA))
        (@TauCeti.Probability.markovChainLaw (S₀ × A) mSA (@Measure.dirac (S₀ × A) mSA (s.1, a))
          (@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) mSA mSA inferInstance msc
            (sspSAKernel s_tm P π))
          (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (S₀ × A) (S₀ × A) mSA mSA
            inferInstance msc (sspSAKernel s_tm P π)))
        (fun x ↦ r (x k).1 (x k).2)) := by
  let _mSA := mSA; let _msc := msc
  set μ := TauCeti.Probability.markovChainLaw (Measure.dirac (s.1, a))
    (ProbabilityTheory.Kernel.ofPMF (sspSAKernel s_tm P π))
  have hfmeas : Measurable (fun x : ℕ → S₀ × A ↦ -r (x k).1 (x k).2) :=
    (measurable_of_countable (fun p : S₀ × A ↦ -r p.1 p.2)).comp (measurable_pi_apply k)
  have hint : Integrable (fun x ↦ -r (x k).1 (x k).2) μ :=
    Integrable.of_bound hfmeas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_neg]; exact hSSP.abs_reward_le_one (x k).1 (x k).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ neg_nonneg.mpr (hSSP.reward_nonpos (x k).1 (x k).2)), integral_neg]

private lemma sspQTerm_nonpos_aux
    (mSA : MeasurableSpace (S₀ × A)) (msc : @MeasurableSingletonClass (S₀ × A) mSA)
    {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r)
    (π : NonTerm S₀ s_tm → PMF A) (k : ℕ) (s : NonTerm S₀ s_tm) (a : A) :
    @integral (ℕ → S₀ × A) ℝ _ _ (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ mSA))
      (@TauCeti.Probability.markovChainLaw (S₀ × A) mSA (@Measure.dirac (S₀ × A) mSA (s.1, a))
        (@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) mSA mSA inferInstance msc
          (sspSAKernel s_tm P π))
        (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (S₀ × A) (S₀ × A) mSA mSA
          inferInstance msc (sspSAKernel s_tm P π)))
      (fun x ↦ r (x k).1 (x k).2) ≤ 0 := by
  let _mSA := mSA; let _msc := msc
  exact integral_nonpos fun x ↦ hSSP.reward_nonpos (x k).1 (x k).2

/-- Termwise representation of `sspCostSeries` in terms of `sspQTerm`. -/
lemma sspCostSeries_eq_tsum_ofReal {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) :
    sspCostSeries s_tm P r π s a = ∑' k : ℕ, ENNReal.ofReal (-sspQTerm s_tm P r π k s a) := by
  simp only [sspCostSeries_def, sspQTerm_def, sspSALaw_def]
  exact tsum_congr fun k ↦ sspCostSeries_term_eq_ofReal_aux ⊤
    (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial) hSSP π k s a

/-- Under `IsSSP`, `sspCostSeries` is finite iff `k ↦ sspQTerm s_tm P r π k s a` is summable. -/
theorem sspCostSeries_ne_top_iff_summable {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) :
    sspCostSeries s_tm P r π s a ≠ ⊤ ↔ Summable (fun k : ℕ ↦ sspQTerm s_tm P r π k s a) := by
  rw [sspCostSeries_eq_tsum_ofReal hSSP]
  have hnonneg : ∀ k : ℕ, 0 ≤ -sspQTerm s_tm P r π k s a := fun k ↦ by
    rw [neg_nonneg, sspQTerm_def, sspSALaw_def]
    exact sspQTerm_nonpos_aux ⊤
      (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial) hSSP π k s a
  rw [← summable_neg_iff]
  refine ⟨fun hne ↦ @summable_of_sum_range_le _
      (∑' k : ℕ, ENNReal.ofReal (-sspQTerm s_tm P r π k s a)).toReal hnonneg fun K ↦ ?_,
    fun hsum ↦ by rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]; exact ENNReal.ofReal_ne_top⟩
  have htoReal := ENNReal.toReal_mono hne (sum_le_tsum (Finset.range K))
  rwa [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_ofReal (hnonneg k)] at htoReal

/-- Nonpositivity `Q^π ≤ 0` under `IsSSP`. -/
theorem sspQFunc_le_zero {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (π : NonTerm S₀ s_tm → PMF A)
    (s : NonTerm S₀ s_tm) (a : A) : sspQFunc s_tm P r π s a ≤ 0 := by
  rw [sspQFunc_apply]; exact tsum_nonpos fun k ↦ by
    rw [sspQTerm_def, sspSALaw_def]
    exact sspQTerm_nonpos_aux ⊤
      (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial) hSSP π k s a
end QSeriesCost

section QSeriesCostFintype
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Finite A]

/-- Under `IsSSP` and `IsProper`, `sspCostSeries` is finite and equals `-sspQFunc`. -/
theorem sspQFunc_eq_neg_toReal_sspCostSeries {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r)
    {π : NonTerm S₀ s_tm → PMF A} (hπ : IsProper s_tm P π)
    (s : NonTerm S₀ s_tm) (a : A) :
    sspCostSeries s_tm P r π s a ≠ ⊤ ∧
      sspQFunc s_tm P r π s a = -(sspCostSeries s_tm P r π s a).toReal := by
  have hsum := summable_sspQTerm hSSP hπ s a
  refine ⟨(sspCostSeries_ne_top_iff_summable hSSP π s a).mpr hsum, ?_⟩
  have hnonneg : ∀ k : ℕ, 0 ≤ -sspQTerm s_tm P r π k s a := fun k ↦ by
    rw [neg_nonneg, sspQTerm_def, sspSALaw_def]
    exact sspQTerm_nonpos_aux ⊤
      (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial) hSSP π k s a
  rw [sspCostSeries_eq_tsum_ofReal hSSP, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.neg,
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg), tsum_neg, neg_neg, sspQFunc_apply]
end QSeriesCostFintype

section QSeriesBellman
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun k ↦ f k i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f k i) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under `IsProper`, `(sspPolicyTransition s_tm P π)^[N] Q` tends to `0`. -/
lemma tendsto_sspPolicyTransition_iterate_zero {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    {P : S₀ → A → PMF S₀} {π : NonTerm S₀ s_tm → PMF A}
    (hπ : IsProper s_tm P π) (Q : NonTerm S₀ s_tm → A → ℝ)
    (s : NonTerm S₀ s_tm) (a : A) :
    Tendsto (fun N : ℕ ↦ (sspPolicyTransition s_tm P π)^[N] Q s a) atTop (𝓝 0) := by
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hpow, _⟩ := sspSubMatrix_summable_of_isProper hπ
  have hbound : ∀ m : ℕ, ∀ u b, |(sspPolicyTransition s_tm P π)^[m + 1] Q u b| ≤
      ‖Q‖ * ∑ v : NonTerm S₀ s_tm, (P u.1 b v.1).toReal *
        ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) v s' := by
    intro m; induction m with
    | zero =>
      intro u b; rw [Function.iterate_one, sspPolicyTransition_apply]
      calc |∑ v : NonTerm S₀ s_tm, (P u.1 b v.1).toReal * ∑ a' : A, (π v a').toReal * Q v a'|
          ≤ ∑ v : NonTerm S₀ s_tm, (P u.1 b v.1).toReal * ‖Q‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left
                (abs_sum_pmf_mul_le (π v) fun a' ↦ abs_q_le_pi_norm Q v a') ENNReal.toReal_nonneg)
        _ = ‖Q‖ * ∑ v : NonTerm S₀ s_tm, (P u.1 b v.1).toReal *
              ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ 0) v s' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp [pow_zero, Matrix.one_apply, mul_comm]
    | succ m ih =>
      intro u b; rw [Function.iterate_succ_apply', sspPolicyTransition_apply]
      calc |∑ v : NonTerm S₀ s_tm, (P u.1 b v.1).toReal *
            ∑ a' : A, (π v a').toReal * (sspPolicyTransition s_tm P π)^[m + 1] Q v a'|
          ≤ ∑ v : NonTerm S₀ s_tm, (P u.1 b v.1).toReal * ∑ a' : A, (π v a').toReal *
              (‖Q‖ * ∑ w : NonTerm S₀ s_tm, (P v.1 a' w.1).toReal *
                ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) w s') :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ ↦ by
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                  exact mul_le_mul_of_nonneg_left (ih v a') ENNReal.toReal_nonneg))
                ENNReal.toReal_nonneg)
        _ = ‖Q‖ * ∑ v : NonTerm S₀ s_tm, (P u.1 b v.1).toReal *
              ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ (m + 1)) v s' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hswap : ∀ a' : A, (π v a').toReal * (‖Q‖ *
                  ∑ w : NonTerm S₀ s_tm, (P v.1 a' w.1).toReal *
                    ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) w s') =
                ‖Q‖ * ∑ w : NonTerm S₀ s_tm, ((π v a').toReal * (P v.1 a' w.1).toReal) *
                  ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) w s' := fun a' ↦ by
              rw [← mul_assoc, Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            have hin : ∑ a' : A, (π v a').toReal * (‖Q‖ *
                  ∑ w : NonTerm S₀ s_tm, (P v.1 a' w.1).toReal *
                    ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) w s') =
                ‖Q‖ * ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ (m + 1)) v s' := by
              simp_rw [hswap]; rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
              calc ∑ w : NonTerm S₀ s_tm, ∑ a' : A,
                    (π v a').toReal * (P v.1 a' w.1).toReal *
                      ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) w s'
                  = ∑ w : NonTerm S₀ s_tm, sspSubMatrix s_tm P π v w *
                      ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) w s' :=
                    Finset.sum_congr rfl fun w _ ↦ by rw [← Finset.sum_mul, sspSubMatrix_apply]
                _ = ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ (m + 1)) v s' := by
                    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun s' _ ↦ by rw [pow_succ', Matrix.mul_apply]
            rw [hin]; ring
  set n := Fintype.card (NonTerm S₀ s_tm)
  have hn : 0 < n := Fintype.card_pos
  have hlim : Tendsto (fun m : ℕ ↦ ‖Q‖ * ρ ^ (m / n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_div_zero hρ0 hρ1 hn).const_mul ‖Q‖
  have hnorm_zero : Tendsto (fun m : ℕ ↦ ‖(sspPolicyTransition s_tm P π)^[m + 1] Q s a‖)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [Real.norm_eq_abs]
    refine (hbound m s a).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg Q))
    calc ∑ v : NonTerm S₀ s_tm, (P s.1 a v.1).toReal *
          ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ m) v s'
        ≤ ∑ v : NonTerm S₀ s_tm, (P s.1 a v.1).toReal * ρ ^ (m / n) :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hpow m v) ENNReal.toReal_nonneg
      _ ≤ 1 * ρ ^ (m / n) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_nonTerm_prob_le_one s_tm P s.1 a) (pow_nonneg hρ0 _)
      _ = ρ ^ (m / n) := one_mul _
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero)

/-- Under `IsSSP` and `IsProper`, `sspQFunc` solves `widetilde{H}^π(Q^π) = Q^π`. -/
theorem sspBellmanQ_sspQFunc {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r) {π : NonTerm S₀ s_tm → PMF A}
    (hπ : IsProper s_tm P π) :
    sspBellmanQ s_tm P r π (sspQFunc s_tm P r π) = sspQFunc s_tm P r π := by
  ext s a
  have hsum : ∀ s' a', Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, sspQTerm s_tm P r π k s' a')
      atTop (𝓝 (sspQFunc s_tm P r π s' a')) := fun s' a' ↦
    (summable_sspQTerm hSSP hπ s' a').hasSum.tendsto_sum_nat
  have hlhs : Tendsto (fun K : ℕ ↦
      sspBellmanQ s_tm P r π (fun u b ↦ ∑ k ∈ Finset.range K, sspQTerm s_tm P r π k u b) s a)
      atTop (𝓝 (sspBellmanQ s_tm P r π (sspQFunc s_tm P r π) s a)) := by
    simp only [sspBellmanQ_apply]
    exact tendsto_const_nhds.add (tendsto_sum_finset _ fun s' _ ↦
      (tendsto_sum_finset _ fun a' _ ↦ (hsum s' a').const_mul _).const_mul _)
  have heq : ∀ K : ℕ,
      sspBellmanQ s_tm P r π (fun u b ↦ ∑ k ∈ Finset.range K, sspQTerm s_tm P r π k u b) s a =
        ∑ k ∈ Finset.range (K + 1), sspQTerm s_tm P r π k s a := fun K ↦ by
    have h0 : ∀ m : ℕ, (sspPolicyTransition s_tm P π)^[m] (0 : NonTerm S₀ s_tm → A → ℝ) = 0 :=
      fun m ↦ by induction m with | zero => rfl | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm]; ext u b; simp
    have hfun : (fun u b ↦ ∑ k ∈ Finset.range K, sspQTerm s_tm P r π k u b) =
        (sspBellmanQ s_tm P r π)^[K] 0 := by
      ext u b; have h1 := congrFun (congrFun (sspBellmanQ_iterate_eq s_tm P r π 0 K) u) b
      rw [h0 K, add_zero] at h1; simp_rw [sspPolicyTransition_iterate_reward_eq_sspQTerm hSSP] at h1
      exact h1.symm
    have hsucc := congrFun (congrFun (sspBellmanQ_iterate_eq s_tm P r π 0 (K + 1)) s) a
    rw [h0 (K + 1), add_zero] at hsucc
    simp_rw [sspPolicyTransition_iterate_reward_eq_sspQTerm hSSP] at hsucc
    rw [hfun, ← congrFun (congrFun (Function.iterate_succ_apply'
      (sspBellmanQ s_tm P r π) K 0) s) a, hsucc]
  simp_rw [heq] at hlhs; exact tendsto_nhds_unique hlhs (tendsto_sum_sspQTerm hSSP hπ s a)

/-- Uniqueness of the solution to `widetilde{H}^π(Q) = Q` under `IsSSP` and `IsProper`. -/
theorem sspQFunc_unique {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r) {π : NonTerm S₀ s_tm → PMF A}
    (hπ : IsProper s_tm P π) {Q : NonTerm S₀ s_tm → A → ℝ}
    (hQ : sspBellmanQ s_tm P r π Q = Q) : Q = sspQFunc s_tm P r π := by
  ext s a
  have hiter : ∀ N : ℕ, Q s a = (∑ k ∈ Finset.range N, sspQTerm s_tm P r π k s a) +
      (sspPolicyTransition s_tm P π)^[N] Q s a := fun N ↦ by
    have h1 := congrFun (congrFun (sspBellmanQ_iterate_eq s_tm P r π Q N) s) a
    rw [Function.iterate_fixed hQ N] at h1
    simpa [sspPolicyTransition_iterate_reward_eq_sspQTerm hSSP] using h1
  have htend : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, sspQTerm s_tm P r π k s a) +
      (sspPolicyTransition s_tm P π)^[N] Q s a) atTop (𝓝 (sspQFunc s_tm P r π s a)) := by
    simpa [sspQFunc_apply] using (summable_sspQTerm hSSP hπ s a).hasSum.tendsto_sum_nat.add
      (tendsto_sspPolicyTransition_iterate_zero hπ Q s a)
  have hconst : Tendsto (fun _ : ℕ ↦ Q s a) atTop (𝓝 (sspQFunc s_tm P r π s a)) := by
    simpa [← hiter] using htend
  exact tendsto_const_nhds_iff.mp hconst
end QSeriesBellman

end Papers.arxiv_2605_10671

end

end
