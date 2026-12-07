module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingjie Li, and Isaac M. Sonin,
"The Test and Find Model", arXiv:2608.29390 (v1), https://arxiv.org/abs/2608.29390v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2608_29390.SymmetricModel

/-!
# Extensions I & II: Identify All Boxes and Identify Exactly $m$ Boxes

Formalization of Sections 6.1 and 6.2 of Grabchak, Li, and Sonin, *The Test and Find Model*
(`arXiv:2608.29390v1`), studying two all-or-nothing variants of the Test and Find problem:

1. **Extension I (Identify All Boxes, Section 6.1)**: Reward $C$ iff the tagged set $I$ equals
   $\{i : \gamma_i = 1\}$. Maximizing expected reward reduces to choosing a MAP allocation
   $\gamma^* \in \mathrm{argmax}_{\gamma \in \Gamma_{n,k}} \pi(\gamma) p(s \mid \gamma)$.
   In the symmetric model ($\pi = \pi_*$, $a_i = a$, $b_i = b$, $1/2 \le a, b < 1$,
   $(a, b) \ne (1/2, 1/2)$), optimal allocations minimize false zeros $M_1(\gamma, s)$ to
   $\max(0, k - n + M(s))$.
2. **Extension II (Identify Exactly $m$ Boxes, Section 6.2)**: With $m \le k$ tags, reward $C$ iff
   $|I| = m$ and $\gamma_i = 1$ for all $i \in I$. Optimal selection maximizes
   $\beta_\eta(s, \pi) = P(\bigcap_{i \in \eta} [T_i = 1] \mid S = s)$ on $\mathcal{H}_m$;
   greedy lowest-$\alpha_i$ selection can fail. We characterize symmetric optimal subsets.

## Main declarations

* Extension I: `tfAllBoxesPayoff`, `tfAllBoxesStrategyExpectedReward`,
  `tfAllBoxesRandStrategyExpectedReward`, `IsAllBoxesOptimalAlloc`, `allBoxesOptimalAlloc`,
  `tfAllBoxesStrategyExpectedReward_le_of_isAllBoxesOptimalAlloc`,
  `tfAllBoxesRandStrategyExpectedReward_le_of_isAllBoxesOptimalAlloc`, `tfAllBoxesOptimalReward`,
  `tfAllBoxesOptimalReward_eq_sum_max`, `tfAllBoxesOptimalReward_line465_counterexample`,
  `odds_ratio_mem_Ioo`, `tfIdentCondProb_eq_min_mul_pow`, `tfIdentCondProb_eq_mul_pow`,
  `exists_tfAllocation_falseZeroCount_eq_min`, `isAllBoxesOptimalAlloc_uniform_iff`,
  `isAllBoxesOptimalAlloc_uniform_cases`.
* Extension II: `TFSubsetCard`, `card_tfSubsetCard`, `tfSubsetHitProb`,
  `tfMeasure_cond_snd_real_subset_one`, `tfExactMBoxesPayoff`,
  `tfExactMBoxesStrategyExpectedReward`, `tfExactMBoxesRandStrategyExpectedReward`,
  `IsExactMBoxesOptimalSubset`, `exactMBoxesOptimalSubset`,
  `tfExactMBoxesStrategyExpectedReward_le_of_isExactMBoxesOptimalSubset`,
  `tfExactMBoxesRandStrategyExpectedReward_le_of_isExactMBoxesOptimalSubset`,
  `tfExactMBoxesOptimalReward`, `tfExactMBoxesOptimalReward_eq_sum_max`,
  `tfExactMBoxes_greedy_alpha_counterexample`, `isExactMBoxesOptimalSubset_uniform_iff_sum_pow`,
  `isExactMBoxesOptimalSubset_uniform_iff`,
  `isExactMBoxesOptimalSubset_uniform_of_eq`, `isExactMBoxesOptimalSubset_uniform_of_rule`,
  `isExactMBoxesOptimalSubset_uniform_eq_counterexample`.

## Source correspondence

Formalizes Sections 6.1 and 6.2 (Eq. (19), lines 457–507) of `arXiv:2608.29390v1`.

## Formalization Notes

* **`GraLiSon.tex` line 465 (`arXiv:2608.29390v1`, Section 6.1)**: The unconditional optimal
  reward display writes
  $C \sum_{s \in \Sigma} p(s \mid \pi) \max_{\gamma \in \Gamma} \pi(\gamma) p(s \mid \gamma)$ on the
  LHS instead of
  $C \sum_{s \in \Sigma} p(s \mid \pi) \max_{\gamma \in \Gamma} \theta(\gamma \mid s, \pi)$,
  erroneously multiplying $\pi(\gamma) p(s \mid \gamma)$ by $p(s \mid \pi)$ a second time.
  Demonstrated on `n = 1, k = 1, a = b = 3/4, C = 1` in
  `tfAllBoxesOptimalReward_line465_counterexample` and repaired in
  `tfAllBoxesOptimalReward_eq_sum_max`.
* **`GraLiSon.tex` lines 505–506 (`arXiv:2608.29390v1`, Section 6.2)**:
  `isExactMBoxesOptimalSubset_uniform_iff` includes the non-degeneracy hypothesis `k < n` for the
  sharp `↔` characterization, because when `k = n` every `m`-subset is optimal
  (`isExactMBoxesOptimalSubset_uniform_of_eq`, witnessed by
  `isExactMBoxesOptimalSubset_uniform_eq_counterexample`). The selection rule itself remains
  sufficient for all `m ≤ k ≤ n` (`isExactMBoxesOptimalSubset_uniform_of_rule`).
-/

public section

open scoped ENNReal ProbabilityTheory
open MeasureTheory

namespace Papers.arxiv_2608_29390

open ProbabilityTheory

private lemma cond_real_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    {A : Set Ω₀} (hA : MeasurableSet A) (B : Set Ω₀) :
    (P[|A]).real B = P.real (A ∩ B) / P.real A := by
  by_cases hPA : P A = 0
  · simp [cond_eq_zero_of_meas_eq_zero hPA, measureReal_def, hPA]
  · rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul, measureReal_def, measureReal_def]

private lemma integral_tfMeasure_cond_snd_eq_sum {n k : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (f : TFAllocation n k → TFSignal n → ℝ) {s : TFSignal n}
    (hs : tfMarginalProb a b π s ≠ 0) :
    (∫ ω, f ω.1 ω.2 ∂((tfMeasure a b ha hb π)[|{ω | ω.2 = s}])) =
      ∑ γ : TFAllocation n k, tfPosteriorProb a b π γ s * f γ s := by
  have hmeas : (tfMeasure a b ha hb π) {ω | ω.2 = s} ≠ 0 := fun h0 ↦ hs <| by
    rw [← tfMeasure_real_snd_eq a b ha hb π s, measureReal_def, h0, ENNReal.toReal_zero]
  have : IsProbabilityMeasure ((tfMeasure a b ha hb π)[|{ω | ω.2 = s}]) :=
    cond_isProbabilityMeasure hmeas
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_prod_type_right,
    Finset.sum_eq_single s _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  · refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hcap : ({ω : TFAllocation n k × TFSignal n | ω.2 = s} ∩ {(γ, s)}) = {(γ, s)} := by
      ext ⟨_, _⟩; simp
    rw [cond_real_apply _ MeasurableSet.of_discrete, tfMeasure_real_snd_eq, hcap,
      tfMeasure_real_singleton, tfPosteriorProb_def, smul_eq_mul]
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have hdisj : ({ω : TFAllocation n k × TFSignal n | ω.2 = s} ∩ {(γ, s')}) = ∅ := by
      ext ⟨_, _⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Prod.mk.injEq, Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl _; exact hs'.symm
    rw [cond_real_apply _ MeasurableSet.of_discrete, hdisj, measureReal_empty, zero_div, zero_smul]

private lemma sum_rand_le_opt {n k : ℕ} {α : Type*} [Fintype α] (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) (μ : PMF α)
    (payoff : (Fin n → Fin 2) → α → ℝ) (optVal : ℝ)
    (hbound : ∀ x : α, (∑ γ : TFAllocation n k, payoff γ.1 x * tfJointProb a b π γ s) ≤ optVal) :
    (∑ γ : TFAllocation n k,
      (∑ x : α, (μ x).toReal * payoff γ.1 x) * tfJointProb a b π γ s) ≤ optVal := by
  have hswap : (∑ γ : TFAllocation n k,
      (∑ x : α, (μ x).toReal * payoff γ.1 x) * tfJointProb a b π γ s) =
      ∑ x : α, (μ x).toReal * ∑ γ : TFAllocation n k, payoff γ.1 x * tfJointProb a b π γ s := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  rw [hswap]
  exact (Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (hbound x) (toReal_pmf_nonneg μ x)).trans
    (by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul])

private lemma sup'_mul_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℝ} (hm : 0 ≤ m)
    (f g : ι → ℝ) (hfg : ∀ x : ι, f x * m = g x) :
    Finset.univ.sup' Finset.univ_nonempty f * m = Finset.univ.sup' Finset.univ_nonempty g := by
  rcases eq_or_lt_of_le hm with rfl | hmpos
  · have hg0 : ∀ x : ι, g x = 0 := fun x ↦ by simpa using (hfg x).symm
    simp [hg0]
  · refine le_antisymm ((le_div_iff₀ hmpos).mp (Finset.sup'_le _ _ fun x _ ↦ ?_))
      (Finset.sup'_le _ _ fun x _ ↦ ?_)
    · rw [le_div_iff₀ hmpos, hfg x]; exact Finset.le_sup' g (Finset.mem_univ x)
    · rw [← hfg x]; exact mul_le_mul_of_nonneg_right (Finset.le_sup' f (Finset.mem_univ x)) hmpos.le

/-! ### 1. Extension I: Identify All Boxes (Section 6.1) -/

/-- Ex-post payoff for Extension I: `C` if `I` equals `{i : Fin n | γ i = 1}`, and `0` otherwise. -/
def tfAllBoxesPayoff {n : ℕ} (C : ℝ) (γ : Fin n → Fin 2) (I : Finset (Fin n)) : ℝ :=
  if Finset.univ.filter (fun i ↦ γ i = 1) = I then C else 0

theorem tfAllBoxesPayoff_def {n : ℕ} (C : ℝ) (γ : Fin n → Fin 2) (I : Finset (Fin n)) :
    tfAllBoxesPayoff C γ I = if Finset.univ.filter (fun i ↦ γ i = 1) = I then C else 0 := by rfl

@[simp, grind =] theorem tfAllBoxesPayoff_of_eq {n : ℕ} (C : ℝ) {γ : Fin n → Fin 2}
    {I : Finset (Fin n)} (h : Finset.univ.filter (fun i ↦ γ i = 1) = I) :
    tfAllBoxesPayoff C γ I = C := ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h)

@[simp, grind =] theorem tfAllBoxesPayoff_of_ne {n : ℕ} (C : ℝ) {γ : Fin n → Fin 2}
    {I : Finset (Fin n)} (h : Finset.univ.filter (fun i ↦ γ i = 1) ≠ I) :
    tfAllBoxesPayoff C γ I = 0 := ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq)

theorem tfAllBoxesPayoff_tfAllocationEquivPowersetCard {n k : ℕ} (C : ℝ)
    (γ γ' : TFAllocation n k) :
    tfAllBoxesPayoff C γ.1 (tfAllocationEquivPowersetCard n k γ').1 = if γ = γ' then C else 0 := by
  by_cases h : γ = γ'
  · subst h; simp
  · have hne : Finset.univ.filter (fun i : Fin n ↦ γ.1 i = 1) ≠
        (tfAllocationEquivPowersetCard n k γ').1 := fun heq ↦
      h ((tfAllocationEquivPowersetCard n k).injective
        (Subtype.ext ((coe_tfAllocationEquivPowersetCard_apply n k γ).trans heq)))
    rw [tfAllBoxesPayoff_of_ne C hne, ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq)]

theorem tfAllBoxesPayoff_nonneg {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (γ : Fin n → Fin 2)
    (I : Finset (Fin n)) : 0 ≤ tfAllBoxesPayoff C γ I := by
  rw [tfAllBoxesPayoff_def]; split_ifs <;> linarith

theorem tfAllBoxesPayoff_le {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (γ : Fin n → Fin 2)
    (I : Finset (Fin n)) : tfAllBoxesPayoff C γ I ≤ C := by
  rw [tfAllBoxesPayoff_def]; split_ifs <;> linarith

/-- Expected reward of a deterministic strategy `I : TFSignal n → Finset (Fin n)` in Extension I. -/
noncomputable def tfAllBoxesStrategyExpectedReward {n k : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (I : TFSignal n → Finset (Fin n)) : ℝ :=
  ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
    tfAllBoxesPayoff C γ.1 (I s) * (π γ).toReal * tfCondSignalProb a b γ.1 s

theorem tfAllBoxesStrategyExpectedReward_def {n k : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (I : TFSignal n → Finset (Fin n)) :
    tfAllBoxesStrategyExpectedReward C a b π I = ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
      tfAllBoxesPayoff C γ.1 (I s) * (π γ).toReal * tfCondSignalProb a b γ.1 s := by rfl

theorem integral_tfMeasure_tfAllBoxesPayoff {n k : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (I : TFSignal n → Finset (Fin n)) :
    (∫ ω, tfAllBoxesPayoff C ω.1.1 (I ω.2) ∂tfMeasure a b ha hb π) =
      tfAllBoxesStrategyExpectedReward C a b π I := by
  rw [tfMeasure_def, PMF.integral_eq_sum, Fintype.sum_prod_type_right,
    tfAllBoxesStrategyExpectedReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [toReal_tfJointPMF, smul_eq_mul, tfJointProb_def]; ring

/-- Expected reward of a randomized strategy `μ : TFSignal n → PMF (Finset (Fin n))` in
Extension I. -/
noncomputable def tfAllBoxesRandStrategyExpectedReward {n k : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (μ : TFSignal n → PMF (Finset (Fin n))) : ℝ :=
  ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
    (∑ A : Finset (Fin n), (μ s A).toReal * tfAllBoxesPayoff C γ.1 A) *
      (π γ).toReal * tfCondSignalProb a b γ.1 s

theorem tfAllBoxesRandStrategyExpectedReward_def {n k : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (μ : TFSignal n → PMF (Finset (Fin n))) :
    tfAllBoxesRandStrategyExpectedReward C a b π μ = ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
      (∑ A : Finset (Fin n), (μ s A).toReal * tfAllBoxesPayoff C γ.1 A) *
        (π γ).toReal * tfCondSignalProb a b γ.1 s := by rfl

@[simp] theorem tfAllBoxesRandStrategyExpectedReward_pure {n k : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (I : TFSignal n → Finset (Fin n)) :
    tfAllBoxesRandStrategyExpectedReward C a b π (fun s ↦ PMF.pure (I s)) =
      tfAllBoxesStrategyExpectedReward C a b π I := by
  classical
  rw [tfAllBoxesRandStrategyExpectedReward_def, tfAllBoxesStrategyExpectedReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_eq_single (I s) (fun _ _ hne ↦ by simp [PMF.pure_apply, hne])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

private lemma sum_tfAllBoxesPayoff_mul_jointProb {n k : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) (A : Finset (Fin n)) :
    (∑ γ : TFAllocation n k, tfAllBoxesPayoff C γ.1 A * tfJointProb a b π γ s) =
      if hA : A.card = k then
        C * tfJointProb a b π ((tfAllocationEquivPowersetCard n k).symm ⟨A, hA⟩) s else 0 := by
  split_ifs with hA
  · let γ₀ : TFAllocation n k := (tfAllocationEquivPowersetCard n k).symm ⟨A, hA⟩
    rw [Finset.sum_eq_single γ₀]
    · simp [γ₀]
    · intro γ _ hne
      have hne' : Finset.univ.filter (fun i : Fin n ↦ γ.1 i = 1) ≠ A := fun h ↦
        hne ((tfAllocationEquivPowersetCard n k).injective (Subtype.ext
          ((coe_tfAllocationEquivPowersetCard_apply n k γ).trans (h.trans (by simp [γ₀])))))
      simp [hne']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun γ _ ↦ by
      have hne : Finset.univ.filter (fun i : Fin n ↦ γ.1 i = 1) ≠ A := fun heq ↦
        hA (heq ▸ card_filter_eq_one_tfAllocation γ)
      simp [hne]

private lemma sum_tfAllBoxesPayoff_mul_jointProb_equiv {n k : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) (γStar : TFAllocation n k) :
    (∑ γ : TFAllocation n k,
      tfAllBoxesPayoff C γ.1 (tfAllocationEquivPowersetCard n k γStar).1 *
        tfJointProb a b π γ s) = C * tfJointProb a b π γStar s := by
  rw [sum_tfAllBoxesPayoff_mul_jointProb]; split_ifs with hA
  · rw [Equiv.symm_apply_apply]
  · exact False.elim (hA (tfAllocationEquivPowersetCard n k γStar).2)

/-- Maximum-a-posteriori allocation predicate for Extension I: `γStar` maximizes
$p(\gamma, s \mid \pi) = \pi(\gamma) p(s \mid \gamma)$ over $\Gamma_{n,k}$. -/
def IsAllBoxesOptimalAlloc {n k : ℕ} (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (s : TFSignal n) (γStar : TFAllocation n k) : Prop :=
  ∀ γ : TFAllocation n k, tfJointProb a b π γ s ≤ tfJointProb a b π γStar s

@[simp, grind =] theorem isAllBoxesOptimalAlloc_iff {n k : ℕ} (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) (γStar : TFAllocation n k) :
    IsAllBoxesOptimalAlloc a b π s γStar ↔
      ∀ γ : TFAllocation n k, tfJointProb a b π γ s ≤ tfJointProb a b π γStar s := Iff.rfl

/-- When `tfMarginalProb a b π s ≠ 0` and $a_i, b_i \in [0, 1]$, maximizing joint probability
is equivalent to maximizing posterior probability $\theta(\gamma \mid s, \pi)$. -/
theorem isAllBoxesOptimalAlloc_iff_posterior {n k : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    {π : PMF (TFAllocation n k)} {s : TFSignal n} (hs : tfMarginalProb a b π s ≠ 0)
    (γStar : TFAllocation n k) :
    IsAllBoxesOptimalAlloc a b π s γStar ↔
      ∀ γ : TFAllocation n k, tfPosteriorProb a b π γ s ≤ tfPosteriorProb a b π γStar s := by
  have hmpos : 0 < tfMarginalProb a b π s :=
    lt_of_le_of_ne (tfMarginalProb_nonneg ha hb π s) (Ne.symm hs)
  simp_rw [isAllBoxesOptimalAlloc_iff, tfPosteriorProb_def, div_le_div_iff_of_pos_right hmpos]

/-- Canonical choice of an optimal allocation $\gamma^*(s) \in \Gamma_{n,k}$ when `k ≤ n`. -/
noncomputable def allBoxesOptimalAlloc {n k : ℕ} (hk : k ≤ n) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) : TFAllocation n k :=
  (Finset.exists_max_image Finset.univ (fun γ : TFAllocation n k ↦ tfJointProb a b π γ s)
    (Finset.univ_nonempty_iff.mpr (nonempty_tfAllocation_iff.mpr hk))).choose

theorem isAllBoxesOptimalAlloc_allBoxesOptimalAlloc {n k : ℕ} (hk : k ≤ n) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) :
    IsAllBoxesOptimalAlloc a b π s (allBoxesOptimalAlloc hk a b π s) := fun γ ↦
  (Finset.exists_max_image Finset.univ (fun γ' : TFAllocation n k ↦ tfJointProb a b π γ' s)
    (Finset.univ_nonempty_iff.mpr (nonempty_tfAllocation_iff.mpr hk))).choose_spec.2
    γ (Finset.mem_univ γ)

private lemma sum_tfAllBoxesPayoff_le_of_isAllBoxesOptimalAlloc {n k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) {γStar : TFAllocation n k}
    (hγ : IsAllBoxesOptimalAlloc a b π s γStar) (A : Finset (Fin n)) :
    (∑ γ : TFAllocation n k, tfAllBoxesPayoff C γ.1 A * tfJointProb a b π γ s) ≤
      ∑ γ : TFAllocation n k,
        tfAllBoxesPayoff C γ.1 (tfAllocationEquivPowersetCard n k γStar).1 *
          tfJointProb a b π γ s := by
  rw [sum_tfAllBoxesPayoff_mul_jointProb, sum_tfAllBoxesPayoff_mul_jointProb_equiv]
  split_ifs with hA
  · exact mul_le_mul_of_nonneg_left (hγ _) hC
  · exact mul_nonneg hC (tfJointProb_nonneg ha hb π γStar s)

/-- Optimality of tagging the occupied boxes of `γStar s` over all deterministic strategies
in Extension I when $C \ge 0$ and $a_i, b_i \in [0, 1]$. -/
theorem tfAllBoxesStrategyExpectedReward_le_of_isAllBoxesOptimalAlloc {n k : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (I : TFSignal n → Finset (Fin n))
    {γStar : TFSignal n → TFAllocation n k} (hγ : ∀ s, IsAllBoxesOptimalAlloc a b π s (γStar s)) :
    tfAllBoxesStrategyExpectedReward C a b π I ≤
      tfAllBoxesStrategyExpectedReward C a b π
        (fun s ↦ (tfAllocationEquivPowersetCard n k (γStar s)).1) := by
  simp_rw [tfAllBoxesStrategyExpectedReward_def, mul_assoc, ← tfJointProb_def]
  exact Finset.sum_le_sum fun s _ ↦
    sum_tfAllBoxesPayoff_le_of_isAllBoxesOptimalAlloc hC ha hb π s (hγ s) (I s)

/-- Optimality of tagging the occupied boxes of `γStar s` over all randomized strategies
in Extension I when $C \ge 0$ and $a_i, b_i \in [0, 1]$. -/
theorem tfAllBoxesRandStrategyExpectedReward_le_of_isAllBoxesOptimalAlloc {n k : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (μ : TFSignal n → PMF (Finset (Fin n)))
    {γStar : TFSignal n → TFAllocation n k} (hγ : ∀ s, IsAllBoxesOptimalAlloc a b π s (γStar s)) :
    tfAllBoxesRandStrategyExpectedReward C a b π μ ≤
      tfAllBoxesStrategyExpectedReward C a b π
        (fun s ↦ (tfAllocationEquivPowersetCard n k (γStar s)).1) := by
  rw [tfAllBoxesRandStrategyExpectedReward_def, tfAllBoxesStrategyExpectedReward_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_; simp_rw [mul_assoc, ← tfJointProb_def]
  exact sum_rand_le_opt a b π s (μ s) (tfAllBoxesPayoff C) _
    (sum_tfAllBoxesPayoff_le_of_isAllBoxesOptimalAlloc hC ha hb π s (hγ s))

/-- Conditional expected reward given signal `s` in Extension I equals
$C \theta(\gamma^*(s) \mid s, \pi)$ when $p(s \mid \pi) \ne 0$. -/
theorem integral_tfMeasure_cond_snd_tfAllBoxesPayoff {n k : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (γStar : TFSignal n → TFAllocation n k) {s : TFSignal n}
    (hs : tfMarginalProb a b π s ≠ 0) :
    (∫ ω, tfAllBoxesPayoff C ω.1.1 (tfAllocationEquivPowersetCard n k (γStar ω.2)).1
      ∂((tfMeasure a b ha hb π)[|{ω | ω.2 = s}])) =
      C * tfPosteriorProb a b π (γStar s) s := by
  rw [integral_tfMeasure_cond_snd_eq_sum a b ha hb π
    (fun γ s' ↦ tfAllBoxesPayoff C γ.1 (tfAllocationEquivPowersetCard n k (γStar s')).1) hs,
    Finset.sum_eq_single (γStar s)]
  · rw [tfAllBoxesPayoff_tfAllocationEquivPowersetCard,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), mul_comm C]
  · intro γ _ hne
    rw [tfAllBoxesPayoff_tfAllocationEquivPowersetCard,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Optimal unconditional expected reward $C \sum_{s \in \Sigma} p(s \mid \pi)
\max_{\gamma \in \Gamma_{n,k}} \theta(\gamma \mid s, \pi)$ in Extension I (`k ≤ n`). -/
noncomputable def tfAllBoxesOptimalReward {n k : ℕ} (hk : k ≤ n) (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) : ℝ :=
  have : Nonempty (TFAllocation n k) := nonempty_tfAllocation_iff.mpr hk
  C * ∑ s : TFSignal n, tfMarginalProb a b π s *
    Finset.univ.sup' Finset.univ_nonempty (fun γ : TFAllocation n k ↦ tfPosteriorProb a b π γ s)

/-- Any selection `γStar` satisfying `IsAllBoxesOptimalAlloc` achieves `tfAllBoxesOptimalReward`. -/
theorem tfAllBoxesStrategyExpectedReward_eq_tfAllBoxesOptimalReward {n k : ℕ} (hk : k ≤ n)
    (C : ℝ) {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) {γStar : TFSignal n → TFAllocation n k}
    (hγ : ∀ s, IsAllBoxesOptimalAlloc a b π s (γStar s)) :
    tfAllBoxesStrategyExpectedReward C a b π
      (fun s ↦ (tfAllocationEquivPowersetCard n k (γStar s)).1) =
      tfAllBoxesOptimalReward hk C a b π := by
  have : Nonempty (TFAllocation n k) := nonempty_tfAllocation_iff.mpr hk
  rw [tfAllBoxesStrategyExpectedReward_def, tfAllBoxesOptimalReward, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; simp_rw [mul_assoc, ← tfJointProb_def]
  rw [sum_tfAllBoxesPayoff_mul_jointProb_equiv]
  by_cases hs : tfMarginalProb a b π s = 0
  · rw [hs, zero_mul, tfJointProb_def,
      mul_tfCondSignalProb_eq_zero_of_tfMarginalProb_eq_zero ha hb hs (γStar s), mul_zero]
  · have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun γ : TFAllocation n k ↦ tfPosteriorProb a b π γ s) =
        tfPosteriorProb a b π (γStar s) s :=
      le_antisymm (Finset.sup'_le _ _ fun γ _ ↦
        (isAllBoxesOptimalAlloc_iff_posterior ha hb hs (γStar s)).mp (hγ s) γ)
        (Finset.le_sup' (fun γ : TFAllocation n k ↦ tfPosteriorProb a b π γ s)
          (Finset.mem_univ _))
    rw [hsup, tfPosteriorProb_def, mul_div_cancel₀ _ hs]

/-- Repaired unconditional optimal reward formula (correcting `GraLiSon.tex` line 465):
$C \sum_{s \in \Sigma} p(s \mid \pi) \max_{\gamma \in \Gamma_{n,k}} \theta(\gamma \mid s, \pi)
= C \sum_{s \in \Sigma} \max_{\gamma \in \Gamma_{n,k}} \pi(\gamma) p(s \mid \gamma)$. -/
theorem tfAllBoxesOptimalReward_eq_sum_max {n k : ℕ} (hk : k ≤ n) (C : ℝ) {a b : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) :
    have : Nonempty (TFAllocation n k) := nonempty_tfAllocation_iff.mpr hk
    tfAllBoxesOptimalReward hk C a b π =
      C * ∑ s : TFSignal n,
        Finset.univ.sup' Finset.univ_nonempty
          (fun γ : TFAllocation n k ↦ (π γ).toReal * tfCondSignalProb a b γ.1 s) := by
  have : Nonempty (TFAllocation n k) := nonempty_tfAllocation_iff.mpr hk
  rw [tfAllBoxesOptimalReward]
  refine congrArg (C * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [mul_comm (tfMarginalProb a b π s)]
  refine sup'_mul_eq_sup' (tfMarginalProb_nonneg ha hb π s) _ _ fun γ ↦ ?_
  by_cases hs : tfMarginalProb a b π s = 0
  · simp [tfPosteriorProb_def, hs, mul_tfCondSignalProb_eq_zero_of_tfMarginalProb_eq_zero ha hb hs]
  · exact tfPosteriorProb_mul_tfMarginalProb γ hs

/-- Counterexample to the literal LHS of `GraLiSon.tex` line 465 (`arXiv:2608.29390v1`): for
`n = 1, k = 1, a = b = 3/4, C = 1`, the true optimal reward is `1`, whereas
$C \sum_{s \in \Sigma} p(s \mid \pi) \max_{\gamma \in \Gamma} \pi(\gamma) p(s \mid \gamma)
= 5/8$. -/
theorem tfAllBoxesOptimalReward_line465_counterexample :
    let a : Fin 1 → ℝ := fun _ ↦ 3 / 4
    let b : Fin 1 → ℝ := fun _ ↦ 3 / 4
    let π : PMF (TFAllocation 1 1) := tfUniformPrior 1 1 le_rfl
    have : Nonempty (TFAllocation 1 1) := nonempty_tfAllocation_iff.mpr le_rfl
    (1 : ℝ) * ∑ s : TFSignal 1, tfMarginalProb a b π s *
      Finset.univ.sup' Finset.univ_nonempty
        (fun γ : TFAllocation 1 1 ↦ (π γ).toReal * tfCondSignalProb a b γ.1 s) = 5 / 8 ∧
    tfAllBoxesOptimalReward le_rfl 1 a b π = 1 ∧
    (1 : ℝ) * ∑ s : TFSignal 1, tfMarginalProb a b π s *
      Finset.univ.sup' Finset.univ_nonempty
        (fun γ : TFAllocation 1 1 ↦ (π γ).toReal * tfCondSignalProb a b γ.1 s) ≠
      tfAllBoxesOptimalReward le_rfl 1 a b π := by
  intro a b π
  have : Nonempty (TFAllocation 1 1) := nonempty_tfAllocation_iff.mpr le_rfl
  let γ₀ : TFAllocation 1 1 := ⟨fun _ ↦ 1, by simp⟩
  have huniq : ∀ γ : TFAllocation 1 1, γ = γ₀ := fun γ ↦ by
    apply Subtype.ext; ext i; fin_cases i
    have hsum := γ.2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum; exact hsum
  have hsup : ∀ s : TFSignal 1,
      Finset.univ.sup' Finset.univ_nonempty
        (fun γ : TFAllocation 1 1 ↦ (π γ).toReal * tfCondSignalProb a b γ.1 s) =
        (π γ₀).toReal * tfCondSignalProb a b γ₀.1 s := fun s ↦
    le_antisymm (Finset.sup'_le _ _ fun γ _ ↦ by rw [huniq γ])
      (Finset.le_sup' (fun γ : TFAllocation 1 1 ↦ (π γ).toReal * tfCondSignalProb a b γ.1 s)
        (Finset.mem_univ γ₀))
  have hcond : ∀ s : TFSignal 1,
      tfCondSignalProb a b γ₀.1 s = if s 0 = 1 then (3 / 4 : ℝ) else 1 / 4 := fun s ↦ by
    rw [tfCondSignalProb_def, Fin.prod_univ_one]
    rcases fin_two_eq_zero_or_one (s 0) with hs0 | hs0 <;> simp [a, b, γ₀, hs0]; norm_num
  have hmarg : ∀ s : TFSignal 1,
      tfMarginalProb a b π s = if s 0 = 1 then (3 / 4 : ℝ) else 1 / 4 := fun s ↦ by
    rw [tfMarginalProb_eq_sum_mul, Finset.sum_eq_single γ₀]
    · rw [toReal_tfUniformPrior, hcond s]; norm_num
    · intro γ _ hne; exact False.elim (hne (huniq γ))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  let s₀ : TFSignal 1 := fun _ ↦ 0
  let s₁ : TFSignal 1 := fun _ ↦ 1
  have huniv_sig : (Finset.univ : Finset (TFSignal 1)) = {s₀, s₁} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      funext_iff, Fin.forall_fin_one]
    rcases fin_two_eq_zero_or_one (s 0) with hs0 | hs0 <;> simp [s₀, s₁, hs0]
  have hsne : s₀ ≠ s₁ := fun h ↦ absurd (congrFun h 0) (by decide)
  have hline465 : (1 : ℝ) * ∑ s : TFSignal 1, tfMarginalProb a b π s *
      Finset.univ.sup' Finset.univ_nonempty
        (fun γ : TFAllocation 1 1 ↦ (π γ).toReal * tfCondSignalProb a b γ.1 s) = 5 / 8 := by
    simp_rw [hsup]
    rw [huniv_sig, Finset.sum_pair hsne, toReal_tfUniformPrior, hmarg s₀, hmarg s₁,
      hcond s₀, hcond s₁]; norm_num [s₀, s₁]
  have hopt : tfAllBoxesOptimalReward le_rfl 1 a b π = 1 := by
    rw [tfAllBoxesOptimalReward_eq_sum_max le_rfl 1 (fun _ ↦ by norm_num [a])
      (fun _ ↦ by norm_num [b]) π]; simp_rw [hsup]
    rw [huniv_sig, Finset.sum_pair hsne, toReal_tfUniformPrior, hcond s₀, hcond s₁]
    norm_num [s₀, s₁]
  exact ⟨hline465, hopt, by rw [hline465, hopt]; norm_num⟩

/-! ### 2. Symmetric Specialization for Extension I (Section 6.1, lines 468–477) -/

/-- When $1/2 \le a, b < 1$ and $(a, b) \ne (1/2, 1/2)$, $\frac{(1 - a)(1 - b)}{a b} \in (0, 1)$. -/
theorem odds_ratio_mem_Ioo {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (hne : a ≠ 1 / 2 ∨ b ≠ 1 / 2) :
    0 < ((1 - a) * (1 - b)) / (a * b) ∧ ((1 - a) * (1 - b)) / (a * b) < 1 := by
  have hab0 : 0 < a * b := mul_pos (by linarith [ha.1]) (by linarith [hb.1])
  refine ⟨div_pos (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)) hab0, (div_lt_one hab0).mpr ?_⟩
  rcases hne with ha' | hb'
  · have hal : 1 - a < a := by linarith [lt_of_le_of_ne ha.1 ha'.symm]
    nlinarith [hal, hb.1, hb.2]
  · have hbl : 1 - b < b := by linarith [lt_of_le_of_ne hb.1 hb'.symm]
    nlinarith [hbl, ha.1, ha.2]

/-- General factorized form of `tfIdentCondProb n k a b t x` on `(k + x) - n ≤ t ≤ min x k`. -/
theorem tfIdentCondProb_eq_min_mul_pow {n k t x : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : (k + x) - n ≤ t ∧ t ≤ min x k) :
    tfIdentCondProb n k a b t x =
      tfIdentCondProb n k a b ((k + x) - n) x *
        (((1 - a) * (1 - b)) / (a * b)) ^ (t - ((k + x) - n)) := by
  rcases ht with ⟨ht₀, ht₁⟩
  have htx : t ≤ x := ht₁.trans (Nat.min_le_left x k)
  have htk : t ≤ k := ht₁.trans (Nat.min_le_right x k)
  have hd : t - ((k + x) - n) ≤ k - ((k + x) - n) := Nat.sub_le_sub_right htk _
  have he : t - ((k + x) - n) ≤ x - ((k + x) - n) := Nat.sub_le_sub_right htx _
  have hf : (n + t) - (k + x) = ((n + ((k + x) - n)) - (k + x)) + (t - ((k + x) - n)) := by omega
  have hpow_a : (1 - a) ^ t = (1 - a) ^ ((k + x) - n) * (1 - a) ^ (t - ((k + x) - n)) := by
    rw [← pow_add, Nat.add_sub_of_le ht₀]
  rw [tfIdentCondProb_def, tfIdentCondProb_def, hf, pow_add, div_pow, mul_pow,
    mul_pow, ← pow_mul_pow_sub a hd, ← pow_mul_pow_sub b he,
    show k - ((k + x) - n) - (t - ((k + x) - n)) = k - t by omega,
    show x - ((k + x) - n) - (t - ((k + x) - n)) = x - t by omega, hpow_a]
  field_simp [ha, hb]

/-- Power-of-odds-ratio form
$p(t, x) = a^k b^x (1 - b)^{n - k - x} \left(\frac{(1 - a)(1 - b)}{a b}\right)^t$
for `k + x ≤ n`. -/
theorem tfIdentCondProb_eq_mul_pow {n k t x : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hkx : k + x ≤ n) (ht : t ≤ min x k) :
    tfIdentCondProb n k a b t x =
      a ^ k * b ^ x * (1 - b) ^ (n - k - x) * (((1 - a) * (1 - b)) / (a * b)) ^ t := by
  have ht₀ : (k + x) - n = 0 := Nat.sub_eq_zero_of_le hkx
  have h := tfIdentCondProb_eq_min_mul_pow ha hb ⟨ht₀ ▸ Nat.zero_le t, ht⟩
  simp only [tfIdentCondProb_def, ht₀, Nat.sub_zero, Nat.add_zero, pow_zero, mul_one,
    show n - (k + x) = n - k - x by omega] at h
  rw [tfIdentCondProb_def]; exact h

/-- Existence of an allocation achieving the minimum false-zero count `(k + M(s)) - n`. -/
theorem exists_tfAllocation_falseZeroCount_eq_min {n k : ℕ} (hk : k ≤ n) (s : TFSignal n) :
    ∃ γStar : TFAllocation n k, tfFalseZeroCount γStar.1 s = (k + tfZeroCount s) - n := by
  let Z := Finset.univ.filter (fun i : Fin n ↦ s i = 0)
  let O := Finset.univ.filter (fun i : Fin n ↦ s i = 1)
  have hZcard : Z.card = tfZeroCount s := (tfZeroCount_eq_card_filter_zero s).symm
  have hZle : tfZeroCount s ≤ n := hZcard ▸ (Finset.card_le_univ Z).trans_eq (Fintype.card_fin n)
  have hOcard : O.card = n - tfZeroCount s := card_filter_one_eq_sub_tfZeroCount s
  have hdisj : Disjoint O Z := Finset.disjoint_left.mpr fun i hiO hiZ ↦
    absurd ((Finset.mem_filter.mp hiO).2.symm.trans (Finset.mem_filter.mp hiZ).2) (by decide)
  by_cases hle : tfZeroCount s ≤ n - k
  · obtain ⟨A, hAO, hAcard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ O.card)
    let γStar : TFAllocation n k := (tfAllocationEquivPowersetCard n k).symm ⟨A, hAcard⟩
    refine ⟨γStar, ?_⟩; rw [tfFalseZeroCount_eq_card_filter]
    have hempty : Finset.univ.filter (fun i : Fin n ↦ γStar.1 i = 1 ∧ s i = 0) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, γStar, tfAllocationEquivPowersetCard_symm_apply_coe]
      intro hi1; have hiA : i ∈ A := by by_contra hiA; simp [hiA] at hi1
      simp [(Finset.mem_filter.mp (hAO hiA)).2]
    rw [hempty, Finset.card_empty]; omega
  · obtain ⟨B, hBZ, hBcard⟩ :=
      Finset.exists_subset_card_eq (by rw [hZcard]; omega : (k + tfZeroCount s) - n ≤ Z.card)
    let γStar : TFAllocation n k := (tfAllocationEquivPowersetCard n k).symm
      ⟨O ∪ B, by rw [Finset.card_union_of_disjoint (Disjoint.mono_right hBZ hdisj),
        hOcard, hBcard]; omega⟩
    refine ⟨γStar, ?_⟩; rw [tfFalseZeroCount_eq_card_filter]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ γStar.1 i = 1 ∧ s i = 0) = B := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, γStar,
        tfAllocationEquivPowersetCard_symm_apply_coe]
      refine ⟨fun ⟨hi1, hs0⟩ ↦ ?_, fun hiB ↦ ⟨by simp [hiB], (Finset.mem_filter.mp (hBZ hiB)).2⟩⟩
      rcases (by by_contra hno; simp [hno] at hi1 : i ∈ O ∨ i ∈ B) with hiO | hiB
      · exact absurd ((Finset.mem_filter.mp hiO).2.symm.trans hs0) (by decide)
      · exact hiB
    rw [hfilt, hBcard]

/-- Symmetric optimal allocations for Extension I are precisely those with minimum false zeros
`(k + tfZeroCount s) - n`. -/
theorem isAllBoxesOptimalAlloc_uniform_iff {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (hne : a ≠ 1 / 2 ∨ b ≠ 1 / 2)
    (s : TFSignal n) (γStar : TFAllocation n k) :
    IsAllBoxesOptimalAlloc (Function.const (Fin n) a) (Function.const (Fin n) b)
      (tfUniformPrior n k hk) s γStar ↔
      tfFalseZeroCount γStar.1 s = (k + tfZeroCount s) - n := by
  have hCk_pos : (0 : ℝ) < 1 / (n.choose k : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk))
  have hjoint : ∀ γ : TFAllocation n k,
      tfJointProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfUniformPrior n k hk) γ s =
        (1 / (n.choose k : ℝ)) * tfIdentCondProb n k a b (tfFalseZeroCount γ.1 s) (tfZeroCount s) :=
    fun γ ↦ by
      have hcell : ((γ, s) ∈ tfZeroCell n k (tfFalseZeroCount γ.1 s) (tfZeroCount s)) :=
        mem_tfZeroCell.mpr ⟨rfl, rfl⟩
      rw [tfJointProb_def, toReal_tfUniformPrior, tfCondSignalProb_eq_tfIdentCondProb hcell a b]
  constructor
  · intro hopt
    obtain ⟨γ₀, hγ₀⟩ := exists_tfAllocation_falseZeroCount_eq_min hk s
    have hle := hopt γ₀
    rw [hjoint, hjoint, hγ₀, mul_le_mul_iff_right₀ hCk_pos] at hle
    have hbnd := tfFalseZeroCount_bounds γStar s
    refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) hbnd.1
    linarith [strictAntiOn_tfIdentCondProb n k (tfZeroCount s) ha hb hne
      ⟨le_rfl, hγ₀ ▸ (tfFalseZeroCount_bounds γ₀ s).2⟩ hbnd hgt]
  · intro hmin γ
    rw [hjoint, hjoint, hmin, mul_le_mul_iff_right₀ hCk_pos]
    exact antitoneOn_tfIdentCondProb n k (tfZeroCount s)
      ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ ⟨le_rfl, hmin ▸ (tfFalseZeroCount_bounds γStar s).2⟩
      (tfFalseZeroCount_bounds γ s) (tfFalseZeroCount_bounds γ s).1

/-- Piecewise characterization of symmetric optimal allocations for Extension I. -/
theorem isAllBoxesOptimalAlloc_uniform_cases {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (hne : a ≠ 1 / 2 ∨ b ≠ 1 / 2)
    (s : TFSignal n) (γStar : TFAllocation n k) :
    IsAllBoxesOptimalAlloc (Function.const (Fin n) a) (Function.const (Fin n) b)
      (tfUniformPrior n k hk) s γStar ↔
      if tfZeroCount s ≤ n - k then tfFalseZeroCount γStar.1 s = 0
      else tfFalseZeroCount γStar.1 s = tfZeroCount s - (n - k) := by
  rw [isAllBoxesOptimalAlloc_uniform_iff hk ha hb hne s γStar]
  split_ifs with hle <;> constructor <;> intro h <;> omega

/-! ### 3. Extension II: Identify Exactly $m$ Boxes (Section 6.2) -/

/-- Collection $\mathcal{H}_m$ of all $m$-element subsets of `Fin n`. -/
abbrev TFSubsetCard (n m : ℕ) : Type := {η : Finset (Fin n) // η.card = m}

theorem card_tfSubsetCard (n m : ℕ) : Fintype.card (TFSubsetCard n m) = n.choose m := by
  let e : TFSubsetCard n m ≃ (Finset.univ : Finset (Fin n)).powersetCard m :=
    { toFun := fun η ↦ ⟨η.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, η.2⟩⟩
      invFun := fun B ↦ ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

theorem nonempty_tfSubsetCard_iff {n m : ℕ} : Nonempty (TFSubsetCard n m) ↔ m ≤ n := by
  rw [← Fintype.card_pos_iff, card_tfSubsetCard]
  exact ⟨fun h ↦ le_of_not_gt fun hmn ↦ by simp [Nat.choose_eq_zero_of_lt hmn] at h, Nat.choose_pos⟩

/-- Posterior joint-occupancy probability $\beta_\eta(s, \pi) = P(\bigcap_{i \in \eta} [T_i = 1]
\mid S = s)$. -/
noncomputable def tfSubsetHitProb {n k : ℕ} (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (η : Finset (Fin n)) (s : TFSignal n) : ℝ :=
  ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η, γ.1 i = 1),
    tfPosteriorProb a b π γ s

theorem tfSubsetHitProb_def {n k : ℕ} (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (η : Finset (Fin n)) (s : TFSignal n) :
    tfSubsetHitProb a b π η s =
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η, γ.1 i = 1),
        tfPosteriorProb a b π γ s := by rfl

/-- Ratio formula for $\beta_\eta(s, \pi)$ (`GraLiSon.tex` line 488). -/
theorem tfSubsetHitProb_eq_div {n k : ℕ} (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (η : Finset (Fin n)) (s : TFSignal n) :
    tfSubsetHitProb a b π η s =
      (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η, γ.1 i = 1),
        (π γ).toReal * tfCondSignalProb a b γ.1 s) /
      ∑ γ : TFAllocation n k, (π γ).toReal * tfCondSignalProb a b γ.1 s := by
  rw [tfSubsetHitProb_def, ← tfMarginalProb_eq_sum_mul]
  simp_rw [tfPosteriorProb_eq_div, ← Finset.sum_div]

theorem tfSubsetHitProb_nonneg {n k : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k)) (η : Finset (Fin n))
    (s : TFSignal n) : 0 ≤ tfSubsetHitProb a b π η s :=
  Finset.sum_nonneg fun γ _ ↦ tfPosteriorProb_nonneg ha hb π γ s

theorem tfSubsetHitProb_le_one {n k : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k)) (η : Finset (Fin n))
    (s : TFSignal n) : tfSubsetHitProb a b π η s ≤ 1 := by
  by_cases hs : tfMarginalProb a b π s = 0
  · simp [tfSubsetHitProb_def, tfPosteriorProb_def, hs]
  · rw [tfSubsetHitProb_def, ← sum_tfPosteriorProb_eq_one hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun γ _ _ ↦ tfPosteriorProb_nonneg ha hb π γ s

/-- Measure-theoretic identity $\beta_\eta(s, \pi) = P(\bigcap_{i \in \eta} [T_i = 1] \mid S = s)$
on `tfMeasure`. -/
theorem tfMeasure_cond_snd_real_subset_one {n k : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (η : Finset (Fin n)) (s : TFSignal n) :
    (tfMeasure a b ha hb π)[|{ω | ω.2 = s}].real {ω | ∀ i ∈ η, ω.1.1 i = 1} =
      tfSubsetHitProb a b π η s := by
  classical
  rw [cond_real_apply _ MeasurableSet.of_discrete, tfMeasure_real_snd_eq, tfSubsetHitProb_eq_div,
    ← tfMarginalProb_eq_sum_mul]
  congr 1
  have hinter : ({ω : TFAllocation n k × TFSignal n | ω.2 = s} ∩ {ω | ∀ i ∈ η, ω.1.1 i = 1}) =
      {ω | (∀ i ∈ η, ω.1.1 i = 1) ∧ ω.2 = s} := by ext ⟨_, _⟩; simp [and_comm]
  rw [hinter, tfMeasure_real_apply, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hγ : ∀ i ∈ η, γ.1 i = 1
  · rw [Finset.sum_eq_single s
      (fun s' _ hs' ↦ Set.indicator_of_notMem (fun h ↦ hs' (Set.mem_ofPred.mp h).2) _)
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Set.indicator_of_mem (Set.mem_ofPred.mpr ⟨hγ, rfl⟩),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hγ), tfJointProb_def]
  · rw [ite_eq_right_iff.mpr fun hn ↦ False.elim (hγ hn)]
    exact Finset.sum_eq_zero fun s' _ ↦
      Set.indicator_of_notMem (fun h ↦ hγ (Set.mem_ofPred.mp h).1) _

/-- When `m = k`, `tfSubsetHitProb` at `(tfAllocationEquivPowersetCard n k γ₀).1` reduces to
`tfPosteriorProb a b π γ₀ s`. -/
theorem tfSubsetHitProb_tfAllocationEquivPowersetCard {n k : ℕ} (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (γ₀ : TFAllocation n k) (s : TFSignal n) :
    tfSubsetHitProb a b π (tfAllocationEquivPowersetCard n k γ₀).1 s =
      tfPosteriorProb a b π γ₀ s := by
  rw [tfSubsetHitProb_def, Finset.sum_eq_single γ₀]
  · intro γ hfilt hne
    have hnot : ¬ ∀ i ∈ (tfAllocationEquivPowersetCard n k γ₀).1, γ.1 i = 1 := fun hall ↦ by
      have hsub : (tfAllocationEquivPowersetCard n k γ₀).1 ⊆
          (tfAllocationEquivPowersetCard n k γ).1 := fun i hi ↦ by simp [hall i hi]
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [(tfAllocationEquivPowersetCard n k γ).2, (tfAllocationEquivPowersetCard n k γ₀).2])
      exact hne ((tfAllocationEquivPowersetCard n k).injective (Subtype.ext heq)).symm
    exact False.elim (hnot (Finset.mem_filter.mp hfilt).2)
  · intro hmem; refine False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩))
    rw [coe_tfAllocationEquivPowersetCard_apply] at hi; exact (Finset.mem_filter.mp hi).2

/-- Ex-post payoff for Extension II: `C` if `I.card = m` and `∀ i ∈ I, γ i = 1`, else `0`. -/
def tfExactMBoxesPayoff {n : ℕ} (m : ℕ) (C : ℝ) (γ : Fin n → Fin 2) (I : Finset (Fin n)) : ℝ :=
  if I.card = m ∧ ∀ i ∈ I, γ i = 1 then C else 0

theorem tfExactMBoxesPayoff_def {n : ℕ} (m : ℕ) (C : ℝ) (γ : Fin n → Fin 2)
    (I : Finset (Fin n)) :
    tfExactMBoxesPayoff m C γ I = if I.card = m ∧ ∀ i ∈ I, γ i = 1 then C else 0 := by rfl

@[simp, grind =] theorem tfExactMBoxesPayoff_of_mem {n : ℕ} (m : ℕ) (C : ℝ) {γ : Fin n → Fin 2}
    {I : Finset (Fin n)} (hcard : I.card = m) (hall : ∀ i ∈ I, γ i = 1) :
    tfExactMBoxesPayoff m C γ I = C :=
  ite_eq_left_iff.mpr fun hne ↦ False.elim (hne ⟨hcard, hall⟩)

@[simp, grind =] theorem tfExactMBoxesPayoff_of_not_mem {n : ℕ} (m : ℕ) (C : ℝ) {γ : Fin n → Fin 2}
    {I : Finset (Fin n)} (h : ¬ (I.card = m ∧ ∀ i ∈ I, γ i = 1)) :
    tfExactMBoxesPayoff m C γ I = 0 :=
  ite_eq_right_iff.mpr fun hmem ↦ False.elim (h hmem)

theorem tfExactMBoxesPayoff_nonneg {n : ℕ} (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (γ : Fin n → Fin 2)
    (I : Finset (Fin n)) : 0 ≤ tfExactMBoxesPayoff m C γ I := by
  rw [tfExactMBoxesPayoff_def]; split_ifs <;> linarith

theorem tfExactMBoxesPayoff_le {n : ℕ} (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (γ : Fin n → Fin 2)
    (I : Finset (Fin n)) : tfExactMBoxesPayoff m C γ I ≤ C := by
  rw [tfExactMBoxesPayoff_def]; split_ifs <;> linarith

/-- When `m = k`, `tfExactMBoxesPayoff` coincides with `tfAllBoxesPayoff`. -/
theorem tfExactMBoxesPayoff_eq_tfAllBoxesPayoff {n k : ℕ} (C : ℝ) (γ : TFAllocation n k)
    (I : Finset (Fin n)) :
    tfExactMBoxesPayoff k C γ.1 I = tfAllBoxesPayoff C γ.1 I := by
  have hiff : (I.card = k ∧ ∀ i ∈ I, γ.1 i = 1) ↔
      Finset.univ.filter (fun i : Fin n ↦ γ.1 i = 1) = I :=
    ⟨fun ⟨hc, hall⟩ ↦ (Finset.eq_of_subset_of_card_le
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩)
      (by rw [card_filter_eq_one_tfAllocation γ, hc])).symm,
     fun h ↦ h ▸ ⟨card_filter_eq_one_tfAllocation γ, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩⟩
  by_cases h : I.card = k ∧ ∀ i ∈ I, γ.1 i = 1
  · rw [tfExactMBoxesPayoff_of_mem k C h.1 h.2, tfAllBoxesPayoff_of_eq C (hiff.mp h)]
  · rw [tfExactMBoxesPayoff_of_not_mem k C h, tfAllBoxesPayoff_of_ne C fun heq ↦ h (hiff.mpr heq)]

/-- Expected reward of a deterministic strategy `I : TFSignal n → Finset (Fin n)`
in Extension II. -/
noncomputable def tfExactMBoxesStrategyExpectedReward {n k : ℕ} (m : ℕ) (C : ℝ)
    (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) (I : TFSignal n → Finset (Fin n)) : ℝ :=
  ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
    tfExactMBoxesPayoff m C γ.1 (I s) * (π γ).toReal * tfCondSignalProb a b γ.1 s

theorem tfExactMBoxesStrategyExpectedReward_def {n k : ℕ} (m : ℕ) (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (I : TFSignal n → Finset (Fin n)) :
    tfExactMBoxesStrategyExpectedReward m C a b π I = ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
      tfExactMBoxesPayoff m C γ.1 (I s) * (π γ).toReal * tfCondSignalProb a b γ.1 s := by rfl

theorem integral_tfMeasure_tfExactMBoxesPayoff {n k : ℕ} (m : ℕ) (C : ℝ) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (I : TFSignal n → Finset (Fin n)) :
    (∫ ω, tfExactMBoxesPayoff m C ω.1.1 (I ω.2) ∂tfMeasure a b ha hb π) =
      tfExactMBoxesStrategyExpectedReward m C a b π I := by
  rw [tfMeasure_def, PMF.integral_eq_sum, Fintype.sum_prod_type_right,
    tfExactMBoxesStrategyExpectedReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [toReal_tfJointPMF, smul_eq_mul, tfJointProb_def]; ring

/-- Expected reward of a randomized strategy `μ` respecting tag budget `m` in Extension II. -/
noncomputable def tfExactMBoxesRandStrategyExpectedReward {n k m : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) : ℝ :=
  ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
    (∑ A : {A : Finset (Fin n) // A.card ≤ m}, (μ s A).toReal * tfExactMBoxesPayoff m C γ.1 A.1) *
      (π γ).toReal * tfCondSignalProb a b γ.1 s

theorem tfExactMBoxesRandStrategyExpectedReward_def {n k m : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) :
    tfExactMBoxesRandStrategyExpectedReward C a b π μ = ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
      (∑ A : {A : Finset (Fin n) // A.card ≤ m}, (μ s A).toReal * tfExactMBoxesPayoff m C γ.1 A.1) *
        (π γ).toReal * tfCondSignalProb a b γ.1 s := by rfl

@[simp] theorem tfExactMBoxesRandStrategyExpectedReward_pure {n k m : ℕ} (C : ℝ)
    (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) (I : TFSignal n → Finset (Fin n))
    (hI : ∀ s, (I s).card ≤ m) :
    tfExactMBoxesRandStrategyExpectedReward C a b π (fun s ↦ PMF.pure ⟨I s, hI s⟩) =
      tfExactMBoxesStrategyExpectedReward m C a b π I := by
  classical
  rw [tfExactMBoxesRandStrategyExpectedReward_def, tfExactMBoxesStrategyExpectedReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_eq_single ⟨I s, hI s⟩ (fun _ _ hne ↦ by simp [PMF.pure_apply, hne])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

private lemma sum_tfExactMBoxesPayoff_mul_jointProb {n k : ℕ} (m : ℕ) (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) (A : Finset (Fin n)) :
    (∑ γ : TFAllocation n k, tfExactMBoxesPayoff m C γ.1 A * tfJointProb a b π γ s) =
      if A.card = m then
        C * ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ A, γ.1 i = 1),
          tfJointProb a b π γ s else 0 := by
  split_ifs with hA
  · rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hall : ∀ i ∈ A, γ.1 i = 1
    · rw [tfExactMBoxesPayoff_of_mem m C hA hall,
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hall)]
    · simp [hall]
  · exact Finset.sum_eq_zero fun γ _ ↦ by simp [hA]

/-- Optimal $m$-subset selection predicate (Eq. (19)) for Extension II. -/
def IsExactMBoxesOptimalSubset {n k : ℕ} (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (m : ℕ) (s : TFSignal n) (ηStar : TFSubsetCard n m) : Prop :=
  ∀ η : TFSubsetCard n m,
    (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η.1, γ.1 i = 1),
      tfJointProb a b π γ s) ≤
    ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ ηStar.1, γ.1 i = 1),
      tfJointProb a b π γ s

@[simp, grind =] theorem isExactMBoxesOptimalSubset_iff {n k : ℕ} (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (m : ℕ) (s : TFSignal n) (ηStar : TFSubsetCard n m) :
    IsExactMBoxesOptimalSubset a b π m s ηStar ↔
      ∀ η : TFSubsetCard n m,
        (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η.1, γ.1 i = 1),
          tfJointProb a b π γ s) ≤
        ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ ηStar.1, γ.1 i = 1),
          tfJointProb a b π γ s := Iff.rfl

/-- When `tfMarginalProb a b π s ≠ 0` and $a_i, b_i \in [0, 1]$, `IsExactMBoxesOptimalSubset` is
equivalent to maximizing $\beta_\eta(s, \pi)$. -/
theorem isExactMBoxesOptimalSubset_iff_subsetHitProb {n k : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    {π : PMF (TFAllocation n k)} {m : ℕ} {s : TFSignal n} (hs : tfMarginalProb a b π s ≠ 0)
    (ηStar : TFSubsetCard n m) :
    IsExactMBoxesOptimalSubset a b π m s ηStar ↔
      ∀ η : TFSubsetCard n m, tfSubsetHitProb a b π η.1 s ≤ tfSubsetHitProb a b π ηStar.1 s := by
  have hmpos : 0 < tfMarginalProb a b π s :=
    lt_of_le_of_ne (tfMarginalProb_nonneg ha hb π s) (Ne.symm hs)
  simp_rw [isExactMBoxesOptimalSubset_iff, tfSubsetHitProb_def, tfPosteriorProb_def,
    ← Finset.sum_div, div_le_div_iff_of_pos_right hmpos]

/-- When `m = k`, `IsExactMBoxesOptimalSubset` reduces to `IsAllBoxesOptimalAlloc`. -/
theorem isExactMBoxesOptimalSubset_iff_isAllBoxesOptimalAlloc {n k : ℕ} (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) (ηStar : TFSubsetCard n k) :
    IsExactMBoxesOptimalSubset a b π k s ηStar ↔
      IsAllBoxesOptimalAlloc a b π s ((tfAllocationEquivPowersetCard n k).symm ηStar) := by
  have hsingle : ∀ η : TFSubsetCard n k,
      (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η.1, γ.1 i = 1),
        tfJointProb a b π γ s) =
        tfJointProb a b π ((tfAllocationEquivPowersetCard n k).symm η) s := fun η ↦ by
    let γ₀ : TFAllocation n k := (tfAllocationEquivPowersetCard n k).symm η
    rw [Finset.sum_eq_single γ₀]
    · intro γ hfilt hne
      have hnot : ¬ ∀ i ∈ η.1, γ.1 i = 1 := fun hall ↦ by
        have hsub : η.1 ⊆ (tfAllocationEquivPowersetCard n k γ).1 := fun i hi ↦ by simp [hall i hi]
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [(tfAllocationEquivPowersetCard n k γ).2, η.2])
        exact hne ((tfAllocationEquivPowersetCard n k).injective
          (Subtype.ext (heq.symm.trans (congrArg Subtype.val
            ((tfAllocationEquivPowersetCard n k).apply_symm_apply η).symm))))
      exact False.elim (hnot (Finset.mem_filter.mp hfilt).2)
    · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i hi ↦ by simp [γ₀, hi]⟩))
  rw [isExactMBoxesOptimalSubset_iff, isAllBoxesOptimalAlloc_iff]
  simp_rw [hsingle]
  exact ⟨fun h γ ↦ by simpa using h (tfAllocationEquivPowersetCard n k γ),
    fun h η ↦ h ((tfAllocationEquivPowersetCard n k).symm η)⟩

/-- Canonical choice of an optimal $m$-subset $\eta^*(s) \in \mathcal{H}_m$ when `m ≤ n`. -/
noncomputable def exactMBoxesOptimalSubset {n k : ℕ} (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) {m : ℕ} (hm : m ≤ n) (s : TFSignal n) : TFSubsetCard n m :=
  (Finset.exists_max_image Finset.univ
    (fun η : TFSubsetCard n m ↦
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η.1, γ.1 i = 1),
        tfJointProb a b π γ s)
    (Finset.univ_nonempty_iff.mpr (nonempty_tfSubsetCard_iff.mpr hm))).choose

theorem isExactMBoxesOptimalSubset_exactMBoxesOptimalSubset {n k : ℕ} (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) {m : ℕ} (hm : m ≤ n) (s : TFSignal n) :
    IsExactMBoxesOptimalSubset a b π m s (exactMBoxesOptimalSubset a b π hm s) := fun η ↦
  (Finset.exists_max_image Finset.univ
    (fun η' : TFSubsetCard n m ↦
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η'.1, γ.1 i = 1),
        tfJointProb a b π γ s)
    (Finset.univ_nonempty_iff.mpr (nonempty_tfSubsetCard_iff.mpr hm))).choose_spec.2
    η (Finset.mem_univ η)

private lemma sum_tfExactMBoxesPayoff_le_of_isExactMBoxesOptimalSubset {n k m : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (s : TFSignal n) {ηStar : TFSubsetCard n m}
    (hη : IsExactMBoxesOptimalSubset a b π m s ηStar) (A : Finset (Fin n)) :
    (∑ γ : TFAllocation n k, tfExactMBoxesPayoff m C γ.1 A * tfJointProb a b π γ s) ≤
      ∑ γ : TFAllocation n k, tfExactMBoxesPayoff m C γ.1 ηStar.1 * tfJointProb a b π γ s := by
  rw [sum_tfExactMBoxesPayoff_mul_jointProb, sum_tfExactMBoxesPayoff_mul_jointProb,
    ite_eq_left_iff.mpr fun hne ↦ False.elim (hne ηStar.2)]
  split_ifs with hA
  · exact mul_le_mul_of_nonneg_left (hη ⟨A, hA⟩) hC
  · exact mul_nonneg hC (Finset.sum_nonneg fun γ _ ↦ tfJointProb_nonneg ha hb π γ s)

/-- Optimality of tagging `ηStar s` over all deterministic strategies in Extension II. -/
theorem tfExactMBoxesStrategyExpectedReward_le_of_isExactMBoxesOptimalSubset {n k m : ℕ}
    (_hm : m ≤ k) (_hk : k ≤ n) {C : ℝ} (hC : 0 ≤ C) {a b : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k))
    (I : TFSignal n → Finset (Fin n)) {ηStar : TFSignal n → TFSubsetCard n m}
    (hη : ∀ s, IsExactMBoxesOptimalSubset a b π m s (ηStar s)) :
    tfExactMBoxesStrategyExpectedReward m C a b π I ≤
      tfExactMBoxesStrategyExpectedReward m C a b π (fun s ↦ (ηStar s).1) := by
  simp_rw [tfExactMBoxesStrategyExpectedReward_def, mul_assoc, ← tfJointProb_def]
  exact Finset.sum_le_sum fun s _ ↦
    sum_tfExactMBoxesPayoff_le_of_isExactMBoxesOptimalSubset hC ha hb π s (hη s) (I s)

/-- Optimality of tagging `ηStar s` over all randomized strategies respecting budget `m`. -/
theorem tfExactMBoxesRandStrategyExpectedReward_le_of_isExactMBoxesOptimalSubset {n k m : ℕ}
    (_hm : m ≤ k) (_hk : k ≤ n) {C : ℝ} (hC : 0 ≤ C) {a b : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k))
    (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m})
    {ηStar : TFSignal n → TFSubsetCard n m}
    (hη : ∀ s, IsExactMBoxesOptimalSubset a b π m s (ηStar s)) :
    tfExactMBoxesRandStrategyExpectedReward C a b π μ ≤
      tfExactMBoxesStrategyExpectedReward m C a b π (fun s ↦ (ηStar s).1) := by
  rw [tfExactMBoxesRandStrategyExpectedReward_def, tfExactMBoxesStrategyExpectedReward_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_; simp_rw [mul_assoc, ← tfJointProb_def]
  exact sum_rand_le_opt a b π s (μ s) (fun γ A ↦ tfExactMBoxesPayoff m C γ A.1) _
    (fun A ↦ sum_tfExactMBoxesPayoff_le_of_isExactMBoxesOptimalSubset hC ha hb π s (hη s) A.1)

/-- Conditional expected reward given `s` in Extension II equals $C \beta_{\eta^*(s)}(s, \pi)$. -/
theorem integral_tfMeasure_cond_snd_tfExactMBoxesPayoff {n k m : ℕ} (C : ℝ) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) (ηStar : TFSignal n → TFSubsetCard n m) {s : TFSignal n}
    (hs : tfMarginalProb a b π s ≠ 0) :
    (∫ ω, tfExactMBoxesPayoff m C ω.1.1 (ηStar ω.2).1
      ∂((tfMeasure a b ha hb π)[|{ω | ω.2 = s}])) =
      C * tfSubsetHitProb a b π (ηStar s).1 s := by
  rw [integral_tfMeasure_cond_snd_eq_sum a b ha hb π
    (fun γ s' ↦ tfExactMBoxesPayoff m C γ.1 (ηStar s').1) hs,
    tfSubsetHitProb_def, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [tfExactMBoxesPayoff_def, (ηStar s).2, true_and, mul_ite, mul_zero]; split_ifs <;> ring

/-- Optimal unconditional expected reward $C \sum_{s \in \Sigma} p(s \mid \pi)
\max_{\eta \in \mathcal{H}_m} \beta_\eta(s, \pi)$ in Extension II (`m ≤ n`). -/
noncomputable def tfExactMBoxesOptimalReward {n k m : ℕ} (hm : m ≤ n) (C : ℝ) (a b : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) : ℝ :=
  have : Nonempty (TFSubsetCard n m) := nonempty_tfSubsetCard_iff.mpr hm
  C * ∑ s : TFSignal n, tfMarginalProb a b π s *
    Finset.univ.sup' Finset.univ_nonempty
      (fun η : TFSubsetCard n m ↦ tfSubsetHitProb a b π η.1 s)

/-- Any selection `ηStar` satisfying `IsExactMBoxesOptimalSubset` achieves
`tfExactMBoxesOptimalReward`. -/
theorem tfExactMBoxesStrategyExpectedReward_eq_tfExactMBoxesOptimalReward {n k m : ℕ}
    (hm : m ≤ n) (C : ℝ) {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k))
    {ηStar : TFSignal n → TFSubsetCard n m}
    (hη : ∀ s, IsExactMBoxesOptimalSubset a b π m s (ηStar s)) :
    tfExactMBoxesStrategyExpectedReward m C a b π (fun s ↦ (ηStar s).1) =
      tfExactMBoxesOptimalReward hm C a b π := by
  have : Nonempty (TFSubsetCard n m) := nonempty_tfSubsetCard_iff.mpr hm
  rw [tfExactMBoxesStrategyExpectedReward_def, tfExactMBoxesOptimalReward, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; simp_rw [mul_assoc, ← tfJointProb_def]
  rw [sum_tfExactMBoxesPayoff_mul_jointProb,
    ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (ηStar s).2)]
  by_cases hs : tfMarginalProb a b π s = 0
  · rw [hs, zero_mul, mul_zero, mul_eq_zero]
    exact Or.inr (Finset.sum_eq_zero fun γ _ ↦ by
      rw [tfJointProb_def]; exact mul_tfCondSignalProb_eq_zero_of_tfMarginalProb_eq_zero ha hb hs γ)
  · have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun η : TFSubsetCard n m ↦ tfSubsetHitProb a b π η.1 s) =
        tfSubsetHitProb a b π (ηStar s).1 s :=
      le_antisymm (Finset.sup'_le _ _ fun η _ ↦
        (isExactMBoxesOptimalSubset_iff_subsetHitProb ha hb hs (ηStar s)).mp (hη s) η)
        (Finset.le_sup' (fun η : TFSubsetCard n m ↦ tfSubsetHitProb a b π η.1 s)
          (Finset.mem_univ _))
    rw [hsup, tfSubsetHitProb_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [tfJointProb_def, ← tfPosteriorProb_mul_tfMarginalProb γ hs]; ring

/-- Unconditional optimal reward identity for Extension II (`GraLiSon.tex` line 496). -/
theorem tfExactMBoxesOptimalReward_eq_sum_max {n k m : ℕ} (hm : m ≤ n) (C : ℝ)
    {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (π : PMF (TFAllocation n k)) :
    have : Nonempty (TFSubsetCard n m) := nonempty_tfSubsetCard_iff.mpr hm
    tfExactMBoxesOptimalReward hm C a b π =
      C * ∑ s : TFSignal n,
        Finset.univ.sup' Finset.univ_nonempty
          (fun η : TFSubsetCard n m ↦
            ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η.1, γ.1 i = 1),
              (π γ).toReal * tfCondSignalProb a b γ.1 s) := by
  have : Nonempty (TFSubsetCard n m) := nonempty_tfSubsetCard_iff.mpr hm
  rw [tfExactMBoxesOptimalReward]
  refine congrArg (C * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [mul_comm (tfMarginalProb a b π s)]
  refine sup'_mul_eq_sup' (tfMarginalProb_nonneg ha hb π s) _ _ fun η ↦ ?_
  by_cases hs : tfMarginalProb a b π s = 0
  · simp only [tfSubsetHitProb_def, tfPosteriorProb_def, hs, div_zero, Finset.sum_const_zero,
      zero_mul]
    symm; exact Finset.sum_eq_zero fun γ _ ↦
      mul_tfCondSignalProb_eq_zero_of_tfMarginalProb_eq_zero ha hb hs γ
  · rw [tfSubsetHitProb_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ ↦ tfPosteriorProb_mul_tfMarginalProb γ hs

/-- Counterexample showing greedy lowest-`α_i` selection fails in Extension II (`GraLiSon.tex`
lines 499–500): for `n = 5, k = 2, m = 2`, `a = b = 3/4`, `s = (1, 1, 1, 1, 1)`, and prior
`(10, 8, 4, 3) / 25` on `(1,0,1,0,0), (0,1,0,1,0), (1,0,0,0,1), (0,1,0,0,1)`, we have
`α = (11/25, 14/25, 15/25, 17/25, 18/25)`, yet `β_{0,1}(s, π) = 0 < 2/5 = β_{0,2}(s, π)`. -/
theorem tfExactMBoxes_greedy_alpha_counterexample :
    let a : Fin 5 → ℝ := fun _ ↦ 3 / 4
    let b : Fin 5 → ℝ := fun _ ↦ 3 / 4
    let s : TFSignal 5 := fun _ ↦ 1
    let γ₁ : TFAllocation 5 2 := ⟨![1, 0, 1, 0, 0], by decide⟩
    let γ₂ : TFAllocation 5 2 := ⟨![0, 1, 0, 1, 0], by decide⟩
    let γ₃ : TFAllocation 5 2 := ⟨![1, 0, 0, 0, 1], by decide⟩
    let γ₄ : TFAllocation 5 2 := ⟨![0, 1, 0, 0, 1], by decide⟩
    let w : TFAllocation 5 2 → ℝ≥0∞ := fun γ ↦
      if γ = γ₁ then ENNReal.ofReal (10 / 25) else if γ = γ₂ then ENNReal.ofReal (8 / 25)
      else if γ = γ₃ then ENNReal.ofReal (4 / 25) else if γ = γ₄ then ENNReal.ofReal (3 / 25)
      else 0
    have hw : ∑ γ : TFAllocation 5 2, w γ = 1 := by
      have hne : γ₁ ≠ γ₂ ∧ γ₁ ≠ γ₃ ∧ γ₁ ≠ γ₄ ∧ γ₂ ≠ γ₃ ∧ γ₂ ≠ γ₄ ∧ γ₃ ≠ γ₄ := by decide
      rcases hne with ⟨h12, h13, h14, h23, h24, h34⟩
      rw [← Finset.sum_subset (Finset.subset_univ ({γ₁, γ₂, γ₃, γ₄} : Finset (TFAllocation 5 2)))
        (fun γ _ hmem ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
          simp [w, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2])]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14, h23,
        h24, h34, or_self, not_false_eq_true, Finset.sum_singleton, w, ↓reduceIte, h12.symm,
        h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    let π : PMF (TFAllocation 5 2) := PMF.ofFintype w hw
    tfEmptyBoxProb a b π 0 s = 11 / 25 ∧ tfEmptyBoxProb a b π 1 s = 14 / 25 ∧
    tfEmptyBoxProb a b π 2 s = 15 / 25 ∧ tfEmptyBoxProb a b π 3 s = 17 / 25 ∧
    tfEmptyBoxProb a b π 4 s = 18 / 25 ∧ tfSubsetHitProb a b π {0, 1} s = 0 ∧
    tfSubsetHitProb a b π {0, 2} s = 2 / 5 ∧
    ¬ IsExactMBoxesOptimalSubset a b π 2 s ⟨{0, 1}, by decide⟩ := by
  intro a b s γ₁ γ₂ γ₃ γ₄ w hw π
  have hne : γ₁ ≠ γ₂ ∧ γ₁ ≠ γ₃ ∧ γ₁ ≠ γ₄ ∧ γ₂ ≠ γ₃ ∧ γ₂ ≠ γ₄ ∧ γ₃ ≠ γ₄ := by decide
  rcases hne with ⟨h12, h13, h14, h23, h24, h34⟩
  have hcond : ∀ γ : TFAllocation 5 2, tfCondSignalProb a b γ.1 s = 9 / 1024 := fun γ ↦ by
    have hcell : ((γ, s) ∈ tfZeroCell 5 2 0 0) :=
      mem_tfZeroCell.mpr ⟨by simp [tfFalseZeroCount_def, s], by simp [tfZeroCount_def, s]⟩
    change tfCondSignalProb (Function.const (Fin 5) (3 / 4))
      (Function.const (Fin 5) (3 / 4)) (γ, s).1 (γ, s).2 = 9 / 1024
    rw [tfCondSignalProb_eq_tfIdentCondProb hcell, tfIdentCondProb_def]; norm_num
  have hmarg : tfMarginalProb a b π s = 9 / 1024 := by
    rw [tfMarginalProb_eq_sum_mul]; simp_rw [hcond, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
  have hpost : ∀ γ : TFAllocation 5 2, tfPosteriorProb a b π γ s = (π γ).toReal := fun γ ↦ by
    rw [tfPosteriorProb_eq_div, hcond, hmarg]; field_simp
  have hw_real : ∀ γ : TFAllocation 5 2, (π γ).toReal =
      (if γ = γ₁ then (10 / 25 : ℝ) else 0) + (if γ = γ₂ then (8 / 25 : ℝ) else 0) +
      (if γ = γ₃ then (4 / 25 : ℝ) else 0) + (if γ = γ₄ then (3 / 25 : ℝ) else 0) := fun γ ↦ by
    change (w γ).toReal = _
    by_cases h1 : γ = γ₁ <;> by_cases h2 : γ = γ₂ <;>
      by_cases h3 : γ = γ₃ <;> by_cases h4 : γ = γ₄ <;>
      simp [w, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34,
        h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm] <;> norm_num
  have hsum_pred : ∀ (P : TFAllocation 5 2 → Prop) [DecidablePred P],
      (∑ γ ∈ Finset.univ.filter P, tfPosteriorProb a b π γ s) =
        (if P γ₁ then (10 / 25 : ℝ) else 0) + (if P γ₂ then (8 / 25 : ℝ) else 0) +
        (if P γ₃ then (4 / 25 : ℝ) else 0) + (if P γ₄ then (3 / 25 : ℝ) else 0) := fun P _ ↦ by
    have hpt : ∀ (γ₀ : TFAllocation 5 2) (c : ℝ),
        (∑ γ : TFAllocation 5 2, if P γ then (if γ = γ₀ then c else 0) else 0) =
          if P γ₀ then c else 0 := fun γ₀ c ↦ by rw [Finset.sum_eq_single γ₀] <;> simp_all
    simp_rw [hpost, hw_real, Finset.sum_add_distrib, Finset.sum_filter, hpt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hopt ↦ ?_⟩
  all_goals try (rw [tfEmptyBoxProb_def, hsum_pred]; simp [γ₁, γ₂, γ₃, γ₄]; norm_num)
  · rw [tfSubsetHitProb_def, hsum_pred]; simp [γ₁, γ₂, γ₃, γ₄]
  · rw [tfSubsetHitProb_def, hsum_pred]; simp [γ₁, γ₂, γ₃, γ₄]; norm_num
  · have h01 : tfSubsetHitProb a b π {0, 1} s = 0 := by
      rw [tfSubsetHitProb_def, hsum_pred]; simp [γ₁, γ₂, γ₃, γ₄]
    have h02 : tfSubsetHitProb a b π {0, 2} s = 2 / 5 := by
      rw [tfSubsetHitProb_def, hsum_pred]; simp [γ₁, γ₂, γ₃, γ₄]; norm_num
    linarith [(isExactMBoxesOptimalSubset_iff_subsetHitProb
      (fun _ ↦ by norm_num [a]) (fun _ ↦ by norm_num [b]) (by rw [hmarg]; norm_num)
      ⟨{0, 1}, by decide⟩).mp hopt ⟨{0, 2}, by decide⟩]

/-! ### 4. Symmetric Case for Extension II (Section 6.2, lines 502–506) -/

/-- Under the uniform prior $\pi_*$ and $1/2 \le a, b < 1$, the Extension II objective is a positive
multiple of $\sum_{\gamma : \forall i \in \eta,\, \gamma_i = 1}
\left(\frac{(1 - a)(1 - b)}{a b}\right)^{M_1(\gamma, s)}$. -/
theorem sum_filter_subset_tfJointProb_uniform_eq {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (η : Finset (Fin n)) (s : TFSignal n) :
    (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η, γ.1 i = 1),
      tfJointProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfUniformPrior n k hk) γ s) =
      ((1 / (n.choose k : ℝ)) *
        tfIdentCondProb n k a b ((k + tfZeroCount s) - n) (tfZeroCount s) /
        (((1 - a) * (1 - b)) / (a * b)) ^ ((k + tfZeroCount s) - n)) *
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η, γ.1 i = 1),
        (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s := by
  have hrpos : 0 < ((1 - a) * (1 - b)) / (a * b) :=
    div_pos (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2))
      (mul_pos (by linarith [ha.1]) (by linarith [hb.1]))
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hbnd := tfFalseZeroCount_bounds γ s
  have hcell : ((γ, s) ∈ tfZeroCell n k (tfFalseZeroCount γ.1 s) (tfZeroCount s)) :=
    mem_tfZeroCell.mpr ⟨rfl, rfl⟩
  rw [tfJointProb_def, toReal_tfUniformPrior, tfCondSignalProb_eq_tfIdentCondProb hcell a b,
    tfIdentCondProb_eq_min_mul_pow (by linarith [ha.1]) (by linarith [hb.1]) hbnd]
  have hpow : (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s =
      (((1 - a) * (1 - b)) / (a * b)) ^ ((k + tfZeroCount s) - n) *
        (((1 - a) * (1 - b)) / (a * b)) ^ (tfFalseZeroCount γ.1 s - ((k + tfZeroCount s) - n)) := by
    rw [← pow_add, Nat.add_sub_of_le hbnd.1]
  rw [hpow]; field_simp [(pow_pos hrpos _).ne']

/-- Equivalence Eq. (19) in the symmetric model (`GraLiSon.tex` line 504). -/
theorem isExactMBoxesOptimalSubset_uniform_iff_sum_pow {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (m : ℕ) (s : TFSignal n)
    (ηStar : TFSubsetCard n m) :
    IsExactMBoxesOptimalSubset (Function.const (Fin n) a) (Function.const (Fin n) b)
      (tfUniformPrior n k hk) m s ηStar ↔
      ∀ η : TFSubsetCard n m,
        (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η.1, γ.1 i = 1),
          (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s) ≤
        ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ ηStar.1, γ.1 i = 1),
          (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s := by
  have hrpos : 0 < ((1 - a) * (1 - b)) / (a * b) :=
    div_pos (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2))
      (mul_pos (by linarith [ha.1]) (by linarith [hb.1]))
  have hpref : 0 < (1 / (n.choose k : ℝ)) *
      tfIdentCondProb n k a b ((k + tfZeroCount s) - n) (tfZeroCount s) /
      (((1 - a) * (1 - b)) / (a * b)) ^ ((k + tfZeroCount s) - n) :=
    div_pos (mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk)))
      (tfIdentCondProb_pos_of_half_le n k ha hb _ _)) (pow_pos hrpos _)
  simp_rw [isExactMBoxesOptimalSubset_iff, sum_filter_subset_tfJointProb_uniform_eq hk ha hb,
    mul_le_mul_iff_right₀ hpref]

private lemma sum_pow_single_swap_lt {n k : ℕ} (hk : k < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (s : TFSignal n) {η : Finset (Fin n)} (hηk : η.card ≤ k) {o₀ z₀ : Fin n}
    (ho₀ : o₀ ∈ η) (hs_o₀ : s o₀ = 1) (hz₀ : z₀ ∉ η) (hs_z₀ : s z₀ = 0) :
    (∑ γ ∈ Finset.univ.filter
        (fun γ : TFAllocation n k ↦ ∀ i ∈ insert z₀ (η.erase o₀), γ.1 i = 1),
      r ^ tfFalseZeroCount γ.1 s) <
    ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η, γ.1 i = 1),
      r ^ tfFalseZeroCount γ.1 s := by
  let η' := insert z₀ (η.erase o₀)
  let Γ₁ := Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η, γ.1 i = 1)
  let Γ₂ := Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η', γ.1 i = 1)
  have hoz : o₀ ≠ z₀ := fun h ↦ hz₀ (h ▸ ho₀)
  have hsplit : ∀ (Γ : Finset (TFAllocation n k)) (u : Fin n),
      (∑ γ ∈ Γ, r ^ tfFalseZeroCount γ.1 s) =
      (∑ γ ∈ Γ.filter (fun γ ↦ γ.1 u = 1), r ^ tfFalseZeroCount γ.1 s) +
      ∑ γ ∈ Γ.filter (fun γ ↦ γ.1 u = 0), r ^ tfFalseZeroCount γ.1 s := fun Γ u ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Γ (fun γ ↦ γ.1 u = 1),
      show Γ.filter (fun γ : TFAllocation n k ↦ ¬ γ.1 u = 1) =
        Γ.filter (fun γ ↦ γ.1 u = 0) by
        ext γ; rcases fin_two_eq_zero_or_one (γ.1 u) <;> simp [*]]
  have hsame : Γ₂.filter (fun γ ↦ γ.1 o₀ = 1) = Γ₁.filter (fun γ ↦ γ.1 z₀ = 1) := by
    ext γ; simp only [Γ₁, Γ₂, η', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    exact ⟨fun ⟨hall, ho1⟩ ↦ ⟨fun i hi ↦ if hio : i = o₀ then hio ▸ ho1 else
        hall i (Or.inr ⟨hio, hi⟩), hall z₀ (Or.inl rfl)⟩,
      fun ⟨hall, hz1⟩ ↦ ⟨fun i hi ↦ hi.elim (fun h ↦ h ▸ hz1) fun ⟨_, hiη⟩ ↦ hall i hiη,
        hall o₀ ho₀⟩⟩
  let swapFn : ∀ γ ∈ Γ₁.filter (fun γ ↦ γ.1 z₀ = 0), TFAllocation n k := fun γ hγ ↦
    have ho : o₀ ∈ (tfAllocationEquivPowersetCard n k γ).1 := by
      simp [(Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2 o₀ ho₀]
    have hz : z₀ ∉ (tfAllocationEquivPowersetCard n k γ).1.erase o₀ := by
      simp [(Finset.mem_filter.mp hγ).2]
    (tfAllocationEquivPowersetCard n k).symm
      ⟨insert z₀ ((tfAllocationEquivPowersetCard n k γ).1.erase o₀), by
        rw [Finset.card_insert_of_notMem hz, Finset.card_erase_of_mem ho,
          (tfAllocationEquivPowersetCard n k γ).2]
        have : 1 ≤ k := (tfAllocationEquivPowersetCard n k γ).2 ▸ Finset.card_pos.mpr ⟨o₀, ho⟩
        omega⟩
  have hbij : (∑ γ ∈ Γ₂.filter (fun γ ↦ γ.1 o₀ = 0), r ^ tfFalseZeroCount γ.1 s) =
      ∑ γ ∈ Γ₁.filter (fun γ ↦ γ.1 z₀ = 0), r ^ (tfFalseZeroCount γ.1 s + 1) := by
    symm
    refine Finset.sum_bij swapFn (fun γ hγ ↦ ?_) (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ ?_)
      (fun γ' hγ' ↦ ?_) (fun γ hγ ↦ ?_)
    · simp only [Γ₁, Γ₂, η', swapFn, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase, tfAllocationEquivPowersetCard_symm_apply_coe] at hγ ⊢
      exact ⟨fun i hi ↦ hi.elim (fun h ↦ by simp [h]) fun ⟨hio, hiη⟩ ↦ by simp [hio, hγ.1 i hiη],
        by simp [hoz]⟩
    · have h1 := congrArg (fun x ↦ (tfAllocationEquivPowersetCard n k x).1) heq
      simp only [swapFn, Equiv.apply_symm_apply] at h1
      have ho₁ : o₀ ∈ (tfAllocationEquivPowersetCard n k γ₁).1 := by
        simp [(Finset.mem_filter.mp (Finset.mem_filter.mp hγ₁).1).2 o₀ ho₀]
      have ho₂ : o₀ ∈ (tfAllocationEquivPowersetCard n k γ₂).1 := by
        simp [(Finset.mem_filter.mp (Finset.mem_filter.mp hγ₂).1).2 o₀ ho₀]
      have h2 := congrArg (fun S : Finset (Fin n) ↦ S.erase z₀) h1
      rw [Finset.erase_insert (by simp [(Finset.mem_filter.mp hγ₁).2]),
        Finset.erase_insert (by simp [(Finset.mem_filter.mp hγ₂).2])] at h2
      exact (tfAllocationEquivPowersetCard n k).injective (Subtype.ext (by
        rw [← Finset.insert_erase ho₁, ← Finset.insert_erase ho₂, h2]))
    · have hz' : z₀ ∈ (tfAllocationEquivPowersetCard n k γ').1 := by
        simp [(Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).2 z₀ (Finset.mem_insert_self _ _)]
      have ho' : o₀ ∉ (tfAllocationEquivPowersetCard n k γ').1.erase z₀ := by
        simp [(Finset.mem_filter.mp hγ').2]
      let γ : TFAllocation n k := (tfAllocationEquivPowersetCard n k).symm
        ⟨insert o₀ ((tfAllocationEquivPowersetCard n k γ').1.erase z₀), by
          rw [Finset.card_insert_of_notMem ho', Finset.card_erase_of_mem hz',
            (tfAllocationEquivPowersetCard n k γ').2]
          have : 1 ≤ k := (tfAllocationEquivPowersetCard n k γ').2 ▸ Finset.card_pos.mpr ⟨z₀, hz'⟩
          omega⟩
      refine ⟨γ, ?_, (tfAllocationEquivPowersetCard n k).injective (Subtype.ext ?_)⟩
      · simp only [Γ₁, Finset.mem_filter, Finset.mem_univ, true_and, γ,
          tfAllocationEquivPowersetCard_symm_apply_coe]
        refine ⟨fun i hi ↦ ?_, by simp [hoz.symm]⟩
        by_cases hio : i = o₀
        · simp [hio]
        · have hiz : i ≠ z₀ := fun h ↦ hz₀ (h ▸ hi)
          have hi_in : γ'.1 i = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).2 i
            (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hio, hi⟩)))
          simp [hio, hiz, hi_in]
      · simp only [swapFn, γ, Equiv.apply_symm_apply, Finset.erase_insert ho',
          Finset.insert_erase hz']
    · congr 1; rw [tfFalseZeroCount_eq_card_filter, tfFalseZeroCount_eq_card_filter]
      have hset : Finset.univ.filter (fun i : Fin n ↦ (swapFn γ hγ).1 i = 1 ∧ s i = 0) =
          insert z₀ (Finset.univ.filter (fun i : Fin n ↦ γ.1 i = 1 ∧ s i = 0)) := by
        ext i; simp only [swapFn, tfAllocationEquivPowersetCard_symm_apply_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
          coe_tfAllocationEquivPowersetCard_apply, ite_eq_left_iff, zero_ne_one, imp_false,
          Classical.not_not]
        exact ⟨fun ⟨h, hs0⟩ ↦ h.elim Or.inl fun ⟨_, hi1⟩ ↦ Or.inr ⟨hi1, hs0⟩,
          fun h ↦ h.elim (fun hiz ↦ hiz.symm ▸ ⟨Or.inl rfl, hs_z₀⟩) fun ⟨hi1, hs0⟩ ↦
            ⟨Or.inr ⟨fun hio ↦ absurd ((hio ▸ hs0).symm.trans hs_o₀) (by decide), hi1⟩, hs0⟩⟩
      rw [hset, Finset.card_insert_of_notMem (by simp [(Finset.mem_filter.mp hγ).2])]
  have hnonempty : (Γ₁.filter (fun γ ↦ γ.1 z₀ = 0)).Nonempty := by
    obtain ⟨C, hCU, hCcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ \ η).erase z₀)
      (n := k - η.card) (by
        have hzU : z₀ ∈ Finset.univ \ η := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z₀, hz₀⟩
        rw [Finset.card_erase_of_mem hzU, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega)
    let γ₀ : TFAllocation n k := (tfAllocationEquivPowersetCard n k).symm
      ⟨η ∪ C, by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hiη hiC ↦
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hCU hiC))).2 hiη), hCcard]; omega⟩
    exact ⟨γ₀, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [γ₀, hi]⟩,
        by simp [γ₀, Finset.mem_union, hz₀, show z₀ ∉ C from
          fun hzC ↦ (Finset.ne_of_mem_erase (hCU hzC)) rfl]⟩⟩
  change (∑ γ ∈ Γ₂, r ^ tfFalseZeroCount γ.1 s) < ∑ γ ∈ Γ₁, r ^ tfFalseZeroCount γ.1 s
  rw [hsplit Γ₂ o₀, hsplit Γ₁ z₀, hsame, hbij, add_lt_add_iff_left]
  refine Finset.sum_lt_sum_of_nonempty hnonempty fun γ _ ↦ ?_
  rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hr0 _) hr1

private lemma sum_pow_eq_of_finset_perm {n k : ℕ} (r : ℝ) (s : TFSignal n)
    {η₁ η₂ : Finset (Fin n)} (hcard : η₁.card = η₂.card)
    {S : Finset (Fin n)} (hsub₁ : η₁ \ η₂ ⊆ S) (hsub₂ : η₂ \ η₁ ⊆ S)
    (hconst : ∀ i ∈ S, ∀ j ∈ S, s i = s j) :
    (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η₁, γ.1 i = 1),
      r ^ tfFalseZeroCount γ.1 s) =
    ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η₂, γ.1 i = 1),
      r ^ tfFalseZeroCount γ.1 s := by
  have hdiff : (η₁ \ η₂).card = (η₂ \ η₁).card := by
    have := Finset.card_sdiff_add_card_inter η₁ η₂
    have := Finset.card_sdiff_add_card_inter η₂ η₁; rw [Finset.inter_comm] at this; omega
  let e : (η₁ \ η₂ : Finset (Fin n)) ≃ (η₂ \ η₁ : Finset (Fin n)) := Finset.equivOfCardEq hdiff
  let f : Fin n → Fin n := fun i ↦
    if h1 : i ∈ η₁ \ η₂ then (e ⟨i, h1⟩).1
    else if h2 : i ∈ η₂ \ η₁ then (e.symm ⟨i, h2⟩).1 else i
  have hdisj : Disjoint (η₁ \ η₂) (η₂ \ η₁) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hf_mem₁ : ∀ {i} (h1 : i ∈ η₁ \ η₂), f i = (e ⟨i, h1⟩).1 :=
    fun _ ↦ by dsimp [f]; split_ifs; rfl
  have hf_mem₂ : ∀ {i}, i ∉ η₁ \ η₂ → (h2 : i ∈ η₂ \ η₁) → f i = (e.symm ⟨i, h2⟩).1 :=
    fun _ _ ↦ by dsimp [f]; split_ifs; rfl
  have hf_out : ∀ {i}, i ∉ η₁ \ η₂ → i ∉ η₂ \ η₁ → f i = i := fun _ _ ↦ by dsimp [f]; split_ifs; rfl
  have hinv : ∀ i, f (f i) = i := fun i ↦ by
    by_cases h1 : i ∈ η₁ \ η₂
    · have hy := (e ⟨i, h1⟩).2; rw [hf_mem₁ h1, hf_mem₂ (Finset.disjoint_right.mp hdisj hy) hy]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨i, h1⟩)
    · by_cases h2 : i ∈ η₂ \ η₁
      · rw [hf_mem₂ h1 h2, hf_mem₁ (e.symm ⟨i, h2⟩).2]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨i, h2⟩)
      · rw [hf_out h1 h2, hf_out h1 h2]
  let σ : Fin n ≃ Fin n := ⟨f, f, hinv, hinv⟩
  have hσ_s : ∀ i, s (σ i) = s i := fun i ↦ by
    change s (f i) = s i; dsimp only [f]; split_ifs with h1 h2
    · exact hconst _ (hsub₂ (e ⟨i, h1⟩).2) _ (hsub₁ h1)
    · exact hconst _ (hsub₁ (e.symm ⟨i, h2⟩).2) _ (hsub₂ h2)
    · rfl
  have hσ_η : ∀ i, i ∈ η₁ ↔ σ i ∈ η₂ := fun i ↦ by
    change i ∈ η₁ ↔ f i ∈ η₂; dsimp only [f]; split_ifs with h1 h2
    · exact ⟨fun _ ↦ (Finset.mem_sdiff.mp (e ⟨i, h1⟩).2).1, fun _ ↦ (Finset.mem_sdiff.mp h1).1⟩
    · exact ⟨fun hi ↦ False.elim ((Finset.mem_sdiff.mp h2).2 hi),
        fun hy ↦ False.elim ((Finset.mem_sdiff.mp (e.symm ⟨i, h2⟩).2).2 hy)⟩
    · by_cases hi1 : i ∈ η₁
      · exact ⟨fun _ ↦ by by_contra hi2; exact h1 (Finset.mem_sdiff.mpr ⟨hi1, hi2⟩), fun _ ↦ hi1⟩
      · exact ⟨fun h ↦ False.elim (hi1 h), fun h ↦ False.elim (h2 (Finset.mem_sdiff.mpr ⟨h, hi1⟩))⟩
  let act : TFAllocation n k → TFAllocation n k := fun γ ↦
    ⟨fun j ↦ γ.1 (σ.symm j), by rw [Equiv.sum_comp σ.symm (fun j ↦ (γ.1 j : ℕ))]; exact γ.2⟩
  refine Finset.sum_bij (fun γ _ ↦ act γ) (fun γ hγ ↦ ?_) (fun γ₁ _ γ₂ _ heq ↦ ?_)
    (fun γ' hγ' ↦ ?_) (fun γ _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, act] at hγ ⊢
    intro j hj; exact hγ (σ.symm j) ((hσ_η (σ.symm j)).mpr (by simpa using hj))
  · apply Subtype.ext; funext i; simpa [act] using congrFun (congrArg Subtype.val heq) (σ i)
  · refine ⟨⟨fun i ↦ γ'.1 (σ i), by rw [Equiv.sum_comp σ (fun i ↦ (γ'.1 i : ℕ))]; exact γ'.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
        (Finset.mem_filter.mp hγ').2 (σ i) ((hσ_η i).mp hi)⟩,
      Subtype.ext (funext fun j ↦ by simp [act])⟩
  · congr 1; rw [tfFalseZeroCount_eq_card_filter, tfFalseZeroCount_eq_card_filter]
    refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ?_)
    · rcases Finset.mem_filter.mp hi with ⟨_, hi1, hs0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [act, hi1], (hσ_s i).trans hs0⟩
    · rcases Finset.mem_filter.mp hj with ⟨_, hj1, hs0⟩
      refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, ?_⟩, σ.apply_symm_apply j⟩
      rw [← hσ_s (σ.symm j), σ.apply_symm_apply]; exact hs0

private lemma card_inter_zero_add_one {n : ℕ} (s : TFSignal n) (η : Finset (Fin n)) :
    (η ∩ Finset.univ.filter (fun i : Fin n ↦ s i = 0)).card +
      (η ∩ Finset.univ.filter (fun i : Fin n ↦ s i = 1)).card = η.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
    absurd ((Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2) (by decide))]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and]; rcases fin_two_eq_zero_or_one (s i) with hs | hs <;> simp [hs]

private lemma card_inter_zero_ge_sub {n m : ℕ} (s : TFSignal n) {η : Finset (Fin n)}
    (hη : η.card = m) :
    m - (n - tfZeroCount s) ≤ (η ∩ Finset.univ.filter (fun i : Fin n ↦ s i = 0)).card := by
  have hp := card_inter_zero_add_one s η; rw [hη] at hp
  have hle : (η ∩ Finset.univ.filter (fun i : Fin n ↦ s i = 1)).card ≤ n - tfZeroCount s :=
    (card_filter_one_eq_sub_tfZeroCount s) ▸ Finset.card_le_card Finset.inter_subset_right
  omega

/-- Exact characterization of symmetric optimal $m$-subsets in Extension II (`GraLiSon.tex`
lines 505–506) when `m ≤ k < n`, $1/2 \le a, b < 1$, and $(a, b) \ne (1/2, 1/2)$:
- if $m \le n - M(s)$, `ηStar` is optimal iff every site in `ηStar` has $s_i = 1$;
- if $n - M(s) < m$, `ηStar` is optimal iff `ηStar` contains every site with $s_i = 1$. -/
theorem isExactMBoxesOptimalSubset_uniform_iff {n k m : ℕ} (hm : m ≤ k) (hk : k < n)
    {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (hne : a ≠ 1 / 2 ∨ b ≠ 1 / 2)
    (s : TFSignal n) (ηStar : TFSubsetCard n m) :
    IsExactMBoxesOptimalSubset (Function.const (Fin n) a) (Function.const (Fin n) b)
      (tfUniformPrior n k hk.le) m s ηStar ↔
      if m ≤ n - tfZeroCount s then ∀ i ∈ ηStar.1, s i = 1
      else ∀ i : Fin n, s i = 1 → i ∈ ηStar.1 := by
  rcases odds_ratio_mem_Ioo ha hb hne with ⟨hr0, hr1⟩
  let Z := Finset.univ.filter (fun i : Fin n ↦ s i = 0)
  let O := Finset.univ.filter (fun i : Fin n ↦ s i = 1)
  have hZcard : Z.card = tfZeroCount s := (tfZeroCount_eq_card_filter_zero s).symm
  have hOcard : O.card = n - tfZeroCount s := card_filter_one_eq_sub_tfZeroCount s
  have hdisj : Disjoint O Z := Finset.disjoint_left.mpr fun i hiO hiZ ↦
    absurd ((Finset.mem_filter.mp hiO).2.symm.trans (Finset.mem_filter.mp hiZ).2) (by decide)
  have hpart_any : ∀ η : Finset (Fin n), (η ∩ Z).card + (η ∩ O).card = η.card :=
    fun η ↦ card_inter_zero_add_one s η
  have hmin_iff : ∀ η : TFSubsetCard n m, (η.1 ∩ Z).card = m - (n - tfZeroCount s) ↔
      if m ≤ n - tfZeroCount s then ∀ i ∈ η.1, s i = 1
      else ∀ i : Fin n, s i = 1 → i ∈ η.1 := fun η ↦ by
    split_ifs with hle
    · rw [show m - (n - tfZeroCount s) = 0 by omega, Finset.card_eq_zero,
        Finset.disjoint_iff_inter_eq_empty.symm, Finset.disjoint_left]
      exact ⟨fun h i hi ↦ (fin_two_eq_zero_or_one (s i)).elim
          (fun hs ↦ False.elim (h hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩))) id,
        fun h i hi hiZ ↦ absurd ((Finset.mem_filter.mp hiZ).2.symm.trans (h i hi)) (by decide)⟩
    · have hp := hpart_any η.1; rw [η.2] at hp
      have hsub_iff : (η.1 ∩ O).card = n - tfZeroCount s ↔
          ∀ i : Fin n, s i = 1 → i ∈ η.1 := by
        rw [← hOcard]
        refine ⟨fun h i hi ↦ ?_, fun h ↦ by
          rw [Finset.inter_eq_right.mpr fun i hi ↦ h i (Finset.mem_filter.mp hi).2]⟩
        have heq : η.1 ∩ O = O := Finset.eq_of_subset_of_card_le Finset.inter_subset_right h.ge
        have hiO : i ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [← heq] at hiO; exact (Finset.mem_inter.mp hiO).1
      rw [← hsub_iff]; omega
  have hex : ∃ η₀ : TFSubsetCard n m, (η₀.1 ∩ Z).card = m - (n - tfZeroCount s) := by
    by_cases hle : m ≤ n - tfZeroCount s
    · obtain ⟨A, hAO, hAcard⟩ := Finset.exists_subset_card_eq (by omega : m ≤ O.card)
      exact ⟨⟨A, hAcard⟩, by
        rw [Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hAO hdisj), Finset.card_empty]
        omega⟩
    · obtain ⟨B, hBZ, hBcard⟩ :=
        Finset.exists_subset_card_eq (by omega : m - (n - tfZeroCount s) ≤ Z.card)
      refine ⟨⟨O ∪ B, by rw [Finset.card_union_of_disjoint (Disjoint.mono_right hBZ hdisj),
        hOcard, hBcard]; omega⟩, ?_⟩
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
        Finset.empty_union, Finset.inter_eq_left.mpr hBZ, hBcard]
  have heq_sum : ∀ {A₁ A₂ : Finset (Fin n)}, A₁.card = m → A₂.card = m →
      (A₁ ∩ Z).card = m - (n - tfZeroCount s) → (A₂ ∩ Z).card = m - (n - tfZeroCount s) →
      (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ A₁, γ.1 i = 1),
        (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s) =
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ A₂, γ.1 i = 1),
        (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s := by
    intro A₁ A₂ hc₁ hc₂ hm₁ hm₂
    have h1 := (hmin_iff ⟨A₁, hc₁⟩).mp hm₁; have h2 := (hmin_iff ⟨A₂, hc₂⟩).mp hm₂
    have hconstO : ∀ i ∈ O, ∀ j ∈ O, s i = s j := fun i hi j hj ↦
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have hconstZ : ∀ i ∈ Z, ∀ j ∈ Z, s i = s j := fun i hi j hj ↦
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    by_cases hle : m ≤ n - tfZeroCount s
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hle)] at h1 h2
      exact sum_pow_eq_of_finset_perm _ s (hc₁.trans hc₂.symm)
        (Finset.sdiff_subset.trans fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1 i hi⟩)
        (Finset.sdiff_subset.trans fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2 i hi⟩)
        hconstO
    · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hle hp)] at h1 h2
      exact sum_pow_eq_of_finset_perm _ s (hc₁.trans hc₂.symm)
        (fun i hi ↦ (fin_two_eq_zero_or_one (s i)).elim
          (fun hs0 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs0⟩)
          (fun hs1 ↦ False.elim ((Finset.mem_sdiff.mp hi).2 (h2 i hs1))))
        (fun i hi ↦ (fin_two_eq_zero_or_one (s i)).elim
          (fun hs0 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs0⟩)
          (fun hs1 ↦ False.elim ((Finset.mem_sdiff.mp hi).2 (h1 i hs1))))
        hconstZ
  have hlt_of_min : ∀ η₁ η₂ : TFSubsetCard n m,
      (η₁.1 ∩ Z).card = m - (n - tfZeroCount s) → (η₁.1 ∩ Z).card < (η₂.1 ∩ Z).card →
      (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η₂.1, γ.1 i = 1),
        (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s) <
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ η₁.1, γ.1 i = 1),
        (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s := by
    intro η₁ η₂ hmin₁ hltZ
    suffices hind : ∀ d : ℕ, ∀ A₁ A₂ : Finset (Fin n),
        (A₁ \ A₂).card = d → A₁.card = m → A₂.card = m →
        (A₁ ∩ Z).card = m - (n - tfZeroCount s) → (A₁ ∩ Z).card < (A₂ ∩ Z).card →
        (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ A₂, γ.1 i = 1),
          (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s) <
        ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ A₁, γ.1 i = 1),
          (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s from
      hind _ η₁.1 η₂.1 rfl η₁.2 η₂.2 hmin₁ hltZ
    intro d; induction d with
    | zero =>
      intro A₁ A₂ hd hc₁ hc₂ _ hltZ
      have := Finset.eq_of_subset_of_card_le
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)) (by omega)
      subst this; omega
    | succ d ih =>
      intro A₁ A₂ hd hc₁ hc₂ hmin₁ hltZ
      have hz_ex : ∃ z₀ ∈ A₂ ∩ Z, z₀ ∉ A₁ := by
        by_contra hno; push Not at hno
        exact Nat.not_lt.mpr (Finset.card_le_card fun i hi ↦
          Finset.mem_inter.mpr ⟨hno i hi, (Finset.mem_inter.mp hi).2⟩) hltZ
      rcases hz_ex with ⟨z₀, hz₀_in, hz₀_not⟩
      rcases Finset.mem_inter.mp hz₀_in with ⟨hz₀₂, hz₀Z⟩
      have hs_z₀ : s z₀ = 0 := (Finset.mem_filter.mp hz₀Z).2
      have ho_ex : ∃ o₀ ∈ A₁ ∩ O, o₀ ∉ A₂ := by
        by_contra hno; push Not at hno
        have hp₁ := hpart_any A₁; have hp₂ := hpart_any A₂
        have hleO := Finset.card_le_card fun i hi ↦
          Finset.mem_inter.mpr ⟨hno i hi, (Finset.mem_inter.mp hi).2⟩
        omega
      rcases ho_ex with ⟨o₀, ho₀_in, ho₀_not⟩
      rcases Finset.mem_inter.mp ho₀_in with ⟨ho₀, ho₀O⟩
      have hs_o₀ : s o₀ = 1 := (Finset.mem_filter.mp ho₀O).2
      let A₂' := insert o₀ (A₂.erase z₀)
      have hoz : o₀ ≠ z₀ := fun h ↦ absurd ((h ▸ hs_o₀).symm.trans hs_z₀) (by decide)
      have ho_er : o₀ ∉ A₂.erase z₀ := fun h ↦ ho₀_not (Finset.mem_of_mem_erase h)
      have hz_not_A₂' : z₀ ∉ A₂' := by simp [A₂', hoz.symm]
      have hA₂'card : A₂'.card = m := by
        rw [Finset.card_insert_of_notMem ho_er, Finset.card_erase_of_mem hz₀₂, hc₂]
        have : 1 ≤ m := hc₂ ▸ Finset.card_pos.mpr ⟨z₀, hz₀₂⟩; omega
      have hA₂_eq : A₂ = insert z₀ (A₂'.erase o₀) := by
        simp only [A₂', Finset.erase_insert ho_er, Finset.insert_erase hz₀₂]
      have hswap_lt : (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ A₂, γ.1 i = 1),
          (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s) <
          ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ ∀ i ∈ A₂', γ.1 i = 1),
            (((1 - a) * (1 - b)) / (a * b)) ^ tfFalseZeroCount γ.1 s := by
        conv_lhs => rw [hA₂_eq]
        exact sum_pow_single_swap_lt hk hr0 hr1 s (hA₂'card ▸ hm)
          (Finset.mem_insert_self o₀ _) hs_o₀ hz_not_A₂' hs_z₀
      have hA₂'Z : (A₂' ∩ Z).card + 1 = (A₂ ∩ Z).card := by
        have h1 : A₂ ∩ Z = insert z₀ (A₂' ∩ Z) := by
          ext i; simp only [A₂', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨hi₂, hiZ⟩ ↦ if hiz : i = z₀ then Or.inl hiz else
              Or.inr ⟨Or.inr ⟨hiz, hi₂⟩, hiZ⟩,
            fun h ↦ h.elim (fun hiz ↦ hiz.symm ▸ ⟨hz₀₂, hz₀Z⟩) fun ⟨h, hiZ⟩ ↦
              ⟨h.elim (fun hio ↦ absurd ((hio ▸ (Finset.mem_filter.mp hiZ).2).symm.trans hs_o₀)
                (by decide)) fun ⟨_, hi₂⟩ ↦ hi₂, hiZ⟩⟩
        rw [h1, Finset.card_insert_of_notMem fun h ↦ hz_not_A₂' (Finset.mem_inter.mp h).1]
      have hdiff' : A₁ \ A₂' = (A₁ \ A₂).erase o₀ := by
        ext i; simp only [A₂', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        refine ⟨fun ⟨hi₁, hi₂⟩ ↦ ⟨fun hio ↦ hi₂ (Or.inl hio), hi₁,
          fun hi₂' ↦ hi₂ (Or.inr ⟨fun hiz ↦ hz₀_not (hiz ▸ hi₁), hi₂'⟩)⟩, ?_⟩
        rintro ⟨hio, hi₁, hi₂'⟩; exact ⟨hi₁, fun h ↦ h.elim hio fun ⟨_, hi⟩ ↦ hi₂' hi⟩
      rcases eq_or_lt_of_le (by omega : (A₁ ∩ Z).card ≤ (A₂' ∩ Z).card) with heq' | hlt'
      · rw [heq_sum hA₂'card hc₁ (heq'.symm.trans hmin₁) hmin₁] at hswap_lt; exact hswap_lt
      · exact hswap_lt.trans (ih A₁ A₂' (by
          rw [hdiff', Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨ho₀, ho₀_not⟩)]; omega)
          hc₁ hA₂'card hmin₁ hlt')
  rw [← hmin_iff ηStar, isExactMBoxesOptimalSubset_uniform_iff_sum_pow hk.le ha hb]
  constructor
  · intro hopt; obtain ⟨η₀, hη₀_min⟩ := hex; have hle := hopt η₀
    refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (card_inter_zero_ge_sub s ηStar.2)
    linarith [hlt_of_min η₀ ηStar hη₀_min (hη₀_min ▸ hgt)]
  · intro heq η
    rcases eq_or_lt_of_le (heq ▸ card_inter_zero_ge_sub s η.2 :
        (ηStar.1 ∩ Z).card ≤ (η.1 ∩ Z).card) with heq' | hlt
    · exact (heq_sum ηStar.2 η.2 heq (heq'.symm.trans heq)).ge
    · exact (hlt_of_min ηStar η heq hlt).le

/-- When `k = n`, every `m`-subset is optimal under the uniform prior (`m ≤ n`). -/
theorem isExactMBoxesOptimalSubset_uniform_of_eq {n m : ℕ} (a b : ℝ)
    (s : TFSignal n) (ηStar : TFSubsetCard n m) :
    IsExactMBoxesOptimalSubset (Function.const (Fin n) a) (Function.const (Fin n) b)
      (tfUniformPrior n n le_rfl) m s ηStar := by
  intro η
  have huniq : ∀ γ : TFAllocation n n, ∀ i : Fin n, γ.1 i = 1 := fun γ i ↦ by
    by_contra h0
    have hi0 : (γ.1 i : ℕ) = 0 := by rcases fin_two_eq_zero_or_one (γ.1 i) <;> simp_all
    exact ((Finset.sum_lt_sum (fun j _ ↦ fin_two_val_le_one (γ.1 j))
      ⟨i, Finset.mem_univ i, by omega⟩).trans_eq (by simp)).ne γ.2
  simp [huniq]

/-- For all `m ≤ k ≤ n`, $1/2 \le a, b < 1$, and $(a, b) \ne (1/2, 1/2)$, the selection rule of
`GraLiSon.tex` lines 505–506 always produces an optimal $m$-subset. -/
theorem isExactMBoxesOptimalSubset_uniform_of_rule {n k m : ℕ} (hm : m ≤ k) (hk : k ≤ n)
    {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (hne : a ≠ 1 / 2 ∨ b ≠ 1 / 2)
    (s : TFSignal n) (ηStar : TFSubsetCard n m)
    (hrule : if m ≤ n - tfZeroCount s then ∀ i ∈ ηStar.1, s i = 1
      else ∀ i : Fin n, s i = 1 → i ∈ ηStar.1) :
    IsExactMBoxesOptimalSubset (Function.const (Fin n) a) (Function.const (Fin n) b)
      (tfUniformPrior n k hk) m s ηStar :=
  hk.lt_or_eq.elim
    (fun hklt ↦ (isExactMBoxesOptimalSubset_uniform_iff hm hklt ha hb hne s ηStar).mpr hrule)
    (fun hkeq ↦ hkeq ▸ isExactMBoxesOptimalSubset_uniform_of_eq a b s ηStar)

/-- Witness showing why `k < n` is needed for the forward direction of
`isExactMBoxesOptimalSubset_uniform_iff`: at `n = 2, k = 2, m = 1, s = (1, 0)`, `{1}` is optimal
even though `s 1 = 0 ≠ 1`. -/
theorem isExactMBoxesOptimalSubset_uniform_eq_counterexample :
    let s : TFSignal 2 := ![1, 0]
    let ηStar : TFSubsetCard 2 1 := ⟨{1}, by decide⟩
    IsExactMBoxesOptimalSubset (Function.const (Fin 2) (3 / 4 : ℝ))
      (Function.const (Fin 2) (3 / 4 : ℝ)) (tfUniformPrior 2 2 le_rfl) 1 s ηStar ∧
    ¬ (if 1 ≤ 2 - tfZeroCount s then ∀ i ∈ ηStar.1, s i = 1
        else ∀ i : Fin 2, s i = 1 → i ∈ ηStar.1) :=
  ⟨isExactMBoxesOptimalSubset_uniform_of_eq _ _ _ _,
    by dsimp; rw [tfZeroCount_eq_card_filter_zero]; decide⟩

end Papers.arxiv_2608_29390
