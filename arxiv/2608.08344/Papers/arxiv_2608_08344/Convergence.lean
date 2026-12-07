module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blessings Mambwe, "PRISM: A Predictive
   Protocol for Permutation Optimization via Landscape Diagnostics", arXiv:2608.08344 (v1),
   https://arxiv.org/abs/2608.08344v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08344.Executor
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.MarkovChain.FiniteEntrance
public import TauCeti.Probability.Process.MarkovChain

/-!
# Operator Portfolios, Reachability, and Almost-Sure Optimum Discovery

Formalizes the identity-move correlation inflation remark (Figure 4), the four-operator
mutation portfolio (Section 5), the finite-step transposition reachability proposition
(Proposition A.1), the almost-sure optimum discovery and elitist fitness monotonicity theorem
(Theorem A.2), and best-ever record convergence (Appendix A) from Section 5 and Appendix A of
Mambwe (2026).

## Main declarations

* `Papers.arxiv_2608_08344.oneMoveAutocorr_diag_eq_one`: identity scramble moves yield unit
  one-move autocorrelation whenever fitness variance is positive (Figure 4).
* `Papers.arxiv_2608_08344.fourOperatorPortfolioPMF`: convex mixture portfolio combining swap,
  insertion, inversion, and scramble mutation kernels (Section 5).
* `Papers.arxiv_2608_08344.elitistKernel_reaches_perm` and
  `Papers.arxiv_2608_08344.elitistKernel_reaches_optima`: every permutation and the global
  optimum set are reachable in finitely many steps with positive probability
  (Proposition A.1).
* `Papers.arxiv_2608_08344.elitist_bestFitness_monotone_ae`,
  `Papers.arxiv_2608_08344.elitist_eventually_hasOptimum_ae`, and
  `Papers.arxiv_2608_08344.elitist_tendsto_prob_hasOptimum_one`: an elitist executor without a
  finite budget never loses its best observed fitness and discovers a global optimum almost surely
  (Theorem A.2).
* `Papers.arxiv_2608_08344.bestRecord` and
  `Papers.arxiv_2608_08344.ae_eventually_bestRecord_eq_maxFitness`: best-ever fitness
  record monotonicity and almost-sure convergence under reachability (Appendix A).

## Source correspondence

* `sections/03_landscapes.tex` (Section 5, Figure 4)
* `sections/a_theory.tex` (Proposition A.1, Theorem A.2, Appendix A)

## Formalization Notes

* `elitistKernel_reaches_perm`, `elitistKernel_reaches_optima`,
  `elitist_eventually_hasOptimum_ae`, `elitist_tendsto_prob_hasOptimum_one`, and
  `elitistKernel_pow_tendsto_one` carry the explicit hypothesis `hm : 2 ≤ m`. This condition is
  implicit in Algorithm 1 (`sections/02_protocol.tex:76`, "replace the worst non-elite member"),
  which presupposes at least one non-elite slot; when `m = 1`, elitist replacement reduces to
  non-worsening `(1+1)` hill-climbing and both reachability and almost-sure optimum discovery fail
  on non-unimodal landscapes (witnessed by `not_reaches_perm_of_m_eq_one` and
  `not_tendsto_prob_hasOptimum_one_of_m_eq_one`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2608_08344

/-- Discrete measurable space on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSpacePermConv {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Discrete measurable singletons on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSingletonClassPermConv {n : ℕ} :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-! ### 1. Identity-Move Correlation Inflation and Four-Operator Portfolio (Section 3) -/

/-- Evaluating one-move autocorrelation on identity scramble pairs
`(sample i, scrambleMove 1 (sample i))` over any indexed sample `S` with positive fitness variance
produces correlation `1`. -/
theorem oneMoveAutocorr_diag_eq_one {n : ℕ} {ι : Type*} (F : Equiv.Perm (Fin n) → ℝ)
    (S : Finset ι) (sample : ι → Equiv.Perm (Fin n))
    (hvar : 0 < sampleSS S (fun i => F (sample i))) :
    oneMoveAutocorr F S (fun i => (sample i, scrambleMove 1 (sample i))) = 1 := by
  have heq : (fun i => F (sample i, scrambleMove 1 (sample i)).2) =
      (fun i => F (sample i)) := by
    funext i
    simp
  have hcov : sampleCov S (fun i => F (sample i, scrambleMove 1 (sample i)).1)
      (fun i => F (sample i, scrambleMove 1 (sample i)).2) =
      sampleSS S (fun i => F (sample i)) := by
    simp only [sampleCov_def, sampleSS_def, heq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
  have hss2 : sampleSS S (fun i => F (sample i, scrambleMove 1 (sample i)).2) =
      sampleSS S (fun i => F (sample i)) := by
    simp only [heq]
  rw [oneMoveAutocorr_def, pearsonCorr_def, hcov, hss2]
  change sampleSS S (fun i => F (sample i)) /
      Real.sqrt (sampleSS S (fun i => F (sample i)) * sampleSS S (fun i => F (sample i))) = 1
  rw [Real.sqrt_mul_self hvar.le, div_self hvar.ne']

/-- Four-operator mutation portfolio combining swap, insertion, inversion, and scramble proposal
distributions according to mixture weights `weights : PMF (Fin 4)` (`sec:landscapes`). -/
noncomputable def fourOperatorPortfolioPMF {n : ℕ}
    (weights : PMF (Fin 4))
    (swapOp insertOp invertOp scrambleOp : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (π : Equiv.Perm (Fin n)) : PMF (Equiv.Perm (Fin n)) :=
  weights.bind fun k =>
    match k with
    | ⟨0, _⟩ => swapOp π
    | ⟨1, _⟩ => insertOp π
    | ⟨2, _⟩ => invertOp π
    | ⟨3, _⟩ => scrambleOp π

/-- If the swap component has positive mixture weight and positive probability of proposing every
transposition, then `fourOperatorPortfolioPMF` also proposes every transposition with positive
probability. -/
theorem pos_fourOperatorPortfolioPMF_of_swap {n : ℕ}
    (weights : PMF (Fin 4))
    (swapOp insertOp invertOp scrambleOp : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (hw0 : 0 < weights 0)
    (hswap : ∀ (a b : Fin n), a ≠ b → ∀ π : Equiv.Perm (Fin n),
      0 < swapOp π (Equiv.swap a b * π))
    (a b : Fin n) (hab : a ≠ b) (π : Equiv.Perm (Fin n)) :
    0 < fourOperatorPortfolioPMF weights swapOp insertOp invertOp scrambleOp π
      (Equiv.swap a b * π) := by
  rw [pos_iff_ne_zero, ← PMF.mem_support_iff, fourOperatorPortfolioPMF, PMF.mem_support_bind_iff]
  exact ⟨0, (PMF.mem_support_iff _ _).2 hw0.ne',
    (PMF.mem_support_iff _ _).2 (hswap a b hab π).ne'⟩

/-! ### 2. Finite-Step Reachability via Transpositions (`prop:reachability-v2`) -/

/-- Any permutation `σ` obtained from member `P₀ i₀` by a sequence of `k` transpositions is
present in a population state reachable in `k` steps with positive probability under
`elitistKernel F sel mutate`. -/
theorem exists_pow_elitistKernel_of_isTranspositionProd {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (hsel : ∀ (P : Population n m) (i : Fin m), 0 < sel P i)
    (hmut : ∀ (a b : Fin n), a ≠ b → ∀ π : Equiv.Perm (Fin n),
      0 < mutate π (Equiv.swap a b * π))
    (P₀ : Population n m) (i₀ : Fin m) {σ : Equiv.Perm (Fin n)} {k : ℕ}
    (htrans : IsTranspositionProd (P₀ i₀) σ k) :
    have : NeZero m := ⟨by omega⟩
    ∃ P' : Population n m,
      0 < ((elitistKernel F sel mutate) ^ k) P₀ {P'} ∧ ∃ j : Fin m, P' j = σ := by
  have : NeZero m := ⟨by omega⟩
  rw [isTranspositionProd_def] at htrans
  obtain ⟨l, hlen, hswap, hprod⟩ := htrans
  subst hlen
  induction l generalizing σ with
  | nil =>
    simp only [List.prod_nil, one_mul] at hprod
    subst hprod
    refine ⟨P₀, ?_, ⟨i₀, rfl⟩⟩
    rw [List.length_nil, pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton P₀)]
    exact zero_lt_one
  | cons g gs ih =>
    have hgs_swap : ∀ g' ∈ gs, g'.IsSwap := fun g' hg' => hswap g' (List.mem_cons_of_mem _ hg')
    obtain ⟨P₁, hP₁_pos, i₁, hi₁⟩ := ih hgs_swap rfl
    obtain ⟨a, b, hab, rfl⟩ := hswap g (List.mem_cons_self ..)
    have hstep := pos_elitistStep_swap_of_two_le hm F sel mutate P₁ i₁ a b
      (hsel P₁ i₁) (hmut a b hab (P₁ i₁))
    let P' := elitistReplace F P₁ (Equiv.swap a b * P₁ i₁)
    refine ⟨P', ?_, ?_⟩
    · rw [List.length_cons, ProbabilityTheory.Kernel.pow_add_apply_singleton]
      have hterm : ((elitistKernel F sel mutate) ^ gs.length) P₀ {P₁} *
          ((elitistKernel F sel mutate) ^ 1) P₁ {P'} ≤
          ∑' Q : Population n m, ((elitistKernel F sel mutate) ^ gs.length) P₀ {Q} *
            ((elitistKernel F sel mutate) ^ 1) Q {P'} :=
        le_tsum (f := fun Q : Population n m =>
          ((elitistKernel F sel mutate) ^ gs.length) P₀ {Q} *
            ((elitistKernel F sel mutate) ^ 1) Q {P'}) P₁
      refine lt_of_lt_of_le ?_ hterm
      rw [pow_one]
      nth_rw 2 [elitistKernel_def]
      rw [Kernel.ofPMF_apply_singleton]
      exact ENNReal.mul_pos hP₁_pos.ne' hstep.1.ne'
    · obtain ⟨j, hj⟩ := hstep.2
      refine ⟨j, ?_⟩
      dsimp only [P']
      rw [hj, hi₁, ← mul_assoc, ← List.prod_cons]
      exact hprod

/-- **Reachability (`prop:reachability-v2`)**: if `m ≥ 2`, mutation proposes every transposition
with positive probability, and selection chooses every population member with positive
probability, then every permutation `σ ∈ S_n` is reachable from every population state `P₀` in
finitely many steps with positive probability. -/
theorem elitistKernel_reaches_perm {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (hsel : ∀ (P : Population n m) (i : Fin m), 0 < sel P i)
    (hmut : ∀ (a b : Fin n), a ≠ b → ∀ π : Equiv.Perm (Fin n),
      0 < mutate π (Equiv.swap a b * π))
    (P₀ : Population n m) (σ : Equiv.Perm (Fin n)) :
    have : NeZero m := ⟨by omega⟩
    ∃ k : ℕ, 0 < ((elitistKernel F sel mutate) ^ k) P₀ { P | ∃ j : Fin m, P j = σ } := by
  have : NeZero m := ⟨by omega⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨k, hk⟩ := exists_isTranspositionProd (P₀ i₀) σ
  obtain ⟨P', hP'_pos, j, hj⟩ :=
    exists_pow_elitistKernel_of_isTranspositionProd hm F sel mutate hsel hmut P₀ i₀ hk
  refine ⟨k, lt_of_lt_of_le hP'_pos (measure_mono ?_)⟩
  intro Q hQ
  rcases Set.mem_singleton_iff.mp hQ with rfl
  exact ⟨j, hj⟩

/-- Under the reachability conditions of `prop:reachability-v2`, every population state reaches
`{ P | HasOptimum F P }` in finitely many steps with positive probability. -/
theorem elitistKernel_reaches_optima {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (hsel : ∀ (P : Population n m) (i : Fin m), 0 < sel P i)
    (hmut : ∀ (a b : Fin n), a ≠ b → ∀ π : Equiv.Perm (Fin n),
      0 < mutate π (Equiv.swap a b * π))
    (P₀ : Population n m) :
    have : NeZero m := ⟨by omega⟩
    ∃ k : ℕ, 0 < ((elitistKernel F sel mutate) ^ k) P₀ { P | HasOptimum F P } := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨ω, hω⟩ := optimaSet_nonempty F
  obtain ⟨k, hk⟩ := elitistKernel_reaches_perm hm F sel mutate hsel hmut P₀ ω
  refine ⟨k, lt_of_lt_of_le hk (measure_mono ?_)⟩
  rintro P ⟨j, hj⟩
  rw [Set.mem_ofPred_eq, hasOptimum_def]
  exact ⟨j, hj ▸ hω⟩

/-! ### 3. Almost-Sure Optimum Discovery and Monotonicity (`thm:convergence-v2`) -/

private theorem ae_step_bestFitness_le {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (P : Population n m) :
    ∀ᵐ P' ∂elitistKernel F sel mutate P, bestFitness F P ≤ bestFitness F P' := by
  rw [elitistKernel_def, Kernel.ofPMF_apply, ae_iff, PMF.toMeasure_apply_eq_zero_iff,
    Set.disjoint_left]
  · intro P' hsupp hnot
    rw [Set.mem_ofPred_eq, not_le] at hnot
    have hpos : 0 < elitistStepPMF F sel mutate P P' :=
      pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 hsupp)
    exact not_lt_of_ge (bestFitness_le_of_pos_elitistStep F sel mutate hpos) hnot
  · exact MeasurableSet.of_discrete

/-- **Elitist fitness monotonicity (`thm:convergence-v2`)**: along almost every trajectory of the
Markov chain induced by `elitistKernel F sel mutate`, the best population fitness `bestFitness`
is monotonically non-decreasing. -/
theorem elitist_bestFitness_monotone_ae {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (ν : Measure (Population n m)) [SFinite ν] :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate),
      Monotone (fun t : ℕ => bestFitness F (ω t)) := by
  have hstep : ∀ t : ℕ,
      ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate),
        bestFitness F (ω t) ≤ bestFitness F (ω (t + 1)) := by
    intro t
    have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
      (ν := ν) (κ := elitistKernel F sel mutate) t
    have hmeas_pair : Measurable (fun ω : ℕ → Population n m => (ω t, ω (t + 1))) :=
      (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    have hae_cp : ∀ᵐ p ∂(((TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate)).map
        fun ω => ω t) ⊗ₘ elitistKernel F sel mutate), bestFitness F p.1 ≤ bestFitness F p.2 := by
      rw [Measure.ae_compProd_iff (MeasurableSet.of_discrete)]
      exact ae_of_all _ fun P => ae_step_bestFitness_le F sel mutate P
    rw [← hpair] at hae_cp
    exact ae_of_ae_map hmeas_pair.aemeasurable hae_cp
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  exact monotone_nat_of_le_succ hω

/-- **Almost-sure optimum discovery (`thm:convergence-v2`, pathwise)**: under the conditions of
`prop:reachability-v2`, an elitist executor run without a finite budget discovers a global optimum
in finite time, retains `bestFitness = maxFitness` permanently thereafter, and never loses its
best observed fitness along almost every trajectory. -/
theorem elitist_eventually_hasOptimum_ae {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (hsel : ∀ (P : Population n m) (i : Fin m), 0 < sel P i)
    (hmut : ∀ (a b : Fin n), a ≠ b → ∀ π : Equiv.Perm (Fin n),
      0 < mutate π (Equiv.swap a b * π))
    (ν : Measure (Population n m)) [SFinite ν] :
    have : NeZero m := ⟨by omega⟩
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate),
      (∃ T : ℕ, ∀ t : ℕ, T ≤ t → HasOptimum F (ω t) ∧ bestFitness F (ω t) = maxFitness F) ∧
        Monotone (fun t : ℕ => bestFitness F (ω t)) := by
  have : NeZero m := ⟨by omega⟩
  have hhit := ProbabilityTheory.Kernel.ae_hittingAfter_ne_top_of_finite
    (elitistKernel F sel mutate) (MeasurableSet.of_discrete (s := { P | HasOptimum F P }))
    (elitistKernel_reaches_optima hm F sel mutate hsel hmut) ν
  filter_upwards [hhit, elitist_bestFitness_monotone_ae F sel mutate ν] with ω hω_hit hω_mono
  refine ⟨?_, hω_mono⟩
  have hex : ∃ T : ℕ, HasOptimum F (ω T) := by
    simpa only [ne_eq, hittingAfter_eq_top_iff, zero_le, forall_const, Set.mem_ofPred_eq,
      not_forall, not_not] using hω_hit
  obtain ⟨T, hT⟩ := hex
  refine ⟨T, fun t ht => ?_⟩
  have hTeq : bestFitness F (ω T) = maxFitness F :=
    (hasOptimum_iff_bestFitness_eq_maxFitness F (ω T)).1 hT
  have hteq : bestFitness F (ω t) = maxFitness F :=
    le_antisymm (bestFitness_le_maxFitness F (ω t)) (hTeq ▸ hω_mono ht)
  exact ⟨(hasOptimum_iff_bestFitness_eq_maxFitness F (ω t)).2 hteq, hteq⟩

/-- **Almost-sure optimum discovery (`thm:convergence-v2`, asymptotic probability limit)**: under
the conditions of `prop:reachability-v2`, the probability that the active population contains a
global optimum at generation `t` converges to `1` as `t → ∞`. -/
theorem elitist_tendsto_prob_hasOptimum_one {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (hsel : ∀ (P : Population n m) (i : Fin m), 0 < sel P i)
    (hmut : ∀ (a b : Fin n), a ≠ b → ∀ π : Equiv.Perm (Fin n),
      0 < mutate π (Equiv.swap a b * π))
    (ν : Measure (Population n m)) [IsProbabilityMeasure ν] :
    have : NeZero m := ⟨by omega⟩
    Filter.Tendsto
      (fun t : ℕ =>
        TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate)
          { ω | HasOptimum F (ω t) })
      Filter.atTop (nhds 1) := by
  have : NeZero m := ⟨by omega⟩
  let E : ℕ → Set (ℕ → Population n m) := fun t => { ω | HasOptimum F (ω t) }
  let Ecum : ℕ → Set (ℕ → Population n m) := fun t => ⋃ s ∈ Finset.range (t + 1), E s
  have hmono : Monotone Ecum := by
    intro a b hab ω hω
    rcases Set.mem_iUnion₂.mp hω with ⟨s, hs, hopt⟩
    rw [Finset.mem_range] at hs
    exact Set.mem_iUnion₂.2 ⟨s, Finset.mem_range.2 (by omega), hopt⟩
  have hlim : Filter.Tendsto
      (fun t => TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate) (Ecum t))
      Filter.atTop
      (nhds (TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate) (⋃ t, Ecum t))) :=
    MeasureTheory.tendsto_measure_iUnion_atTop hmono
  have hunion_eq :
      TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate) (⋃ t, Ecum t) = 1 := by
    rw [← prob_compl_eq_zero_iff]
    · rw [measure_mono_null _ (elitist_eventually_hasOptimum_ae hm F sel mutate hsel hmut ν)]
      intro ω hnot ⟨⟨T, hT⟩, _⟩
      apply hnot
      refine Set.mem_iUnion.2 ⟨T, Set.mem_iUnion₂.2 ?_⟩
      exact ⟨T, Finset.mem_range.2 (by omega), (hT T le_rfl).1⟩
    · refine MeasurableSet.iUnion fun t => Finset.measurableSet_biUnion _ fun s _ => ?_
      change MeasurableSet ((fun ω : ℕ → Population n m => ω s) ⁻¹' { P | HasOptimum F P })
      exact (measurable_pi_apply s) MeasurableSet.of_discrete
  have hcongr : ∀ t : ℕ,
      TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate) (Ecum t) =
        TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate) (E t) := by
    intro t
    apply le_antisymm _ (measure_mono fun ω hω =>
      Set.mem_iUnion₂.2 ⟨t, Finset.mem_range.2 (by omega), hω⟩)
    have hdiff : Ecum t \ E t ⊆ { ω | ¬ Monotone (fun s : ℕ => bestFitness F (ω s)) } := by
      intro ω ⟨hcum, hnot_t⟩ hmono_ω
      rcases Set.mem_iUnion₂.mp hcum with ⟨s, hs, hopt⟩
      rw [Finset.mem_range] at hs
      apply hnot_t
      rw [Set.mem_ofPred_eq, hasOptimum_iff_bestFitness_eq_maxFitness] at hopt ⊢
      exact le_antisymm (bestFitness_le_maxFitness F (ω t)) (hopt ▸ hmono_ω (by omega))
    have hsub : Ecum t ⊆ E t ∪ (Ecum t \ E t) := fun x hx => by
      by_cases hxt : x ∈ E t
      · exact Or.inl hxt
      · exact Or.inr ⟨hx, hxt⟩
    calc
      TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate) (Ecum t) ≤
          TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate)
            (E t ∪ (Ecum t \ E t)) :=
        measure_mono hsub
      _ ≤ TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate) (E t) +
            TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate) (Ecum t \ E t) :=
        measure_union_le _ _
      _ = TauCeti.Probability.markovChainLaw ν (elitistKernel F sel mutate) (E t) := by
        rw [measure_mono_null hdiff (elitist_bestFitness_monotone_ae F sel mutate ν), add_zero]
  rw [hunion_eq] at hlim
  exact hlim.congr hcongr

/-- **Pointwise transition convergence (`thm:convergence-v2`)**: starting from any deterministic
initial population `P₀`, the `t`-step transition probability of `elitistKernel F sel mutate`
entering `{ P | HasOptimum F P }` converges to `1` as `t → ∞`. -/
theorem elitistKernel_pow_tendsto_one {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (hsel : ∀ (P : Population n m) (i : Fin m), 0 < sel P i)
    (hmut : ∀ (a b : Fin n), a ≠ b → ∀ π : Equiv.Perm (Fin n),
      0 < mutate π (Equiv.swap a b * π))
    (P₀ : Population n m) :
    have : NeZero m := ⟨by omega⟩
    Filter.Tendsto
      (fun t : ℕ => ((elitistKernel F sel mutate) ^ t) P₀ { P | HasOptimum F P })
      Filter.atTop (nhds 1) := by
  have : NeZero m := ⟨by omega⟩
  have h := elitist_tendsto_prob_hasOptimum_one hm F sel mutate hsel hmut (Measure.dirac P₀)
  refine h.congr fun t => ?_
  have hmap := MeasureTheory.Measure.markovChainLaw_map_eval
    (ν := Measure.dirac P₀) (κ := elitistKernel F sel mutate) t
  have hpre : { ω : ℕ → Population n m | HasOptimum F (ω t) } =
      (fun ω : ℕ → Population n m => ω t) ⁻¹' { P | HasOptimum F P } := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete, hmap,
    Measure.dirac_bind ((elitistKernel F sel mutate) ^ t).measurable]

/-! ### 4. Best-Ever Fitness Record Convergence (`app:theory`) -/

/-- Best fitness observed across generations `0, 1, …, t` along a trajectory `ω` (`app:theory`). -/
def bestRecord {n m : ℕ} [NeZero m] (F : Equiv.Perm (Fin n) → ℝ)
    (ω : ℕ → Population n m) (t : ℕ) : ℝ :=
  Finset.sup' (Finset.range (t + 1)) Finset.nonempty_range_add_one (fun s => bestFitness F (ω s))

/-- The best-ever fitness record `bestRecord F ω` is unconditionally monotonically
non-decreasing, even under non-elitist (e.g., aging) replacement (`app:theory`). -/
theorem bestRecord_monotone {n m : ℕ} [NeZero m] (F : Equiv.Perm (Fin n) → ℝ)
    (ω : ℕ → Population n m) :
    Monotone (bestRecord F ω) := by
  intro t₁ t₂ ht
  simp only [bestRecord]
  refine (Finset.sup'_le_iff Finset.nonempty_range_add_one _).2 fun s hs => ?_
  rw [Finset.mem_range] at hs
  exact Finset.le_sup' (fun u => bestFitness F (ω u)) (Finset.mem_range.2 (by omega))

/-- The best-ever fitness record never exceeds `maxFitness F`. -/
theorem bestRecord_le_maxFitness {n m : ℕ} [NeZero m] (F : Equiv.Perm (Fin n) → ℝ)
    (ω : ℕ → Population n m) (t : ℕ) :
    bestRecord F ω t ≤ maxFitness F := by
  simp only [bestRecord]
  exact (Finset.sup'_le_iff Finset.nonempty_range_add_one _).2 fun s _ =>
    bestFitness_le_maxFitness F (ω s)

/-- **Best-ever record convergence (`app:theory`)**: for any Markov transition kernel `κ` on
`Population n m` (such as aging replacement) from which `{ P | HasOptimum F P }` is reachable in
finitely many steps with positive probability, the best-ever fitness record `bestRecord F ω t`
converges almost surely to `maxFitness F` in finite time. -/
theorem ae_eventually_bestRecord_eq_maxFitness {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (κ : ProbabilityTheory.Kernel (Population n m) (Population n m)) [IsMarkovKernel κ]
    (hreach : ∀ P₀ : Population n m, ∃ k : ℕ, 0 < (κ ^ k) P₀ { P | HasOptimum F P })
    (ν : Measure (Population n m)) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t → bestRecord F ω t = maxFitness F := by
  have hhit := ProbabilityTheory.Kernel.ae_hittingAfter_ne_top_of_finite
    κ (MeasurableSet.of_discrete (s := { P | HasOptimum F P })) hreach ν
  filter_upwards [hhit] with ω hω_hit
  have hex : ∃ T : ℕ, HasOptimum F (ω T) := by
    simpa only [ne_eq, hittingAfter_eq_top_iff, zero_le, forall_const, Set.mem_ofPred_eq,
      not_forall, not_not] using hω_hit
  obtain ⟨T, hT⟩ := hex
  refine ⟨T, fun t ht => ?_⟩
  apply le_antisymm (bestRecord_le_maxFitness F ω t)
  have hTeq : bestFitness F (ω T) = maxFitness F :=
    (hasOptimum_iff_bestFitness_eq_maxFitness F (ω T)).1 hT
  have hle : bestFitness F (ω T) ≤ bestRecord F ω t := by
    simp only [bestRecord]
    exact Finset.le_sup' (fun s => bestFitness F (ω s)) (Finset.mem_range.2 (by omega))
  linarith

/-! ### 5. Concrete Non-Degenerate Instantiation on `S_3` (`n = 3, m = 2`) -/

/-- Uniform parent selection over a nonempty population of size `m`. -/
noncomputable def uniformSelection (n m : ℕ) [NeZero m] (_P : Population n m) : PMF (Fin m) :=
  PMF.ofFintype (fun _ : Fin m => (m : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne m)) (ENNReal.natCast_ne_top m)])

/-- Uniform pair-swap mutation proposing `Equiv.swap p.1 p.2 * π` for uniformly chosen
`(p.1, p.2) : Fin n × Fin n`. -/
noncomputable def swapOrStayMutation (n : ℕ) [NeZero n] (π : Equiv.Perm (Fin n)) :
    PMF (Equiv.Perm (Fin n)) :=
  (PMF.ofFintype (fun _ : Fin n × Fin n => (Fintype.card (Fin n × Fin n) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])).map fun p => Equiv.swap p.1 p.2 * π

/-- Joint satisfiability of the hypotheses of `prop:reachability-v2` and `thm:convergence-v2`
on the non-abelian symmetric group `S_3` (`n = 3`) with population size `m = 2`, uniform parent
selection, and pure pair-swap mutation. -/
theorem concrete_s3_elitist_convergence
    (F : Equiv.Perm (Fin 3) → ℝ) (P₀ : Population 3 2) :
    Filter.Tendsto
      (fun t : ℕ =>
        ((elitistKernel F (uniformSelection 3 2) (swapOrStayMutation 3)) ^ t) P₀
          { P | HasOptimum F P })
      Filter.atTop (nhds 1) := by
  refine elitistKernel_pow_tendsto_one (by decide : 2 ≤ 2) F
    (uniformSelection 3 2) (swapOrStayMutation 3) ?_ ?_ P₀
  · intro P i
    rw [uniformSelection, PMF.ofFintype_apply]
    exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top 2)
  · intro a b _ π
    rw [pos_iff_ne_zero, ← PMF.mem_support_iff, swapOrStayMutation, PMF.mem_support_map_iff]
    refine ⟨(a, b), ?_, rfl⟩
    rw [PMF.mem_support_iff, PMF.ofFintype_apply]
    exact (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).ne'

/-! ### 6. Sharpness of `m ≥ 2` (`m = 1` Counterexample on `S_3`) -/

/-- Non-unimodal fitness landscape on `S_3` where `1` is a strict local optimum (fitness `1`),
odd permutations (all transpositions) have fitness `0`, and non-identity even permutations
(`3`-cycles) attain the global maximum fitness `2`. -/
def nonUnimodalS3Fitness (π : Equiv.Perm (Fin 3)) : ℝ :=
  if π = 1 then 1 else if Equiv.Perm.sign π = 1 then 2 else 0

/-- Definitional unfolding lemma for `nonUnimodalS3Fitness`. -/
theorem nonUnimodalS3Fitness_def (π : Equiv.Perm (Fin 3)) :
    nonUnimodalS3Fitness π =
      if π = 1 then 1 else if Equiv.Perm.sign π = 1 then 2 else 0 := by
  rw [nonUnimodalS3Fitness]

private theorem elitistReplace_nonUnimodalS3_one (a b : Fin 3) :
    elitistReplace nonUnimodalS3Fitness (fun _ : Fin 1 => 1) (Equiv.swap a b * 1) =
      (fun _ : Fin 1 => 1) := by
  rw [elitistReplace_def]
  split_ifs with hm hle
  · omega
  · by_cases hab : a = b
    · subst hab
      ext i
      simp
    · have hne1 : Equiv.swap a b ≠ 1 := by
        intro h
        exact hab (by simpa using (congrArg (fun f => f a) h).symm)
      have hsign : Equiv.Perm.sign (Equiv.swap a b) = -1 := Equiv.Perm.sign_swap hab
      have hF0 : nonUnimodalS3Fitness (Equiv.swap a b * 1) = 0 := by
        simp [nonUnimodalS3Fitness, hne1, hsign]
      have hF1 : nonUnimodalS3Fitness 1 = 1 := by simp [nonUnimodalS3Fitness]
      rw [hF0, hF1] at hle
      norm_num at hle
  · rfl

private theorem elitistKernel_nonUnimodalS3_pow_singleton (k : ℕ) :
    ((elitistKernel nonUnimodalS3Fitness (uniformSelection 3 1) (swapOrStayMutation 3)) ^ k)
      (fun _ : Fin 1 => 1) {(fun _ : Fin 1 => 1)} = 1 := by
  let κ := elitistKernel nonUnimodalS3Fitness (uniformSelection 3 1) (swapOrStayMutation 3)
  let P₀ : Population 3 1 := fun _ => 1
  have hker : κ P₀ {P₀} = 1 := by
    dsimp only [κ]
    rw [elitistKernel_def, Kernel.ofPMF_apply,
      PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete]
    intro Q hQ
    rw [elitistStepPMF_def, PMF.mem_support_bind_iff] at hQ
    obtain ⟨i, _, hmap⟩ := hQ
    rw [PMF.mem_support_map_iff] at hmap
    obtain ⟨π', hmut, rfl⟩ := hmap
    rw [swapOrStayMutation, PMF.mem_support_map_iff] at hmut
    obtain ⟨⟨a, b⟩, _, rfl⟩ := hmut
    exact elitistReplace_nonUnimodalS3_one a b
  induction k with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton P₀)]
  | succ k ih =>
    apply le_antisymm prob_le_one
    have hmul := ProbabilityTheory.Kernel.pow_apply_singleton_mul_le_pow_add_apply κ k 1 P₀ P₀
      (s := {P₀})
    rw [ih, pow_one, hker, mul_one] at hmul
    exact hmul

private theorem elitistKernel_nonUnimodalS3_pow_eq_zero_of_notMem {k : ℕ}
    {s : Set (Population 3 1)} (hs : (fun _ : Fin 1 => 1) ∉ s) :
    ((elitistKernel nonUnimodalS3Fitness (uniformSelection 3 1) (swapOrStayMutation 3)) ^ k)
      (fun _ : Fin 1 => 1) s = 0 := by
  have hcompl :
      ((elitistKernel nonUnimodalS3Fitness (uniformSelection 3 1) (swapOrStayMutation 3)) ^ k)
        (fun _ : Fin 1 => 1) ({(fun _ : Fin 1 => 1)}ᶜ) = 0 := by
    rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]
    exact elitistKernel_nonUnimodalS3_pow_singleton k
  refine measure_mono_null (fun Q hQ => ?_) hcompl
  intro heq
  rw [Set.mem_singleton_iff] at heq
  exact hs (heq ▸ hQ)

/-- **Sharpness of `m ≥ 2` for reachability (`Proposition A.1`)**: when `m = 1`, `uniformSelection`
and `swapOrStayMutation` satisfy positive selection and positive transposition-proposal
probabilities, yet the `3`-cycle `Equiv.swap 0 1 * Equiv.swap 1 2` is never reached from
`fun _ => 1` on `nonUnimodalS3Fitness`. -/
theorem not_reaches_perm_of_m_eq_one :
    (∀ (P : Population 3 1) (i : Fin 1), 0 < uniformSelection 3 1 P i) ∧
    (∀ (a b : Fin 3), a ≠ b → ∀ π : Equiv.Perm (Fin 3),
      0 < swapOrStayMutation 3 π (Equiv.swap a b * π)) ∧
    ∀ k : ℕ,
      ((elitistKernel nonUnimodalS3Fitness (uniformSelection 3 1) (swapOrStayMutation 3)) ^ k)
        (fun _ : Fin 1 => 1)
          { P | ∃ j : Fin 1, P j = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 } = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro P i
    rw [uniformSelection, PMF.ofFintype_apply]
    exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top 1)
  · intro a b _ π
    rw [pos_iff_ne_zero, ← PMF.mem_support_iff, swapOrStayMutation, PMF.mem_support_map_iff]
    refine ⟨(a, b), ?_, rfl⟩
    rw [PMF.mem_support_iff, PMF.ofFintype_apply]
    exact (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).ne'
  · intro k
    refine elitistKernel_nonUnimodalS3_pow_eq_zero_of_notMem ?_
    rintro ⟨j, hj⟩
    have h0 : (1 : Equiv.Perm (Fin 3)) 0 =
        ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0) :=
      congrArg (fun f : Equiv.Perm (Fin 3) => f 0) hj
    revert h0
    decide

/-- **Sharpness of `m ≥ 2` for optimum discovery (`Theorem A.2`)**: when `m = 1`, the elitist
executor on `nonUnimodalS3Fitness` starting at `fun _ => 1` has probability `0` of containing a
global optimum at every step `t`, and hence does not converge to `1`. -/
theorem not_tendsto_prob_hasOptimum_one_of_m_eq_one :
    ¬ Filter.Tendsto
      (fun t : ℕ =>
        ((elitistKernel nonUnimodalS3Fitness (uniformSelection 3 1) (swapOrStayMutation 3)) ^ t)
          (fun _ : Fin 1 => 1) { P | HasOptimum nonUnimodalS3Fitness P })
      Filter.atTop (nhds 1) := by
  have hzero : ∀ t : ℕ,
      ((elitistKernel nonUnimodalS3Fitness (uniformSelection 3 1) (swapOrStayMutation 3)) ^ t)
        (fun _ : Fin 1 => 1) { P | HasOptimum nonUnimodalS3Fitness P } = 0 := by
    intro t
    refine elitistKernel_nonUnimodalS3_pow_eq_zero_of_notMem ?_
    rw [Set.mem_ofPred_eq, hasOptimum_def]
    rintro ⟨j, hj⟩
    rw [mem_optimaSet_iff] at hj
    have hle := hj (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
    have h3 : nonUnimodalS3Fitness (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 2 := by
      have hne1 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ 1 := by decide
      have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by
        rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
        norm_num
      simp [nonUnimodalS3Fitness, hne1, hsign]
    have h1 : nonUnimodalS3Fitness 1 = 1 := by simp [nonUnimodalS3Fitness]
    rw [h3, h1] at hle
    norm_num at hle
  intro htend
  have htend0 : Filter.Tendsto
      (fun t : ℕ =>
        ((elitistKernel nonUnimodalS3Fitness (uniformSelection 3 1) (swapOrStayMutation 3)) ^ t)
          (fun _ : Fin 1 => 1) { P | HasOptimum nonUnimodalS3Fitness P })
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr fun t => (hzero t).symm
  exact zero_ne_one (tendsto_nhds_unique htend0 htend)

end Papers.arxiv_2608_08344
