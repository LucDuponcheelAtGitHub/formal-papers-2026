module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Irreducible
public import Papers.arxiv_2604_22055.ReplicaExchangeInvariant

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Probability.MarkovChain.HarrisMixing
import PaperLib.Probability.MarkovChain.NummelinOrey
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.Process.SuccessiveVisits

/-!
# Local Minorization, Harris Recurrence, and Ergodicity of Replica-Exchange (`arXiv:2604.22055v1`)

Upgrades Theorem 4.4 of `arXiv:2604.22055v1` from global `K`-step hot Doeblin minorization and
component-wise cold minorization to `[IsMarkovKernel P_cold]`,
`P_cold.Invariant (manifoldTargetMeasure V ξ)`, and `HotLocalSamplerAssumptions` (Harris recurrence
of `P_hot ^ K` plus local minorization on every closed ball `closedBall 0 R`), deriving:

- `Papers.arxiv_2604_22055.isHarrisRecurrent_replicaExchangeKernel_of_local`: global
  `Π`-Harris-recurrence of `replicaExchangeKernel`.
- `Papers.arxiv_2604_22055.isIrreducible_replicaExchangeKernel_of_local`,
  `Papers.arxiv_2604_22055.isAperiodicGeneral_replicaExchangeKernel_of_local`,
  `Papers.arxiv_2604_22055.replicaExchangeKernel_tvDist_tendsto_of_local`,
  `Papers.arxiv_2604_22055.replicaExchangeKernel_invariant_unique_of_local`: full Theorem 4.4
  ergodicity (`P^N(z, ·) → Π` in total variation for all `z`, uniqueness of `Π`, irreducibility,
  aperiodicity) via `PaperLib`'s Nummelin–Orey theory.
- `Papers.arxiv_2604_22055.gaussianRwmhHotKernel`,
  `Papers.arxiv_2604_22055.hotLocalSamplerAssumptions_gaussianRwmhHotKernel`,
  `Papers.arxiv_2604_22055.not_isDoeblinMinorized_gaussianRwmhHotKernel`: concrete Gaussian
  Random-Walk Metropolis–Hastings hot-chain witness satisfying `HotLocalSamplerAssumptions`
  while violating global Doeblin minorization on `ℝ^n`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Section 4.2 (Assumption 4.1 and Theorem 4.4).
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology TauCeti
open TauCeti.Probability
open scoped ENNReal InnerProductSpace

section LocalHarrisConvergence

variable {n m : ℕ}

/-- Invariance of `jointTargetMeasure V ξ ε` under `replicaExchangeKernel` from
`P_cold.Invariant (manifoldTargetMeasure V ξ)` and `HotLocalSamplerAssumptions`. -/
theorem replicaExchangeKernel_invariant_of_local
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K) :
    (replicaExchangeKernel V ξ τ ε P_cold P_hot K).Invariant (jointTargetMeasure V ξ ε) := by
  have := hhot.hot_isMarkov
  have : IsMarkovKernel (exactExchangeKernel V ξ τ ε) :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  have : IsMarkovKernel (indepEvolutionKernel P_cold P_hot K) :=
    isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  have hQ_inv : (indepEvolutionKernel P_cold P_hot K).Invariant (jointTargetMeasure V ξ ε) := by
    rw [jointTargetMeasure_def]
    exact indepEvolutionKernel_invariant hcold_inv hhot.hot_reversible.invariant K
  have hR_inv : (exactExchangeKernel V ξ τ ε).Invariant (jointTargetMeasure V ξ ε) :=
    exactExchangeKernel_invariant hξ hM hV hint hε hτ hreach hjac
  rw [replicaExchangeKernel_def]
  exact hR_inv.comp hQ_inv

private lemma replicaExchange_outside_ball_marginal
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V) {ε : ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot]
    {R_M R : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M) (hR : R_M + τ ≤ R)
    (z : StateSpace ξ) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA_out : A ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ) :
    replicaExchangeKernel V ξ τ ε P_cold P_hot K z (univ ×ˢ A) = (P_hot ^ K) z.2 A := by
  let R_ex := exactExchangeKernel V ξ τ ε
  let Q := indepEvolutionKernel P_cold P_hot K
  have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  have hUA : MeasurableSet ((univ : Set (↥(implicitManifold ξ))) ×ˢ A) :=
    MeasurableSet.univ.prod hA
  rw [replicaExchangeKernel_def, Kernel.comp_apply' _ _ _ hUA]
  have hcongr : ∀ w : StateSpace ξ,
      exactExchangeKernel V ξ τ ε w (univ ×ˢ A) =
        (univ ×ˢ A : Set (StateSpace ξ)).indicator 1 w := fun w ↦ by
    by_cases hw_ball : w.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · have hw_not : w ∉ (univ : Set (↥(implicitManifold ξ))) ×ˢ A := by
        intro hwA; exact hA_out hwA.2 hw_ball
      have hSw_ball :
          (manifoldExchangeMap ξ τ w).2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
        manifoldExchangeMap_mem_closedBall_of_mem hξ hM hτ hreach hM_bdd hR hw_ball
      have hSw_not : manifoldExchangeMap ξ τ w ∉ (univ : Set (↥(implicitManifold ξ))) ×ˢ A := by
        intro hwA; exact hA_out hwA.2 hSw_ball
      rw [indicator_of_notMem hw_not,
        exactExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach hjac w]
      simp [Measure.dirac_apply' _ hUA, indicator_of_notMem hSw_not, indicator_of_notMem hw_not]
    · have hw_out : w ∉ manifoldInvolutiveTube ξ τ := by
        intro hw_tube
        have hw_tube' : (w.1.1, w.2) ∈ involutiveTube ξ τ :=
          (mem_manifoldInvolutiveTube_iff).mp hw_tube
        have hw_dom : w.2 ∈ tubularDomain (implicitManifold ξ) τ :=
          (mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach).mp hw_tube' |>.2.1
        have hwb := tubularDomain_subset_closedBall hM hM_bdd hw_dom
        have hwbR : w.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
          rw [Metric.mem_closedBall, dist_zero_right] at hwb ⊢
          exact hwb.trans hR
        exact hw_ball hwbR
      rw [exactExchangeKernel_apply_not_mem hξ hM hV.smooth.continuous ε hτ hreach hjac hw_out,
        Measure.dirac_apply' _ hUA]
  rw [lintegral_congr hcongr, lintegral_indicator_one hUA, indepEvolutionKernel_apply,
    Measure.prod_prod, measure_univ, one_mul]

private lemma replicaExchange_non_hit_ball_eq_hot
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V) {ε : ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot]
    [IsMarkovKernel (replicaExchangeKernel V ξ τ ε P_cold P_hot K)]
    {R_M R : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M) (hR : R_M + τ ≤ R) :
    let U_R : Set (StateSpace ξ) :=
      (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 R
    let P := replicaExchangeKernel V ξ τ ε P_cold P_hot K
    ∀ (m : ℕ) (z₀ : StateSpace ξ),
      markovChainLaw (Measure.dirac z₀) P {ω | ∀ k ∈ Icc 1 m, ω k ∉ U_R} =
        markovChainLaw (Measure.dirac z₀.2) (P_hot ^ K)
          {η | ∀ k ∈ Icc 1 m, η k ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R} := by
  intro U_R P m
  have hU_meas : MeasurableSet U_R := MeasurableSet.univ.prod measurableSet_closedBall
  have hB_meas : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    measurableSet_closedBall
  let E_stay (k : ℕ) : Set (ℕ → StateSpace ξ) := {ω | ∀ j ∈ Icc 1 k, ω j ∉ U_R}
  let F_stay (k : ℕ) : Set (ℕ → EuclideanSpace ℝ (Fin n)) :=
    {η | ∀ j ∈ Icc 1 k, η j ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E_stay k) := fun k ↦ by
    have : E_stay k = ⋂ j ∈ Finset.Icc 1 k, (fun ω : ℕ → StateSpace ξ ↦ ω j) ⁻¹' U_Rᶜ := by
      ext ω; simp [E_stay]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      hU_meas.compl.preimage (measurable_pi_apply j)
  have hF_meas : ∀ k : ℕ, MeasurableSet (F_stay k) := fun k ↦ by
    have : F_stay k =
        ⋂ j ∈ Finset.Icc 1 k, (fun η : ℕ → EuclideanSpace ℝ (Fin n) ↦ η j) ⁻¹'
          (closedBall 0 R)ᶜ := by
      ext η; simp [F_stay]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      hB_meas.compl.preimage (measurable_pi_apply j)
  induction m with
  | zero =>
    intro z₀
    have hE0 : E_stay 0 = univ := by
      ext ω; simp only [E_stay, mem_ofPred_eq, mem_Icc, mem_univ, iff_true]; intro j hj; omega
    have hF0 : F_stay 0 = univ := by
      ext η; simp only [F_stay, mem_ofPred_eq, mem_Icc, mem_univ, iff_true]; intro j hj; omega
    change markovChainLaw (Measure.dirac z₀) P (E_stay 0) =
      markovChainLaw (Measure.dirac z₀.2) (P_hot ^ K) (F_stay 0)
    rw [hE0, hF0, measure_univ, measure_univ]
  | succ m ih =>
    intro z₀
    change markovChainLaw (Measure.dirac z₀) P (E_stay (m + 1)) =
      markovChainLaw (Measure.dirac z₀.2) (P_hot ^ K) (F_stay (m + 1))
    let A₁ : Set (Fin 2 → StateSpace ξ) := {u | u 1 ∉ U_R}
    have hA₁ : MeasurableSet A₁ := hU_meas.compl.preimage (measurable_pi_apply 1)
    let H₁ : Set (ℕ → StateSpace ξ) := (fun (x : ℕ → StateSpace ξ) (i : Fin 2) ↦ x i.1) ⁻¹' A₁
    have hE_eq : E_stay (m + 1) = (shift (StateSpace ξ))^[1] ⁻¹' E_stay m ∩ H₁ := by
      ext ω
      simp only [E_stay, H₁, A₁, mem_inter_iff, mem_preimage, mem_ofPred_eq, shift_iterate_apply,
        mem_Icc]
      constructor
      · intro h
        refine ⟨fun j hj ↦ ?_, h 1 (by omega)⟩
        simpa [Nat.add_comm] using h (j + 1) ⟨by omega, by omega⟩
      · rintro ⟨hm, h1⟩ j ⟨hj1, hjm⟩
        rcases eq_or_lt_of_le hj1 with rfl | hj1'
        · exact h1
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          simpa [Nat.add_comm] using hm k ⟨by omega, by omega⟩
    have hmap_P := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac z₀) P 1 hA₁
    have heval_P : ((markovChainLaw (Measure.dirac z₀) P).restrict H₁).map (fun ω ↦ ω 1) =
        (P z₀).restrict U_Rᶜ := by
      have hH₁_eval : H₁ = (fun ω : ℕ → StateSpace ξ ↦ ω 1) ⁻¹' U_Rᶜ := rfl
      rw [hH₁_eval, ← Measure.restrict_map (measurable_pi_apply 1) hU_meas.compl,
        Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind P.measurable]
    have hLHS : markovChainLaw (Measure.dirac z₀) P (E_stay (m + 1)) =
        ∫⁻ z₁ in U_Rᶜ, markovChainLaw (Measure.dirac z₁) P (E_stay m) ∂(P z₀) := by
      rw [hE_eq, ← Measure.restrict_apply ((hE_meas m).preimage (measurable_shift_iterate 1)),
        ← Measure.map_apply (measurable_shift_iterate 1) (hE_meas m), hmap_P,
        Measure.markovChainLaw_eq_comp, Measure.bind_apply (hE_meas m)
          (Kernel.aemeasurable _), heval_P]
      refine setLIntegral_congr_fun hU_meas.compl fun z₁ _ ↦ ?_
      rw [Kernel.markovChainKernel_apply]
    let B₁ : Set (Fin 2 → EuclideanSpace ℝ (Fin n)) := {u | u 1 ∉ closedBall 0 R}
    have hB₁ : MeasurableSet B₁ := hB_meas.compl.preimage (measurable_pi_apply 1)
    let G₁ : Set (ℕ → EuclideanSpace ℝ (Fin n)) :=
      (fun (x : ℕ → EuclideanSpace ℝ (Fin n)) (i : Fin 2) ↦ x i.1) ⁻¹' B₁
    have hF_eq : F_stay (m + 1) =
        (shift (EuclideanSpace ℝ (Fin n)))^[1] ⁻¹' F_stay m ∩ G₁ := by
      ext η
      simp only [F_stay, G₁, B₁, mem_inter_iff, mem_preimage, mem_ofPred_eq, shift_iterate_apply,
        mem_Icc]
      constructor
      · intro h
        refine ⟨fun j hj ↦ ?_, h 1 (by omega)⟩
        simpa [Nat.add_comm] using h (j + 1) ⟨by omega, by omega⟩
      · rintro ⟨hm, h1⟩ j ⟨hj1, hjm⟩
        rcases eq_or_lt_of_le hj1 with rfl | hj1'
        · exact h1
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          simpa [Nat.add_comm] using hm k ⟨by omega, by omega⟩
    have hmap_hot := Measure.markovChainLaw_restrict_map_shift_iterate
      (Measure.dirac z₀.2) (P_hot ^ K) 1 hB₁
    have heval_hot : ((markovChainLaw (Measure.dirac z₀.2) (P_hot ^ K)).restrict G₁).map
        (fun η ↦ η 1) = ((P_hot ^ K) z₀.2).restrict (closedBall 0 R)ᶜ := by
      have hG₁_eval : G₁ =
          (fun η : ℕ → EuclideanSpace ℝ (Fin n) ↦ η 1) ⁻¹' (closedBall 0 R)ᶜ := rfl
      rw [hG₁_eval, ← Measure.restrict_map (measurable_pi_apply 1) hB_meas.compl,
        Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _)]
    have hRHS : markovChainLaw (Measure.dirac z₀.2) (P_hot ^ K) (F_stay (m + 1)) =
        ∫⁻ x₁ in (closedBall 0 R)ᶜ,
          markovChainLaw (Measure.dirac x₁) (P_hot ^ K) (F_stay m) ∂((P_hot ^ K) z₀.2) := by
      rw [hF_eq, ← Measure.restrict_apply ((hF_meas m).preimage (measurable_shift_iterate 1)),
        ← Measure.map_apply (measurable_shift_iterate 1) (hF_meas m), hmap_hot,
        Measure.markovChainLaw_eq_comp, Measure.bind_apply (hF_meas m)
          (Kernel.aemeasurable _), heval_hot]
      refine setLIntegral_congr_fun hB_meas.compl fun x₁ _ ↦ ?_
      rw [Kernel.markovChainKernel_apply]
    have hmap_snd : ((P z₀).restrict U_Rᶜ).map Prod.snd =
        ((P_hot ^ K) z₀.2).restrict (closedBall 0 R)ᶜ := by
      ext S hS
      rw [Measure.map_apply measurable_snd hS, Measure.restrict_apply (hS.preimage measurable_snd),
        Measure.restrict_apply hS]
      have hpre_eq : Prod.snd ⁻¹' S ∩ U_Rᶜ = univ ×ˢ (S ∩ (closedBall 0 R)ᶜ) := by
        ext ⟨q, x⟩; simp [U_R]
      rw [hpre_eq]
      exact replicaExchange_outside_ball_marginal hξ hM hV hτ hreach hjac hM_bdd hR z₀
        (hS.inter hB_meas.compl) inter_subset_right
    have hm_hot : Measurable fun x₁ ↦
        markovChainLaw (Measure.dirac x₁) (P_hot ^ K) (F_stay m) := by
      simpa only [Kernel.markovChainKernel_apply] using
        (P_hot ^ K).markovChainKernel.measurable_coe (hF_meas m)
    rw [hLHS, hRHS]
    have hIH_eq : ∫⁻ z₁ in U_Rᶜ, markovChainLaw (Measure.dirac z₁) P (E_stay m) ∂(P z₀) =
        ∫⁻ z₁ in U_Rᶜ, markovChainLaw (Measure.dirac z₁.2) (P_hot ^ K) (F_stay m) ∂(P z₀) :=
      setLIntegral_congr_fun hU_meas.compl fun z₁ _ ↦ ih z₁
    rw [hIH_eq, ← hmap_snd, lintegral_map hm_hot measurable_snd]

private lemma replicaExchange_hit_ball_once_eq_one
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V) {ε : ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K)
    {R_M R : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M) (hR : R_M + τ ≤ R)
    (hball_pos : 0 < relaxedMeasure V ξ ε (closedBall 0 R)) (z₀ : StateSpace ξ) :
    have := hhot.hot_isMarkov
    have := isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
      P_cold P_hot K
    let U_R : Set (StateSpace ξ) :=
      (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 R
    markovChainLaw (Measure.dirac z₀) (replicaExchangeKernel V ξ τ ε P_cold P_hot K)
      {ω | ∃ k ≥ 1, ω k ∈ U_R} = 1 := by
  have := hhot.hot_isMarkov
  let P := replicaExchangeKernel V ξ τ ε P_cold P_hot K
  have : IsMarkovKernel P :=
    isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac P_cold P_hot K
  intro _ _ U_R
  have hU_meas : MeasurableSet U_R := MeasurableSet.univ.prod measurableSet_closedBall
  have hB_meas : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    measurableSet_closedBall
  let E_stay (k : ℕ) : Set (ℕ → StateSpace ξ) := {ω | ∀ j ∈ Icc 1 k, ω j ∉ U_R}
  let F_stay (k : ℕ) : Set (ℕ → EuclideanSpace ℝ (Fin n)) :=
    {η | ∀ j ∈ Icc 1 k, η j ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E_stay k) := fun k ↦ by
    have : E_stay k = ⋂ j ∈ Finset.Icc 1 k, (fun ω : ℕ → StateSpace ξ ↦ ω j) ⁻¹' U_Rᶜ := by
      ext ω; simp [E_stay]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      hU_meas.compl.preimage (measurable_pi_apply j)
  have hE_anti : Antitone E_stay := fun a b hab ω h j hj ↦ h j ⟨hj.1, hj.2.trans hab⟩
  have hF_anti : Antitone F_stay := fun a b hab η h j hj ↦ h j ⟨hj.1, hj.2.trans hab⟩
  have hF_meas : ∀ k : ℕ, MeasurableSet (F_stay k) := fun k ↦ by
    have : F_stay k =
        ⋂ j ∈ Finset.Icc 1 k, (fun η : ℕ → EuclideanSpace ℝ (Fin n) ↦ η j) ⁻¹'
          (closedBall 0 R)ᶜ := by
      ext η; simp [F_stay]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      hB_meas.compl.preimage (measurable_pi_apply j)
  have hhit_meas : MeasurableSet {ω : ℕ → StateSpace ξ | ∃ k ≥ 1, ω k ∈ U_R} := by
    rw [show {ω : ℕ → StateSpace ξ | ∃ k ≥ 1, ω k ∈ U_R} =
        ⋃ k : ℕ, ⋃ _ : 1 ≤ k, (fun ω ↦ ω k) ⁻¹' U_R by ext ω; simp]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      hU_meas.preimage (measurable_pi_apply k)
  have hcompl_eq : ({ω : ℕ → StateSpace ξ | ∃ k ≥ 1, ω k ∈ U_R})ᶜ = ⋂ m : ℕ, E_stay m := by
    ext ω
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and, mem_iInter, E_stay, mem_Icc]
    exact ⟨fun h m k hk ↦ h k hk.1, fun h k hk ↦ h k k ⟨hk, le_rfl⟩⟩
  have hhot_freq :=
    (Kernel.isHarrisRecurrent_iff.mp hhot.hot_harris) z₀.2 hB_meas hball_pos
  have hF_sub : (⋂ m : ℕ, F_stay m) ⊆
      ({η : ℕ → EuclideanSpace ℝ (Fin n) | ∃ᶠ k in atTop, η k ∈ closedBall 0 R})ᶜ := by
    intro η hη hfreq
    obtain ⟨k, hk1, hkmem⟩ := (Filter.frequently_atTop.mp hfreq) 1
    exact (mem_iInter.mp hη k) k ⟨hk1, le_rfl⟩ hkmem
  have hF_zero : markovChainLaw (Measure.dirac z₀.2) (P_hot ^ K) (⋂ m : ℕ, F_stay m) = 0 := by
    have hfreq_meas : MeasurableSet
        {η : ℕ → EuclideanSpace ℝ (Fin n) | ∃ᶠ k in atTop, η k ∈ closedBall 0 R} := by
      rw [show {η : ℕ → EuclideanSpace ℝ (Fin n) | ∃ᶠ k in atTop, η k ∈ closedBall 0 R} =
          ⋂ N : ℕ, ⋃ k ≥ N, (fun η ↦ η k) ⁻¹' closedBall 0 R by
        ext η; simp [Filter.frequently_atTop]]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun _ ↦ hB_meas.preimage (measurable_pi_apply k)
    exact le_antisymm ((measure_mono hF_sub).trans_eq ((prob_compl_eq_zero_iff hfreq_meas).mpr
      hhot_freq)) bot_le
  have hE_zero : markovChainLaw (Measure.dirac z₀) P (⋂ m : ℕ, E_stay m) = 0 := by
    have htE := tendsto_measure_iInter_atTop (μ := markovChainLaw (Measure.dirac z₀) P)
      (fun m ↦ (hE_meas m).nullMeasurableSet) hE_anti ⟨0, measure_ne_top _ _⟩
    have htF := tendsto_measure_iInter_atTop (μ := markovChainLaw (Measure.dirac z₀.2) (P_hot ^ K))
      (fun m ↦ (hF_meas m).nullMeasurableSet) hF_anti ⟨0, measure_ne_top _ _⟩
    have heq : ((markovChainLaw (Measure.dirac z₀) P : Set (ℕ → StateSpace ξ) → ℝ≥0∞) ∘ E_stay) =
        ((markovChainLaw (Measure.dirac z₀.2) (P_hot ^ K) :
          Set (ℕ → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) ∘ F_stay) :=
      funext fun m ↦ replicaExchange_non_hit_ball_eq_hot hξ hM hV hτ hreach hjac hM_bdd hR m z₀
    rw [← heq] at htF
    exact (tendsto_nhds_unique htE htF).trans hF_zero
  exact (prob_compl_eq_zero_iff hhit_meas).mp (hcompl_eq ▸ hE_zero)

private lemma frequently_mem_eq_one_of_once_eq_one
    {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    {S : Set E} (hS : MeasurableSet S)
    (honce : ∀ x : E, markovChainLaw (Measure.dirac x) κ {ω | ∃ k ≥ 1, ω k ∈ S} = 1)
    (x₀ : E) :
    markovChainLaw (Measure.dirac x₀) κ {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ S} = 1 := by
  let H : Set (ℕ → E) := {ω | ∃ k ≥ 1, ω k ∈ S}
  have hH_meas : MeasurableSet H := by
    rw [show H = ⋃ k : ℕ, ⋃ _ : 1 ≤ k, (fun ω : ℕ → E ↦ ω k) ⁻¹' S by ext ω; simp [H]]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      hS.preimage (measurable_pi_apply k)
  have hfreq_eq : {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ S} = ⋂ m : ℕ, (shift E)^[m] ⁻¹' H := by
    ext ω
    simp only [mem_ofPred_eq, Filter.frequently_atTop, mem_iInter, mem_preimage, H,
      shift_iterate_apply]
    constructor
    · intro h m
      obtain ⟨n, hn, hmem⟩ := h (m + 1)
      refine ⟨n - m, by omega, ?_⟩
      simpa [show n - m + m = n by omega] using hmem
    · intro h N
      obtain ⟨k, hk, hmem⟩ := h N
      exact ⟨k + N, by omega, hmem⟩
  have hfreq_meas : MeasurableSet {ω : ℕ → E | ∃ᶠ n in atTop, ω n ∈ S} := by
    rw [hfreq_eq]
    exact MeasurableSet.iInter fun m ↦ hH_meas.preimage (measurable_shift_iterate m)
  refine (prob_compl_eq_zero_iff hfreq_meas).mp ?_
  rw [hfreq_eq, compl_iInter]
  refine measure_iUnion_null fun m ↦ ?_
  refine (prob_compl_eq_zero_iff (hH_meas.preimage (measurable_shift_iterate m))).mpr ?_
  rw [← Measure.map_apply (measurable_shift_iterate m) hH_meas,
    Measure.markovChainLaw_map_shift_iterate, Measure.dirac_bind (Kernel.measurable _),
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hH_meas (Kernel.aemeasurable _)]
  have hcongr : ∫⁻ x, κ.markovChainKernel x H ∂((κ ^ m) x₀) = ∫⁻ _, (1 : ℝ≥0∞) ∂((κ ^ m) x₀) :=
    lintegral_congr fun x ↦ by rw [Kernel.markovChainKernel_apply, honce x]
  rw [hcongr, lintegral_const, one_mul, measure_univ]

private lemma harris_local_setup
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K) :
    IsMarkovKernel (replicaExchangeKernel V ξ τ ε P_cold P_hot K) ∧
      IsProbabilityMeasure (manifoldTargetMeasure V ξ) ∧
      IsProbabilityMeasure (relaxedMeasure V ξ ε) ∧
      IsProbabilityMeasure (jointTargetMeasure V ξ ε) := by
  have := hhot.hot_isMarkov
  exact ⟨isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
      P_cold P_hot K,
    isProbabilityMeasure_manifoldTargetMeasure_of_isCompact hξ hM hM_comp hV.smooth.continuous,
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε,
    isProbabilityMeasure_jointTargetMeasure_of_isCompact hξ hM hM_comp hV hε⟩

private lemma compact_manifold_norm_bound
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hM_comp : IsCompact (implicitManifold ξ)) :
    ∃ R_M : ℝ, 0 ≤ R_M ∧ ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M := by
  obtain ⟨R_M', hM_bdd'⟩ := hM_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  exact ⟨max R_M' 0, le_max_right _ _, fun q hq ↦
    le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM_bdd' hq)
      (le_max_left _ _)⟩

/-- **Repaired Theorem 4.4 (global Harris recurrence under local hot minorization)**:
assuming only `P_cold.Invariant (manifoldTargetMeasure V ξ)` and `HotLocalSamplerAssumptions`
(without component-wise cold Doeblin minorization or global hot Doeblin on `ℝ^n`),
`replicaExchangeKernel` is globally `Π`-Harris-recurrent on `↥M × ℝ^n`. -/
theorem isHarrisRecurrent_replicaExchangeKernel_of_local
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K) :
    have := hhot.hot_isMarkov
    have := isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
      P_cold P_hot K
    (replicaExchangeKernel V ξ τ ε P_cold P_hot K).IsHarrisRecurrent
      (jointTargetMeasure V ξ ε) := by
  have := hhot.hot_isMarkov
  let P := replicaExchangeKernel V ξ τ ε P_cold P_hot K
  obtain ⟨_, _, _, _⟩ := harris_local_setup hξ hM hM_comp hV hε hτ hreach hjac P_cold hhot
  obtain ⟨R_M, hR_M0, hM_bdd⟩ := compact_manifold_norm_bound hM_comp
  rw [Kernel.isHarrisRecurrent_iff]
  intro x₀ A hA hpiA
  let U_k (k : ℕ) : Set (StateSpace ξ) :=
    (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 (R_M + τ + k)
  have hiU : (⋃ k : ℕ, A ∩ U_k k) = A := by
    ext ⟨q, x⟩
    simp only [mem_iUnion, mem_inter_iff, U_k, mem_prod, mem_univ, true_and,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨_, hqx, _⟩; exact hqx
    · intro hqx
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      refine ⟨k, hqx, ?_⟩
      linarith
  have hk0 : ∃ k₀ : ℕ, 0 < jointTargetMeasure V ξ ε (A ∩ U_k k₀) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ k : ℕ, jointTargetMeasure V ξ ε (A ∩ U_k k) = 0 := fun k ↦
      le_antisymm (hnone k) bot_le
    have hA_zero : jointTargetMeasure V ξ ε A = 0 := by
      rw [← hiU]; exact measure_iUnion_null hzero
    exact hpiA.ne' hA_zero
  obtain ⟨k₀, hk₀_pos⟩ := hk0
  let R : ℝ := R_M + τ + k₀
  have hR0 : 0 ≤ R := by positivity
  have hR : R_M + τ ≤ R := by dsimp only [R]; linarith
  let U_R : Set (StateSpace ξ) := (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 R
  have hU_meas : MeasurableSet U_R := MeasurableSet.univ.prod measurableSet_closedBall
  have hAU_pos : 0 < jointTargetMeasure V ξ ε (A ∩ U_R) := hk₀_pos
  have hball_pos : 0 < relaxedMeasure V ξ ε (closedBall 0 R) := by
    have hU_pos : 0 < jointTargetMeasure V ξ ε U_R :=
      hAU_pos.trans_le (measure_mono inter_subset_right)
    simpa [jointTargetMeasure_def, Measure.prod_prod, measure_univ, one_mul, U_R] using hU_pos
  obtain ⟨δ_loc, hδ_loc, hδ_loc1, _, hloc_min⟩ :=
    two_step_replicaExchange_local_minorized_of_invariant hξ hM hM_comp hV hε hτ hreach hjac
      hcold_inv hhot hM_bdd hR0 hR
  let c_enn : ℝ≥0∞ := ENNReal.ofReal δ_loc * jointTargetMeasure V ξ ε (A ∩ U_R)
  have hc_pos : 0 < c_enn := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_loc).ne' hAU_pos.ne'
  have hc_le1 : c_enn ≤ 1 := by
    calc c_enn ≤ ENNReal.ofReal 1 * jointTargetMeasure V ξ ε univ :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hδ_loc1) (measure_mono (subset_univ _))
      _ = 1 := by simp
  have hP2_lb : ∀ z ∈ U_R, c_enn ≤ (P ^ 2) z A := fun z hz ↦ by
    calc c_enn = ENNReal.ofReal δ_loc * (jointTargetMeasure V ξ ε).restrict U_R A := by
          rw [Measure.restrict_apply hA]
      _ ≤ (P ^ 2) z A := hloc_min z hz hA
  let S_never : Set (ℕ → StateSpace ξ) := {ω | ∀ n ≥ 1, ω n ∉ A}
  have hS_meas : MeasurableSet S_never := by
    have : S_never = ⋂ n : ℕ, ⋂ _ : 1 ≤ n, (fun ω : ℕ → StateSpace ξ ↦ ω n) ⁻¹' Aᶜ := by
      ext ω; simp [S_never]
    rw [this]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      hA.compl.preimage (measurable_pi_apply n)
  let M_sup : ℝ≥0∞ := ⨆ z : StateSpace ξ, markovChainLaw (Measure.dirac z) P S_never
  have hM_le1 : M_sup ≤ 1 := iSup_le fun _ ↦ prob_le_one
  have hM_ne_top : M_sup ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM_le1
  have h_on_UR : ∀ z ∈ U_R, markovChainLaw (Measure.dirac z) P S_never ≤ (1 - c_enn) * M_sup := by
    intro z hz
    let A₂ : Set (Fin 3 → StateSpace ξ) := {u | u 2 ∉ A}
    have hA₂ : MeasurableSet A₂ := hA.compl.preimage (measurable_pi_apply 2)
    let H₂ : Set (ℕ → StateSpace ξ) := (fun (x : ℕ → StateSpace ξ) (i : Fin 3) ↦ x i.1) ⁻¹' A₂
    have hS_sub : S_never ⊆ (shift (StateSpace ξ))^[2] ⁻¹' S_never ∩ H₂ := by
      intro ω hω
      refine ⟨fun n hn ↦ ?_, hω 2 (by omega)⟩
      simpa [shift_iterate_apply] using hω (n + 2) (by omega)
    have hmap2 := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac z) P 2 hA₂
    have heval2 : ((markovChainLaw (Measure.dirac z) P).restrict H₂).map (fun ω ↦ ω 2) =
        ((P ^ 2) z).restrict Aᶜ := by
      have hH₂_eval : H₂ = (fun ω : ℕ → StateSpace ξ ↦ ω 2) ⁻¹' Aᶜ := rfl
      rw [hH₂_eval, ← Measure.restrict_map (measurable_pi_apply 2) hA.compl,
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    calc markovChainLaw (Measure.dirac z) P S_never
      _ ≤ markovChainLaw (Measure.dirac z) P ((shift (StateSpace ξ))^[2] ⁻¹' S_never ∩ H₂) :=
          measure_mono hS_sub
      _ = ∫⁻ z₂ in Aᶜ, markovChainLaw (Measure.dirac z₂) P S_never ∂((P ^ 2) z) := by
          rw [← Measure.restrict_apply (hS_meas.preimage (measurable_shift_iterate 2)),
            ← Measure.map_apply (measurable_shift_iterate 2) hS_meas, hmap2,
            Measure.markovChainLaw_eq_comp, Measure.bind_apply hS_meas
              (Kernel.aemeasurable _), heval2]
          refine setLIntegral_congr_fun hA.compl fun z₂ _ ↦ ?_
          rw [Kernel.markovChainKernel_apply]
      _ ≤ ∫⁻ _ in Aᶜ, M_sup ∂((P ^ 2) z) :=
          setLIntegral_mono' hA.compl fun z₂ _ ↦
            le_iSup (fun z : StateSpace ξ ↦ markovChainLaw (Measure.dirac z) P S_never) z₂
      _ = M_sup * (P ^ 2) z Aᶜ := by rw [setLIntegral_const, mul_comm]
      _ = (1 - (P ^ 2) z A) * M_sup := by
          rw [mul_comm, prob_compl_eq_one_sub hA]
      _ ≤ (1 - c_enn) * M_sup := by
          gcongr; exact hP2_lb z hz
  let τ_hit : (ℕ → StateSpace ξ) → WithTop ℕ := hittingAfter (fun n ω ↦ ω n) U_R 1
  have hτ_hit : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ StateSpace ξ)) τ_hit :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter hU_meas
  have hτ_ne_top : ∀ z : StateSpace ξ,
      markovChainLaw (Measure.dirac z) P {ω | τ_hit ω ≠ ⊤} = 1 := fun z ↦ by
    refine le_antisymm prob_le_one ?_
    rw [← replicaExchange_hit_ball_once_eq_one hξ hM hV hτ hreach hjac P_cold hhot hM_bdd hR
      hball_pos z]
    refine measure_mono fun ω hω ↦ ?_
    obtain ⟨k, hk1, hkm⟩ := hω
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (hittingAfter_le_iff.mpr ⟨k, ⟨hk1, le_rfl⟩, hkm⟩)
  have hM_all : ∀ z : StateSpace ξ, markovChainLaw (Measure.dirac z) P S_never ≤
      (1 - c_enn) * M_sup := fun z ↦ by
    have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac z) P hτ_hit MeasurableSet.univ hS_meas
    have hsub : S_never ∩ {ω | τ_hit ω ≠ ⊤} ⊆
        univ ∩ {ω | τ_hit ω ≠ ⊤} ∩
          stoppedValue (fun n ↦ (shift (StateSpace ξ))^[n]) τ_hit ⁻¹' S_never := by
      rintro ω ⟨hωS, hfin⟩
      refine ⟨⟨mem_univ _, hfin⟩, ?_⟩
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
      have huntop : (τ_hit ω).untopA = k := by rw [← hk]; rfl
      rw [mem_preimage, stoppedValue, huntop]
      intro n hn
      simpa [shift_iterate_apply] using hωS (n + k) (by omega)
    have hnull_eq : markovChainLaw (Measure.dirac z) P S_never =
        markovChainLaw (Measure.dirac z) P (S_never ∩ {ω | τ_hit ω ≠ ⊤}) := by
      have hfin_m : MeasurableSet {ω : ℕ → StateSpace ξ | τ_hit ω ≠ ⊤} :=
        (measurableSet_singleton ⊤).compl.preimage hτ_hit.measurable'
      have hcompl0 : markovChainLaw (Measure.dirac z) P (S_never \ {ω | τ_hit ω ≠ ⊤}) = 0 :=
        measure_mono_null (fun _ h ↦ h.2) ((prob_compl_eq_zero_iff hfin_m).mpr (hτ_ne_top z))
      rw [← measure_inter_add_sdiff S_never hfin_m, hcompl0, add_zero]
    calc markovChainLaw (Measure.dirac z) P S_never
      _ = markovChainLaw (Measure.dirac z) P (S_never ∩ {ω | τ_hit ω ≠ ⊤}) := hnull_eq
      _ ≤ ∫⁻ ω in univ ∩ {ω | τ_hit ω ≠ ⊤},
            markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) τ_hit ω)) P S_never
            ∂markovChainLaw (Measure.dirac z) P :=
          (measure_mono hsub).trans_eq hsm
      _ ≤ ∫⁻ _ in univ ∩ {ω | τ_hit ω ≠ ⊤}, (1 - c_enn) * M_sup
            ∂markovChainLaw (Measure.dirac z) P := by
          refine setLIntegral_mono' (MeasurableSet.univ.inter
            ((measurableSet_singleton ⊤).compl.preimage hτ_hit.measurable')) ?_
          intro ω ⟨_, hfin⟩
          exact h_on_UR _ (hittingAfter_mem_set_of_ne_top hfin)
      _ = (1 - c_enn) * M_sup := by
          rw [setLIntegral_const, univ_inter, hτ_ne_top z, mul_one]
  have hM_contr : M_sup ≤ (1 - c_enn) * M_sup := iSup_le hM_all
  have h_lt1 : 1 - c_enn < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc_pos.ne'
  have hM_zero : M_sup = 0 := by
    by_contra hne
    have hlt : (1 - c_enn) * M_sup < 1 * M_sup :=
      ENNReal.mul_lt_mul_left hne hM_ne_top h_lt1
    rw [one_mul] at hlt
    exact (hM_contr.trans_lt hlt).false
  have honce_A : ∀ z : StateSpace ξ,
      markovChainLaw (Measure.dirac z) P {ω | ∃ k ≥ 1, ω k ∈ A} = 1 := fun z ↦ by
    have hS_zero : markovChainLaw (Measure.dirac z) P S_never = 0 :=
      le_antisymm ((le_iSup _ z).trans_eq hM_zero) bot_le
    have hhitA_meas : MeasurableSet {ω : ℕ → StateSpace ξ | ∃ k ≥ 1, ω k ∈ A} := by
      rw [show {ω : ℕ → StateSpace ξ | ∃ k ≥ 1, ω k ∈ A} =
          ⋃ k : ℕ, ⋃ _ : 1 ≤ k, (fun ω ↦ ω k) ⁻¹' A by ext ω; simp]
      exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
        hA.preimage (measurable_pi_apply k)
    have hcompl_eq : ({ω : ℕ → StateSpace ξ | ∃ k ≥ 1, ω k ∈ A})ᶜ = S_never := by
      ext ω; simp [S_never]
    exact (prob_compl_eq_zero_iff hhitA_meas).mp (hcompl_eq ▸ hS_zero)
  exact frequently_mem_eq_one_of_once_eq_one P hA honce_A x₀

/-- `Π`-irreducibility of `(replicaExchangeKernel V ξ τ ε P_cold P_hot K) ^ 2` assuming only
`P_cold.Invariant (manifoldTargetMeasure V ξ)` and `HotLocalSamplerAssumptions`. -/
theorem isIrreducible_replicaExchangeKernel_sq_of_local
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K) :
    Kernel.IsIrreducible (jointTargetMeasure V ξ ε)
      ((replicaExchangeKernel V ξ τ ε P_cold P_hot K) ^ 2) := by
  have := hhot.hot_isMarkov
  let P := replicaExchangeKernel V ξ τ ε P_cold P_hot K
  obtain ⟨_, _, _, _⟩ := harris_local_setup hξ hM hM_comp hV hε hτ hreach hjac P_cold hhot
  obtain ⟨R_M, hR_M0, hM_bdd⟩ := compact_manifold_norm_bound hM_comp
  rw [Kernel.isIrreducible_iff]
  intro A hA hpiA z₀
  let U_k (k : ℕ) : Set (StateSpace ξ) :=
    (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 (R_M + τ + k)
  have hiU : (⋃ k : ℕ, A ∩ U_k k) = A := by
    ext ⟨q, x⟩
    simp only [mem_iUnion, mem_inter_iff, U_k, mem_prod, mem_univ, true_and,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨_, hqx, _⟩; exact hqx
    · intro hqx
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      exact ⟨k, hqx, by linarith⟩
  have hk0 : ∃ k₀ : ℕ, 0 < jointTargetMeasure V ξ ε (A ∩ U_k k₀) := by
    by_contra hnone
    push Not at hnone
    exact hpiA.ne' (hiU ▸ measure_iUnion_null fun k ↦ le_antisymm (hnone k) bot_le)
  obtain ⟨k₀, hk₀_pos⟩ := hk0
  let R : ℝ := R_M + τ + k₀
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hR : R_M + τ ≤ R := by dsimp only [R]; linarith
  let U_R : Set (StateSpace ξ) := (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 R
  have hU_meas : MeasurableSet U_R := MeasurableSet.univ.prod measurableSet_closedBall
  have hAU_pos : 0 < jointTargetMeasure V ξ ε (A ∩ U_R) := hk₀_pos
  have hball_pos : 0 < relaxedMeasure V ξ ε (closedBall 0 R) := by
    have hU_pos : 0 < jointTargetMeasure V ξ ε U_R :=
      hAU_pos.trans_le (measure_mono inter_subset_right)
    simpa [jointTargetMeasure_def, Measure.prod_prod, measure_univ, one_mul, U_R] using hU_pos
  obtain ⟨δ_loc, hδ_loc, _, _, hloc_min⟩ :=
    two_step_replicaExchange_local_minorized_of_invariant hξ hM hM_comp hV hε hτ hreach hjac
      hcold_inv hhot hM_bdd hR0 hR
  obtain ⟨δ_R, hδ_R, hhot_loc⟩ := hhot.hot_local_minorized R hR0
  have hP_UR_pos : ∀ z ∈ U_R, ENNReal.ofReal δ_R * relaxedMeasure V ξ ε (closedBall 0 R) ≤
      P z U_R := fun z hz ↦ by
    let R_ex := exactExchangeKernel V ξ τ ε
    let Q := indepEvolutionKernel P_cold P_hot K
    have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold P_hot K
    have hR_UR : ∀ w ∈ U_R, R_ex w U_R = 1 := fun w hw ↦ by
      rw [exactExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach hjac w]
      have hSw : manifoldExchangeMap ξ τ w ∈ U_R :=
        ⟨mem_univ _, manifoldExchangeMap_mem_closedBall_of_mem hξ hM hτ hreach hM_bdd hR hw.2⟩
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hU_meas,
        indicator_of_mem hSw, indicator_of_mem hw, Pi.one_apply, mul_one]
      rw [add_tsub_cancel_of_le (exactExchangeAcceptProb_le_one V ξ τ ε w)]
    have hQ_UR : ENNReal.ofReal δ_R * relaxedMeasure V ξ ε (closedBall 0 R) ≤ Q z U_R := by
      rw [indepEvolutionKernel_apply, Measure.prod_prod, measure_univ, one_mul]
      have hres : (relaxedMeasure V ξ ε).restrict (closedBall 0 R) (closedBall 0 R) =
          relaxedMeasure V ξ ε (closedBall 0 R) := by
        rw [Measure.restrict_apply measurableSet_closedBall, Set.inter_self]
      rw [← hres]
      exact hhot_loc z.2 hz.2 measurableSet_closedBall
    dsimp only [P]
    rw [replicaExchangeKernel_def, Kernel.comp_apply' _ _ _ hU_meas]
    calc ENNReal.ofReal δ_R * relaxedMeasure V ξ ε (closedBall 0 R)
      _ ≤ Q z U_R := hQ_UR
      _ = ∫⁻ _ in U_R, (1 : ℝ≥0∞) ∂(Q z) := by rw [setLIntegral_const, one_mul]
      _ = ∫⁻ w in U_R, R_ex w U_R ∂(Q z) := (setLIntegral_congr_fun hU_meas hR_UR).symm
      _ ≤ ∫⁻ w, R_ex w U_R ∂(Q z) := setLIntegral_le_lintegral _ _
  have hhit_once := replicaExchange_hit_ball_once_eq_one hξ hM hV hτ hreach hjac P_cold hhot
    hM_bdd hR hball_pos z₀
  have hk_ex : ∃ k : ℕ, 1 ≤ k ∧ 0 < (P ^ k) z₀ U_R := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ k : ℕ, 1 ≤ k → (P ^ k) z₀ U_R = 0 := fun k hk ↦ le_antisymm (hnone k hk) bot_le
    have hsum0 : markovChainLaw (Measure.dirac z₀) P {ω | ∃ k ≥ 1, ω k ∈ U_R} = 0 := by
      rw [show {ω : ℕ → StateSpace ξ | ∃ k ≥ 1, ω k ∈ U_R} =
          ⋃ k : ℕ, ⋃ _ : 1 ≤ k, (fun ω ↦ ω k) ⁻¹' U_R by ext ω; simp]
      refine measure_iUnion_null fun k ↦ measure_iUnion_null fun hk ↦ ?_
      rw [← Measure.map_apply (measurable_pi_apply k) hU_meas,
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
      exact h0 k hk
    exact one_ne_zero (hhit_once.symm.trans hsum0)
  obtain ⟨k, hk1, hPk_pos⟩ := hk_ex
  have hstep_A : ∀ m : ℕ, 0 < ((P ^ 2) ^ m) z₀ U_R →
      0 < ((P ^ 2) ^ (m + 1)) z₀ A := fun m hm ↦ by
    have hcA : 0 < ENNReal.ofReal δ_loc * jointTargetMeasure V ξ ε (A ∩ U_R) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_loc).ne' hAU_pos.ne'
    have hpow_succ : ((P ^ 2) ^ (m + 1)) z₀ A =
        ∫⁻ z, (P ^ 2) z A ∂(((P ^ 2) ^ m) z₀) := by
      rw [show m + 1 = 1 + m by omega, Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ hA]
    rw [hpow_succ]
    refine lt_of_lt_of_le (ENNReal.mul_pos hcA.ne' hm.ne') ?_
    calc (ENNReal.ofReal δ_loc * jointTargetMeasure V ξ ε (A ∩ U_R)) * ((P ^ 2) ^ m) z₀ U_R
      _ = ∫⁻ _ in U_R, ENNReal.ofReal δ_loc * (jointTargetMeasure V ξ ε).restrict U_R A
            ∂(((P ^ 2) ^ m) z₀) := by
          rw [setLIntegral_const, Measure.restrict_apply hA]
      _ ≤ ∫⁻ z in U_R, (P ^ 2) z A ∂(((P ^ 2) ^ m) z₀) :=
          setLIntegral_mono' hU_meas fun z hz ↦ hloc_min z hz hA
      _ ≤ ∫⁻ z, (P ^ 2) z A ∂(((P ^ 2) ^ m) z₀) := setLIntegral_le_lintegral _ _
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m + 1, hstep_A m ?_⟩
    simpa only [← pow_mul, show 2 * m = m + m by ring] using hPk_pos
  · have hcU : 0 < ENNReal.ofReal δ_R * relaxedMeasure V ξ ε (closedBall 0 R) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_R).ne' hball_pos.ne'
    have h_even_pos : 0 < ((P ^ 2) ^ (m + 1)) z₀ U_R := by
      have heq_pow : ((P ^ 2) ^ (m + 1)) z₀ U_R = (P ^ (2 * m + 1 + 1)) z₀ U_R := by
        rw [← pow_mul, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      rw [heq_pow, show 2 * m + 1 + 1 = 1 + (2 * m + 1) by omega, Kernel.pow_add, pow_one,
        Kernel.comp_apply' _ _ _ hU_meas]
      refine lt_of_lt_of_le (ENNReal.mul_pos hcU.ne' hPk_pos.ne') ?_
      calc (ENNReal.ofReal δ_R * relaxedMeasure V ξ ε (closedBall 0 R)) *
            (P ^ (2 * m + 1)) z₀ U_R
        _ = ∫⁻ _ in U_R, ENNReal.ofReal δ_R * relaxedMeasure V ξ ε (closedBall 0 R)
              ∂((P ^ (2 * m + 1)) z₀) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ z in U_R, P z U_R ∂((P ^ (2 * m + 1)) z₀) := setLIntegral_mono' hU_meas hP_UR_pos
        _ ≤ ∫⁻ z, P z U_R ∂((P ^ (2 * m + 1)) z₀) := setLIntegral_le_lintegral _ _
    exact ⟨m + 2, hstep_A (m + 1) h_even_pos⟩

/-- **Repaired Theorem 4.4 (convergence in total variation under local hot minorization)**:
`‖P^N(z, ·) - Π‖_TV → 0` as `N → ∞` for every initial state `z = (q, x) ∈ ↥M × ℝ^n`, assuming
only `P_cold.Invariant (manifoldTargetMeasure V ξ)` and `HotLocalSamplerAssumptions` (without
global hot Doeblin on `ℝ^n` or component-wise cold minorization). -/
theorem replicaExchangeKernel_tvDist_tendsto_of_local
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K) (z : StateSpace ξ) :
    Tendsto
      (fun N : ℕ ↦ tvDist (((replicaExchangeKernel V ξ τ ε P_cold P_hot K ^ N :
          Kernel (StateSpace ξ) (StateSpace ξ))) ∘ₘ Measure.dirac z)
        (jointTargetMeasure V ξ ε))
      atTop (𝓝 0) := by
  have := hhot.hot_isMarkov
  let P := replicaExchangeKernel V ξ τ ε P_cold P_hot K
  let pi_joint := jointTargetMeasure V ξ ε
  obtain ⟨_, _, _, _⟩ := harris_local_setup hξ hM hM_comp hV hε hτ hreach hjac P_cold hhot
  have hinv_P : P.Invariant pi_joint :=
    replicaExchangeKernel_invariant_of_local hξ hM hV
      (integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous)
      hε hτ hreach hjac hcold_inv hhot
  have hharris_P : P.IsHarrisRecurrent pi_joint :=
    isHarrisRecurrent_replicaExchangeKernel_of_local hξ hM hM_comp hV hε hτ hreach hjac hcold_inv
      hhot
  have hirr_sq : (P ^ 2).IsIrreducible pi_joint :=
    isIrreducible_replicaExchangeKernel_sq_of_local hξ hM hM_comp hV hε hτ hreach hjac hcold_inv
      hhot
  have hharris_sq : (P ^ 2).IsHarrisRecurrent pi_joint :=
    hharris_P.pow_of_isIrreducible hinv_P (by omega : 1 ≤ 2)
  have hinv_sq : (P ^ 2).Invariant pi_joint := hinv_P.pow 2
  obtain ⟨R_M', hM_bdd'⟩ := hM_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R_M : ℝ := max R_M' 0
  have hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M := fun q hq ↦
    le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM_bdd' hq)
      (le_max_left _ _)
  let R : ℝ := R_M + τ
  have hR0 : 0 ≤ R := by dsimp only [R, R_M]; positivity
  let U_R : Set (StateSpace ξ) := (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 R
  have hU_meas : MeasurableSet U_R := MeasurableSet.univ.prod measurableSet_closedBall
  obtain ⟨δ_loc, hδ_loc, hδ_loc1, hU_pos, hloc_min⟩ :=
    two_step_replicaExchange_local_minorized_of_invariant hξ hM hM_comp hV hε hτ hreach hjac
      hcold_inv hhot hM_bdd hR0 le_rfl
  let ν_R : Measure (StateSpace ξ) := (pi_joint U_R)⁻¹ • pi_joint.restrict U_R
  have hpiU_ne_top : pi_joint U_R ≠ ⊤ := (measure_lt_top _ _).ne
  have hν_prob : IsProbabilityMeasure ν_R := ⟨by
    rw [_root_.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hU_pos.ne' hpiU_ne_top]⟩
  have hνU_pos : 0 < ν_R U_R := by
    rw [_root_.smul_apply, Measure.restrict_apply hU_meas, Set.inter_self, smul_eq_mul,
      ENNReal.inv_mul_cancel hU_pos.ne' hpiU_ne_top]
    exact zero_lt_one
  let δ_eff : ℝ := δ_loc * pi_joint.real U_R
  have hpiU_real_pos : 0 < pi_joint.real U_R := ENNReal.toReal_pos hU_pos.ne' hpiU_ne_top
  have hpiU_real_le1 : pi_joint.real U_R ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := pi_joint))
  have hδ_eff_pos : 0 < δ_eff := mul_pos hδ_loc hpiU_real_pos
  have hδ_eff_le1 : δ_eff ≤ 1 := by
    calc δ_eff ≤ 1 * 1 := mul_le_mul hδ_loc1 hpiU_real_le1 hpiU_real_pos.le zero_le_one
      _ = 1 := one_mul 1
  have hmin_sq : IsSmallSetDoeblinMinorized (P ^ 2) U_R δ_eff ν_R := by
    refine isSmallSetDoeblinMinorized_iff.mpr ⟨hδ_eff_pos.le, hν_prob, fun w hw B hB ↦ ?_⟩
    have hmul_eq : ENNReal.ofReal δ_eff * ν_R B =
        ENNReal.ofReal δ_loc * pi_joint.restrict U_R B := by
      dsimp only [δ_eff, ν_R]
      rw [ENNReal.ofReal_mul hδ_loc.le, Measure.real, ENNReal.ofReal_toReal hpiU_ne_top,
        _root_.smul_apply, smul_eq_mul, mul_assoc, ← mul_assoc (pi_joint U_R) (pi_joint U_R)⁻¹,
        ENNReal.mul_inv_cancel hU_pos.ne' hpiU_ne_top, one_mul]
    rw [hmul_eq]
    exact hloc_min w hw hB
  have htv_sq_pt : ∀ w : StateSpace ξ,
      Tendsto (fun m : ℕ ↦ tvDist (((P ^ 2) ^ m) w) pi_joint) atTop (𝓝 0) :=
    hharris_sq.tendsto_tvDist_pow_of_smallSet_pos hinv_sq hU_meas hδ_eff_pos hδ_eff_le1 hmin_sq
      hU_pos hνU_pos
  have htv_even : Tendsto (fun m : ℕ ↦ tvDist ((P ^ (2 * m)) ∘ₘ Measure.dirac z) pi_joint)
      atTop (𝓝 0) := by
    simpa only [← pow_mul, Measure.dirac_bind (Kernel.measurable _)] using htv_sq_pt z
  have htv_odd : Tendsto (fun m : ℕ ↦ tvDist ((P ^ (2 * m + 1)) ∘ₘ Measure.dirac z) pi_joint)
      atTop (𝓝 0) := by
    have hcomp_pt : ∀ m : ℕ,
        (P ^ (2 * m + 1)) ∘ₘ Measure.dirac z = ((P ^ 2) ^ m : Kernel _ _) ∘ₘ (P z) := by
      intro m
      have hpow_m : (P ^ (2 * m) : Kernel _ _) = (P ^ 2) ^ m := pow_mul P 2 m
      rw [Kernel.pow_add, pow_one, hpow_m, ← Measure.comp_assoc, Measure.dirac_bind P.measurable]
    simp_rw [hcomp_pt]
    exact tendsto_tvDist_pow_comp_of_forall_tendsto htv_sq_pt (P z)
  rw [Metric.tendsto_atTop] at htv_even htv_odd ⊢
  intro ε_tv hε_tv
  obtain ⟨N_e, hNe⟩ := htv_even ε_tv hε_tv
  obtain ⟨N_o, hNo⟩ := htv_odd ε_tv hε_tv
  refine ⟨2 * max N_e N_o + 1, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : N_e ≤ m := by omega
    simpa [two_mul] using hNe m hm
  · have hm : N_o ≤ m := by omega
    exact hNo m hm

/-- **Repaired Theorem 4.4 (uniqueness of stationary measure under local hot minorization)**:
`jointTargetMeasure V ξ ε` is the unique invariant probability measure of
`replicaExchangeKernel`. -/
theorem replicaExchangeKernel_invariant_unique_of_local
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K)
    {π' : Measure (StateSpace ξ)} [IsProbabilityMeasure π']
    (hπ' : (replicaExchangeKernel V ξ τ ε P_cold P_hot K).Invariant π') :
    π' = jointTargetMeasure V ξ ε := by
  have := hhot.hot_isMarkov
  obtain ⟨_, _, _, _⟩ := harris_local_setup hξ hM hM_comp hV hε hτ hreach hjac P_cold hhot
  have hharris :=
    isHarrisRecurrent_replicaExchangeKernel_of_local hξ hM hM_comp hV hε hτ hreach hjac hcold_inv
      hhot
  have hinv :=
    replicaExchangeKernel_invariant_of_local hξ hM hV
      (integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous)
      hε hτ hreach hjac hcold_inv hhot
  exact hharris.eq_of_invariant hinv hπ'

/-- **Repaired Theorem 4.4 (`Π`-irreducibility under local hot minorization)**:
`replicaExchangeKernel` is `jointTargetMeasure V ξ ε`-irreducible on `↥M × ℝ^n`. -/
theorem isIrreducible_replicaExchangeKernel_of_local
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K) :
    Kernel.IsIrreducible (jointTargetMeasure V ξ ε)
      (replicaExchangeKernel V ξ τ ε P_cold P_hot K) := by
  have := hhot.hot_isMarkov
  have : IsMarkovKernel (replicaExchangeKernel V ξ τ ε P_cold P_hot K) :=
    isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac P_cold P_hot K
  exact (isHarrisRecurrent_replicaExchangeKernel_of_local
    hξ hM hM_comp hV hε hτ hreach hjac hcold_inv hhot).isIrreducible

/-- **Repaired Theorem 4.4 (general-state-space aperiodicity under local hot minorization)**:
`replicaExchangeKernel` satisfies `Kernel.IsAperiodicGeneral` on `↥M × ℝ^n`. -/
theorem isAperiodicGeneral_replicaExchangeKernel_of_local
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotLocalSamplerAssumptions V ξ ε P_hot K) :
    (replicaExchangeKernel V ξ τ ε P_cold P_hot K).IsAperiodicGeneral := by
  have := hhot.hot_isMarkov
  let P := replicaExchangeKernel V ξ τ ε P_cold P_hot K
  let pi_joint := jointTargetMeasure V ξ ε
  obtain ⟨_, _, _, _⟩ := harris_local_setup hξ hM hM_comp hV hε hτ hreach hjac P_cold hhot
  rw [Kernel.isAperiodicGeneral_iff, Kernel.isPeriodic_iff]
  rintro ⟨d, hd, S, hS_meas, hS_ne, hS_disj, hS_step⟩
  have hpow_step : ∀ (n_step : ℕ) (i : Fin d), ∀ x ∈ S i,
      (P ^ n_step) x (S ⟨(i.1 + n_step) % d, Nat.mod_lt _ (by omega)⟩) = 1 := by
    intro n_step
    induction n_step with
    | zero =>
      intro i x hx
      have hmod : (⟨(i.1 + 0) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i := by
        ext; simp [Nat.mod_eq_of_lt i.2]
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, hmod, Measure.dirac_apply' _ (hS_meas i),
        indicator_of_mem hx, Pi.one_apply]
    | succ k ih =>
      intro i x hx
      have hidx : ⟨(i.1 + (k + 1)) % d, Nat.mod_lt _ (by omega)⟩ =
          (⟨((⟨(i.1 + k) % d, Nat.mod_lt _ (by omega)⟩ : Fin d).1 + 1) % d,
            Nat.mod_lt _ (by omega)⟩ : Fin d) := by
        ext; simp [Nat.add_assoc, Nat.mod_add_mod]
      let i_k : Fin d := ⟨(i.1 + k) % d, Nat.mod_lt _ (by omega)⟩
      let i_next : Fin d := ⟨(i.1 + (k + 1)) % d, Nat.mod_lt _ (by omega)⟩
      have hstep_ae : ∀ᵐ y ∂((P ^ k) x), P y (S i_next) = 1 := by
        have hcomp0 : (P ^ k) x (S i_k)ᶜ = 0 :=
          (prob_compl_eq_zero_iff (hS_meas i_k)).mpr (ih i x hx)
        filter_upwards [ae_iff.mpr hcomp0] with y hy
        dsimp only [i_next]
        rw [hidx]
        exact hS_step i_k y (by simpa [i_k] using hy)
      have hpow : (P ^ (k + 1) : Kernel _ _) = P ∘ₖ (P ^ k) := by
        rw [Nat.add_comm k 1, Kernel.pow_add, pow_one]
      rw [hpow, Kernel.comp_apply' _ _ _ (hS_meas i_next)]
      rw [lintegral_congr_ae hstep_ae, lintegral_const, one_mul, measure_univ]
  obtain ⟨z0, hz0⟩ := hS_ne ⟨0, by omega⟩
  have htv := replicaExchangeKernel_tvDist_tendsto_of_local
    hξ hM hM_comp hV hε hτ hreach hjac hcold_inv hhot z0
  have h_eq_one : ∀ i : Fin d, pi_joint (S i) = 1 := fun i ↦ by
    have hsub : Tendsto (fun m : ℕ ↦
        tvDist ((P ^ (m * d + i.1)) ∘ₘ Measure.dirac z0) pi_joint) atTop (𝓝 0) :=
      htv.comp (tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun m hm ↦ hm.trans ((Nat.le_mul_of_pos_right m (by omega)).trans
          (Nat.le_add_right _ _))⟩)
    have hev : ∀ m : ℕ, ((P ^ (m * d + i.1)) ∘ₘ Measure.dirac z0).real (S i) = 1 := fun m ↦ by
      rw [Measure.dirac_bind (Kernel.measurable _)]
      have hmod : (⟨(0 + (m * d + i.1)) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i := by
        ext; simp [Nat.mod_eq_of_lt i.2]
      have h1 := hpow_step (m * d + i.1) ⟨0, by omega⟩ z0 hz0
      rw [hmod] at h1
      simp [Measure.real, h1]
    have hdiff : Tendsto (fun m : ℕ ↦ |1 - pi_joint.real (S i)|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hsub (fun _ ↦ abs_nonneg _) fun m ↦ ?_
      have hle := abs_measureReal_sub_le_tvDist
        (μ := (P ^ (m * d + i.1)) ∘ₘ Measure.dirac z0) (ν := pi_joint) (hS_meas i)
      rwa [hev m] at hle
    have hreal : pi_joint.real (S i) = 1 := by
      have : |1 - pi_joint.real (S i)| = 0 := tendsto_nhds_unique tendsto_const_nhds hdiff
      linarith [abs_eq_zero.mp this]
    rw [← ENNReal.ofReal_one, ← hreal, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top pi_joint _)]
  have hsum : pi_joint (S ⟨0, by omega⟩ ∪ S ⟨1, by omega⟩) = 2 := by
    rw [measure_union (hS_disj (by simp [Fin.ext_iff])) (hS_meas _), h_eq_one _, h_eq_one _]
    norm_num
  have hle1 : pi_joint (S ⟨0, by omega⟩ ∪ S ⟨1, by omega⟩) ≤ 1 := prob_le_one
  rw [hsum] at hle1
  norm_num at hle1

end LocalHarrisConvergence

section GaussianRWMHWitness

variable {n m : ℕ}

/-- Symmetric Gaussian random-walk proposal density on `ℝ^n`:
`q(x, y) = (√π)⁻ⁿ exp(-‖y - x‖²)`. -/
noncomputable def gaussianRwmhProposal (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ ^ n * Real.exp (-‖y - x‖ ^ 2)

lemma gaussianRwmhProposal_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianRwmhProposal n x y = (Real.sqrt Real.pi)⁻¹ ^ n * Real.exp (-‖y - x‖ ^ 2) := by
  rfl

lemma gaussianRwmhProposal_pos (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianRwmhProposal n x y := by
  unfold gaussianRwmhProposal
  exact mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) _) (Real.exp_pos _)

lemma gaussianRwmhProposal_symm (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianRwmhProposal n x y = gaussianRwmhProposal n y x := by
  simp only [gaussianRwmhProposal, norm_sub_rev]

lemma measurable_uncurry_gaussianRwmhProposal (n : ℕ) :
    Measurable (Function.uncurry (gaussianRwmhProposal n)) := by
  change Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    (Real.sqrt Real.pi)⁻¹ ^ n * Real.exp (-‖p.2 - p.1‖ ^ 2)
  exact measurable_const.mul (Real.measurable_exp.comp
    ((measurable_snd.sub measurable_fst).norm.pow_const 2).neg)

lemma lintegral_gaussianRwmhProposal_eq_one (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (gaussianRwmhProposal n x y) ∂volume = 1 := by
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y - x‖ ^ 2)) volume := by
    have h0 := (integrable_exp_neg_const_mul_norm_sq (m := n) one_pos).comp_sub_right x
    simpa [one_mul] using h0
  have hval : ∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-‖y - x‖ ^ 2) ∂volume =
      (Real.sqrt Real.pi) ^ n := by
    rw [integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y‖ ^ 2)) x,
      integral_exp_neg_norm_sq, Real.sqrt_eq_rpow Real.pi, ← Real.rpow_natCast,
      ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hreal : ∫ y : EuclideanSpace ℝ (Fin n), gaussianRwmhProposal n x y ∂volume = 1 := by
    simp only [gaussianRwmhProposal]
    rw [integral_const_mul, hval]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n hsqrt_ne)]
  have hnonneg : 0 ≤ᵐ[volume] fun y ↦ gaussianRwmhProposal n x y :=
    ae_of_all _ fun y ↦ (gaussianRwmhProposal_pos n x y).le
  have hint_q : Integrable (fun y ↦ gaussianRwmhProposal n x y) volume := by
    simp only [gaussianRwmhProposal]
    exact hint.const_mul ((Real.sqrt Real.pi)⁻¹ ^ n)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_q hnonneg, hreal, ENNReal.ofReal_one]

/-- Unbounded-state-space Gaussian Random-Walk Metropolis–Hastings kernel targeting
`relaxedMeasure V ξ ε` on `ℝ^n`. -/
noncomputable def gaussianRwmhHotKernel
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  mhKernel volume
    (fun x ↦ ENNReal.ofReal (Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)))
    (fun x y ↦ ENNReal.ofReal (gaussianRwmhProposal n x y))

lemma gaussianRwmhHotKernel_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    gaussianRwmhHotKernel V ξ ε =
      mhKernel volume
        (fun x ↦ ENNReal.ofReal (Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)))
        (fun x y ↦ ENNReal.ofReal (gaussianRwmhProposal n x y)) := by
  rfl

private lemma relaxedWeight_eq_ofReal_exp (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    relaxedWeight V ξ ε x = ENNReal.ofReal (Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) := by
  simp [relaxedWeight_def]

private lemma integrable_relaxedDensity_real {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) volume := by
  refine hV.integrable_exp.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (Real.continuous_exp.comp (hV.smooth.continuous.neg.sub
      ((hξ.norm.pow 2).div_const ε))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hnonneg : 0 ≤ ‖ξ x‖ ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    linarith

/-- Concrete Gaussian RWMH kernel `gaussianRwmhHotKernel V ξ ε` satisfies
`HotLocalSamplerAssumptions V ξ ε _ 1` for every continuous `ξ`, `PotentialAssumptions V`,
and `ε > 0`. -/
theorem hotLocalSamplerAssumptions_gaussianRwmhHotKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) {ε : ℝ} (hε : 0 < ε) :
    HotLocalSamplerAssumptions V ξ ε (gaussianRwmhHotKernel V ξ ε) 1 := by
  let p : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)
  let q := gaussianRwmhProposal n
  have hp_cont : Continuous p :=
    Real.continuous_exp.comp (hV.smooth.continuous.neg.sub ((hξ.norm.pow 2).div_const ε))
  have hp_meas : Measurable p := hp_cont.measurable
  have hp_int : Integrable p volume := integrable_relaxedDensity_real hV hξ hε
  have hp_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin n))⦄, IsCompact K → K.Nonempty →
      ∃ m_K > 0, ∃ M_K > 0, ∀ x ∈ K, m_K ≤ p x ∧ p x ≤ M_K :=
    fun _ hK hKne ↦ exists_pos_bdd_on_isCompact_of_continuous_pos
      hp_cont (fun _ ↦ Real.exp_pos _) hK hKne
  have hq_meas : Measurable (Function.uncurry q) := measurable_uncurry_gaussianRwmhProposal n
  have hq_enn : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (q x y)) :=
    hq_meas.ennreal_ofReal
  have hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂volume = 1 :=
    lintegral_gaussianRwmhProposal_eq_one n
  have hmk_mh : IsMarkovKernel (mhKernel volume (fun x ↦ ENNReal.ofReal (p x))
      (fun x y ↦ ENNReal.ofReal (q x y))) :=
    isMarkovKernel_mhKernel volume hp_meas.ennreal_ofReal hq_enn hprob
  have : IsMarkovKernel (gaussianRwmhHotKernel V ξ ε) := hmk_mh
  let ε_q : ℝ := (Real.sqrt Real.pi)⁻¹ ^ n * Real.exp (-1)
  have hε_q : 0 < ε_q :=
    mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) _) (Real.exp_pos _)
  have hq_ball : ∀ x y : EuclideanSpace ℝ (Fin n), dist x y < 1 → ε_q ≤ q x y := by
    intro x y hxy
    dsimp only [ε_q, q, gaussianRwmhProposal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [dist_eq_norm, norm_sub_rev] at hxy
    have hsq : ‖y - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y - x)]
    linarith
  have hπ_eq : normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (p x)) =
      relaxedMeasure V ξ ε := by
    rw [relaxedMeasure_def]
    congr 1
    ext x
    exact (relaxedWeight_eq_ofReal_exp V ξ ε x).symm
  refine ⟨this, ?_, ?_, ?_⟩
  · rw [← hπ_eq]
    exact isReversible_mhKernel_normalizedDensityMeasure volume hp_meas.ennreal_ofReal
      hq_enn (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
  · have hhar := isHarrisRecurrent_mhKernel_of_compact_pos hp_meas hp_int hp_cpt hq_meas
      (gaussianRwmhProposal_symm n) hprob zero_lt_one hε_q hq_ball
    rw [hπ_eq] at hhar
    convert hhar using 1
    exact pow_one _
  · intro R hR0
    have hK_cpt : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      isCompact_closedBall 0 R
    have hK_ne : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty :=
      ⟨0, by simp [hR0]⟩
    obtain ⟨m_R, hm_R, M_R, hM_R, hbd⟩ := hp_cpt hK_cpt hK_ne
    have hZ_pos : 0 < ∫⁻ x, ENNReal.ofReal (p x) ∂volume :=
      (mh_target_lintegral_pos_lt_top_aux hp_int hp_cpt).1
    have hZ_top : ∫⁻ x, ENNReal.ofReal (p x) ∂volume ≠ ⊤ :=
      (mh_target_lintegral_pos_lt_top_aux hp_int hp_cpt).2
    let Z_real : ℝ := (∫⁻ x, ENNReal.ofReal (p x) ∂volume).toReal
    have hZ_real_pos : 0 < Z_real := ENNReal.toReal_pos hZ_pos.ne' hZ_top
    let c_q : ℝ := (Real.sqrt Real.pi)⁻¹ ^ n * Real.exp (-(2 * R) ^ 2)
    have hc_q : 0 < c_q :=
      mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) _) (Real.exp_pos _)
    let δ_R : ℝ := c_q * (m_R / M_R) * (Z_real / M_R)
    have hδ_R : 0 < δ_R :=
      mul_pos (mul_pos hc_q (div_pos hm_R hM_R)) (div_pos hZ_real_pos hM_R)
    refine ⟨δ_R, hδ_R, fun x hx B hB ↦ ?_⟩
    rw [pow_one]
    have hmh : gaussianRwmhHotKernel V ξ ε x B ≥
        ∫⁻ y in B ∩ closedBall 0 R,
          ENNReal.ofReal (q x y) * mhAcceptProb (fun a ↦ ENNReal.ofReal (p a))
            (fun a b ↦ ENNReal.ofReal (q a b)) x y ∂volume := by
      calc ∫⁻ y in B ∩ closedBall 0 R,
            ENNReal.ofReal (q x y) * mhAcceptProb (fun a ↦ ENNReal.ofReal (p a))
              (fun a b ↦ ENNReal.ofReal (q a b)) x y ∂volume
        _ ≤ ∫⁻ y in B, ENNReal.ofReal (q x y) *
              mhAcceptProb (fun a ↦ ENNReal.ofReal (p a))
                (fun a b ↦ ENNReal.ofReal (q a b)) x y ∂volume := by
            rw [← lintegral_indicator (hB.inter measurableSet_closedBall),
              ← lintegral_indicator hB]
            exact lintegral_mono
              (Set.indicator_le_indicator_of_subset inter_subset_left (fun _ ↦ zero_le))
        _ = ((volume.withDensity (fun y ↦ ENNReal.ofReal (q x y))).withDensity
              (mhAcceptProb (fun a ↦ ENNReal.ofReal (p a))
                (fun a b ↦ ENNReal.ofReal (q a b)) x)) B := by
            rw [withDensity_apply _ hB,
              setLIntegral_withDensity_eq_setLIntegral_mul volume
                hq_enn.of_uncurry_left
                (measurable_uncurry_mhAcceptProb hp_meas.ennreal_ofReal hq_enn).of_uncurry_left hB]
            rfl
        _ ≤ gaussianRwmhHotKernel V ξ ε x B := by
            dsimp only [gaussianRwmhHotKernel]
            rw [mhKernel_apply volume hp_meas.ennreal_ofReal hq_enn
              (fun _ _ ↦ ENNReal.ofReal_ne_top) x]
            exact le_self_add
    have hpt : ∀ y ∈ B ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal (c_q * (m_R / M_R)) ≤
          ENNReal.ofReal (q x y) * mhAcceptProb (fun a ↦ ENNReal.ofReal (p a))
            (fun a b ↦ ENNReal.ofReal (q a b)) x y := by
      intro y hy
      have hyK : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hy.2
      have hdist : ‖y - x‖ ≤ 2 * R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx hyK
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hyK hx
          _ = 2 * R := by ring
      have hq_le : c_q ≤ q x y := by
        dsimp only [c_q, q, gaussianRwmhProposal]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have : ‖y - x‖ ^ 2 ≤ (2 * R) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
        linarith
      have hq_pos : 0 < q x y := gaussianRwmhProposal_pos n x y
      have hq_sym : q y x = q x y := gaussianRwmhProposal_symm n y x
      have hmul_ne : ENNReal.ofReal (p x) * ENNReal.ofReal (q x y) ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr (hm_R.trans_le (hbd x hx).1)).ne'
          (ENNReal.ofReal_pos.mpr hq_pos).ne'
      have hacc : ENNReal.ofReal (m_R / M_R) ≤
          mhAcceptProb (fun a ↦ ENNReal.ofReal (p a))
            (fun a b ↦ ENNReal.ofReal (q a b)) x y := by
        rw [mhAcceptProb_of_mul_ne_zero hmul_ne, hq_sym,
          ← ENNReal.ofReal_mul (hm_R.trans_le (hbd y hyK).1).le,
          ← ENNReal.ofReal_mul (hm_R.trans_le (hbd x hx).1).le,
          ← ENNReal.ofReal_div_of_pos (mul_pos (hm_R.trans_le (hbd x hx).1) hq_pos)]
        have hratio : p y * q x y / (p x * q x y) = p y / p x := by
          field_simp [hq_pos.ne']
        rw [hratio, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
        refine ENNReal.ofReal_le_ofReal ?_
        refine le_min ((div_le_one hM_R).mpr ((hbd x hx).1.trans (hbd x hx).2)) ?_
        exact div_le_div₀ (hm_R.trans_le (hbd y hyK).1).le (hbd y hyK).1
          (hm_R.trans_le (hbd x hx).1) (hbd x hx).2
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hq_le) hacc
    have hvol_le : ENNReal.ofReal (c_q * (m_R / M_R)) * volume (B ∩ closedBall 0 R) ≤
        gaussianRwmhHotKernel V ξ ε x B := by
      refine le_trans ?_ hmh
      calc ENNReal.ofReal (c_q * (m_R / M_R)) * volume (B ∩ closedBall 0 R)
        _ = ∫⁻ _ in B ∩ closedBall 0 R, ENNReal.ofReal (c_q * (m_R / M_R)) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ y in B ∩ closedBall 0 R,
              ENNReal.ofReal (q x y) * mhAcceptProb (fun a ↦ ENNReal.ofReal (p a))
                (fun a b ↦ ENNReal.ofReal (q a b)) x y ∂volume :=
            setLIntegral_mono' (hB.inter measurableSet_closedBall) hpt
    have hpi_le : (relaxedMeasure V ξ ε).restrict (closedBall 0 R) B ≤
        ENNReal.ofReal (M_R / Z_real) * volume (B ∩ closedBall 0 R) := by
      rw [Measure.restrict_apply hB, ← hπ_eq, normalizedDensityMeasure_apply volume _
        (hB.inter measurableSet_closedBall)]
      have hlint_le : ∫⁻ y in B ∩ closedBall 0 R, ENNReal.ofReal (p y) ∂volume ≤
          ENNReal.ofReal M_R * volume (B ∩ closedBall 0 R) := by
        calc ∫⁻ y in B ∩ closedBall 0 R, ENNReal.ofReal (p y) ∂volume
          _ ≤ ∫⁻ _ in B ∩ closedBall 0 R, ENNReal.ofReal M_R ∂volume :=
              setLIntegral_mono' (hB.inter measurableSet_closedBall) fun y hy ↦
                ENNReal.ofReal_le_ofReal (hbd y hy.2).2
          _ = ENNReal.ofReal M_R * volume (B ∩ closedBall 0 R) := by rw [setLIntegral_const]
      calc (∫⁻ x, ENNReal.ofReal (p x) ∂volume)⁻¹ *
            ∫⁻ y in B ∩ closedBall 0 R, ENNReal.ofReal (p y) ∂volume
        _ ≤ (ENNReal.ofReal Z_real)⁻¹ *
              (ENNReal.ofReal M_R * volume (B ∩ closedBall 0 R)) := by
            rw [ENNReal.ofReal_toReal hZ_top]
            exact mul_le_mul' le_rfl hlint_le
        _ = ENNReal.ofReal (M_R / Z_real) * volume (B ∩ closedBall 0 R) := by
            rw [← ENNReal.ofReal_inv_of_pos hZ_real_pos, ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_real_pos.le), inv_mul_eq_div]
    calc ENNReal.ofReal δ_R * (relaxedMeasure V ξ ε).restrict (closedBall 0 R) B
      _ ≤ ENNReal.ofReal δ_R *
            (ENNReal.ofReal (M_R / Z_real) * volume (B ∩ closedBall 0 R)) :=
          mul_le_mul' le_rfl hpi_le
      _ = (ENNReal.ofReal δ_R * ENNReal.ofReal (M_R / Z_real)) *
            volume (B ∩ closedBall 0 R) := by ring
      _ = ENNReal.ofReal (c_q * (m_R / M_R)) * volume (B ∩ closedBall 0 R) := by
          rw [← ENNReal.ofReal_mul hδ_R.le]
          congr 2; dsimp only [δ_R]; field_simp [hM_R.ne', hZ_real_pos.ne']
      _ ≤ gaussianRwmhHotKernel V ξ ε x B := hvol_le
where
  mh_target_lintegral_pos_lt_top_aux
      {p : EuclideanSpace ℝ (Fin n) → ℝ}
      (hp_int : Integrable p volume)
      (hp_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin n))⦄, IsCompact K → K.Nonempty →
        ∃ m > 0, ∃ M > 0, ∀ x ∈ K, m ≤ p x ∧ p x ≤ M) :
      (0 < ∫⁻ x, ENNReal.ofReal (p x) ∂volume) ∧
        (∫⁻ x, ENNReal.ofReal (p x) ∂volume ≠ ⊤) := by
    have hpos_all : ∀ x, 0 < p x := fun x ↦ by
      obtain ⟨m_x, hm_x, _, _, hx⟩ := hp_cpt isCompact_singleton ⟨x, rfl⟩
      exact hm_x.trans_le (hx x rfl).1
    have hZ_top : ∫⁻ x, ENNReal.ofReal (p x) ∂volume ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ fun x ↦ (hpos_all x).le)]
      exact ENNReal.ofReal_ne_top
    have h1_ball : (0 : ℝ≥0∞) < volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      Metric.measure_closedBall_pos volume 0 zero_lt_one
    obtain ⟨m1, hm1, _, _, hbd1⟩ := hp_cpt (isCompact_closedBall 0 1) ⟨0, by simp⟩
    have hZ_pos : 0 < ∫⁻ x, ENNReal.ofReal (p x) ∂volume := by
      refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm1).ne' h1_ball.ne') ?_
      calc ENNReal.ofReal m1 * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        _ = ∫⁻ _ in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal m1 ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (p x) ∂volume :=
            setLIntegral_mono' measurableSet_closedBall fun y hy ↦
              ENNReal.ofReal_le_ofReal (hbd1 y hy).1
        _ ≤ ∫⁻ x, ENNReal.ofReal (p x) ∂volume := setLIntegral_le_lintegral _ _
    exact ⟨hZ_pos, hZ_top⟩

/-- When `1 ≤ n`, the Gaussian RWMH kernel `gaussianRwmhHotKernel V ξ ε` does **not** satisfy
global 1-step Doeblin minorization against `relaxedMeasure V ξ ε` on unbounded `ℝ^n`. -/
theorem not_isDoeblinMinorized_gaussianRwmhHotKernel (hn : 1 ≤ n)
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ δ_h : ℝ, 0 < δ_h ∧
      IsDoeblinMinorized ((gaussianRwmhHotKernel V ξ ε) ^ 1) δ_h (relaxedMeasure V ξ ε) := by
  rintro ⟨δ_h, hδ_h, hmin⟩
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ hε
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 1
  have hB : MeasurableSet B := measurableSet_closedBall
  have hvolB_pos : 0 < volume B := Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hvolB_top : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hπB_pos : 0 < relaxedMeasure V ξ ε B := by
    rw [relaxedMeasure_def, normalizedDensityMeasure_apply volume _ hB]
    have hZ_ne_top : ∫⁻ x, relaxedWeight V ξ ε x ∂volume ≠ ⊤ := by
      have hint := integrable_relaxedDensity_real hV hξ hε
      simp_rw [relaxedWeight_eq_ofReal_exp]
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_ne_top
    have hm1 : ∃ m1 > 0, ∀ y ∈ B, m1 ≤ Real.exp (-V y - ‖ξ y‖ ^ 2 / ε) := by
      have hp_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-V y - ‖ξ y‖ ^ 2 / ε)) :=
        Real.continuous_exp.comp (hV.smooth.continuous.neg.sub ((hξ.norm.pow 2).div_const ε))
      obtain ⟨m1, hm1, _, _, hbd⟩ := exists_pos_bdd_on_isCompact_of_continuous_pos
        hp_cont (fun _ ↦ Real.exp_pos _) (isCompact_closedBall 0 1) ⟨0, by simp⟩
      exact ⟨m1, hm1, fun y hy ↦ (hbd y hy).1⟩
    obtain ⟨m1, hm1, hbd1⟩ := hm1
    have hnum_pos : 0 < ∫⁻ y in B, relaxedWeight V ξ ε y ∂volume := by
      refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm1).ne' hvolB_pos.ne') ?_
      calc ENNReal.ofReal m1 * volume B
        _ = ∫⁻ _ in B, ENNReal.ofReal m1 ∂volume := by rw [setLIntegral_const]
        _ ≤ ∫⁻ y in B, relaxedWeight V ξ ε y ∂volume :=
            setLIntegral_mono' hB fun y hy ↦ by
              rw [relaxedWeight_eq_ofReal_exp]; exact ENNReal.ofReal_le_ofReal (hbd1 y hy)
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hZ_ne_top) hnum_pos.ne'
  let c_lhs : ℝ := (ENNReal.ofReal δ_h * relaxedMeasure V ξ ε B).toReal
  have hc_lhs : 0 < c_lhs := by
    have : (ENNReal.ofReal δ_h * relaxedMeasure V ξ ε B) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne
    exact ENNReal.toReal_pos
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_h).ne' hπB_pos.ne').ne' this
  let vB_real : ℝ := (volume B).toReal
  have hvB_real : 0 < vB_real := ENNReal.toReal_pos hvolB_pos.ne' hvolB_top
  let c_pref : ℝ := (Real.sqrt Real.pi)⁻¹ ^ n
  have hc_pref : 0 < c_pref := pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) _
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 1 < R ∧ c_pref * Real.exp (-(R - 1) ^ 2) * vB_real < c_lhs := by
    have htend : Tendsto (fun R : ℝ ↦ c_pref * Real.exp (-(R - 1) ^ 2) * vB_real) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ -(R - 1) ^ 2) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (two_ne_zero)).comp
          (tendsto_atTop_add_const_right _ (-1) tendsto_id))
      simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul c_pref).mul_const vB_real
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp htend) c_lhs hc_lhs
    refine ⟨max R₀ 2, by linarith [le_max_right R₀ 2], ?_⟩
    have hlt := hR₀ (max R₀ 2) (le_max_left R₀ 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt
  let i₀ : Fin n := ⟨0, hn⟩
  let x : EuclideanSpace ℝ (Fin n) := R • EuclideanSpace.single i₀ 1
  have hnorm_x : ‖x‖ = R := by
    dsimp only [x]
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hx_not_B : x ∉ B := by
    simp [B, Metric.mem_closedBall, dist_zero_right, hnorm_x, hR.1.not_ge]
  have hp_meas : Measurable (fun a : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (-V a - ‖ξ a‖ ^ 2 / ε))) :=
    (Real.measurable_exp.comp (hV.smooth.continuous.measurable.neg.sub
      ((hξ.measurable.norm.pow_const 2).div_const ε))).ennreal_ofReal
  have hq_meas : Measurable (Function.uncurry
      (fun a b : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (gaussianRwmhProposal n a b))) :=
    (measurable_uncurry_gaussianRwmhProposal n).ennreal_ofReal
  have hκ_le : ((gaussianRwmhHotKernel V ξ ε) ^ 1) x B ≤
      ENNReal.ofReal (c_pref * Real.exp (-(R - 1) ^ 2)) * volume B := by
    rw [pow_one]
    dsimp only [gaussianRwmhHotKernel]
    rw [mhKernel_apply volume hp_meas hq_meas (fun _ _ ↦ ENNReal.ofReal_ne_top) x,
      _root_.add_apply, _root_.smul_apply, Measure.dirac_apply' _ hB,
      indicator_of_notMem hx_not_B, smul_zero, add_zero]
    rw [withDensity_apply _ hB,
      setLIntegral_withDensity_eq_setLIntegral_mul volume
        hq_meas.of_uncurry_left
        (measurable_uncurry_mhAcceptProb hp_meas hq_meas).of_uncurry_left hB]
    calc ∫⁻ y in B, ENNReal.ofReal (gaussianRwmhProposal n x y) *
          mhAcceptProb _ _ x y ∂volume
      _ ≤ ∫⁻ y in B, ENNReal.ofReal (gaussianRwmhProposal n x y) * 1 ∂volume := by
          refine setLIntegral_mono' hB fun y _ ↦ mul_le_mul' le_rfl (mhAcceptProb_le_one _ _ _ _)
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal (c_pref * Real.exp (-(R - 1) ^ 2)) ∂volume := by
          refine setLIntegral_mono' hB fun y hy ↦ ?_
          rw [mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [gaussianRwmhProposal, c_pref]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [Metric.mem_closedBall, dist_zero_right] at hy
          have hsub : R - 1 ≤ ‖y - x‖ := by
            have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
              calc ‖x‖ = ‖y - (y - x)‖ := by simp
                _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
            linarith [hnorm_x]
          have hsq : (R - 1) ^ 2 ≤ ‖y - x‖ ^ 2 :=
            pow_le_pow_left₀ (by linarith) hsub 2
          linarith
      _ = ENNReal.ofReal (c_pref * Real.exp (-(R - 1) ^ 2)) * volume B := by
          rw [setLIntegral_const]
  have hle_tot := (hmin.le_apply x hB).trans hκ_le
  have htoReal : c_lhs ≤ c_pref * Real.exp (-(R - 1) ^ 2) * vB_real := by
    have hrhs_ne_top :
        ENNReal.ofReal (c_pref * Real.exp (-(R - 1) ^ 2)) * volume B ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolB_top
    have htr := ENNReal.toReal_mono hrhs_ne_top hle_tot
    simpa [c_lhs, vB_real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
      0 ≤ c_pref * Real.exp (-(R - 1) ^ 2))] using htr
  linarith [hR.2]

end GaussianRWMHWitness

end Papers.arxiv_2604_22055
