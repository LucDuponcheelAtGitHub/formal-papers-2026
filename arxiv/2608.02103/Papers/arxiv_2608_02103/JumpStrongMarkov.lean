module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2608_02103.KernelSemigroup

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Continuous-Time Markov and Strong Markov Property of the Uniformized Jump Process

Proves the continuous-time Markov property (`markov_jumpProcess`, `markov_jumpProcess_inter_eval`)
and continuous-time strong Markov property (`strongMarkov_jumpProcess`,
`strongMarkov_jumpProcess_of_natural`, `strongMarkov_jumpProcess_inter_eval`) for `jumpProcess`
from Theorem 2.1 (`teo:2.1`) of `arXiv:2608.02103v2`, with respect to the natural filtration
`jumpFiltration` and its right-continuous enlargement `(jumpFiltration x).rightCont`.
-/

public section

namespace Papers.arxiv_2608_02103

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

noncomputable section

section ContinuousTimeMarkov

/-- Continuous-time natural filtration of the uniformized jump process `jumpProcess x` on
`[0, 1]` indexed by `t : ℝ≥0`. -/
noncomputable def jumpFiltration (x : I) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ((ℕ → I) × (ℕ → ℝ))) :=
  Filtration.natural (fun (t : ℝ≥0) ω ↦ jumpProcess x ω (t : ℝ)) fun t ↦
    (measurable_jumpProcess_eval x t).stronglyMeasurable

/-- Definitional unfolding of `jumpFiltration`. -/
theorem jumpFiltration_def (x : I) (t : ℝ≥0) :
    jumpFiltration x t =
      Filtration.natural (fun (u : ℝ≥0) ω ↦ jumpProcess x ω (u : ℝ))
        (fun u ↦ (measurable_jumpProcess_eval x u).stronglyMeasurable) t := by rfl

/-- Canonical path map `(ℕ → I) × (ℕ → ℝ) → (ℝ≥0 → I)` agreeing everywhere on the non-explosive
full-measure event with `fun u ↦ jumpProcess z ω u` for every starting point `z : I`. -/
noncomputable def canonicalJumpPath (ω : (ℕ → I) × (ℕ → ℝ)) (u : ℝ≥0) : I :=
  jumpProcess (0 : I) ω (u : ℝ)

/-- Definitional unfolding of `canonicalJumpPath`. -/
theorem canonicalJumpPath_def (ω : (ℕ → I) × (ℕ → ℝ)) (u : ℝ≥0) :
    canonicalJumpPath ω u = jumpProcess (0 : I) ω (u : ℝ) := by rfl

/-- `canonicalJumpPath` is Borel measurable into path space `ℝ≥0 → I`. -/
theorem measurable_canonicalJumpPath : Measurable canonicalJumpPath :=
  measurable_pi_iff.mpr fun u ↦ measurable_jumpProcess_eval (0 : I) (u : ℝ)

/-- Measurability of `jumpProcess x ω (s_rv ω)` at any Borel random time `s_rv : Ω → ℝ≥0`. -/
theorem measurable_jumpProcess_time {s_rv : (ℕ → I) × (ℕ → ℝ) → ℝ≥0} (hs_rv : Measurable s_rv)
    (x : I) : Measurable fun ω ↦ jumpProcess x ω (s_rv ω : ℝ) := by
  classical
  let G : Set ((ℕ → I) × (ℕ → ℝ)) :=
    (⋂ k, {ω | 0 < ω.2 k}) ∩ (⋂ T : ℕ, ⋃ n : ℕ, {ω | (T : ℝ) < jumpTime ω n})
  have hG : MeasurableSet G := (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
    ((measurable_pi_apply k).comp measurable_snd)).inter (MeasurableSet.iInter fun T ↦
    .iUnion fun n ↦ measurableSet_lt measurable_const (measurable_jumpTime n))
  have hGiff : ∀ ω, ω ∈ G ↔ (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n) := by
    simp [G]
  have hs_r : Measurable fun ω ↦ (s_rv ω : ℝ) :=
    (continuous_subtype_val : Continuous fun x : ℝ≥0 ↦ (x : ℝ)).measurable.comp hs_rv
  intro s hs
  have hbad : MeasurableSet (Gᶜ ∩ {ω : (ℕ → I) × (ℕ → ℝ) | x ∈ s}) :=
    hG.compl.inter (by by_cases hx : x ∈ s <;> simp [hx])
  rw [show (fun ω ↦ jumpProcess x ω (s_rv ω : ℝ)) ⁻¹' s = (Gᶜ ∩ {ω | x ∈ s}) ∪ ⋃ n : ℕ,
      (G ∩ ({ω | jumpTime ω n ≤ (s_rv ω : ℝ)} ∩ {ω | (s_rv ω : ℝ) < jumpTime ω (n + 1)}) ∩
        {ω | ω.1 n ∈ s}) by
    ext ω; by_cases hω : ω ∈ G
    · have hg := (hGiff ω).mp hω
      have h0 : (0 : ℝ) ≤ (s_rv ω : ℝ) := (s_rv ω).2
      have hjp : jumpProcess x ω (s_rv ω : ℝ) = ω.1 (jumpCount ω (s_rv ω : ℝ)) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hg h
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq, hω, not_true_eq_false, false_and, true_and, false_or,
        hjp]
      exact ⟨fun h ↦ ⟨jumpCount ω (s_rv ω : ℝ), (jumpCount_eq_iff hg.1 hg.2 h0 _).mp rfl, h⟩,
        fun ⟨n, hn, hns⟩ ↦ by rwa [(jumpCount_eq_iff hg.1 hg.2 h0 n).mpr hn]⟩
    · have hjp : jumpProcess x ω (s_rv ω : ℝ) = x := by
        rw [jumpProcess_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd ((hGiff ω).mpr h) hω
      simp [hjp, hω]]
  exact hbad.union (.iUnion fun n ↦ ((hG.inter ((measurableSet_le (measurable_jumpTime n)
    hs_r).inter (measurableSet_lt hs_r (measurable_jumpTime (n + 1))))).inter
    (hs.preimage ((measurable_pi_apply n).comp measurable_fst))))

section MarkovKernel

variable {w : I × I → ℝ} {M : ℝ}
  (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M) (hw_bdd : ∀ x y, |w (x, y)| ≤ M)
  (hw_meas : Measurable w)

/-- Continuous-time path law Markov kernel `I ↝ (ℝ≥0 → I)` associated with `jumpProcess`. -/
noncomputable def jumpPathKernel : Kernel I (ℝ≥0 → I) :=
  (((uniformizedKernel hw_nonneg hM hw_bdd hw_meas).markovChainKernel).prod
    (Kernel.const I (Measure.infinitePi fun _ : ℕ ↦ expMeasure M))).map canonicalJumpPath

/-- Definitional unfolding of `jumpPathKernel`. -/
theorem jumpPathKernel_def :
    jumpPathKernel hw_nonneg hM hw_bdd hw_meas =
      (((uniformizedKernel hw_nonneg hM hw_bdd hw_meas).markovChainKernel).prod
        (Kernel.const I (Measure.infinitePi fun _ : ℕ ↦ expMeasure M))).map
        canonicalJumpPath := by rfl

/-- `jumpPathKernel` is a Markov kernel. -/
instance isMarkovKernel_jumpPathKernel :
    IsMarkovKernel (jumpPathKernel hw_nonneg hM hw_bdd hw_meas) := by
  have := isProbabilityMeasure_expMeasure hM
  unfold jumpPathKernel
  exact Kernel.IsMarkovKernel.map _ measurable_canonicalJumpPath

/-- For every `z : I`, `jumpPathKernel ... z` equals the pushforward of `jumpLaw ... z` along the
continuous-time sample path `ω ↦ (fun u : ℝ≥0 ↦ jumpProcess z ω u)`. -/
theorem jumpPathKernel_apply (z : I) :
    jumpPathKernel hw_nonneg hM hw_bdd hw_meas z =
      (jumpLaw hw_nonneg hM hw_bdd hw_meas z).map
        (fun ω (u : ℝ≥0) ↦ jumpProcess z ω (u : ℝ)) := by
  classical
  have := isProbabilityMeasure_expMeasure hM
  have hlaw :
      (((uniformizedKernel hw_nonneg hM hw_bdd hw_meas).markovChainKernel).prod
        (Kernel.const I (Measure.infinitePi fun _ : ℕ ↦ expMeasure M))) z =
          jumpLaw hw_nonneg hM hw_bdd hw_meas z := by
    rw [Kernel.prod_apply, Kernel.const_apply, Kernel.markovChainKernel_apply, jumpLaw_def]
  rw [jumpPathKernel_def, Kernel.map_apply _ measurable_canonicalJumpPath, hlaw]
  refine Measure.map_congr ?_
  filter_upwards [jumpLaw_ae_good hw_nonneg hM hw_bdd hw_meas z] with ω hω
  funext u
  have hjp0 : jumpProcess (0 : I) ω (u : ℝ) = ω.1 (jumpCount ω (u : ℝ)) := by
    rw [jumpProcess_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hω h
  have hjpz : jumpProcess z ω (u : ℝ) = ω.1 (jumpCount ω (u : ℝ)) := by
    rw [jumpProcess_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hω h
  exact hjp0.trans hjpz.symm

/-- Time-`u` one-dimensional marginal of `jumpPathKernel ... z` equals
`transitionKernelMeas ... u z`. -/
theorem jumpPathKernel_map_eval (z : I) (u : ℝ≥0) :
    (jumpPathKernel hw_nonneg hM hw_bdd hw_meas z).map (fun η ↦ η u) =
      transitionKernelMeas hw_nonneg hM hw_bdd hw_meas (u : ℝ) z := by
  rw [jumpPathKernel_apply,
    Measure.map_map (measurable_pi_apply u)
      (measurable_pi_iff.mpr fun v ↦ measurable_jumpProcess_eval z v)]
  exact map_jumpProcess_eq_transitionProbMeas hw_nonneg hM hw_bdd hw_meas z u.2

private def natCons (q : ℝ × (ℕ → ℝ)) (k : ℕ) : ℝ := Nat.casesOn k q.1 q.2

private lemma measurable_natCons : Measurable natCons :=
  measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd

private def splitTimesEquiv (n : ℕ) :
    (ℕ → ℝ) ≃ᵐ (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) where
  toFun v := ((fun i : Fin n ↦ v i.1), v n, fun k ↦ v (n + 1 + k))
  invFun p j := if hj : j < n then p.1 ⟨j, hj⟩ else if j = n then p.2.1 else p.2.2 (j - (n + 1))
  left_inv v := by
    ext j
    by_cases hj : j < n
    · simp [hj]
    · by_cases hjn : j = n
      · simp [hjn]
      · simp [hj, hjn, show n + 1 + (j - (n + 1)) = j by omega]
  right_inv p := by
    rcases p with ⟨pref, t, tail⟩
    refine Prod.ext (funext fun i ↦ by simp [i.2]) (Prod.ext (by simp) (funext fun k ↦ ?_))
    have h1 : ¬ n + 1 + k < n := by omega
    have h2 : n + 1 + k ≠ n := by omega
    simp [h1, h2]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
      ((measurable_pi_apply n).prodMk
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (n + 1 + k)))
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
    change Measurable fun p : (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) ↦
      if hj : j < n then p.1 ⟨j, hj⟩ else if j = n then p.2.1 else p.2.2 (j - (n + 1))
    by_cases hj : j < n
    · simp_rw [dite_eq_left hj]
      exact (measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp measurable_fst
    · by_cases hjn : j = n
      · simp_rw [dite_eq_right hj, ite_eq_left hjn]
        exact measurable_fst.comp measurable_snd
      · simp_rw [dite_eq_right hj, ite_eq_right hjn]
        exact (measurable_pi_apply (j - (n + 1))).comp (measurable_snd.comp measurable_snd)

private lemma infinitePi_map_natCons {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map natCons =
      Measure.infinitePi fun _ : ℕ ↦ μ := by
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_
  let S₀ : Set ℝ := if (0 : ℕ) ∈ s then t 0 else Set.univ
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  let S₁ : Set (ℕ → ℝ) := (s' : Set ℕ).pi fun k ↦ t k.succ
  have hS₀ : MeasurableSet S₀ := by by_cases h0 : (0 : ℕ) ∈ s <;> simp [S₀, h0, ht 0]
  have hS₁ : MeasurableSet S₁ := MeasurableSet.pi s'.countable_toSet fun k _ ↦ ht k.succ
  have hpre : natCons ⁻¹' ((s : Set ℕ).pi t) = S₀ ×ˢ S₁ := by
    ext ⟨a, f⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, S₀, S₁, s',
      natCons]
    refine ⟨fun h ↦ ⟨?_, fun k hk ↦ ?_⟩, fun ⟨ha, hf⟩ i hi ↦ ?_⟩
    · by_cases h0 : (0 : ℕ) ∈ s
      · simpa [h0] using h 0 h0
      · simp [h0]
    · exact h k.succ ((Finset.mem_preimage (s := s) (f := Nat.succ)).mp hk)
    · cases i with
      | zero =>
        by_cases h0 : (0 : ℕ) ∈ s
        · simpa [h0] using ha
        · exact absurd hi h0
      | succ k => exact hf k ((Finset.mem_preimage (s := s) (f := Nat.succ)).mpr hi)
  rw [Measure.map_apply measurable_natCons (.pi s.countable_toSet fun i _ ↦ ht i), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ fun k _ ↦ ht k.succ]
  by_cases h0 : (0 : ℕ) ∈ s
  · simp only [S₀, h0, ↓reduceIte]
    have hprod : (∏ k ∈ s', μ (t k.succ)) = ∏ i ∈ s.erase 0, μ (t i) := by
      refine Finset.prod_bij (fun k _ ↦ k.succ)
        (fun k hk ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
          (Finset.mem_preimage (s := s) (f := Nat.succ)).mp hk⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun i hi ↦ ?_) fun _ _ ↦ rfl
      obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact ⟨k, (Finset.mem_preimage (s := s) (f := Nat.succ)).mpr his, rfl⟩
    rw [hprod, Finset.mul_prod_erase s (fun i ↦ μ (t i)) h0]
  · simp only [S₀, h0, ↓reduceIte, measure_univ, one_mul]
    refine Finset.prod_bij (fun k _ ↦ k.succ)
      (fun k hk ↦ (Finset.mem_preimage (s := s) (f := Nat.succ)).mp hk)
      (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun i hi ↦ ?_) fun _ _ ↦ rfl
    have hne : i ≠ 0 := fun h0' ↦ h0 (h0' ▸ hi)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    exact ⟨k, (Finset.mem_preimage (s := s) (f := Nat.succ)).mpr hi, rfl⟩

private lemma infinitePi_map_splitTimes {μ : Measure ℝ} [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (splitTimesEquiv n) =
      (Measure.pi fun _ : Fin n ↦ μ).prod (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  symm
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_
  let S₁ : Set (Fin n → ℝ) := (Set.univ : Set (Fin n)).pi fun i ↦ if i.1 ∈ s then t i.1 else univ
  let S₂ : Set ℝ := if n ∈ s then t n else Set.univ
  let s₃ : Finset ℕ := s.preimage (fun k ↦ n + 1 + k) fun _ _ _ _ hab ↦ Nat.add_left_cancel hab
  let S₃ : Set (ℕ → ℝ) := (s₃ : Set ℕ).pi fun k ↦ t (n + 1 + k)
  have hS₁ : MeasurableSet S₁ := MeasurableSet.pi (Set.to_countable _) fun i _ ↦ by
    by_cases hi : i.1 ∈ s <;> simp [hi, ht i.1]
  have hS₂ : MeasurableSet S₂ := by by_cases hn : n ∈ s <;> simp [S₂, hn, ht n]
  have hS₃ : MeasurableSet S₃ := MeasurableSet.pi s₃.countable_toSet fun k _ ↦ ht (n + 1 + k)
  have hpre : (splitTimesEquiv n).symm ⁻¹' ((s : Set ℕ).pi t) = S₁ ×ˢ (S₂ ×ˢ S₃) := by
    ext ⟨pref, r, tail⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, S₁, S₂, S₃, s₃]
    change (∀ i ∈ s, (if hj : i < n then pref ⟨i, hj⟩ else if i = n then r
        else tail (i - (n + 1))) ∈ t i) ↔
      (∀ i : Fin n, (i ∈ Set.univ → pref i ∈ if i.1 ∈ s then t i.1 else Set.univ)) ∧
      (r ∈ if n ∈ s then t n else Set.univ) ∧
      ∀ k ∈ s.preimage (fun k ↦ n + 1 + k) (fun _ _ _ _ hab ↦ Nat.add_left_cancel hab),
        tail k ∈ t (n + 1 + k)
    refine ⟨fun h ↦ ⟨fun i _ ↦ ?_, ?_, fun k hk ↦ ?_⟩, fun ⟨h1, h2, h3⟩ j hj ↦ ?_⟩
    · by_cases hi : i.1 ∈ s
      · simpa [hi, i.2] using h i.1 hi
      · simp [hi]
    · by_cases hn : n ∈ s
      · simpa [hn] using h n hn
      · simp [hn]
    · have hlt : ¬ n + 1 + k < n := by omega
      have hne : n + 1 + k ≠ n := by omega
      simpa [hlt, hne] using h (n + 1 + k)
        ((Finset.mem_preimage (s := s) (f := fun k ↦ n + 1 + k)).mp hk)
    · by_cases hj_lt : j < n
      · simpa [hj_lt, hj] using h1 ⟨j, hj_lt⟩ (Set.mem_univ _)
      · by_cases hjn : j = n
        · subst hjn; simpa [hj] using h2
        · have hk : n + 1 + (j - (n + 1)) = j := by omega
          have := h3 (j - (n + 1))
            ((Finset.mem_preimage (s := s) (f := fun k ↦ n + 1 + k)).mpr (by rwa [hk]))
          simpa [hj_lt, hjn, hk] using this
  rw [Measure.map_apply (splitTimesEquiv n).symm.measurable (.pi s.countable_toSet fun i _ ↦ ht i),
    hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi,
    Measure.infinitePi_pi _ fun k _ ↦ ht (n + 1 + k)]
  have hfin : (∏ i : Fin n, μ (if i.1 ∈ s then t i.1 else Set.univ)) =
      ∏ j ∈ s.filter (· < n), μ (t j) := by
    have hsplit : (∏ i : Fin n, μ (if i.1 ∈ s then t i.1 else Set.univ)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ∈ s), μ (t i.1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 ∈ s)]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ∈ s),
          μ (if i.1 ∈ s then t i.1 else Set.univ)) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ∈ s), μ (t i.1) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 ∈ s),
          μ (if i.1 ∈ s then t i.1 else Set.univ)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [h1, h2, mul_one]
    rw [hsplit]
    refine Finset.prod_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_) fun _ _ ↦ rfl
    obtain ⟨hjs, hjn⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩, rfl⟩
  have hmid : μ S₂ = ∏ j ∈ s.filter (· = n), μ (t j) := by
    by_cases hn : n ∈ s
    · have hf : s.filter (· = n) = {n} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hn, h⟩⟩
      simp [S₂, hn, hf]
    · have hf : s.filter (· = n) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hj hjn; exact hn (hjn ▸ hj)
      simp [S₂, hn, hf]
  have htail : (∏ k ∈ s₃, μ (t (n + 1 + k))) = ∏ j ∈ s.filter (n < ·), μ (t j) := by
    refine Finset.prod_bij (fun k _ ↦ n + 1 + k)
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_preimage (s := s) (f := fun k ↦ n + 1 + k)).mp hk, by omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ?_) fun _ _ ↦ rfl
    obtain ⟨hjs, hjgt⟩ := Finset.mem_filter.mp hj
    exact ⟨j - (n + 1), (Finset.mem_preimage (s := s) (f := fun k ↦ n + 1 + k)).mpr
      (by simpa [show n + 1 + (j - (n + 1)) = j by omega] using hjs), by omega⟩
  rw [hfin, hmid, htail]
  have hpart1 : (∏ j ∈ s.filter (· < n), μ (t j)) * (∏ j ∈ s.filter (· = n), μ (t j)) =
      ∏ j ∈ s.filter (· ≤ n), μ (t j) := by
    rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ h1.ne h2)]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, h1⟩ | ⟨h, rfl⟩) <;> exact ⟨h, by omega⟩, fun ⟨h, hle⟩ ↦ by
      rcases lt_or_eq_of_le hle with h1 | rfl <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, rfl⟩]⟩
  rw [← mul_assoc, hpart1, ← Finset.prod_union
    (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ (not_lt_of_ge h1) h2)]
  congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ by
    rcases le_or_gt j n with h1 | h2 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩]⟩

private lemma restrict_Ioi_expMeasure_map_sub (hM : 0 < M) {a : ℝ} (ha : 0 ≤ a) :
    ((expMeasure M).restrict (Set.Ioi a)).map (fun y : ℝ ↦ y - a) =
      (expMeasure M (Set.Ioi a)) • expMeasure M := by
  have _ := isProbabilityMeasure_expMeasure hM
  have hmap := TauCeti.Probability.map_sub_cond_expMeasure hM ha
  rw [ProbabilityTheory.cond, Measure.map_smul] at hmap
  · have hpos : expMeasure M (Set.Ioi a) ≠ 0 := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure hM a, ite_eq_left ha]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have htop : expMeasure M (Set.Ioi a) ≠ ⊤ := measure_ne_top _ _
    have := congrArg ((expMeasure M (Set.Ioi a)) • ·) hmap
    simpa [smul_smul, ENNReal.mul_inv_cancel hpos htop] using this
  · exact (measurable_id.sub measurable_const).aemeasurable

private noncomputable def prefixTimeSum (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i

private lemma measurable_prefixTimeSum (n : ℕ) : Measurable (prefixTimeSum n) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

private noncomputable def prefixJumpCount (n : ℕ) (p : Fin n → ℝ) (t : ℝ) : Fin (n + 1) :=
  let m := sInf {m : ℕ | m = n ∨
    (m < n ∧ t < ∑ j ∈ Finset.range (m + 1), if hj : j < n then p ⟨j, hj⟩ else 0)}
  ⟨min m n, Nat.lt_succ_of_le (min_le_right m n)⟩

private lemma measurable_prefixJumpCount (n : ℕ) (t : ℝ) :
    Measurable (fun p : Fin n → ℝ ↦ prefixJumpCount n p t) := by
  classical
  have hm_sum (m : ℕ) : Measurable (fun p : Fin n → ℝ ↦
      ∑ j ∈ Finset.range m, if hj : j < n then p ⟨j, hj⟩ else 0) :=
    Finset.measurable_sum _ fun j _ ↦ by
      by_cases hj : j < n
      · simp_rw [dite_eq_left hj]; exact measurable_pi_apply (⟨j, hj⟩ : Fin n)
      · simp_rw [dite_eq_right hj]; exact measurable_const
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hkn : k.1 = n
  · have heq : (fun p : Fin n → ℝ ↦ prefixJumpCount n p t) ⁻¹' {k} =
        ⋂ i : Fin n, {p | (∑ j ∈ Finset.range (i.1 + 1),
          if hj : j < n then p ⟨j, hj⟩ else 0) ≤ t} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, prefixJumpCount, hkn,
        Set.mem_iInter, Set.mem_ofPred_eq]
      let S : Set ℕ := {m : ℕ | m = n ∨
        (m < n ∧ t < ∑ j ∈ Finset.range (m + 1), if hj : j < n then p ⟨j, hj⟩ else 0)}
      have hnS : n ∈ S := Or.inl rfl
      have hsInf_le : sInf S ≤ n := Nat.sInf_le hnS
      rw [Nat.min_eq_left hsInf_le]
      refine ⟨fun h i ↦ ?_, fun hall ↦ le_antisymm hsInf_le (le_csInf ⟨n, hnS⟩ fun m hm ↦ ?_)⟩
      · by_contra! hlt
        have hmS : i.1 ∈ S := Or.inr ⟨i.2, hlt⟩
        have hle := Nat.sInf_le hmS
        omega
      · rcases hm with rfl | ⟨hm, hlt⟩
        · exact le_rfl
        · exact absurd (hall ⟨m, hm⟩) (not_le.mpr hlt)
    rw [heq]
    exact .iInter fun i ↦ measurableSet_le (hm_sum (i.1 + 1)) measurable_const
  · have hklt : k.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hkn
    have heq : (fun p : Fin n → ℝ ↦ prefixJumpCount n p t) ⁻¹' {k} =
        {p | t < ∑ j ∈ Finset.range (k.1 + 1), if hj : j < n then p ⟨j, hj⟩ else 0} ∩
          ⋂ m : Fin k.1, {p | (∑ j ∈ Finset.range (m.1 + 1),
            if hj : j < n then p ⟨j, hj⟩ else 0) ≤ t} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, prefixJumpCount,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      let S : Set ℕ := {m : ℕ | m = n ∨
        (m < n ∧ t < ∑ j ∈ Finset.range (m + 1), if hj : j < n then p ⟨j, hj⟩ else 0)}
      have hnS : n ∈ S := Or.inl rfl
      have hsInf_le : sInf S ≤ n := Nat.sInf_le hnS
      rw [Nat.min_eq_left hsInf_le]
      refine ⟨fun h ↦ ⟨?_, fun m ↦ ?_⟩, fun ⟨hk, hall⟩ ↦ le_antisymm
          (Nat.sInf_le (Or.inr ⟨hklt, hk⟩)) (le_csInf ⟨n, hnS⟩ fun m hm ↦ ?_)⟩
      · rcases (Nat.sInf_mem (⟨n, hnS⟩ : S.Nonempty)) with h' | ⟨_, hlt⟩
        · exact absurd (h.symm.trans h') hkn
        · rw [h] at hlt; exact hlt
      · by_contra! hlt
        have hle := Nat.sInf_le (s := S) (Or.inr ⟨m.2.trans hklt, hlt⟩)
        omega
      · rcases hm with rfl | ⟨_, hlt⟩
        · exact hklt.le
        · by_contra! hm_lt
          exact absurd (hall ⟨m, hm_lt⟩) (not_le.mpr hlt)
    rw [heq]
    exact (measurableSet_lt measurable_const (hm_sum (k.1 + 1))).inter
      (.iInter fun m ↦ measurableSet_le (hm_sum (m.1 + 1)) measurable_const)

private lemma jumpCount_eq_prefixJumpCount {ω : (ℕ → I) × (ℕ → ℝ)}
    (hpos : ∀ k, 0 < ω.2 k) (hunb : ∀ T : ℕ, ∃ m, (T : ℝ) < jumpTime ω m)
    {n : ℕ} {s : ℝ} (hs : jumpTime ω n ≤ s ∧ s < jumpTime ω (n + 1)) {t : ℝ} (ht0 : 0 ≤ t)
    (hts : t ≤ s) :
    jumpCount ω t = (prefixJumpCount n (fun i : Fin n ↦ ω.2 i.1) t).1 := by
  let S : Set ℕ := {m : ℕ | m = n ∨
    (m < n ∧ t < ∑ j ∈ Finset.range (m + 1), if hj : j < n then ω.2 j else 0)}
  have hnS : n ∈ S := Or.inl rfl
  have hsInf_le : sInf S ≤ n := Nat.sInf_le hnS
  have hprefix_eq : (prefixJumpCount n (fun i : Fin n ↦ ω.2 i.1) t).1 = sInf S := by
    simp only [prefixJumpCount]; exact Nat.min_eq_left hsInf_le
  rw [hprefix_eq]
  have hsum_eq : ∀ m ≤ n,
      (∑ j ∈ Finset.range m, if hj : j < n then ω.2 j else 0) = jumpTime ω m := fun m hm ↦ by
    rw [jumpTime_def]
    exact Finset.sum_congr rfl fun j hj ↦
      dite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)
  have hk_le : jumpCount ω t ≤ n := Nat.sInf_le (hts.trans_lt hs.2)
  rcases Nat.lt_or_eq_of_le hk_le with hklt | hkeq
  · have hmem := (jumpCount_eq_iff hpos hunb ht0 (jumpCount ω t)).mp rfl
    have hj_lt :
        t < ∑ j ∈ Finset.range (jumpCount ω t + 1), if hj : j < n then ω.2 j else 0 := by
      rw [hsum_eq _ (Nat.succ_le_of_lt hklt)]; exact hmem.2
    refine le_antisymm (le_csInf ⟨n, hnS⟩ fun m hm ↦ ?_) (Nat.sInf_le (Or.inr ⟨hklt, hj_lt⟩))
    rcases hm with rfl | ⟨hm, hlt⟩
    · exact hklt.le
    · rw [hsum_eq (m + 1) (Nat.succ_le_of_lt hm)] at hlt
      exact Nat.sInf_le (s := {k | t < jumpTime ω (k + 1)}) hlt
  · rw [hkeq]
    refine le_antisymm (le_csInf ⟨n, hnS⟩ fun m hm ↦ ?_) hsInf_le
    rcases hm with rfl | ⟨hm, hlt⟩
    · exact le_rfl
    · rw [hsum_eq (m + 1) (Nat.succ_le_of_lt hm)] at hlt
      have hle := Nat.sInf_le (s := {k | t < jumpTime ω (k + 1)}) hlt
      change jumpCount ω t ≤ m at hle
      omega

private lemma jumpCount_add_eq_n_add {ω : (ℕ → I) × (ℕ → ℝ)}
    (hpos : ∀ k, 0 < ω.2 k) (hunb : ∀ T : ℕ, ∃ m, (T : ℝ) < jumpTime ω m)
    {n : ℕ} {s : ℝ} (hs : jumpTime ω n ≤ s ∧ s < jumpTime ω (n + 1)) {u : ℝ} (hu : 0 ≤ u) :
    let τ : ℕ → ℝ := natCons (ω.2 n - (s - jumpTime ω n), fun k ↦ ω.2 (n + 1 + k))
    let ω' : (ℕ → I) × (ℕ → ℝ) := ((shift I)^[n] ω.1, τ)
    ((∀ k, 0 < ω'.2 k) ∧ (∀ T : ℕ, ∃ m, (T : ℝ) < jumpTime ω' m)) ∧
      jumpCount ω (s + u) = n + jumpCount ω' u := by
  intro τ ω'
  have hτ0 : 0 < τ 0 := by
    change 0 < ω.2 n - (s - jumpTime ω n)
    linarith [show jumpTime ω (n + 1) = jumpTime ω n + ω.2 n from jumpTime_succ ω n, hs.2]
  have hτ_pos : ∀ k, 0 < ω'.2 k := fun k ↦ by
    cases k with
    | zero => exact hτ0
    | succ k => exact hpos (n + 1 + k)
  have htime : ∀ m : ℕ, jumpTime ω' (m + 1) = jumpTime ω (n + m + 1) - s := fun m ↦ by
    induction m with
    | zero =>
      rw [jumpTime_def, zero_add, Finset.range_one, Finset.sum_singleton, jumpTime_succ]
      simp [ω', τ, natCons]
      ring
    | succ m ih =>
      rw [jumpTime_succ, ih, show n + (m + 1) + 1 = (n + m + 1) + 1 by omega]
      nth_rw 2 [jumpTime_succ]
      change (jumpTime ω (n + m + 1) - s) + τ (m + 1) = jumpTime ω (n + m + 1) + ω.2 (n + m + 1) - s
      dsimp only [τ, natCons]
      rw [show n + 1 + m = n + m + 1 by omega]
      ring
  have hτ_unb : ∀ T : ℕ, ∃ m, (T : ℝ) < jumpTime ω' m := fun T ↦ by
    obtain ⟨T₀, hT₀⟩ := exists_nat_gt (max ((T : ℝ) + s) (jumpTime ω (n + 1)))
    obtain ⟨M₀, hM₀⟩ := hunb T₀
    have hlt_M₀ : jumpTime ω (n + 1) < jumpTime ω M₀ :=
      (le_max_right _ _).trans_lt (hT₀.trans hM₀)
    have hge_M₀ : n + 1 < M₀ := (jumpTime_strictMono hpos).lt_iff_lt.mp hlt_M₀
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show M₀ - n ≠ 0 by omega)
    refine ⟨m + 1, ?_⟩
    rw [htime, show n + m + 1 = M₀ by omega]
    linarith [(le_max_left _ _).trans_lt (hT₀.trans hM₀)]
  refine ⟨⟨hτ_pos, hτ_unb⟩, ?_⟩
  have hs0 : 0 ≤ s :=
    (jumpTime_zero ω ▸ (jumpTime_strictMono hpos).monotone (Nat.zero_le n)).trans hs.1
  have hk_iff := (jumpCount_eq_iff hτ_pos hτ_unb hu (jumpCount ω' u)).mp rfl
  refine (jumpCount_eq_iff hpos hunb (add_nonneg hs0 hu) (n + jumpCount ω' u)).mpr ⟨?_, ?_⟩
  · cases hk : jumpCount ω' u with
    | zero => rw [add_zero]; exact hs.1.trans (le_add_of_nonneg_right hu)
    | succ k' =>
      rw [hk] at hk_iff
      rw [show n + (k' + 1) = n + k' + 1 by omega]
      have := hk_iff.1; rw [htime] at this; linarith
  · have := hk_iff.2; rw [htime] at this; linarith

private lemma jumpLaw_lintegral_split (x : I) (n : ℕ)
    {H : ((Fin (n + 1) → I) × (Fin n → ℝ)) → ((ℕ → I) × (ℝ × (ℕ → ℝ))) → ℝ≥0∞}
    (hH : Measurable fun p : ((Fin (n + 1) → I) × (Fin n → ℝ)) × ((ℕ → I) × (ℝ × (ℕ → ℝ))) ↦
      H p.1 p.2) :
    ∫⁻ ω : (ℕ → I) × (ℕ → ℝ),
        H ((fun i : Fin (n + 1) ↦ ω.1 i.1), (fun i : Fin n ↦ ω.2 i.1))
          ((shift I)^[n] ω.1, ω.2 n, fun k ↦ ω.2 (n + 1 + k)) ∂
        (jumpLaw hw_nonneg hM hw_bdd hw_meas x) =
      ∫⁻ u_x : Fin (n + 1) → I, ∫⁻ p_t : Fin n → ℝ,
        ∫⁻ η_tail : ℕ → I, ∫⁻ r_t : ℝ × (ℕ → ℝ),
          H (u_x, p_t) (η_tail, r_t) ∂
            ((expMeasure M).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure M)) ∂
            ((uniformizedKernel hw_nonneg hM hw_bdd hw_meas).markovChainKernel
              (u_x (Fin.last n))) ∂
          (Measure.pi fun _ : Fin n ↦ expMeasure M) ∂
        ((markovChainLaw (Measure.dirac x)
          (uniformizedKernel hw_nonneg hM hw_bdd hw_meas)).map
            fun η (i : Fin (n + 1)) ↦ η i.1) := by
  let K := uniformizedKernel hw_nonneg hM hw_bdd hw_meas
  let P_x := markovChainLaw (Measure.dirac x) K
  let μ_exp := expMeasure M
  let μ_pi := Measure.infinitePi fun _ : ℕ ↦ μ_exp
  let π_t : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ_exp
  let μ_rt : Measure (ℝ × (ℕ → ℝ)) := μ_exp.prod μ_pi
  have := isProbabilityMeasure_expMeasure hM
  let f : ((ℕ → I) × (ℕ → ℝ)) → ℝ≥0∞ := fun ω ↦
    H ((fun i : Fin (n + 1) ↦ ω.1 i.1), (fun i : Fin n ↦ ω.2 i.1))
      ((shift I)^[n] ω.1, ω.2 n, fun k ↦ ω.2 (n + 1 + k))
  have hm_pre_x : Measurable fun η : ℕ → I ↦ (fun i : Fin (n + 1) ↦ η i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hm_pref_t : Measurable fun v : ℕ → ℝ ↦ (fun i : Fin n ↦ v i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hm_pair_x : Measurable fun η : ℕ → I ↦
      ((fun i : Fin (n + 1) ↦ η i.1), (shift I)^[n] η) :=
    hm_pre_x.prodMk (measurable_shift_iterate n)
  have hm_split : Measurable (splitTimesEquiv n) := (splitTimesEquiv n).measurable
  have hm_all : Measurable f := hH.comp
    (((hm_pre_x.comp measurable_fst).prodMk (hm_pref_t.comp measurable_snd)).prodMk
      (((measurable_shift_iterate n).comp measurable_fst).prodMk
        (((measurable_pi_apply n).comp measurable_snd).prodMk
          ((measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (n + 1 + k)).comp
            measurable_snd))))
  rw [show jumpLaw hw_nonneg hM hw_bdd hw_meas x = P_x.prod μ_pi from rfl,
    lintegral_prod f hm_all.aemeasurable]
  have h1 (η : ℕ → I) :
      (∫⁻ v : ℕ → ℝ, f (η, v) ∂μ_pi) =
        ∫⁻ p_t : Fin n → ℝ, ∫⁻ r_t : ℝ × (ℕ → ℝ),
          H ((fun i ↦ η i.1), p_t) ((shift I)^[n] η, r_t) ∂μ_rt ∂π_t := by
    have hm_inner : Measurable fun q : (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) ↦
        H ((fun i ↦ η i.1), q.1) ((shift I)^[n] η, q.2) :=
      hH.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
    rw [← lintegral_prod (fun q : (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) ↦
          H ((fun i ↦ η i.1), q.1) ((shift I)^[n] η, q.2)) hm_inner.aemeasurable,
      ← infinitePi_map_splitTimes (μ := μ_exp) n, lintegral_map hm_inner hm_split]
    rfl
  simp_rw [h1]
  have hm_outer : Measurable fun p : (ℕ → I) × (Fin n → ℝ) ↦
      ∫⁻ r_t : ℝ × (ℕ → ℝ), H ((fun i ↦ p.1 i.1), p.2) ((shift I)^[n] p.1, r_t) ∂μ_rt :=
    Measurable.lintegral_prod_right' (ν := μ_rt)
      (hH.comp (((hm_pre_x.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk
        (((measurable_shift_iterate n).comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)))
  rw [lintegral_lintegral_swap hm_outer.aemeasurable]
  have hm_swap : Measurable fun q : (Fin n → ℝ) × (Fin (n + 1) → I) ↦
      ∫⁻ η_tail : ℕ → I, ∫⁻ r_t : ℝ × (ℕ → ℝ), H (q.2, q.1) (η_tail, r_t) ∂μ_rt ∂
        (K.markovChainKernel (q.2 (Fin.last n))) := by
    let K_comap : Kernel ((Fin n → ℝ) × (Fin (n + 1) → I)) (ℕ → I) :=
      K.markovChainKernel.comap (fun q ↦ q.2 (Fin.last n))
        ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
    have hkc : (fun q : (Fin n → ℝ) × (Fin (n + 1) → I) ↦
        ∫⁻ η_tail : ℕ → I, ∫⁻ r_t : ℝ × (ℕ → ℝ), H (q.2, q.1) (η_tail, r_t) ∂μ_rt ∂
          (K.markovChainKernel (q.2 (Fin.last n)))) =
        fun q ↦ ∫⁻ η_tail : ℕ → I,
          ∫⁻ r_t : ℝ × (ℕ → ℝ), H (q.2, q.1) (η_tail, r_t) ∂μ_rt ∂(K_comap q) := rfl
    rw [hkc]
    exact Measurable.lintegral_kernel_prod_right' (κ := K_comap)
      (Measurable.lintegral_prod_right' (ν := μ_rt)
        (hH.comp (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  have hmid :
      (∫⁻ p_t : Fin n → ℝ, ∫⁻ η : ℕ → I,
          ∫⁻ r_t : ℝ × (ℕ → ℝ), H ((fun i ↦ η i.1), p_t) ((shift I)^[n] η, r_t) ∂μ_rt ∂P_x
          ∂π_t) =
        ∫⁻ p_t : Fin n → ℝ, ∫⁻ u_x : Fin (n + 1) → I,
          ∫⁻ η_tail : ℕ → I, ∫⁻ r_t : ℝ × (ℕ → ℝ), H (u_x, p_t) (η_tail, r_t) ∂μ_rt ∂
            (K.markovChainKernel (u_x (Fin.last n))) ∂
            (P_x.map fun η (i : Fin (n + 1)) ↦ η i.1) ∂π_t := by
    refine lintegral_congr fun p_t ↦ ?_
    have hm_px : Measurable fun p_x : (Fin (n + 1) → I) × (ℕ → I) ↦
        ∫⁻ r_t : ℝ × (ℕ → ℝ), H (p_x.1, p_t) (p_x.2, r_t) ∂μ_rt :=
      Measurable.lintegral_prod_right' (ν := μ_rt)
        (hH.comp (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    rw [← lintegral_map hm_px hm_pair_x,
      Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd (Measure.dirac x) K n,
      Measure.lintegral_compProd hm_px]
    refine lintegral_congr fun u_x ↦ ?_
    simp only [Kernel.comap_apply, Fin.last]
  rw [hmid, lintegral_lintegral_swap hm_swap.aemeasurable]

/-- **Continuous-time Markov property (`teo:2.1`)**: for every `s : ℝ≥0` and every event `A` in
the natural filtration `jumpFiltration x s`, the conditional law of the post-`s` path
`u ↦ jumpProcess x ω (s + u)` restricted to `A` is the `jumpPathKernel` Markov kernel integrated
against the time-`s` state distribution on `A`. -/
theorem markov_jumpProcess (x : I) (s : ℝ≥0) {A : Set ((ℕ → I) × (ℕ → ℝ))}
    (hA : MeasurableSet[jumpFiltration x s] A) :
    ((jumpLaw hw_nonneg hM hw_bdd hw_meas x).restrict A).map
        (fun ω (u : ℝ≥0) ↦ jumpProcess x ω ((s + u : ℝ≥0) : ℝ)) =
      (((jumpLaw hw_nonneg hM hw_bdd hw_meas x).restrict A).map
        (fun ω ↦ jumpProcess x ω (s : ℝ))).bind
        (jumpPathKernel hw_nonneg hM hw_bdd hw_meas) := by
  classical
  let P := jumpLaw hw_nonneg hM hw_bdd hw_meas x
  let K := uniformizedKernel hw_nonneg hM hw_bdd hw_meas
  let μ_exp := expMeasure M
  let μ_pi := Measure.infinitePi fun _ : ℕ ↦ μ_exp
  let κ := jumpPathKernel hw_nonneg hM hw_bdd hw_meas
  have := isProbabilityMeasure_expMeasure hM
  let G : Set ((ℕ → I) × (ℕ → ℝ)) :=
    (⋂ k, {ω | 0 < ω.2 k}) ∩ (⋂ T : ℕ, ⋃ n : ℕ, {ω | (T : ℝ) < jumpTime ω n})
  have hG_meas : MeasurableSet G := (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
    ((measurable_pi_apply k).comp measurable_snd)).inter (MeasurableSet.iInter fun T ↦
    .iUnion fun n ↦ measurableSet_lt measurable_const (measurable_jumpTime n))
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [jumpLaw_ae_good hw_nonneg hM hw_bdd hw_meas x] with ω hω
    simpa [G] using hω
  rw [jumpFiltration_def, Filtration.natural_eq_comap] at hA
  obtain ⟨S, hS, rfl⟩ := hA
  let A_set : Set ((ℕ → I) × (ℕ → ℝ)) :=
    (fun ω (j : Set.Iic s) ↦ jumpProcess x ω (j.1 : ℝ)) ⁻¹' S
  have hA_meas : MeasurableSet A_set :=
    hS.preimage (measurable_pi_iff.mpr fun j ↦ measurable_jumpProcess_eval x (j.1 : ℝ))
  let E : ℕ → Set ((ℕ → I) × (ℕ → ℝ)) := fun n ↦
    G ∩ ({ω | jumpTime ω n ≤ (s : ℝ)} ∩ {ω | (s : ℝ) < jumpTime ω (n + 1)})
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    hG_meas.inter ((measurableSet_le (measurable_jumpTime n) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_jumpTime (n + 1))))
  have hE_disj : Pairwise fun m n ↦ Disjoint (E m) (E n) := fun m n hmn ↦
    Set.disjoint_left.mpr fun ω hm hn ↦ by
      have hmg : (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ k, (T : ℝ) < jumpTime ω k) := by
        simpa [G] using hm.1
      exact hmn (((jumpCount_eq_iff hmg.1 hmg.2 s.2 m).mpr hm.2).symm.trans
        ((jumpCount_eq_iff hmg.1 hmg.2 s.2 n).mpr hn.2))
  have hfut_meas : Measurable (fun ω (u : ℝ≥0) ↦ jumpProcess x ω ((s + u : ℝ≥0) : ℝ)) :=
    measurable_pi_iff.mpr fun u ↦ measurable_jumpProcess_eval x ((s + u : ℝ≥0) : ℝ)
  have hs_meas : Measurable (fun ω ↦ jumpProcess x ω (s : ℝ)) :=
    measurable_jumpProcess_eval x (s : ℝ)
  have hE_union : G = ⋃ n : ℕ, E n := by
    ext ω
    simp only [Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
    have hg : (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ k, (T : ℝ) < jumpTime ω k) := by
      simpa [G] using h
    exact ⟨jumpCount ω (s : ℝ), h, (jumpCount_eq_iff hg.1 hg.2 s.2 _).mp rfl⟩
  have htsum_G (f : ((ℕ → I) × (ℕ → ℝ)) → ℝ≥0∞) (_hf : Measurable f) :
      (∫⁻ ω, f ω ∂P) = ∑' n : ℕ, ∫⁻ ω, (E n).indicator f ω ∂P := by
    have hae : G.indicator f =ᵐ[P] f := by
      filter_upwards [hG_ae] with ω hω
      exact Set.indicator_of_mem hω f
    rw [← lintegral_congr_ae hae, lintegral_indicator hG_meas, hE_union,
      Measure.restrict_iUnion hE_disj hE_meas, lintegral_sum_measure]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_indicator (hE_meas n)]
  ext C hC
  have hfut_ind : Measurable fun ω : (ℕ → I) × (ℕ → ℝ) ↦
      A_set.indicator (fun ω ↦ C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞)
        (fun u ↦ jumpProcess x ω ((s + u : ℝ≥0) : ℝ))) ω :=
    (measurable_one.indicator hC |>.comp hfut_meas).indicator hA_meas
  have hrhs_ind : Measurable fun ω : (ℕ → I) × (ℕ → ℝ) ↦
      A_set.indicator (fun ω ↦ κ (jumpProcess x ω (s : ℝ)) C) ω :=
    ((κ.measurable_coe hC).comp hs_meas).indicator hA_meas
  rw [Measure.map_apply hfut_meas hC, Measure.restrict_apply (hC.preimage hfut_meas),
    ← lintegral_indicator_one ((hC.preimage hfut_meas).inter hA_meas),
    Measure.bind_apply hC κ.measurable.aemeasurable,
    lintegral_map (κ.measurable_coe hC) hs_meas,
    ← lintegral_indicator hA_meas]
  have hset_ind :
      ((fun ω (u : ℝ≥0) ↦ jumpProcess x ω ((s + u : ℝ≥0) : ℝ)) ⁻¹' C ∩ A_set).indicator
          (1 : ((ℕ → I) × (ℕ → ℝ)) → ℝ≥0∞) =
        A_set.indicator (fun ω ↦ C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞)
          (fun u ↦ jumpProcess x ω ((s + u : ℝ≥0) : ℝ))) := by
    ext ω
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Pi.one_apply]
    split_ifs <;> first | rfl | exact False.elim (by tauto)
  change (∫⁻ ω, ((fun ω (u : ℝ≥0) ↦ jumpProcess x ω ((s + u : ℝ≥0) : ℝ)) ⁻¹' C ∩ A_set).indicator
      (1 : ((ℕ → I) × (ℕ → ℝ)) → ℝ≥0∞) ω ∂P) = _
  rw [hset_ind, htsum_G _ hfut_ind, htsum_G _ hrhs_ind]
  refine tsum_congr fun n ↦ ?_
  let B : Set ((Fin (n + 1) → I) × (Fin n → ℝ)) :=
    {q | (fun j : Set.Iic s ↦ q.1 (prefixJumpCount n q.2 (j.1 : ℝ))) ∈ S}
  have hB_meas : MeasurableSet B := by
    refine hS.preimage (measurable_pi_iff.mpr fun j ↦ ?_)
    intro U hU
    change MeasurableSet {q : (Fin (n + 1) → I) × (Fin n → ℝ) |
      q.1 (prefixJumpCount n q.2 (j.1 : ℝ)) ∈ U}
    rw [show {q : (Fin (n + 1) → I) × (Fin n → ℝ) |
        q.1 (prefixJumpCount n q.2 (j.1 : ℝ)) ∈ U} =
        ⋃ k : Fin (n + 1), {q | q.1 k ∈ U} ∩ {q | prefixJumpCount n q.2 (j.1 : ℝ) = k} by
      ext q; simp]
    refine .iUnion fun k ↦ (hU.preimage ((measurable_pi_apply k).comp measurable_fst)).inter
      (measurableSet_eq_fun ((measurable_prefixJumpCount n (j.1 : ℝ)).comp measurable_snd)
        measurable_const)
  let H_L : ((Fin (n + 1) → I) × (Fin n → ℝ)) → ((ℕ → I) × (ℝ × (ℕ → ℝ))) → ℝ≥0∞ :=
    fun q r ↦ if q ∈ B ∧ prefixTimeSum n q.2 ≤ (s : ℝ) ∧ (s : ℝ) - prefixTimeSum n q.2 < r.2.1
      then C.indicator 1
        (canonicalJumpPath (r.1, natCons (r.2.1 - ((s : ℝ) - prefixTimeSum n q.2), r.2.2)))
      else 0
  let H_R : ((Fin (n + 1) → I) × (Fin n → ℝ)) → ((ℕ → I) × (ℝ × (ℕ → ℝ))) → ℝ≥0∞ :=
    fun q r ↦ if q ∈ B ∧ prefixTimeSum n q.2 ≤ (s : ℝ) ∧ (s : ℝ) - prefixTimeSum n q.2 < r.2.1
      then κ (q.1 (Fin.last n)) C else 0
  have hHL_meas : Measurable
      fun p : ((Fin (n + 1) → I) × (Fin n → ℝ)) × ((ℕ → I) × (ℝ × (ℕ → ℝ))) ↦ H_L p.1 p.2 := by
    have hm_cond : MeasurableSet
        {p : ((Fin (n + 1) → I) × (Fin n → ℝ)) × ((ℕ → I) × (ℝ × (ℕ → ℝ))) |
          p.1 ∈ B ∧ prefixTimeSum n p.1.2 ≤ (s : ℝ) ∧
            (s : ℝ) - prefixTimeSum n p.1.2 < p.2.2.1} :=
      (hB_meas.preimage measurable_fst).inter
        ((measurableSet_le ((measurable_prefixTimeSum n).comp (measurable_snd.comp measurable_fst))
          measurable_const).inter (measurableSet_lt (measurable_const.sub
          ((measurable_prefixTimeSum n).comp (measurable_snd.comp measurable_fst)))
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    have hm_path : Measurable
        fun p : ((Fin (n + 1) → I) × (Fin n → ℝ)) × ((ℕ → I) × (ℝ × (ℕ → ℝ))) ↦
          canonicalJumpPath (p.2.1, natCons (p.2.2.1 - ((s : ℝ) - prefixTimeSum n p.1.2),
            p.2.2.2)) :=
      measurable_canonicalJumpPath.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_natCons.comp (((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub
          (measurable_const.sub ((measurable_prefixTimeSum n).comp
            (measurable_snd.comp measurable_fst)))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    exact Measurable.ite hm_cond ((measurable_one.indicator hC).comp hm_path) measurable_const
  have hHR_meas : Measurable
      fun p : ((Fin (n + 1) → I) × (Fin n → ℝ)) × ((ℕ → I) × (ℝ × (ℕ → ℝ))) ↦ H_R p.1 p.2 := by
    have hm_cond : MeasurableSet
        {p : ((Fin (n + 1) → I) × (Fin n → ℝ)) × ((ℕ → I) × (ℝ × (ℕ → ℝ))) |
          p.1 ∈ B ∧ prefixTimeSum n p.1.2 ≤ (s : ℝ) ∧
            (s : ℝ) - prefixTimeSum n p.1.2 < p.2.2.1} :=
      (hB_meas.preimage measurable_fst).inter
        ((measurableSet_le ((measurable_prefixTimeSum n).comp (measurable_snd.comp measurable_fst))
          measurable_const).inter (measurableSet_lt (measurable_const.sub
          ((measurable_prefixTimeSum n).comp (measurable_snd.comp measurable_fst)))
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    exact Measurable.ite hm_cond
      ((κ.measurable_coe hC).comp
        ((measurable_pi_apply (Fin.last n)).comp (measurable_fst.comp measurable_fst)))
      measurable_const
  have hsplit_cond (ω : (ℕ → I) × (ℕ → ℝ)) (hg : ω ∈ G) :
      (ω ∈ A_set ∩ E n) ↔
        ((fun i : Fin (n + 1) ↦ ω.1 i.1), (fun i : Fin n ↦ ω.2 i.1)) ∈ B ∧
          prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) ≤ (s : ℝ) ∧
          (s : ℝ) - prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) < ω.2 n := by
    have hg' : (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ k, (T : ℝ) < jumpTime ω k) := by simpa [G] using hg
    have htime_n : jumpTime ω n = prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) := by
      rw [jumpTime_def, prefixTimeSum, Fin.sum_univ_eq_sum_range]
    have htime_succ : jumpTime ω (n + 1) = prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) + ω.2 n := by
      rw [jumpTime_succ, htime_n]
    have hE_iff : ω ∈ E n ↔ prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) ≤ (s : ℝ) ∧
        (s : ℝ) - prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) < ω.2 n := by
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, hg, true_and, htime_n, htime_succ]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    refine ⟨fun ⟨hA, hEn⟩ ↦ ?_, fun ⟨hB, hle, hlt⟩ ↦ ?_⟩
    · have hEn' := hE_iff.mp hEn
      refine ⟨?_, hEn'⟩
      have hEn_orig : jumpTime ω n ≤ (s : ℝ) ∧ (s : ℝ) < jumpTime ω (n + 1) := by
        simpa [E, hg] using hEn
      have hfn : (fun j : Set.Iic s ↦ jumpProcess x ω (j.1 : ℝ)) =
          fun j : Set.Iic s ↦
            ω.1 (prefixJumpCount n (fun i : Fin n ↦ ω.2 i.1) (j.1 : ℝ)).1 := by
        funext j
        have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := j.1.2
        have hjs : (j.1 : ℝ) ≤ (s : ℝ) := j.2
        have hjp : jumpProcess x ω (j.1 : ℝ) = ω.1 (jumpCount ω (j.1 : ℝ)) := by
          rw [jumpProcess_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hg' h
        rw [hjp]
        exact congrArg ω.1 (jumpCount_eq_prefixJumpCount hg'.1 hg'.2 hEn_orig hj0 hjs)
      simpa [A_set, B, hfn] using hA
    · have hEn := hE_iff.mpr ⟨hle, hlt⟩
      have hEn_orig : jumpTime ω n ≤ (s : ℝ) ∧ (s : ℝ) < jumpTime ω (n + 1) := by
        simpa [E, hg] using hEn
      refine ⟨?_, hEn⟩
      have hfn : (fun j : Set.Iic s ↦ jumpProcess x ω (j.1 : ℝ)) =
          fun j : Set.Iic s ↦
            ω.1 (prefixJumpCount n (fun i : Fin n ↦ ω.2 i.1) (j.1 : ℝ)).1 := by
        funext j
        have hjp : jumpProcess x ω (j.1 : ℝ) = ω.1 (jumpCount ω (j.1 : ℝ)) := by
          rw [jumpProcess_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hg' h
        rw [hjp]
        exact congrArg ω.1 (jumpCount_eq_prefixJumpCount hg'.1 hg'.2 hEn_orig j.1.2 j.2)
      simpa [A_set, B, hfn] using hB
  have hae_L :
      (E n).indicator (A_set.indicator (fun ω ↦ C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞)
        (fun u ↦ jumpProcess x ω ((s + u : ℝ≥0) : ℝ)))) =ᵐ[P]
        fun ω ↦ H_L ((fun i : Fin (n + 1) ↦ ω.1 i.1), (fun i : Fin n ↦ ω.2 i.1))
          ((shift I)^[n] ω.1, ω.2 n, fun k ↦ ω.2 (n + 1 + k)) := by
    filter_upwards [hG_ae] with ω hg
    by_cases hEn : ω ∈ E n
    · have hg' : (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ k, (T : ℝ) < jumpTime ω k) := by
        simpa [G] using hg
      have hEn_orig : jumpTime ω n ≤ (s : ℝ) ∧ (s : ℝ) < jumpTime ω (n + 1) := by
        simpa [E, hg] using hEn
      by_cases hAω : ω ∈ A_set
      · have hcond := (hsplit_cond ω hg).mp ⟨hAω, hEn⟩
        have htime_n : jumpTime ω n = prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) := by
          rw [jumpTime_def, prefixTimeSum, Fin.sum_univ_eq_sum_range]
        have hfut_eq : (fun u : ℝ≥0 ↦ jumpProcess x ω ((s + u : ℝ≥0) : ℝ)) =
            canonicalJumpPath ((shift I)^[n] ω.1, natCons
              (ω.2 n - ((s : ℝ) - prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1)),
                fun k ↦ ω.2 (n + 1 + k))) := by
          funext u
          obtain ⟨hg_shift, hc⟩ := jumpCount_add_eq_n_add hg'.1 hg'.2 hEn_orig u.2
          have hjp1 : jumpProcess x ω ((s + u : ℝ≥0) : ℝ) =
              ω.1 (jumpCount ω ((s : ℝ) + (u : ℝ))) := by
            rw [jumpProcess_def, ite_eq_left_iff.mpr fun h ↦ absurd hg' h, NNReal.coe_add]
          have hjp2 : canonicalJumpPath ((shift I)^[n] ω.1, natCons
              (ω.2 n - ((s : ℝ) - prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1)),
                fun k ↦ ω.2 (n + 1 + k))) u =
              ((shift I)^[n] ω.1) (jumpCount ((shift I)^[n] ω.1, natCons
                (ω.2 n - ((s : ℝ) - jumpTime ω n), fun k ↦ ω.2 (n + 1 + k))) (u : ℝ)) := by
            simp only [canonicalJumpPath, jumpProcess_def, htime_n]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (htime_n ▸ hg_shift) h
          rw [hjp1, hjp2, shift_iterate_apply]
          exact congrArg ω.1 (hc.trans (Nat.add_comm n _))
        rw [Set.indicator_of_mem hEn, Set.indicator_of_mem hAω]
        dsimp only [H_L]
        rw [ite_eq_left hcond, hfut_eq]
      · have hnot : ¬(((fun i : Fin (n + 1) ↦ ω.1 i.1), (fun i : Fin n ↦ ω.2 i.1)) ∈ B ∧
            prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) ≤ (s : ℝ) ∧
            (s : ℝ) - prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) < ω.2 n) :=
          fun hc ↦ hAω ((hsplit_cond ω hg).mpr hc).1
        rw [Set.indicator_of_mem hEn, Set.indicator_of_notMem hAω]
        dsimp only [H_L]
        exact (ite_eq_right hnot).symm
    · have hnot : ¬(((fun i : Fin (n + 1) ↦ ω.1 i.1), (fun i : Fin n ↦ ω.2 i.1)) ∈ B ∧
          prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) ≤ (s : ℝ) ∧
          (s : ℝ) - prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) < ω.2 n) :=
        fun hc ↦ hEn ((hsplit_cond ω hg).mpr hc).2
      rw [Set.indicator_of_notMem hEn]
      dsimp only [H_L]
      exact (ite_eq_right hnot).symm
  have hae_R :
      (E n).indicator (A_set.indicator (fun ω ↦ κ (jumpProcess x ω (s : ℝ)) C)) =ᵐ[P]
        fun ω ↦ H_R ((fun i : Fin (n + 1) ↦ ω.1 i.1), (fun i : Fin n ↦ ω.2 i.1))
          ((shift I)^[n] ω.1, ω.2 n, fun k ↦ ω.2 (n + 1 + k)) := by
    filter_upwards [hG_ae] with ω hg
    by_cases hEn : ω ∈ E n
    · have hg' : (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ k, (T : ℝ) < jumpTime ω k) := by
        simpa [G] using hg
      have hEn_orig : jumpTime ω n ≤ (s : ℝ) ∧ (s : ℝ) < jumpTime ω (n + 1) := by
        simpa [E, hg] using hEn
      by_cases hAω : ω ∈ A_set
      · have hcond := (hsplit_cond ω hg).mp ⟨hAω, hEn⟩
        have hjp : jumpProcess x ω (s : ℝ) = ω.1 n := by
          rw [jumpProcess_def, ite_eq_left_iff.mpr fun h ↦ absurd hg' h]
          exact congrArg ω.1 ((jumpCount_eq_iff hg'.1 hg'.2 s.2 n).mpr hEn_orig)
        rw [Set.indicator_of_mem hEn, Set.indicator_of_mem hAω]
        dsimp only [H_R]
        rw [ite_eq_left hcond, hjp, Fin.val_last]
      · have hnot : ¬(((fun i : Fin (n + 1) ↦ ω.1 i.1), (fun i : Fin n ↦ ω.2 i.1)) ∈ B ∧
            prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) ≤ (s : ℝ) ∧
            (s : ℝ) - prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) < ω.2 n) :=
          fun hc ↦ hAω ((hsplit_cond ω hg).mpr hc).1
        rw [Set.indicator_of_mem hEn, Set.indicator_of_notMem hAω]
        dsimp only [H_R]
        exact (ite_eq_right hnot).symm
    · have hnot : ¬(((fun i : Fin (n + 1) ↦ ω.1 i.1), (fun i : Fin n ↦ ω.2 i.1)) ∈ B ∧
          prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) ≤ (s : ℝ) ∧
          (s : ℝ) - prefixTimeSum n (fun i : Fin n ↦ ω.2 i.1) < ω.2 n) :=
        fun hc ↦ hEn ((hsplit_cond ω hg).mpr hc).2
      rw [Set.indicator_of_notMem hEn]
      dsimp only [H_R]
      exact (ite_eq_right hnot).symm
  rw [lintegral_congr_ae hae_L, lintegral_congr_ae hae_R,
    jumpLaw_lintegral_split hw_nonneg hM hw_bdd hw_meas x n hHL_meas,
    jumpLaw_lintegral_split hw_nonneg hM hw_bdd hw_meas x n hHR_meas]
  refine lintegral_congr fun u_x ↦ lintegral_congr fun p_t ↦ ?_
  by_cases hcond : (u_x, p_t) ∈ B ∧ prefixTimeSum n p_t ≤ (s : ℝ)
  · rcases hcond with ⟨hB, hle⟩
    set a : ℝ := (s : ℝ) - prefixTimeSum n p_t
    have ha : 0 ≤ a := sub_nonneg.mpr hle
    have hL_inner :
        (∫⁻ η_tail : ℕ → I, ∫⁻ r_t : ℝ × (ℕ → ℝ),
            H_L (u_x, p_t) (η_tail, r_t) ∂(μ_exp.prod μ_pi) ∂
            (K.markovChainKernel (u_x (Fin.last n)))) =
          μ_exp (Set.Ioi a) * κ (u_x (Fin.last n)) C := by
      have hterm (η_tail : ℕ → I) :
          (∫⁻ r_t : ℝ × (ℕ → ℝ), H_L (u_x, p_t) (η_tail, r_t) ∂(μ_exp.prod μ_pi)) =
            μ_exp (Set.Ioi a) *
              ∫⁻ v : ℕ → ℝ, C.indicator 1 (canonicalJumpPath (η_tail, v)) ∂μ_pi := by
        let g : ℝ → ℝ≥0∞ := fun τ₀ ↦
          ∫⁻ t_tail : ℕ → ℝ,
            C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞) (canonicalJumpPath (η_tail, natCons (τ₀, t_tail)))
              ∂μ_pi
        have hm_f : Measurable fun r_t : ℝ × (ℕ → ℝ) ↦
            C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞)
              (canonicalJumpPath (η_tail, natCons (r_t.1, r_t.2))) :=
          (measurable_one.indicator hC).comp
            (measurable_canonicalJumpPath.comp (measurable_const.prodMk measurable_natCons))
        have hm_shift : Measurable fun r_t : ℝ × (ℕ → ℝ) ↦ H_L (u_x, p_t) (η_tail, r_t) :=
          hHL_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hm_g : Measurable g := hm_f.lintegral_prod_right
        rw [lintegral_prod _ hm_shift.aemeasurable]
        have hstep1 (t_n : ℝ) :
            (∫⁻ t_tail : ℕ → ℝ, H_L (u_x, p_t) (η_tail, t_n, t_tail) ∂μ_pi) =
              (Set.Ioi a).indicator (fun y : ℝ ↦ g (y - a)) t_n := by
          by_cases ht : a < t_n
          · simp [H_L, hB, hle, ht, a, g, Set.indicator_of_mem]
          · simp [H_L, hB, hle, ht, a, Set.indicator_of_notMem]
        simp_rw [hstep1]
        have hmap_g : (∫⁻ y : ℝ in Set.Ioi a, g (y - a) ∂μ_exp) =
            ∫⁻ z : ℝ, g z ∂((μ_exp.restrict (Set.Ioi a)).map (fun y : ℝ ↦ y - a)) :=
          (lintegral_map hm_g (measurable_id.sub measurable_const :
            Measurable fun y : ℝ ↦ y - a)).symm
        rw [lintegral_indicator measurableSet_Ioi, hmap_g,
          restrict_Ioi_expMeasure_map_sub hM ha, lintegral_smul_measure, smul_eq_mul]
        congr 1
        have hpi : μ_pi = (μ_exp.prod μ_pi).map natCons :=
          (infinitePi_map_natCons (μ := μ_exp)).symm
        calc (∫⁻ τ₀ : ℝ, g τ₀ ∂μ_exp)
            = ∫⁻ r_t : ℝ × (ℕ → ℝ),
                C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞)
                  (canonicalJumpPath (η_tail, natCons (r_t.1, r_t.2))) ∂(μ_exp.prod μ_pi) :=
              (lintegral_prod _ hm_f.aemeasurable).symm
          _ = ∫⁻ v : ℕ → ℝ, C.indicator 1 (canonicalJumpPath (η_tail, v)) ∂μ_pi := by
              conv_rhs => rw [hpi]
              exact (lintegral_map ((measurable_one.indicator hC).comp
                (measurable_canonicalJumpPath.comp (measurable_const.prodMk measurable_id)))
                measurable_natCons).symm
      simp_rw [hterm]
      have hmf : Measurable fun q : (ℕ → I) × (ℕ → ℝ) ↦
          C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞) (canonicalJumpPath q) :=
        (measurable_one.indicator hC).comp measurable_canonicalJumpPath
      rw [lintegral_const_mul _ hmf.lintegral_prod_right']
      congr 1
      have hmp : Measurable fun q : (ℕ → I) × (ℕ → ℝ) ↦
          C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞) (canonicalJumpPath q) := hmf
      rw [← lintegral_prod _ hmp.aemeasurable, show ((K.markovChainKernel (u_x (Fin.last n))).prod
          μ_pi) = ((K.markovChainKernel.prod (Kernel.const I μ_pi)) (u_x (Fin.last n))) by
        simp [Kernel.prod_apply, Kernel.const_apply],
        ← lintegral_map (measurable_one.indicator hC) measurable_canonicalJumpPath,
        ← Kernel.map_apply _ measurable_canonicalJumpPath, lintegral_indicator_one hC]
      rfl
    have hR_inner :
        (∫⁻ η_tail : ℕ → I, ∫⁻ r_t : ℝ × (ℕ → ℝ),
            H_R (u_x, p_t) (η_tail, r_t) ∂(μ_exp.prod μ_pi) ∂
            (K.markovChainKernel (u_x (Fin.last n)))) =
          μ_exp (Set.Ioi a) * κ (u_x (Fin.last n)) C := by
      have hfn (η_tail : ℕ → I) (r_t : ℝ × (ℕ → ℝ)) :
          H_R (u_x, p_t) (η_tail, r_t) =
            (Set.Ioi a).indicator (fun _ ↦ κ (u_x (Fin.last n)) C) r_t.1 := by
        by_cases ht : a < r_t.1
        · simp [H_R, hB, hle, ht, a, Set.indicator_of_mem]
        · simp [H_R, hB, hle, ht, a, Set.indicator_of_notMem]
      have hR_term (η_tail : ℕ → I) :
          (∫⁻ r_t : ℝ × (ℕ → ℝ), H_R (u_x, p_t) (η_tail, r_t) ∂(μ_exp.prod μ_pi)) =
            μ_exp (Set.Ioi a) * κ (u_x (Fin.last n)) C := by
        simp_rw [hfn η_tail]
        rw [lintegral_prod (fun r_t : ℝ × (ℕ → ℝ) ↦
            (Set.Ioi a).indicator (fun _ ↦ κ (u_x (Fin.last n)) C) r_t.1)
          (((measurable_const.indicator measurableSet_Ioi).comp measurable_fst).aemeasurable)]
        simp [lintegral_const, measure_univ, mul_comm]
      simp_rw [hR_term]
      simp [lintegral_const, measure_univ]
    rw [hL_inner, hR_inner]
  · have hL0 (η_tail : ℕ → I) (r_t : ℝ × (ℕ → ℝ)) : H_L (u_x, p_t) (η_tail, r_t) = 0 := by
      dsimp only [H_L]; rw [ite_eq_right]; exact fun h ↦ absurd ⟨h.1, h.2.1⟩ hcond
    have hR0 (η_tail : ℕ → I) (r_t : ℝ × (ℕ → ℝ)) : H_R (u_x, p_t) (η_tail, r_t) = 0 := by
      dsimp only [H_R]; rw [ite_eq_right]; exact fun h ↦ absurd ⟨h.1, h.2.1⟩ hcond
    simp [hL0, hR0]

/-- **Continuous-time Markov property (one-step transition evaluation)**: for `A` in
`jumpFiltration x s`, `u : ℝ≥0`, and Borel `B ⊆ [0, 1]`,
`P(A ∩ {X_{s + u} ∈ B}) = ∫_{ω ∈ A} transitionKernelMeas u (X_s ω) B dP`. -/
theorem markov_jumpProcess_inter_eval (x : I) (s u : ℝ≥0) {A : Set ((ℕ → I) × (ℕ → ℝ))}
    (hA : MeasurableSet[jumpFiltration x s] A) {B : Set I} (hB : MeasurableSet B) :
    jumpLaw hw_nonneg hM hw_bdd hw_meas x
        (A ∩ (fun ω ↦ jumpProcess x ω ((s + u : ℝ≥0) : ℝ)) ⁻¹' B) =
      ∫⁻ ω in A,
        transitionKernelMeas hw_nonneg hM hw_bdd hw_meas (u : ℝ) (jumpProcess x ω (s : ℝ)) B ∂
          (jumpLaw hw_nonneg hM hw_bdd hw_meas x) := by
  let P := jumpLaw hw_nonneg hM hw_bdd hw_meas x
  have hmp := congrArg (Measure.map fun η : ℝ≥0 → I ↦ η u)
    (markov_jumpProcess hw_nonneg hM hw_bdd hw_meas x s hA)
  have hfut : Measurable fun ω (v : ℝ≥0) ↦ jumpProcess x ω ((s + v : ℝ≥0) : ℝ) :=
    measurable_pi_iff.mpr fun v ↦ measurable_jumpProcess_eval x ((s + v : ℝ≥0) : ℝ)
  have hs : Measurable fun ω ↦ jumpProcess x ω (s : ℝ) := measurable_jumpProcess_eval x (s : ℝ)
  have hev : Measurable fun η : ℝ≥0 → I ↦ η u := measurable_pi_apply u
  rw [Measure.map_map hev hfut,
    Measure.map_bind (jumpPathKernel hw_nonneg hM hw_bdd hw_meas).measurable.aemeasurable
      hev.aemeasurable] at hmp
  have hB' := congrArg (fun ν : Measure I ↦ ν B) hmp
  dsimp only [Function.comp_def] at hB'
  simp_rw [← Kernel.map_apply _ hev] at hB'
  have hA_meas : MeasurableSet A := (jumpFiltration x).le s A hA
  rw [Measure.map_apply (measurable_jumpProcess_eval x ((s + u : ℝ≥0) : ℝ)) hB,
    Measure.restrict_apply ((hB.preimage
      (measurable_jumpProcess_eval x ((s + u : ℝ≥0) : ℝ)))),
    Set.inter_comm] at hB'
  rw [hB', Measure.bind_apply hB
      ((jumpPathKernel hw_nonneg hM hw_bdd hw_meas).map
        (fun η : ℝ≥0 → I ↦ η u)).measurable.aemeasurable,
    lintegral_map _ hs]
  · refine setLIntegral_congr_fun hA_meas fun ω _ ↦ ?_
    rw [Kernel.map_apply _ hev, jumpPathKernel_map_eval]
  · exact ((Kernel.map (jumpPathKernel hw_nonneg hM hw_bdd hw_meas)
      (fun η : ℝ≥0 → I ↦ η u)).measurable_coe hB)

/-- **Continuous-time strong Markov property (`teo:2.1`)**: for any stopping time
`τ : Ω → WithTop ℝ≥0` of the right-continuous filtration `(jumpFiltration x).rightCont` and any
event `A ∈ ℱ_τ`, the shifted future trajectory `u ↦ jumpProcess x ω (τ ω + u)` on
`A ∩ {τ < ∞}` has conditional law `jumpPathKernel` restarted from `jumpProcess x ω (τ ω)`. -/
theorem strongMarkov_jumpProcess (x : I) {τ : (ℕ → I) × (ℕ → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jumpFiltration x).rightCont τ)
    {A : Set ((ℕ → I) × (ℕ → ℝ))} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((jumpLaw hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω (u : ℝ≥0) ↦ jumpProcess x ω (((τ ω).untopA + u : ℝ≥0) : ℝ)) =
      (((jumpLaw hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω ↦ jumpProcess x ω ((τ ω).untopA : ℝ))).bind
        (jumpPathKernel hw_nonneg hM hw_bdd hw_meas) := by
  classical
  let P := jumpLaw hw_nonneg hM hw_bdd hw_meas x
  let κ := jumpPathKernel hw_nonneg hM hw_bdd hw_meas
  let τ_fin : (ℕ → I) × (ℕ → ℝ) → ℝ≥0 := fun ω ↦ (τ ω).untopA
  have hτfin_meas : Measurable τ_fin := hτ.measurable'.untopA
  have hD_meas : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) :=
    (hτ.measurableSpace_le A hA).inter (hτ.measurableSet_eq_top.compl)
  let μ := P.restrict (A ∩ {ω | τ ω ≠ ⊤})
  have hμ_fin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hfut_meas : Measurable fun ω (u : ℝ≥0) ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ) :=
    measurable_pi_iff.mpr fun u ↦ measurable_jumpProcess_time (hτfin_meas.add measurable_const) x
  have hcur_meas : Measurable fun ω ↦ jumpProcess x ω (τ_fin ω : ℝ) :=
    measurable_jumpProcess_time hτfin_meas x
  refine ext_of_generate_finite (measurableCylinders fun _ : ℝ≥0 ↦ I)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun C hC ↦ ?_) ?_
  · have hC_meas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
    obtain ⟨s, S, hS, hC_eq⟩ := (mem_measurableCylinders C).mp hC
    let q : ℕ → ℕ → ℝ≥0 := fun m k ↦ ⟨((k : ℝ) + 1) / (2 : ℝ) ^ m, by positivity⟩
    let l : ℕ → ℕ → ℝ≥0 := fun m k ↦ ⟨(k : ℝ) / (2 : ℝ) ^ m, by positivity⟩
    let k_idx : ℕ → ((ℕ → I) × (ℕ → ℝ)) → ℕ := fun m ω ↦ ⌊(2 : ℝ) ^ m * (τ_fin ω : ℝ)⌋₊
    let τ_m : ℕ → ((ℕ → I) × (ℕ → ℝ)) → ℝ≥0 := fun m ω ↦ q m (k_idx m ω)
    have hτm_meas (m : ℕ) : Measurable (τ_m m) := by
      refine (measurable_from_top : Measurable (q m)).comp (measurable_to_countable' fun k ↦ ?_)
      have heq : k_idx m ⁻¹' {k} =
          {ω | (k : ℝ) ≤ (2 : ℝ) ^ m * (τ_fin ω : ℝ)} ∩
            {ω | (2 : ℝ) ^ m * (τ_fin ω : ℝ) < (k : ℝ) + 1} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          k_idx]
        exact Nat.floor_eq_iff (by positivity)
      rw [heq]
      have hτr : Measurable fun ω ↦ (τ_fin ω : ℝ) :=
        (continuous_subtype_val : Continuous fun x : ℝ≥0 ↦ (x : ℝ)).measurable.comp hτfin_meas
      exact (measurableSet_le measurable_const (measurable_const.mul hτr)).inter
        (measurableSet_lt (measurable_const.mul hτr) measurable_const)
    have hE_meas_set (m k : ℕ) :
        MeasurableSet[jumpFiltration x (q m k)]
          (A ∩ {ω | τ ω ≠ ⊤ ∧ k_idx m ω = k}) := by
      have h_lt_mem (r : ℝ≥0) (hr : 0 < r) :
          MeasurableSet[jumpFiltration x r] (A ∩ {ω | τ ω < (r : WithTop ℝ≥0)}) := by
        let u (j : ℕ) : ℝ≥0 := r * (j : ℝ≥0) / ((j : ℝ≥0) + 1)
        have hu_lt (j : ℕ) : u j < r := by
          have : (j : ℝ≥0) < (j : ℝ≥0) + 1 := lt_add_one _
          exact (div_lt_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left this hr)
        have hunion : A ∩ {ω | τ ω < (r : WithTop ℝ≥0)} =
            ⋃ j : ℕ, (A ∩ {ω | τ ω ≤ (u j : WithTop ℝ≥0)}) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
          refine ⟨fun ⟨hAω, hlt⟩ ↦ ?_,
            fun ⟨j, hAω, hle⟩ ↦ ⟨hAω, hle.trans_lt (by exact_mod_cast hu_lt j)⟩⟩
          cases hτ_ω : τ ω with
          | top => rw [hτ_ω] at hlt; exact absurd hlt not_top_lt
          | coe t =>
            rw [hτ_ω, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe] at hlt
            have htr : (t : ℝ) < (r : ℝ) := hlt
            obtain ⟨j, hj⟩ := exists_nat_gt ((r : ℝ) / ((r : ℝ) - (t : ℝ)))
            refine ⟨j, hAω, ?_⟩
            rw [WithTop.coe_le_coe, ← NNReal.coe_le_coe]
            change (t : ℝ) ≤ (r : ℝ) * (j : ℝ) / ((j : ℝ) + 1)
            rw [le_div_iff₀ (by positivity)]
            have h0 : 0 < (r : ℝ) - (t : ℝ) := sub_pos.mpr htr
            have h1 : (r : ℝ) < (j : ℝ) * ((r : ℝ) - (t : ℝ)) := (div_lt_iff₀ h0).mp hj
            nlinarith
        rw [hunion]
        refine .iUnion fun j ↦ ?_
        have h1 := (hτ.measurableSet A).mp hA |>.2 (u j)
        have hle_filt : (jumpFiltration x).rightCont (u j) ≤ jumpFiltration x r := by
          rw [(jumpFiltration x).rightCont_eq (u j)]
          exact iInf₂_le r (hu_lt j)
        exact hle_filt _ h1
      have hq_pos : 0 < q m k := by
        change (0 : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ m; positivity
      have heq_set : A ∩ {ω | τ ω ≠ ⊤ ∧ k_idx m ω = k} =
          (A ∩ {ω | τ ω < (q m k : WithTop ℝ≥0)}) \
            (A ∩ {ω | τ ω < (l m k : WithTop ℝ≥0)}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, k_idx, τ_fin]
        constructor
        · rintro ⟨hAω, hne, hk⟩
          cases hτ_ω : τ ω with
          | top => exact absurd hτ_ω hne
          | coe t =>
            rw [hτ_ω] at hk
            change ⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ = k at hk
            have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ m * (t : ℝ) := hk ▸ Nat.floor_le (by positivity)
            have hk_lt : (2 : ℝ) ^ m * (t : ℝ) < (k : ℝ) + 1 := by
              have := Nat.lt_floor_add_one ((2 : ℝ) ^ m * (t : ℝ))
              rw [hk] at this; exact this
            refine ⟨⟨hAω, ?_⟩, fun ⟨_, hlt⟩ ↦ ?_⟩
            · rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe]
              change (t : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ m
              exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
            · rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe] at hlt
              change (t : ℝ) < (k : ℝ) / (2 : ℝ) ^ m at hlt
              have := (lt_div_iff₀ (by positivity)).mp hlt
              linarith
        · rintro ⟨⟨hAω, hlt_r⟩, hnot⟩
          cases hτ_ω : τ ω with
          | top => rw [hτ_ω] at hlt_r; exact absurd hlt_r not_top_lt
          | coe t =>
            refine ⟨hAω, WithTop.coe_ne_top, ?_⟩
            have hle_l : (l m k : WithTop ℝ≥0) ≤ τ ω := by
              by_contra! hlt_l
              exact hnot ⟨hAω, hlt_l⟩
            have h1 : (k : ℝ) ≤ (2 : ℝ) ^ m * (t : ℝ) := by
              rw [hτ_ω, WithTop.coe_le_coe, ← NNReal.coe_le_coe] at hle_l
              change (k : ℝ) / (2 : ℝ) ^ m ≤ (t : ℝ) at hle_l
              linarith [(div_le_iff₀ (by positivity)).mp hle_l]
            have h2 : (2 : ℝ) ^ m * (t : ℝ) < (k : ℝ) + 1 := by
              rw [hτ_ω, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe] at hlt_r
              change (t : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ m at hlt_r
              linarith [(lt_div_iff₀ (by positivity)).mp hlt_r]
            change ⌊(2 : ℝ) ^ m * ((t : WithTop ℝ≥0).untopA : ℝ)⌋₊ = k
            rw [show (t : WithTop ℝ≥0).untopA = t from rfl]
            exact (Nat.floor_eq_iff (by positivity : 0 ≤ (2 : ℝ) ^ m * (t : ℝ))).mpr ⟨h1, h2⟩
      rw [heq_set]
      refine (h_lt_mem (q m k) hq_pos).diff ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0 : l m 0 = 0 := Subtype.ext (by change ((0 : ℕ) : ℝ) / (2 : ℝ) ^ m = 0; simp)
        rw [h0, show {ω | τ ω < ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact bot_le, Set.inter_empty]
        exact @MeasurableSet.empty _ (jumpFiltration x (q m 0))
      · have hl_pos : 0 < l m k := by
          change (0 : ℝ) < (k : ℝ) / (2 : ℝ) ^ m
          exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (by positivity)
        have hl_le : l m k ≤ q m k := by
          change (k : ℝ) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m
          gcongr; linarith
        exact (jumpFiltration x).mono hl_le _ (h_lt_mem (l m k) hl_pos)
    have happrox_eq (m : ℕ) :
        (∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
            C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞)
              (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∂P) =
          ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
            κ (jumpProcess x ω (τ_m m ω : ℝ)) C ∂P := by
      let Dk : ℕ → Set ((ℕ → I) × (ℕ → ℝ)) := fun k ↦ A ∩ {ω | τ ω ≠ ⊤ ∧ k_idx m ω = k}
      have hDk_meas (k : ℕ) : MeasurableSet (Dk k) :=
        (jumpFiltration x).le (q m k) _ (hE_meas_set m k)
      have hDk_disj : Pairwise fun k₁ k₂ ↦ Disjoint (Dk k₁) (Dk k₂) := fun k₁ k₂ hk ↦
        Set.disjoint_left.mpr fun ω h1 h2 ↦ hk (h1.2.2.symm.trans h2.2.2)
      have hDk_union : A ∩ {ω | τ ω ≠ ⊤} = ⋃ k : ℕ, Dk k := by
        ext ω; simp only [Dk, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]; aesop
      rw [hDk_union, Measure.restrict_iUnion hDk_disj hDk_meas, lintegral_sum_measure,
        lintegral_sum_measure]
      refine tsum_congr fun k ↦ ?_
      have hmark := markov_jumpProcess hw_nonneg hM hw_bdd hw_meas x (q m k) (hE_meas_set m k)
      have hmk := congrArg (fun ν : Measure (ℝ≥0 → I) ↦ ν C) hmark
      have hq_meas : Measurable fun ω (u : ℝ≥0) ↦ jumpProcess x ω ((q m k + u : ℝ≥0) : ℝ) :=
        measurable_pi_iff.mpr fun u ↦ measurable_jumpProcess_eval x ((q m k + u : ℝ≥0) : ℝ)
      rw [Measure.map_apply hq_meas hC_meas,
          Measure.restrict_apply (hC_meas.preimage hq_meas),
          Set.inter_comm, ← lintegral_indicator_one ((hDk_meas k).inter (hC_meas.preimage hq_meas)),
          Measure.bind_apply hC_meas κ.measurable.aemeasurable,
          lintegral_map (κ.measurable_coe hC_meas)
            (measurable_jumpProcess_eval x (q m k : ℝ))] at hmk
      have hL_congr :
          (∫⁻ ω in Dk k, C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞)
              (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∂P) =
            ∫⁻ ω, (Dk k ∩ (fun ω (u : ℝ≥0) ↦ jumpProcess x ω ((q m k + u : ℝ≥0) : ℝ)) ⁻¹'
              C).indicator (1 : ((ℕ → I) × (ℕ → ℝ)) → ℝ≥0∞) ω ∂P := by
        rw [← lintegral_indicator (hDk_meas k)]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ Dk k
        · have hk_eq : τ_m m ω = q m k := by simp [τ_m, hω.2.2]
          rw [Set.indicator_of_mem hω, hk_eq]
          by_cases hc : (fun u : ℝ≥0 ↦ jumpProcess x ω ((q m k + u : ℝ≥0) : ℝ)) ∈ C
          · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (Set.mem_inter hω hc)]; rfl
          · rw [Set.indicator_of_notMem hc,
              Set.indicator_of_notMem (fun h : ω ∈ Dk k ∩ _ ↦ hc (Set.mem_preimage.mp h.2))]
        · rw [Set.indicator_of_notMem hω,
            Set.indicator_of_notMem (fun h : ω ∈ Dk k ∩ _ ↦ hω h.1)]
      have hR_congr :
          (∫⁻ ω in Dk k, κ (jumpProcess x ω (τ_m m ω : ℝ)) C ∂P) =
            ∫⁻ ω, κ (jumpProcess x ω (q m k : ℝ)) C ∂(P.restrict (Dk k)) := by
        refine setLIntegral_congr_fun (hDk_meas k) fun ω hω ↦ ?_
        simp [τ_m, hω.2.2]
      rw [hL_congr, hmk, ← hR_congr]
    have hL_lim :
        Tendsto (fun m : ℕ ↦ ∫ ω,
            C.indicator (1 : (ℝ≥0 → I) → ℝ)
              (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∂μ)
          atTop (𝓝 (∫ ω, C.indicator (1 : (ℝ≥0 → I) → ℝ)
            (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ)) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ ((measurable_one.indicator hC_meas).comp
          (measurable_pi_iff.mpr fun u ↦ measurable_jumpProcess_time
            ((hτm_meas m).add measurable_const) x)).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          by_cases h : (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∈ C
          · rw [Set.indicator_of_mem h, Pi.one_apply]; norm_num
          · rw [Set.indicator_of_notMem h]; norm_num) ?_
      have hG_ae : ∀ᵐ ω ∂μ, (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n) :=
        ae_restrict_of_ae (jumpLaw_ae_good hw_nonneg hM hw_bdd hw_meas x)
      filter_upwards [hG_ae] with ω hg
      have hpow : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
          (by norm_num : (1 : ℝ) < 2))).congr fun m ↦ (one_div _).symm
      have hev_u (u : ℝ≥0) : ∀ᶠ m in atTop,
          jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ) =
            jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ) := by
        let t₀ : ℝ := ((τ_fin ω + u : ℝ≥0) : ℝ)
        let n₀ := jumpCount ω t₀
        have hn₀ := (jumpCount_eq_iff hg.1 hg.2 (τ_fin ω + u).2 n₀).mp rfl
        have hδ : 0 < jumpTime ω (n₀ + 1) - t₀ := sub_pos.mpr hn₀.2
        filter_upwards [(hpow.eventually (gt_mem_nhds hδ))] with m hm
        have hlo : (τ_fin ω : ℝ) ≤ (τ_m m ω : ℝ) := by
          change (τ_fin ω : ℝ) ≤ ((k_idx m ω : ℝ) + 1) / (2 : ℝ) ^ m
          exact ((lt_div_iff₀ (by positivity)).mpr (by
            have := Nat.lt_floor_add_one ((2 : ℝ) ^ m * (τ_fin ω : ℝ))
            linarith)).le
        have hhi : (τ_m m ω : ℝ) ≤ (τ_fin ω : ℝ) + 1 / (2 : ℝ) ^ m := by
          change ((k_idx m ω : ℝ) + 1) / (2 : ℝ) ^ m ≤ (τ_fin ω : ℝ) + 1 / (2 : ℝ) ^ m
          rw [div_le_iff₀ (by positivity)]
          have hfl : ((k_idx m ω : ℝ)) ≤ (2 : ℝ) ^ m * (τ_fin ω : ℝ) := Nat.floor_le (by positivity)
          have hpm : (1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m = 1 := by field_simp
          linarith
        have hlt_jump : ((τ_m m ω + u : ℝ≥0) : ℝ) < jumpTime ω (n₀ + 1) := by
          change (τ_m m ω : ℝ) + (u : ℝ) < jumpTime ω (n₀ + 1)
          linarith [show t₀ = (τ_fin ω : ℝ) + (u : ℝ) from rfl]
        have hc_eq : jumpCount ω ((τ_m m ω + u : ℝ≥0) : ℝ) = n₀ :=
          (jumpCount_eq_iff hg.1 hg.2 (τ_m m ω + u).2 n₀).mpr
            ⟨hn₀.1.trans (by change (τ_fin ω : ℝ) + (u : ℝ) ≤ (τ_m m ω : ℝ) + (u : ℝ); linarith),
              hlt_jump⟩
        rw [jumpProcess_def, ite_eq_left_iff.mpr fun h ↦ absurd hg h,
          jumpProcess_def, ite_eq_left_iff.mpr fun h ↦ absurd hg h, hc_eq]
      have hev_all : ∀ᶠ m in atTop, ∀ u ∈ s,
          jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ) = jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ) :=
        (Filter.eventually_all_finset s).mpr fun u _ ↦ hev_u u
      refine tendsto_const_nhds.congr' (hev_all.mono fun m hm ↦ ?_)
      have hres : s.restrict (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) =
          s.restrict (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ)) := by
        funext ⟨u, hu⟩; exact hm u hu
      have hc_iff : (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∈ C ↔
          (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ)) ∈ C := by
        rw [hC_eq, mem_cylinder, mem_cylinder, hres]
      dsimp only
      by_cases hc : (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ)) ∈ C
      · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hc_iff.mpr hc)]
        simp only [Pi.one_apply]
      · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (mt hc_iff.mp hc)]
    have hR_lim :
        Tendsto (fun m : ℕ ↦ ∫ ω, (κ (jumpProcess x ω (τ_m m ω : ℝ))).real C ∂μ)
          atTop (𝓝 (∫ ω, (κ (jumpProcess x ω (τ_fin ω : ℝ))).real C ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (((κ.measurable_coe hC_meas).comp
          (measurable_jumpProcess_time (hτm_meas m) x)).ennreal_toReal).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one) ?_
      have hG_ae : ∀ᵐ ω ∂μ, (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n) :=
        ae_restrict_of_ae (jumpLaw_ae_good hw_nonneg hM hw_bdd hw_meas x)
      filter_upwards [hG_ae] with ω hg
      have hpow : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
          (by norm_num : (1 : ℝ) < 2))).congr fun m ↦ (one_div _).symm
      let n₀ := jumpCount ω (τ_fin ω : ℝ)
      have hn₀ := (jumpCount_eq_iff hg.1 hg.2 (τ_fin ω).2 n₀).mp rfl
      have hδ : 0 < jumpTime ω (n₀ + 1) - (τ_fin ω : ℝ) := sub_pos.mpr hn₀.2
      refine tendsto_const_nhds.congr' ((hpow.eventually (gt_mem_nhds hδ)).mono fun m hm ↦ ?_)
      have hlo : (τ_fin ω : ℝ) ≤ (τ_m m ω : ℝ) := by
        change (τ_fin ω : ℝ) ≤ ((k_idx m ω : ℝ) + 1) / (2 : ℝ) ^ m
        exact ((lt_div_iff₀ (by positivity)).mpr (by
          have := Nat.lt_floor_add_one ((2 : ℝ) ^ m * (τ_fin ω : ℝ)); linarith)).le
      have hhi : (τ_m m ω : ℝ) ≤ (τ_fin ω : ℝ) + 1 / (2 : ℝ) ^ m := by
        change ((k_idx m ω : ℝ) + 1) / (2 : ℝ) ^ m ≤ (τ_fin ω : ℝ) + 1 / (2 : ℝ) ^ m
        rw [div_le_iff₀ (by positivity)]
        have hfl : ((k_idx m ω : ℝ)) ≤ (2 : ℝ) ^ m * (τ_fin ω : ℝ) := Nat.floor_le (by positivity)
        have hpm : (1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m = 1 := by field_simp
        linarith
      have hlt_n : (τ_m m ω : ℝ) < jumpTime ω (n₀ + 1) := by linarith
      have hc_eq : jumpCount ω (τ_m m ω : ℝ) = n₀ :=
        (jumpCount_eq_iff hg.1 hg.2 (τ_m m ω).2 n₀).mpr ⟨hn₀.1.trans hlo, hlt_n⟩
      have hjp : jumpProcess x ω (τ_m m ω : ℝ) = jumpProcess x ω (τ_fin ω : ℝ) := by
        rw [jumpProcess_def, ite_eq_left_iff.mpr fun h ↦ absurd hg h,
          jumpProcess_def, ite_eq_left_iff.mpr fun h ↦ absurd hg h, hc_eq]
      dsimp only
      rw [hjp]
    have heq_m (m : ℕ) :
        (∫ ω, C.indicator (1 : (ℝ≥0 → I) → ℝ)
            (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∂μ) =
          ∫ ω, (κ (jumpProcess x ω (τ_m m ω : ℝ))).real C ∂μ := by
      have hm_app := happrox_eq m
      have h_eq1 :
          (ENNReal.ofReal (∫ ω, C.indicator (1 : (ℝ≥0 → I) → ℝ)
            (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∂μ)) =
            ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
              C.indicator (1 : (ℝ≥0 → I) → ℝ≥0∞)
                (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∂P := by
        have hnn : 0 ≤ᶠ[ae μ] fun ω ↦ C.indicator (1 : (ℝ≥0 → I) → ℝ)
            (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) :=
          Eventually.of_forall fun ω ↦ by
            dsimp only
            by_cases h : (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∈ C
            · rw [Set.indicator_of_mem h, Pi.one_apply]; exact zero_le_one
            · rw [Set.indicator_of_notMem h]; exact le_rfl
        have hint : Integrable (fun ω ↦ C.indicator (1 : (ℝ≥0 → I) → ℝ)
            (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ))) μ :=
          Integrable.of_bound ((measurable_one.indicator hC_meas).comp
            (measurable_pi_iff.mpr fun u ↦ measurable_jumpProcess_time
              ((hτm_meas m).add measurable_const) x)).aestronglyMeasurable
            1 (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_le]
              by_cases h : (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∈ C
              · rw [Set.indicator_of_mem h, Pi.one_apply]; norm_num
              · rw [Set.indicator_of_notMem h]; norm_num)
        rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
        refine lintegral_congr fun ω ↦ ?_
        by_cases h : (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∈ C
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          simp only [Pi.one_apply, ENNReal.ofReal_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
          simp only [ENNReal.ofReal_zero]
      have h_eq2 :
          (ENNReal.ofReal (∫ ω, (κ (jumpProcess x ω (τ_m m ω : ℝ))).real C ∂μ)) =
            ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
              κ (jumpProcess x ω (τ_m m ω : ℝ)) C ∂P := by
        have hnn : 0 ≤ᶠ[ae μ] fun ω ↦ (κ (jumpProcess x ω (τ_m m ω : ℝ))).real C :=
          Eventually.of_forall fun _ ↦ measureReal_nonneg
        have hint : Integrable (fun ω ↦ (κ (jumpProcess x ω (τ_m m ω : ℝ))).real C) μ :=
          Integrable.of_bound (((κ.measurable_coe hC_meas).comp
            (measurable_jumpProcess_time (hτm_meas m) x)).ennreal_toReal.aestronglyMeasurable) 1
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
        refine lintegral_congr fun ω ↦ ?_
        simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hm_real := congrArg ENNReal.toReal hm_app
      rw [← h_eq1, ← h_eq2, ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ by
            dsimp only
            by_cases h : (fun u ↦ jumpProcess x ω ((τ_m m ω + u : ℝ≥0) : ℝ)) ∈ C
            · rw [Set.indicator_of_mem h, Pi.one_apply]; exact zero_le_one
            · rw [Set.indicator_of_notMem h]; exact le_rfl),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)] at hm_real
      exact hm_real
    have heq_lim := tendsto_nhds_unique (hL_lim.congr fun m ↦ heq_m m) hR_lim
    have hL_ofReal :
        (ENNReal.ofReal (∫ ω, C.indicator (1 : (ℝ≥0 → I) → ℝ)
            (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ)) ∂μ)) =
          (μ.map (fun ω (u : ℝ≥0) ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ))) C := by
      have hnn : 0 ≤ᶠ[ae μ] fun ω ↦ C.indicator (1 : (ℝ≥0 → I) → ℝ)
          (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ)) :=
        Eventually.of_forall fun ω ↦ by
          dsimp only
          by_cases h : (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ)) ∈ C
          · rw [Set.indicator_of_mem h, Pi.one_apply]; exact zero_le_one
          · rw [Set.indicator_of_notMem h]; exact le_rfl
      have hint : Integrable (fun ω ↦ C.indicator (1 : (ℝ≥0 → I) → ℝ)
          (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ))) μ :=
        Integrable.of_bound
          ((measurable_one.indicator hC_meas).comp hfut_meas).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_le]
            by_cases h : (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ)) ∈ C
            · rw [Set.indicator_of_mem h, Pi.one_apply]; norm_num
            · rw [Set.indicator_of_notMem h]; norm_num)
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn, Measure.map_apply hfut_meas hC_meas,
        ← lintegral_indicator_one (hC_meas.preimage hfut_meas)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases h : (fun u ↦ jumpProcess x ω ((τ_fin ω + u : ℝ≥0) : ℝ)) ∈ C
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]
        simp only [Pi.one_apply, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (Set.mem_preimage.not.mpr h)]
        simp only [ENNReal.ofReal_zero]
    have hR_ofReal :
        (ENNReal.ofReal (∫ ω, (κ (jumpProcess x ω (τ_fin ω : ℝ))).real C ∂μ)) =
          ((μ.map (fun ω ↦ jumpProcess x ω (τ_fin ω : ℝ))).bind κ) C := by
      have hnn : 0 ≤ᶠ[ae μ] fun ω ↦ (κ (jumpProcess x ω (τ_fin ω : ℝ))).real C :=
        Eventually.of_forall fun _ ↦ measureReal_nonneg
      have hint : Integrable (fun ω ↦ (κ (jumpProcess x ω (τ_fin ω : ℝ))).real C) μ :=
        Integrable.of_bound
          (((κ.measurable_coe hC_meas).comp hcur_meas).ennreal_toReal.aestronglyMeasurable) 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn, Measure.bind_apply hC_meas
        κ.measurable.aemeasurable, lintegral_map (κ.measurable_coe hC_meas) hcur_meas]
      refine lintegral_congr fun ω ↦ ?_
      simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [← hL_ofReal, ← hR_ofReal, heq_lim]
  · rw [Measure.map_apply hfut_meas .univ, Set.preimage_univ,
      Measure.bind_apply .univ κ.measurable.aemeasurable,
      lintegral_map (κ.measurable_coe .univ) hcur_meas]
    simp

/-- **Continuous-time strong Markov property** with respect to the natural filtration
`jumpFiltration x` itself (obtained by `Filtration.le_rightCont`). -/
theorem strongMarkov_jumpProcess_of_natural (x : I) {τ : (ℕ → I) × (ℕ → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jumpFiltration x) τ)
    {A : Set ((ℕ → I) × (ℕ → ℝ))} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((jumpLaw hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω (u : ℝ≥0) ↦ jumpProcess x ω (((τ ω).untopA + u : ℝ≥0) : ℝ)) =
      (((jumpLaw hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω ↦ jumpProcess x ω ((τ ω).untopA : ℝ))).bind
        (jumpPathKernel hw_nonneg hM hw_bdd hw_meas) := by
  have hτ_rc : IsStoppingTime (jumpFiltration x).rightCont τ := fun t ↦
    (jumpFiltration x).le_rightCont t _ (hτ t)
  have hA_rc : MeasurableSet[hτ_rc.measurableSpace] A := by
    refine ⟨(iSup_mono (jumpFiltration x).le_rightCont) A hA.1, fun t ↦ ?_⟩
    exact (jumpFiltration x).le_rightCont t _ (hA.2 t)
  exact strongMarkov_jumpProcess hw_nonneg hM hw_bdd hw_meas x hτ_rc hA_rc

/-- **Continuous-time strong Markov property (one-step evaluation)**: for any stopping time `τ`
of `(jumpFiltration x).rightCont`, `A ∈ ℱ_τ`, `u : ℝ≥0`, and Borel `B ⊆ [0, 1]`,
`P((A ∩ {τ < ∞}) ∩ {X_{τ + u} ∈ B}) = ∫_{A ∩ {τ < ∞}} transitionKernelMeas u (X_τ ω) B dP`. -/
theorem strongMarkov_jumpProcess_inter_eval (x : I) {τ : (ℕ → I) × (ℕ → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jumpFiltration x).rightCont τ)
    {A : Set ((ℕ → I) × (ℕ → ℝ))} (hA : MeasurableSet[hτ.measurableSpace] A)
    (u : ℝ≥0) {B : Set I} (hB : MeasurableSet B) :
    jumpLaw hw_nonneg hM hw_bdd hw_meas x
        ((A ∩ {ω | τ ω ≠ ⊤}) ∩
          (fun ω ↦ jumpProcess x ω (((τ ω).untopA + u : ℝ≥0) : ℝ)) ⁻¹' B) =
      ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
        transitionKernelMeas hw_nonneg hM hw_bdd hw_meas (u : ℝ)
          (jumpProcess x ω ((τ ω).untopA : ℝ)) B ∂
          (jumpLaw hw_nonneg hM hw_bdd hw_meas x) := by
  have hD_meas : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) :=
    (hτ.measurableSpace_le A hA).inter (hτ.measurableSet_eq_top.compl)
  have hτfin_meas : Measurable fun ω ↦ (τ ω).untopA := hτ.measurable'.untopA
  have hfut : Measurable fun ω (v : ℝ≥0) ↦ jumpProcess x ω (((τ ω).untopA + v : ℝ≥0) : ℝ) :=
    measurable_pi_iff.mpr fun v ↦ measurable_jumpProcess_time (hτfin_meas.add measurable_const) x
  have hcur : Measurable fun ω ↦ jumpProcess x ω ((τ ω).untopA : ℝ) :=
    measurable_jumpProcess_time hτfin_meas x
  have hfut_u : Measurable fun ω ↦ jumpProcess x ω (((τ ω).untopA + u : ℝ≥0) : ℝ) :=
    measurable_jumpProcess_time (hτfin_meas.add measurable_const) x
  have hev : Measurable fun η : ℝ≥0 → I ↦ η u := measurable_pi_apply u
  have hmp := congrArg (Measure.map fun η : ℝ≥0 → I ↦ η u)
    (strongMarkov_jumpProcess hw_nonneg hM hw_bdd hw_meas x hτ hA)
  rw [Measure.map_map hev hfut,
    Measure.map_bind (jumpPathKernel hw_nonneg hM hw_bdd hw_meas).measurable.aemeasurable
      hev.aemeasurable] at hmp
  have hB' := congrArg (fun ν : Measure I ↦ ν B) hmp
  dsimp only [Function.comp_def] at hB'
  simp_rw [← Kernel.map_apply _ hev] at hB'
  rw [Measure.map_apply hfut_u hB, Measure.restrict_apply (hB.preimage hfut_u),
    Set.inter_comm] at hB'
  rw [hB', Measure.bind_apply hB
      ((jumpPathKernel hw_nonneg hM hw_bdd hw_meas).map
        (fun η : ℝ≥0 → I ↦ η u)).measurable.aemeasurable,
    lintegral_map _ hcur]
  · refine setLIntegral_congr_fun hD_meas fun ω _ ↦ ?_
    rw [Kernel.map_apply _ hev, jumpPathKernel_map_eval]
  · exact ((Kernel.map (jumpPathKernel hw_nonneg hM hw_bdd hw_meas)
      (fun η : ℝ≥0 → I ↦ η u)).measurable_coe hB)

end MarkovKernel

end ContinuousTimeMarkov

end

end Papers.arxiv_2608_02103

