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

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2608_02103.JumpStrongMarkov
public import Papers.arxiv_2608_02103.KernelSemigroup
public import Papers.arxiv_2608_02103.MonnaMap
public import Papers.arxiv_2608_02103.MonnaMeasure
public import Papers.arxiv_2608_02103.PadicDiffusion
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.ProcessShift

/-!
# Pull-Back Continuous-Time Strong Markov Process on $\mathbb{Z}_p$ (Theorem 3.2 Part 2)

Formalizes Theorem 3.2 Part 2 of Bradley, Halwas, Nitsche, and Morán Ledezma, *"$p$-Adic Diffusion
and Random Walks on $[0, 1]$"* (`arXiv:2608.02103v2`), under standard Lean axioms:

- Càdlàg path regularity `isCadlag_pullbackJumpProcess` on $\mathbb{Z}_p$ and identification
  `pullbackJumpFiltration_eq_jumpFiltration`.
- Measurable uniformized pull-back transition probabilities `pullbackTransitionProb`, transition
  Markov kernels `pullbackTransitionKernel` (with Chapman–Kolmogorov composition), path kernel
  `pullbackJumpPathKernel`, continuous-time Markov (`markov_pullbackJumpProcess`) and strong
  Markov (`strongMarkov_pullbackJumpProcess`, `strongMarkov_pullbackJumpProcess_of_natural`)
  properties on $\mathbb{Z}_p$, and collision-free Borel transport
  `pullbackTransitionProb_apply_eq_image`.
- Explicit instantiation on `w = padicMonnaKernel p f` for bounded nonnegative radial kernels `f`,
  connecting `NormedSpace.exp (t • padicKernelOpLp p f _)` and `exp (t • monnaKernelOpLp p f _)`
  directly to `pullbackTransitionProb` (`exp_padicKernelOpLp_ae_eq_pullbackTransitionProb`,
  `padicPullback_theorem3_2`).
-/

public section

namespace Papers.arxiv_2608_02103

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped unitInterval ENNReal NNReal

noncomputable section

section PullbackProcessFiltration

variable (p : ℕ) [Fact p.Prime]

private lemma hp1_pull : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma hp0_pull : (0 : ℝ) < p := zero_lt_one.trans (hp1_pull p)

/-- Sample paths of `pullbackJumpProcess p x ω` on `ℤ_[p]` are càdlàg (right-continuous with
finite left limits everywhere on `ℝ`). -/
theorem isCadlag_pullbackJumpProcess (x : ℤ_[p]) (ω : (ℕ → I) × (ℕ → ℝ)) :
    IsCadlag (pullbackJumpProcess p x ω) := by
  classical
  by_cases hg : (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n)
  · rcases hg with ⟨hpos, hunb⟩
    have hmono := jumpTime_strictMono hpos
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases ht : 0 ≤ t
      · let n := jumpCount ω t
        obtain ⟨hle, hlt⟩ := (jumpCount_eq_iff hpos hunb ht n).mp rfl
        have hc : ∀ s ∈ Set.Ico t (jumpTime ω (n + 1)),
            pullbackJumpProcess p x ω s = monnaIntInv p (ω.1 n) := fun s hs ↦ by
          rw [pullbackJumpProcess_def, jumpProcess_def]
          simp [hpos, hunb,
            (jumpCount_eq_iff hpos hunb (ht.trans hs.1) n).mpr ⟨hle.trans hs.1, hs.2⟩]
        rw [ContinuousWithinAt, hc t ⟨le_rfl, hlt⟩]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt))]
          with s ⟨hs, hlt'⟩
        exact (hc s ⟨hs.le, hlt'⟩).symm
      · have hc : ∀ s < (0 : ℝ), pullbackJumpProcess p x ω s = monnaIntInv p (ω.1 0) :=
            fun s hs ↦ by
          rw [pullbackJumpProcess_def, jumpProcess_def]
          simp [hpos, hunb, jumpCount_eq_zero_of_lt hpos hs]
        rw [ContinuousWithinAt, hc t (not_le.mp ht)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.mp ht))] with s hs
        exact (hc s hs).symm
    · by_cases ht : t ≤ 0
      · refine ⟨monnaIntInv p (ω.1 0), tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
          (.of_forall fun s hs ↦ ?_))⟩
        rw [pullbackJumpProcess_def, jumpProcess_def]
        simp [hpos, hunb, jumpCount_eq_zero_of_lt hpos (hs.trans_le ht)]
      · obtain ⟨T, hT⟩ := exists_nat_gt t
        obtain ⟨N, hN⟩ := hunb T
        let S := Finset.filter (fun n ↦ jumpTime ω n < t) (Finset.range (N + 1))
        have h0S : 0 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), by simpa using not_le.mp ht⟩
        let n := S.max' ⟨0, h0S⟩
        have hn_lt : jumpTime ω n < t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
        have ht_le : t ≤ jumpTime ω (n + 1) := by
          by_contra! hgt
          have hle_N : n + 1 < N + 1 := by
            by_contra! hge
            exact absurd (hgt.trans (hT.trans hN)) (not_lt.mpr (hmono.monotone (by omega)))
          exact absurd (Finset.le_max' S (n + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle_N, hgt⟩)) (by omega)
        refine ⟨monnaIntInv p (ω.1 n), tendsto_const_nhds.congr' ?_⟩
        filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hn_lt))]
          with s ⟨hs_lt, hs_gt⟩
        have hs0 : 0 ≤ s := (jumpTime_zero ω ▸ hmono.monotone (Nat.zero_le n)).trans hs_gt.le
        rw [pullbackJumpProcess_def, jumpProcess_def]
        simp [hpos, hunb, (jumpCount_eq_iff hpos hunb hs0 n).mpr ⟨hs_gt.le, hs_lt.trans_le ht_le⟩]
  · rw [show pullbackJumpProcess p x ω = fun _ ↦ monnaIntInv p (monnaInt p x) from
      funext fun t ↦ by
        rw [pullbackJumpProcess_def, jumpProcess_def]
        simp [hg]]
    exact IsCadlag.const

/-- Continuous-time natural filtration of the pull-back jump process `pullbackJumpProcess p x`
on `ℤ_[p]`, indexed by `t : ℝ≥0`. -/
noncomputable def pullbackJumpFiltration (x : ℤ_[p]) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ((ℕ → I) × (ℕ → ℝ))) :=
  Filtration.natural (fun (t : ℝ≥0) ω ↦ pullbackJumpProcess p x ω (t : ℝ)) fun t ↦
    have : SecondCountableTopology ℤ_[p] := secondCountable_of_proper
    ((measurable_monnaIntInv p).comp
      (measurable_jumpProcess_eval (monnaInt p x) t)).stronglyMeasurable

/-- Definitional unfolding of `pullbackJumpFiltration`. -/
theorem pullbackJumpFiltration_def (x : ℤ_[p]) (t : ℝ≥0) :
    pullbackJumpFiltration p x t =
      Filtration.natural (fun (u : ℝ≥0) ω ↦ pullbackJumpProcess p x ω (u : ℝ))
        (fun u ↦
          have : SecondCountableTopology ℤ_[p] := secondCountable_of_proper
          ((measurable_monnaIntInv p).comp
            (measurable_jumpProcess_eval (monnaInt p x) u)).stronglyMeasurable) t := by rfl

/-- Because `monnaInt` is everywhere left-inverse to `monnaIntInv` on `[0, 1]`, the continuous-time
natural filtration of `pullbackJumpProcess p x` equals `jumpFiltration (monnaInt p x)`. -/
theorem pullbackJumpFiltration_eq_jumpFiltration (x : ℤ_[p]) :
    pullbackJumpFiltration p x = jumpFiltration (monnaInt p x) := by
  refine Filtration.ext <| funext fun s ↦ ?_
  have h1 : pullbackJumpFiltration p x s =
      MeasurableSpace.comap (fun ω (j : Set.Iic s) ↦ pullbackJumpProcess p x ω (j.1 : ℝ))
        inferInstance := Filtration.natural_eq_comap _ _ s
  have h2 : jumpFiltration (monnaInt p x) s =
      MeasurableSpace.comap (fun ω (j : Set.Iic s) ↦ jumpProcess (monnaInt p x) ω (j.1 : ℝ))
        inferInstance := by
    rw [jumpFiltration_def]
    exact Filtration.natural_eq_comap _ _ s
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · have hm : Measurable fun (g : Set.Iic s → I) (j : Set.Iic s) ↦ monnaIntInv p (g j) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_monnaIntInv p).comp (measurable_pi_apply j)
    rw [show (fun ω (j : Set.Iic s) ↦ pullbackJumpProcess p x ω (j.1 : ℝ)) =
        (fun g j ↦ monnaIntInv p (g j)) ∘
          (fun ω (j : Set.Iic s) ↦ jumpProcess (monnaInt p x) ω (j.1 : ℝ)) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  · have hm : Measurable fun (g : Set.Iic s → ℤ_[p]) (j : Set.Iic s) ↦ monnaInt p (g j) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_monnaInt p).comp (measurable_pi_apply j)
    have hcomp : (fun ω (j : Set.Iic s) ↦ jumpProcess (monnaInt p x) ω (j.1 : ℝ)) =
        (fun g j ↦ monnaInt p (g j)) ∘
          (fun ω (j : Set.Iic s) ↦ pullbackJumpProcess p x ω (j.1 : ℝ)) := by
      funext ω j
      exact (monnaInt_monnaIntInv p _).symm
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le

end PullbackProcessFiltration

section PullbackMarkovProcess

variable (p : ℕ) [Fact p.Prime] {w : I × I → ℝ} {M : ℝ}
  (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M) (hw_bdd : ∀ x y, |w (x, y)| ≤ M)
  (hw_meas : Measurable w)

/-- Path law of the pull-back process started at `x : ℤ_[p]`. -/
noncomputable def pullbackJumpLaw (x : ℤ_[p]) : Measure ((ℕ → I) × (ℕ → ℝ)) :=
  jumpLaw hw_nonneg hM hw_bdd hw_meas (monnaInt p x)

/-- `pullbackJumpLaw` is a probability measure. -/
instance isProbabilityMeasure_pullbackJumpLaw (x : ℤ_[p]) :
    IsProbabilityMeasure (pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x) :=
  isProbabilityMeasure_jumpLaw hw_nonneg hM hw_bdd hw_meas (monnaInt p x)

/-- Pull-back transition probability measure $p_t^*(x, \cdot) = (\rho^{-1})_* p_t(\rho(x), \cdot)$
on $\mathbb{Z}_p$ constructed from the measurable uniformized kernel `transitionProbMeas`. -/
noncomputable def pullbackTransitionProb (t : ℝ) (x : ℤ_[p]) : Measure ℤ_[p] :=
  (transitionProbMeas hw_nonneg hM hw_bdd hw_meas t (monnaInt p x)).map (monnaIntInv p)

/-- Definitional unfolding of `pullbackTransitionProb`. -/
theorem pullbackTransitionProb_def (t : ℝ) (x : ℤ_[p]) :
    pullbackTransitionProb p hw_nonneg hM hw_bdd hw_meas t x =
      (transitionProbMeas hw_nonneg hM hw_bdd hw_meas t (monnaInt p x)).map
        (monnaIntInv p) := by rfl

/-- `pullbackTransitionProb` is a Borel probability measure on `ℤ_[p]`. -/
instance isProbabilityMeasure_pullbackTransitionProb (t : ℝ) (x : ℤ_[p]) :
    IsProbabilityMeasure (pullbackTransitionProb p hw_nonneg hM hw_bdd hw_meas t x) :=
  ⟨by rw [pullbackTransitionProb_def, Measure.map_apply (measurable_monnaIntInv p) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- When `w` also preserves `C([0, 1], ℝ)`, `pullbackTransitionProb` agrees with pushing forward
the Riesz–Markov–Kakutani transition measure `transitionProb` by `monnaIntInv p`. -/
theorem pullbackTransitionProb_eq_of_feller
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
    (t : ℝ) (x : ℤ_[p]) :
    pullbackTransitionProb p hw_nonneg hM hw_bdd hw_meas t x =
      (transitionProb hw_nonneg hw_bdd (row_integrable_of_bdd hw_meas hw_bdd) hw_cont t
        (monnaInt p x)).map (monnaIntInv p) := by
  rw [pullbackTransitionProb_def,
    transitionProbMeas_eq_transitionProb hw_nonneg hM hw_bdd hw_meas hw_cont t (monnaInt p x)]

/-- Pull-back transition Markov kernel `ℤ_[p] ↝ ℤ_[p]` at time `t : ℝ`. -/
noncomputable def pullbackTransitionKernel (t : ℝ) : Kernel ℤ_[p] ℤ_[p] :=
  ((transitionKernelMeas hw_nonneg hM hw_bdd hw_meas t).map (monnaIntInv p)).comap
    (monnaInt p) (measurable_monnaInt p)

/-- Evaluating `pullbackTransitionKernel` at `x : ℤ_[p]` returns `pullbackTransitionProb`. -/
theorem pullbackTransitionKernel_def (t : ℝ) (x : ℤ_[p]) :
    pullbackTransitionKernel p hw_nonneg hM hw_bdd hw_meas t x =
      pullbackTransitionProb p hw_nonneg hM hw_bdd hw_meas t x := by
  rw [pullbackTransitionKernel, Kernel.comap_apply,
    Kernel.map_apply _ (measurable_monnaIntInv p), transitionKernelMeas_def,
    pullbackTransitionProb_def]

/-- `pullbackTransitionKernel ... t` is a Markov kernel on `ℤ_[p]`. -/
instance isMarkovKernel_pullbackTransitionKernel (t : ℝ) :
    IsMarkovKernel (pullbackTransitionKernel p hw_nonneg hM hw_bdd hw_meas t) :=
  ⟨fun x ↦ by rw [pullbackTransitionKernel_def]; infer_instance⟩

/-- Chapman–Kolmogorov semigroup identity for `pullbackTransitionKernel` on `ℤ_[p]`. -/
theorem pullbackTransitionKernel_comp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pullbackTransitionKernel p hw_nonneg hM hw_bdd hw_meas t ∘ₖ
        pullbackTransitionKernel p hw_nonneg hM hw_bdd hw_meas s =
      pullbackTransitionKernel p hw_nonneg hM hw_bdd hw_meas (s + t) := by
  ext x B hB
  rw [Kernel.comp_apply' _ _ _ hB, pullbackTransitionKernel_def, pullbackTransitionProb_def,
    lintegral_map ((pullbackTransitionKernel p hw_nonneg hM hw_bdd hw_meas t).measurable_coe hB)
      (measurable_monnaIntInv p)]
  simp only [pullbackTransitionKernel_def, pullbackTransitionProb_def,
    Measure.map_apply (measurable_monnaIntInv p) hB, monnaInt_monnaIntInv]
  have hcomp := congrArg (fun K : Kernel I I ↦ K (monnaInt p x) (monnaIntInv p ⁻¹' B))
    (transitionKernelMeas_comp hw_nonneg hM hw_bdd hw_meas hs ht)
  rw [Kernel.comp_apply' _ _ _ (hB.preimage (measurable_monnaIntInv p))] at hcomp
  exact hcomp

/-- Continuous-time path law Markov kernel `ℤ_[p] ↝ (ℝ≥0 → ℤ_[p])` for `pullbackJumpProcess`. -/
noncomputable def pullbackJumpPathKernel : Kernel ℤ_[p] (ℝ≥0 → ℤ_[p]) :=
  ((jumpPathKernel hw_nonneg hM hw_bdd hw_meas).map
      (fun (η : ℝ≥0 → I) (u : ℝ≥0) ↦ monnaIntInv p (η u))).comap
    (monnaInt p) (measurable_monnaInt p)

/-- Definitional unfolding of `pullbackJumpPathKernel`. -/
theorem pullbackJumpPathKernel_def :
    pullbackJumpPathKernel p hw_nonneg hM hw_bdd hw_meas =
      ((jumpPathKernel hw_nonneg hM hw_bdd hw_meas).map
          (fun (η : ℝ≥0 → I) (u : ℝ≥0) ↦ monnaIntInv p (η u))).comap
        (monnaInt p) (measurable_monnaInt p) := by rfl

/-- `pullbackJumpPathKernel` is a Markov kernel. -/
instance isMarkovKernel_pullbackJumpPathKernel :
    IsMarkovKernel (pullbackJumpPathKernel p hw_nonneg hM hw_bdd hw_meas) := by
  have hm : Measurable (fun (η : ℝ≥0 → I) (u : ℝ≥0) ↦ monnaIntInv p (η u)) :=
    measurable_pi_iff.mpr fun u ↦ (measurable_monnaIntInv p).comp (measurable_pi_apply u)
  refine ⟨fun z ↦ ⟨?_⟩⟩
  rw [pullbackJumpPathKernel_def, Kernel.comap_apply, Kernel.map_apply _ hm,
    Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]

/-- Time-`u` marginal of `pullbackJumpPathKernel ... z` equals `pullbackTransitionProb ... u z`. -/
theorem pullbackJumpPathKernel_map_eval (z : ℤ_[p]) (u : ℝ≥0) :
    (pullbackJumpPathKernel p hw_nonneg hM hw_bdd hw_meas z).map (fun η ↦ η u) =
      pullbackTransitionProb p hw_nonneg hM hw_bdd hw_meas (u : ℝ) z := by
  have hm : Measurable (fun (η : ℝ≥0 → I) (v : ℝ≥0) ↦ monnaIntInv p (η v)) :=
    measurable_pi_iff.mpr fun v ↦ (measurable_monnaIntInv p).comp (measurable_pi_apply v)
  rw [pullbackJumpPathKernel_def, Kernel.comap_apply, Kernel.map_apply _ hm,
    Measure.map_map (measurable_pi_apply u) hm]
  change Measure.map (monnaIntInv p ∘ fun η : ℝ≥0 → I ↦ η u)
      (jumpPathKernel hw_nonneg hM hw_bdd hw_meas (monnaInt p z)) = _
  rw [← Measure.map_map (measurable_monnaIntInv p) (measurable_pi_apply u),
    jumpPathKernel_map_eval]
  rfl

/-- Marginal distribution of `pullbackJumpProcess p x · t` equals `pullbackTransitionProb`. -/
theorem map_pullbackJumpProcess_eq (x : ℤ_[p]) {t : ℝ} (ht : 0 ≤ t) :
    (pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x).map
        (fun ω ↦ pullbackJumpProcess p x ω t) =
      pullbackTransitionProb p hw_nonneg hM hw_bdd hw_meas t x := by
  have hfn : (fun ω ↦ pullbackJumpProcess p x ω t) =
      monnaIntInv p ∘ fun ω ↦ jumpProcess (monnaInt p x) ω t := by rfl
  rw [hfn,
    ← Measure.map_map (measurable_monnaIntInv p) (measurable_jumpProcess_eval (monnaInt p x) t),
    pullbackJumpLaw,
    map_jumpProcess_eq_transitionProbMeas hw_nonneg hM hw_bdd hw_meas (monnaInt p x) ht]
  rfl

/-- **Theorem 3.2 (Part 2, repaired)**: For any Borel set $B \subseteq \mathbb{Z}_p$ disjoint
from the countable collision set `monnaIntCollisionSet p`,
$p_t^*(x, B) = p_t(\rho(x), \rho(B))$. -/
theorem pullbackTransitionProb_apply_eq_image (t : ℝ) (x : ℤ_[p]) {B : Set ℤ_[p]}
    (hB : MeasurableSet B) (hdisj : Disjoint B (monnaIntCollisionSet p)) :
    pullbackTransitionProb p hw_nonneg hM hw_bdd hw_meas t x B =
      transitionProbMeas hw_nonneg hM hw_bdd hw_meas t (monnaInt p x) (monnaInt p '' B) := by
  dsimp only [pullbackTransitionProb]
  rw [Measure.map_apply (measurable_monnaIntInv p) hB]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_image]
  refine ⟨fun hy ↦ ⟨monnaIntInv p y, hy, (monnaInt_monnaIntInv p y).symm ▸ rfl⟩, ?_⟩
  rintro ⟨z, hzB, hz⟩
  have heq : monnaIntInv p y = z := by
    by_contra hne
    have hm : monnaInt p (monnaIntInv p y) = monnaInt p z :=
      (monnaInt_monnaIntInv p y).trans hz.symm
    exact Set.disjoint_left.mp hdisj hzB ⟨monnaIntInv p y, hne, hm⟩
  rwa [heq]

/-- **Continuous-time Markov property of `pullbackJumpProcess` on $\mathbb{Z}_p$**
(Theorem 3.2 Part 2): for every `s : ℝ≥0` and `A ∈ pullbackJumpFiltration p x s`, the post-`s`
trajectory has conditional law `pullbackJumpPathKernel` integrated against `X_s^*`. -/
theorem markov_pullbackJumpProcess (x : ℤ_[p]) (s : ℝ≥0) {A : Set ((ℕ → I) × (ℕ → ℝ))}
    (hA : MeasurableSet[pullbackJumpFiltration p x s] A) :
    ((pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x).restrict A).map
        (fun ω (u : ℝ≥0) ↦ pullbackJumpProcess p x ω ((s + u : ℝ≥0) : ℝ)) =
      (((pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x).restrict A).map
        (fun ω ↦ pullbackJumpProcess p x ω (s : ℝ))).bind
        (pullbackJumpPathKernel p hw_nonneg hM hw_bdd hw_meas) := by
  have hA' : MeasurableSet[jumpFiltration (monnaInt p x) s] A := by
    rwa [← pullbackJumpFiltration_eq_jumpFiltration]
  have hpush : Measurable fun (η : ℝ≥0 → I) (u : ℝ≥0) ↦ monnaIntInv p (η u) :=
    measurable_pi_iff.mpr fun u ↦ (measurable_monnaIntInv p).comp (measurable_pi_apply u)
  have hfut : Measurable fun ω (u : ℝ≥0) ↦ jumpProcess (monnaInt p x) ω ((s + u : ℝ≥0) : ℝ) :=
    measurable_pi_iff.mpr fun u ↦ measurable_jumpProcess_eval (monnaInt p x) ((s + u : ℝ≥0) : ℝ)
  have hs : Measurable fun ω ↦ jumpProcess (monnaInt p x) ω (s : ℝ) :=
    measurable_jumpProcess_eval (monnaInt p x) (s : ℝ)
  have hmk := congrArg (Measure.map fun (η : ℝ≥0 → I) (u : ℝ≥0) ↦ monnaIntInv p (η u))
    (markov_jumpProcess hw_nonneg hM hw_bdd hw_meas (monnaInt p x) s hA')
  rw [Measure.map_map hpush hfut,
    Measure.map_bind (jumpPathKernel hw_nonneg hM hw_bdd hw_meas).measurable.aemeasurable
      hpush.aemeasurable] at hmk
  dsimp only [pullbackJumpLaw]
  rw [show (fun ω (u : ℝ≥0) ↦ pullbackJumpProcess p x ω ((s + u : ℝ≥0) : ℝ)) =
      (fun (η : ℝ≥0 → I) (u : ℝ≥0) ↦ monnaIntInv p (η u)) ∘
        (fun ω (u : ℝ≥0) ↦ jumpProcess (monnaInt p x) ω ((s + u : ℝ≥0) : ℝ)) from rfl,
    hmk,
    show (fun ω ↦ pullbackJumpProcess p x ω (s : ℝ)) =
      monnaIntInv p ∘ (fun ω ↦ jumpProcess (monnaInt p x) ω (s : ℝ)) from rfl,
    ← Measure.map_map (measurable_monnaIntInv p) hs,
    Measure.bind_map (measurable_monnaIntInv p).aemeasurable
      (pullbackJumpPathKernel p hw_nonneg hM hw_bdd hw_meas).measurable.aemeasurable]
  congr 1; funext y
  rw [pullbackJumpPathKernel_def, Kernel.comap_apply, monnaInt_monnaIntInv,
    Kernel.map_apply _ hpush]

/-- **Continuous-time strong Markov property of `pullbackJumpProcess` on $\mathbb{Z}_p$**
(Theorem 3.2 Part 2): for any stopping time `τ : Ω → WithTop ℝ≥0` of
`(pullbackJumpFiltration p x).rightCont` and `A ∈ ℱ_τ`, the shifted post-`τ` trajectory
`u ↦ X^*_{τ + u}` on `A ∩ {τ < ∞}` has conditional law `pullbackJumpPathKernel` restarted
from `X^*_τ`. -/
theorem strongMarkov_pullbackJumpProcess (x : ℤ_[p])
    {τ : (ℕ → I) × (ℕ → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (pullbackJumpFiltration p x).rightCont τ)
    {A : Set ((ℕ → I) × (ℕ → ℝ))} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω (u : ℝ≥0) ↦ pullbackJumpProcess p x ω (((τ ω).untopA + u : ℝ≥0) : ℝ)) =
      (((pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω ↦ pullbackJumpProcess p x ω ((τ ω).untopA : ℝ))).bind
        (pullbackJumpPathKernel p hw_nonneg hM hw_bdd hw_meas) := by
  have hrc : (pullbackJumpFiltration p x).rightCont = (jumpFiltration (monnaInt p x)).rightCont :=
    congrArg Filtration.rightCont (pullbackJumpFiltration_eq_jumpFiltration p x)
  have hτ' : IsStoppingTime (jumpFiltration (monnaInt p x)).rightCont τ := fun t ↦ by
    rw [← hrc]; exact hτ t
  have hA' : MeasurableSet[hτ'.measurableSpace] A := ⟨hrc ▸ hA.1, fun t ↦ hrc ▸ hA.2 t⟩
  have hpush : Measurable fun (η : ℝ≥0 → I) (u : ℝ≥0) ↦ monnaIntInv p (η u) :=
    measurable_pi_iff.mpr fun u ↦ (measurable_monnaIntInv p).comp (measurable_pi_apply u)
  have hτfin : Measurable fun ω ↦ (τ ω).untopA := hτ.measurable'.untopA
  have hfut : Measurable fun ω (u : ℝ≥0) ↦
      jumpProcess (monnaInt p x) ω (((τ ω).untopA + u : ℝ≥0) : ℝ) :=
    measurable_pi_iff.mpr fun u ↦
      measurable_jumpProcess_time (hτfin.add measurable_const) (monnaInt p x)
  have hcur : Measurable fun ω ↦ jumpProcess (monnaInt p x) ω ((τ ω).untopA : ℝ) :=
    measurable_jumpProcess_time hτfin (monnaInt p x)
  have hsm := congrArg (Measure.map fun (η : ℝ≥0 → I) (u : ℝ≥0) ↦ monnaIntInv p (η u))
    (strongMarkov_jumpProcess hw_nonneg hM hw_bdd hw_meas (monnaInt p x) hτ' hA')
  rw [Measure.map_map hpush hfut,
    Measure.map_bind (jumpPathKernel hw_nonneg hM hw_bdd hw_meas).measurable.aemeasurable
      hpush.aemeasurable] at hsm
  dsimp only [pullbackJumpLaw]
  rw [show (fun ω (u : ℝ≥0) ↦ pullbackJumpProcess p x ω (((τ ω).untopA + u : ℝ≥0) : ℝ)) =
      (fun (η : ℝ≥0 → I) (u : ℝ≥0) ↦ monnaIntInv p (η u)) ∘
        (fun ω (u : ℝ≥0) ↦ jumpProcess (monnaInt p x) ω (((τ ω).untopA + u : ℝ≥0) : ℝ)) from rfl,
    hsm,
    show (fun ω ↦ pullbackJumpProcess p x ω ((τ ω).untopA : ℝ)) =
      monnaIntInv p ∘ (fun ω ↦ jumpProcess (monnaInt p x) ω ((τ ω).untopA : ℝ)) from rfl,
    ← Measure.map_map (measurable_monnaIntInv p) hcur,
    Measure.bind_map (measurable_monnaIntInv p).aemeasurable
      (pullbackJumpPathKernel p hw_nonneg hM hw_bdd hw_meas).measurable.aemeasurable]
  congr 1; funext y
  rw [pullbackJumpPathKernel_def, Kernel.comap_apply, monnaInt_monnaIntInv,
    Kernel.map_apply _ hpush]

/-- Continuous-time strong Markov property with respect to the natural filtration
`pullbackJumpFiltration p x` itself. -/
theorem strongMarkov_pullbackJumpProcess_of_natural (x : ℤ_[p])
    {τ : (ℕ → I) × (ℕ → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (pullbackJumpFiltration p x) τ)
    {A : Set ((ℕ → I) × (ℕ → ℝ))} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω (u : ℝ≥0) ↦ pullbackJumpProcess p x ω (((τ ω).untopA + u : ℝ≥0) : ℝ)) =
      (((pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω ↦ pullbackJumpProcess p x ω ((τ ω).untopA : ℝ))).bind
        (pullbackJumpPathKernel p hw_nonneg hM hw_bdd hw_meas) := by
  have hτ_rc : IsStoppingTime (pullbackJumpFiltration p x).rightCont τ := fun t ↦
    (pullbackJumpFiltration p x).le_rightCont t _ (hτ t)
  have hA_rc : MeasurableSet[hτ_rc.measurableSpace] A :=
    ⟨(iSup_mono (pullbackJumpFiltration p x).le_rightCont) A hA.1,
      fun t ↦ (pullbackJumpFiltration p x).le_rightCont t _ (hA.2 t)⟩
  exact strongMarkov_pullbackJumpProcess p hw_nonneg hM hw_bdd hw_meas x hτ_rc hA_rc

/-- Strong Markov property of the embedded pull-back jump chain on $\mathbb{Z}_p$. -/
theorem strongMarkov_pullbackJumpChain (x : ℤ_[p])
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → I) × (ℕ → ℝ)))}
    (hℱ : ∀ n, ℱ n ≤ MeasurableSpace.comap
      (fun (ω : (ℕ → I) × (ℕ → ℝ)) (i : Fin (n + 1)) ↦ monnaIntInv p (ω.1 i.1)) inferInstance)
    {τ : (ℕ → I) × (ℕ → ℝ) → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {A : Set ((ℕ → I) × (ℕ → ℝ))} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (stoppedValue (processShift (fun n (ω : (ℕ → I) × (ℕ → ℝ)) ↦ monnaIntInv p (ω.1 n))) τ) =
      (markovChainLaw
        (((pullbackJumpLaw p hw_nonneg hM hw_bdd hw_meas x).restrict
            (A ∩ {ω | τ ω ≠ ⊤})).map
          (stoppedValue (fun n (ω : (ℕ → I) × (ℕ → ℝ)) ↦ ω.1 n) τ))
        (uniformizedKernel hw_nonneg hM hw_bdd hw_meas)).map
          (fun η n ↦ monnaIntInv p (η n)) := by
  have hℱ' : ∀ n, ℱ n ≤ MeasurableSpace.comap
      (fun (ω : (ℕ → I) × (ℕ → ℝ)) (i : Fin (n + 1)) ↦ ω.1 i.1) inferInstance := fun n ↦ by
    refine (hℱ n).trans ?_
    have hm : Measurable (fun (g : Fin (n + 1) → I) (i : Fin (n + 1)) ↦ monnaIntInv p (g i)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_monnaIntInv p).comp (measurable_pi_apply i)
    rw [show (fun (ω : (ℕ → I) × (ℕ → ℝ)) (i : Fin (n + 1)) ↦ monnaIntInv p (ω.1 i.1)) =
        (fun g i ↦ monnaIntInv p (g i)) ∘ (fun ω i ↦ ω.1 i.1) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  have hsm := strongMarkov_jumpChain hw_nonneg hM hw_bdd hw_meas (monnaInt p x) hℱ' hτ hA
  have hmeas_push : Measurable (fun (η : ℕ → I) (n : ℕ) ↦ monnaIntInv p (η n)) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_monnaIntInv p).comp (measurable_pi_apply n)
  have hmeas_shift : Measurable (stoppedValue
      (processShift (fun n (ω : (ℕ → I) × (ℕ → ℝ)) ↦ ω.1 n)) τ) :=
    measurable_stoppedValue_of_countable
      (fun n ↦ measurable_processShift fun k ↦ (measurable_pi_apply (n + k)).comp measurable_fst)
      hτ.measurable'
  have hstop : stoppedValue
      (processShift (fun n (ω : (ℕ → I) × (ℕ → ℝ)) ↦ monnaIntInv p (ω.1 n))) τ =
      (fun (η : ℕ → I) (n : ℕ) ↦ monnaIntInv p (η n)) ∘
        stoppedValue (processShift (fun n (ω : (ℕ → I) × (ℕ → ℝ)) ↦ ω.1 n)) τ := by
    ext ω k
    simp only [stoppedValue, Function.comp_apply, processShift_apply]
  dsimp only [pullbackJumpLaw]
  rw [hstop, ← Measure.map_map hmeas_push hmeas_shift]
  exact congrArg (Measure.map _) hsm

end PullbackMarkovProcess

section PadicPullbackProcess

variable (p : ℕ) [Fact p.Prime]

/-- Non-negativity of `padicMonnaKernel p f` inherited from non-negativity of `f` on `[0, 1]`. -/
lemma padicMonnaKernel_nonneg (f : ℝ → ℝ) (hf : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f r) (x y : I) :
    0 ≤ padicMonnaKernel p f (x, y) := by
  rw [padicMonnaKernel_apply]; exact hf _ ⟨norm_nonneg _, PadicInt.norm_le_one _⟩

/-- Global bound on `padicMonnaKernel p f` inherited from a bound on `f` on `[0, 1]`. -/
lemma padicMonnaKernel_bdd (f : ℝ → ℝ) {M : ℝ} (hf : ∀ r ∈ Set.Icc (0 : ℝ) 1, |f r| ≤ M)
    (x y : I) : |padicMonnaKernel p f (x, y)| ≤ M := by
  rw [padicMonnaKernel_apply]; exact hf _ ⟨norm_nonneg _, PadicInt.norm_le_one _⟩

/-- Any function `f : ℝ → ℝ` bounded on `[0, 1]` satisfies the weighted radial summability
condition for `padicKernelOpLp` and `monnaKernelOpLp`. -/
lemma summable_of_bdd_padic (f : ℝ → ℝ) {M : ℝ} (hf_bdd : ∀ r ∈ Set.Icc (0 : ℝ) 1, |f r| ≤ M) :
    Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |f ((p : ℝ) ^ (-(k : ℤ)))| := by
  have hp_mem (k : ℕ) : ((p : ℝ) ^ k)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (hp1_pull p).le)⟩
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have hgeom : Summable fun k : ℕ ↦ M * ((p : ℝ)⁻¹) ^ k :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr (hp0_pull p).le)
      (inv_lt_one_of_one_lt₀ (hp1_pull p))).mul_left M
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  rw [zpow_neg, zpow_natCast, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hf_bdd _ (hp_mem k))
    (inv_nonneg.mpr (pow_nonneg (hp0_pull p).le k))).trans_eq (by rw [← inv_pow])

/-- Semigroup compatibility for `D_f`: for any radial kernel `f` nonnegative and bounded on
`[0, 1]` and bounded measurable real observable `g`, `exp (t • monnaKernelOpLp p f _) u` equals
`x ↦ ∫ y, g y ∂(transitionProbMeas (padicMonnaKernel p f) t x)` almost everywhere on `[0, 1]`. -/
theorem exp_monnaKernelOpLp_ae_eq_transitionProbMeas (f : ℝ → ℝ) {M C : ℝ}
    (hf_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f r) (hM : 0 < M)
    (hf_bdd : ∀ r ∈ Set.Icc (0 : ℝ) 1, |f r| ≤ M)
    (g : I → ℝ) (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ C)
    (u : Lp ℂ 2 (volume : Measure I)) (hu : (u : I → ℂ) =ᵐ[volume] fun y : I ↦ (g y : ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • monnaKernelOpLp p f (summable_of_bdd_padic p f hf_bdd)) u :
        I → ℂ) =ᵐ[volume]
      fun x : I ↦
        ((∫ y : I, g y ∂(transitionProbMeas (padicMonnaKernel_nonneg p f hf_nonneg) hM
          (padicMonnaKernel_bdd p f hf_bdd) (measurable_padicMonnaKernel p f) t x) : ℝ) : ℂ) := by
  rw [monnaKernelOpLp_eq_kernelOpLpCLM p f hf_bdd (summable_of_bdd_padic p f hf_bdd)]
  exact exp_kernelOpLpCLM_ae_eq_transitionProbMeas (padicMonnaKernel_nonneg p f hf_nonneg) hM
    (padicMonnaKernel_bdd p f hf_bdd) (measurable_padicMonnaKernel p f)
    g hg_meas hg_bdd u hu ht

/-- **Theorem 3.2 (Semigroup–process compatibility on $\mathbb{Z}_p$)**: for any radial kernel `f`
nonnegative and bounded on `[0, 1]` and bounded measurable `G : ℤ_[p] → ℝ`, the $p$-adic semigroup
`exp (t • padicKernelOpLp p f _) v` agrees almost everywhere with integration against
`pullbackTransitionProb` for `padicMonnaKernel p f`. -/
theorem exp_padicKernelOpLp_ae_eq_pullbackTransitionProb (f : ℝ → ℝ) {M C : ℝ}
    (hf_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f r) (hM : 0 < M)
    (hf_bdd : ∀ r ∈ Set.Icc (0 : ℝ) 1, |f r| ≤ M)
    (G : ℤ_[p] → ℝ) (hG_meas : Measurable G) (hG_bdd : ∀ z, |G z| ≤ C)
    (v : Lp ℂ 2 (padicIntHaar p)) (hv : (v : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p] fun z ↦ (G z : ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • padicKernelOpLp p f (summable_of_bdd_padic p f hf_bdd)) v :
        ℤ_[p] → ℂ) =ᵐ[padicIntHaar p]
      fun z : ℤ_[p] ↦
        ((∫ w : ℤ_[p], G w ∂(pullbackTransitionProb p (padicMonnaKernel_nonneg p f hf_nonneg) hM
          (padicMonnaKernel_bdd p f hf_bdd) (measurable_padicMonnaKernel p f) t z) : ℝ) : ℂ) := by
  let hf := summable_of_bdd_padic p f hf_bdd
  let u : Lp ℂ 2 (volume : Measure I) := (monnaPullbackLIE p).symm v
  have hsymm : (u : I → ℂ) =ᵐ[volume] (v : ℤ_[p] → ℂ) ∘ monnaIntInv p :=
    monnaPullbackLIE_symm_coeFn p v
  have hu : (u : I → ℂ) =ᵐ[volume] fun y : I ↦ ((G (monnaIntInv p y) : ℝ) : ℂ) :=
    hsymm.trans ((measurePreserving_monnaIntInv p).quasiMeasurePreserving.ae_eq_comp hv)
  have hexp_u := exp_monnaKernelOpLp_ae_eq_transitionProbMeas p f hf_nonneg hM hf_bdd
    (G ∘ monnaIntInv p) (hG_meas.comp (measurable_monnaIntInv p)) (fun y ↦ hG_bdd _) u hu ht
  have hconj : NormedSpace.exp (t • padicKernelOpLp p f hf) v =
      monnaPullbackLIE p (NormedSpace.exp (t • monnaKernelOpLp p f hf) u) := by
    have h := congrArg (fun L ↦ (monnaPullbackLIE p) (L u))
      (exp_monnaKernelOpLp_eq_conj p f hf t)
    simpa [u] using h.symm
  have hm : ((monnaPullbackLIE p (NormedSpace.exp (t • monnaKernelOpLp p f hf) u) :
        ℤ_[p] → ℂ)) =ᵐ[padicIntHaar p]
      (NormedSpace.exp (t • monnaKernelOpLp p f hf) u : I → ℂ) ∘ monnaInt p :=
    monnaPullbackLIE_coeFn p (NormedSpace.exp (t • monnaKernelOpLp p f hf) u)
  have hexp_z := (measurePreserving_monnaInt p).quasiMeasurePreserving.ae_eq_comp hexp_u
  filter_upwards [hm, hexp_z] with z hmz hcz
  rw [hconj, hmz, hcz, Function.comp_apply,
    pullbackTransitionProb_def p (padicMonnaKernel_nonneg p f hf_nonneg) hM
      (padicMonnaKernel_bdd p f hf_bdd) (measurable_padicMonnaKernel p f) t z,
    integral_map (measurable_monnaIntInv p).aemeasurable hG_meas.aestronglyMeasurable]
  rfl

/-- **Theorem 3.2 (Part 2, instantiated for `D_f = padicMonnaKernel p f`)**: continuous-time
strong Markov property and collision-free Borel transport of `pullbackJumpProcess` associated
to any radial kernel `f : ℝ → ℝ` nonnegative and bounded on `[0, 1]`. -/
theorem padicPullback_theorem3_2 (f : ℝ → ℝ) {M : ℝ}
    (hf_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f r) (hM : 0 < M)
    (hf_bdd : ∀ r ∈ Set.Icc (0 : ℝ) 1, |f r| ≤ M) (x : ℤ_[p]) :
    (∀ ω : (ℕ → I) × (ℕ → ℝ), IsCadlag (pullbackJumpProcess p x ω)) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ {B : Set ℤ_[p]}, MeasurableSet B →
        Disjoint B (monnaIntCollisionSet p) →
        pullbackTransitionProb p (padicMonnaKernel_nonneg p f hf_nonneg) hM
          (padicMonnaKernel_bdd p f hf_bdd) (measurable_padicMonnaKernel p f) t x B =
        transitionProbMeas (padicMonnaKernel_nonneg p f hf_nonneg) hM
          (padicMonnaKernel_bdd p f hf_bdd) (measurable_padicMonnaKernel p f)
          t (monnaInt p x) (monnaInt p '' B)) ∧
      (∀ {τ : (ℕ → I) × (ℕ → ℝ) → WithTop ℝ≥0}
        (hτ : IsStoppingTime (pullbackJumpFiltration p x).rightCont τ)
        {A : Set ((ℕ → I) × (ℕ → ℝ))}, MeasurableSet[hτ.measurableSpace] A →
        ((pullbackJumpLaw p (padicMonnaKernel_nonneg p f hf_nonneg) hM
            (padicMonnaKernel_bdd p f hf_bdd) (measurable_padicMonnaKernel p f) x).restrict
            (A ∩ {ω | τ ω ≠ ⊤})).map
            (fun ω (u : ℝ≥0) ↦ pullbackJumpProcess p x ω (((τ ω).untopA + u : ℝ≥0) : ℝ)) =
          (((pullbackJumpLaw p (padicMonnaKernel_nonneg p f hf_nonneg) hM
              (padicMonnaKernel_bdd p f hf_bdd) (measurable_padicMonnaKernel p f) x).restrict
              (A ∩ {ω | τ ω ≠ ⊤})).map
            (fun ω ↦ pullbackJumpProcess p x ω ((τ ω).untopA : ℝ))).bind
            (pullbackJumpPathKernel p (padicMonnaKernel_nonneg p f hf_nonneg) hM
              (padicMonnaKernel_bdd p f hf_bdd) (measurable_padicMonnaKernel p f))) :=
  ⟨fun ω ↦ isCadlag_pullbackJumpProcess p x ω,
    fun t _ {_B} hB hdisj ↦ pullbackTransitionProb_apply_eq_image p
      (padicMonnaKernel_nonneg p f hf_nonneg) hM (padicMonnaKernel_bdd p f hf_bdd)
      (measurable_padicMonnaKernel p f) t x hB hdisj,
    fun {_τ} hτ {_A} hA ↦ strongMarkov_pullbackJumpProcess p
      (padicMonnaKernel_nonneg p f hf_nonneg) hM (padicMonnaKernel_bdd p f hf_bdd)
      (measurable_padicMonnaKernel p f) x hτ hA⟩

end PadicPullbackProcess

end

end Papers.arxiv_2608_02103
