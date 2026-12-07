module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Ergodic.MarkovErgodic
public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import TauCeti.MeasureTheory.Constructions.CylinderApproximation
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Markov Tail Extension, Total-Variation Limit, and Ergodic Transfer

Abstract Markov-chain and total-variation convergence toolkit supporting the dynamic proof
of cokernel universality for random matrices over finite local rings
(`ErgodicUniversalityFinal.tex`, Section 2):

1. **Markov tail extension and total-variation contraction**: `splicePrefixTail`,
   `extendMarkovKernel`, `extendMarkovPrefix`, `extendMarkovLaw`, `oneStepMarkovKernel`,
   `oneStepMarkovPrefix`, together with data-processing contraction
   (`probTvDist_extendMarkovPrefix_le`, `probTvDist_extendMarkovLaw_le`), prefix preservation
   (`map_prefixProj_extendMarkovPrefix`, `map_prefixProj_extendMarkovLaw_of_le`), one-step
   Markov consistency (`extendMarkovPrefix_oneStepMarkovPrefix`), tail-shift identification
   (`map_shift_iterate_extendMarkovPrefix`, `map_shift_iterate_extendMarkovLaw`), and time-`i`
   marginal formulas (`map_eval_extendMarkovLaw_of_le`).
2. **Aperiodic irreducible Markov-chain TV convergence and Cesàro ergodic limits**: period-one
   criterion from a positive diagonal entry (`isAperiodic_of_exists_pos_apply_singleton`),
   total-variation mixing (`tendsto_probTvDist_pow_comp_of_isAperiodic`,
   `tendsto_probTvDist_pow_comp_of_exists_pos_diag`, `tendsto_pow_apply_singleton_of_aperiodic`),
   absolute continuity of path laws (`markovChainLaw_absolutelyContinuous_of_isIrreducible`), and
   almost-sure `1`-indexed Cesàro ergodic limits from arbitrary initial laws
   (`ae_tendsto_cesaro_succ_markovChainLaw`, `extendMarkovLaw_cesaroEvent_eq_one`).
3. **Cauchy-in-TV and cylinder-agreement limit theorem with transfer corollaries**: geometric
   telescoping and cylinder approximation yielding explicit geometric total-variation convergence
   (`probTvDist_le_of_cauchy_and_cylinder_agree`,
   `tendsto_probTvDist_of_cauchy_and_cylinder_agree`, `tendsto_probTvDist_extendMarkovLaw`),
   together with marginal TV transfer and almost-sure Cesàro transfer
   (`tendsto_probTvDist_map_eval_of_tendsto_probTvDist`, `tendsto_map_eval_of_markov_approx`,
   `ae_mem_of_tendsto_probTvDist`, `ae_tendsto_cesaro_succ_of_markov_approx`).
4. **Nontrivial witness on `Bool`**: explicit verification of joint hypothesis satisfiability for
   a non-Markov path law approximated geometrically in `probTvDist` by its Markov tail extensions.

## Main declarations

* `Papers.arxiv_2609_10894.extendMarkovKernel`, `Papers.arxiv_2609_10894.extendMarkovPrefix`,
  `Papers.arxiv_2609_10894.extendMarkovLaw`, `Papers.arxiv_2609_10894.oneStepMarkovPrefix`,
  `Papers.arxiv_2609_10894.probTvDist_extendMarkovPrefix_le`,
  `Papers.arxiv_2609_10894.probTvDist_extendMarkovLaw_le`,
  `Papers.arxiv_2609_10894.extendMarkovPrefix_oneStepMarkovPrefix`.
* `Papers.arxiv_2609_10894.isAperiodic_of_exists_pos_apply_singleton`,
  `Papers.arxiv_2609_10894.tendsto_probTvDist_pow_comp_of_isAperiodic`,
  `Papers.arxiv_2609_10894.tendsto_probTvDist_pow_comp_of_exists_pos_diag`,
  `Papers.arxiv_2609_10894.ae_tendsto_cesaro_succ_markovChainLaw`,
  `Papers.arxiv_2609_10894.extendMarkovLaw_cesaroEvent_eq_one`.
* `Papers.arxiv_2609_10894.probTvDist_le_of_cauchy_and_cylinder_agree`,
  `Papers.arxiv_2609_10894.tendsto_probTvDist_of_cauchy_and_cylinder_agree`,
  `Papers.arxiv_2609_10894.tendsto_probTvDist_extendMarkovLaw`,
  `Papers.arxiv_2609_10894.tendsto_map_eval_of_markov_approx`,
  `Papers.arxiv_2609_10894.ae_tendsto_cesaro_succ_of_markov_approx`.

## Source correspondence

* `ErgodicUniversalityFinal.tex` (`arXiv:2609.10894v1`), Section 2:
  * Lemma 1 (lines 256–283) and Equation (2.3) (lines 308–313): `oneStepMarkovPrefix`,
    `extendMarkovLaw`, `probTvDist_extendMarkovPrefix_le`, `extendMarkovPrefix_oneStepMarkovPrefix`,
    `probTvDist_extendMarkovLaw_succ_le`.
  * Theorem 2 / Equation (2.4) (lines 316–323): `probTvDist_le_of_cauchy_and_cylinder_agree`,
    `tendsto_probTvDist_of_cauchy_and_cylinder_agree`, `tendsto_probTvDist_extendMarkovLaw`.
  * Section 2.1 Corollaries (marginal TV convergence and almost-sure ergodic averages):
    `tendsto_probTvDist_pow_comp_of_exists_pos_diag`,
    `tendsto_probTvDist_map_eval_of_tendsto_probTvDist`, `tendsto_map_eval_of_markov_approx`,
    `ae_mem_of_tendsto_probTvDist`, `ae_tendsto_cesaro_succ_of_markov_approx`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology BigOperators symmDiff

namespace Papers.arxiv_2609_10894

/-! ### 1. Markov tail extension and total-variation contraction -/

section TailExtension

variable {S : Type*}

/-- Glue a length-`(n + 1)` prefix `p.1 : Fin (n + 1) → S` and a tail trajectory `p.2 : ℕ → S`
into a path `ℕ → S` agreeing with `p.1` on `{0, …, n}` and taking `p.2 (k - n)` for `k ≥ n + 1`.
When `p.2 0 = p.1 (Fin.last n)`, it also satisfies `splicePrefixTail n p (k + n) = p.2 k` for all
`k : ℕ`. -/
@[expose]
def splicePrefixTail (n : ℕ) (p : (Fin (n + 1) → S) × (ℕ → S)) (k : ℕ) : S :=
  if h : k < n + 1 then p.1 ⟨k, h⟩ else p.2 (k - n)

/-- Definitional unfolding of `splicePrefixTail`. -/
theorem splicePrefixTail_def (n : ℕ) (p : (Fin (n + 1) → S) × (ℕ → S)) :
    splicePrefixTail n p = fun k ↦ if h : k < n + 1 then p.1 ⟨k, h⟩ else p.2 (k - n) :=
  rfl

/-- Evaluation of `splicePrefixTail` on prefix coordinates `k < n + 1`. -/
@[simp, grind =]
theorem splicePrefixTail_apply_lt {n k : ℕ} (hk : k < n + 1) (w : Fin (n + 1) → S)
    (t : ℕ → S) :
    splicePrefixTail n (w, t) k = w ⟨k, hk⟩ := by
  simp [splicePrefixTail_def, hk]

/-- Evaluation of `splicePrefixTail` on tail coordinates `n + 1 ≤ k`. -/
@[simp, grind =]
theorem splicePrefixTail_apply_ge {n k : ℕ} (hk : n + 1 ≤ k) (w : Fin (n + 1) → S)
    (t : ℕ → S) :
    splicePrefixTail n (w, t) k = t (k - n) := by
  simp [splicePrefixTail_def, Nat.not_lt.mpr hk]

variable [MeasurableSpace S]

/-- Measurability of `splicePrefixTail n`. -/
@[fun_prop]
theorem measurable_splicePrefixTail (n : ℕ) :
    Measurable (splicePrefixTail (S := S) n) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k < n + 1
  · have heq : (fun p : (Fin (n + 1) → S) × (ℕ → S) ↦ splicePrefixTail n p k) =
        fun p ↦ p.1 ⟨k, hk⟩ := by
      ext p; exact splicePrefixTail_apply_lt hk p.1 p.2
    rw [heq]; fun_prop
  · have heq : (fun p : (Fin (n + 1) → S) × (ℕ → S) ↦ splicePrefixTail n p k) =
        fun p ↦ p.2 (k - n) := by
      ext p; exact splicePrefixTail_apply_ge (Nat.not_lt.mp hk) p.1 p.2
    rw [heq]; fun_prop

/-- Markov kernel extending a finite prefix `w : Fin (n + 1) → S` into a full path `ℕ → S` by
running `κ` starting from the final prefix state `w (Fin.last n)`. -/
@[expose]
def extendMarkovKernel (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    Kernel (Fin (n + 1) → S) (ℕ → S) :=
  (Kernel.id ×ₖ
    κ.markovChainKernel.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
      (measurable_pi_apply (Fin.last n))).map (splicePrefixTail n)

/-- Definitional unfolding of `extendMarkovKernel`. -/
theorem extendMarkovKernel_def (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    extendMarkovKernel κ n =
      (Kernel.id ×ₖ
        κ.markovChainKernel.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).map (splicePrefixTail n) :=
  rfl

/-- `extendMarkovKernel κ n` is a Markov kernel. -/
instance instIsMarkovKernelExtendMarkovKernel (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (extendMarkovKernel κ n) := by
  rw [extendMarkovKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_splicePrefixTail n)

private lemma measurable_splicePrefixTail_mk (n : ℕ) (w : Fin (n + 1) → S) :
    Measurable (fun t : ℕ → S ↦ splicePrefixTail n (w, t)) :=
  (measurable_splicePrefixTail n).comp measurable_prodMk_left

/-- Pointwise evaluation of `extendMarkovKernel κ n` at a prefix `w : Fin (n + 1) → S`. -/
theorem extendMarkovKernel_apply (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ)
    (w : Fin (n + 1) → S) :
    extendMarkovKernel κ n w =
      (markovChainLaw (Measure.dirac (w (Fin.last n))) κ).map
        (fun t ↦ splicePrefixTail n (w, t)) := by
  rw [extendMarkovKernel_def, Kernel.map_apply _ (measurable_splicePrefixTail n), Kernel.prod_apply,
    Kernel.id_apply, Kernel.comap_apply, Kernel.markovChainKernel_apply, Measure.dirac_prod,
    Measure.map_map (measurable_splicePrefixTail n) measurable_prodMk_left]
  rfl

/-- Extend a `(n + 1)`-coordinate prefix law `μ : Measure (Fin (n + 1) → S)` to a full path-space
measure on `ℕ → S` via Markov transitions governed by `κ` from step `n` onward. -/
@[expose]
def extendMarkovPrefix (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) : Measure (ℕ → S) :=
  extendMarkovKernel κ n ∘ₘ μ

/-- Definitional unfolding of `extendMarkovPrefix`. -/
theorem extendMarkovPrefix_def (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) :
    extendMarkovPrefix κ μ = extendMarkovKernel κ n ∘ₘ μ :=
  rfl

/-- Finite-measure instance for `extendMarkovPrefix`. -/
instance instIsFiniteMeasureExtendMarkovPrefix (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (extendMarkovPrefix κ μ) := by
  rw [extendMarkovPrefix_def]; infer_instance

/-- Probability-measure instance for `extendMarkovPrefix`. -/
instance instIsProbabilityMeasureExtendMarkovPrefix (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (extendMarkovPrefix κ μ) := by
  rw [extendMarkovPrefix_def]; infer_instance

/-- Given a path-space measure `μ : Measure (ℕ → S)` and a horizon `n : ℕ`, replace the future
beyond time `n` by Markov transitions under `κ` started from coordinate `n`. -/
@[expose]
def extendMarkovLaw (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure (ℕ → S)) (n : ℕ) :
    Measure (ℕ → S) :=
  extendMarkovPrefix κ (μ.map (prefixProj S (n + 1)))

/-- Definitional unfolding of `extendMarkovLaw`. -/
theorem extendMarkovLaw_def (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure (ℕ → S)) (n : ℕ) :
    extendMarkovLaw κ μ n = extendMarkovPrefix κ (μ.map (prefixProj S (n + 1))) :=
  rfl

/-- Finite-measure instance for `extendMarkovLaw`. -/
instance instIsFiniteMeasureExtendMarkovLaw (κ : Kernel S S) [IsMarkovKernel κ]
    (μ : Measure (ℕ → S)) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (extendMarkovLaw κ μ n) := by
  rw [extendMarkovLaw_def]; infer_instance

/-- Probability-measure instance for `extendMarkovLaw`. -/
instance instIsProbabilityMeasureExtendMarkovLaw (κ : Kernel S S) [IsMarkovKernel κ]
    (μ : Measure (ℕ → S)) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (extendMarkovLaw κ μ n) := by
  rw [extendMarkovLaw_def]; infer_instance

/-- Markov kernel extending a prefix `w : Fin (n + 1) → S` by one transition step of `κ` out of
`w (Fin.last n)` into `Fin (n + 2) → S`. -/
@[expose]
def oneStepMarkovKernel (κ : Kernel S S) (n : ℕ) :
    Kernel (Fin (n + 1) → S) (Fin (n + 2) → S) :=
  (Kernel.id ×ₖ
    κ.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
      (measurable_pi_apply (Fin.last n))).map
    (fun p : (Fin (n + 1) → S) × S ↦ Fin.snoc p.1 p.2)

/-- Definitional unfolding of `oneStepMarkovKernel`. -/
theorem oneStepMarkovKernel_def (κ : Kernel S S) (n : ℕ) :
    oneStepMarkovKernel κ n =
      (Kernel.id ×ₖ
        κ.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).map
        (fun p : (Fin (n + 1) → S) × S ↦ Fin.snoc p.1 p.2) :=
  rfl

private lemma measurable_snoc_pair (n : ℕ) :
    Measurable (fun p : (Fin (n + 1) → S) × S ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → S)) :=
  measurable_pi_iff.mpr fun i ↦
    Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
      (fun j ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i

/-- `oneStepMarkovKernel κ n` is a Markov kernel. -/
instance instIsMarkovKernelOneStepMarkovKernel (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (oneStepMarkovKernel κ n) := by
  rw [oneStepMarkovKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_snoc_pair n)

/-- Pointwise evaluation of `oneStepMarkovKernel κ n`. -/
theorem oneStepMarkovKernel_apply (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ)
    (w : Fin (n + 1) → S) :
    oneStepMarkovKernel κ n w = (κ (w (Fin.last n))).map (fun y ↦ Fin.snoc w y) := by
  rw [oneStepMarkovKernel_def, Kernel.map_apply _ (measurable_snoc_pair n), Kernel.prod_apply,
    Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (measurable_snoc_pair n) measurable_prodMk_left]
  rfl

/-- Extend a `(n + 1)`-coordinate prefix law `μ` by one `κ`-transition step to `Fin (n + 2) → S`. -/
@[expose]
def oneStepMarkovPrefix (κ : Kernel S S) {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) : Measure (Fin (n + 2) → S) :=
  oneStepMarkovKernel κ n ∘ₘ μ

/-- Definitional unfolding of `oneStepMarkovPrefix`. -/
theorem oneStepMarkovPrefix_def (κ : Kernel S S) {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) :
    oneStepMarkovPrefix κ μ = oneStepMarkovKernel κ n ∘ₘ μ :=
  rfl

/-- Finite-measure instance for `oneStepMarkovPrefix`. -/
instance instIsFiniteMeasureOneStepMarkovPrefix (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (oneStepMarkovPrefix κ μ) := by
  rw [oneStepMarkovPrefix_def]; infer_instance

/-- Probability-measure instance for `oneStepMarkovPrefix`. -/
instance instIsProbabilityMeasureOneStepMarkovPrefix (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (oneStepMarkovPrefix κ μ) := by
  rw [oneStepMarkovPrefix_def]; infer_instance

/-- Composition-product representation of `oneStepMarkovPrefix` for s-finite prefix laws. -/
theorem oneStepMarkovPrefix_eq_compProd (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) [SFinite μ] :
    oneStepMarkovPrefix κ μ =
      (μ ⊗ₘ κ.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))).map
        (fun p : (Fin (n + 1) → S) × S ↦ Fin.snoc p.1 p.2) := by
  rw [oneStepMarkovPrefix_def, oneStepMarkovKernel_def,
    ← Measure.map_comp _ _ (measurable_snoc_pair n), ← Measure.compProd_eq_comp_prod]

/-- **Total-variation non-expansiveness for `extendMarkovPrefix` (`tvDist` form)**. -/
theorem tvDist_extendMarkovPrefix_le (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ ν : Measure (Fin (n + 1) → S)) [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) :
    tvDist (extendMarkovPrefix κ μ) (extendMarkovPrefix κ ν) ≤ tvDist μ ν :=
  tvDist_comp_le (extendMarkovKernel κ n) h

/-- **Total-variation non-expansiveness for `extendMarkovPrefix` (`probTvDist` form)**:
extending two finite equal-mass prefix laws by a common Markov kernel does not increase
normalized total-variation distance. -/
theorem probTvDist_extendMarkovPrefix_le (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ ν : Measure (Fin (n + 1) → S)) [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) :
    probTvDist (extendMarkovPrefix κ μ) (extendMarkovPrefix κ ν) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_extendMarkovPrefix_le κ μ ν h) (by norm_num)

/-- Prefix-projected data-processing bound for `extendMarkovLaw`. -/
theorem probTvDist_extendMarkovLaw_le_prefix (κ : Kernel S S) [IsMarkovKernel κ]
    (μ ν : Measure (ℕ → S)) [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) (n : ℕ) :
    probTvDist (extendMarkovLaw κ μ n) (extendMarkovLaw κ ν n) ≤
      probTvDist (μ.map (prefixProj S (n + 1))) (ν.map (prefixProj S (n + 1))) := by
  rw [extendMarkovLaw_def, extendMarkovLaw_def]
  refine probTvDist_extendMarkovPrefix_le κ _ _ ?_
  rwa [Measure.map_apply (measurable_prefixProj (n + 1)) MeasurableSet.univ,
    Measure.map_apply (measurable_prefixProj (n + 1)) MeasurableSet.univ, Set.preimage_univ]

/-- **Total-variation non-expansiveness for `extendMarkovLaw` (`probTvDist` form)**. -/
theorem probTvDist_extendMarkovLaw_le (κ : Kernel S S) [IsMarkovKernel κ]
    (μ ν : Measure (ℕ → S)) [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) (n : ℕ) :
    probTvDist (extendMarkovLaw κ μ n) (extendMarkovLaw κ ν n) ≤ probTvDist μ ν :=
  (probTvDist_extendMarkovLaw_le_prefix κ μ ν h n).trans
    (probTvDist_map_le (measurable_prefixProj (n + 1)) μ ν)

/-- Projecting `extendMarkovKernel κ n` onto the first `n + 1` coordinates recovers the identity
kernel. -/
theorem map_prefixProj_extendMarkovKernel (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    (extendMarkovKernel κ n).map (prefixProj S (n + 1)) = Kernel.id := by
  ext w s hs
  rw [Kernel.map_apply' _ (measurable_prefixProj (n + 1)) w hs, extendMarkovKernel_apply,
    Measure.map_apply (measurable_splicePrefixTail_mk n w)
      (hs.preimage (measurable_prefixProj (n + 1))), Kernel.id_apply,
    Measure.dirac_apply' _ hs, Set.preimage_preimage]
  have hconst : (fun t : ℕ → S ↦ prefixProj S (n + 1) (splicePrefixTail n (w, t))) =
      fun _ ↦ w := by
    funext t; ext i; exact splicePrefixTail_apply_lt i.isLt w t
  change markovChainLaw (Measure.dirac (w (Fin.last n))) κ
      ((fun t ↦ prefixProj S (n + 1) (splicePrefixTail n (w, t))) ⁻¹' s) = _
  rw [hconst]
  by_cases hw : w ∈ s <;> simp [hw]

/-- **Prefix preservation for `extendMarkovPrefix`**: projecting `extendMarkovPrefix κ μ` to the
first `n + 1` coordinates recovers `μ`. -/
@[simp]
theorem map_prefixProj_extendMarkovPrefix (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) :
    (extendMarkovPrefix κ μ).map (prefixProj S (n + 1)) = μ := by
  rw [extendMarkovPrefix_def, Measure.map_comp _ _ (measurable_prefixProj (n + 1)),
    map_prefixProj_extendMarkovKernel, Measure.id_comp]

/-- **Prefix agreement for `extendMarkovLaw`**: for every `m ≤ n + 1`, `extendMarkovLaw κ μ n`
agrees with `μ` on the first `m` coordinates. -/
theorem map_prefixProj_extendMarkovLaw_of_le (κ : Kernel S S) [IsMarkovKernel κ]
    (μ : Measure (ℕ → S)) {m n : ℕ} (hmn : m ≤ n + 1) :
    (extendMarkovLaw κ μ n).map (prefixProj S m) = μ.map (prefixProj S m) := by
  let cut : (Fin (n + 1) → S) → (Fin m → S) := fun w i ↦ w (Fin.castLE hmn i)
  have hcut : Measurable cut := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hcomp : prefixProj S m = cut ∘ prefixProj S (n + 1) := by
    funext ω i; simp [cut]
  rw [hcomp, ← Measure.map_map hcut (measurable_prefixProj (n + 1)),
    ← Measure.map_map hcut (measurable_prefixProj (n + 1)), extendMarkovLaw_def,
    map_prefixProj_extendMarkovPrefix]

/-- **Kernel tower consistency**: extending by one `κ`-step from time `n` to `n + 1` and then
applying `extendMarkovKernel κ (n + 1)` coincides with `extendMarkovKernel κ n`. -/
theorem extendMarkovKernel_comp_oneStepMarkovKernel (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    extendMarkovKernel κ (n + 1) ∘ₖ oneStepMarkovKernel κ n = extendMarkovKernel κ n := by
  ext w s hs
  rw [Kernel.comp_apply' _ _ _ hs, extendMarkovKernel_apply, oneStepMarkovKernel_apply,
    Measure.map_apply (measurable_splicePrefixTail_mk n w) hs,
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_pi_iff.mpr fun i ↦
      Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_id)
        (fun j ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const) i)]
  have hx (y : S) : extendMarkovKernel κ (n + 1) (Fin.snoc w y) s =
      κ.markovChainKernel y ((fun t' ↦ splicePrefixTail (n + 1) (Fin.snoc w y, t')) ⁻¹' s) := by
    rw [extendMarkovKernel_apply,
      Measure.map_apply (measurable_splicePrefixTail_mk (n + 1) (Fin.snoc w y)) hs,
      Kernel.markovChainKernel_apply]
    simp [Fin.snoc_last]
  simp_rw [hx]
  set P := markovChainLaw (Measure.dirac (w (Fin.last n))) κ
  have hjoint : P.map (fun t ↦ (t 1, shift S t)) = κ (w (Fin.last n)) ⊗ₘ κ.markovChainKernel := by
    have hm := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
      (Measure.dirac (w (Fin.last n))) κ 1
    have hlast : Measurable (fun u : Fin 2 → S ↦ u (Fin.last 1)) :=
      measurable_pi_apply (Fin.last 1)
    have hmap := congrArg (Measure.map (Prod.map (fun u : Fin 2 → S ↦ u (Fin.last 1)) id)) hm
    have hpre : Measurable (fun t : ℕ → S ↦ fun i : Fin 2 ↦ t i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    rw [Measure.map_map (hlast.prodMap measurable_id) (hpre.prodMk (measurable_shift_iterate 1)),
      Measure.map_prodMap_compProd_comap _ _ hlast,
      Measure.map_map hlast hpre] at hmap
    have heval1 : (P.map (fun t : ℕ → S ↦ t 1)) = κ (w (Fin.last n)) := by
      have hev := Measure.markovChainLaw_map_eval (Measure.dirac (w (Fin.last n))) κ 1
      rwa [pow_one, Measure.dirac_bind κ.measurable] at hev
    simpa [P, Function.comp_def, heval1] using hmap
  have hm_gl : Measurable (fun p : S × (ℕ → S) ↦
      splicePrefixTail (n + 1) (Fin.snoc w p.1, p.2)) :=
    (measurable_splicePrefixTail (n + 1)).comp
      ((measurable_pi_iff.mpr fun i ↦
        Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_fst)
          (fun j ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const) i).prodMk
        measurable_snd)
  have hcomp_lhs :
      ∫⁻ y, κ.markovChainKernel y
        ((fun t' ↦ splicePrefixTail (n + 1) (Fin.snoc w y, t')) ⁻¹' s) ∂κ (w (Fin.last n)) =
      (κ (w (Fin.last n)) ⊗ₘ κ.markovChainKernel)
        ((fun p : S × (ℕ → S) ↦ splicePrefixTail (n + 1) (Fin.snoc w p.1, p.2)) ⁻¹' s) := by
    rw [Measure.compProd_apply (hs.preimage hm_gl)]
    refine lintegral_congr fun y ↦ congrArg (κ.markovChainKernel y) ?_
    ext t'
    simp [Set.mem_preimage]
  rw [hcomp_lhs, ← hjoint, Measure.map_apply ((measurable_pi_apply 1).prodMk measurable_shift)
    (hs.preimage hm_gl)]
  refine congrArg P ?_
  ext t
  simp only [Set.mem_preimage]
  suffices hpath : splicePrefixTail (n + 1) (Fin.snoc w (t 1), shift S t) =
      splicePrefixTail n (w, t) by rw [hpath]
  funext k
  rcases lt_trichotomy k (n + 1) with hk | rfl | hk
  · rw [splicePrefixTail_apply_lt (Nat.lt_succ_of_lt hk), splicePrefixTail_apply_lt hk,
      show (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (n + 2)) = Fin.castSucc ⟨k, hk⟩ from rfl,
      Fin.snoc_castSucc]
  · rw [splicePrefixTail_apply_lt (Nat.lt_succ_self (n + 1)),
      splicePrefixTail_apply_ge le_rfl, Nat.add_sub_cancel_left,
      show (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl,
      Fin.snoc_last]
  · rw [splicePrefixTail_apply_ge hk, splicePrefixTail_apply_ge (by omega : n + 1 ≤ k),
      shift_apply]
    congr 1
    omega

/-- **One-step Markov consistency for `extendMarkovPrefix`**: extending a prefix law by one
`κ`-step before extending the tail yields the same full path law. -/
theorem extendMarkovPrefix_oneStepMarkovPrefix (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) :
    extendMarkovPrefix κ (oneStepMarkovPrefix κ μ) = extendMarkovPrefix κ μ := by
  rw [extendMarkovPrefix_def, oneStepMarkovPrefix_def, Measure.comp_assoc,
    extendMarkovKernel_comp_oneStepMarkovKernel, ← extendMarkovPrefix_def]

/-- **Consecutive Markov-extension TV bound**: if the `(n + 2)`-step prefix law of `μ` is within
`ε` in `probTvDist` of its `(n + 1)`-step prefix extended by one `κ`-step, then
`probTvDist (extendMarkovLaw κ μ n) (extendMarkovLaw κ μ (n + 1)) ≤ ε`. -/
theorem probTvDist_extendMarkovLaw_succ_le (κ : Kernel S S) [IsMarkovKernel κ]
    (μ : Measure (ℕ → S)) [IsProbabilityMeasure μ] (n : ℕ) {ε : ℝ}
    (hstep : probTvDist (μ.map (prefixProj S (n + 2)))
      (oneStepMarkovPrefix κ (μ.map (prefixProj S (n + 1)))) ≤ ε) :
    probTvDist (extendMarkovLaw κ μ n) (extendMarkovLaw κ μ (n + 1)) ≤ ε := by
  rw [extendMarkovLaw_def,
    ← extendMarkovPrefix_oneStepMarkovPrefix κ (μ.map (prefixProj S (n + 1))),
    extendMarkovLaw_def, probTvDist_comm]
  exact (probTvDist_extendMarkovPrefix_le κ _ _ (by simp)).trans hstep

/-- **Tail-shift Markov identification for `extendMarkovPrefix`**: shifting `extendMarkovPrefix κ μ`
by `n` steps yields `markovChainLaw` of `κ` started from the time-`n` marginal of `μ`. -/
theorem map_shift_iterate_extendMarkovPrefix (κ : Kernel S S) [IsMarkovKernel κ] {n : ℕ}
    (μ : Measure (Fin (n + 1) → S)) :
    (extendMarkovPrefix κ μ).map (shift S)^[n] =
      markovChainLaw (μ.map (fun w ↦ w (Fin.last n))) κ := by
  rw [extendMarkovPrefix_def, Measure.map_comp _ _ (measurable_shift_iterate n),
    Measure.markovChainLaw_eq_comp]
  have hker : (extendMarkovKernel κ n).map (shift S)^[n] =
      κ.markovChainKernel.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n)) := by
    ext1 w
    rw [Kernel.map_apply _ (measurable_shift_iterate n), extendMarkovKernel_apply,
      Kernel.comap_apply, Kernel.markovChainKernel_apply,
      Measure.map_map (measurable_shift_iterate n) (measurable_splicePrefixTail_mk n w)]
    set x := w (Fin.last n)
    set P := markovChainLaw (Measure.dirac x) κ
    have hjoint0 : P.map (fun t ↦ (t 0, t)) = Measure.dirac x ⊗ₘ κ.markovChainKernel := by
      have hm := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd (Measure.dirac x) κ 0
      have hlast : Measurable (fun u : Fin 1 → S ↦ u (Fin.last 0)) :=
        measurable_pi_apply (Fin.last 0)
      have hmap := congrArg (Measure.map (Prod.map (fun u : Fin 1 → S ↦ u (Fin.last 0)) id)) hm
      have hpre : Measurable (fun t : ℕ → S ↦ fun i : Fin 1 ↦ t i.1) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      rw [Measure.map_map (hlast.prodMap measurable_id)
          (hpre.prodMk (measurable_shift_iterate 0)),
        Measure.map_prodMap_compProd_comap _ _ hlast,
        Measure.map_map hlast hpre] at hmap
      have heval0 : P.map (fun t : ℕ → S ↦ t 0) = Measure.dirac x :=
        markovChainLaw_map_eval_zero (Measure.dirac x) κ
      simpa [P, Function.comp_def, heval0] using hmap
    let g₁ : S × (ℕ → S) → (ℕ → S) := fun p k ↦ match k with | 0 => p.1 | m + 1 => p.2 (m + 1)
    let g₂ : S × (ℕ → S) → (ℕ → S) := fun p k ↦ match k with | 0 => x | m + 1 => p.2 (m + 1)
    have hg₁ : Measurable g₁ := measurable_pi_iff.mpr fun k ↦ by
      cases k with
      | zero => exact measurable_fst
      | succ m => exact (measurable_pi_apply (m + 1)).comp measurable_snd
    have hg₂ : Measurable g₂ := measurable_pi_iff.mpr fun k ↦ by
      cases k with
      | zero => exact measurable_const
      | succ m => exact (measurable_pi_apply (m + 1)).comp measurable_snd
    have hpair : Measurable (fun t : ℕ → S ↦ (t 0, t)) :=
      (measurable_pi_apply 0).prodMk measurable_id
    have hmap_g : (Measure.dirac x ⊗ₘ κ.markovChainKernel).map g₁ =
        (Measure.dirac x ⊗ₘ κ.markovChainKernel).map g₂ := by
      ext s hs
      rw [Measure.map_apply hg₁ hs, Measure.map_apply hg₂ hs,
        Measure.compProd_apply (hs.preimage hg₁), Measure.compProd_apply (hs.preimage hg₂),
        lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left (hs.preimage hg₁)),
        lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left (hs.preimage hg₂))]
      rfl
    have heq₁ : g₁ ∘ (fun t : ℕ → S ↦ (t 0, t)) = id := by
      funext t k; cases k with | zero => rfl | succ m => rfl
    have heq₂ : (shift S)^[n] ∘ (fun t ↦ splicePrefixTail n (w, t)) =
        g₂ ∘ (fun t : ℕ → S ↦ (t 0, t)) := by
      funext t k
      rw [Function.comp_apply, Function.comp_apply, shift_iterate_apply]
      cases k with
      | zero =>
        rw [zero_add, splicePrefixTail_apply_lt (Nat.lt_succ_self n)]
        rfl
      | succ m =>
        rw [splicePrefixTail_apply_ge (by omega : n + 1 ≤ m + 1 + n), Nat.add_sub_cancel]
    rw [heq₂, ← Measure.map_map hg₂ hpair, hjoint0, ← hmap_g, ← hjoint0,
      Measure.map_map hg₁ hpair, heq₁, Measure.map_id]
  rw [hker]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_pi_apply (Fin.last n))]
  rfl

/-- **Tail-shift Markov identification for `extendMarkovLaw`**: shifting `extendMarkovLaw κ μ n`
by `n` steps yields `markovChainLaw (μ.map (fun ω ↦ ω n)) κ`. -/
theorem map_shift_iterate_extendMarkovLaw (κ : Kernel S S) [IsMarkovKernel κ]
    (μ : Measure (ℕ → S)) (n : ℕ) :
    (extendMarkovLaw κ μ n).map (shift S)^[n] =
      markovChainLaw (μ.map (fun ω ↦ ω n)) κ := by
  rw [extendMarkovLaw_def, map_shift_iterate_extendMarkovPrefix,
    Measure.map_map (measurable_pi_apply (Fin.last n)) (measurable_prefixProj (n + 1))]
  rfl

/-- **Post-`n` coordinate marginals of `extendMarkovLaw`**: for every `i ≥ n`, the coordinate
marginal at time `i` of `extendMarkovLaw κ μ n` is `(κ ^ (i - n)) ∘ₘ (μ.map (fun ω ↦ ω n))`. -/
theorem map_eval_extendMarkovLaw_of_le (κ : Kernel S S) [IsMarkovKernel κ]
    (μ : Measure (ℕ → S)) {n i : ℕ} (hni : n ≤ i) :
    (extendMarkovLaw κ μ n).map (fun ω ↦ ω i) =
      (κ ^ (i - n) : Kernel S S) ∘ₘ (μ.map (fun ω ↦ ω n)) := by
  have heq : (fun ω : ℕ → S ↦ ω i) = (fun t : ℕ → S ↦ t (i - n)) ∘ (shift S)^[n] := by
    funext ω; simp [shift_iterate_apply, Nat.sub_add_cancel hni]
  rw [heq, ← Measure.map_map (measurable_pi_apply (i - n)) (measurable_shift_iterate n),
    map_shift_iterate_extendMarkovLaw, Measure.markovChainLaw_map_eval]

end TailExtension

/-! ### 2. Aperiodic irreducible Markov-chain TV convergence and Cesàro ergodic limits -/

section IrreducibleAperiodicAndCesaro

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

omit [MeasurableSingletonClass S] in
/-- In a `Measure.count`-irreducible Markov chain, existence of a single state `x₀` with positive
self-transition `0 < κ x₀ {x₀}` implies global aperiodicity. -/
theorem isAperiodic_of_exists_pos_apply_singleton {κ : Kernel S S}
    [Kernel.IsIrreducible Measure.count κ] (hdiag : ∃ x₀ : S, 0 < κ x₀ {x₀}) :
    κ.IsAperiodic := by
  obtain ⟨x₀, hx₀⟩ := hdiag
  exact (κ.isAperiodic_iff_period_eq_one x₀).mpr (Kernel.period_eq_one_of_pos_apply hx₀)

/-- **Total-variation convergence to equilibrium (`probTvDist` form)** for a
`Measure.count`-irreducible aperiodic Markov kernel starting from any initial probability measure
`μ`. -/
theorem tendsto_probTvDist_pow_comp_of_isAperiodic {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) (μ : Measure S) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n : Kernel S S) ∘ₘ μ) π) atTop (𝓝 0) := by
  simpa [probTvDist_def] using (hπ.tendsto_tvDist_pow_comp hκ μ).const_mul (1 / 2 : ℝ)

/-- **Total-variation convergence to equilibrium (`probTvDist` form)** assuming
`∃ x₀, 0 < κ x₀ {x₀}` in place of `κ.IsAperiodic`. -/
theorem tendsto_probTvDist_pow_comp_of_exists_pos_diag {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hdiag : ∃ x₀ : S, 0 < κ x₀ {x₀})
    (μ : Measure S) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n : Kernel S S) ∘ₘ μ) π) atTop (𝓝 0) :=
  tendsto_probTvDist_pow_comp_of_isAperiodic hπ
    (isAperiodic_of_exists_pos_apply_singleton hdiag) μ

/-- Pointwise total-variation convergence to equilibrium (`probTvDist` form) started at `x : S`. -/
theorem tendsto_probTvDist_pow_of_isAperiodic {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) (x : S) :
    Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n : Kernel S S) x) π) atTop (𝓝 0) := by
  simpa only [Measure.dirac_bind (Kernel.measurable _)] using
    tendsto_probTvDist_pow_comp_of_isAperiodic hπ hκ (Measure.dirac x)

/-- Pointwise total-variation convergence to equilibrium (`probTvDist` form) started at `x : S`,
assuming `∃ x₀, 0 < κ x₀ {x₀}`. -/
theorem tendsto_probTvDist_pow_of_exists_pos_diag {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hdiag : ∃ x₀ : S, 0 < κ x₀ {x₀}) (x : S) :
    Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n : Kernel S S) x) π) atTop (𝓝 0) :=
  tendsto_probTvDist_pow_of_isAperiodic hπ (isAperiodic_of_exists_pos_apply_singleton hdiag) x

/-- Setwise marginal convergence `((κ ^ n) ∘ₘ μ).real A → π.real A` for a `Measure.count`-
irreducible aperiodic stationary chain. -/
theorem tendsto_pow_comp_apply_of_isAperiodic {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) (μ : Measure S) [IsProbabilityMeasure μ]
    {A : Set S} (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel S S) ∘ₘ μ).real A) atTop (𝓝 (π.real A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [Real.norm_eq_abs] using
      abs_measureReal_sub_le_probTvDist ((κ ^ n : Kernel S S) ∘ₘ μ) π hA)
    (tendsto_probTvDist_pow_comp_of_isAperiodic hπ hκ μ)

/-- Singleton marginal convergence `((κ ^ n) x).real {y} → π.real {y}` for a `Measure.count`-
irreducible aperiodic stationary chain. -/
theorem tendsto_pow_apply_singleton_of_aperiodic {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) (x y : S) :
    Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel S S) x).real {y}) atTop (𝓝 (π.real {y})) := by
  simpa only [Measure.dirac_bind (Kernel.measurable _)] using
    tendsto_pow_comp_apply_of_isAperiodic hπ hκ (Measure.dirac x) (measurableSet_singleton y)

/-- **Foster existence and aperiodic TV mixing**: under Foster's Lyapunov criterion and
aperiodicity, a `Measure.count`-irreducible Markov kernel admits a unique invariant probability
measure `π` and converges to `π` in `probTvDist` from every initial probability measure. -/
theorem existsUnique_invariant_and_tendsto_probTvDist_of_foster {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] (hκ : κ.IsAperiodic) (A : Set S) (hA : A.Finite)
    (hAne : A.Nonempty) (ε : ℝ≥0∞) (hε0 : 0 < ε) (hε_top : ε ≠ ∞) (V : S → ℝ≥0∞)
    (hdrift : ∀ x ∉ A, ε + κ.transitionOp V x ≤ V x)
    (hbound : ∀ a ∈ A, κ.transitionOp V a ≠ ∞) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π ∧
      ∀ (μ : Measure S) [IsProbabilityMeasure μ],
        Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n : Kernel S S) ∘ₘ μ) π) atTop (𝓝 0) := by
  obtain ⟨π, ⟨hprob, hinv⟩, huniq⟩ :=
    Kernel.existsUnique_invariant_probabilityMeasure_of_foster κ A hA hAne ε hε0 hε_top V hdrift
      hbound
  exact ⟨π, ⟨hprob, hinv, fun μ _ ↦ tendsto_probTvDist_pow_comp_of_isAperiodic hinv hκ μ⟩,
    fun π' ⟨hprob', hinv', _⟩ ↦ huniq π' ⟨hprob', hinv'⟩⟩

/-- On a `Measure.count`-irreducible stationary Markov chain, every measure on `S` is absolutely
continuous with respect to the invariant probability measure `π`. -/
theorem absolutelyContinuous_of_isIrreducible_invariant {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (μ : Measure S) : μ ≪ π := by
  refine Measure.AbsolutelyContinuous.mk fun B _ hB0 ↦ ?_
  have hBempty : B = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hpos : 0 < π {x} := hπ.apply_singleton_pos_of_isIrreducible x
    exact hpos.ne' (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans_eq hB0)
      bot_le)
  rw [hBempty, measure_empty]

/-- For a `Measure.count`-irreducible stationary Markov kernel `κ` with invariant probability `π`,
the Markov path law `markovChainLaw μ κ` from any initial measure `μ` is absolutely continuous
with respect to `markovChainLaw π κ`. -/
theorem markovChainLaw_absolutelyContinuous_of_isIrreducible {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (μ : Measure S) :
    markovChainLaw μ κ ≪ markovChainLaw π κ := by
  rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
  exact (absolutelyContinuous_of_isIrreducible_invariant hπ μ).comp_right κ.markovChainKernel

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The `1`-indexed Cesàro ergodic convergence event
`{ω | (N : ℝ)⁻¹ * ∑ k ∈ range N, f (ω (k + 1)) → c}` on path space `ℕ → S`. -/
@[expose]
def cesaroEvent (f : S → ℝ) (c : ℝ) : Set (ℕ → S) :=
  {ω : ℕ → S |
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1))) atTop (𝓝 c)}

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Definitional unfolding of `cesaroEvent`. -/
theorem cesaroEvent_def (f : S → ℝ) (c : ℝ) :
    cesaroEvent f c = {ω : ℕ → S |
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1))) atTop (𝓝 c)} :=
  rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Membership characterization of `cesaroEvent`. -/
@[simp, grind =]
theorem mem_cesaroEvent_iff (f : S → ℝ) (c : ℝ) (ω : ℕ → S) :
    ω ∈ cesaroEvent f c ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1))) atTop (𝓝 c) :=
  Iff.rfl

/-- `1`-indexed Cesàro summation written over `Finset.Icc 1 N` equals the `Finset.range N` sum
of shifted indices `k + 1`. -/
theorem sum_Icc_one_eq_sum_range_succ (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, g i = ∑ k ∈ Finset.range N, g (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), add_comm]

omit [MeasurableSingletonClass S] in
/-- Measurability of `cesaroEvent f c` whenever `f` is measurable. -/
theorem measurableSet_cesaroEvent {f : S → ℝ} (hf : Measurable f) (c : ℝ) :
    MeasurableSet (cesaroEvent f c) := by
  have hm (N : ℕ) : Measurable fun ω : ℕ → S ↦
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1)) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hf.comp (measurable_pi_apply (k + 1)))
  have heq : cesaroEvent f c = ⋂ m : ℕ, ⋃ M : ℕ, ⋂ N ≥ M,
      {ω : ℕ → S | |((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1))) - c| < ((m : ℝ) + 1)⁻¹} := by
    ext ω
    simp only [cesaroEvent_def, mem_ofPred_eq, Metric.tendsto_atTop, Real.dist_eq, mem_iInter,
      mem_iUnion]
    refine ⟨fun h m ↦ h ((m + 1 : ℝ)⁻¹) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨m, hm'⟩ := exists_nat_gt ε⁻¹
    obtain ⟨M, hM⟩ := h m
    exact ⟨M, fun N hN ↦ (hM N hN).trans (by rw [inv_lt_comm₀ (by positivity) hε]; linarith)⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun N ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt
      (continuous_abs.measurable.comp ((hm N).sub measurable_const)) measurable_const

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma tendsto_cesaro_shift_iff (f : S → ℝ) (c : ℝ) (ω : ℕ → S) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1))) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω k)) atTop (𝓝 c) := by
  have hinv0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hinv1 := hinv0.comp (tendsto_add_atTop_nat 1)
    have hrat : Tendsto (fun N : ℕ ↦ (N : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) :=
      (by simpa using tendsto_const_nhds.sub hinv1 :
        Tendsto (fun N : ℕ ↦ 1 - ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1)).congr fun N ↦ by
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hN1]; ring
    have hlim := (hinv1.mul_const (f (ω 0))).add (hrat.mul h1)
    simp only [zero_mul, one_mul, zero_add] at hlim
    refine hlim.congr fun N ↦ ?_
    rw [Finset.sum_range_succ' (fun k ↦ f (ω k)) N]
    rcases eq_or_ne N 0 with rfl | hN
    · simp [add_comm]
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [Function.comp_def]; push_cast; field_simp [hN0, hN1]; ring
  · have hrat : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv0
    have hlim := (hrat.mul ((tendsto_add_atTop_iff_nat 1).mpr h0)).sub (hinv0.mul_const (f (ω 0)))
    simp only [one_mul, zero_mul, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_range_succ' (fun k ↦ f (ω k)) N, Nat.cast_add, Nat.cast_one]
    field_simp [hN0, hN1]; ring

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Exact shift invariance of `cesaroEvent f c`. -/
theorem preimage_shift_cesaroEvent (f : S → ℝ) (c : ℝ) :
    shift S ⁻¹' cesaroEvent f c = cesaroEvent f c := by
  ext ω
  exact tendsto_cesaro_shift_iff f c (shift S ω)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Iterated shift invariance of `cesaroEvent f c`. -/
theorem preimage_shift_iterate_cesaroEvent (f : S → ℝ) (c : ℝ) (n : ℕ) :
    (shift S)^[n] ⁻¹' cesaroEvent f c = cesaroEvent f c :=
  Function.IsFixedPt.preimage_iterate (preimage_shift_cesaroEvent f c) n

/-- **Almost-sure Cesàro ergodic theorem from an arbitrary initial measure (`0`-indexed)**:
for a `Measure.count`-irreducible stationary Markov kernel `κ` with invariant probability `π` and
any `π`-integrable observable `f`, the ergodic averages converge to `∫ x, f x ∂π` almost surely
under `markovChainLaw μ κ` for every initial measure `μ`. -/
theorem ae_tendsto_cesaro_markovChainLaw {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {f : S → ℝ} (hf : Integrable f π) (μ : Measure S) :
    ∀ᵐ ω ∂markovChainLaw μ κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω k)) atTop (𝓝 (∫ x, f x ∂π)) :=
  (markovChainLaw_absolutelyContinuous_of_isIrreducible hπ μ).ae_le
    (hπ.ae_tendsto_cesaro_of_isIrreducible hf)

/-- **Almost-sure Cesàro ergodic theorem from an arbitrary initial measure (`1`-indexed)**. -/
theorem ae_tendsto_cesaro_succ_markovChainLaw {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {f : S → ℝ} (hf : Integrable f π) (μ : Measure S) :
    ∀ᵐ ω ∂markovChainLaw μ κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1))) atTop
        (𝓝 (∫ x, f x ∂π)) := by
  filter_upwards [ae_tendsto_cesaro_markovChainLaw hπ hf μ] with ω hω
  exact (tendsto_cesaro_shift_iff f (∫ x, f x ∂π) ω).mpr hω

/-- Full-measure characterization of `cesaroEvent` under `markovChainLaw μ κ` for any initial
probability measure `μ`. -/
theorem markovChainLaw_cesaroEvent_eq_one {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {f : S → ℝ} (hf : Integrable f π)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    markovChainLaw μ κ (cesaroEvent f (∫ x, f x ∂π)) = 1 := by
  have : Countable S := Kernel.countable_of_isIrreducible_count (κ := κ)
  exact (prob_compl_eq_zero_iff (measurableSet_cesaroEvent Measurable.of_discrete _)).mp
    (ae_iff.mp (ae_tendsto_cesaro_succ_markovChainLaw hπ hf μ))

/-- **Indicator form of the `1`-indexed Cesàro ergodic theorem** over `Finset.Icc 1 N` from any
initial measure `μ`. -/
theorem ae_tendsto_cesaro_Icc_markovChainLaw_indicator {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (A : Set S) (μ : Measure S) :
    ∀ᵐ ω ∂markovChainLaw μ κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, A.indicator (1 : S → ℝ) (ω i))
        atTop (𝓝 (π.real A)) := by
  have : Countable S := Kernel.countable_of_isIrreducible_count (κ := κ)
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  have hint : Integrable (A.indicator (1 : S → ℝ)) π := (integrable_const (1 : ℝ)).indicator hAm
  have hval : ∫ x, A.indicator (1 : S → ℝ) x ∂π = π.real A := integral_indicator_one hAm
  filter_upwards [ae_tendsto_cesaro_succ_markovChainLaw hπ hint μ] with ω hω
  simp_rw [sum_Icc_one_eq_sum_range_succ]
  rwa [hval] at hω

/-- Under an irreducible stationary Markov kernel `κ`, `extendMarkovLaw κ μ n` assigns probability
`1` to `cesaroEvent f (∫ x, f x ∂π)` for every initial path probability measure `μ` and horizon
`n`. -/
theorem extendMarkovLaw_cesaroEvent_eq_one {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {f : S → ℝ} (hf : Integrable f π)
    (μ : Measure (ℕ → S)) [IsProbabilityMeasure μ] (n : ℕ) :
    extendMarkovLaw κ μ n (cesaroEvent f (∫ x, f x ∂π)) = 1 := by
  have : Countable S := Kernel.countable_of_isIrreducible_count (κ := κ)
  have hmeas : MeasurableSet (cesaroEvent f (∫ x, f x ∂π)) :=
    measurableSet_cesaroEvent Measurable.of_discrete _
  rw [← preimage_shift_iterate_cesaroEvent f (∫ x, f x ∂π) n,
    ← Measure.map_apply (measurable_shift_iterate n) hmeas, map_shift_iterate_extendMarkovLaw]
  exact markovChainLaw_cesaroEvent_eq_one hπ hf (μ.map fun ω ↦ ω n)

/-- Almost-sure `1`-indexed Cesàro convergence under `extendMarkovLaw κ μ n`. -/
theorem ae_tendsto_cesaro_succ_extendMarkovLaw {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {f : S → ℝ} (hf : Integrable f π)
    (μ : Measure (ℕ → S)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ ω ∂extendMarkovLaw κ μ n,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1))) atTop
        (𝓝 (∫ x, f x ∂π)) := by
  have : Countable S := Kernel.countable_of_isIrreducible_count (κ := κ)
  exact ae_iff.mpr ((prob_compl_eq_zero_iff
    (measurableSet_cesaroEvent Measurable.of_discrete _)).mpr
      (extendMarkovLaw_cesaroEvent_eq_one hπ hf μ n))

end IrreducibleAperiodicAndCesaro

/-! ### 3. Cauchy-in-TV and cylinder-agreement limit theorem with transfer corollaries -/

section CauchyTVLimit

/-- Geometric telescoping bound in `probTvDist`: if `probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n`
with `C ≥ 0` and `0 ≤ θ < 1`, then `probTvDist (X n) (X m) ≤ (C / (1 - θ)) * θ ^ n` for all
`n ≤ m`. -/
theorem probTvDist_le_geom_of_le {α : Type*} [MeasurableSpace α] {X : ℕ → Measure α}
    [∀ n, IsProbabilityMeasure (X n)] {C θ : ℝ} (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcauchy : ∀ n : ℕ, probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n) {n m : ℕ} (hnm : n ≤ m) :
    probTvDist (X n) (X m) ≤ (C / (1 - θ)) * θ ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have htri : ∀ j : ℕ, probTvDist (X n) (X (n + j)) ≤
      ∑ i ∈ Finset.range j, probTvDist (X (n + i)) (X (n + i + 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      exact (probTvDist_triangle (X n) (X (n + j)) (X (n + j + 1))).trans
        (add_le_add ih le_rfl)
  have hsum : ∑ i ∈ Finset.range k, probTvDist (X (n + i)) (X (n + i + 1)) ≤
      (C * θ ^ n) * ∑ i ∈ Finset.range k, θ ^ i := by
    calc ∑ i ∈ Finset.range k, probTvDist (X (n + i)) (X (n + i + 1))
        ≤ ∑ i ∈ Finset.range k, C * θ ^ (n + i) :=
          Finset.sum_le_sum fun i _ ↦ hcauchy (n + i)
      _ = (C * θ ^ n) * ∑ i ∈ Finset.range k, θ ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add, mul_assoc]
  have hgeom : ∑ i ∈ Finset.range k, θ ^ i ≤ 1 / (1 - θ) := by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    rw [le_div_iff₀ h1θ]
    have hmul : (∑ i ∈ Finset.range k, θ ^ i) * (1 - θ) = 1 - θ ^ k := geom_sum_mul_neg θ k
    rw [hmul]
    linarith [pow_nonneg hθ0 k]
  refine (htri k).trans (hsum.trans ?_)
  have hcoeff : 0 ≤ C * θ ^ n := mul_nonneg hC (pow_nonneg hθ0 n)
  calc (C * θ ^ n) * ∑ i ∈ Finset.range k, θ ^ i
      ≤ (C * θ ^ n) * (1 / (1 - θ)) := mul_le_mul_of_nonneg_left hgeom hcoeff
    _ = (C / (1 - θ)) * θ ^ n := by ring

private lemma abs_measureReal_sub_le_measureReal_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (B D : Set α) :
    |μ.real B - μ.real D| ≤ μ.real (D ∆ B) := by
  classical
  have hsub1 : B ⊆ D ∪ (B \ D) := fun x hx ↦
    if hxD : x ∈ D then Or.inl hxD else Or.inr ⟨hx, hxD⟩
  have hsub2 : D ⊆ B ∪ (D \ B) := fun x hx ↦
    if hxB : x ∈ B then Or.inl hxB else Or.inr ⟨hx, hxB⟩
  have h1 : μ.real B - μ.real D ≤ μ.real (D ∆ B) := by
    have hle1 : μ.real B ≤ μ.real D + μ.real (B \ D) :=
      (measureReal_mono hsub1).trans (measureReal_union_le D (B \ D))
    have hle2 : μ.real (B \ D) ≤ μ.real (D ∆ B) :=
      measureReal_mono (Set.subset_union_right : B \ D ⊆ D ∆ B)
    linarith
  have h2 : μ.real D - μ.real B ≤ μ.real (D ∆ B) := by
    have hle1 : μ.real D ≤ μ.real B + μ.real (D \ B) :=
      (measureReal_mono hsub2).trans (measureReal_union_le B (D \ B))
    have hle2 : μ.real (D \ B) ≤ μ.real (D ∆ B) :=
      measureReal_mono (Set.subset_union_left : D \ B ⊆ D ∆ B)
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Cauchy-in-TV + cylinder convergence implies TV limit (general cylinder convergence)**:
if probability measures `X n` on `ℕ → S` satisfy `probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n`
with `C ≥ 0`, `0 ≤ θ < 1`, and for every finite prefix length `N` the prefix pushforwards
`(X n).map (prefixProj S N)` converge in `probTvDist` to `X_inf.map (prefixProj S N)`, then
`probTvDist (X n) X_inf ≤ (C / (1 - θ)) * θ ^ n` for every `n`. -/
theorem probTvDist_le_of_cauchy_and_cylinder_tendsto {S : Type*} [MeasurableSpace S]
    {X : ℕ → Measure (ℕ → S)} [∀ n, IsProbabilityMeasure (X n)]
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcauchy : ∀ n : ℕ, probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n)
    (hcyl : ∀ N : ℕ, Tendsto
      (fun n ↦ probTvDist ((X n).map (prefixProj S N)) (X_inf.map (prefixProj S N)))
      atTop (𝓝 0)) (n : ℕ) :
    probTvDist (X n) X_inf ≤ (C / (1 - θ)) * θ ^ n := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hrhs_nn : 0 ≤ (C / (1 - θ)) * θ ^ n :=
    mul_nonneg (div_nonneg hC h1θ.le) (pow_nonneg hθ0 n)
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let ρ : Measure (ℕ → S) := X n + X_inf
    obtain ⟨F, A, hA, hsym⟩ := TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt
      (ρ := ρ) hB.nullMeasurableSet (ENNReal.ofReal_pos.mpr (half_pos hε))
    have hsym_real : (X n).real (cylinder F A ∆ B) + X_inf.real (cylinder F A ∆ B) ≤ ε / 2 := by
      have hrho_real : ρ.real (cylinder F A ∆ B) ≤ ε / 2 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsym.le).trans_eq
          (ENNReal.toReal_ofReal (half_pos hε).le)
      have hadd : ρ.real (cylinder F A ∆ B) =
          (X n).real (cylinder F A ∆ B) + X_inf.real (cylinder F A ∆ B) := by
        simp only [ρ, measureReal_def, add_apply]
        exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      linarith
    let N : ℕ := F.sup id + 1
    let projF : (Fin N → S) → (∀ i : F, S) :=
      fun w i ↦ w ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
    have hprojF : Measurable projF := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    let A' : Set (Fin N → S) := projF ⁻¹' A
    have hA' : MeasurableSet A' := hA.preimage hprojF
    have hcyl_eq : cylinder F A = prefixProj S N ⁻¹' A' := rfl
    have hD_meas : MeasurableSet (prefixProj S N ⁻¹' A') :=
      hA'.preimage (measurable_prefixProj N)
    rw [← hcyl_eq] at hD_meas
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (hcyl N) (ε / 2) (half_pos hε)
    let m : ℕ := max n n₀
    have hm_n : n ≤ m := le_max_left n n₀
    have hm_n₀ : n₀ ≤ m := le_max_right n n₀
    have hcyl_m : probTvDist ((X m).map (prefixProj S N)) (X_inf.map (prefixProj S N)) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (probTvDist_nonneg _ _)] using hn₀ m hm_n₀
    have hb1 : |(X n).real B - (X n).real (cylinder F A)| ≤ (X n).real (cylinder F A ∆ B) :=
      abs_measureReal_sub_le_measureReal_symmDiff (X n) B (cylinder F A)
    have hb2 : |(X n).real (cylinder F A) - (X m).real (cylinder F A)| ≤
        (C / (1 - θ)) * θ ^ n :=
      (abs_measureReal_sub_le_probTvDist (X n) (X m) hD_meas).trans
        (probTvDist_le_geom_of_le hC hθ0 hθ1 hcauchy hm_n)
    have hb3 : |(X m).real (cylinder F A) - X_inf.real (cylinder F A)| < ε / 2 := by
      have hm_eq : (X m).real (cylinder F A) = ((X m).map (prefixProj S N)).real A' := by
        rw [hcyl_eq, measureReal_def, measureReal_def,
          Measure.map_apply (measurable_prefixProj N) hA']
      have hinf_eq : X_inf.real (cylinder F A) = (X_inf.map (prefixProj S N)).real A' := by
        rw [hcyl_eq, measureReal_def, measureReal_def,
          Measure.map_apply (measurable_prefixProj N) hA']
      rw [hm_eq, hinf_eq]
      exact (abs_measureReal_sub_le_probTvDist ((X m).map (prefixProj S N))
        (X_inf.map (prefixProj S N)) hA').trans_lt hcyl_m
    have hb4 : |X_inf.real (cylinder F A) - X_inf.real B| ≤ X_inf.real (cylinder F A ∆ B) := by
      rw [abs_sub_comm]
      exact abs_measureReal_sub_le_measureReal_symmDiff X_inf B (cylinder F A)
    have htri : |(X n).real B - X_inf.real B| ≤
        |(X n).real B - (X n).real (cylinder F A)| +
        |(X n).real (cylinder F A) - (X m).real (cylinder F A)| +
        |(X m).real (cylinder F A) - X_inf.real (cylinder F A)| +
        |X_inf.real (cylinder F A) - X_inf.real B| := by
      have htri1 := abs_sub_le ((X n).real B) ((X n).real (cylinder F A)) (X_inf.real B)
      have htri2 := abs_sub_le ((X n).real (cylinder F A)) ((X m).real (cylinder F A))
        (X_inf.real B)
      have htri3 := abs_sub_le ((X m).real (cylinder F A)) (X_inf.real (cylinder F A))
        (X_inf.real B)
      linarith
    linarith
  · simp only [hB]
    simpa [Real.sSup_empty] using hrhs_nn

/-- **Cauchy-in-TV + cylinder agreement implies TV limit** (exact cylinder agreement form):
if probability measures `X n` on `ℕ → S` satisfy `probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n`
with `C ≥ 0`, `0 ≤ θ < 1`, and agree eventually with `X_inf` on every finite prefix projection
`prefixProj S N`, then `probTvDist (X n) X_inf ≤ (C / (1 - θ)) * θ ^ n` for every `n`. -/
theorem probTvDist_le_of_cauchy_and_cylinder_agree {S : Type*} [MeasurableSpace S]
    {X : ℕ → Measure (ℕ → S)} [∀ n, IsProbabilityMeasure (X n)]
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcauchy : ∀ n : ℕ, probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n)
    (hcyl : ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (X n).map (prefixProj S N) = X_inf.map (prefixProj S N)) (n : ℕ) :
    probTvDist (X n) X_inf ≤ (C / (1 - θ)) * θ ^ n := by
  refine probTvDist_le_of_cauchy_and_cylinder_tendsto hC hθ0 hθ1 hcauchy (fun N ↦ ?_) n
  obtain ⟨n₀, hn₀⟩ := hcyl N
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n₀] with m hm
  rw [hn₀ m hm, probTvDist_self]

/-- **Total-variation convergence under Cauchy + cylinder agreement**: `X n → X_inf` in
`probTvDist` as `n → ∞`. -/
theorem tendsto_probTvDist_of_cauchy_and_cylinder_agree {S : Type*} [MeasurableSpace S]
    {X : ℕ → Measure (ℕ → S)} [∀ n, IsProbabilityMeasure (X n)]
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcauchy : ∀ n : ℕ, probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n)
    (hcyl : ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (X n).map (prefixProj S N) = X_inf.map (prefixProj S N)) :
    Tendsto (fun n : ℕ ↦ probTvDist (X n) X_inf) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ probTvDist_nonneg _ _)
    (probTvDist_le_of_cauchy_and_cylinder_agree hC hθ0 hθ1 hcauchy hcyl) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul (C / (1 - θ))

/-- **`tvDist` convergence under Cauchy + cylinder agreement**. -/
theorem tendsto_tvDist_of_cauchy_and_cylinder_agree {S : Type*} [MeasurableSpace S]
    {X : ℕ → Measure (ℕ → S)} [∀ n, IsProbabilityMeasure (X n)]
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcauchy : ∀ n : ℕ, probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n)
    (hcyl : ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (X n).map (prefixProj S N) = X_inf.map (prefixProj S N)) :
    Tendsto (fun n : ℕ ↦ tvDist (X n) X_inf) atTop (𝓝 0) := by
  have h := (tendsto_probTvDist_of_cauchy_and_cylinder_agree hC hθ0 hθ1 hcauchy hcyl).const_mul 2
  simpa [probTvDist_def] using h

/-- Tail-index variant of `probTvDist_le_of_cauchy_and_cylinder_agree` when the Cauchy bound
holds for all `n ≥ N₀`. -/
theorem probTvDist_le_of_eventually_cauchy_and_cylinder_agree {S : Type*} [MeasurableSpace S]
    {X : ℕ → Measure (ℕ → S)} [∀ n, IsProbabilityMeasure (X n)]
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ} {N₀ : ℕ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcauchy : ∀ n ≥ N₀, probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n)
    (hcyl : ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (X n).map (prefixProj S N) = X_inf.map (prefixProj S N)) {n : ℕ} (hn : N₀ ≤ n) :
    probTvDist (X n) X_inf ≤ (C / (1 - θ)) * θ ^ n := by
  let Y : ℕ → Measure (ℕ → S) := fun k ↦ X (N₀ + k)
  have hYcauchy : ∀ k : ℕ, probTvDist (Y k) (Y (k + 1)) ≤ (C * θ ^ N₀) * θ ^ k := fun k ↦ by
    simpa [Y, Nat.add_assoc, pow_add, mul_assoc] using hcauchy (N₀ + k) (Nat.le_add_right N₀ k)
  have hYcyl : ∀ N : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (Y k).map (prefixProj S N) = X_inf.map (prefixProj S N) := fun N ↦ by
    obtain ⟨n₀, hn₀⟩ := hcyl N
    exact ⟨n₀, fun k hk ↦ hn₀ (N₀ + k) (hk.trans (Nat.le_add_left k N₀))⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hbd := probTvDist_le_of_cauchy_and_cylinder_agree (X := Y) (X_inf := X_inf)
    (mul_nonneg hC (pow_nonneg hθ0 N₀)) hθ0 hθ1 hYcauchy hYcyl k
  simpa [Y, pow_add, div_mul_eq_mul_div, mul_assoc] using hbd

/-- Tail-index variant of `tendsto_probTvDist_of_cauchy_and_cylinder_agree`. -/
theorem tendsto_probTvDist_of_eventually_cauchy_and_cylinder_agree {S : Type*} [MeasurableSpace S]
    {X : ℕ → Measure (ℕ → S)} [∀ n, IsProbabilityMeasure (X n)]
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ} {N₀ : ℕ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcauchy : ∀ n ≥ N₀, probTvDist (X n) (X (n + 1)) ≤ C * θ ^ n)
    (hcyl : ∀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (X n).map (prefixProj S N) = X_inf.map (prefixProj S N)) :
    Tendsto (fun n : ℕ ↦ probTvDist (X n) X_inf) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ probTvDist_nonneg _ _)
    (eventually_atTop.mpr ⟨N₀, fun n hn ↦
      probTvDist_le_of_eventually_cauchy_and_cylinder_agree hC hθ0 hθ1 hcauchy hcyl hn⟩) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul (C / (1 - θ))

/-- **Geometric TV convergence bound for `extendMarkovLaw`**: if the `(n + 2)`-step prefix laws
of `X_inf` differ from their one-step `κ`-Markov extensions by at most `C * θ ^ n` in
`probTvDist`, then `probTvDist (extendMarkovLaw κ X_inf n) X_inf ≤ (C / (1 - θ)) * θ ^ n` for
every `n`. -/
theorem probTvDist_extendMarkovLaw_le_geom {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] (X_inf : Measure (ℕ → S)) [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ n : ℕ, probTvDist (X_inf.map (prefixProj S (n + 2)))
      (oneStepMarkovPrefix κ (X_inf.map (prefixProj S (n + 1)))) ≤ C * θ ^ n) (n : ℕ) :
    probTvDist (extendMarkovLaw κ X_inf n) X_inf ≤ (C / (1 - θ)) * θ ^ n :=
  probTvDist_le_of_cauchy_and_cylinder_agree hC hθ0 hθ1
    (fun k ↦ probTvDist_extendMarkovLaw_succ_le κ X_inf k (hstep k))
    (fun N ↦ ⟨N, fun k hk ↦ map_prefixProj_extendMarkovLaw_of_le κ X_inf (by omega)⟩) n

/-- Convergence `extendMarkovLaw κ X_inf n → X_inf` in `probTvDist`. -/
theorem tendsto_probTvDist_extendMarkovLaw {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] (X_inf : Measure (ℕ → S)) [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ n : ℕ, probTvDist (X_inf.map (prefixProj S (n + 2)))
      (oneStepMarkovPrefix κ (X_inf.map (prefixProj S (n + 1)))) ≤ C * θ ^ n) :
    Tendsto (fun n : ℕ ↦ probTvDist (extendMarkovLaw κ X_inf n) X_inf) atTop (𝓝 0) :=
  tendsto_probTvDist_of_cauchy_and_cylinder_agree hC hθ0 hθ1
    (fun k ↦ probTvDist_extendMarkovLaw_succ_le κ X_inf k (hstep k))
    (fun N ↦ ⟨N, fun k hk ↦ map_prefixProj_extendMarkovLaw_of_le κ X_inf (by omega)⟩)

/-- Tail-index variant of `probTvDist_extendMarkovLaw_le_geom` holding for `n ≥ N₀`. -/
theorem probTvDist_extendMarkovLaw_le_geom_of_ge {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] (X_inf : Measure (ℕ → S)) [IsProbabilityMeasure X_inf] {C θ : ℝ} {N₀ : ℕ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ n ≥ N₀, probTvDist (X_inf.map (prefixProj S (n + 2)))
      (oneStepMarkovPrefix κ (X_inf.map (prefixProj S (n + 1)))) ≤ C * θ ^ n)
    {n : ℕ} (hn : N₀ ≤ n) :
    probTvDist (extendMarkovLaw κ X_inf n) X_inf ≤ (C / (1 - θ)) * θ ^ n :=
  probTvDist_le_of_eventually_cauchy_and_cylinder_agree hC hθ0 hθ1
    (fun k hk ↦ probTvDist_extendMarkovLaw_succ_le κ X_inf k (hstep k hk))
    (fun N ↦ ⟨N, fun k hk ↦ map_prefixProj_extendMarkovLaw_of_le κ X_inf (by omega)⟩) hn

/-- Tail-index variant of `tendsto_probTvDist_extendMarkovLaw`. -/
theorem tendsto_probTvDist_extendMarkovLaw_of_ge {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] (X_inf : Measure (ℕ → S)) [IsProbabilityMeasure X_inf] {C θ : ℝ} {N₀ : ℕ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ n ≥ N₀, probTvDist (X_inf.map (prefixProj S (n + 2)))
      (oneStepMarkovPrefix κ (X_inf.map (prefixProj S (n + 1)))) ≤ C * θ ^ n) :
    Tendsto (fun n : ℕ ↦ probTvDist (extendMarkovLaw κ X_inf n) X_inf) atTop (𝓝 0) :=
  tendsto_probTvDist_of_eventually_cauchy_and_cylinder_agree hC hθ0 hθ1
    (fun k hk ↦ probTvDist_extendMarkovLaw_succ_le κ X_inf k (hstep k hk))
    (fun N ↦ ⟨N, fun k hk ↦ map_prefixProj_extendMarkovLaw_of_le κ X_inf (by omega)⟩)

/-- **Abstract marginal TV limit transfer**: if `X n → X_inf` in `probTvDist` on path space and
for every fixed `n`, the coordinate marginals `(X n).map (fun ω ↦ ω i)` converge in `probTvDist`
to `π` as `i → ∞`, then the coordinate marginals `X_inf.map (fun ω ↦ ω i)` also converge in
`probTvDist` to `π`. -/
theorem tendsto_probTvDist_map_eval_of_tendsto_probTvDist {S : Type*} [MeasurableSpace S]
    {X : ℕ → Measure (ℕ → S)} [∀ n, IsProbabilityMeasure (X n)]
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf]
    {π : Measure S} [IsProbabilityMeasure π]
    (hX : Tendsto (fun n : ℕ ↦ probTvDist (X n) X_inf) atTop (𝓝 0))
    (hstep : ∀ n : ℕ, Tendsto (fun i : ℕ ↦ probTvDist ((X n).map (fun ω ↦ ω i)) π)
      atTop (𝓝 0)) :
    Tendsto (fun i : ℕ ↦ probTvDist (X_inf.map (fun ω ↦ ω i)) π) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hX (ε / 2) (half_pos hε)
  have hXn_lt : probTvDist (X n) X_inf < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (probTvDist_nonneg _ _)] using hn n le_rfl
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp (hstep n) (ε / 2) (half_pos hε)
  refine ⟨I, fun i hi ↦ ?_⟩
  have hi_lt : probTvDist ((X n).map (fun ω ↦ ω i)) π < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (probTvDist_nonneg _ _)] using hI i hi
  have : IsProbabilityMeasure (X_inf.map (fun ω ↦ ω i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((X n).map (fun ω ↦ ω i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have hle : probTvDist (X_inf.map (fun ω ↦ ω i)) π ≤
      probTvDist (X n) X_inf + probTvDist ((X n).map (fun ω ↦ ω i)) π := by
    rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]
      have h1 : |(X_inf.map (fun ω ↦ ω i)).real B - ((X n).map (fun ω ↦ ω i)).real B| ≤
          probTvDist (X n) X_inf := by
        rw [abs_sub_comm, measureReal_def, measureReal_def,
          Measure.map_apply (measurable_pi_apply i) hB,
          Measure.map_apply (measurable_pi_apply i) hB]
        exact abs_measureReal_sub_le_probTvDist (X n) X_inf (hB.preimage (measurable_pi_apply i))
      have h2 : |((X n).map (fun ω ↦ ω i)).real B - π.real B| ≤
          probTvDist ((X n).map (fun ω ↦ ω i)) π :=
        abs_measureReal_sub_le_probTvDist ((X n).map (fun ω ↦ ω i)) π hB
      exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
    · simp [hB, add_nonneg (probTvDist_nonneg _ _) (probTvDist_nonneg _ _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (probTvDist_nonneg _ _)]
  linarith

/-- **Marginal TV convergence from `extendMarkovLaw` convergence**: whenever
`extendMarkovLaw κ X_inf n → X_inf` in `probTvDist` for a `Measure.count`-irreducible aperiodic
Markov kernel `κ` with invariant probability `π`, the time-`i` marginals of `X_inf` converge to
`π` in `probTvDist`. -/
theorem tendsto_probTvDist_map_eval_of_extendMarkovLaw {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic)
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf]
    (hX : Tendsto (fun n : ℕ ↦ probTvDist (extendMarkovLaw κ X_inf n) X_inf) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ ↦ probTvDist (X_inf.map (fun ω ↦ ω i)) π) atTop (𝓝 0) := by
  refine tendsto_probTvDist_map_eval_of_tendsto_probTvDist hX fun n ↦ ?_
  have hlim := (tendsto_probTvDist_pow_comp_of_isAperiodic hπ hκ
    (X_inf.map fun ω ↦ ω n)).comp (tendsto_sub_atTop_nat n)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n] with i hi
  simp only [Function.comp_apply, map_eval_extendMarkovLaw_of_le κ X_inf hi]

/-- **Asymptotic marginal distribution under approximate Markov dynamics**: if `κ` is a
`Measure.count`-irreducible aperiodic Markov kernel with invariant probability `π`, and `X_inf`
satisfies the geometric one-step Markov TV approximation bound, then the time-`i` marginals
`X_inf.map (fun ω ↦ ω i)` converge to `π` in `probTvDist` as `i → ∞`. -/
theorem tendsto_probTvDist_map_eval_of_markov_approx {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic)
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ n : ℕ, probTvDist (X_inf.map (prefixProj S (n + 2)))
      (oneStepMarkovPrefix κ (X_inf.map (prefixProj S (n + 1)))) ≤ C * θ ^ n) :
    Tendsto (fun i : ℕ ↦ probTvDist (X_inf.map (fun ω ↦ ω i)) π) atTop (𝓝 0) :=
  tendsto_probTvDist_map_eval_of_extendMarkovLaw hπ hκ
    (tendsto_probTvDist_extendMarkovLaw κ X_inf hC hθ0 hθ1 hstep)

/-- Setwise convergence `(X_inf.map (fun ω ↦ ω i)).real A → π.real A` under approximate Markov
dynamics. -/
theorem tendsto_map_eval_of_markov_approx {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic)
    {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ n : ℕ, probTvDist (X_inf.map (prefixProj S (n + 2)))
      (oneStepMarkovPrefix κ (X_inf.map (prefixProj S (n + 1)))) ≤ C * θ ^ n)
    (A : Set S) :
    Tendsto (fun i : ℕ ↦ (X_inf.map (fun ω ↦ ω i)).real A) atTop (𝓝 (π.real A)) := by
  have : Countable S := Kernel.countable_of_isIrreducible_count (κ := κ)
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ by simpa [Real.norm_eq_abs] using
      abs_measureReal_sub_le_probTvDist (X_inf.map (fun ω ↦ ω i)) π hAm)
    (tendsto_probTvDist_map_eval_of_markov_approx hπ hκ hC hθ0 hθ1 hstep)

/-- **Almost-sure event transfer under total-variation convergence**: if `X n → X_inf` in
`probTvDist` and a measurable event `E` holds `X n`-a.s. for every `n`, then `E` holds
`X_inf`-a.s. (`X_inf E = 1`). -/
theorem measure_eq_one_of_tendsto_probTvDist {α : Type*} [MeasurableSpace α]
    {X : ℕ → Measure α} [∀ n, IsProbabilityMeasure (X n)]
    {X_inf : Measure α} [IsProbabilityMeasure X_inf]
    (hX : Tendsto (fun n : ℕ ↦ probTvDist (X n) X_inf) atTop (𝓝 0))
    {E : Set α} (hE : MeasurableSet E) (hfull : ∀ n : ℕ, X n E = 1) :
    X_inf E = 1 := by
  have hreal_bd (n : ℕ) : 1 - probTvDist (X n) X_inf ≤ X_inf.real E := by
    have hdiff := abs_measureReal_sub_le_probTvDist (X n) X_inf hE
    have hXn1 : (X n).real E = 1 := by simp [measureReal_def, hfull n]
    rw [hXn1] at hdiff
    linarith [(abs_le.mp hdiff).2]
  have hreal_ge : 1 ≤ X_inf.real E := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 - probTvDist (X n) X_inf) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hX
    rw [sub_zero] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall hreal_bd)
  have hreal_le : X_inf.real E ≤ 1 := by
    rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hreal_eq : X_inf.real E = 1 := le_antisymm hreal_le hreal_ge
  rw [measureReal_def] at hreal_eq
  exact (ENNReal.toReal_eq_one_iff (X_inf E)).mp hreal_eq

/-- Almost-everywhere formulation of `measure_eq_one_of_tendsto_probTvDist`. -/
theorem ae_mem_of_tendsto_probTvDist {α : Type*} [MeasurableSpace α]
    {X : ℕ → Measure α} [∀ n, IsProbabilityMeasure (X n)]
    {X_inf : Measure α} [IsProbabilityMeasure X_inf]
    (hX : Tendsto (fun n : ℕ ↦ probTvDist (X n) X_inf) atTop (𝓝 0))
    {E : Set α} (hE : MeasurableSet E) (hfull : ∀ n : ℕ, X n E = 1) :
    ∀ᵐ ω ∂X_inf, ω ∈ E :=
  ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr
    (measure_eq_one_of_tendsto_probTvDist hX hE hfull))

/-- **Almost-sure Cesàro ergodic transfer from `extendMarkovLaw` convergence**: whenever
`extendMarkovLaw κ X_inf n → X_inf` in `probTvDist` for a `Measure.count`-irreducible Markov
kernel `κ` with invariant probability `π`, the `1`-indexed Cesàro averages of any `π`-integrable
observable converge to `∫ x, f x ∂π` almost surely under `X_inf`. -/
theorem ae_tendsto_cesaro_succ_of_extendMarkovLaw {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf]
    (hX : Tendsto (fun n : ℕ ↦ probTvDist (extendMarkovLaw κ X_inf n) X_inf) atTop (𝓝 0))
    {f : S → ℝ} (hf : Integrable f π) :
    ∀ᵐ ω ∂X_inf, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1)))
      atTop (𝓝 (∫ x, f x ∂π)) := by
  have : Countable S := Kernel.countable_of_isIrreducible_count (κ := κ)
  exact ae_mem_of_tendsto_probTvDist hX
    (measurableSet_cesaroEvent Measurable.of_discrete _)
    (fun n ↦ extendMarkovLaw_cesaroEvent_eq_one hπ hf X_inf n)

/-- **Almost-sure Cesàro ergodic theorem under approximate Markov dynamics**: if `κ` is a
`Measure.count`-irreducible Markov kernel with invariant probability `π`, and `X_inf` satisfies
the geometric one-step Markov TV approximation bound, then for every `π`-integrable `f : S → ℝ`
the `1`-indexed Cesàro averages converge to `∫ x, f x ∂π` almost surely under `X_inf`. -/
theorem ae_tendsto_cesaro_succ_of_markov_approx {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ n : ℕ, probTvDist (X_inf.map (prefixProj S (n + 2)))
      (oneStepMarkovPrefix κ (X_inf.map (prefixProj S (n + 1)))) ≤ C * θ ^ n)
    {f : S → ℝ} (hf : Integrable f π) :
    ∀ᵐ ω ∂X_inf, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (ω (k + 1)))
      atTop (𝓝 (∫ x, f x ∂π)) :=
  ae_tendsto_cesaro_succ_of_extendMarkovLaw hπ
    (tendsto_probTvDist_extendMarkovLaw κ X_inf hC hθ0 hθ1 hstep) hf

/-- **Indicator form over `Finset.Icc 1 N` of the almost-sure Cesàro ergodic theorem under
approximate Markov dynamics**. -/
theorem ae_tendsto_cesaro_Icc_indicator_of_markov_approx {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {X_inf : Measure (ℕ → S)} [IsProbabilityMeasure X_inf] {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ n : ℕ, probTvDist (X_inf.map (prefixProj S (n + 2)))
      (oneStepMarkovPrefix κ (X_inf.map (prefixProj S (n + 1)))) ≤ C * θ ^ n)
    (A : Set S) :
    ∀ᵐ ω ∂X_inf,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, A.indicator (1 : S → ℝ) (ω i))
        atTop (𝓝 (π.real A)) := by
  have : Countable S := Kernel.countable_of_isIrreducible_count (κ := κ)
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  have hint : Integrable (A.indicator (1 : S → ℝ)) π := (integrable_const (1 : ℝ)).indicator hAm
  have hval : ∫ x, A.indicator (1 : S → ℝ) x ∂π = π.real A := integral_indicator_one hAm
  filter_upwards [ae_tendsto_cesaro_succ_of_markov_approx hπ hC hθ0 hθ1 hstep hint] with ω hω
  simp_rw [sum_Icc_one_eq_sum_range_succ]
  rwa [hval] at hω

end CauchyTVLimit

/-! ### 4. Nontrivial witness on `Bool` -/

section Witness

private def resetUniformBoolKernel : Kernel Bool Bool :=
  Kernel.const Bool uniformBoolMeasure

private instance instIsMarkovKernelResetUniformBoolKernel :
    IsMarkovKernel resetUniformBoolKernel := by
  dsimp only [resetUniformBoolKernel]; infer_instance

private lemma isIrreducible_resetUniformBoolKernel :
    resetUniformBoolKernel.IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro a b
  refine Kernel.reaches_of_pos ?_
  cases b <;> simp [resetUniformBoolKernel, uniformBoolMeasure_def]

private lemma invariant_resetUniformBoolKernel :
    resetUniformBoolKernel.Invariant uniformBoolMeasure := by
  rw [Kernel.Invariant]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp_rw [resetUniformBoolKernel, Kernel.const_apply]
  rw [lintegral_const, measure_univ, mul_one]

private lemma isAperiodic_resetUniformBoolKernel : resetUniformBoolKernel.IsAperiodic := by
  have : resetUniformBoolKernel.IsIrreducible Measure.count := isIrreducible_resetUniformBoolKernel
  refine isAperiodic_of_exists_pos_apply_singleton ⟨true, ?_⟩
  simp [resetUniformBoolKernel, uniformBoolMeasure_def]

private def witnessPrefixSeq {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (μ₁ : Measure (Fin 2 → S)) : (k : ℕ) → Measure (Fin (k + 2) → S)
  | 0 => μ₁
  | k + 1 => oneStepMarkovPrefix κ (witnessPrefixSeq κ μ₁ k)

private lemma extendMarkovPrefix_witnessPrefixSeq {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (μ₁ : Measure (Fin 2 → S)) (k : ℕ) :
    extendMarkovPrefix κ (witnessPrefixSeq κ μ₁ k) = extendMarkovPrefix κ μ₁ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [witnessPrefixSeq, extendMarkovPrefix_oneStepMarkovPrefix, ih]

/-- Concrete `[Nontrivial]` non-Markov witness on `ℕ → Bool`: fixing coordinates `0` and `1` at
`true` and running `resetUniformBoolKernel` from time `2` onward yields a non-Markov path law
`X_inf` satisfying the one-step Markov TV approximation bound with `C = 1`, `θ = 1 / 2`, strict
initial discrepancy `extendMarkovLaw κ X_inf 0 ≠ X_inf`, marginal convergence to
`uniformBoolMeasure`, and almost-sure Cesàro convergence to `uniformBoolMeasure`. -/
theorem exists_nontrivial_markov_approx_witness :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ)
      (_ : Kernel.IsIrreducible Measure.count κ) (π : Measure Bool)
      (_ : IsProbabilityMeasure π) (X_inf : Measure (ℕ → Bool))
      (_ : IsProbabilityMeasure X_inf),
      Nontrivial Bool ∧ κ.Invariant π ∧ κ.IsAperiodic ∧
      extendMarkovLaw κ X_inf 0 ≠ X_inf ∧
      (∀ n : ℕ, probTvDist (X_inf.map (prefixProj Bool (n + 2)))
        (oneStepMarkovPrefix κ (X_inf.map (prefixProj Bool (n + 1)))) ≤ 1 * (1 / 2 : ℝ) ^ n) ∧
      Tendsto (fun i : ℕ ↦ probTvDist (X_inf.map (fun ω ↦ ω i)) π) atTop (𝓝 0) ∧
      ∀ A : Set Bool, ∀ᵐ ω ∂X_inf,
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, A.indicator (1 : Bool → ℝ) (ω i))
          atTop (𝓝 (π.real A)) := by
  have := isIrreducible_resetUniformBoolKernel
  let κ := resetUniformBoolKernel
  let π := uniformBoolMeasure
  let μ₁ : Measure (Fin 2 → Bool) := Measure.dirac (fun _ : Fin 2 ↦ true)
  let X_inf : Measure (ℕ → Bool) := extendMarkovPrefix κ μ₁
  have hXinf_prob : IsProbabilityMeasure X_inf := inferInstance
  have hseq (k : ℕ) : X_inf.map (prefixProj Bool (k + 2)) = witnessPrefixSeq κ μ₁ k := by
    rw [show X_inf = extendMarkovPrefix κ (witnessPrefixSeq κ μ₁ k) from
      (extendMarkovPrefix_witnessPrefixSeq κ μ₁ k).symm]
    exact map_prefixProj_extendMarkovPrefix κ (witnessPrefixSeq κ μ₁ k)
  have hstep : ∀ n : ℕ, probTvDist (X_inf.map (prefixProj Bool (n + 2)))
      (oneStepMarkovPrefix κ (X_inf.map (prefixProj Bool (n + 1)))) ≤ 1 * (1 / 2 : ℝ) ^ n := by
    intro n
    cases n with
    | zero =>
      simpa using probTvDist_le_one (X_inf.map (prefixProj Bool 2))
        (oneStepMarkovPrefix κ (X_inf.map (prefixProj Bool 1)))
    | succ m =>
      rw [hseq (m + 1), witnessPrefixSeq, ← hseq m, probTvDist_self]
      positivity
  have hneq : extendMarkovLaw κ X_inf 0 ≠ X_inf := by
    intro heq
    have h1 := congrArg (fun ρ : Measure (ℕ → Bool) ↦ (ρ.map (fun ω ↦ ω 1)) {true}) heq
    have hlhs : ((extendMarkovLaw κ X_inf 0).map (fun ω ↦ ω 1)) {true} = (2 : ℝ≥0∞)⁻¹ := by
      rw [map_eval_extendMarkovLaw_of_le κ X_inf (by omega : 0 ≤ 1), Nat.sub_zero, pow_one,
        Measure.bind_apply (measurableSet_singleton true) κ.aemeasurable]
      have hconst : ∀ x : Bool, κ x {true} = (2 : ℝ≥0∞)⁻¹ := by
        intro x; simp [κ, resetUniformBoolKernel, uniformBoolMeasure_def]
      simp_rw [hconst]
      rw [lintegral_const, measure_univ, mul_one]
    have hrhs : (X_inf.map (fun ω ↦ ω 1)) {true} = 1 := by
      have hev : (fun ω : ℕ → Bool ↦ ω 1) = (fun w : Fin 2 → Bool ↦ w 1) ∘ prefixProj Bool 2 :=
        rfl
      rw [hev, ← Measure.map_map (measurable_pi_apply 1) (measurable_prefixProj 2), hseq 0]
      simp only [witnessPrefixSeq, μ₁]
      rw [Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton true)]
      simp
    rw [hlhs, hrhs] at h1
    norm_num at h1
  refine ⟨κ, inferInstance, this, π, inferInstance, X_inf, hXinf_prob, inferInstance,
    invariant_resetUniformBoolKernel, isAperiodic_resetUniformBoolKernel, hneq, hstep,
    tendsto_probTvDist_map_eval_of_markov_approx invariant_resetUniformBoolKernel
      isAperiodic_resetUniformBoolKernel zero_le_one (by norm_num) (by norm_num) hstep,
    fun A ↦ ae_tendsto_cesaro_Icc_indicator_of_markov_approx invariant_resetUniformBoolKernel
      zero_le_one (by norm_num) (by norm_num) hstep A⟩

end Witness

end Papers.arxiv_2609_10894
