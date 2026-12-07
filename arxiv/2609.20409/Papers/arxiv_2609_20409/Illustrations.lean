module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry,
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20409.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Illustrative Two-Time-Scale Stochastic Approximation Examples (Appendix F)

This module formalizes the two illustrative two-time-scale stochastic approximation (TTSA)
models from Appendix F of Djamel Rassem Lamouri, Dorian Baudry, and Nicolas Gast, *"The Bias of
Nonlinear Two-Time-scale Stochastic Approximation under Constant Step-Sizes"*
(`arXiv:2609.20409v1`), under standard Lean axioms:

- **Appendix F.1 (Example 1, `Sections/Appendix_Sections/illustrations.tex:20-29`)**:
  A one-dimensional nonlinear TTSA driven by a symmetric four-state Markov chain `(ξ^x, ξ^y)` on
  `Fin 2 × Fin 2` with transition probability `3 / 10` per coordinate flip and uniform stationary
  distribution `1 / 4`, equilibrium map `h(y) = y`, and unique Lambert-W equilibrium
  `y^* = exp(-y^*) ∈ [0, 1]`. Using a `C^2` globally Lipschitz extension of `t ↦ exp(-t)` below
  `-2` that agrees identically with `exp(-t)` on `[-2, ∞)` (and in particular on `[-2, 2]` and
  along every trajectory), we establish all standing assumptions `A.1`, `A.2`, `A.3`, `A.4`, and
  `B.1`.
- **Appendix F.2 (Example 2, `Sections/Appendix_Sections/illustrations.tex:137-144`)**:
  A two-dimensional circle-stabilized escape TTSA on `EuclideanSpace ℝ (Fin 2)` with parameter
  `γ ∈ (0, 1)` and Rademacher noise on `Fin 2`. We verify `A.2`, `A.3` (`h(y) = y`), and joint
  continuity of `g`, while proving that `A.4` fails due to multiple equilibria (`y = 0` and the
  unit circle `‖y‖ = 1`).

## Main declarations

- **Example 1 (`Sections/Appendix_Sections/illustrations.tex:20-29`)**:
  `Papers.arxiv_2609_20409.illus1K`, `Papers.arxiv_2609_20409.illus1K_isUnichain`,
  `Papers.arxiv_2609_20409.illus1K_stationary`, `Papers.arxiv_2609_20409.illus1F`,
  `Papers.arxiv_2609_20409.illus1G`, `Papers.arxiv_2609_20409.illus1H`,
  `Papers.arxiv_2609_20409.avgFastField_illus1F`,
  `Papers.arxiv_2609_20409.avgSlowField_illus1G`,
  `Papers.arxiv_2609_20409.illus1_existsUnique_equilibrium`,
  `Papers.arxiv_2609_20409.illus1YStar`, `Papers.arxiv_2609_20409.illus1ProbMeas`,
  `Papers.arxiv_2609_20409.illus1Noise`, `Papers.arxiv_2609_20409.illus1X`,
  `Papers.arxiv_2609_20409.illus1Y`, `Papers.arxiv_2609_20409.illus1_isTTSARecursion`,
  `Papers.arxiv_2609_20409.illus1_assumptionA1`,
  `Papers.arxiv_2609_20409.illus1_assumptionA2_of_condProb`,
  `Papers.arxiv_2609_20409.illus1_assumptionA2`,
  `Papers.arxiv_2609_20409.illus1_assumptionA3`,
  `Papers.arxiv_2609_20409.illus1_assumptionA4`,
  `Papers.arxiv_2609_20409.illus1_assumptionB1`.
- **Example 2 (`Sections/Appendix_Sections/illustrations.tex:137-144`)**:
  `Papers.arxiv_2609_20409.illus2K`, `Papers.arxiv_2609_20409.illus2K_isUnichain`,
  `Papers.arxiv_2609_20409.illus2K_stationary`, `Papers.arxiv_2609_20409.illus2F`,
  `Papers.arxiv_2609_20409.illus2G`, `Papers.arxiv_2609_20409.illus2H`,
  `Papers.arxiv_2609_20409.illus2X0`, `Papers.arxiv_2609_20409.illus2Y0`,
  `Papers.arxiv_2609_20409.avgFastField_illus2F`,
  `Papers.arxiv_2609_20409.avgSlowField_illus2G`,
  `Papers.arxiv_2609_20409.illus2ProbMeas`, `Papers.arxiv_2609_20409.illus2Noise`,
  `Papers.arxiv_2609_20409.illus2X`, `Papers.arxiv_2609_20409.illus2Y`,
  `Papers.arxiv_2609_20409.illus2_isTTSARecursion`,
  `Papers.arxiv_2609_20409.illus2_assumptionA2_of_condProb`,
  `Papers.arxiv_2609_20409.illus2_assumptionA2`,
  `Papers.arxiv_2609_20409.illus2_assumptionA3`,
  `Papers.arxiv_2609_20409.illus2G_continuous`,
  `Papers.arxiv_2609_20409.avgSlowField_illus2G_continuous`,
  `Papers.arxiv_2609_20409.illus2_not_assumptionA4`.

## Source correspondence

- Appendix F.1 (`Sections/Appendix_Sections/illustrations.tex:20-29`):
  `illus1K`--`illus1_assumptionB1`.
- Appendix F.2 (`Sections/Appendix_Sections/illustrations.tex:137-144, 175`):
  `illus2K`--`illus2_not_assumptionA4`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Shared Finite-State Markov Chain and Filtration Helpers -/

section SharedHelpers

private lemma assumptionA2_of_condProb {ι_x ι_y Ξ Ω : Type*} [Fintype ι_x] [Fintype ι_y]
    [Fintype Ξ] [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace Ξ]
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    (hK_const : ∀ x₁ y₁ x₂ y₂, K x₁ y₁ = K x₂ y₂)
    (hUnichain : ∀ x' y', (K x' y').IsUnichain)
    (hCond : ∀ k : ℕ, 1 ≤ k → ∀ ξ' : Ξ,
      μ[Set.indicator {ω | ξ (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) | stepSigmaAlgebra x y ξ k] =ᵐ[μ]
        fun ω ↦ K (x k ω) (y k ω) (ξ k ω) ξ') :
    AssumptionA2 μ x y ξ K 0 := by
  refine ⟨le_rfl, hUnichain, fun x₁ x₂ y₁ y₂ ξ₁ ξ₂ ↦ ?_, hCond⟩
  rw [hK_const x₁ y₁ x₂ y₂, sub_self, abs_zero, zero_mul]

private lemma stepSigmaAlgebra_le_piLE {ι_x ι_y Ξ : Type*} [MeasurableSpace Ξ]
    {x : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ ι_x} {y : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ ι_y}
    (hx : ∀ k, Measurable[MeasureTheory.Filtration.piLE k] (x k))
    (hy : ∀ k, Measurable[MeasureTheory.Filtration.piLE k] (y k)) (k : ℕ) :
    stepSigmaAlgebra x y (fun n (ω : ℕ → Ξ) ↦ ω n) k ≤
      MeasureTheory.Filtration.piLE k := by
  induction k with
  | zero =>
    rw [stepSigmaAlgebra_zero]
    exact ((hx 0).prodMk (hy 0)).comap_le
  | succ k ih =>
    rw [stepSigmaAlgebra_succ]
    refine sup_le (ih.trans (MeasureTheory.Filtration.piLE.mono (Nat.le_succ k))) ?_
    have hξ : Measurable[MeasureTheory.Filtration.piLE (k + 1)]
        (fun ω : ℕ → Ξ ↦ ω (k + 1)) :=
      MeasureTheory.Filtration.adapted_piLE (k + 1)
    exact ((hx (k + 1)).prodMk ((hy (k + 1)).prodMk hξ)).comap_le

private lemma assumptionA2_of_markovChainLaw {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    [Fintype Ξ] [DecidableEq Ξ] [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    (hK_const : ∀ x₁ y₁ x₂ y₂, K x₁ y₁ = K x₂ y₂)
    (hUnichain : ∀ x' y', (K x' y').IsUnichain)
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {x : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ ι_x} {y : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ ι_y}
    (hx : ∀ k, Measurable[MeasureTheory.Filtration.piLE k] (x k))
    (hy : ∀ k, Measurable[MeasureTheory.Filtration.piLE k] (y k)) :
    AssumptionA2
      (TauCeti.Probability.markovChainLaw ν
        (Matrix.rowStochastic.toKernel
          (hUnichain 0 0).isStochasticMatrix.toRowStochastic))
      x y (fun n (ω : ℕ → Ξ) ↦ ω n) K 0 := by
  let hStoch := (hUnichain 0 0).isStochasticMatrix
  let κ : ProbabilityTheory.Kernel Ξ Ξ := Matrix.rowStochastic.toKernel hStoch.toRowStochastic
  let μ := TauCeti.Probability.markovChainLaw ν κ
  let ξ : ℕ → (ℕ → Ξ) → Ξ := fun n ω ↦ ω n
  refine assumptionA2_of_condProb hK_const hUnichain fun k hk ξ' ↦ ?_
  have hℱ_le : stepSigmaAlgebra x y ξ k ≤ MeasureTheory.Filtration.piLE k :=
    stepSigmaAlgebra_le_piLE hx hy k
  have h𝒢_le : MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ Ξ) k ≤ MeasurableSpace.pi :=
    MeasureTheory.Filtration.piLE.le k
  let B : Set (ℕ → Ξ) := (fun w : ℕ → Ξ ↦ w 1) ⁻¹' {ξ'}
  have hB : MeasurableSet B := (measurable_pi_apply 1) (measurableSet_singleton ξ')
  have hpre : ((TauCeti.Probability.shift Ξ)^[k] ⁻¹' B) =
      {ω : ℕ → Ξ | ξ (k + 1) ω = ξ'} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, B, ξ,
      TauCeti.Probability.shift_iterate_apply, add_comm 1 k]
  have hstep1 :
      μ[Set.indicator {ω | ξ (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) |
        MeasureTheory.Filtration.piLE k] =ᵐ[μ]
      fun ω ↦ (TauCeti.Probability.markovChainLaw (Measure.dirac (ω k)) κ).real B := by
    have hlaw := Measure.condExp_indicator_shift_iterate_markovChainLaw ν κ k hB
    have hone : (1 : (ℕ → Ξ) → ℝ) = fun _ ↦ (1 : ℝ) := rfl
    rw [hpre, hone] at hlaw
    exact hlaw
  have hreal : ∀ s : Ξ,
      (TauCeti.Probability.markovChainLaw (Measure.dirac s) κ).real B = K 0 0 s ξ' := by
    intro s
    rw [Measure.real_def]
    have hmap : (TauCeti.Probability.markovChainLaw (Measure.dirac s) κ).map
        (fun w : ℕ → Ξ ↦ w 1) = κ s := by
      rw [Measure.markovChainLaw_map_eval (Measure.dirac s) κ 1, pow_one,
        Measure.dirac_bind (Kernel.measurable κ) s]
    have hmeasB : (TauCeti.Probability.markovChainLaw (Measure.dirac s) κ) B = (κ s) {ξ'} := by
      rw [← hmap, Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton ξ')]
    rw [hmeasB, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
      ProbabilityTheory.IsStochasticMatrix.coe_toRowStochastic_apply]
  have htower :
      μ[Set.indicator {ω | ξ (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) | stepSigmaAlgebra x y ξ k] =ᵐ[μ]
      μ[μ[Set.indicator {ω | ξ (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) |
        MeasureTheory.Filtration.piLE k] | stepSigmaAlgebra x y ξ k] :=
    (condExp_condExp_of_le hℱ_le h𝒢_le).symm
  have hcongr :
      μ[μ[Set.indicator {ω | ξ (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) |
        MeasureTheory.Filtration.piLE k] | stepSigmaAlgebra x y ξ k] =ᵐ[μ]
      μ[fun ω ↦ K 0 0 (ξ k ω) ξ' | stepSigmaAlgebra x y ξ k] := by
    refine condExp_congr_ae ?_
    filter_upwards [hstep1] with ω hω
    exact hω.trans (hreal (ω k))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hξ_meas : Measurable[stepSigmaAlgebra x y ξ (m + 1)] (ξ (m + 1)) :=
    measurable_noise_succ_stepSigmaAlgebra x y ξ m
  have hrhs_meas :
      StronglyMeasurable[stepSigmaAlgebra x y ξ (m + 1)] (fun ω ↦ K 0 0 (ξ (m + 1) ω) ξ') :=
    ((measurable_of_countable (fun s : Ξ ↦ K 0 0 s ξ')).comp hξ_meas).stronglyMeasurable
  have hint : Integrable (fun ω ↦ K 0 0 (ξ (m + 1) ω) ξ') μ := by
    refine Integrable.of_bound (hrhs_meas.mono (hℱ_le.trans h𝒢_le)).aestronglyMeasurable
      (∑ s : Ξ, ‖K 0 0 s ξ'‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Finset.single_le_sum (fun s _ ↦ norm_nonneg (K 0 0 s ξ')) (Finset.mem_univ _)
  have hproj :
      μ[fun ω ↦ K 0 0 (ξ (m + 1) ω) ξ' | stepSigmaAlgebra x y ξ (m + 1)] =ᵐ[μ]
      fun ω ↦ K 0 0 (ξ (m + 1) ω) ξ' :=
    Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (hℱ_le.trans h𝒢_le) hrhs_meas hint)
  filter_upwards [htower, hcongr, hproj] with ω h1 h2 h3
  rw [h1, h2, h3, hK_const 0 0 (x (m + 1) ω) (y (m + 1) ω)]

private lemma measurable_fintype_apply {Ω P ι Ξ : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace P] [Finite ι] [Finite Ξ] [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {u : Ω → P} (hu : Measurable[m] u) {ξ : Ω → Ξ} (hξ : Measurable[m] ξ)
    (F : P → Ξ → EuclideanSpace ℝ ι) (hF : ∀ s : Ξ, Measurable (fun p : P ↦ F p s)) :
    Measurable[m] (fun ω ↦ F (u ω) (ξ ω)) := by
  cases nonempty_fintype ι
  cases nonempty_fintype Ξ
  have heq : (fun ω ↦ F (u ω) (ξ ω)) =
      fun ω ↦ ∑ s : Ξ, (ξ ⁻¹' {s}).indicator (fun _ ↦ (1 : ℝ)) ω • F (u ω) s := by
    ext ω
    rw [Finset.sum_eq_single (ξ ω)]
    · simp only [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton (ξ ω))), one_smul]
    · intro b _ hb
      have hnot : ω ∉ ξ ⁻¹' {b} := fun h ↦ hb (Set.mem_singleton_iff.mp h).symm
      rw [Set.indicator_of_notMem hnot, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun s _ ↦
    ((measurable_const : Measurable (fun _ : Ω ↦ (1 : ℝ))).indicator
      (hξ (measurableSet_singleton s))).smul ((hF s).comp hu)

private lemma ttsaPair_adapted {ι_x ι_y Ξ : Type*} [Finite ι_x] [Finite ι_y] [Finite Ξ]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    (hf : ∀ s : Ξ, Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f p.1 p.2 s))
    (hg : ∀ s : Ξ, Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 s))
    {x₀ : EuclideanSpace ℝ ι_x} {y₀ : EuclideanSpace ℝ ι_y} {α β : ℝ}
    {pair : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y}
    (h0 : ∀ ω, pair 0 ω = (x₀, y₀))
    (hsucc : ∀ k ω, pair (k + 1) ω =
      ((pair k ω).1 - α • f (pair k ω).1 (pair k ω).2 (ω (k + 1)),
        (pair k ω).2 - β • g (pair k ω).1 (pair k ω).2 (ω (k + 1)))) (k : ℕ) :
    Measurable[MeasureTheory.Filtration.piLE k] (pair k) := by
  cases nonempty_fintype ι_x
  cases nonempty_fintype ι_y
  induction k with
  | zero =>
    have heq : pair 0 = fun _ ↦ (x₀, y₀) := funext h0
    rw [heq]; exact measurable_const
  | succ k ih =>
    have heq : pair (k + 1) = fun ω ↦
        ((pair k ω).1 - α • f (pair k ω).1 (pair k ω).2 (ω (k + 1)),
          (pair k ω).2 - β • g (pair k ω).1 (pair k ω).2 (ω (k + 1))) := funext (hsucc k)
    rw [heq]
    have hp : Measurable[MeasureTheory.Filtration.piLE (k + 1)] (pair k) :=
      ih.mono (MeasureTheory.Filtration.piLE.mono (Nat.le_succ k)) le_rfl
    have hx : Measurable[MeasureTheory.Filtration.piLE (k + 1)] (fun ω ↦ (pair k ω).1) :=
      measurable_fst.comp hp
    have hy : Measurable[MeasureTheory.Filtration.piLE (k + 1)] (fun ω ↦ (pair k ω).2) :=
      measurable_snd.comp hp
    have hξ : Measurable[MeasureTheory.Filtration.piLE (k + 1)] (fun ω : ℕ → Ξ ↦ ω (k + 1)) :=
      MeasureTheory.Filtration.adapted_piLE (k + 1)
    have hF := measurable_fintype_apply (hx.prodMk hy) hξ
      (fun p s ↦ f p.1 p.2 s) (fun s ↦ (hf s).measurable)
    have hG := measurable_fintype_apply (hx.prodMk hy) hξ
      (fun p s ↦ g p.1 p.2 s) (fun s ↦ (hg s).measurable)
    exact (hx.sub (hF.const_smul α)).prodMk (hy.sub (hG.const_smul β))

end SharedHelpers

/-! ### 2. Appendix F.1: Smooth 1D Nonlinear TTSA (Example 1, `illustrations.tex:20-29`) -/

section Illustration1

private abbrev Vec1 := EuclideanSpace ℝ (Fin 1)

private lemma vec1_norm_eq_abs (v : Vec1) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs]
  have hnn : 0 ≤ ‖v‖ := norm_nonneg v
  nlinarith [abs_nonneg (v 0)]

private lemma vec1_single_apply (r : ℝ) : (EuclideanSpace.single (0 : Fin 1) r) 0 = r := by
  simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte]

private def coordCLM1 : Vec1 →L[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma coordCLM1_apply (v : Vec1) : coordCLM1 v = v.ofLp 0 := rfl

private def singleCLM1 : ℝ →L[ℝ] Vec1 where
  toFun r := EuclideanSpace.single (0 : Fin 1) r
  map_add' x y := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [PiLp.add_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte]
  map_smul' c x := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, smul_eq_mul,
      RingHom.id_apply]
  cont := by
    have heq : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
        fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext r i; obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one]
    rw [heq]; exact continuous_id.smul continuous_const

private lemma singleCLM1_apply (r : ℝ) : singleCLM1 r = EuclideanSpace.single (0 : Fin 1) r := rfl

private lemma norm_singleCLM1_le : ‖singleCLM1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
  rw [one_mul, Real.norm_eq_abs]
  change ‖EuclideanSpace.single (0 : Fin 1) r‖ ≤ |r|
  rw [vec1_norm_eq_abs, vec1_single_apply]

private def symTwoStep (s s' : Fin 2) : ℝ :=
  if s = s' then (7 / 10 : ℝ) else (3 / 10 : ℝ)

private lemma symTwoStep_nonneg (s s' : Fin 2) : 0 ≤ symTwoStep s s' := by
  dsimp only [symTwoStep]; split_ifs <;> norm_num

private lemma symTwoStep_pos (s s' : Fin 2) : 0 < symTwoStep s s' := by
  dsimp only [symTwoStep]; split_ifs <;> norm_num

private lemma sum_symTwoStep_row (s : Fin 2) : ∑ s' : Fin 2, symTwoStep s s' = 1 := by
  fin_cases s <;> simp only [symTwoStep, Fin.sum_univ_two, Fin.isValue] <;> norm_num

private lemma sum_symTwoStep_col (s' : Fin 2) : ∑ s : Fin 2, symTwoStep s s' = 1 := by
  fin_cases s' <;> simp only [symTwoStep, Fin.sum_univ_two, Fin.isValue] <;> norm_num

/-- Product Markov transition kernel `K((s_x, s_y), (s_x', s_y'))` on `Fin 2 × Fin 2` for the
symmetric two-state coordinate chains with flip probability `3 / 10`. -/
def illus1K (_ _ : EuclideanSpace ℝ (Fin 1)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun s s' ↦ symTwoStep s.1 s'.1 * symTwoStep s.2 s'.2

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus1K`. -/
theorem illus1K_def (x y : EuclideanSpace ℝ (Fin 1)) :
    illus1K x y = Matrix.of fun s s' ↦
      (if s.1 = s'.1 then (7 / 10 : ℝ) else 3 / 10) *
        (if s.2 = s'.2 then (7 / 10 : ℝ) else 3 / 10) := by rfl

private lemma illus1K_eq_symTwoStep (x y : EuclideanSpace ℝ (Fin 1)) :
    illus1K x y = Matrix.of fun s s' ↦ symTwoStep s.1 s'.1 * symTwoStep s.2 s'.2 := rfl

/-- The transition matrix `illus1K x y` is row-stochastic for all `(x, y)`. -/
theorem illus1K_isStochasticMatrix (x y : EuclideanSpace ℝ (Fin 1)) :
    ProbabilityTheory.IsStochasticMatrix (illus1K x y) := by
  refine ⟨fun s s' ↦ mul_nonneg (symTwoStep_nonneg _ _) (symTwoStep_nonneg _ _), fun s ↦ ?_⟩
  rw [illus1K_eq_symTwoStep]
  simp only [Matrix.of_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
    sum_symTwoStep_row, mul_one]

/-- The transition matrix `illus1K x y` is unichain for all `(x, y)`. -/
theorem illus1K_isUnichain (x y : EuclideanSpace ℝ (Fin 1)) : (illus1K x y).IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos (illus1K_isStochasticMatrix x y)]
  refine ⟨(0, 0), fun s' ↦ ⟨1, ?_⟩⟩
  rw [pow_one, illus1K_eq_symTwoStep, Matrix.of_apply]
  exact mul_pos (symTwoStep_pos s'.1 0) (symTwoStep_pos s'.2 0)

/-- The unique stationary distribution of `illus1K x y` is uniform (`1 / 4` on each state). -/
theorem illus1K_stationary (x y : EuclideanSpace ℝ (Fin 1)) (ξ : Fin 2 × Fin 2) :
    (illus1K_isUnichain x y).stationary ξ = 1 / 4 := by
  let π₀ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hprob : ProbabilityTheory.IsProbDist π₀ :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun _ ↦ by norm_num, by simp only [π₀, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]; norm_num⟩
  have hstat : ProbabilityTheory.IsStationaryMeasure (illus1K x y) π₀ := by
    rw [ProbabilityTheory.isStationaryMeasure_iff]
    ext j
    simp only [π₀, illus1K_eq_symTwoStep, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hfactor : ∑ x_1 : Fin 2, ∑ x_2 : Fin 2,
        (1 / 4 : ℝ) * (symTwoStep x_1 j.1 * symTwoStep x_2 j.2) =
        (1 / 4 : ℝ) * ((∑ x_1 : Fin 2, symTwoStep x_1 j.1) *
          (∑ x_2 : Fin 2, symTwoStep x_2 j.2)) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hfactor, sum_symTwoStep_col, sum_symTwoStep_col]
    ring
  exact (congrFun ((illus1K_isUnichain x y).eq_stationary hprob hstat) ξ).symm

/-- Smooth `C^2` globally Lipschitz extension of `t ↦ exp(-t)` coinciding with `exp(-t)` for
`t ≥ -2` (and hence along every trajectory of Example 1). -/
def illus1ExpNeg (t : ℝ) : ℝ :=
  if -2 ≤ t then Real.exp (-t)
  else Real.exp 2 * (1 / 2 - (3 / 2) * (t + 2) + 1 / (2 * (1 - (t + 2))))

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus1ExpNeg`. -/
theorem illus1ExpNeg_def (t : ℝ) :
    illus1ExpNeg t =
      if -2 ≤ t then Real.exp (-t)
      else Real.exp 2 * (1 / 2 - (3 / 2) * (t + 2) + 1 / (2 * (1 - (t + 2)))) := by rfl

private def illus1ExpNegDeriv (t : ℝ) : ℝ :=
  if -2 ≤ t then -Real.exp (-t)
  else Real.exp 2 * (-(3 / 2) + 1 / (2 * (1 - (t + 2)) ^ 2))

private def illus1ExpNegSecond (t : ℝ) : ℝ :=
  if -2 ≤ t then Real.exp (-t)
  else Real.exp 2 * (1 / (1 - (t + 2)) ^ 3)

private lemma illus1ExpNeg_eq_of_ge {t : ℝ} (ht : -2 ≤ t) : illus1ExpNeg t = Real.exp (-t) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma hasDerivAt_piecewise_ge {f g f' g' : ℝ → ℝ} (c : ℝ)
    (hf : ∀ x, c ≤ x → HasDerivAt f (f' x) x) (hg : ∀ x, x ≤ c → HasDerivAt g (g' x) x)
    (hval : f c = g c) (hder : f' c = g' c) (x : ℝ) :
    HasDerivAt (fun u ↦ if c ≤ u then f u else g u) (if c ≤ x then f' x else g' x) x := by
  rcases lt_trichotomy x c with hx | rfl | hx
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]
    exact (hg x hx.le).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun u hu ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Set.mem_Iio.mp hu)))
  · have hL : HasDerivWithinAt (fun u ↦ if x ≤ u then f u else g u) (f' x) (Set.Iic x) x := by
      refine ((hg x le_rfl).hasDerivWithinAt.congr_deriv hder.symm).congr (fun u hu ↦ ?_)
        ((ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h).trans hval)
      by_cases hge : x ≤ u
      · exact (ite_eq_left_iff.mpr fun h ↦ absurd hge h).trans (by rw [le_antisymm hu hge, hval])
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hge
    have hR : HasDerivWithinAt (fun u ↦ if x ≤ u then f u else g u) (f' x) (Set.Ici x) x :=
      (hf x le_rfl).hasDerivWithinAt.congr
        (fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp hu) h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hunion := hL.union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    exact (hf x hx.le).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun u hu ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hu).le h)

private lemma continuous_piecewise_ge {f g : ℝ → ℝ} (c : ℝ)
    (hf : ∀ x, c ≤ x → ContinuousAt f x) (hg : ∀ x, x ≤ c → ContinuousAt g x)
    (hval : f c = g c) : Continuous (fun u ↦ if c ≤ u then f u else g u) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x c with hx | rfl | hx
  · exact (hg x hx.le).congr (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun u hu ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Set.mem_Iio.mp hu))).symm)
  · have hL : ContinuousWithinAt (fun u ↦ if x ≤ u then f u else g u) (Set.Iic x) x := by
      refine (hg x le_rfl).continuousWithinAt.congr (fun u hu ↦ ?_)
        ((ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h).trans hval)
      by_cases hge : x ≤ u
      · exact (ite_eq_left_iff.mpr fun h ↦ absurd hge h).trans (by rw [le_antisymm hu hge, hval])
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hge
    have hR : ContinuousWithinAt (fun u ↦ if x ≤ u then f u else g u) (Set.Ici x) x :=
      (hf x le_rfl).continuousWithinAt.congr
        (fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp hu) h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hunion := hL.union hR
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
  · exact (hf x hx.le).congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun u hu ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hu).le h).symm)

private lemma hasDerivAt_illus1ExpNeg (t : ℝ) :
    HasDerivAt illus1ExpNeg (illus1ExpNegDeriv t) t := by
  refine hasDerivAt_piecewise_ge
    (f := fun u : ℝ ↦ Real.exp (-u))
    (g := fun u : ℝ ↦ Real.exp 2 * (1 / 2 - (3 / 2) * (u + 2) + 1 / (2 * (1 - (u + 2)))))
    (f' := fun u : ℝ ↦ -Real.exp (-u))
    (g' := fun u : ℝ ↦ Real.exp 2 * (-(3 / 2) + 1 / (2 * (1 - (u + 2)) ^ 2)))
    (-2) (fun u _ ↦ ((hasDerivAt_neg u).exp).congr_deriv (by ring))
    (fun u hu ↦ ?_) (by norm_num) (by norm_num) t
  have hpos : 0 < 1 - (u + 2) := by linarith
  have hden : HasDerivAt (fun v : ℝ ↦ 2 * (1 - (v + 2))) (-2) u :=
    (((hasDerivAt_const u 1).sub ((hasDerivAt_id u).add_const 2)).const_mul 2).congr_deriv
      (by ring)
  have hinv : HasDerivAt (fun v : ℝ ↦ 1 / (2 * (1 - (v + 2))))
      (1 / (2 * (1 - (u + 2)) ^ 2)) u := by
    refine ((hasDerivAt_const u 1).div hden (by positivity)).congr_deriv ?_
    field_simp [hpos.ne']; ring
  have hlin : HasDerivAt (fun v : ℝ ↦ 1 / 2 - (3 / 2) * (v + 2)) (-(3 / 2)) u :=
    ((hasDerivAt_const u (1 / 2)).sub
      (((hasDerivAt_id u).add_const 2).const_mul (3 / 2))).congr_deriv (by ring)
  exact ((hlin.add hinv).const_mul (Real.exp 2)).congr_deriv (by ring)

private lemma hasDerivAt_illus1ExpNegDeriv (t : ℝ) :
    HasDerivAt illus1ExpNegDeriv (illus1ExpNegSecond t) t := by
  refine hasDerivAt_piecewise_ge
    (f := fun u : ℝ ↦ -Real.exp (-u))
    (g := fun u : ℝ ↦ Real.exp 2 * (-(3 / 2) + 1 / (2 * (1 - (u + 2)) ^ 2)))
    (f' := fun u : ℝ ↦ Real.exp (-u))
    (g' := fun u : ℝ ↦ Real.exp 2 * (1 / (1 - (u + 2)) ^ 3))
    (-2) (fun u _ ↦ ((hasDerivAt_neg u).exp.neg).congr_deriv (by ring))
    (fun u hu ↦ ?_) (by norm_num) (by norm_num) t
  have hpos : 0 < 1 - (u + 2) := by linarith
  have hbase : HasDerivAt (fun v : ℝ ↦ 1 - (v + 2)) (-1) u :=
    ((hasDerivAt_const u 1).sub ((hasDerivAt_id u).add_const 2)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun v : ℝ ↦ (1 - (v + 2)) ^ 2) (-2 * (1 - (u + 2))) u := by
    have heq : (fun v : ℝ ↦ (1 - (v + 2)) ^ 2) = fun v : ℝ ↦ (1 - (v + 2)) * (1 - (v + 2)) :=
      funext fun v ↦ sq _
    rw [heq]; exact (hbase.mul hbase).congr_deriv (by ring)
  have hden : HasDerivAt (fun v : ℝ ↦ 2 * (1 - (v + 2)) ^ 2) (-4 * (1 - (u + 2))) u :=
    (hsq.const_mul 2).congr_deriv (by ring)
  have hinv : HasDerivAt (fun v : ℝ ↦ 1 / (2 * (1 - (v + 2)) ^ 2))
      (1 / (1 - (u + 2)) ^ 3) u := by
    refine ((hasDerivAt_const u 1).div hden (by positivity)).congr_deriv ?_
    field_simp [hpos.ne']; ring
  exact (((hasDerivAt_const u (-(3 / 2))).add hinv).const_mul (Real.exp 2)).congr_deriv (by ring)

private lemma continuous_illus1ExpNegSecond : Continuous illus1ExpNegSecond := by
  refine continuous_piecewise_ge (-2) (fun u _ ↦ by fun_prop) (fun u hu ↦ ?_) (by norm_num)
  have hpos : 0 < 1 - (u + 2) := by linarith
  fun_prop (disch := positivity)

private lemma contDiff_two_illus1ExpNeg : ContDiff ℝ 2 illus1ExpNeg := by
  have hd0 : deriv illus1ExpNeg = illus1ExpNegDeriv :=
    funext fun t ↦ (hasDerivAt_illus1ExpNeg t).deriv
  have hd1 : deriv illus1ExpNegDeriv = illus1ExpNegSecond :=
    funext fun t ↦ (hasDerivAt_illus1ExpNegDeriv t).deriv
  have h1 : ContDiff ℝ 1 illus1ExpNegDeriv := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_illus1ExpNegDeriv t).differentiableAt,
      by rw [hd1]; exact continuous_illus1ExpNegSecond⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun t ↦ (hasDerivAt_illus1ExpNeg t).differentiableAt,
    fun h ↦ by simp at h, by rwa [hd0]⟩

private lemma illus1ExpNegDeriv_neg (t : ℝ) : illus1ExpNegDeriv t < 0 := by
  dsimp only [illus1ExpNegDeriv]
  split_ifs with ht
  · exact neg_lt_zero.mpr (Real.exp_pos _)
  · have h1 : 1 < 1 - (t + 2) := by linarith
    have hsq : 1 < (1 - (t + 2)) ^ 2 := by nlinarith
    have hdiv : 1 / (2 * (1 - (t + 2)) ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos 2) (by linarith)

private lemma abs_illus1ExpNegDeriv_le (t : ℝ) :
    |illus1ExpNegDeriv t| ≤ (3 / 2) * Real.exp 2 := by
  dsimp only [illus1ExpNegDeriv]
  split_ifs with ht
  · rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    linarith [Real.exp_le_exp.mpr (show -t ≤ 2 by linarith), Real.exp_pos 2]
  · have h1 : 1 < 1 - (t + 2) := by linarith
    have hsq : 1 < (1 - (t + 2)) ^ 2 := by nlinarith
    have hdiv_pos : 0 < 1 / (2 * (1 - (t + 2)) ^ 2) := by positivity
    have hdiv_le : 1 / (2 * (1 - (t + 2)) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    rw [abs_mul, abs_of_pos (Real.exp_pos 2)]
    have habs : |-(3 / 2 : ℝ) + 1 / (2 * (1 - (t + 2)) ^ 2)| ≤ 3 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [Real.exp_pos 2]

private lemma abs_illus1ExpNegSecond_le (t : ℝ) : |illus1ExpNegSecond t| ≤ Real.exp 2 := by
  dsimp only [illus1ExpNegSecond]
  split_ifs with ht
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith)
  · have h1 : 1 < 1 - (t + 2) := by linarith
    have hcube : 1 < (1 - (t + 2)) ^ 3 := by nlinarith [sq_nonneg (1 - (t + 2))]
    have hdiv_pos : 0 < 1 / (1 - (t + 2)) ^ 3 := by positivity
    have hdiv_le : 1 / (1 - (t + 2)) ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [abs_mul, abs_of_pos (Real.exp_pos 2), abs_of_pos hdiv_pos]
    exact mul_le_of_le_one_right (Real.exp_pos 2).le hdiv_le

/-- Fast vector field `f(x, y, ξ) = x - y + ξ_x e_0` for Example 1 (`illustrations.tex:24`). -/
def illus1F (x y : EuclideanSpace ℝ (Fin 1)) (ξ : Fin 2 × Fin 2) :
    EuclideanSpace ℝ (Fin 1) :=
  x - y + (if ξ.1 = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus1F`. -/
theorem illus1F_def (x y : EuclideanSpace ℝ (Fin 1)) (ξ : Fin 2 × Fin 2) :
    illus1F x y ξ = x - y +
      (if ξ.1 = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by rfl

/-- Slow vector field `g(x, y, ξ)` for Example 1 (`illustrations.tex:25`), coinciding identically
with `2 y - exp(-y) e_0 - x + ξ_y e_0` for `y_0 ≥ -2` (in particular on `[-2, 2]` and along every
trajectory) and extended `C^2`-smoothly with bounded derivatives below `-2`. -/
def illus1G (x y : EuclideanSpace ℝ (Fin 1)) (ξ : Fin 2 × Fin 2) :
    EuclideanSpace ℝ (Fin 1) :=
  (2 : ℝ) • y - illus1ExpNeg (y.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - x +
    (if ξ.2 = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus1G`. -/
theorem illus1G_def (x y : EuclideanSpace ℝ (Fin 1)) (ξ : Fin 2 × Fin 2) :
    illus1G x y ξ =
      (2 : ℝ) • y - illus1ExpNeg (y.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - x +
        (if ξ.2 = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rfl

/-- For `y_0 ≥ -2` (in particular on `Metric.closedBall 0 2`), `illus1G` matches
`2 y - exp(-y) e_0 - x + ξ_y e_0` verbatim. -/
theorem illus1G_eq_exp_of_ge {x y : EuclideanSpace ℝ (Fin 1)} (hy : -2 ≤ y.ofLp 0)
    (ξ : Fin 2 × Fin 2) :
    illus1G x y ξ =
      (2 : ℝ) • y - Real.exp (-y.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - x +
        (if ξ.2 = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rw [illus1G_def, illus1ExpNeg_eq_of_ge hy]

/-- On `Metric.closedBall 0 2`, `illus1G` matches `2 y - exp(-y) e_0 - x + ξ_y e_0` verbatim. -/
theorem illus1G_eq_exp_of_mem_closedBall {x y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (ξ : Fin 2 × Fin 2) :
    illus1G x y ξ =
      (2 : ℝ) • y - Real.exp (-y.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - x +
        (if ξ.2 = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  have hy_norm : ‖y‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  exact illus1G_eq_exp_of_ge (abs_le.mp (vec1_norm_eq_abs y ▸ hy_norm)).1 ξ

/-- Fast equilibrium map `h(y) = y` for Example 1 (`illustrations.tex:20-29`). -/
def illus1H (y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := y

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus1H`. -/
theorem illus1H_def (y : EuclideanSpace ℝ (Fin 1)) : illus1H y = y := by rfl

/-- Stationary averaged fast field `f̄(x, y) = x - y` for Example 1 (`illustrations.tex:20-29`). -/
theorem avgFastField_illus1F (x y : EuclideanSpace ℝ (Fin 1)) :
    avgFastField illus1F illus1K illus1K_isUnichain x y = x - y := by
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [avgFastField_def, illus1K_stationary, illus1F_def, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, PiLp.smul_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.single_apply, smul_eq_mul]
  ring

/-- Stationary averaged slow field `ḡ(x, y)` for Example 1 (`illustrations.tex:20-29`). -/
theorem avgSlowField_illus1G (x y : EuclideanSpace ℝ (Fin 1)) :
    avgSlowField illus1G illus1K illus1K_isUnichain x y =
      (2 : ℝ) • y - illus1ExpNeg (y.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - x := by
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [avgSlowField_def, illus1K_stationary, illus1G_def, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, PiLp.smul_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.single_apply, smul_eq_mul]
  ring

/-- On `Metric.closedBall 0 2`, `avgSlowField illus1G` equals `2 y - exp(-y) e_0 - x`. -/
theorem avgSlowField_illus1G_eq_exp_of_mem_closedBall {x y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) :
    avgSlowField illus1G illus1K illus1K_isUnichain x y =
      (2 : ℝ) • y - Real.exp (-y.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - x := by
  have hy_norm : ‖y‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  rw [avgSlowField_illus1G, illus1ExpNeg_eq_of_ge (abs_le.mp (vec1_norm_eq_abs y ▸ hy_norm)).1]

/-- Existence and uniqueness of the Lambert-W equilibrium `y^* = exp(-y^*)` in `[0, 1]`. -/
theorem illus1_existsUnique_equilibrium :
    ∃! yStar : EuclideanSpace ℝ (Fin 1),
      yStar.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ yStar.ofLp 0 = Real.exp (-yStar.ofLp 0) := by
  let φ : ℝ → ℝ := fun t ↦ t - Real.exp (-t)
  have hφ0 : φ 0 ≤ 0 := by dsimp only [φ]; rw [neg_zero, Real.exp_zero]; norm_num
  have hφ1 : 0 ≤ φ 1 := by
    have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [φ]; linarith
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      (by fun_prop : Continuous φ).continuousOn ⟨hφ0, hφ1⟩
  have hφ_strict : StrictMono φ := fun a b hab ↦ by
    have hexp : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
    dsimp only [φ]; linarith
  refine ⟨EuclideanSpace.single (0 : Fin 1) tStar, ⟨?_, ?_⟩, ?_⟩
  · simpa only [vec1_single_apply] using htStar_mem
  · simpa only [vec1_single_apply] using sub_eq_zero.mp htStar_eq
  · intro y ⟨_, hy_eq⟩
    have hcoord : y.ofLp 0 = tStar := hφ_strict.injective <| by
      calc φ (y.ofLp 0) = y.ofLp 0 - Real.exp (-y.ofLp 0) := rfl
        _ = 0 := sub_eq_zero.mpr hy_eq
        _ = φ tStar := htStar_eq.symm
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa only [vec1_single_apply] using hcoord

/-- The unique Lambert-W equilibrium `y^*` solving `y^* = exp(-y^*)`. -/
def illus1YStar : EuclideanSpace ℝ (Fin 1) :=
  Classical.choose illus1_existsUnique_equilibrium.exists

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus1YStar`. -/
theorem illus1YStar_def :
    illus1YStar = Classical.choose illus1_existsUnique_equilibrium.exists := by rfl

/-- The equilibrium coordinate `illus1YStar.ofLp 0` lies in `[0, 1]`. -/
theorem illus1YStar_mem_Icc : illus1YStar.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec illus1_existsUnique_equilibrium.exists).1

/-- The equilibrium coordinate satisfies `illus1YStar.ofLp 0 = Real.exp (-illus1YStar.ofLp 0)`. -/
theorem illus1YStar_eq_exp : illus1YStar.ofLp 0 = Real.exp (-illus1YStar.ofLp 0) :=
  (Classical.choose_spec illus1_existsUnique_equilibrium.exists).2

/-- The equilibrium `illus1YStar` lies in `Metric.closedBall 0 R` for any `R ≥ 1`. -/
theorem illus1YStar_mem_closedBall_of_one_le {R : ℝ} (hR : 1 ≤ R) :
    illus1YStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := by
  simp only [Metric.mem_closedBall, dist_zero_right, vec1_norm_eq_abs]
  rcases illus1YStar_mem_Icc with ⟨h0, h1⟩
  rw [abs_of_nonneg h0]; linarith

/-- The equilibrium `illus1YStar` lies in `Metric.closedBall 0 2`. -/
theorem illus1YStar_mem_closedBall :
    illus1YStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
  illus1YStar_mem_closedBall_of_one_le (by norm_num)

/-- The averaged slow field vanishes at `(illus1H illus1YStar, illus1YStar)`. -/
theorem illus1YStar_avgSlowField :
    avgSlowField illus1G illus1K illus1K_isUnichain (illus1H illus1YStar) illus1YStar = 0 := by
  rw [avgSlowField_illus1G_eq_exp_of_mem_closedBall illus1YStar_mem_closedBall, illus1H_def]
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply, Fin.isValue,
    ↓reduceIte, smul_eq_mul, mul_one]
  linarith [illus1YStar_eq_exp]

/-- Canonical path-space Markov probability measure for Example 1 with initial distribution `ν`. -/
def illus1ProbMeas (ν : Measure (Fin 2 × Fin 2)) :
    Measure (ℕ → Fin 2 × Fin 2) :=
  TauCeti.Probability.markovChainLaw ν
    (Matrix.rowStochastic.toKernel (illus1K_isStochasticMatrix 0 0).toRowStochastic)

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus1ProbMeas`. -/
theorem illus1ProbMeas_def (ν : Measure (Fin 2 × Fin 2)) :
    illus1ProbMeas ν =
      TauCeti.Probability.markovChainLaw ν
        (Matrix.rowStochastic.toKernel
          (illus1K_isStochasticMatrix 0 0).toRowStochastic) := by rfl

/-- Canonical Markov noise sequence `(ξ_k)_{k ≥ 0}` on `ℕ → Fin 2 × Fin 2`. -/
def illus1Noise (k : ℕ) (ω : ℕ → Fin 2 × Fin 2) : Fin 2 × Fin 2 := ω k

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus1Noise`. -/
theorem illus1Noise_def (k : ℕ) (ω : ℕ → Fin 2 × Fin 2) : illus1Noise k ω = ω k := by rfl

private def illus1Pair (α β : ℝ) : ℕ → (ℕ → Fin 2 × Fin 2) → Vec1 × Vec1
  | 0, _ => (0, 0)
  | k + 1, ω =>
      let p := illus1Pair α β k ω
      (p.1 - α • illus1F p.1 p.2 (illus1Noise (k + 1) ω),
        p.2 - β • illus1G p.1 p.2 (illus1Noise (k + 1) ω))

/-- Fast iterate sequence `(x_k)` for Example 1 (`illustrations.tex:24`) initialized at
`x_0 = 0`. -/
def illus1X (α β : ℝ) (k : ℕ) (ω : ℕ → Fin 2 × Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  (illus1Pair α β k ω).1

/-- Slow iterate sequence `(y_k)` for Example 1 (`illustrations.tex:25`) initialized at
`y_0 = 0`. -/
def illus1Y (α β : ℝ) (k : ℕ) (ω : ℕ → Fin 2 × Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  (illus1Pair α β k ω).2

/-- Initial fast iterate `illus1X α β 0 ω = 0`. -/
@[simp]
theorem illus1X_zero (α β : ℝ) (ω : ℕ → Fin 2 × Fin 2) : illus1X α β 0 ω = 0 := by rfl

/-- Initial slow iterate `illus1Y α β 0 ω = 0`. -/
@[simp]
theorem illus1Y_zero (α β : ℝ) (ω : ℕ → Fin 2 × Fin 2) : illus1Y α β 0 ω = 0 := by rfl

/-- Recursive fast update for `illus1X`. -/
@[simp]
theorem illus1X_succ (α β : ℝ) (k : ℕ) (ω : ℕ → Fin 2 × Fin 2) :
    illus1X α β (k + 1) ω = illus1X α β k ω -
      α • illus1F (illus1X α β k ω) (illus1Y α β k ω) (illus1Noise (k + 1) ω) := by rfl

/-- Recursive slow update for `illus1Y`. -/
@[simp]
theorem illus1Y_succ (α β : ℝ) (k : ℕ) (ω : ℕ → Fin 2 × Fin 2) :
    illus1Y α β (k + 1) ω = illus1Y α β k ω -
      β • illus1G (illus1X α β k ω) (illus1Y α β k ω) (illus1Noise (k + 1) ω) := by rfl

/-- The iterates `(illus1X, illus1Y)` satisfy the TTSA recursion with `(illus1F, illus1G)`. -/
theorem illus1_isTTSARecursion (α β : ℝ) :
    IsTTSARecursion illus1F illus1G α β (illus1X α β) (illus1Y α β) illus1Noise :=
  fun _ _ ↦ ⟨rfl, rfl⟩

/-- Uniform invariant box `x_k ∈ [-3, 12]`, `y_k ∈ [-2, 11]` for `0 < α ≤ 1` and `0 < β ≤ 1 / 2`
(ensuring `y_k ≥ -2` and `AssumptionA1` on `Metric.closedBall 0 12`). -/
theorem illus1_iterate_mem_Icc {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2) (k : ℕ) (ω : ℕ → Fin 2 × Fin 2) :
    (illus1X α β k ω).ofLp 0 ∈ Set.Icc (-3 : ℝ) 12 ∧
      (illus1Y α β k ω).ofLp 0 ∈ Set.Icc (-2 : ℝ) 11 := by
  have hexp2_le : Real.exp 2 ≤ 9 := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  induction k with
  | zero =>
    simp only [illus1X_zero, illus1Y_zero, PiLp.zero_apply, Set.mem_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  | succ k ih =>
    rcases ih with ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
    have hξx_bounds : (if (illus1Noise (k + 1) ω).1 = 0 then (-1 : ℝ) else 1) ∈
        Set.Icc (-1 : ℝ) 1 := by split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    have hξy_bounds : (if (illus1Noise (k + 1) ω).2 = 0 then (-1 : ℝ) else 1) ∈
        Set.Icc (-1 : ℝ) 1 := by split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    have hx_eq : (illus1X α β (k + 1) ω).ofLp 0 =
        (1 - α) * (illus1X α β k ω).ofLp 0 +
          α * ((illus1Y α β k ω).ofLp 0 -
            (if (illus1Noise (k + 1) ω).1 = 0 then (-1 : ℝ) else 1)) := by
      rw [illus1X_succ, illus1F_def]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
        ↓reduceIte, smul_eq_mul, mul_one]; ring
    have hy_eq : (illus1Y α β (k + 1) ω).ofLp 0 =
        (1 - 2 * β) * (illus1Y α β k ω).ofLp 0 +
          β * ((illus1X α β k ω).ofLp 0 + Real.exp (-(illus1Y α β k ω).ofLp 0) -
            (if (illus1Noise (k + 1) ω).2 = 0 then (-1 : ℝ) else 1)) := by
      rw [illus1Y_succ, illus1G_eq_exp_of_ge hy_lo]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
        ↓reduceIte, smul_eq_mul, mul_one]; ring
    have hexp_lo : 0 ≤ Real.exp (-(illus1Y α β k ω).ofLp 0) := (Real.exp_pos _).le
    have hexp_hi : Real.exp (-(illus1Y α β k ω).ofLp 0) ≤ 9 :=
      (Real.exp_le_exp.mpr (by linarith)).trans hexp2_le
    exact ⟨⟨by rw [hx_eq]; nlinarith [hξx_bounds.1, hξx_bounds.2],
      by rw [hx_eq]; nlinarith [hξx_bounds.1, hξx_bounds.2]⟩,
      ⟨by rw [hy_eq]; nlinarith [hξy_bounds.1, hξy_bounds.2],
      by rw [hy_eq]; nlinarith [hξy_bounds.1, hξy_bounds.2]⟩⟩

/-- Example 1 satisfies Assumption `A.1` on `Metric.closedBall 0 12` for any measure `μ` on
`ℕ → Fin 2 × Fin 2` whenever `0 < α ≤ 1` and `0 < β ≤ 1 / 2`. -/
theorem illus1_assumptionA1 (μ : Measure (ℕ → Fin 2 × Fin 2))
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    AssumptionA1 μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 12)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 12) (illus1X α β) (illus1Y α β) := by
  refine ⟨isCompact_closedBall 0 12, isCompact_closedBall 0 12, fun k ↦ ⟨?_, ?_⟩⟩
  · exact Filter.Eventually.of_forall fun ω ↦ by
      rcases (illus1_iterate_mem_Icc hα0 hα1 hβ0 hβ1 k ω).1 with ⟨hlo, hhi⟩
      simp only [Metric.mem_closedBall, dist_zero_right, vec1_norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
  · exact Filter.Eventually.of_forall fun ω ↦ by
      rcases (illus1_iterate_mem_Icc hα0 hα1 hβ0 hβ1 k ω).2 with ⟨hlo, hhi⟩
      simp only [Metric.mem_closedBall, dist_zero_right, vec1_norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Any Markov noise process `(ξ_k)` with transition matrix `illus1K` satisfies Assumption `A.2`
with `L_K = 0`. -/
theorem illus1_assumptionA2_of_condProb {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {x y : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} {ξ : ℕ → Ω → Fin 2 × Fin 2}
    (hCond : ∀ k : ℕ, 1 ≤ k → ∀ ξ' : Fin 2 × Fin 2,
      μ[Set.indicator {ω | ξ (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) | stepSigmaAlgebra x y ξ k] =ᵐ[μ]
        fun ω ↦ illus1K (x k ω) (y k ω) (ξ k ω) ξ') :
    AssumptionA2 μ x y ξ illus1K 0 :=
  assumptionA2_of_condProb (fun _ _ _ _ ↦ rfl) illus1K_isUnichain hCond

private lemma illus1Pair_adapted (α β : ℝ) (k : ℕ) :
    Measurable[MeasureTheory.Filtration.piLE k] (illus1Pair α β k) := by
  refine ttsaPair_adapted
    (fun s ↦ (continuous_fst.sub continuous_snd).add continuous_const)
    (fun s ↦ ?_) (fun _ ↦ rfl) (fun _ _ ↦ rfl) k
  have hexp : Continuous (fun p : Vec1 × Vec1 ↦
      illus1ExpNeg (p.2.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    ((contDiff_two_illus1ExpNeg.continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).comp continuous_snd).smul continuous_const
  exact (((continuous_const (y := (2 : ℝ))).smul continuous_snd).sub hexp).sub continuous_fst
    |>.add continuous_const

/-- The canonical Markov chain process `(illus1X, illus1Y, illus1Noise)` under `illus1ProbMeas ν`
satisfies Assumption `A.2` with `L_K = 0`. -/
theorem illus1_assumptionA2 (ν : Measure (Fin 2 × Fin 2)) [IsProbabilityMeasure ν] (α β : ℝ) :
    AssumptionA2 (illus1ProbMeas ν) (illus1X α β) (illus1Y α β) illus1Noise illus1K 0 := by
  have hx : ∀ k, Measurable[MeasureTheory.Filtration.piLE k] (illus1X α β k) := fun k ↦
    measurable_fst.comp (illus1Pair_adapted α β k)
  have hy : ∀ k, Measurable[MeasureTheory.Filtration.piLE k] (illus1Y α β k) := fun k ↦
    measurable_snd.comp (illus1Pair_adapted α β k)
  exact assumptionA2_of_markovChainLaw (fun _ _ _ _ ↦ rfl) illus1K_isUnichain ν hx hy

/-- Example 1 satisfies Assumption `A.3` on `Metric.closedBall 0 R` for any `R : ℝ` with
`h = illus1H`, `L_f = 2`, and `μ_f = 1`. -/
theorem illus1_assumptionA3_on_closedBall (R : ℝ) :
    AssumptionA3 illus1F (avgFastField illus1F illus1K illus1K_isUnichain)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) illus1H 2 1 := by
  refine ⟨by norm_num, zero_lt_one, ?_, ?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ ξ
    have hdiff : illus1F x₁ y₁ ξ - illus1F x₂ y₂ ξ = (x₁ - x₂) - (y₁ - y₂) := by
      simp only [illus1F_def]; abel
    rw [hdiff]
    have hns := norm_sub_le (x₁ - x₂) (y₁ - y₂)
    linarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
  · intro x₁ _ x₂ _ y _
    rw [avgFastField_illus1F, avgFastField_illus1F, one_mul,
      show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel, real_inner_self_eq_norm_sq]
  · intro y hy
    exact ⟨hy, by rw [avgFastField_illus1F, illus1H_def, sub_self]⟩

/-- Example 1 satisfies Assumption `A.3` on `Metric.closedBall 0 2` with `h = illus1H`, `L_f = 2`,
and `μ_f = 1`. -/
theorem illus1_assumptionA3 :
    AssumptionA3 illus1F (avgFastField illus1F illus1K illus1K_isUnichain)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) illus1H 2 1 :=
  illus1_assumptionA3_on_closedBall 2

/-- Example 1 satisfies Assumption `A.4` on `Metric.closedBall 0 R` for any `R ≥ 1` with
`h = illus1H`, `yStar = illus1YStar`, `L_g = 2 + (3 / 2) * Real.exp 2`, and `μ_g = 1`. -/
theorem illus1_assumptionA4_on_closedBall {R : ℝ} (hR : 1 ≤ R) :
    AssumptionA4 illus1G (avgSlowField illus1G illus1K illus1K_isUnichain)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) illus1H illus1YStar
      (2 + (3 / 2) * Real.exp 2) 1 := by
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hlip_exp : ∀ t₁ t₂ : ℝ,
      |illus1ExpNeg t₁ - illus1ExpNeg t₂| ≤ (3 / 2) * Real.exp 2 * |t₁ - t₂| := by
    have hmono₁ : Monotone (fun u : ℝ ↦ (3 / 2) * Real.exp 2 * u - illus1ExpNeg u) :=
      monotone_of_hasDerivAt_nonneg
        (fun u ↦ ((hasDerivAt_id u).const_mul _).sub (hasDerivAt_illus1ExpNeg u))
        fun u ↦ by have h := (abs_le.mp (abs_illus1ExpNegDeriv_le u)).2; dsimp; linarith
    have hmono₂ : Monotone (fun u : ℝ ↦ (3 / 2) * Real.exp 2 * u + illus1ExpNeg u) :=
      monotone_of_hasDerivAt_nonneg
        (fun u ↦ ((hasDerivAt_id u).const_mul _).add (hasDerivAt_illus1ExpNeg u))
        fun u ↦ by have h := (abs_le.mp (abs_illus1ExpNegDeriv_le u)).1; dsimp; linarith
    intro t₁ t₂
    rcases le_total t₁ t₂ with h | h
    · have h1 := hmono₁ h; have h2 := hmono₂ h
      rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]; exact ⟨by linarith, by linarith⟩
    · have h1 := hmono₁ h; have h2 := hmono₂ h
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]; exact ⟨by linarith, by linarith⟩
  have hanti_exp : Antitone illus1ExpNeg :=
    antitone_of_hasDerivAt_nonpos hasDerivAt_illus1ExpNeg fun u ↦ (illus1ExpNegDeriv_neg u).le
  refine ⟨by positivity, zero_lt_one, ?_, illus1YStar_mem_closedBall_of_one_le hR,
    illus1YStar_avgSlowField, ?_⟩
  · intro x₁ x₂ y₁ y₂ ξ
    have hcoord : (illus1G x₁ y₁ ξ - illus1G x₂ y₂ ξ).ofLp 0 =
        2 * (y₁.ofLp 0 - y₂.ofLp 0) - (illus1ExpNeg (y₁.ofLp 0) - illus1ExpNeg (y₂.ofLp 0)) -
          (x₁.ofLp 0 - x₂.ofLp 0) := by
      rw [illus1G_def, illus1G_def]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
        ↓reduceIte, smul_eq_mul, mul_one]
      ring
    rw [vec1_norm_eq_abs, hcoord, vec1_norm_eq_abs, vec1_norm_eq_abs]
    have htri : |2 * (y₁.ofLp 0 - y₂.ofLp 0) -
        (illus1ExpNeg (y₁.ofLp 0) - illus1ExpNeg (y₂.ofLp 0)) - (x₁.ofLp 0 - x₂.ofLp 0)| ≤
        2 * |y₁.ofLp 0 - y₂.ofLp 0| + |illus1ExpNeg (y₁.ofLp 0) - illus1ExpNeg (y₂.ofLp 0)| +
          |x₁.ofLp 0 - x₂.ofLp 0| := by
      have h1 := abs_sub (2 * (y₁.ofLp 0 - y₂.ofLp 0) -
        (illus1ExpNeg (y₁.ofLp 0) - illus1ExpNeg (y₂.ofLp 0))) (x₁.ofLp 0 - x₂.ofLp 0)
      have h2 := abs_sub (2 * (y₁.ofLp 0 - y₂.ofLp 0))
        (illus1ExpNeg (y₁.ofLp 0) - illus1ExpNeg (y₂.ofLp 0))
      have h3 : |2 * (y₁.ofLp 0 - y₂.ofLp 0)| = 2 * |y₁.ofLp 0 - y₂.ofLp 0| := by
        rw [abs_mul, abs_of_pos zero_lt_two]
      linarith
    have hlexp := hlip_exp (y₁.ofLp 0) (y₂.ofLp 0)
    simp only [PiLp.sub_apply]
    nlinarith [abs_nonneg (x₁.ofLp 0 - x₂.ofLp 0), abs_nonneg (y₁.ofLp 0 - y₂.ofLp 0)]
  · intro y _
    rw [avgSlowField_illus1G, illus1H_def, one_mul, vec1_norm_eq_abs]
    have hyStar_ge : -2 ≤ illus1YStar.ofLp 0 := by
      rcases illus1YStar_mem_Icc with ⟨h0, _⟩; linarith
    have hval_star : illus1ExpNeg (illus1YStar.ofLp 0) = illus1YStar.ofLp 0 := by
      rw [illus1ExpNeg_eq_of_ge hyStar_ge, ← illus1YStar_eq_exp]
    have hinner : ⟪(2 : ℝ) • y - illus1ExpNeg (y.ofLp 0) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - y, y - illus1YStar⟫_ℝ =
        (y.ofLp 0 - illus1YStar.ofLp 0) ^ 2 +
          (illus1ExpNeg (illus1YStar.ofLp 0) - illus1ExpNeg (y.ofLp 0)) *
            (y.ofLp 0 - illus1YStar.ofLp 0) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Fin.isValue, ↓reduceIte, mul_one]
      rw [hval_star]
      ring
    rw [hinner, PiLp.sub_apply, sq_abs]
    have hmono_term : 0 ≤ (illus1ExpNeg (illus1YStar.ofLp 0) - illus1ExpNeg (y.ofLp 0)) *
        (y.ofLp 0 - illus1YStar.ofLp 0) := by
      rcases le_total (illus1YStar.ofLp 0) (y.ofLp 0) with h | h
      · exact mul_nonneg (sub_nonneg.mpr (hanti_exp h)) (sub_nonneg.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hanti_exp h)) (sub_nonpos.mpr h)
    linarith

/-- Example 1 satisfies Assumption `A.4` on `Metric.closedBall 0 2` with `h = illus1H`,
`yStar = illus1YStar`, `L_g = 2 + (3 / 2) * Real.exp 2`, and `μ_g = 1`. -/
theorem illus1_assumptionA4 :
    AssumptionA4 illus1G (avgSlowField illus1G illus1K illus1K_isUnichain)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) illus1H illus1YStar
      (2 + (3 / 2) * Real.exp 2) 1 :=
  illus1_assumptionA4_on_closedBall (by norm_num)

private lemma clmToMatrix_vec1_eq_smul_one {T : Vec1 →L[ℝ] Vec1} {c : ℝ}
    (hT : (T (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp 0 = c) :
    clmToMatrix T = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp only [clmToMatrix_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
    mul_one]
  exact hT

/-- Example 1 satisfies Assumption `B.1` at `(illus1H illus1YStar, illus1YStar)` with `M_2f = 0`
and `M_2g = Real.exp 2`. -/
theorem illus1_assumptionB1 :
    AssumptionB1 (avgFastField illus1F illus1K illus1K_isUnichain)
      (avgSlowField illus1G illus1K illus1K_isUnichain) illus1H illus1YStar 0 (Real.exp 2) := by
  let L_snd : (Vec1 × Vec1) →L[ℝ] ℝ := coordCLM1.comp (ContinuousLinearMap.snd ℝ Vec1 Vec1)
  let F_lin : (Vec1 × Vec1) →L[ℝ] Vec1 :=
    ContinuousLinearMap.fst ℝ Vec1 Vec1 - ContinuousLinearMap.snd ℝ Vec1 Vec1
  let G_lin : (Vec1 × Vec1) →L[ℝ] Vec1 :=
    (2 : ℝ) • ContinuousLinearMap.snd ℝ Vec1 Vec1 - ContinuousLinearMap.fst ℝ Vec1 Vec1
  let B_lin : (Vec1 × Vec1) →L[ℝ] Vec1 := singleCLM1.comp L_snd
  let T_smul : ℝ →L[ℝ] ((Vec1 × Vec1) →L[ℝ] Vec1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight B_lin
  have hf_eq : (fun p : Vec1 × Vec1 ↦
      avgFastField illus1F illus1K illus1K_isUnichain p.1 p.2) = F_lin := by
    ext p i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [avgFastField_illus1F]; rfl
  have hg_eq : (fun p : Vec1 × Vec1 ↦
      avgSlowField illus1G illus1K illus1K_isUnichain p.1 p.2) =
      fun p : Vec1 × Vec1 ↦ G_lin p - singleCLM1 (illus1ExpNeg (L_snd p)) := by
    ext p i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [avgSlowField_illus1G]
    dsimp only [G_lin, L_snd]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, singleCLM1_apply, coordCLM1_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    ring
  have hLsnd_norm : ‖L_snd‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [one_mul, Real.norm_eq_abs]; change |p.2.ofLp 0| ≤ ‖p‖; rw [← vec1_norm_eq_abs]
    exact norm_snd_le p
  have hB_norm : ‖B_lin‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul norm_singleCLM1_le hLsnd_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hT_norm : ‖T_smul‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
    rw [one_mul, Real.norm_eq_abs]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg r) fun v ↦ ?_
    have heq : T_smul r v = r • B_lin v := rfl
    rw [heq, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((B_lin.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hB_norm)) (abs_nonneg r)
  have hcd_f : ContDiff ℝ 2
      (fun p : Vec1 × Vec1 ↦ avgFastField illus1F illus1K illus1K_isUnichain p.1 p.2) := by
    rw [hf_eq]; exact F_lin.contDiff
  have hcd_g : ContDiff ℝ 2
      (fun p : Vec1 × Vec1 ↦ avgSlowField illus1G illus1K illus1K_isUnichain p.1 p.2) := by
    rw [hg_eq]
    exact G_lin.contDiff.sub
      (singleCLM1.contDiff.comp (contDiff_two_illus1ExpNeg.comp L_snd.contDiff))
  have hjxx : jacobianXX (avgFastField illus1F illus1K illus1K_isUnichain)
      (illus1H illus1YStar) illus1YStar = 1 := by
    have hfd : HasFDerivAt
        (fun x' : Vec1 ↦ avgFastField illus1F illus1K illus1K_isUnichain x' illus1YStar)
        (ContinuousLinearMap.id ℝ Vec1) illus1YStar := by
      have heq : (fun x' : Vec1 ↦ avgFastField illus1F illus1K illus1K_isUnichain x' illus1YStar) =
          fun x' : Vec1 ↦ x' - illus1YStar := funext fun x' ↦ avgFastField_illus1F x' illus1YStar
      rw [heq]; exact (hasFDerivAt_id illus1YStar).sub_const illus1YStar
    rw [jacobianXX_def, illus1H_def, partialFDerivFst_def, hfd.fderiv,
      ← one_smul ℝ (1 : Matrix _ _ _)]
    exact clmToMatrix_vec1_eq_smul_one (vec1_single_apply 1)
  refine ⟨le_rfl, (Real.exp_pos 2).le, hcd_f, hcd_g, fun p ↦ ?_, fun p ↦ ?_, ?_, ?_⟩
  · rw [hf_eq]
    have h1 : iteratedFDeriv ℝ 1 F_lin =
        fun _ ↦ (continuousMultilinearCurryFin1 ℝ (Vec1 × Vec1) Vec1).symm F_lin :=
      funext fun x ↦ by
        ext m; rw [iteratedFDeriv_one_apply, F_lin.fderiv]; rfl
    have h0 : iteratedFDeriv ℝ 2 F_lin p = 0 := by
      ext m; rw [iteratedFDeriv_succ_apply_left, h1, fderiv_const_apply]
      simp only [zero_apply]
    rw [h0, norm_zero]
  · rw [hg_eq]
    let g_fn : (Vec1 × Vec1) → Vec1 := fun q ↦ G_lin q - singleCLM1 (illus1ExpNeg (L_snd q))
    let D1 : (Vec1 × Vec1) → (Vec1 × Vec1) →L[ℝ] Vec1 :=
      fun q ↦ G_lin - T_smul (illus1ExpNegDeriv (L_snd q))
    have hD1 : ∀ q, HasFDerivAt g_fn (D1 q) q := fun q ↦ by
      have hcomp : HasFDerivAt (fun r : Vec1 × Vec1 ↦ singleCLM1 (illus1ExpNeg (L_snd r)))
          (singleCLM1.comp ((illus1ExpNegDeriv (L_snd q)) • L_snd)) q :=
        singleCLM1.hasFDerivAt.comp q
          ((hasDerivAt_illus1ExpNeg (L_snd q)).comp_hasFDerivAt q L_snd.hasFDerivAt)
      have heq_clm : singleCLM1.comp ((illus1ExpNegDeriv (L_snd q)) • L_snd) =
          T_smul (illus1ExpNegDeriv (L_snd q)) :=
        ContinuousLinearMap.ext fun v ↦
          singleCLM1.map_smul (illus1ExpNegDeriv (L_snd q)) (L_snd v)
      rw [heq_clm] at hcomp
      exact G_lin.hasFDerivAt.sub hcomp
    have hfderiv1 : fderiv ℝ g_fn = D1 := funext fun q ↦ (hD1 q).fderiv
    have hD2 : HasFDerivAt D1 (-(T_smul.comp ((illus1ExpNegSecond (L_snd p)) • L_snd))) p :=
      (T_smul.hasFDerivAt.comp p
        ((hasDerivAt_illus1ExpNegDeriv (L_snd p)).comp_hasFDerivAt p
          L_snd.hasFDerivAt)).const_sub G_lin
    have hcur : ‖iteratedFDeriv ℝ 2 g_fn p‖ = ‖fderiv ℝ (fderiv ℝ g_fn) p‖ := by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two g_fn p,
        LinearIsometryEquiv.norm_map]
    change ‖iteratedFDeriv ℝ 2 g_fn p‖ ≤ Real.exp 2
    rw [hcur, hfderiv1, hD2.fderiv, norm_neg]
    have hc := ContinuousLinearMap.opNorm_comp_le T_smul
      ((illus1ExpNegSecond (L_snd p)) • L_snd)
    have hs : ‖(illus1ExpNegSecond (L_snd p)) • L_snd‖ ≤ Real.exp 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := abs_illus1ExpNegSecond_le (L_snd p)
      have h2 := abs_nonneg (illus1ExpNegSecond (L_snd p))
      nlinarith [hLsnd_norm, norm_nonneg L_snd, Real.exp_pos 2]
    nlinarith [norm_nonneg ((illus1ExpNegSecond (L_snd p)) • L_snd)]
  · rw [hjxx]; exact Matrix.isHurwitzStable_neg_one
  · have hjxy : jacobianXY (avgFastField illus1F illus1K illus1K_isUnichain)
        (illus1H illus1YStar) illus1YStar = (-1 : ℝ) • 1 := by
      have hfd : HasFDerivAt
          (fun y' : Vec1 ↦ avgFastField illus1F illus1K illus1K_isUnichain illus1YStar y')
          (-ContinuousLinearMap.id ℝ Vec1) illus1YStar := by
        have heq :
            (fun y' : Vec1 ↦ avgFastField illus1F illus1K illus1K_isUnichain illus1YStar y') =
              fun y' : Vec1 ↦ illus1YStar - y' :=
          funext fun y' ↦ avgFastField_illus1F illus1YStar y'
        rw [heq]; exact (hasFDerivAt_id illus1YStar).const_sub illus1YStar
      rw [jacobianXY_def, illus1H_def, partialFDerivSnd_def, hfd.fderiv]
      exact clmToMatrix_vec1_eq_smul_one (by simp only [neg_apply,
        ContinuousLinearMap.id_apply, PiLp.neg_apply, vec1_single_apply])
    have hjyx : jacobianYX (avgSlowField illus1G illus1K illus1K_isUnichain)
        (illus1H illus1YStar) illus1YStar = (-1 : ℝ) • 1 := by
      have hfd : HasFDerivAt
          (fun x' : Vec1 ↦ avgSlowField illus1G illus1K illus1K_isUnichain x' illus1YStar)
          (-ContinuousLinearMap.id ℝ Vec1) illus1YStar := by
        have heq :
            (fun x' : Vec1 ↦ avgSlowField illus1G illus1K illus1K_isUnichain x' illus1YStar) =
              fun x' : Vec1 ↦
                ((2 : ℝ) • illus1YStar -
                  illus1ExpNeg (illus1YStar.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) -
                  x' := funext fun x' ↦ avgSlowField_illus1G x' illus1YStar
        rw [heq]; exact (hasFDerivAt_id illus1YStar).const_sub _
      rw [jacobianYX_def, illus1H_def, partialFDerivFst_def, hfd.fderiv]
      exact clmToMatrix_vec1_eq_smul_one (by simp only [neg_apply,
        ContinuousLinearMap.id_apply, PiLp.neg_apply, vec1_single_apply])
    have hjyy : jacobianYY (avgSlowField illus1G illus1K illus1K_isUnichain)
        (illus1H illus1YStar) illus1YStar = (2 + Real.exp (-illus1YStar.ofLp 0)) • 1 := by
      have hyStar_ge : -2 ≤ illus1YStar.ofLp 0 := by
        rcases illus1YStar_mem_Icc with ⟨h0, _⟩; linarith
      have hderiv_val :
          illus1ExpNegDeriv (illus1YStar.ofLp 0) = -Real.exp (-illus1YStar.ofLp 0) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hyStar_ge h
      have hfd : HasFDerivAt
          (fun y' : Vec1 ↦ avgSlowField illus1G illus1K illus1K_isUnichain illus1YStar y')
          ((2 : ℝ) • ContinuousLinearMap.id ℝ Vec1 -
            singleCLM1.comp ((illus1ExpNegDeriv (illus1YStar.ofLp 0)) • coordCLM1))
          illus1YStar := by
        have heq :
            (fun y' : Vec1 ↦ avgSlowField illus1G illus1K illus1K_isUnichain illus1YStar y') =
              fun y' : Vec1 ↦
                (2 : ℝ) • y' - singleCLM1 (illus1ExpNeg (coordCLM1 y')) - illus1YStar := by
          ext y' i; obtain rfl : i = 0 := Subsingleton.elim i 0
          rw [avgSlowField_illus1G, singleCLM1_apply, coordCLM1_apply]
          simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
            smul_eq_mul, mul_one]
        rw [heq]
        exact (((hasFDerivAt_id illus1YStar).const_smul (2 : ℝ)).sub
          (singleCLM1.hasFDerivAt.comp illus1YStar
            ((hasDerivAt_illus1ExpNeg (coordCLM1 illus1YStar)).comp_hasFDerivAt
              illus1YStar coordCLM1.hasFDerivAt))).sub_const illus1YStar
      rw [jacobianYY_def, illus1H_def, partialFDerivSnd_def, hfd.fderiv]
      refine clmToMatrix_vec1_eq_smul_one ?_
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, singleCLM1_apply, coordCLM1_apply, hderiv_val,
        smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte]
      ring
    have hdelta : schurComplementDelta (avgFastField illus1F illus1K illus1K_isUnichain)
        (avgSlowField illus1G illus1K illus1K_isUnichain) illus1H illus1YStar =
        (1 + Real.exp (-illus1YStar.ofLp 0)) • 1 := by
      rw [schurComplementDelta_def, hjyy, hjyx, hjxx, hjxy, inv_one, Matrix.mul_one,
        smul_mul_smul_comm]
      ext i j; obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 :=
        Subsingleton.elim j 0
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_one, Matrix.one_apply,
        ↓reduceIte, smul_eq_mul]
      ring
    rw [hdelta, ← neg_smul]
    exact (Matrix.isHurwitzStable_smul_one_iff _).mpr
      (by linarith [Real.exp_pos (-illus1YStar.ofLp 0)])

end Illustration1

/-! ### 3. Appendix F.2: 2D Circle-Stabilized Escape TTSA (`illustrations.tex:137-144`) -/

section Illustration2

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Uniform two-state Rademacher transition matrix `1 / 2` on `Fin 2`. -/
def illus2K (_ _ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus2K`. -/
theorem illus2K_def (x y : EuclideanSpace ℝ (Fin 2)) :
    illus2K x y = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by rfl

/-- The transition matrix `illus2K x y` is row-stochastic for all `(x, y)`. -/
theorem illus2K_isStochasticMatrix (x y : EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.IsStochasticMatrix (illus2K x y) :=
  ⟨fun _ _ ↦ by simp only [illus2K_def, Matrix.of_apply]; norm_num,
   fun _ ↦ by simp only [illus2K_def, Fin.sum_univ_two, Matrix.of_apply]; norm_num⟩

/-- The transition matrix `illus2K x y` is unichain for all `(x, y)`. -/
theorem illus2K_isUnichain (x y : EuclideanSpace ℝ (Fin 2)) : (illus2K x y).IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos (illus2K_isStochasticMatrix x y)]
  exact ⟨0, fun _ ↦ ⟨1, by simp only [pow_one, illus2K_def, Matrix.of_apply]; norm_num⟩⟩

/-- The unique stationary distribution of `illus2K x y` is uniform (`1 / 2` on each state). -/
theorem illus2K_stationary (x y : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2) :
    (illus2K_isUnichain x y).stationary ξ = 1 / 2 := by
  let π₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hprob : ProbabilityTheory.IsProbDist π₀ :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun _ ↦ by norm_num, by simp only [π₀, Fin.sum_univ_two]; norm_num⟩
  have hstat : ProbabilityTheory.IsStationaryMeasure (illus2K x y) π₀ := by
    rw [ProbabilityTheory.isStationaryMeasure_iff]
    ext j
    simp only [π₀, illus2K_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  exact (congrFun ((illus2K_isUnichain x y).eq_stationary hprob hstat) ξ).symm

/-- Fast vector field `f(x, y, ξ) = x - y + (1 / 10) (±1) e_0` for Example 2
(`illustrations.tex:140`). -/
def illus2F (x y : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  x - y + ((1 / 10 : ℝ) * (if ξ = 0 then (-1 : ℝ) else 1)) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus2F`. -/
theorem illus2F_def (x y : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2) :
    illus2F x y ξ = x - y +
      ((1 / 10 : ℝ) * (if ξ = 0 then (-1 : ℝ) else 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- Slow vector field `g(x, y, ξ) = ‖x - y‖^{-γ} (x - y) + tanh(‖y‖^2 - 1) y` for Example 2
(`illustrations.tex:141`). -/
def illus2G (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) (_ : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  (if x = y then 0 else ‖x - y‖ ^ (-γ) • (x - y)) + Real.tanh (‖y‖ ^ 2 - 1) • y

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus2G`. -/
theorem illus2G_def (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2) :
    illus2G γ x y ξ =
      (if x = y then 0 else ‖x - y‖ ^ (-γ) • (x - y)) + Real.tanh (‖y‖ ^ 2 - 1) • y := by rfl

/-- Fast equilibrium map `h(y) = y` for Example 2 (`illustrations.tex:137-144`). -/
def illus2H (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := y

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus2H`. -/
theorem illus2H_def (y : EuclideanSpace ℝ (Fin 2)) : illus2H y = y := by rfl

/-- Initial fast iterate `x_0 = [1, 0]` for Example 2 (`illustrations.tex:136`). -/
def illus2X0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus2X0`. -/
theorem illus2X0_def : illus2X0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- Initial slow iterate `y_0 = [1, 1 / 10]` for Example 2 (`illustrations.tex:136`). -/
def illus2Y0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 / 10 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus2Y0`. -/
theorem illus2Y0_def :
    illus2Y0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 / 10 : ℝ) := by rfl

/-- Stationary averaged fast field `f̄(x, y) = x - y` for Example 2
(`illustrations.tex:137-144`). -/
theorem avgFastField_illus2F (x y : EuclideanSpace ℝ (Fin 2)) :
    avgFastField illus2F illus2K illus2K_isUnichain x y = x - y := by
  ext i; fin_cases i <;>
    (simp only [avgFastField_def, illus2K_stationary, illus2F_def, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply,
      smul_eq_mul]; ring)

/-- Stationary averaged slow field `ḡ(x, y) = illus2G γ x y 0` for Example 2
(`illustrations.tex:137-144`). -/
theorem avgSlowField_illus2G (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    avgSlowField (illus2G γ) illus2K illus2K_isUnichain x y =
      (if x = y then 0 else ‖x - y‖ ^ (-γ) • (x - y)) + Real.tanh (‖y‖ ^ 2 - 1) • y := by
  rw [avgSlowField_def, Fin.sum_univ_two]
  simp only [illus2K_stationary, illus2G_def]
  rw [← add_smul]
  norm_num

/-- Uniform Rademacher initial distribution `(1 / 2, 1 / 2)` on `Fin 2`. -/
def illus2InitMeasure : Measure (Fin 2) :=
  (PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)).toMeasure

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus2InitMeasure`. -/
theorem illus2InitMeasure_def :
    illus2InitMeasure =
      (PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
        (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)).toMeasure := by rfl

/-- `illus2InitMeasure` is a probability measure. -/
private instance instIsProbabilityMeasureIllus2InitMeasure :
    IsProbabilityMeasure illus2InitMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Canonical path-space Rademacher probability measure for Example 2. -/
def illus2ProbMeas : Measure (ℕ → Fin 2) :=
  TauCeti.Probability.markovChainLaw illus2InitMeasure
    (Matrix.rowStochastic.toKernel (illus2K_isStochasticMatrix 0 0).toRowStochastic)

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus2ProbMeas`. -/
theorem illus2ProbMeas_def :
    illus2ProbMeas =
      TauCeti.Probability.markovChainLaw illus2InitMeasure
        (Matrix.rowStochastic.toKernel
          (illus2K_isStochasticMatrix 0 0).toRowStochastic) := by rfl

/-- Canonical Rademacher noise sequence `(ξ_k)_{k ≥ 0}` on `ℕ → Fin 2`. -/
def illus2Noise (k : ℕ) (ω : ℕ → Fin 2) : Fin 2 := ω k

/-- Definitional expansion of `Papers.arxiv_2609_20409.illus2Noise`. -/
theorem illus2Noise_def (k : ℕ) (ω : ℕ → Fin 2) : illus2Noise k ω = ω k := by rfl

private def illus2Pair (α β γ : ℝ) : ℕ → (ℕ → Fin 2) → Vec2 × Vec2
  | 0, _ => (illus2X0, illus2Y0)
  | k + 1, ω =>
      let p := illus2Pair α β γ k ω
      (p.1 - α • illus2F p.1 p.2 (illus2Noise (k + 1) ω),
        p.2 - β • illus2G γ p.1 p.2 (illus2Noise (k + 1) ω))

/-- Fast iterate sequence `(x_k)` for Example 2 (`illustrations.tex:140`) initialized at
`illus2X0`. -/
def illus2X (α β γ : ℝ) (k : ℕ) (ω : ℕ → Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  (illus2Pair α β γ k ω).1

/-- Slow iterate sequence `(y_k)` for Example 2 (`illustrations.tex:141`) initialized at
`illus2Y0`. -/
def illus2Y (α β γ : ℝ) (k : ℕ) (ω : ℕ → Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  (illus2Pair α β γ k ω).2

/-- Initial fast iterate `illus2X α β γ 0 ω = illus2X0`. -/
@[simp]
theorem illus2X_zero (α β γ : ℝ) (ω : ℕ → Fin 2) : illus2X α β γ 0 ω = illus2X0 := by rfl

/-- Initial slow iterate `illus2Y α β γ 0 ω = illus2Y0`. -/
@[simp]
theorem illus2Y_zero (α β γ : ℝ) (ω : ℕ → Fin 2) : illus2Y α β γ 0 ω = illus2Y0 := by rfl

/-- Recursive fast update for `illus2X`. -/
@[simp]
theorem illus2X_succ (α β γ : ℝ) (k : ℕ) (ω : ℕ → Fin 2) :
    illus2X α β γ (k + 1) ω =
      illus2X α β γ k ω -
        α • illus2F (illus2X α β γ k ω) (illus2Y α β γ k ω) (illus2Noise (k + 1) ω) := by rfl

/-- Recursive slow update for `illus2Y`. -/
@[simp]
theorem illus2Y_succ (α β γ : ℝ) (k : ℕ) (ω : ℕ → Fin 2) :
    illus2Y α β γ (k + 1) ω =
      illus2Y α β γ k ω -
        β • illus2G γ (illus2X α β γ k ω) (illus2Y α β γ k ω) (illus2Noise (k + 1) ω) := by rfl

/-- The iterates `(illus2X, illus2Y)` satisfy the TTSA recursion with `(illus2F, illus2G γ)`. -/
theorem illus2_isTTSARecursion (α β γ : ℝ) :
    IsTTSARecursion illus2F (illus2G γ) α β (illus2X α β γ) (illus2Y α β γ) illus2Noise :=
  fun _ _ ↦ ⟨rfl, rfl⟩

/-- Any Markov noise process `(ξ_k)` with transition matrix `illus2K` satisfies Assumption `A.2`
with `L_K = 0`. -/
theorem illus2_assumptionA2_of_condProb {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {x y : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {ξ : ℕ → Ω → Fin 2}
    (hCond : ∀ k : ℕ, 1 ≤ k → ∀ ξ' : Fin 2,
      μ[Set.indicator {ω | ξ (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) | stepSigmaAlgebra x y ξ k] =ᵐ[μ]
        fun ω ↦ illus2K (x k ω) (y k ω) (ξ k ω) ξ') :
    AssumptionA2 μ x y ξ illus2K 0 :=
  assumptionA2_of_condProb (fun _ _ _ _ ↦ rfl) illus2K_isUnichain hCond

private lemma continuous_escapeTerm {γ : ℝ} (hγ : γ < 1) :
    Continuous (fun v : Vec2 ↦ if v = 0 then (0 : Vec2) else ‖v‖ ^ (-γ) • v) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    have hphi0 : (if (0 : Vec2) = 0 then (0 : Vec2) else ‖(0 : Vec2)‖ ^ (-γ) • 0) = 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [ContinuousAt, hphi0, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun w : Vec2 ↦ ‖if w = 0 then (0 : Vec2) else ‖w‖ ^ (-γ) • w‖) =
        fun w : Vec2 ↦ ‖w‖ ^ (1 - γ) := by
      ext w
      by_cases hw : w = 0
      · simp only [hw, ↓reduceIte, norm_zero, Real.zero_rpow (sub_pos.mpr hγ).ne']
      · simp only [hw, ↓reduceIte, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _)]
        conv_rhs => rw [show 1 - γ = -γ + 1 by ring]
        rw [Real.rpow_add (norm_pos_iff.mpr hw), Real.rpow_one]
    rw [hnorm, ← Real.zero_rpow (sub_pos.mpr hγ).ne']
    exact (continuousAt_id.rpow continuousAt_const (Or.inr (sub_pos.mpr hγ))).tendsto.comp
      tendsto_norm_zero
  · refine ContinuousAt.congr
      ((continuousAt_id.norm.rpow continuousAt_const
        (Or.inl (norm_ne_zero_iff.mpr hv))).smul continuousAt_id)
      (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hv) fun w hw ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h hw).symm)

private lemma continuous_real_tanh : Continuous Real.tanh := by
  have heq : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Joint continuity of `illus2G γ` on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` for
all `γ < 1` (in particular `γ ∈ (0, 1)`). -/
theorem illus2G_continuous {γ : ℝ} (hγ : γ < 1) (ξ : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      illus2G γ p.1 p.2 ξ) := by
  have h1 : Continuous (fun p : Vec2 × Vec2 ↦
      if p.1 = p.2 then (0 : Vec2) else ‖p.1 - p.2‖ ^ (-γ) • (p.1 - p.2)) := by
    have heq : (fun p : Vec2 × Vec2 ↦
        if p.1 = p.2 then (0 : Vec2) else ‖p.1 - p.2‖ ^ (-γ) • (p.1 - p.2)) =
        fun p : Vec2 × Vec2 ↦ if p.1 - p.2 = 0 then 0 else ‖p.1 - p.2‖ ^ (-γ) • (p.1 - p.2) := by
      ext p; simp only [sub_eq_zero]
    rw [heq]
    exact (continuous_escapeTerm hγ).comp (continuous_fst.sub continuous_snd)
  have h2 : Continuous (fun p : Vec2 × Vec2 ↦ Real.tanh (‖p.2‖ ^ 2 - 1) • p.2) :=
    (continuous_real_tanh.comp ((continuous_snd.norm.pow 2).sub continuous_const)).smul
      continuous_snd
  have heqG : (fun p : Vec2 × Vec2 ↦ illus2G γ p.1 p.2 ξ) =
      fun p : Vec2 × Vec2 ↦
        (if p.1 = p.2 then 0 else ‖p.1 - p.2‖ ^ (-γ) • (p.1 - p.2)) +
          Real.tanh (‖p.2‖ ^ 2 - 1) • p.2 := funext fun p ↦ illus2G_def γ p.1 p.2 ξ
  rw [heqG]
  exact h1.add h2

/-- Joint continuity of `avgSlowField (illus2G γ)` on `ℝ² × ℝ²` for all `γ < 1`. -/
theorem avgSlowField_illus2G_continuous {γ : ℝ} (hγ : γ < 1) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      avgSlowField (illus2G γ) illus2K illus2K_isUnichain p.1 p.2) := by
  have heq : (fun p : Vec2 × Vec2 ↦
      avgSlowField (illus2G γ) illus2K illus2K_isUnichain p.1 p.2) =
      fun p : Vec2 × Vec2 ↦ illus2G γ p.1 p.2 0 :=
    funext fun p ↦ (avgSlowField_illus2G γ p.1 p.2).trans (illus2G_def γ p.1 p.2 0).symm
  rw [heq]
  exact illus2G_continuous hγ 0

private lemma illus2Pair_adapted (α β : ℝ) {γ : ℝ} (hγ : γ < 1) (k : ℕ) :
    Measurable[MeasureTheory.Filtration.piLE k] (illus2Pair α β γ k) :=
  ttsaPair_adapted
    (fun _ ↦ (continuous_fst.sub continuous_snd).add continuous_const)
    (fun s ↦ illus2G_continuous hγ s)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) k

/-- The canonical Rademacher process `(illus2X, illus2Y, illus2Noise)` under `illus2ProbMeas`
satisfies Assumption `A.2` with `L_K = 0` for `γ < 1`. -/
theorem illus2_assumptionA2 {α β γ : ℝ} (hγ : γ < 1) :
    AssumptionA2 illus2ProbMeas (illus2X α β γ) (illus2Y α β γ) illus2Noise illus2K 0 := by
  have hx : ∀ k, Measurable[MeasureTheory.Filtration.piLE k] (illus2X α β γ k) := fun k ↦
    measurable_fst.comp (illus2Pair_adapted α β hγ k)
  have hy : ∀ k, Measurable[MeasureTheory.Filtration.piLE k] (illus2Y α β γ k) := fun k ↦
    measurable_snd.comp (illus2Pair_adapted α β hγ k)
  exact assumptionA2_of_markovChainLaw (fun _ _ _ _ ↦ rfl) illus2K_isUnichain illus2InitMeasure
    hx hy

/-- Example 2 satisfies Assumption `A.3` on `Metric.closedBall 0 2` with `h = illus2H`, `L_f = 2`,
and `μ_f = 1`. -/
theorem illus2_assumptionA3 :
    AssumptionA3 illus2F (avgFastField illus2F illus2K illus2K_isUnichain)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) illus2H 2 1 := by
  refine ⟨by norm_num, zero_lt_one, ?_, ?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ ξ
    have hdiff : illus2F x₁ y₁ ξ - illus2F x₂ y₂ ξ = (x₁ - x₂) - (y₁ - y₂) := by
      simp only [illus2F_def]; abel
    rw [hdiff]
    calc ‖(x₁ - x₂) - (y₁ - y₂)‖ ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := norm_sub_le _ _
      _ ≤ 2 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by linarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
  · intro x₁ _ x₂ _ y _
    rw [avgFastField_illus2F, avgFastField_illus2F, one_mul,
      show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel, real_inner_self_eq_norm_sq]
  · intro y hy
    exact ⟨hy, by rw [avgFastField_illus2F, illus2H_def, sub_self]⟩

/-- Example 2 violates Assumption `A.4` on `Metric.closedBall 0 R` for any `R ≥ 1`: both `y = 0`
and `y = e_0` (`‖e_0‖ = 1`) are equilibria of `y ↦ ḡ(h(y), y)`, ruling out one-point strong
monotonicity. -/
theorem illus2_not_assumptionA4 {γ R L_g μ_g : ℝ} (hR : 1 ≤ R)
    (yStar : EuclideanSpace ℝ (Fin 2)) :
    ¬ AssumptionA4 (illus2G γ) (avgSlowField (illus2G γ) illus2K illus2K_isUnichain)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) illus2H yStar L_g μ_g := by
  rintro ⟨_, hμg, _, _, _, hmono⟩
  have h0_mem : (0 : Vec2) ∈ Metric.closedBall (0 : Vec2) R := by
    simp only [Metric.mem_closedBall, dist_self, zero_le_one.trans hR]
  have he_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Metric.closedBall (0 : Vec2) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single,
      Real.norm_eq_abs, abs_one] using hR
  have hg0 : avgSlowField (illus2G γ) illus2K illus2K_isUnichain (illus2H 0) 0 = 0 := by
    simp only [avgSlowField_illus2G, illus2H_def, ↓reduceIte, norm_zero, sq, mul_zero, zero_sub,
      smul_zero, add_zero]
  have hge : avgSlowField (illus2G γ) illus2K illus2K_isUnichain
      (illus2H (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
    simp only [avgSlowField_illus2G, illus2H_def, ↓reduceIte, PiLp.norm_single,
      Real.norm_eq_abs, abs_one, one_pow, sub_self, Real.tanh_zero, zero_smul, add_zero]
  have h1 : μ_g * ‖(0 : Vec2) - yStar‖ ^ 2 ≤ 0 := by
    simpa only [hg0, inner_zero_left] using hmono 0 h0_mem
  have h2 : μ_g * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - yStar‖ ^ 2 ≤ 0 := by
    simpa only [hge, inner_zero_left] using hmono (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) he_mem
  have hy0 : (0 : Vec2) = yStar := sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    nlinarith [norm_nonneg ((0 : Vec2) - yStar), nonpos_of_mul_nonpos_right h1 hμg]
  have hye : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = yStar :=
    sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - yStar),
        nonpos_of_mul_nonpos_right h2 hμg]
  have hcontra : ((0 : Vec2).ofLp 0) = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 := by
    rw [hy0, ← hye]
  simp only [PiLp.zero_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one] at hcontra

end Illustration2

end Papers.arxiv_2609_20409
