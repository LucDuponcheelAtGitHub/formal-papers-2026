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

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Coupling.PseudoMinorization
public import Mathlib.Probability.Kernel.Irreducible
public import Papers.arxiv_2604_22055.ReplicaExchangeHarris

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Global Ergodicity and `O(√ε)` Gram Bias of Replica-Exchange CHMC (`arXiv:2604.22055v1`)

Formalizes symmetrized reversibility, Harris recurrence / total-variation ergodicity under
cold invariance plus local hot-chain minorization (`HotLocalSamplerAssumptions`), explicit
geometric TV convergence under cold invariance plus global `K`-step hot Doeblin minorization
(`HotSamplerAssumptions`), `O(√ε)` Gram perturbation bounds, and non-vacuity witnesses for
Section 4.4 of `arXiv:2604.22055v1`:

- `Papers.arxiv_2604_22055.symmetrizedReplicaExchangeKernel_isReversible`,
  `Papers.arxiv_2604_22055.symmetrizedReplicaExchangeKernel_invariant`: reversibility and
  stationarity of `Q ∘ P_ε ∘ Q` with respect to `jointTargetMeasure V ξ ε`.
- `Papers.arxiv_2604_22055.isHarrisRecurrent_replicaExchangeKernel`,
  `Papers.arxiv_2604_22055.isIrreducible_replicaExchangeKernel`,
  `Papers.arxiv_2604_22055.isAperiodicGeneral_replicaExchangeKernel`,
  `Papers.arxiv_2604_22055.replicaExchangeKernel_tvDist_tendsto`,
  `Papers.arxiv_2604_22055.replicaExchangeKernel_invariant_unique`: **Repaired Theorem 4.4**
  under `[IsMarkovKernel P_cold]`, `P_cold.Invariant (manifoldTargetMeasure V ξ)`, and
  `HotLocalSamplerAssumptions` (Harris recurrence + local closed-ball minorization of `P_hot ^ K`,
  without component-wise cold minorization or global hot Doeblin minorization on `ℝ^n`).
- `Papers.arxiv_2604_22055.isDoeblinMinorized_replicaExchangeKernel_sq`,
  `Papers.arxiv_2604_22055.replicaExchangeKernel_tvDist_rate`: explicit geometric TV mixing rate
  under `[IsMarkovKernel P_cold]`, `P_cold.Invariant`, and global `HotSamplerAssumptions`.
- `Papers.arxiv_2604_22055.isDoeblinMinorized_gramReplicaExchangeKernel_sq_uniform`,
  `gramReplicaExchange_tvDist_bias_le`: **Repaired Theorem 4.5**, establishing uniform
  `ε`-independent 2-step Doeblin minorization,
  existence/uniqueness/TV convergence of `\widehat{\Pi}`, and `‖\widehat{\Pi} - \Pi‖_{TV} ≤ C √ε`
  under `[IsMarkovKernel P_cold]`, `P_cold.Invariant`, and `ε`-uniform `HotSamplerAssumptions`.
- `Papers.arxiv_2604_22055.componentResetKernel`,
  `Papers.arxiv_2604_22055.exists_samplerAssumptions_of_partition`,
  `Papers.arxiv_2604_22055.exists_samplerAssumptions_univ`: non-vacuity witnesses including a
  cold chain strictly trapped inside each disconnected manifold component.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Section 4.2 (Theorems 4.4 and 4.5).

## Formalization Notes

See `README.md#formalization-notes` and `ErrataMarkovAndC3.lean`:
`replicaExchangeKernel = exactExchangeKernel ∘ₖ indepEvolutionKernel` is invariant for
`jointTargetMeasure` rather than reversible in general, `1 - α` need not be strictly positive when
`r ≥ 1`, and Theorems 4.4 and 4.5 require only `[IsMarkovKernel P_cold]` and
`P_cold.Invariant (manifoldTargetMeasure V ξ)` on the cold chain (satisfied in particular by any
`μ`-reversible cold kernel as in Assumption 4.1(i), without assuming component-wise cold Doeblin
minorization), together with `HotLocalSamplerAssumptions` in Theorem 4.4 or `ε`-uniform
`HotSamplerAssumptions` in Theorem 4.5.
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

section SymmetrizedReversibility

variable {n m : ℕ}

private lemma measurable_ind1_mk {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable (fun x : α ↦ S.indicator (1 : α → ℝ≥0∞) x) :=
  measurable_one.indicator hS

private lemma measurable_ind_mul_ind {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : γ → α} {g : γ → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : γ ↦ A.indicator (1 : α → ℝ≥0∞) (f x) * B.indicator 1 (g x)) := by
  have h1 : Measurable fun x : γ ↦ A.indicator (1 : α → ℝ≥0∞) (f x) :=
    (measurable_ind1_mk hA).comp hf
  have h2 : Measurable fun x : γ ↦ B.indicator (1 : β → ℝ≥0∞) (g x) :=
    (measurable_ind1_mk hB).comp hg
  change Measurable ((fun x : γ ↦ A.indicator (1 : α → ℝ≥0∞) (f x)) *
    (fun x : γ ↦ B.indicator (1 : β → ℝ≥0∞) (g x)))
  exact h1.mul h2

private lemma setLIntegral_eq_lintegral_ind_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X : Set α} (hX : MeasurableSet X) (f : α → ℝ≥0∞) :
    ∫⁻ x in X, f x ∂μ = ∫⁻ x, X.indicator (1 : α → ℝ≥0∞) x * f x ∂μ := by
  rw [← lintegral_indicator hX]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ X <;> simp [hx]

private lemma lintegral_reversible_swap
    {α : Type*} [MeasurableSpace α] {κ : Kernel α α} [IsFiniteKernel κ]
    {μ : Measure α} [SigmaFinite μ] (hrev : κ.IsReversible μ)
    {f : α → α → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ x, ∫⁻ y, f x y ∂(κ x) ∂μ = ∫⁻ y, ∫⁻ x, f x y ∂(κ y) ∂μ := by
  have hswap := isReversible_iff_map_swap_compProd.mp hrev
  have hm : Measurable fun p : α × α ↦ f p.1 p.2 := hf
  have hm_swap : Measurable fun p : α × α ↦ f p.2 p.1 := hm.comp measurable_swap
  have h1 := Measure.lintegral_compProd (μ := μ) (κ := κ) hm
  have h2 : ∫⁻ p : α × α, f p.1 p.2 ∂(μ ⊗ₘ κ) = ∫⁻ p : α × α, f p.2 p.1 ∂(μ ⊗ₘ κ) := by
    conv_lhs => rw [← hswap]
    rw [lintegral_map hm measurable_swap]
    rfl
  rw [← h1, h2, Measure.lintegral_compProd (μ := μ) (κ := κ) hm_swap]

private lemma isReversible_comp_comp_of_isReversible
    {α : Type*} [MeasurableSpace α] {Q R : Kernel α α}
    [IsMarkovKernel Q] [IsMarkovKernel R] {π₀ : Measure α} [SigmaFinite π₀]
    (hQ : Q.IsReversible π₀) (hR : R.IsReversible π₀) :
    (Q ∘ₖ (R ∘ₖ Q)).IsReversible π₀ := by
  intro A B hA hB
  have hL : ∫⁻ x in A, (Q ∘ₖ (R ∘ₖ Q)) x B ∂π₀ =
      ∫⁻ x, ∫⁻ y, ∫⁻ z, ∫⁻ w, A.indicator 1 x * B.indicator 1 w
        ∂(Q z) ∂(R y) ∂(Q x) ∂π₀ := by
    rw [setLIntegral_eq_lintegral_ind_mul hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, Pi.one_apply, one_mul, ← Kernel.comp_assoc,
        Kernel.comp_apply' _ _ _ hB]
      refine lintegral_congr fun y ↦ ?_
      exact lintegral_congr fun z ↦ (lintegral_indicator_one hB).symm
    · simp [hx]
  have hR_eq : ∫⁻ w in B, (Q ∘ₖ (R ∘ₖ Q)) w A ∂π₀ =
      ∫⁻ w, ∫⁻ z, ∫⁻ y, ∫⁻ x, A.indicator 1 x * B.indicator 1 w
        ∂(Q y) ∂(R z) ∂(Q w) ∂π₀ := by
    rw [setLIntegral_eq_lintegral_ind_mul hB]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ B
    · simp only [indicator_of_mem hw, Pi.one_apply, one_mul, mul_one, ← Kernel.comp_assoc,
        Kernel.comp_apply' _ _ _ hA]
      refine lintegral_congr fun z ↦ ?_
      exact lintegral_congr fun y ↦ (lintegral_indicator_one hA).symm
    · simp [hw]
  rw [hL, hR_eq]
  have hm1 : Measurable (Function.uncurry fun x y ↦
      ∫⁻ z, ∫⁻ w, A.indicator 1 x * B.indicator 1 w ∂(Q z) ∂(R y)) :=
    ((measurable_ind_mul_ind hA hB (measurable_fst.comp (measurable_fst.comp measurable_fst))
      measurable_snd).lintegral_kernel_prod_right'
      (κ := Q.comap Prod.snd measurable_snd)).lintegral_kernel_prod_right'
      (κ := R.comap Prod.snd measurable_snd)
  rw [lintegral_reversible_swap hQ hm1]
  have hswap_xy : (∫⁻ y, ∫⁻ x, ∫⁻ z, ∫⁻ w, A.indicator 1 x * B.indicator 1 w
        ∂(Q z) ∂(R y) ∂(Q y) ∂π₀) =
      ∫⁻ y, ∫⁻ z, ∫⁻ w, ∫⁻ x, A.indicator 1 x * B.indicator 1 w
        ∂(Q y) ∂(Q z) ∂(R y) ∂π₀ := by
    refine lintegral_congr fun y ↦ ?_
    have hcomp_R : ∫⁻ x, ∫⁻ z, ∫⁻ w, A.indicator 1 x * B.indicator 1 w ∂(Q z) ∂(R y) ∂(Q y) =
        ∫⁻ x, ∫⁻ w, A.indicator 1 x * B.indicator 1 w ∂((Q ∘ₖ R) y) ∂(Q y) :=
      lintegral_congr fun x ↦
        (Kernel.lintegral_comp _ _ _ (measurable_const.mul (measurable_ind1_mk hB))).symm
    have hcomp_L : ∫⁻ z, ∫⁻ w, ∫⁻ x, A.indicator 1 x * B.indicator 1 w ∂(Q y) ∂(Q z) ∂(R y) =
        ∫⁻ w, ∫⁻ x, A.indicator 1 x * B.indicator 1 w ∂(Q y) ∂((Q ∘ₖ R) y) :=
      (Kernel.lintegral_comp _ _ _
        (measurable_ind_mul_ind hA hB measurable_snd measurable_fst).lintegral_prod_right').symm
    rw [hcomp_R, hcomp_L]
    exact lintegral_lintegral_swap
      (measurable_ind_mul_ind hA hB measurable_fst measurable_snd).aemeasurable
  rw [hswap_xy]
  have hm2 : Measurable (Function.uncurry fun y z ↦
      ∫⁻ w, ∫⁻ x, A.indicator 1 x * B.indicator 1 w ∂(Q y) ∂(Q z)) :=
    ((measurable_ind_mul_ind hA hB measurable_snd
      (measurable_snd.comp measurable_fst)).lintegral_kernel_prod_right'
      (κ := Q.comap (fun p ↦ p.1.1) (measurable_fst.comp measurable_fst)))
      |>.lintegral_kernel_prod_right' (κ := Q.comap Prod.snd measurable_snd)
  rw [lintegral_reversible_swap hR hm2]
  have hswap_zw : (∫⁻ z, ∫⁻ y, ∫⁻ w, ∫⁻ x, A.indicator 1 x * B.indicator 1 w
        ∂(Q y) ∂(Q z) ∂(R z) ∂π₀) =
      ∫⁻ z, ∫⁻ w, ∫⁻ y, ∫⁻ x, A.indicator 1 x * B.indicator 1 w
        ∂(Q y) ∂(R z) ∂(Q z) ∂π₀ :=
    lintegral_congr fun _ ↦ lintegral_lintegral_swap ((measurable_ind_mul_ind hA hB
      measurable_snd (measurable_snd.comp measurable_fst)).lintegral_kernel_prod_right'
      (κ := Q.comap Prod.fst measurable_fst)).aemeasurable
  rw [hswap_zw]
  have hm3 : Measurable (Function.uncurry fun z w ↦
      ∫⁻ y, ∫⁻ x, A.indicator 1 x * B.indicator 1 w ∂(Q y) ∂(R z)) :=
    ((measurable_ind_mul_ind hA hB measurable_snd
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).lintegral_kernel_prod_right'
      (κ := Q.comap Prod.snd measurable_snd)).lintegral_kernel_prod_right'
      (κ := R.comap Prod.fst measurable_fst)
  exact lintegral_reversible_swap hQ hm3

theorem isMarkovKernel_symmetrizedReplicaExchangeKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : Continuous V) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot] :
    IsMarkovKernel (symmetrizedReplicaExchangeKernel V ξ τ ε P_cold P_hot K) := by
  have : IsMarkovKernel (exactExchangeKernel V ξ τ ε) :=
    isMarkovKernel_exactExchangeKernel hξ hM hV ε hτ hreach hjac
  have : IsMarkovKernel (indepEvolutionKernel P_cold P_hot K) :=
    isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  rw [symmetrizedReplicaExchangeKernel_def]
  infer_instance

/-- **Reversibility of the symmetrized replica-exchange kernel** `Q ∘ P_ε ∘ Q` with respect to
`jointTargetMeasure V ξ ε` (unlike `P = P_ε ∘ Q`, which is invariant but not reversible in
general; see Counterexample 3a in `ErrataMarkovAndC3.lean`). -/
theorem symmetrizedReplicaExchangeKernel_isReversible
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} (K : ℕ)
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot]
    (h_cold : P_cold.IsReversible (manifoldTargetMeasure V ξ))
    (h_hot : P_hot.IsReversible (relaxedMeasure V ξ ε)) :
    (symmetrizedReplicaExchangeKernel V ξ τ ε P_cold P_hot K).IsReversible
      (jointTargetMeasure V ξ ε) := by
  have hint := integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε
  have : IsMarkovKernel (exactExchangeKernel V ξ τ ε) :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  have : IsMarkovKernel (indepEvolutionKernel P_cold P_hot K) :=
    isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  have hQ := indepEvolutionKernel_isReversible h_cold h_hot K
  rw [← jointTargetMeasure_def] at hQ
  rw [symmetrizedReplicaExchangeKernel_def]
  exact isReversible_comp_comp_of_isReversible hQ
    (exactExchangeKernel_isReversible hξ hM hV hint hε hτ hreach hjac)

theorem symmetrizedReplicaExchangeKernel_invariant
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} (K : ℕ)
    [IsMarkovKernel P_cold] [IsMarkovKernel P_hot]
    (h_cold : P_cold.IsReversible (manifoldTargetMeasure V ξ))
    (h_hot : P_hot.IsReversible (relaxedMeasure V ξ ε)) :
    (symmetrizedReplicaExchangeKernel V ξ τ ε P_cold P_hot K).Invariant
      (jointTargetMeasure V ξ ε) := by
  have : IsMarkovKernel (symmetrizedReplicaExchangeKernel V ξ τ ε P_cold P_hot K) :=
    isMarkovKernel_symmetrizedReplicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
      P_cold P_hot K
  exact (symmetrizedReplicaExchangeKernel_isReversible hξ hM hM_comp hV hε hτ hreach hjac K
    h_cold h_hot).invariant

end SymmetrizedReversibility

section RepairedTheorem44

variable {n m : ℕ}

/-- **Repaired Theorem 4.4 (2-step global Doeblin minorization)**:
under `ConstraintAssumptions`, compact nonempty `M`, `PotentialAssumptions`, positive Jacobian on
`involutiveTube ξ τ`, `[IsMarkovKernel P_cold]`, `P_cold.Invariant (manifoldTargetMeasure V ξ)`,
and `HotSamplerAssumptions` at any `ε > 0`, `(replicaExchangeKernel ... ) ^ 2` satisfies global
Doeblin minorization with explicit `δ_* > 0` against `jointTargetMeasure V ξ ε`. -/
theorem isDoeblinMinorized_replicaExchangeKernel_sq
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ} {δ_h : ℝ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotSamplerAssumptions V ξ ε P_hot K δ_h) :
    ∃ δ_star : ℝ, 0 < δ_star ∧
      IsDoeblinMinorized ((replicaExchangeKernel V ξ τ ε P_cold P_hot K) ^ 2) δ_star
        (jointTargetMeasure V ξ ε) := by
  have := hhot.hot_isMarkov
  have hint := integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε
  have : IsMarkovKernel (exactExchangeKernel V ξ τ ε) :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  have : IsMarkovKernel (indepEvolutionKernel P_cold P_hot K) :=
    isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  obtain ⟨c_q, c_α, T_M, hc_q, hc_α, _, hTM_meas, _, hTM_prod, _, hTM_α, hTM_push⟩ :=
    total_tube_proj_pushforward_of_fixed hξ hM hM_comp hV hε hτ hreach hjac
  let δ_star : ℝ := δ_h * (c_α * δ_h * c_q)
  have hδ_star : 0 < δ_star :=
    mul_pos hhot.delta_hot_pos (mul_pos (mul_pos hc_α hhot.delta_hot_pos) hc_q)
  refine ⟨δ_star, hδ_star, isDoeblinMinorized_iff.mpr ⟨hδ_star.le, inferInstance, fun z₀ B hB ↦ ?_⟩⟩
  have hR_lb : ∀ z : StateSpace ξ, ∀ {B' : Set (StateSpace ξ)}, MeasurableSet B' →
      exactExchangeAcceptProb V ξ τ ε z * B'.indicator 1 (manifoldExchangeMap ξ τ z) ≤
        exactExchangeKernel V ξ τ ε z B' := fun z B' hB' ↦ by
    rw [exactExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach hjac z, add_apply,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB']
    exact le_self_add
  have hmid := two_step_indep_minorized_of_invariant hξ hM hM_comp hV hε hτ hreach hcold_inv hhot
    hc_α hTM_meas hTM_prod hR_lb hTM_α hTM_push
  have hsq : (replicaExchangeKernel V ξ τ ε P_cold P_hot K) ^ 2 =
      exactExchangeKernel V ξ τ ε ∘ₖ
        (indepEvolutionKernel P_cold P_hot K ∘ₖ
          (exactExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold P_hot K)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, replicaExchangeKernel_def,
      Kernel.comp_assoc]
  rw [hsq, Kernel.comp_apply' _ _ _ hB]
  have hinv := exactExchangeKernel_invariant hξ hM hV hint hε hτ hreach hjac
  calc ENNReal.ofReal δ_star * jointTargetMeasure V ξ ε B
    _ = ENNReal.ofReal δ_star *
          (exactExchangeKernel V ξ τ ε ∘ₘ jointTargetMeasure V ξ ε) B := by rw [hinv.def]
    _ = ENNReal.ofReal δ_star *
          ∫⁻ z, exactExchangeKernel V ξ τ ε z B ∂(jointTargetMeasure V ξ ε) := by
        rw [Measure.bind_apply hB (exactExchangeKernel V ξ τ ε).aemeasurable]
    _ = ∫⁻ z, exactExchangeKernel V ξ τ ε z B ∂(ENNReal.ofReal δ_star •
          jointTargetMeasure V ξ ε) := by rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ z, exactExchangeKernel V ξ τ ε z B
          ∂((indepEvolutionKernel P_cold P_hot K ∘ₖ
            (exactExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold P_hot K)) z₀) := by
        refine lintegral_mono' (Measure.le_iff.mpr fun S hS ↦ ?_) le_rfl
        simpa only [smul_apply, smul_eq_mul] using hmid z₀ hS

/-- **Repaired Theorem 4.4 (geometric total-variation convergence)**:
explicit geometric TV mixing rate `‖P^N(z, ·) - Π‖_TV ≤ 2 (1 - δ_*)^(N / 2)` for every `z`. -/
theorem replicaExchangeKernel_tvDist_rate
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ} {δ_h : ℝ}
    [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hhot : HotSamplerAssumptions V ξ ε P_hot K δ_h) :
    ∃ δ_star : ℝ, 0 < δ_star ∧ δ_star ≤ 1 ∧
      ∀ (z : StateSpace ξ) (N : ℕ),
        tvDist (((replicaExchangeKernel V ξ τ ε P_cold P_hot K ^ N :
            Kernel (StateSpace ξ) (StateSpace ξ))) ∘ₘ Measure.dirac z)
          (jointTargetMeasure V ξ ε) ≤ 2 * (1 - δ_star) ^ (N / 2) := by
  have := hhot.hot_isMarkov
  have : IsMarkovKernel (replicaExchangeKernel V ξ τ ε P_cold P_hot K) :=
    isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac P_cold P_hot K
  have hint := integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε
  obtain ⟨δ_star, hδ_pos, hdoeb⟩ :=
    isDoeblinMinorized_replicaExchangeKernel_sq hξ hM hM_comp hV hε hτ hreach hjac hcold_inv hhot
  have ⟨q₀, hq₀⟩ := hM
  have : Nonempty (StateSpace ξ) := ⟨(⟨q₀, hq₀⟩, 0)⟩
  have hinv : (replicaExchangeKernel V ξ τ ε P_cold P_hot K).Invariant
      (jointTargetMeasure V ξ ε) :=
    replicaExchangeKernel_invariant hξ hM hV hint hε hτ hreach hjac K
      hcold_inv hhot.hot_reversible.invariant
  refine ⟨δ_star, hδ_pos, hdoeb.eps_le_one, fun z N ↦ ?_⟩
  have hle := hdoeb.tvDist_div_two_pow_comp_invariant_le_of_pow (μ := Measure.dirac z) hinv N
  linarith

/-- **Repaired Theorem 4.4 (`Π`-Harris recurrence under local hot minorization)**:
`replicaExchangeKernel` is `jointTargetMeasure V ξ ε`-Harris-recurrent on `↥M × ℝ^n` assuming
only `P_cold.Invariant (manifoldTargetMeasure V ξ)` and `HotLocalSamplerAssumptions`. -/
theorem isHarrisRecurrent_replicaExchangeKernel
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
      (jointTargetMeasure V ξ ε) :=
  isHarrisRecurrent_replicaExchangeKernel_of_local hξ hM hM_comp hV hε hτ hreach hjac hcold_inv
    hhot

/-- **Repaired Theorem 4.4 (general-state-space aperiodicity under local hot minorization)**:
`replicaExchangeKernel` is aperiodic on `↥M × ℝ^n` assuming only
`P_cold.Invariant (manifoldTargetMeasure V ξ)` and `HotLocalSamplerAssumptions`. -/
theorem isAperiodicGeneral_replicaExchangeKernel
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
    (replicaExchangeKernel V ξ τ ε P_cold P_hot K).IsAperiodicGeneral :=
  isAperiodicGeneral_replicaExchangeKernel_of_local hξ hM hM_comp hV hε hτ hreach hjac hcold_inv
    hhot

/-- **Repaired Theorem 4.4 (convergence in total variation under local hot minorization)**:
`‖P^N(z, ·) - Π‖_TV → 0` as `N → ∞` for every initial state `z = (q, x) ∈ ↥M × ℝ^n`. -/
theorem replicaExchangeKernel_tvDist_tendsto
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
      atTop (𝓝 0) :=
  replicaExchangeKernel_tvDist_tendsto_of_local hξ hM hM_comp hV hε hτ hreach hjac hcold_inv hhot
    z

/-- **Repaired Theorem 4.4 (uniqueness of stationary measure under local hot minorization)**:
`jointTargetMeasure V ξ ε` is the unique invariant probability measure of `replicaExchangeKernel`.
-/
theorem replicaExchangeKernel_invariant_unique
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
    π' = jointTargetMeasure V ξ ε :=
  replicaExchangeKernel_invariant_unique_of_local hξ hM hM_comp hV hε hτ hreach hjac hcold_inv
    hhot hπ'

/-- **Repaired Theorem 4.4 (`Π`-irreducibility under local hot minorization)**:
`replicaExchangeKernel` is `jointTargetMeasure V ξ ε`-irreducible on `↥M × ℝ^n`. -/
theorem isIrreducible_replicaExchangeKernel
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
      (replicaExchangeKernel V ξ τ ε P_cold P_hot K) :=
  isIrreducible_replicaExchangeKernel_of_local hξ hM hM_comp hV hε hτ hreach hjac hcold_inv hhot

end RepairedTheorem44

section RepairedTheorem45

variable {n m : ℕ}

lemma hjac_of_tangentHessianOp_le
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {τ : ℝ}
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2) :
    ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v := fun q hq v hv ↦ by
  have hdet := det_tangentJacobianOp_bounds hξ hq (hE_bd q hq v hv)
  rw [tubularJac_def]
  exact mul_pos (abs_pos.mpr (lt_of_lt_of_le (by positivity) hdet.1).ne')
    (Real.sqrt_pos.mpr (det_gramMatrix_pos_of_mem hξ hq))

private lemma gramExchangeKernel_comp_jointTargetMeasure_minorized
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {T_all : Set (EuclideanSpace ℝ (Fin n))} (hTa_m : MeasurableSet T_all)
    (hTa_t : (implicitManifold ξ ×ˢ T_all) ⊆ involutiveTube ξ τ)
    {c_mass_all c_acc_all : ℝ} (hc_mass : 0 < c_mass_all) (hc_acc : 0 < c_acc_all)
    (hTa_mass : ENNReal.ofReal c_mass_all ≤ relaxedMeasure V ξ ε T_all)
    (hTa_inv : ∀ z : StateSpace ξ, z.2 ∈ T_all →
      (manifoldExchangeMap ξ τ z).2 ∈ T_all ∧
      c_acc_all ≤ exactExchangeJac ξ (z.1.1, z.2) ∧
      c_acc_all ≤ gramExchangeJac ξ (z.1.1, z.2) ∧
      c_acc_all ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
        unnormProdDensity V ξ ε (z.1.1, z.2)) :
    let U_M : Set (StateSpace ξ) := univ ×ˢ T_all
    let π_joint := jointTargetMeasure V ξ ε
    let ν_ε : Measure (StateSpace ξ) := (π_joint U_M)⁻¹ • π_joint.restrict U_M
    IsProbabilityMeasure ν_ε ∧
      ∀ ⦃B : Set (StateSpace ξ)⦄, MeasurableSet B →
        ENNReal.ofReal (min 1 (c_acc_all * c_acc_all) * (c_acc_all * c_acc_all) * c_mass_all) *
          ν_ε B ≤ (gramExchangeKernel V ξ τ ε ∘ₘ π_joint) B := by
  have hint := integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε
  let U_M : Set (StateSpace ξ) := univ ×ˢ T_all
  have hUM_meas : MeasurableSet U_M := MeasurableSet.univ.prod hTa_m
  let π_joint := jointTargetMeasure V ξ ε
  have hπ_UM_ge : ENNReal.ofReal c_mass_all ≤ π_joint U_M := by
    rw [show π_joint = (manifoldTargetMeasure V ξ).prod (relaxedMeasure V ξ ε) from
        jointTargetMeasure_def V ξ ε,
      Measure.prod_prod, measure_univ, one_mul]
    exact hTa_mass
  have hπ_UM_pos : 0 < π_joint U_M := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc_mass) hπ_UM_ge
  have hπ_UM_ne_top : π_joint U_M ≠ ⊤ := measure_ne_top π_joint U_M
  let ν_ε : Measure (StateSpace ξ) := (π_joint U_M)⁻¹ • π_joint.restrict U_M
  have hν_prob : IsProbabilityMeasure ν_ε := ⟨by
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hπ_UM_pos.ne' hπ_UM_ne_top]⟩
  refine ⟨hν_prob, fun B hB ↦ ?_⟩
  have : IsMarkovKernel (gramExchangeKernel V ξ τ ε) :=
    isMarkovKernel_gramExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach
  rw [Measure.bind_apply hB (gramExchangeKernel V ξ τ ε).aemeasurable]
  let c_g : ℝ := min 1 (c_acc_all * c_acc_all)
  have hc_g : 0 < c_g := lt_min zero_lt_one (mul_pos hc_acc hc_acc)
  have hS_M := measurable_manifoldExchangeMap hξ hM hτ hreach
  have hD_M : MeasurableSet (manifoldInvolutiveTube ξ τ) :=
    measurableSet_manifoldInvolutiveTube hξ hM hτ hreach
  have hUM_sub_DM : U_M ⊆ manifoldInvolutiveTube ξ τ := fun z hz ↦
    (mem_manifoldInvolutiveTube_iff).mpr (hTa_t ⟨z.1.2, hz.2⟩)
  have hS_UM : ∀ z ∈ manifoldInvolutiveTube ξ τ,
      (B ∩ U_M).indicator (1 : StateSpace ξ → ℝ≥0∞) (manifoldExchangeMap ξ τ z) =
        U_M.indicator (fun w ↦ B.indicator 1 (manifoldExchangeMap ξ τ w)) z := fun z _ ↦ by
    by_cases hzU : z ∈ U_M
    · have hSzU : manifoldExchangeMap ξ τ z ∈ U_M := ⟨mem_univ _, (hTa_inv z hzU.2).1⟩
      by_cases hSzB : manifoldExchangeMap ξ τ z ∈ B
      · simp [hzU, hSzU, hSzB]
      · simp [hzU, hSzU, hSzB]
    · have hSzU : manifoldExchangeMap ξ τ z ∉ U_M := by
        intro hmem
        have hinv := manifoldExchangeMap_involutive hξ hM hτ hreach z
        have hback : (manifoldExchangeMap ξ τ (manifoldExchangeMap ξ τ z)).2 ∈ T_all :=
          (hTa_inv (manifoldExchangeMap ξ τ z) hmem.2).1
        rw [hinv] at hback
        exact hzU ⟨mem_univ _, hback⟩
      have hnot : manifoldExchangeMap ξ τ z ∉ B ∩ U_M := fun h ↦ hSzU h.2
      rw [indicator_of_notMem hnot, indicator_of_notMem hzU]
  have hpt_gram : ∀ z, U_M.indicator (fun w ↦ ENNReal.ofReal c_g *
        B.indicator 1 (manifoldExchangeMap ξ τ w)) z ≤
      gramExchangeKernel V ξ τ ε z B := fun z ↦ by
    by_cases hzU : z ∈ U_M
    · have hzD : z ∈ manifoldInvolutiveTube ξ τ := hUM_sub_DM hzU
      have hα_ge : ENNReal.ofReal c_g ≤ gramExchangeAcceptProb V ξ τ ε z := by
        have hinv := hTa_inv z hzU.2
        rw [gramExchangeAcceptProb_of_mem hzD]
        exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl
          (mul_le_mul hinv.2.2.2 hinv.2.2.1 hc_acc.le
            (div_nonneg (unnormProdDensity_pos _ _ _ _).le (unnormProdDensity_pos _ _ _ _).le)))
      rw [indicator_of_mem hzU, gramExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach z,
        add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
      exact (mul_le_mul' hα_ge le_rfl).trans le_self_add
    · rw [indicator_of_notMem hzU]; exact bot_le
  have hcov := lintegral_comp_manifoldExchangeMap_jointTargetMeasure
    hξ hM hV hint hε hτ hreach hjac (measurable_ind1_mk (hB.inter hUM_meas))
  have hcov_lhs : ∫⁻ z in U_M, B.indicator 1 (manifoldExchangeMap ξ τ z) ∂π_joint =
      ∫⁻ z in manifoldInvolutiveTube ξ τ,
        (B ∩ U_M).indicator (1 : StateSpace ξ → ℝ≥0∞) (manifoldExchangeMap ξ τ z) ∂π_joint := by
    rw [← lintegral_indicator hUM_meas, ← lintegral_indicator hD_M]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzD : z ∈ manifoldInvolutiveTube ξ τ
    · rw [indicator_of_mem hzD, ← hS_UM z hzD]
    · have hzU : z ∉ U_M := fun h ↦ hzD (hUM_sub_DM h)
      rw [indicator_of_notMem hzU, indicator_of_notMem hzD]
  have hcov_rhs : ENNReal.ofReal (c_acc_all * c_acc_all) * π_joint (B ∩ U_M) ≤
      ∫⁻ z in manifoldInvolutiveTube ξ τ,
        ENNReal.ofReal ((unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
            unnormProdDensity V ξ ε (z.1.1, z.2)) * exactExchangeJac ξ (z.1.1, z.2)) *
          (B ∩ U_M).indicator 1 z ∂π_joint := by
    rw [← setLIntegral_const (B ∩ U_M) (ENNReal.ofReal (c_acc_all * c_acc_all))]
    have hsub_DM : B ∩ U_M ⊆ manifoldInvolutiveTube ξ τ :=
      inter_subset_right.trans hUM_sub_DM
    rw [← lintegral_indicator (hB.inter hUM_meas), ← lintegral_indicator hD_M]
    refine lintegral_mono fun z ↦ ?_
    by_cases hzBU : z ∈ B ∩ U_M
    · have hzD : z ∈ manifoldInvolutiveTube ξ τ := hsub_DM hzBU
      have hinv := hTa_inv z hzBU.2.2
      rw [indicator_of_mem hzBU, indicator_of_mem hzD, indicator_of_mem hzBU, Pi.one_apply,
        mul_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul hinv.2.2.2 hinv.2.1 hc_acc.le
        (div_nonneg (unnormProdDensity_pos _ _ _ _).le (unnormProdDensity_pos _ _ _ _).le))
    · rw [indicator_of_notMem hzBU]; exact bot_le
  have hν_eq : π_joint (B ∩ U_M) = π_joint U_M * ν_ε B := by
    rw [smul_apply, Measure.restrict_apply hB, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hπ_UM_pos.ne' hπ_UM_ne_top, one_mul]
  have hc_mul : ENNReal.ofReal (c_g * (c_acc_all * c_acc_all) * c_mass_all) =
      ENNReal.ofReal c_g *
        (ENNReal.ofReal (c_acc_all * c_acc_all) * ENNReal.ofReal c_mass_all) := by
    rw [ENNReal.ofReal_mul (mul_pos hc_g (mul_pos hc_acc hc_acc)).le,
      ENNReal.ofReal_mul hc_g.le, mul_assoc]
  have hcov_le : ENNReal.ofReal (c_acc_all * c_acc_all) * π_joint (B ∩ U_M) ≤
      ∫⁻ z in U_M, B.indicator 1 (manifoldExchangeMap ξ τ z) ∂π_joint := by
    rw [hcov_lhs, hcov]; exact hcov_rhs
  calc ENNReal.ofReal (c_g * (c_acc_all * c_acc_all) * c_mass_all) * ν_ε B
    _ = ENNReal.ofReal c_g * (ENNReal.ofReal (c_acc_all * c_acc_all) *
          (ENNReal.ofReal c_mass_all * ν_ε B)) := by
        rw [hc_mul, mul_assoc (ENNReal.ofReal c_g),
          mul_assoc (ENNReal.ofReal (c_acc_all * c_acc_all))]
    _ ≤ ENNReal.ofReal c_g * (ENNReal.ofReal (c_acc_all * c_acc_all) *
          (π_joint U_M * ν_ε B)) := by gcongr
    _ = ENNReal.ofReal c_g * (ENNReal.ofReal (c_acc_all * c_acc_all) * π_joint (B ∩ U_M)) := by
        rw [hν_eq]
    _ ≤ ENNReal.ofReal c_g *
          ∫⁻ z in U_M, B.indicator 1 (manifoldExchangeMap ξ τ z) ∂π_joint := by gcongr
    _ = ∫⁻ z in U_M, ENNReal.ofReal c_g * B.indicator 1 (manifoldExchangeMap ξ τ z) ∂π_joint :=
        (lintegral_const_mul _ ((measurable_ind1_mk hB).comp hS_M)).symm
    _ = ∫⁻ z, U_M.indicator (fun w ↦ ENNReal.ofReal c_g *
          B.indicator 1 (manifoldExchangeMap ξ τ w)) z ∂π_joint :=
        (lintegral_indicator hUM_meas _).symm
    _ ≤ ∫⁻ z, gramExchangeKernel V ξ τ ε z B ∂π_joint := lintegral_mono hpt_gram

/-- **Repaired Theorem 4.5 (uniform 2-step Doeblin minorization of `\widehat{P}^2`)**:
for `ε ∈ Ioc 0 ε₀`, `(gramReplicaExchangeKernel ... ) ^ 2` satisfies global Doeblin minorization
with a strictly positive constant `δ_hat > 0` independent of `ε`. -/
theorem isDoeblinMinorized_gramReplicaExchangeKernel_sq_uniform
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : ℝ → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    {ε_h δ_h : ℝ} [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hε_h : 0 < ε_h)
    (hhot : ∀ ε ∈ Ioc 0 ε_h, HotSamplerAssumptions V ξ ε (P_hot ε) K δ_h) :
    ∃ ε₀ δ_hat : ℝ, 0 < ε₀ ∧ 0 < δ_hat ∧
      ∀ ε ∈ Ioc 0 ε₀, ∃ ν_ε : Measure (StateSpace ξ),
        IsDoeblinMinorized ((gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K) ^ 2)
          δ_hat ν_ε := by
  have hjac := hjac_of_tangentHessianOp_le hξ hE_bd
  obtain ⟨ε_u, c_q, c_α, c_mass_all, c_acc_all, hε_u, hc_q, hc_α, _, hcm_all, hca_all, htube⟩ :=
    total_tube_proj_pushforward_of_uniform hξ hM hM_comp hV hcoer hτ hreach hE_bd
  have hhot_first := hhot ε_h ⟨hε_h, le_rfl⟩
  have hδ_h : 0 < δ_h := hhot_first.delta_hot_pos
  let δ_mid : ℝ := δ_h * (c_α * δ_h * c_q)
  let c_gram : ℝ := min 1 (c_acc_all * c_acc_all) * (c_acc_all * c_acc_all) * c_mass_all
  let δ_hat : ℝ := δ_mid * c_gram
  have hδ_mid : 0 < δ_mid := mul_pos hδ_h (mul_pos (mul_pos hc_α hδ_h) hc_q)
  have hc_gram : 0 < c_gram := by positivity
  have hδ_hat : 0 < δ_hat := mul_pos hδ_mid hc_gram
  refine ⟨min ε_u ε_h, δ_hat, lt_min hε_u hε_h, hδ_hat, fun ε hε ↦ ?_⟩
  have hε_u_in : ε ∈ Ioc 0 ε_u := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_h_in : ε ∈ Ioc 0 ε_h := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hhot_ε := hhot ε hε_h_in
  have := hhot_ε.hot_isMarkov
  have : IsMarkovKernel (gramExchangeKernel V ξ τ ε) :=
    isMarkovKernel_gramExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach
  have : IsMarkovKernel (indepEvolutionKernel P_cold (P_hot ε) K) :=
    isMarkovKernel_indepEvolutionKernel P_cold (P_hot ε) K
  have hint := integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε.1
  obtain ⟨T_all, hTa_m, _, hTa_t, hTa_mass, hTa_inv, hTa_push⟩ := htube ε hε_u_in
  have hR_lb : ∀ z : StateSpace ξ, ∀ {B : Set (StateSpace ξ)}, MeasurableSet B →
      gramExchangeAcceptProb V ξ τ ε z * B.indicator 1 (manifoldExchangeMap ξ τ z) ≤
        gramExchangeKernel V ξ τ ε z B := fun z B hB ↦ by
    rw [gramExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach z, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hB]
    exact le_self_add
  have hmid := two_step_indep_minorized_of_invariant hξ hM hM_comp hV hε.1 hτ hreach hcold_inv
    hhot_ε hc_α hTa_m hTa_t hR_lb (fun z hz ↦ (hTa_inv z hz).1) hTa_push
  obtain ⟨hν_prob, hgram_lb⟩ := gramExchangeKernel_comp_jointTargetMeasure_minorized
    hξ hM hM_comp hV hε.1 hτ hreach hjac hTa_m hTa_t hcm_all hca_all hTa_mass
    (fun z hz ↦ (hTa_inv z hz).2)
  refine ⟨_, isDoeblinMinorized_iff.mpr ⟨hδ_hat.le, hν_prob, fun z₀ B hB ↦ ?_⟩⟩
  have hsq : (gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K) ^ 2 =
      gramExchangeKernel V ξ τ ε ∘ₖ
        (indepEvolutionKernel P_cold (P_hot ε) K ∘ₖ
          (gramExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold (P_hot ε) K)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, gramReplicaExchangeKernel_def,
      Kernel.comp_assoc]
  rw [hsq, Kernel.comp_apply' _ _ _ hB]
  have hδ_mul : ENNReal.ofReal δ_hat = ENNReal.ofReal δ_mid * ENNReal.ofReal c_gram :=
    ENNReal.ofReal_mul hδ_mid.le
  calc ENNReal.ofReal δ_hat * ((jointTargetMeasure V ξ ε (univ ×ˢ T_all))⁻¹ •
          (jointTargetMeasure V ξ ε).restrict (univ ×ˢ T_all)) B
    _ = ENNReal.ofReal δ_mid * (ENNReal.ofReal c_gram *
          ((jointTargetMeasure V ξ ε (univ ×ˢ T_all))⁻¹ •
            (jointTargetMeasure V ξ ε).restrict (univ ×ˢ T_all)) B) := by
        rw [hδ_mul, mul_assoc]
    _ ≤ ENNReal.ofReal δ_mid * (gramExchangeKernel V ξ τ ε ∘ₘ jointTargetMeasure V ξ ε) B := by
        gcongr; exact hgram_lb hB
    _ = ∫⁻ z, gramExchangeKernel V ξ τ ε z B ∂(ENNReal.ofReal δ_mid •
          jointTargetMeasure V ξ ε) := by
        rw [Measure.bind_apply hB (gramExchangeKernel V ξ τ ε).aemeasurable,
          lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ z, gramExchangeKernel V ξ τ ε z B
          ∂((indepEvolutionKernel P_cold (P_hot ε) K ∘ₖ
            (gramExchangeKernel V ξ τ ε ∘ₖ indepEvolutionKernel P_cold (P_hot ε) K)) z₀) := by
        refine lintegral_mono' (Measure.le_iff.mpr fun S hS ↦ ?_) le_rfl
        simpa only [smul_apply, smul_eq_mul] using hmid z₀ hS

lemma tvDist_gramExchange_exactExchange_comp_le
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v) :
    tvDist (gramExchangeKernel V ξ τ ε ∘ₘ jointTargetMeasure V ξ ε)
        (exactExchangeKernel V ξ τ ε ∘ₘ jointTargetMeasure V ξ ε) ≤
      2 * ∫ z in involutiveTube ξ τ,
        |min 1 ((unnormProdDensity V ξ ε (exchangeMap ξ τ z) /
            unnormProdDensity V ξ ε z) * gramExchangeJac ξ z) -
          min 1 ((unnormProdDensity V ξ ε (exchangeMap ξ τ z) /
            unnormProdDensity V ξ ε z) * exactExchangeJac ξ z)|
        ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε)) := by
  have hint := integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (targetMeasure V ξ) :=
    isProbabilityMeasure_targetMeasure hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε
  have : IsMarkovKernel (gramExchangeKernel V ξ τ ε) :=
    isMarkovKernel_gramExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach
  have : IsMarkovKernel (exactExchangeKernel V ξ τ ε) :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  let π_joint := jointTargetMeasure V ξ ε
  let D := involutiveTube ξ τ
  let D_M := manifoldInvolutiveTube ξ τ
  have hD_meas : MeasurableSet D := measurableSet_involutiveTube hξ hM hτ hreach
  have hD_M_meas : MeasurableSet D_M := measurableSet_manifoldInvolutiveTube hξ hM hτ hreach
  let r_fn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    unnormProdDensity V ξ ε (exchangeMap ξ τ z) / unnormProdDensity V ξ ε z
  let err_amb : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    |min 1 (r_fn z * gramExchangeJac ξ z) - min 1 (r_fn z * exactExchangeJac ξ z)|
  let err_M : StateSpace ξ → ℝ := fun z ↦ err_amb (z.1.1, z.2)
  have hr_meas : Measurable r_fn :=
    ((measurable_unnormProdDensity ε hV.smooth.continuous hξ.smooth.continuous).comp
      (measurable_exchangeMap hξ hM hτ hreach)).div
      (measurable_unnormProdDensity ε hV.smooth.continuous hξ.smooth.continuous)
  have hg_meas : Measurable (D.indicator (gramExchangeJac ξ)) :=
    measurable_indicator_of_continuousOn hD_meas (continuousOn_gramExchangeJac hξ hM hτ hreach)
  have he_meas : Measurable (D.indicator (exactExchangeJac ξ)) :=
    measurable_indicator_of_continuousOn hD_meas
      (continuousOn_exactExchangeJac hξ hM hτ hreach hjac)
  have herr_ind_meas : Measurable (D.indicator err_amb) := by
    have hm1 : Measurable fun z ↦
        |min (1 : ℝ) (r_fn z * D.indicator (gramExchangeJac ξ) z) -
          min (1 : ℝ) (r_fn z * D.indicator (exactExchangeJac ξ) z)| :=
      continuous_abs.measurable.comp
        ((measurable_const.min (hr_meas.mul hg_meas)).sub
          (measurable_const.min (hr_meas.mul he_meas)))
    have heq : D.indicator err_amb = D.indicator fun z ↦
        |min (1 : ℝ) (r_fn z * D.indicator (gramExchangeJac ξ) z) -
          min (1 : ℝ) (r_fn z * D.indicator (exactExchangeJac ξ) z)| := by
      ext z; by_cases hz : z ∈ D <;> simp [err_amb, hz]
    rw [heq]; exact hm1.indicator hD_meas
  have hmp := measurePreserving_prodMap_coe_id (V := V) hξ hM hV hint hε
  have herr_amb_int :
      IntegrableOn err_amb D ((targetMeasure V ξ).prod (relaxedMeasure V ξ ε)) := by
    refine (integrable_const (1 : ℝ)).integrableOn.mono'
      (herr_ind_meas.aestronglyMeasurable.congr ((ae_restrict_iff' hD_meas).mpr
        (Filter.Eventually.of_forall fun z hz ↦ indicator_of_mem hz _)))
      ((ae_restrict_iff' hD_meas).mpr (Filter.Eventually.of_forall fun z _ ↦ ?_))
    have hr_nn : 0 ≤ r_fn z := div_nonneg (unnormProdDensity_pos _ _ _ _).le
      (unnormProdDensity_pos _ _ _ _).le
    have h1 : min 1 (r_fn z * gramExchangeJac ξ z) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg hr_nn (gramExchangeJac_nonneg _ _)), min_le_left _ _⟩
    have h2 : min 1 (r_fn z * exactExchangeJac ξ z) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg hr_nn (exactExchangeJac_nonneg _ _)), min_le_left _ _⟩
    rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hlint_eq : (∫⁻ z in D_M, ENNReal.ofReal (err_M z) ∂π_joint) =
      ENNReal.ofReal (∫ z in D, err_amb z ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε))) := by
    have hcomp : (∫⁻ z in D_M, ENNReal.ofReal (err_M z) ∂π_joint) =
        ∫⁻ w in D, ENNReal.ofReal (err_amb w)
          ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε)) := by
      have hind_eq : (D.indicator fun w ↦ ENNReal.ofReal (err_amb w)) =
          ENNReal.ofReal ∘ D.indicator err_amb := by
        ext w; by_cases hw : w ∈ D <;> simp [hw]
      rw [← lintegral_indicator hD_M_meas, ← lintegral_indicator hD_meas, hind_eq,
        ← hmp.lintegral_comp (ENNReal.measurable_ofReal.comp herr_ind_meas)]
      refine lintegral_congr fun z ↦ ?_
      have hmapz : Prod.map (Subtype.val : ↥(implicitManifold ξ) → _) id z = (z.1.1, z.2) := rfl
      by_cases hz : z ∈ D_M
      · have hwD : (z.1.1, z.2) ∈ D := mem_manifoldInvolutiveTube_iff.mp hz
        rw [indicator_of_mem hz, Function.comp_apply, hmapz, indicator_of_mem hwD]
      · have hwD : (z.1.1, z.2) ∉ D := mt mem_manifoldInvolutiveTube_iff.mpr hz
        rw [indicator_of_notMem hz, Function.comp_apply, hmapz, indicator_of_notMem hwD,
          ENNReal.ofReal_zero]
    rw [hcomp, ← ofReal_integral_eq_lintegral_ofReal herr_amb_int
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
  have hetv : etvDist (gramExchangeKernel V ξ τ ε ∘ₘ π_joint)
        (exactExchangeKernel V ξ τ ε ∘ₘ π_joint) ≤
      2 * ENNReal.ofReal
        (∫ z in D, err_amb z ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε))) := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun B hB ↦ ?_
    rw [Measure.bind_apply hB (gramExchangeKernel V ξ τ ε).aemeasurable,
      Measure.bind_apply hB (exactExchangeKernel V ξ τ ε).aemeasurable]
    have hpt : ∀ z : StateSpace ξ, gramExchangeKernel V ξ τ ε z B ≤
        exactExchangeKernel V ξ τ ε z B + D_M.indicator (fun z ↦ ENNReal.ofReal (err_M z)) z := by
      intro z
      by_cases hz : z ∈ D_M
      · rw [indicator_of_mem hz,
          gramExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach z,
          exactExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach hjac z,
          add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB]
        let a₁ : ℝ := min 1 (r_fn (z.1.1, z.2) * gramExchangeJac ξ (z.1.1, z.2))
        let a₀ : ℝ := min 1 (r_fn (z.1.1, z.2) * exactExchangeJac ξ (z.1.1, z.2))
        have hr_nn : 0 ≤ r_fn (z.1.1, z.2) := div_nonneg (unnormProdDensity_pos _ _ _ _).le
          (unnormProdDensity_pos _ _ _ _).le
        have ha₁_ge : 0 ≤ a₁ := le_min zero_le_one (mul_nonneg hr_nn (gramExchangeJac_nonneg _ _))
        have ha₁_le : a₁ ≤ 1 := min_le_left _ _
        have ha₀_ge : 0 ≤ a₀ := le_min zero_le_one (mul_nonneg hr_nn (exactExchangeJac_nonneg _ _))
        have ha₀_le : a₀ ≤ 1 := min_le_left _ _
        have hα₁ : gramExchangeAcceptProb V ξ τ ε z = ENNReal.ofReal a₁ :=
          gramExchangeAcceptProb_of_mem hz
        have hα₀ : exactExchangeAcceptProb V ξ τ ε z = ENNReal.ofReal a₀ :=
          exactExchangeAcceptProb_of_mem hz
        have h1_α₁ : 1 - gramExchangeAcceptProb V ξ τ ε z = ENNReal.ofReal (1 - a₁) := by
          rw [hα₁, ENNReal.ofReal_sub 1 ha₁_ge, ENNReal.ofReal_one]
        have h1_α₀ : 1 - exactExchangeAcceptProb V ξ τ ε z = ENNReal.ofReal (1 - a₀) := by
          rw [hα₀, ENNReal.ofReal_sub 1 ha₀_ge, ENNReal.ofReal_one]
        have herr : err_M z = |a₁ - a₀| := rfl
        rw [h1_α₁, h1_α₀, hα₁, hα₀]
        by_cases hS : manifoldExchangeMap ξ τ z ∈ B <;> by_cases hZ : z ∈ B
        · simp only [indicator_of_mem hS, indicator_of_mem hZ, Pi.one_apply, mul_one,
            ← ENNReal.ofReal_add ha₁_ge (sub_nonneg.mpr ha₁_le),
            ← ENNReal.ofReal_add ha₀_ge (sub_nonneg.mpr ha₀_le), add_sub_cancel, ENNReal.ofReal_one]
          exact le_self_add
        · simp only [indicator_of_mem hS, indicator_of_notMem hZ, Pi.one_apply, mul_one, mul_zero,
            add_zero]
          rw [herr, ← ENNReal.ofReal_add ha₀_ge (abs_nonneg (a₁ - a₀))]
          exact ENNReal.ofReal_le_ofReal
            (by linarith [(abs_sub_le_iff.mp (le_rfl : |a₁ - a₀| ≤ _)).1])
        · simp only [indicator_of_notMem hS, indicator_of_mem hZ, Pi.one_apply, mul_zero, mul_one,
            zero_add]
          rw [herr, ← ENNReal.ofReal_add (sub_nonneg.mpr ha₀_le) (abs_nonneg (a₁ - a₀))]
          exact ENNReal.ofReal_le_ofReal
            (by linarith [(abs_sub_le_iff.mp (le_rfl : |a₁ - a₀| ≤ _)).2])
        · simp only [indicator_of_notMem hS, indicator_of_notMem hZ, mul_zero, add_zero]
          exact bot_le
      · rw [indicator_of_notMem hz, add_zero,
          gramExchangeKernel_apply_not_mem hξ hM hV.smooth.continuous ε hτ hreach hz,
          exactExchangeKernel_apply_not_mem hξ hM hV.smooth.continuous ε hτ hreach hjac hz]
    have hM_ind_meas :
        Measurable (D_M.indicator fun z : StateSpace ξ ↦ ENNReal.ofReal (err_M z)) := by
      let mφ : StateSpace ξ → ℝ := fun z ↦ (D.indicator err_amb) (z.1.1, z.2)
      have hmφ : Measurable mφ := herr_ind_meas.comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
      have heq : (D_M.indicator fun z : StateSpace ξ ↦ ENNReal.ofReal (err_M z)) =
          fun z ↦ ENNReal.ofReal (mφ z) := by
        ext z; by_cases hz : z ∈ D_M
        · have hwD : (z.1.1, z.2) ∈ D := mem_manifoldInvolutiveTube_iff.mp hz
          simp [mφ, hz, hwD, err_M]
        · have hwD : (z.1.1, z.2) ∉ D := mt mem_manifoldInvolutiveTube_iff.mpr hz
          simp [mφ, hz, hwD]
      rw [heq]; exact ENNReal.measurable_ofReal.comp hmφ
    calc ∫⁻ z, gramExchangeKernel V ξ τ ε z B ∂π_joint
      _ ≤ ∫⁻ z, (exactExchangeKernel V ξ τ ε z B +
            D_M.indicator (fun z ↦ ENNReal.ofReal (err_M z)) z) ∂π_joint := lintegral_mono hpt
      _ = (∫⁻ z, exactExchangeKernel V ξ τ ε z B ∂π_joint) +
            ∫⁻ z, D_M.indicator (fun z ↦ ENNReal.ofReal (err_M z)) z ∂π_joint :=
          lintegral_add_right _ hM_ind_meas
      _ = (∫⁻ z, exactExchangeKernel V ξ τ ε z B ∂π_joint) +
            ENNReal.ofReal (∫ z in D, err_amb z
              ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε))) := by
          rw [lintegral_indicator hD_M_meas, hlint_eq]
  have hnn : 0 ≤ ∫ z in D, err_amb z ∂((targetMeasure V ξ).prod (relaxedMeasure V ξ ε)) :=
    setIntegral_nonneg hD_meas fun _ _ ↦ abs_nonneg _
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnn, ← tvDist] at htr

private lemma dobrushin_perturbation_tvDist_le
    {X : Type*} [MeasurableSpace X] [Nonempty X]
    {P P_hat Q R R_hat : Kernel X X}
    [IsMarkovKernel P_hat]
    (hP_eq : P = R ∘ₖ Q) (hP_hat_eq : P_hat = R_hat ∘ₖ Q)
    {π₀ π_hat ν : Measure X} [IsProbabilityMeasure π₀] [IsProbabilityMeasure π_hat]
    (hQ_inv : Q.Invariant π₀) (hP_inv : P.Invariant π₀) (hP_hat_inv : P_hat.Invariant π_hat)
    {δ_hat : ℝ} (hδ_hat : 0 < δ_hat) (hdoeb : IsDoeblinMinorized (P_hat ^ 2) δ_hat ν) :
    tvDist π_hat π₀ ≤ (2 / δ_hat) * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀) := by
  have h2_hat : (P_hat ^ 2 : Kernel X X) ∘ₘ π_hat = π_hat := hP_hat_inv.pow_comp 2
  have hstep1 : tvDist π_hat π₀ ≤ (1 - δ_hat) * tvDist π_hat π₀ +
      tvDist ((P_hat ^ 2 : Kernel X X) ∘ₘ π₀) π₀ := by
    calc tvDist π_hat π₀
      _ = tvDist ((P_hat ^ 2 : Kernel X X) ∘ₘ π_hat) π₀ := by rw [h2_hat]
      _ ≤ tvDist ((P_hat ^ 2 : Kernel X X) ∘ₘ π_hat) ((P_hat ^ 2 : Kernel X X) ∘ₘ π₀) +
            tvDist ((P_hat ^ 2 : Kernel X X) ∘ₘ π₀) π₀ := tvDist_triangle _ _ _
      _ ≤ dobrushinCoeff (P_hat ^ 2) * tvDist π_hat π₀ +
            tvDist ((P_hat ^ 2 : Kernel X X) ∘ₘ π₀) π₀ := by
          gcongr
          exact tvDist_comp_le_mul_dobrushinCoeff (P_hat ^ 2) (by simp)
      _ ≤ (1 - δ_hat) * tvDist π_hat π₀ + tvDist ((P_hat ^ 2 : Kernel X X) ∘ₘ π₀) π₀ :=
          add_le_add (mul_le_mul_of_nonneg_right hdoeb.dobrushinCoeff_le tvDist_nonneg) le_rfl
  have hcomp_eq1 : P_hat ∘ₘ π₀ = R_hat ∘ₘ π₀ := by
    rw [hP_hat_eq, ← Measure.comp_assoc, hQ_inv.def]
  have hcomp_eq2 : P ∘ₘ π₀ = R ∘ₘ π₀ := by
    rw [hP_eq, ← Measure.comp_assoc, hQ_inv.def]
  have hstep2 : tvDist ((P_hat ^ 2 : Kernel X X) ∘ₘ π₀) π₀ ≤
      2 * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀) := by
    have hsq : (P_hat ^ 2 : Kernel X X) = P_hat ∘ₖ P_hat := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one]
    have hpi : tvDist (P_hat ∘ₘ π₀) π₀ = tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀) := by
      congr 1
      exact hP_inv.def.symm.trans hcomp_eq2
    rw [hsq, ← Measure.comp_assoc]
    calc tvDist (P_hat ∘ₘ (P_hat ∘ₘ π₀)) π₀
      _ ≤ tvDist (P_hat ∘ₘ (P_hat ∘ₘ π₀)) (P_hat ∘ₘ π₀) + tvDist (P_hat ∘ₘ π₀) π₀ :=
          tvDist_triangle _ _ _
      _ ≤ tvDist (P_hat ∘ₘ π₀) π₀ + tvDist (P_hat ∘ₘ π₀) π₀ := by
          gcongr; exact tvDist_comp_le P_hat (by simp)
      _ = 2 * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀) := by rw [hpi, two_mul]
  have hmul : δ_hat * tvDist π_hat π₀ ≤ 2 * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀) := by linarith
  calc tvDist π_hat π₀ = (δ_hat * tvDist π_hat π₀) / δ_hat := by field_simp [hδ_hat.ne']
    _ ≤ (2 * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀)) / δ_hat :=
        div_le_div_of_nonneg_right hmul hδ_hat.le
    _ = (2 / δ_hat) * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀) := by ring

/-- **Repaired Theorem 4.5**:
for sufficiently small `ε ∈ Ioc 0 ε₀`, the Gram-approximated replica-exchange chain `\widehat{P}`
admits a unique stationary probability measure `\widehat{\Pi}`, converges geometrically in total
variation from every initial state `z ∈ ↥M × ℝ^n`, and satisfies the `O(√ε)` perturbation bound
`‖\widehat{\Pi} - \Pi‖_TV ≤ C_bias * √ε`. -/
theorem gramReplicaExchange_tvDist_bias_le
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : ℝ → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    {ε_h δ_h : ℝ} [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hε_h : 0 < ε_h)
    (hhot : ∀ ε ∈ Ioc 0 ε_h, HotSamplerAssumptions V ξ ε (P_hot ε) K δ_h) :
    ∃ ε₀ C_bias : ℝ, 0 < ε₀ ∧ 0 < C_bias ∧
      ∀ ε ∈ Ioc 0 ε₀,
        ∃ π_hat : Measure (StateSpace ξ),
          IsProbabilityMeasure π_hat ∧
          (gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K).Invariant π_hat ∧
          (∀ π' : Measure (StateSpace ξ), IsProbabilityMeasure π' →
            (gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K).Invariant π' →
            π' = π_hat) ∧
          (∀ z : StateSpace ξ, Tendsto
            (fun N : ℕ ↦ tvDist
              (((gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K ^ N :
                  Kernel (StateSpace ξ) (StateSpace ξ))) ∘ₘ Measure.dirac z)
              π_hat)
            atTop (𝓝 0)) ∧
          tvDist π_hat (jointTargetMeasure V ξ ε) ≤ C_bias * Real.sqrt ε := by
  have hjac := hjac_of_tangentHessianOp_le hξ hE_bd
  obtain ⟨ε_1, δ_hat, hε_1, hδ_hat, hdoeb_unif⟩ :=
    isDoeblinMinorized_gramReplicaExchangeKernel_sq_uniform hξ hM hM_comp hV hcoer hτ hreach
      hE_bd hcold_inv hε_h hhot
  obtain ⟨ε_2, C_err, hε_2, hC_err, herr_bd⟩ :=
    gram_approximation_weighted_error_of_isCompact hξ hM hM_comp hV hcoer hτ hreach hE_bd
  let ε₀ : ℝ := min ε_1 (min ε_2 ε_h)
  let C_bias : ℝ := (4 * C_err) / δ_hat
  have hε₀ : 0 < ε₀ := lt_min hε_1 (lt_min hε_2 hε_h)
  have hC_bias : 0 < C_bias := div_pos (mul_pos (by norm_num) hC_err) hδ_hat
  have ⟨q₀, hq₀⟩ := hM
  have : Nonempty (StateSpace ξ) := ⟨(⟨q₀, hq₀⟩, 0)⟩
  refine ⟨ε₀, C_bias, hε₀, hC_bias, fun ε hε ↦ ?_⟩
  have hε_1_in : ε ∈ Ioc 0 ε_1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_2_in : ε ∈ Ioc 0 ε_2 := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_h_in : ε ∈ Ioc 0 ε_h := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have := (hhot ε hε_h_in).hot_isMarkov
  have : IsMarkovKernel (exactExchangeKernel V ξ τ ε) :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  have : IsMarkovKernel (gramExchangeKernel V ξ τ ε) :=
    isMarkovKernel_gramExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach
  have : IsMarkovKernel (indepEvolutionKernel P_cold (P_hot ε) K) :=
    isMarkovKernel_indepEvolutionKernel P_cold (P_hot ε) K
  have : IsMarkovKernel (replicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K) :=
    isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac P_cold
      (P_hot ε) K
  have : IsMarkovKernel (gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K) :=
    isMarkovKernel_gramReplicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach P_cold
      (P_hot ε) K
  have hint := integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε.1
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε.1
  obtain ⟨ν_ε, hdoeb⟩ := hdoeb_unif ε hε_1_in
  obtain ⟨π_hat, ⟨hπ_hat_prob, hπ_hat_inv⟩, hπ_hat_uniq⟩ :=
    hdoeb.existsUnique_invariant_pow zero_lt_two hδ_hat
  refine ⟨π_hat, hπ_hat_prob, hπ_hat_inv, fun π' hπ'_prob hπ'_inv ↦ hπ_hat_uniq π'
      ⟨hπ'_prob, hπ'_inv⟩, fun z ↦ ?_, ?_⟩
  · have hδ_le : δ_hat ≤ 1 := hdoeb.eps_le_one
    have hpow : Tendsto (fun N : ℕ ↦ 2 * (1 - δ_hat) ^ (N / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (1 - δ_hat) ^ (N / 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ_le)
          (sub_lt_self 1 hδ_hat)).comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b * 2, fun _ hn ↦
            (Nat.le_div_iff_mul_le zero_lt_two).mpr hn⟩)
      simpa only [mul_zero] using h1.const_mul 2
    exact squeeze_zero (fun _ ↦ tvDist_nonneg) (fun N ↦ by
      have hle := hdoeb.tvDist_div_two_pow_comp_invariant_le_of_pow (μ := Measure.dirac z)
        hπ_hat_inv N
      linarith) hpow
  · have hQ_inv : (indepEvolutionKernel P_cold (P_hot ε) K).Invariant
        (jointTargetMeasure V ξ ε) := by
      rw [jointTargetMeasure_def]
      exact indepEvolutionKernel_invariant hcold_inv
        (hhot ε hε_h_in).hot_reversible.invariant K
    have hP_inv : (replicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K).Invariant
        (jointTargetMeasure V ξ ε) :=
      replicaExchangeKernel_invariant hξ hM hV hint hε.1 hτ hreach hjac K
        hcold_inv (hhot ε hε_h_in).hot_reversible.invariant
    have hpert := dobrushin_perturbation_tvDist_le
      (replicaExchangeKernel_def V ξ τ ε P_cold (P_hot ε) K)
      (gramReplicaExchangeKernel_def V ξ τ ε P_cold (P_hot ε) K)
      hQ_inv hP_inv hπ_hat_inv hδ_hat hdoeb
    have htv_ex := (tvDist_gramExchange_exactExchange_comp_le hξ hM hM_comp hV hε.1 hτ hreach
      hjac).trans (mul_le_mul_of_nonneg_left (herr_bd ε hε_2_in) zero_le_two)
    calc tvDist π_hat (jointTargetMeasure V ξ ε)
      _ ≤ (2 / δ_hat) * tvDist (gramExchangeKernel V ξ τ ε ∘ₘ jointTargetMeasure V ξ ε)
            (exactExchangeKernel V ξ τ ε ∘ₘ jointTargetMeasure V ξ ε) := hpert
      _ ≤ (2 / δ_hat) * (2 * (C_err * Real.sqrt ε)) :=
          mul_le_mul_of_nonneg_left htv_ex (by positivity)
      _ = C_bias * Real.sqrt ε := by simp only [C_bias]; ring

end RepairedTheorem45

section NonVacuityWitness

variable {n m : ℕ}

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → Measure α) (B : Set α) :
    (∑ i ∈ s, f i) B = ∑ i ∈ s, f i B := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [lintegral_add_left (hf a), ih]

/-- Component-wise reset-mixture kernel on a partitioned space `α` that mixes with probability
`1 / 2` toward the component-restricted probability measure `(μ (M_comp i))⁻¹ • μ.restrict
(M_comp i)` inside each `M_comp i`, keeping every trajectory trapped inside its initial
component. -/
noncomputable def componentResetKernel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {M_k : ℕ} (M_comp : Fin M_k → Set α)
    (hmeas : ∀ i, MeasurableSet (M_comp i)) : Kernel α α where
  toFun q := ENNReal.ofReal (1 / 2) • Measure.dirac q +
    ENNReal.ofReal (1 / 2) • ∑ i : Fin M_k,
      @ite _ (q ∈ M_comp i) (Classical.propDecidable _)
        ((μ (M_comp i))⁻¹ • μ.restrict (M_comp i)) 0
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    have hid : Measurable fun q : α ↦ Measure.dirac q B := by
      simpa only [Kernel.id_apply] using (Kernel.id : Kernel α α).measurable_coe hB
    have hsum : Measurable fun q : α ↦ (∑ i : Fin M_k,
        @ite _ (q ∈ M_comp i) (Classical.propDecidable _)
          ((μ (M_comp i))⁻¹ • μ.restrict (M_comp i)) 0) B := by
      have heq : (fun q : α ↦ (∑ i : Fin M_k,
          @ite _ (q ∈ M_comp i) (Classical.propDecidable _)
            ((μ (M_comp i))⁻¹ • μ.restrict (M_comp i)) 0) B) =
          fun q : α ↦ ∑ i : Fin M_k,
            @ite _ (q ∈ M_comp i) (Classical.propDecidable _)
              ((μ (M_comp i))⁻¹ * μ (B ∩ M_comp i)) 0 := by
        ext q
        rw [finset_sum_measure_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hq : q ∈ M_comp i
        · simp [hq, smul_apply, Measure.restrict_apply hB, smul_eq_mul]
        · simp [hq]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Measurable.ite (hmeas i) measurable_const measurable_const
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact (measurable_const.mul hid).add (measurable_const.mul hsum)

lemma componentResetKernel_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {M_k : ℕ} (M_comp : Fin M_k → Set α)
    (hmeas : ∀ i, MeasurableSet (M_comp i)) (q : α) :
    componentResetKernel μ M_comp hmeas q =
      ENNReal.ofReal (1 / 2) • Measure.dirac q +
        ENNReal.ofReal (1 / 2) • ∑ i : Fin M_k,
          @ite _ (q ∈ M_comp i) (Classical.propDecidable _)
            ((μ (M_comp i))⁻¹ • μ.restrict (M_comp i)) 0 := by
  rfl

theorem componentResetKernel_apply' {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {M_k : ℕ} (M_comp : Fin M_k → Set α)
    (hmeas : ∀ i, MeasurableSet (M_comp i)) (q : α) {B : Set α} (hB : MeasurableSet B) :
    componentResetKernel μ M_comp hmeas q B =
      ENNReal.ofReal (1 / 2) * Measure.dirac q B +
        ENNReal.ofReal (1 / 2) * ∑ i : Fin M_k,
          @ite _ (q ∈ M_comp i) (Classical.propDecidable _)
            ((μ (M_comp i))⁻¹ * μ (B ∩ M_comp i)) 0 := by
  rw [componentResetKernel_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, finset_sum_measure_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hq : q ∈ M_comp i
  · simp [hq, _root_.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
  · simp [hq]

theorem componentResetKernel_apply_of_mem {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {M_k : ℕ} (M_comp : Fin M_k → Set α)
    (hmeas : ∀ i, MeasurableSet (M_comp i)) (hdisj : Pairwise (Disjoint on M_comp))
    {i : Fin M_k} {q : α} (hq : q ∈ M_comp i) :
    componentResetKernel μ M_comp hmeas q =
      ENNReal.ofReal (1 / 2) • Measure.dirac q +
        ENNReal.ofReal (1 / 2) • ((μ (M_comp i))⁻¹ • μ.restrict (M_comp i)) := by
  rw [componentResetKernel_def]
  have hsum : ∑ j : Fin M_k, @ite _ (q ∈ M_comp j) (Classical.propDecidable _)
      ((μ (M_comp j))⁻¹ • μ.restrict (M_comp j)) 0 =
      (μ (M_comp i))⁻¹ • μ.restrict (M_comp i) := by
    rw [Finset.sum_eq_single i]
    · simp [hq]
    · intro j _ hji
      have hnot : q ∉ M_comp j := fun hqj ↦
        Set.disjoint_left.mp (hdisj hji.symm) hq hqj
      simp [hnot]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]

theorem isMarkovKernel_componentResetKernel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {M_k : ℕ} (M_comp : Fin M_k → Set α)
    (hmeas : ∀ i, MeasurableSet (M_comp i)) (hdisj : Pairwise (Disjoint on M_comp))
    (hcov : (⋃ i : Fin M_k, M_comp i) = univ) (hpos : ∀ i, 0 < μ (M_comp i)) :
    IsMarkovKernel (componentResetKernel μ M_comp hmeas) := by
  refine ⟨fun q ↦ ⟨?_⟩⟩
  have hq_u : q ∈ ⋃ i : Fin M_k, M_comp i := by rw [hcov]; exact mem_univ q
  obtain ⟨i, hqi⟩ := mem_iUnion.mp hq_u
  rw [componentResetKernel_apply_of_mem μ M_comp hmeas hdisj hqi, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, mul_one,
    _root_.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ENNReal.inv_mul_cancel (hpos i).ne' (measure_ne_top μ (M_comp i)), mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem isReversible_componentResetKernel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {M_k : ℕ} (M_comp : Fin M_k → Set α)
    (hmeas : ∀ i, MeasurableSet (M_comp i)) :
    (componentResetKernel μ M_comp hmeas).IsReversible μ := by
  intro A B hA hB
  have h_eval : ∀ (X Y : Set α), MeasurableSet X → MeasurableSet Y →
      ∫⁻ q in X, componentResetKernel μ M_comp hmeas q Y ∂μ =
        ENNReal.ofReal (1 / 2) * μ (X ∩ Y) +
          ENNReal.ofReal (1 / 2) * ∑ i : Fin M_k,
            (μ (M_comp i))⁻¹ * (μ (X ∩ M_comp i) * μ (Y ∩ M_comp i)) := by
    intro X Y hX hY
    have hpt : ∀ q, componentResetKernel μ M_comp hmeas q Y =
        ENNReal.ofReal (1 / 2) * Y.indicator (1 : α → ℝ≥0∞) q +
          ENNReal.ofReal (1 / 2) * ∑ i : Fin M_k,
            (M_comp i).indicator
              (fun _ ↦ (μ (M_comp i))⁻¹ * μ (Y ∩ M_comp i)) q := fun q ↦ by
      rw [componentResetKernel_apply' μ M_comp hmeas q hY, Measure.dirac_apply' _ hY]
      have hsum : ∑ i : Fin M_k, @ite _ (q ∈ M_comp i) (Classical.propDecidable _)
            ((μ (M_comp i))⁻¹ * μ (Y ∩ M_comp i)) 0 =
          ∑ i : Fin M_k, (M_comp i).indicator
            (fun _ ↦ (μ (M_comp i))⁻¹ * μ (Y ∩ M_comp i)) q := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hq : q ∈ M_comp i <;> simp [hq]
      rw [hsum]
    simp_rw [hpt]
    have h_ind : ∀ i : Fin M_k, Measurable fun q : α ↦
        (M_comp i).indicator (fun _ ↦ (μ (M_comp i))⁻¹ * μ (Y ∩ M_comp i)) q := fun i ↦
      measurable_const.indicator (hmeas i)
    have h_sum_m : Measurable fun q : α ↦ ENNReal.ofReal (1 / 2) * ∑ i : Fin M_k,
        (M_comp i).indicator (fun _ ↦ (μ (M_comp i))⁻¹ * μ (Y ∩ M_comp i)) q :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ h_ind i)
    rw [lintegral_add_right _ h_sum_m, lintegral_const_mul _ (measurable_ind1_mk hY),
      lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦ h_ind i),
      lintegral_finset_sum_meas Finset.univ h_ind]
    have h_dirac : ∫⁻ q in X, Y.indicator (1 : α → ℝ≥0∞) q ∂μ = μ (X ∩ Y) := by
      rw [setLIntegral_indicator hY]
      simp only [Pi.one_apply, setLIntegral_const, one_mul, inter_comm Y X]
    have h_term : ∀ i : Fin M_k,
        ∫⁻ q in X, (M_comp i).indicator (fun _ ↦ (μ (M_comp i))⁻¹ * μ (Y ∩ M_comp i)) q ∂μ =
          (μ (M_comp i))⁻¹ * (μ (X ∩ M_comp i) * μ (Y ∩ M_comp i)) := fun i ↦ by
      rw [setLIntegral_indicator (hmeas i), setLIntegral_const, inter_comm (M_comp i) X]
      ring
    simp_rw [h_dirac, h_term]
  rw [h_eval A B hA hB, h_eval B A hB hA, inter_comm A B]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (μ (A ∩ M_comp i)) (μ (B ∩ M_comp i))]

theorem componentResetKernel_pow_compl_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {M_k : ℕ} (M_comp : Fin M_k → Set α)
    (hmeas : ∀ i, MeasurableSet (M_comp i)) (hdisj : Pairwise (Disjoint on M_comp))
    (hcov : (⋃ i : Fin M_k, M_comp i) = univ) (hpos : ∀ i, 0 < μ (M_comp i))
    {i : Fin M_k} {q : α} (hq : q ∈ M_comp i) (k : ℕ) :
    ((componentResetKernel μ M_comp hmeas ^ k : Kernel α α) q) (M_comp i)ᶜ = 0 := by
  have : IsMarkovKernel (componentResetKernel μ M_comp hmeas) :=
    isMarkovKernel_componentResetKernel μ M_comp hmeas hdisj hcov hpos
  let κ := componentResetKernel μ M_comp hmeas
  induction k generalizing q with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (hmeas i).compl, indicator_of_notMem (notMem_compl_iff.mpr hq)]
  | succ k ih =>
    have hpow : (κ ^ (k + 1) : Kernel α α) = (κ ^ k) ∘ₖ κ := by rw [Kernel.pow_add, pow_one]
    rw [show componentResetKernel μ M_comp hmeas ^ (k + 1) = (κ ^ k) ∘ₖ κ from hpow,
      Kernel.comp_apply' _ _ _ (hmeas i).compl]
    have h0 : κ q (M_comp i)ᶜ = 0 := by
      rw [componentResetKernel_apply_of_mem μ M_comp hmeas hdisj hq, _root_.add_apply,
        _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (hmeas i).compl, indicator_of_notMem (notMem_compl_iff.mpr hq),
        mul_zero, zero_add, _root_.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hmeas i).compl, compl_inter_self, measure_empty, mul_zero,
        mul_zero]
    have hae : ∀ᵐ q₁ ∂(κ q), q₁ ∈ M_comp i := by rw [ae_iff]; exact h0
    have hae_zero : (fun q₁ ↦ (κ ^ k) q₁ (M_comp i)ᶜ) =ᵐ[κ q] 0 := hae.mono fun q₁ hq₁ ↦ ih hq₁
    rw [lintegral_congr_ae hae_zero]
    simp

theorem componentResetKernel_pow_minorized {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {M_k : ℕ} (M_comp : Fin M_k → Set α)
    (hmeas : ∀ i, MeasurableSet (M_comp i)) (hdisj : Pairwise (Disjoint on M_comp))
    (hcov : (⋃ i : Fin M_k, M_comp i) = univ) (hpos : ∀ i, 0 < μ (M_comp i))
    {K : ℕ} (hK : 1 ≤ K) {i : Fin M_k} {q : α} (hq : q ∈ M_comp i)
    {B : Set α} (hB : MeasurableSet B) :
    ENNReal.ofReal (1 / 2) * μ.restrict (M_comp i) B ≤
      ((componentResetKernel μ M_comp hmeas ^ K : Kernel α α) q) B := by
  have : IsMarkovKernel (componentResetKernel μ M_comp hmeas) :=
    isMarkovKernel_componentResetKernel μ M_comp hmeas hdisj hcov hpos
  let κ := componentResetKernel μ M_comp hmeas
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hK
  have hpow : (κ ^ K : Kernel α α) = κ ∘ₖ (κ ^ k) := by
    rw [hk, Kernel.pow_add, pow_one]
  rw [show componentResetKernel μ M_comp hmeas ^ K = κ ∘ₖ (κ ^ k) from hpow,
    Kernel.comp_apply' _ _ _ hB]
  have h0 : (κ ^ k) q (M_comp i)ᶜ = 0 :=
    componentResetKernel_pow_compl_eq_zero μ M_comp hmeas hdisj hcov hpos hq k
  have hprob : (κ ^ k) q (M_comp i) = 1 := by
    have hsum := measure_add_measure_compl (μ := (κ ^ k) q) (hmeas i)
    rw [h0, add_zero, measure_univ] at hsum
    exact hsum
  have hinv_ge : (1 : ℝ≥0∞) ≤ (μ (M_comp i))⁻¹ := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr (prob_le_one (μ := μ) (s := M_comp i))
  have hpt : ∀ q₁ ∈ M_comp i, ENNReal.ofReal (1 / 2) * μ.restrict (M_comp i) B ≤ κ q₁ B := by
    intro q₁ hq₁
    rw [componentResetKernel_apply_of_mem μ M_comp hmeas hdisj hq₁, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      _root_.smul_apply, smul_eq_mul]
    have h1 : ENNReal.ofReal (1 / 2) * μ.restrict (M_comp i) B ≤
        ENNReal.ofReal (1 / 2) * ((μ (M_comp i))⁻¹ * μ.restrict (M_comp i) B) := by
      calc ENNReal.ofReal (1 / 2) * μ.restrict (M_comp i) B
        _ = ENNReal.ofReal (1 / 2) * (1 * μ.restrict (M_comp i) B) := by rw [one_mul]
        _ ≤ ENNReal.ofReal (1 / 2) * ((μ (M_comp i))⁻¹ * μ.restrict (M_comp i) B) := by gcongr
    exact h1.trans le_add_self
  calc ENNReal.ofReal (1 / 2) * μ.restrict (M_comp i) B
    _ = (ENNReal.ofReal (1 / 2) * μ.restrict (M_comp i) B) * (κ ^ k) q (M_comp i) := by
        rw [hprob, mul_one]
    _ = ∫⁻ _q₁ in M_comp i, ENNReal.ofReal (1 / 2) * μ.restrict (M_comp i) B ∂((κ ^ k) q) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ q₁ in M_comp i, κ q₁ B ∂((κ ^ k) q) := setLIntegral_mono' (hmeas i) hpt
    _ ≤ ∫⁻ q₁, κ q₁ B ∂((κ ^ k) q) := setLIntegral_le_lintegral _ _

theorem coldSamplerAssumptions_componentResetKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {K : ℕ} (hK : 1 ≤ K) {M_k : ℕ} (M_comp : Fin M_k → Set (↥(implicitManifold ξ)))
    (hmeas : ∀ i, MeasurableSet (M_comp i)) (hdisj : Pairwise (Disjoint on M_comp))
    (hcov : (⋃ i : Fin M_k, M_comp i) = univ)
    (hpos : ∀ i, 0 < manifoldTargetMeasure V ξ (M_comp i)) :
    ColdSamplerAssumptions V ξ
      (componentResetKernel (manifoldTargetMeasure V ξ) M_comp hmeas) K M_comp (1 / 2) := by
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure_of_isCompact hξ hM hM_comp hV.smooth.continuous
  refine ⟨hmeas, hdisj, hcov, hpos,
    isMarkovKernel_componentResetKernel _ M_comp hmeas hdisj hcov hpos,
    isReversible_componentResetKernel _ M_comp hmeas, by norm_num, fun i q hq B hB ↦
      componentResetKernel_pow_minorized _ M_comp hmeas hdisj hcov hpos hK hq hB⟩

theorem isReversible_resetMixtureKernel {α : Type*} [MeasurableSpace α]
    {δ : ℝ} (ν : Measure α) :
    (resetMixtureKernel δ ν).IsReversible ν := by
  intro A B hA hB
  have h_eval : ∀ (X Y : Set α), MeasurableSet X → MeasurableSet Y →
      ∫⁻ x in X, resetMixtureKernel δ ν x Y ∂ν =
        ENNReal.ofReal (1 - δ) * ν (X ∩ Y) + ENNReal.ofReal δ * (ν X * ν Y) := by
    intro X Y hX hY
    have hpt : ∀ x, resetMixtureKernel δ ν x Y =
        ENNReal.ofReal (1 - δ) * Y.indicator (1 : α → ℝ≥0∞) x +
          ENNReal.ofReal δ * ν Y := fun x ↦ by
      rw [resetMixtureKernel_apply', Measure.dirac_apply' _ hY]
    simp_rw [hpt]
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (measurable_ind1_mk hY),
      setLIntegral_indicator hY]
    simp only [Pi.one_apply, setLIntegral_const, one_mul, inter_comm Y X]
    ring
  rw [h_eval A B hA hB, h_eval B A hB hA, inter_comm A B, mul_comm (ν A) (ν B)]

theorem isDoeblinMinorized_resetMixtureKernel_pow {α : Type*} [MeasurableSpace α]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ν : Measure α) [IsProbabilityMeasure ν]
    {K : ℕ} (hK : 1 ≤ K) :
    IsDoeblinMinorized ((resetMixtureKernel δ ν) ^ K) δ ν := by
  have : IsMarkovKernel (resetMixtureKernel δ ν) := isMarkovKernel_resetMixtureKernel hδ0 hδ1 ν
  refine isDoeblinMinorized_iff.mpr ⟨hδ0, inferInstance, fun x B hB ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hK
  rw [hk, Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ hB]
  calc ENNReal.ofReal δ * ν B
    _ = (ENNReal.ofReal δ * ν B) * ((resetMixtureKernel δ ν ^ k : Kernel α α) x) univ := by
        rw [measure_univ, mul_one]
    _ = ∫⁻ _y, ENNReal.ofReal δ * ν B ∂((resetMixtureKernel δ ν ^ k : Kernel α α) x) :=
        (lintegral_const _).symm
    _ ≤ ∫⁻ y, resetMixtureKernel δ ν y B ∂((resetMixtureKernel δ ν ^ k : Kernel α α) x) :=
        lintegral_mono fun y ↦ (isDoeblinMinorized_resetMixtureKernel hδ0 ν).le_apply y hB

theorem hotSamplerAssumptions_resetMixtureKernel
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    HotSamplerAssumptions V ξ ε
      (resetMixtureKernel (1 / 2) (relaxedMeasure V ξ ε)) K (1 / 2) := by
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  refine ⟨isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _,
    isReversible_resetMixtureKernel _, by norm_num,
    isDoeblinMinorized_resetMixtureKernel_pow (by norm_num) (by norm_num) _ hK⟩

/-- **Non-vacuity witness for `SamplerAssumptions`** on an arbitrary finite measurable partition
`M_comp` of positive `manifoldTargetMeasure`: produces Markov kernels `P_cold` and `P_hot`
satisfying `SamplerAssumptions V ξ ε P_cold P_hot K M_comp (1 / 2) (1 / 2)` for every `1 ≤ K`,
even though `P_cold` stays trapped inside each component `M_comp i` forever. -/
theorem exists_samplerAssumptions_of_partition
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K)
    {M_k : ℕ} (M_comp : Fin M_k → Set (↥(implicitManifold ξ)))
    (hmeas : ∀ i, MeasurableSet (M_comp i)) (hdisj : Pairwise (Disjoint on M_comp))
    (hcov : (⋃ i : Fin M_k, M_comp i) = univ)
    (hpos : ∀ i, 0 < manifoldTargetMeasure V ξ (M_comp i)) :
    ∃ (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
      (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (δ_c δ_h : ℝ),
      SamplerAssumptions V ξ ε P_cold P_hot K M_comp δ_c δ_h ∧
      ∀ (k : ℕ) (i : Fin M_k) (q : ↥(implicitManifold ξ)),
        q ∈ M_comp i → (P_cold ^ k) q (M_comp i)ᶜ = 0 := by
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure_of_isCompact hξ hM hM_comp hV.smooth.continuous
  refine ⟨componentResetKernel (manifoldTargetMeasure V ξ) M_comp hmeas,
    resetMixtureKernel (1 / 2) (relaxedMeasure V ξ ε), 1 / 2, 1 / 2,
    ⟨coldSamplerAssumptions_componentResetKernel hξ hM hM_comp hV hK M_comp hmeas hdisj hcov hpos,
      hotSamplerAssumptions_resetMixtureKernel hξ hV hε hK⟩,
    fun k i q hq ↦
      componentResetKernel_pow_compl_eq_zero _ M_comp hmeas hdisj hcov hpos hq k⟩

/-- Parameter-free non-vacuity witness on the single-piece trivial partition `fun _ : Fin 1 ↦ univ`.
-/
theorem exists_samplerAssumptions_univ
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    ∃ (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
      (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (δ_c δ_h : ℝ),
      SamplerAssumptions V ξ ε P_cold P_hot K (fun _ : Fin 1 ↦ univ) δ_c δ_h := by
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have hmeas : ∀ _i : Fin 1, MeasurableSet (univ : Set (↥(implicitManifold ξ))) :=
    fun _ ↦ MeasurableSet.univ
  have hdisj : Pairwise (Disjoint on fun _ : Fin 1 ↦ (univ : Set (↥(implicitManifold ξ)))) :=
    fun i j hij ↦ absurd (Fin.ext (by omega)) hij
  have hcov : (⋃ _i : Fin 1, (univ : Set (↥(implicitManifold ξ)))) = univ :=
    iUnion_const _
  have hpos : ∀ _i : Fin 1, 0 < manifoldTargetMeasure V ξ univ := fun _ ↦ by
    rw [measure_univ]; exact zero_lt_one
  obtain ⟨P_cold, P_hot, δ_c, δ_h, hsamp, _⟩ := exists_samplerAssumptions_of_partition hξ hM
    hM_comp hV hε hK (fun _ : Fin 1 ↦ univ) hmeas hdisj hcov hpos
  exact ⟨P_cold, P_hot, δ_c, δ_h, hsamp⟩

end NonVacuityWitness

end Papers.arxiv_2604_22055
