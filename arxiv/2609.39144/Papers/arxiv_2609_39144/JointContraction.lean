module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.CoalescentCoupling
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# One-Block Contraction of the Joint Scaled SGD Kernel (`arxiv-2609.39144`)

Formalization of Proposition `prop:block-contract` (`main.tex` L216--224) and Appendix E.1
(`app:joint-proof`, `main.tex` L1113--1189) for Junghoon Seo, *Sharp Stationary Gaussian
Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`).

## Main declarations

- **Path-space representation & moment propagation**: `scaledIter`, `jointSgdKernel_pow_apply`,
  `map_snd_comp_jointSgdKernel_pow`, `map_snd_comp_jointSgdKernel_pow_of_invariant`,
  `norm_scaledIter_succ_le`, `norm_scaledIter_le`,
  `hasFiniteFirstYMoment_comp_jointSgdKernel_pow`.
- **Explicit contraction parameters**: `blockContractT`, `blockContractKappa`,
  `blockContractAlpha`, together with positivity and exponential/geometric contraction estimates.
- **Joint one-block contraction**: `norm_scaledIter_succ_sub_le` (`\eqref{eq:Delta-rec}`),
  `wJoint_jointSgdKernel_pow_point_le` (`\eqref{eq:point-contract}`),
  `wJoint_comp_jointSgdKernel_pow_le`, and `prop_block_contract` (`prop:block-contract`).

## Source correspondence

- Section 3 (`main.tex` L186, L216--224): `\eqref{eq:scaled-rec}` and `prop:block-contract`.
- Appendix E.1 (`app:joint-proof`, `main.tex` L1113--1189): `\eqref{eq:Delta-rec}` (`L1132`),
  `\eqref{eq:Delta-block}` (`L1156`), `\eqref{eq:Z-block}` (`L1163`), and
  `\eqref{eq:point-contract}` (`L1180`).

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_39144

/-! ### 1. Path-Space Representation, Marginal Evolution, and Moment Preservation -/

section PathRepresentation

/-- Scaled SGD trajectory `Y_k` driven by a deterministic Markov noise path `ω : ℕ → Z`
starting at `y₀ : ℝ^d`: `Y_0 = y₀` and `Y_{k+1} = 𝒯_α(Y_k) + √α ξ(ω_k)`. -/
def scaledIter {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Z) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => y₀
  | k + 1 => scaledStepMap f α (scaledIter f ξ α y₀ ω k) + Real.sqrt α • ξ (ω k)

/-- Initial value `scaledIter f ξ α y₀ ω 0 = y₀`. -/
@[simp]
theorem scaledIter_zero {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) :
    scaledIter f ξ α y₀ ω 0 = y₀ := by
  rfl

/-- One-step recursion for `scaledIter`. -/
@[simp]
theorem scaledIter_succ {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Z) (k : ℕ) :
    scaledIter f ξ α y₀ ω (k + 1) =
      scaledStepMap f α (scaledIter f ξ α y₀ ω k) + Real.sqrt α • ξ (ω k) := by
  rfl

/-- Measurability of `ω ↦ scaledIter f ξ α y₀ ω n` when `ξ` is measurable. -/
theorem measurable_scaledIter {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {ξ : Z → EuclideanSpace ℝ (Fin d)}
    (hξ : Measurable ξ) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Measurable fun ω : ℕ → Z ↦ scaledIter f ξ α y₀ ω n := by
  induction n with
  | zero => simp [measurable_const]
  | succ k ih =>
    simp_rw [scaledIter_succ]
    exact ((measurable_scaledStepMap α).comp ih).add
      ((hξ.comp (measurable_pi_apply k)).const_smul (Real.sqrt α))

private def extendPrefix {Z : Type*} (n : ℕ) (w : Fin (n + 1) → Z) (k : ℕ) : Z :=
  if hk : k ≤ n then w ⟨k, Nat.lt_succ_of_le hk⟩ else w ⟨0, Nat.zero_lt_succ n⟩

private lemma measurable_extendPrefix {Z : Type*} [MeasurableSpace Z] (n : ℕ) :
    Measurable (extendPrefix (Z := Z) n) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  by_cases hk : k ≤ n
  · simp only [extendPrefix, hk, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [extendPrefix, hk, ↓reduceDIte]
    exact measurable_pi_apply _

private lemma scaledIter_extendPrefix {d : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : ℕ → Z) :
    ∀ k ≤ n, scaledIter f ξ α y₀ (extendPrefix n fun i : Fin (n + 1) ↦ ω i.1) k =
      scaledIter f ξ α y₀ ω k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k ≤ n := Nat.le_of_succ_le hk
    simp only [scaledIter_succ, ih hlt]
    have hω : extendPrefix n (fun i : Fin (n + 1) ↦ ω i.1) k = ω k := by
      simp [extendPrefix, hlt]
    rw [hω]

private lemma map_compProd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {Ψ : α × β → γ} (hΨ : Measurable Ψ) :
    (μ ⊗ₘ κ).map Ψ = (fun a ↦ (κ a).map (fun b ↦ Ψ (a, b))) ∘ₘ μ := by
  have hsec : ∀ a, Measurable (fun b ↦ Ψ (a, b)) := fun a ↦ hΨ.comp measurable_prodMk_left
  have hm : Measurable fun a ↦ (κ a).map (fun b ↦ Ψ (a, b)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun a ↦ ((κ a).map (fun b ↦ Ψ (a, b))) s) =
        fun a ↦ κ a (Prod.mk a ⁻¹' (Ψ ⁻¹' s)) := by
      funext a
      rw [Measure.map_apply (hsec a) hs]
      rfl
    rw [hfun]
    exact Kernel.measurable_kernel_prodMk_left (hΨ hs)
  ext s hs
  rw [Measure.map_apply hΨ hs, Measure.compProd_apply (hΨ hs),
    Measure.bind_apply hs hm.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.map_apply (hsec a) hs]
  rfl

/-- Path-space representation of `(jointSgdKernel f P ξ α hξ) ^ n` started from `(y, z)`. -/
theorem jointSgdKernel_pow_apply {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (hξ : Measurable ξ) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) (z : Z) :
    ((jointSgdKernel f P ξ α hξ) ^ n) (y, z) =
      (P.markovChainKernel z).map (fun ω ↦ (scaledIter f ξ α y ω n, ω n)) := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    have hmap : (fun ω : ℕ → Z ↦ (scaledIter f ξ α y ω 0, ω 0)) =
        (fun z₀ : Z ↦ (y, z₀)) ∘ (fun ω : ℕ → Z ↦ ω 0) := by
      funext ω; simp
    rw [hmap, ← Measure.map_map (f := fun ω : ℕ → Z ↦ ω 0) (g := Prod.mk y)
        measurable_prodMk_left (measurable_pi_apply 0),
      Kernel.markovChainKernel_apply, markovChainLaw_map_eval_zero,
      Measure.map_dirac' measurable_prodMk_left]
  | succ n ih =>
    have hpair_meas : Measurable fun ω : ℕ → Z ↦ (scaledIter f ξ α y ω n, ω n) :=
      (measurable_scaledIter f hξ α y n).prodMk (measurable_pi_apply n)
    have hLHS : ((jointSgdKernel f P ξ α hξ) ^ (n + 1)) (y, z) =
        (fun ω ↦ (P (ω n)).map (fun z' ↦ (scaledIter f ξ α y ω (n + 1), z'))) ∘ₘ
          P.markovChainKernel z := by
      conv_lhs => rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply, ih,
        Measure.bind_map (g := ⇑(jointSgdKernel f P ξ α hξ)) hpair_meas.aemeasurable
          (Kernel.aemeasurable _)]
      refine Measure.bind_congr_right (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [jointSgdKernel_apply]
      simp only [jointSgdStep_def, scaledIter_succ]
    let φ : (Fin (n + 1) → Z) → EuclideanSpace ℝ (Fin d) :=
      fun w ↦ scaledIter f ξ α y (extendPrefix n w) n
    have hφ_meas : Measurable φ :=
      (measurable_scaledIter f hξ α y n).comp (measurable_extendPrefix n)
    let Ψ : (Fin (n + 1) → Z) × Z → EuclideanSpace ℝ (Fin d) × Z :=
      fun q ↦ (scaledStepMap f α (φ q.1) + Real.sqrt α • ξ (q.1 (Fin.last n)), q.2)
    have hΨ_meas : Measurable Ψ :=
      (((measurable_scaledStepMap α).comp (hφ_meas.comp measurable_fst)).add
        ((hξ.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst)).const_smul
          (Real.sqrt α))).prodMk measurable_snd
    have hpre_meas : Measurable fun ω : ℕ → Z ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)) :=
      (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (n + 1))
    have hcomp_eq : (fun ω : ℕ → Z ↦ (scaledIter f ξ α y ω (n + 1), ω (n + 1))) =
        Ψ ∘ (fun ω : ℕ → Z ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) := by
      funext ω
      simp only [Function.comp_apply, Ψ, φ, scaledIter_succ,
        scaledIter_extendPrefix f ξ α y n ω n le_rfl, Fin.last]
    have hfin_meas : Measurable fun ω : ℕ → Z ↦ (fun i : Fin (n + 1) ↦ ω i.1) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
    let κp : Kernel (Fin (n + 1) → Z) Z :=
      P.comap (fun u : Fin (n + 1) → Z ↦ u (Fin.last n)) (measurable_pi_apply (Fin.last n))
    have hmap_meas : Measurable fun w : Fin (n + 1) → Z ↦
        (κp w).map (fun z' ↦ Ψ (w, z')) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have hfun : (fun w : Fin (n + 1) → Z ↦ ((κp w).map (fun z' ↦ Ψ (w, z'))) s) =
          fun w ↦ κp w (Prod.mk w ⁻¹' (Ψ ⁻¹' s)) := by
        funext w
        rw [show (fun z' ↦ Ψ (w, z')) = Ψ ∘ Prod.mk w from rfl,
          Measure.map_apply (hΨ_meas.comp measurable_prodMk_left) hs]
        rfl
      rw [hfun]
      exact Kernel.measurable_kernel_prodMk_left (hΨ_meas hs)
    rw [hLHS, hcomp_eq, ← Measure.map_map hΨ_meas hpre_meas, Kernel.markovChainKernel_apply,
      markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac z) P n,
      map_compProd _ _ hΨ_meas,
      Measure.bind_map hfin_meas.aemeasurable hmap_meas.aemeasurable]
    refine Measure.bind_congr_right (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [κp]
    rw [Kernel.comap_apply]
    have hωn : (fun i : Fin (n + 1) ↦ ω i.1) (Fin.last n) = ω n := rfl
    have hφω : φ (fun i : Fin (n + 1) ↦ ω i.1) = scaledIter f ξ α y ω n :=
      scaledIter_extendPrefix f ξ α y n ω n le_rfl
    simp only [Ψ, hωn, hφω]
    rfl

/-- The `Z`-marginal of `((jointSgdKernel f P ξ α hξ) ^ n) ∘ₘ μ` evolves according to `P ^ n`. -/
theorem map_snd_comp_jointSgdKernel_pow {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (hξ : Measurable ξ) (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × Z)) :
    (((jointSgdKernel f P ξ α hξ ^ n : Kernel _ _) ∘ₘ μ)).map Prod.snd =
      (P ^ n) ∘ₘ (μ.map Prod.snd) := by
  rw [Measure.map_comp _ _ measurable_snd]
  have hker : ((jointSgdKernel f P ξ α hξ) ^ n).map Prod.snd =
      (P ^ n).comap Prod.snd measurable_snd := by
    ext1 p
    rw [Kernel.map_apply _ measurable_snd, Kernel.comap_apply,
      show p = (p.1, p.2) from rfl, jointSgdKernel_pow_apply,
      Measure.map_map measurable_snd
        ((measurable_scaledIter f hξ α p.1 n).prodMk (measurable_pi_apply n))]
    have hfn : Prod.snd ∘ (fun ω : ℕ → Z ↦ (scaledIter f ξ α p.1 ω n, ω n)) =
        fun ω : ℕ → Z ↦ ω n := rfl
    rw [hfn, ← Kernel.map_apply _ (measurable_pi_apply n), Kernel.markovChainKernel_map_eval]
  rw [hker, Measure.bind_map measurable_snd.aemeasurable (Kernel.aemeasurable _)]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Kernel.comap_apply]

/-- If `μ` has `Z`-marginal `π` and `π` is invariant under `P`, then `((K ^ n) ∘ₘ μ)` also has
`Z`-marginal `π`. -/
theorem map_snd_comp_jointSgdKernel_pow_of_invariant {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {P : Kernel Z Z} [IsMarkovKernel P]
    {π : Measure Z} (hinv : P.Invariant π)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (hξ : Measurable ξ) (n : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} (hμ : μ.map Prod.snd = π) :
    (((jointSgdKernel f P ξ α hξ ^ n : Kernel _ _) ∘ₘ μ)).map Prod.snd = π := by
  rw [map_snd_comp_jointSgdKernel_pow, hμ, hinv.pow_comp]

private lemma one_sub_mul_nonneg {m L α : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hαL : α ≤ L⁻¹) :
    0 ≤ 1 - m * α := by
  have hL_pos : 0 < L := lt_of_lt_of_le hm hmL
  have hmα1 : m * α ≤ 1 := by
    calc m * α ≤ m * L⁻¹ := mul_le_mul_of_nonneg_left hαL hm.le
      _ ≤ L * L⁻¹ := mul_le_mul_of_nonneg_right hmL (inv_nonneg.mpr hL_pos.le)
      _ = 1 := mul_inv_cancel₀ hL_pos.ne'
  linarith

/-- One-step norm bound for `scaledIter` when `0 ≤ α ≤ L⁻¹`. -/
theorem norm_scaledIter_succ_le {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) (k : ℕ) :
    ‖scaledIter f ξ α y₀ ω (k + 1)‖ ≤
      (1 - m * α) * ‖scaledIter f ξ α y₀ ω k‖ + b * Real.sqrt α := by
  rw [scaledIter_succ]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [scaledStepMap_zero hf α, sub_zero] using
      norm_scaledStepMap_sub_le hf hα0 hαL (scaledIter f ξ α y₀ ω k) 0
  · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb (ω k)) (Real.sqrt_nonneg α)

/-- `n`-step norm bound for `scaledIter` when `0 ≤ α ≤ L⁻¹`. -/
theorem norm_scaledIter_le {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) (n : ℕ) :
    ‖scaledIter f ξ α y₀ ω n‖ ≤ (1 - m * α) ^ n * ‖y₀‖ + (n : ℝ) * (b * Real.sqrt α) := by
  have hmα0 : 0 ≤ 1 - m * α := one_sub_mul_nonneg hf.hm hf.hmL hαL
  have hmα1 : 1 - m * α ≤ 1 := by nlinarith [hf.hm, hα0]
  have hb0 : 0 ≤ b := (norm_nonneg (ξ (ω 0))).trans (hb (ω 0))
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 := norm_scaledIter_succ_le hf ξ hb hα0 hαL y₀ ω k
    have h2 := mul_le_mul_of_nonneg_left ih hmα0
    have h3 : (1 - m * α) * ((k : ℝ) * (b * Real.sqrt α)) ≤ (k : ℝ) * (b * Real.sqrt α) :=
      mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hb0 (Real.sqrt_nonneg α)))
        hmα1
    push_cast
    rw [pow_succ']
    linarith

/-- Preservation of `HasFiniteFirstYMoment` under powers of `jointSgdKernel`. -/
theorem hasFiniteFirstYMoment_comp_jointSgdKernel_pow {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) (n : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsFiniteMeasure μ]
    (hμ : HasFiniteFirstYMoment μ) :
    HasFiniteFirstYMoment (((jointSgdKernel f P ξ α hnoise.hξ_meas ^ n : Kernel _ _) ∘ₘ μ)) := by
  have hmα0 : 0 ≤ 1 - m * α := one_sub_mul_nonneg hf.hm hf.hmL hαL
  have hpow1 : (1 - m * α) ^ n ≤ 1 := pow_le_one₀ hmα0 (by nlinarith [hf.hm, hα0])
  have hnorm_pt : ∀ (y : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z),
      ‖scaledIter f ξ α y ω n‖ ≤ ‖y‖ + (n : ℝ) * (b * Real.sqrt α) := fun y ω ↦ by
    have h1 := norm_scaledIter_le hf ξ hnoise.hξ_bdd hα0 hαL y ω n
    have h2 : (1 - m * α) ^ n * ‖y‖ ≤ 1 * ‖y‖ :=
      mul_le_mul_of_nonneg_right hpow1 (norm_nonneg y)
    linarith
  let K : Kernel (EuclideanSpace ℝ (Fin d) × Z) (EuclideanSpace ℝ (Fin d) × Z) :=
    jointSgdKernel f P ξ α hnoise.hξ_meas
  let g : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun q ↦ ‖q.1‖
  have hg_meas : Measurable g := continuous_norm.measurable.comp measurable_fst
  have hω_int : ∀ y z, Integrable (fun ω ↦ ‖scaledIter f ξ α y ω n‖) (P.markovChainKernel z) :=
    fun y z ↦ Integrable.of_bound
      ((continuous_norm.measurable.comp
        (measurable_scaledIter f hnoise.hξ_meas α y n)).aestronglyMeasurable)
      (‖y‖ + (n : ℝ) * (b * Real.sqrt α)) (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hnorm_pt y ω)
  have hg_pt : ∀ p : EuclideanSpace ℝ (Fin d) × Z, Integrable g ((K ^ n) p) := fun p ↦ by
    rw [show p = (p.1, p.2) from rfl, jointSgdKernel_pow_apply]
    have hmap_m : Measurable fun ω : ℕ → Z ↦ (scaledIter f ξ α p.1 ω n, ω n) :=
      (measurable_scaledIter f hnoise.hξ_meas α p.1 n).prodMk (measurable_pi_apply n)
    refine (integrable_map_measure hg_meas.aestronglyMeasurable hmap_m.aemeasurable).2 ?_
    simpa only [Function.comp_def, g] using hω_int p.1 p.2
  rw [hasFiniteFirstYMoment_iff]
  change Integrable g ((K ^ n : Kernel _ _) ∘ₘ μ)
  rw [Measure.integrable_comp_iff hg_meas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hg_pt, ?_⟩
  have hsm : StronglyMeasurable fun p ↦ ∫ q, ‖g q‖ ∂((K ^ n) p) :=
    hg_meas.stronglyMeasurable.norm.integral_kernel
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦
      ‖p.1‖ + (n : ℝ) * (b * Real.sqrt α)) μ :=
    (hasFiniteFirstYMoment_iff μ |>.mp hμ).add (integrable_const _)
  refine hdom.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hint_eq : ∫ q, ‖g q‖ ∂((K ^ n) p) =
      ∫ ω, ‖scaledIter f ξ α p.1 ω n‖ ∂(P.markovChainKernel p.2) := by
    rw [show p = (p.1, p.2) from rfl, jointSgdKernel_pow_apply]
    have hmap_m : Measurable fun ω : ℕ → Z ↦ (scaledIter f ξ α p.1 ω n, ω n) :=
      (measurable_scaledIter f hnoise.hξ_meas α p.1 n).prodMk (measurable_pi_apply n)
    rw [integral_map hmap_m.aemeasurable hg_meas.norm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [g])
  rw [hint_eq]
  calc ∫ ω, ‖scaledIter f ξ α p.1 ω n‖ ∂(P.markovChainKernel p.2)
      ≤ ∫ _ω, (‖p.1‖ + (n : ℝ) * (b * Real.sqrt α)) ∂(P.markovChainKernel p.2) :=
        integral_mono (hω_int p.1 p.2) (integrable_const _) (fun ω ↦ hnorm_pt p.1 ω)
    _ = ‖p.1‖ + (n : ℝ) * (b * Real.sqrt α) := by rw [integral_const, probReal_univ, one_smul]

end PathRepresentation

/-! ### 2. Explicit One-Block Contraction Parameters -/

section ContractionParameters

/-- Explicit block duration `T = max 1 (log 4 / m)` guaranteeing `exp (-m T) ≤ 1 / 4`. -/
def blockContractT (m : ℝ) : ℝ :=
  max 1 (Real.log 4 / m)

/-- Unfolding formula for `blockContractT`. -/
theorem blockContractT_def (m : ℝ) :
    blockContractT m = max 1 (Real.log 4 / m) := by rfl

/-- Positivity of the block duration `blockContractT m`. -/
theorem blockContractT_pos (m : ℝ) : 0 < blockContractT m :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Exponential contraction bound `exp (-m * blockContractT m) ≤ 1 / 4` when `0 < m`. -/
theorem exp_neg_mul_blockContractT_le {m : ℝ} (hm : 0 < m) :
    Real.exp (-m * blockContractT m) ≤ 1 / 4 := by
  have hle : Real.log 4 / m ≤ blockContractT m := le_max_right _ _
  have hmul : Real.log 4 ≤ m * blockContractT m := by
    rw [div_le_iff₀ hm] at hle
    linarith
  have hexp : -m * blockContractT m ≤ Real.log (4 : ℝ)⁻¹ := by
    rw [Real.log_inv]
    linarith
  calc Real.exp (-m * blockContractT m)
      ≤ Real.exp (Real.log (4 : ℝ)⁻¹) := Real.exp_le_exp.mpr hexp
    _ = 1 / 4 := by rw [Real.exp_log (by norm_num)]; norm_num

/-- Block contraction factor `(1 - m α) ^ ⌈T / α⌉ ≤ 1 / 4` for `0 < m`, `0 < α`, and
`0 ≤ 1 - m α`. -/
theorem one_sub_mul_pow_ceil_blockContractT_le {m α : ℝ} (hm : 0 < m) (hα0 : 0 < α)
    (hmα0 : 0 ≤ 1 - m * α) :
    (1 - m * α) ^ Nat.ceil (blockContractT m / α) ≤ 1 / 4 := by
  set n := Nat.ceil (blockContractT m / α)
  have hexp1 : 1 - m * α ≤ Real.exp (-m * α) := by linarith [Real.add_one_le_exp (-m * α)]
  have hpow : (1 - m * α) ^ n ≤ (Real.exp (-m * α)) ^ n :=
    pow_le_pow_left₀ hmα0 hexp1 n
  rw [← Real.exp_nat_mul] at hpow
  have hceil : blockContractT m ≤ (n : ℝ) * α := by
    rw [← div_le_iff₀ hα0]
    exact Nat.le_ceil _
  have harg : (n : ℝ) * (-m * α) ≤ -m * blockContractT m := by
    have hmul : m * blockContractT m ≤ m * ((n : ℝ) * α) :=
      mul_le_mul_of_nonneg_left hceil hm.le
    linarith
  exact hpow.trans ((Real.exp_le_exp.mpr harg).trans (exp_neg_mul_blockContractT_le hm))

/-- Explicit Markov-weight constant `κ = max 1 (4 b C_cpl / (1 - ρ_cpl))`. -/
def blockContractKappa (b C_Z ρ : ℝ) : ℝ :=
  max 1 (4 * b * couplingConst / (1 - couplingRate C_Z ρ))

/-- Unfolding formula for `blockContractKappa`. -/
theorem blockContractKappa_def (b C_Z ρ : ℝ) :
    blockContractKappa b C_Z ρ = max 1 (4 * b * couplingConst / (1 - couplingRate C_Z ρ)) := by
  rfl

/-- Positivity of `blockContractKappa b C_Z ρ`. -/
theorem blockContractKappa_pos (b C_Z ρ : ℝ) : 0 < blockContractKappa b C_Z ρ :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Lower bound `4 * b * couplingConst / (1 - couplingRate C_Z ρ) ≤ blockContractKappa b C_Z ρ`. -/
theorem four_mul_couplingConst_div_le_blockContractKappa (b C_Z ρ : ℝ) :
    4 * b * couplingConst / (1 - couplingRate C_Z ρ) ≤ blockContractKappa b C_Z ρ :=
  le_max_right _ _

/-- Explicit stepsize threshold `α_c` ensuring `α ≤ L⁻¹`, `a_α - ρ_cpl ≥ (1 - ρ_cpl) / 2`, and
`C_cpl ρ_cpl ^ ⌈T / α⌉ ≤ 1 / 4`. -/
def blockContractAlpha (m L C_Z ρ : ℝ) : ℝ :=
  min L⁻¹
    (min ((1 - couplingRate C_Z ρ) / (2 * m))
      (blockContractT m * (-Real.log (couplingRate C_Z ρ)) / Real.log 8))

/-- Unfolding formula for `blockContractAlpha`. -/
theorem blockContractAlpha_def (m L C_Z ρ : ℝ) :
    blockContractAlpha m L C_Z ρ =
      min L⁻¹
        (min ((1 - couplingRate C_Z ρ) / (2 * m))
          (blockContractT m * (-Real.log (couplingRate C_Z ρ)) / Real.log 8)) := by
  rfl

/-- Positivity of `blockContractAlpha m L C_Z ρ` when `0 < m` and `0 < L`. -/
theorem blockContractAlpha_pos {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (C_Z ρ : ℝ) :
    0 < blockContractAlpha m L C_Z ρ := by
  have hρc : couplingRate C_Z ρ ∈ Set.Ioo (0 : ℝ) 1 := couplingRate_mem_Ioo C_Z ρ
  have h1 : 0 < L⁻¹ := inv_pos.mpr hL
  have h2 : 0 < (1 - couplingRate C_Z ρ) / (2 * m) :=
    div_pos (sub_pos.mpr hρc.2) (mul_pos zero_lt_two hm)
  have hlog_neg : Real.log (couplingRate C_Z ρ) < 0 := Real.log_neg hρc.1 hρc.2
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have h3 : 0 < blockContractT m * (-Real.log (couplingRate C_Z ρ)) / Real.log 8 :=
    div_pos (mul_pos (blockContractT_pos m) (neg_pos.mpr hlog_neg)) hlog8
  exact lt_min h1 (lt_min h2 h3)

/-- Upper bound `blockContractAlpha m L C_Z ρ ≤ L⁻¹`. -/
theorem blockContractAlpha_le_inv (m L C_Z ρ : ℝ) :
    blockContractAlpha m L C_Z ρ ≤ L⁻¹ :=
  min_le_left _ _

/-- Spectral gap `(1 - ρ_cpl) / 2 ≤ (1 - m α) - ρ_cpl` for `α ≤ blockContractAlpha m L C_Z ρ`. -/
theorem one_sub_couplingRate_le_two_mul_sub {m L C_Z ρ α : ℝ} (hm : 0 < m)
    (hαc : α ≤ blockContractAlpha m L C_Z ρ) :
    (1 - couplingRate C_Z ρ) / 2 ≤ (1 - m * α) - couplingRate C_Z ρ := by
  have hle : α ≤ (1 - couplingRate C_Z ρ) / (2 * m) :=
    hαc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmα : 2 * m * α ≤ 1 - couplingRate C_Z ρ := by
    rw [le_div_iff₀ (mul_pos zero_lt_two hm)] at hle
    linarith
  linarith

/-- Terminal Markov coupling bound `C_cpl * ρ_cpl ^ ⌈T / α⌉ ≤ 1 / 4` for
`0 < α ≤ blockContractAlpha m L C_Z ρ`. -/
theorem couplingConst_mul_pow_ceil_le {m L C_Z ρ α : ℝ} (hα0 : 0 < α)
    (hαc : α ≤ blockContractAlpha m L C_Z ρ) :
    couplingConst * couplingRate C_Z ρ ^ Nat.ceil (blockContractT m / α) ≤ 1 / 4 := by
  set T := blockContractT m
  set ρc := couplingRate C_Z ρ
  have hρc : ρc ∈ Set.Ioo (0 : ℝ) 1 := couplingRate_mem_Ioo C_Z ρ
  have hlogρ : Real.log ρc < 0 := Real.log_neg hρc.1 hρc.2
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hα_bd : α ≤ T * (-Real.log ρc) / Real.log 8 :=
    hαc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmul : α * Real.log 8 ≤ T * (-Real.log ρc) := (le_div_iff₀ hlog8).mp hα_bd
  have hdiv : Real.log 8 ≤ T / α * (-Real.log ρc) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα0]
    linarith
  have hceil : T / α ≤ (Nat.ceil (T / α) : ℝ) := Nat.le_ceil _
  have hexp_arg : (Nat.ceil (T / α) : ℝ) * Real.log ρc ≤ Real.log (8 : ℝ)⁻¹ := by
    have h1 : (Nat.ceil (T / α) : ℝ) * Real.log ρc ≤ T / α * Real.log ρc :=
      mul_le_mul_of_nonpos_right hceil hlogρ.le
    rw [Real.log_inv]
    linarith
  have hpow_le : ρc ^ Nat.ceil (T / α) ≤ (8 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρc.1, mul_comm]
    calc Real.exp ((Nat.ceil (T / α) : ℝ) * Real.log ρc)
        ≤ Real.exp (Real.log (8 : ℝ)⁻¹) := Real.exp_le_exp.mpr hexp_arg
      _ = (8 : ℝ)⁻¹ := Real.exp_log (by norm_num)
  rw [couplingConst_def]
  linarith

end ContractionParameters

/-! ### 3. Pathwise Discrepancy, Pointwise Kernel Contraction, and Block Contraction -/

section BlockContraction

/-- Pathwise one-step contraction-perturbation inequality under coupled noise paths `ω = (ω₁, ω₂)`.
-/
theorem norm_scaledIter_succ_sub_le {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (y y' : EuclideanSpace ℝ (Fin d)) (ω : (ℕ → Z) × (ℕ → Z)) (k : ℕ) :
    ‖scaledIter f ξ α y ω.1 (k + 1) - scaledIter f ξ α y' ω.2 (k + 1)‖ ≤
      (1 - m * α) * ‖scaledIter f ξ α y ω.1 k - scaledIter f ξ α y' ω.2 k‖ +
        2 * b * Real.sqrt α *
          (by classical exact if (k : ℕ∞) < coalescenceTime ω then 1 else 0) := by
  classical
  rw [scaledIter_succ, scaledIter_succ]
  have hsplit :
      (scaledStepMap f α (scaledIter f ξ α y ω.1 k) + Real.sqrt α • ξ (ω.1 k)) -
        (scaledStepMap f α (scaledIter f ξ α y' ω.2 k) + Real.sqrt α • ξ (ω.2 k)) =
      (scaledStepMap f α (scaledIter f ξ α y ω.1 k) -
        scaledStepMap f α (scaledIter f ξ α y' ω.2 k)) +
        Real.sqrt α • (ξ (ω.1 k) - ξ (ω.2 k)) := by
    module
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_scaledStepMap_sub_le hf hα0 hαL _ _
  · by_cases hlt : (k : ℕ∞) < coalescenceTime ω
    · simp only [hlt, ↓reduceIte, mul_one, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
      have hdiff : ‖ξ (ω.1 k) - ξ (ω.2 k)‖ ≤ 2 * b := by
        calc ‖ξ (ω.1 k) - ξ (ω.2 k)‖ ≤ ‖ξ (ω.1 k)‖ + ‖ξ (ω.2 k)‖ := norm_sub_le _ _
          _ ≤ b + b := add_le_add (hb _) (hb _)
          _ = 2 * b := by ring
      calc Real.sqrt α * ‖ξ (ω.1 k) - ξ (ω.2 k)‖
          ≤ Real.sqrt α * (2 * b) := mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg α)
        _ = 2 * b * Real.sqrt α := by ring
    · simp only [hlt, ↓reduceIte, mul_zero]
      have hnot : ¬ ∃ j ≥ k, ω.1 j ≠ ω.2 j := (lt_coalescenceTime_iff ω k).not.mp hlt
      push Not at hnot
      have heq : ω.1 k = ω.2 k := hnot k le_rfl
      simp [heq]

private lemma norm_scaledIter_sub_le_sum {d : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : ∀ z, ‖ξ z‖ ≤ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (y y' : EuclideanSpace ℝ (Fin d)) (ω : (ℕ → Z) × (ℕ → Z)) (n : ℕ) :
    ‖scaledIter f ξ α y ω.1 n - scaledIter f ξ α y' ω.2 n‖ ≤
      (1 - m * α) ^ n * ‖y - y'‖ +
        (2 * b * Real.sqrt α) * ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - 1 - k) *
          (by classical exact if (k : ℕ∞) < coalescenceTime ω then (1 : ℝ) else 0) := by
  classical
  have hmα0 : 0 ≤ 1 - m * α := one_sub_mul_nonneg hf.hm hf.hmL hαL
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := norm_scaledIter_succ_sub_le hf ξ hb hα0 hαL y y' ω n
    have h2 := mul_le_mul_of_nonneg_left ih hmα0
    have hsum :
        (1 - m * α) * ((2 * b * Real.sqrt α) * ∑ k ∈ Finset.range n,
          (1 - m * α) ^ (n - 1 - k) * (if (k : ℕ∞) < coalescenceTime ω then (1 : ℝ) else 0)) +
          2 * b * Real.sqrt α * (if (n : ℕ∞) < coalescenceTime ω then (1 : ℝ) else 0) =
        (2 * b * Real.sqrt α) * ∑ k ∈ Finset.range (n + 1),
          (1 - m * α) ^ ((n + 1) - 1 - k) *
            (if (k : ℕ∞) < coalescenceTime ω then (1 : ℝ) else 0) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
        mul_left_comm, Finset.mul_sum]
      have hcongr : ∑ k ∈ Finset.range n, (1 - m * α) * ((1 - m * α) ^ (n - 1 - k) *
            (if (k : ℕ∞) < coalescenceTime ω then (1 : ℝ) else 0)) =
          ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - k) *
            (if (k : ℕ∞) < coalescenceTime ω then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hexp : n - 1 - k + 1 = n - k := by omega
        rw [← mul_assoc, ← pow_succ', hexp]
      rw [hcongr]
      ring
    rw [pow_succ']
    linarith

private lemma sub_mul_geomConv_sum_eq (a ρ : ℝ) (n : ℕ) :
    (a - ρ) * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * ρ ^ k = a ^ n - ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hcongr : ∑ k ∈ Finset.range n, a ^ (n - k) * ρ ^ k =
        a * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * ρ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hexp : n - 1 - k + 1 = n - k := by omega
      rw [← mul_assoc, ← pow_succ', hexp]
    rw [hcongr]
    calc (a - ρ) * (a * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * ρ ^ k + ρ ^ n)
        = a * ((a - ρ) * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * ρ ^ k) +
            (a - ρ) * ρ ^ n := by ring
      _ = a * (a ^ n - ρ ^ n) + (a - ρ) * ρ ^ n := by rw [ih]
      _ = a ^ (n + 1) - ρ ^ (n + 1) := by ring

private lemma geomConv_sum_le {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgap : (1 - ρ) / 2 ≤ a - ρ) (n : ℕ) :
    ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * ρ ^ k ≤ 2 * a ^ n / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have haρ : 0 < a - ρ := lt_of_lt_of_le (half_pos h1ρ) hgap
  have heq : ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * ρ ^ k = (a ^ n - ρ ^ n) / (a - ρ) := by
    rw [eq_div_iff haρ.ne', mul_comm]
    exact sub_mul_geomConv_sum_eq a ρ n
  rw [heq]
  have hnum : a ^ n - ρ ^ n ≤ a ^ n := sub_le_self _ (pow_nonneg hρ n)
  have hdiv2 : a ^ n / ((1 - ρ) / 2) = 2 * a ^ n / (1 - ρ) := by
    field_simp [h1ρ.ne']
  calc (a ^ n - ρ ^ n) / (a - ρ)
      ≤ a ^ n / (a - ρ) := div_le_div_of_nonneg_right hnum haρ.le
    _ ≤ a ^ n / ((1 - ρ) / 2) :=
        div_le_div_of_nonneg_left (pow_nonneg ha n) (half_pos h1ρ) hgap
    _ = 2 * a ^ n / (1 - ρ) := hdiv2

private lemma hasFiniteFirstYMoment_kernel_pow_point {d : ℕ} {Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) (n : ℕ) (p : EuclideanSpace ℝ (Fin d) × Z) :
    HasFiniteFirstYMoment (((jointSgdKernel f P ξ α hnoise.hξ_meas ^ n : Kernel _ _) p)) := by
  rw [← Measure.dirac_bind (Kernel.measurable _)]
  refine hasFiniteFirstYMoment_comp_jointSgdKernel_pow hf hnoise hα0 hαL n ?_
  rw [hasFiniteFirstYMoment_iff]
  exact integrable_dirac (by simp)

private lemma integrable_of_jointCost_lip_local {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {α κ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsProbabilityMeasure μ]
    (hμ : HasFiniteFirstYMoment μ) {h : EuclideanSpace ℝ (Fin d) × Z → ℝ}
    (hh_meas : Measurable h) (hh_lip : ∀ p p', |h p - h p'| ≤ jointCost α κ p p') :
    Integrable h μ := by
  obtain ⟨p₀⟩ := μ.nonempty_of_neZero
  rw [hasFiniteFirstYMoment_iff] at hμ
  let C : ℝ := ‖p₀.1‖ + max (κ * Real.sqrt α) 0 + |h p₀|
  refine (hμ.add (integrable_const C)).mono' hh_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hcost : jointCost α κ p p₀ ≤ ‖p.1‖ + (‖p₀.1‖ + max (κ * Real.sqrt α) 0) := by
    rw [jointCost_def]
    have hite : κ * Real.sqrt α * (by classical exact if p.2 = p₀.2 then (0 : ℝ) else 1) ≤
        max (κ * Real.sqrt α) 0 := by split_ifs <;> simp
    linarith [norm_sub_le p.1 p₀.1]
  simpa only [Real.norm_eq_abs, Pi.add_apply] using
    show |h p| ≤ ‖p.1‖ + C by
      linarith [hh_lip p p₀, hcost, abs_sub_abs_le_abs_sub (h p) (h p₀)]

/-- Pointwise one-block contraction of `(jointSgdKernel ^ n)` in `wJoint`. -/
theorem wJoint_jointSgdKernel_pow_point_le {d : ℕ} {Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 < α) (hαc : α ≤ blockContractAlpha m L C_Z ρ)
    (p p' : EuclideanSpace ℝ (Fin d) × Z) :
    wJoint α (blockContractKappa b C_Z ρ)
        (((jointSgdKernel f P ξ α hnoise.hξ_meas) ^ Nat.ceil (blockContractT m / α)) p)
        (((jointSgdKernel f P ξ α hnoise.hξ_meas) ^ Nat.ceil (blockContractT m / α)) p') ≤
      (1 / 2) * jointCost α (blockContractKappa b C_Z ρ) p p' := by
  classical
  rcases p with ⟨y, z⟩
  rcases p' with ⟨y', z'⟩
  set T := blockContractT m
  set κ := blockContractKappa b C_Z ρ
  set n := Nat.ceil (T / α)
  set K : Kernel (EuclideanSpace ℝ (Fin d) × Z) (EuclideanSpace ℝ (Fin d) × Z) :=
    jointSgdKernel f P ξ α hnoise.hξ_meas
  have hαL : α ≤ L⁻¹ := hαc.trans (blockContractAlpha_le_inv m L C_Z ρ)
  have hκ_pos : 0 < κ := blockContractKappa_pos b C_Z ρ
  have hb0 : 0 ≤ b := b_nonneg hnoise
  have hmα0 : 0 ≤ 1 - m * α := one_sub_mul_nonneg hf.hm hf.hmL hαL
  obtain ⟨κ_cpl, hκ_markov, hκ_cpl, _, hκ_tail⟩ := exists_coalescentCoupling hnoise
  let μcpl : Measure ((ℕ → Z) × (ℕ → Z)) := κ_cpl (z, z')
  have hμcpl_prob : IsProbabilityMeasure μcpl := IsMarkovKernel.isProbabilityMeasure (z, z')
  let U : (ℕ → Z) × (ℕ → Z) → EuclideanSpace ℝ (Fin d) × Z :=
    fun ω ↦ (scaledIter f ξ α y ω.1 n, ω.1 n)
  let V : (ℕ → Z) × (ℕ → Z) → EuclideanSpace ℝ (Fin d) × Z :=
    fun ω ↦ (scaledIter f ξ α y' ω.2 n, ω.2 n)
  have hU_meas : Measurable U :=
    ((measurable_scaledIter f hnoise.hξ_meas α y n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_fst)
  have hV_meas : Measurable V :=
    ((measurable_scaledIter f hnoise.hξ_meas α y' n).comp measurable_snd).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
  have hlaw_U : μcpl.map U = (K ^ n) (y, z) := by
    have hUcomp : U = (fun ω₁ : ℕ → Z ↦ (scaledIter f ξ α y ω₁ n, ω₁ n)) ∘ Prod.fst := rfl
    rw [hUcomp, ← Measure.map_map
        ((measurable_scaledIter f hnoise.hξ_meas α y n).prodMk (measurable_pi_apply n))
        measurable_fst,
      ← Measure.fst, (hκ_cpl (z, z')).fst_eq, jointSgdKernel_pow_apply]
  have hlaw_V : μcpl.map V = (K ^ n) (y', z') := by
    have hVcomp : V = (fun ω₂ : ℕ → Z ↦ (scaledIter f ξ α y' ω₂ n, ω₂ n)) ∘ Prod.snd := rfl
    rw [hVcomp, ← Measure.map_map
        ((measurable_scaledIter f hnoise.hξ_meas α y' n).prodMk (measurable_pi_apply n))
        measurable_snd,
      ← Measure.snd, (hκ_cpl (z, z')).snd_eq, jointSgdKernel_pow_apply]
  have hU_mom : HasFiniteFirstYMoment (μcpl.map U) := by
    rw [hlaw_U]; exact hasFiniteFirstYMoment_kernel_pow_point hf hnoise hα0.le hαL n (y, z)
  have hV_mom : HasFiniteFirstYMoment (μcpl.map V) := by
    rw [hlaw_V]; exact hasFiniteFirstYMoment_kernel_pow_point hf hnoise hα0.le hαL n (y', z')
  let Δfun : (ℕ → Z) × (ℕ → Z) → ℝ :=
    fun ω ↦ ‖scaledIter f ξ α y ω.1 n - scaledIter f ξ α y' ω.2 n‖
  let Zset : Set ((ℕ → Z) × (ℕ → Z)) := {ω | ω.1 n ≠ ω.2 n}
  have hZset_meas : MeasurableSet Zset :=
    (measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
      ((measurable_pi_apply n).comp measurable_snd)).compl
  let Zind : (ℕ → Z) × (ℕ → Z) → ℝ :=
    fun ω ↦ κ * Real.sqrt α * (if ω.1 n = ω.2 n then 0 else 1)
  have hZind_eq : Zind = fun ω ↦ (κ * Real.sqrt α) * Zset.indicator 1 ω := by
    funext ω; by_cases hω : ω.1 n = ω.2 n <;> simp [Zind, Zset, hω]
  have hΔ_meas : Measurable Δfun :=
    continuous_norm.measurable.comp
      (((measurable_scaledIter f hnoise.hξ_meas α y n).comp measurable_fst).sub
        ((measurable_scaledIter f hnoise.hξ_meas α y' n).comp measurable_snd))
  have hΔ_bdd : ∀ ω, ‖Δfun ω‖ ≤ ‖y‖ + ‖y'‖ + 2 * (n : ℝ) * (b * Real.sqrt α) := fun ω ↦ by
    have h1 := norm_scaledIter_le hf ξ hnoise.hξ_bdd hα0.le hαL y ω.1 n
    have h2 := norm_scaledIter_le hf ξ hnoise.hξ_bdd hα0.le hαL y' ω.2 n
    have hpow1 : (1 - m * α) ^ n ≤ 1 := pow_le_one₀ hmα0 (by nlinarith [hf.hm, hα0])
    have hy1 : (1 - m * α) ^ n * ‖y‖ ≤ ‖y‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow1 (norm_nonneg y)
    have hy2 : (1 - m * α) ^ n * ‖y'‖ ≤ ‖y'‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow1 (norm_nonneg y')
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc Δfun ω ≤ ‖scaledIter f ξ α y ω.1 n‖ + ‖scaledIter f ξ α y' ω.2 n‖ := norm_sub_le _ _
      _ ≤ ‖y‖ + ‖y'‖ + 2 * (n : ℝ) * (b * Real.sqrt α) := by linarith
  have hΔ_int : Integrable Δfun μcpl :=
    Integrable.of_bound hΔ_meas.aestronglyMeasurable _ (Filter.Eventually.of_forall hΔ_bdd)
  have hZind_int : Integrable Zind μcpl := by
    rw [hZind_eq]
    exact ((integrable_const (1 : ℝ)).indicator hZset_meas).const_mul (κ * Real.sqrt α)
  have hcost_eq : (fun ω ↦ jointCost α κ (U ω) (V ω)) = fun ω ↦ Δfun ω + Zind ω := by
    funext ω; simp [jointCost_def, U, V, Δfun, Zind]
  have hcost_int : Integrable (fun ω ↦ jointCost α κ (U ω) (V ω)) μcpl := by
    rw [hcost_eq]; exact hΔ_int.add hZind_int
  have hw_le := wJoint_le_integral_jointCost hκ_pos.le hU_meas.aemeasurable hV_meas.aemeasurable
    hU_mom hV_mom hcost_int
  rw [hlaw_U, hlaw_V, hcost_eq, integral_add hΔ_int hZind_int] at hw_le
  -- Bound the iterate discrepancy integral (`\eqref{eq:Delta-block}`)
  let indK : ℕ → (ℕ → Z) × (ℕ → Z) → ℝ :=
    fun k ↦ {ω : (ℕ → Z) × (ℕ → Z) | (k : ℕ∞) < coalescenceTime ω}.indicator 1
  have hindK_meas : ∀ k : ℕ,
      MeasurableSet {ω : (ℕ → Z) × (ℕ → Z) | (k : ℕ∞) < coalescenceTime ω} := fun k ↦ by
    change MeasurableSet (coalescenceTime ⁻¹' Set.Ioi (k : ℕ∞))
    exact measurable_coalescenceTime MeasurableSet.of_discrete
  have hindK_int : ∀ k : ℕ, Integrable (indK k) μcpl :=
    fun k ↦ (integrable_const (1 : ℝ)).indicator (hindK_meas k)
  have hsum_int : Integrable (fun ω ↦ (1 - m * α) ^ n * ‖y - y'‖ +
      (2 * b * Real.sqrt α) * ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - 1 - k) * indK k ω)
      μcpl :=
    (integrable_const _).add
      ((integrable_finsetSum _ fun k _ ↦ (hindK_int k).const_mul _).const_mul _)
  have hΔ_pt_le : ∀ ω, Δfun ω ≤ (1 - m * α) ^ n * ‖y - y'‖ +
      (2 * b * Real.sqrt α) * ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - 1 - k) * indK k ω := by
    intro ω
    refine (norm_scaledIter_sub_le_sum hf ξ hnoise.hξ_bdd hα0.le hαL y y' ω n).trans_eq ?_
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    by_cases hlt : (k : ℕ∞) < coalescenceTime ω <;> simp [indK, hlt]
  have hΔ_int_le : ∫ ω, Δfun ω ∂μcpl ≤ (1 - m * α) ^ n * ‖y - y'‖ +
      (2 * b * Real.sqrt α) * (couplingConst * (if z = z' then 0 else 1) *
        ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - 1 - k) * couplingRate C_Z ρ ^ k) := by
    refine (integral_mono hΔ_int hsum_int hΔ_pt_le).trans ?_
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun k _ ↦
        (hindK_int k).const_mul _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ (hindK_int k).const_mul _]
    have hsum_bd : ∑ k ∈ Finset.range n, ∫ ω, (1 - m * α) ^ (n - 1 - k) * indK k ω ∂μcpl ≤
        couplingConst * (if z = z' then 0 else 1) *
          ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - 1 - k) * couplingRate C_Z ρ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [integral_const_mul, show ∫ ω, indK k ω ∂μcpl =
          μcpl.real {ω | (k : ℕ∞) < coalescenceTime ω} from
        integral_indicator_one (hindK_meas k)]
      have hmul_le := mul_le_mul_of_nonneg_left (hκ_tail (z, z') k) (pow_nonneg hmα0 (n - 1 - k))
      refine hmul_le.trans_eq ?_
      ring
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_bd
      (mul_nonneg (mul_nonneg zero_le_two hb0) (Real.sqrt_nonneg α)))
  have hconv : ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - 1 - k) * couplingRate C_Z ρ ^ k ≤
      2 * (1 - m * α) ^ n / (1 - couplingRate C_Z ρ) :=
    geomConv_sum_le hmα0 (couplingRate_mem_Ioo C_Z ρ).1.le (couplingRate_mem_Ioo C_Z ρ).2
      (one_sub_couplingRate_le_two_mul_sub hf.hm hαc) n
  have ha_pow : (1 - m * α) ^ n ≤ 1 / 4 :=
    one_sub_mul_pow_ceil_blockContractT_le hf.hm hα0 hmα0
  have h1ρc : 0 < 1 - couplingRate C_Z ρ := sub_pos.mpr (couplingRate_mem_Ioo C_Z ρ).2
  have hΔ_final : ∫ ω, Δfun ω ∂μcpl ≤
      (1 / 4) * ‖y - y'‖ + (1 / 4) * (κ * Real.sqrt α * (if z = z' then 0 else 1)) := by
    have hcoeff_nn : 0 ≤ 2 * b * Real.sqrt α * (couplingConst * (if z = z' then 0 else 1)) := by
      rw [couplingConst_def]
      split_ifs <;> positivity
    have h2 : (2 * b * Real.sqrt α) * (couplingConst * (if z = z' then 0 else 1) *
          ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - 1 - k) * couplingRate C_Z ρ ^ k) ≤
        (1 / 4) * (κ * Real.sqrt α * (if z = z' then 0 else 1)) := by
      calc (2 * b * Real.sqrt α) * (couplingConst * (if z = z' then 0 else 1) *
            ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - 1 - k) * couplingRate C_Z ρ ^ k)
          = (2 * b * Real.sqrt α * (couplingConst * (if z = z' then 0 else 1))) *
              ∑ k ∈ Finset.range n, (1 - m * α) ^ (n - 1 - k) * couplingRate C_Z ρ ^ k := by ring
        _ ≤ (2 * b * Real.sqrt α * (couplingConst * (if z = z' then 0 else 1))) *
              (2 * (1 - m * α) ^ n / (1 - couplingRate C_Z ρ)) :=
            mul_le_mul_of_nonneg_left hconv hcoeff_nn
        _ = ((4 * b * couplingConst / (1 - couplingRate C_Z ρ)) * (1 - m * α) ^ n) *
              (Real.sqrt α * (if z = z' then 0 else 1)) := by ring
        _ ≤ (κ * (1 / 4)) * (Real.sqrt α * (if z = z' then 0 else 1)) := by
            have h4 := four_mul_couplingConst_div_le_blockContractKappa b C_Z ρ
            have hprod := mul_le_mul h4 ha_pow (pow_nonneg hmα0 n) hκ_pos.le
            exact mul_le_mul_of_nonneg_right hprod (by split_ifs <;> positivity)
        _ = (1 / 4) * (κ * Real.sqrt α * (if z = z' then 0 else 1)) := by ring
    exact hΔ_int_le.trans (add_le_add (mul_le_mul_of_nonneg_right ha_pow (norm_nonneg _)) h2)
  -- Bound the terminal Markov discrepancy integral (`\eqref{eq:Z-block}`)
  have hZind_final : ∫ ω, Zind ω ∂μcpl ≤
      (1 / 4) * (κ * Real.sqrt α * (if z = z' then 0 else 1)) := by
    rw [hZind_eq, integral_const_mul, integral_indicator_one hZset_meas]
    have hsub : Zset ⊆ {ω : (ℕ → Z) × (ℕ → Z) | (n : ℕ∞) < coalescenceTime ω} :=
      fun ω hω ↦ (lt_coalescenceTime_iff ω n).2 ⟨n, le_rfl, hω⟩
    have htail_bd : μcpl.real Zset ≤ (1 / 4) * (if z = z' then 0 else 1) := by
      refine ((measureReal_mono hsub (measure_ne_top _ _)).trans (hκ_tail (z, z') n)).trans ?_
      exact mul_le_mul_of_nonneg_right (couplingConst_mul_pow_ceil_le hα0 hαc)
        (by split_ifs <;> norm_num)
    calc κ * Real.sqrt α * μcpl.real Zset
        ≤ κ * Real.sqrt α * ((1 / 4) * (if z = z' then 0 else 1)) :=
          mul_le_mul_of_nonneg_left htail_bd (mul_nonneg hκ_pos.le (Real.sqrt_nonneg α))
      _ = (1 / 4) * (κ * Real.sqrt α * (if z = z' then 0 else 1)) := by ring
  calc wJoint α κ ((K ^ n) (y, z)) ((K ^ n) (y', z'))
      ≤ ∫ ω, Δfun ω ∂μcpl + ∫ ω, Zind ω ∂μcpl := hw_le
    _ ≤ ((1 / 4) * ‖y - y'‖ + (1 / 4) * (κ * Real.sqrt α * (if z = z' then 0 else 1))) +
          (1 / 4) * (κ * Real.sqrt α * (if z = z' then 0 else 1)) :=
        add_le_add hΔ_final hZind_final
    _ ≤ (1 / 2) * (‖y - y'‖ + κ * Real.sqrt α * (if z = z' then 0 else 1)) := by
        linarith [norm_nonneg (y - y')]
    _ = (1 / 2) * jointCost α κ (y, z) (y', z') := by rw [jointCost_def]

/-- Explicit-constant one-block `wJoint` contraction with `T = blockContractT m`,
`κ = blockContractKappa b C_Z ρ`, `q = 1 / 2`, and `α_c = blockContractAlpha m L C_Z ρ`. -/
theorem wJoint_comp_jointSgdKernel_pow_le {d : ℕ} {Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 < α) (hαc : α ≤ blockContractAlpha m L C_Z ρ)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : HasFiniteFirstYMoment μ₁) (hμ₂ : HasFiniteFirstYMoment μ₂) :
    wJoint α (blockContractKappa b C_Z ρ)
        (((jointSgdKernel f P ξ α hnoise.hξ_meas ^ Nat.ceil (blockContractT m / α) :
          Kernel _ _) ∘ₘ μ₁))
        (((jointSgdKernel f P ξ α hnoise.hξ_meas ^ Nat.ceil (blockContractT m / α) :
          Kernel _ _) ∘ₘ μ₂)) ≤
      (1 / 2) * wJoint α (blockContractKappa b C_Z ρ) μ₁ μ₂ := by
  set κ := blockContractKappa b C_Z ρ
  set n := Nat.ceil (blockContractT m / α)
  set K : Kernel (EuclideanSpace ℝ (Fin d) × Z) (EuclideanSpace ℝ (Fin d) × Z) :=
    jointSgdKernel f P ξ α hnoise.hξ_meas
  have hαL : α ≤ L⁻¹ := hαc.trans (blockContractAlpha_le_inv m L C_Z ρ)
  have hmom₁ : HasFiniteFirstYMoment ((K ^ n : Kernel _ _) ∘ₘ μ₁) :=
    hasFiniteFirstYMoment_comp_jointSgdKernel_pow hf hnoise hα0.le hαL n hμ₁
  have hmom₂ : HasFiniteFirstYMoment ((K ^ n : Kernel _ _) ∘ₘ μ₂) :=
    hasFiniteFirstYMoment_comp_jointSgdKernel_pow hf hnoise hα0.le hαL n hμ₂
  rw [wJoint_def]
  refine Real.sSup_le ?_ (mul_nonneg (by norm_num) (wJoint_nonneg α κ μ₁ μ₂))
  rintro r ⟨h, hh_meas, hh_lip, rfl⟩
  let Ph : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun p ↦ ∫ q, h q ∂((K ^ n) p)
  have hPh_meas : Measurable Ph := hh_meas.stronglyMeasurable.integral_kernel.measurable
  have hPh_lip : ∀ p p', |Ph p - Ph p'| ≤ (1 / 2) * jointCost α κ p p' := fun p p' ↦ by
    have hpt₁ := hasFiniteFirstYMoment_kernel_pow_point hf hnoise hα0.le hαL n p
    have hpt₂ := hasFiniteFirstYMoment_kernel_pow_point hf hnoise hα0.le hαL n p'
    exact (abs_integral_sub_le_wJoint hpt₁ hpt₂ hh_meas hh_lip).trans
      (wJoint_jointSgdKernel_pow_point_le hf hnoise hα0 hαc p p')
  let g : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun p ↦ 2 * Ph p
  have hg_meas : Measurable g := measurable_const.mul hPh_meas
  have hg_lip : ∀ p p', |g p - g p'| ≤ jointCost α κ p p' := fun p p' ↦ by
    dsimp only [g]
    rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
    linarith [mul_le_mul_of_nonneg_left (hPh_lip p p') zero_le_two]
  have hint_h₁ : Integrable h ((K ^ n : Kernel _ _) ∘ₘ μ₁) :=
    integrable_of_jointCost_lip_local hmom₁ hh_meas hh_lip
  have hint_h₂ : Integrable h ((K ^ n : Kernel _ _) ∘ₘ μ₂) :=
    integrable_of_jointCost_lip_local hmom₂ hh_meas hh_lip
  have hcomp_eq (μ : Measure (EuclideanSpace ℝ (Fin d) × Z))
      (hint : Integrable h ((K ^ n : Kernel _ _) ∘ₘ μ)) :
      ∫ q, h q ∂((K ^ n : Kernel _ _) ∘ₘ μ) = ∫ p, Ph p ∂μ := by
    rw [Measure.comp_eq_comp_const_apply] at hint ⊢
    exact ProbabilityTheory.Kernel.integral_comp hint
  rw [hcomp_eq μ₁ hint_h₁, hcomp_eq μ₂ hint_h₂]
  have hbound := abs_integral_sub_le_wJoint hμ₁ hμ₂ hg_meas hg_lip
  have hg_int_eq (μ : Measure (EuclideanSpace ℝ (Fin d) × Z)) :
      ∫ p, g p ∂μ = 2 * ∫ p, Ph p ∂μ := by
    dsimp only [g]
    exact integral_const_mul 2 Ph
  rw [hg_int_eq μ₁, hg_int_eq μ₂, ← mul_sub, abs_mul, abs_of_pos zero_lt_two] at hbound
  linarith

/-- One-block contraction of the joint scaled SGD Markov kernel in `wJoint`. -/
theorem prop_block_contract {d : ℕ} {Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    ∃ T > 0, ∃ κ > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ α_c > 0,
      ∀ α ∈ Set.Ioc (0 : ℝ) α_c,
        ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z)),
          IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
          HasFiniteFirstYMoment μ₁ → HasFiniteFirstYMoment μ₂ →
          wJoint α κ
              (((jointSgdKernel f P ξ α hnoise.hξ_meas ^ Nat.ceil (T / α) : Kernel _ _) ∘ₘ μ₁))
              (((jointSgdKernel f P ξ α hnoise.hξ_meas ^ Nat.ceil (T / α) : Kernel _ _) ∘ₘ μ₂)) ≤
            q * wJoint α κ μ₁ μ₂ := by
  have hL_pos : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  refine ⟨blockContractT m, blockContractT_pos m, blockContractKappa b C_Z ρ,
    blockContractKappa_pos b C_Z ρ, 1 / 2, ⟨by norm_num, by norm_num⟩,
    blockContractAlpha m L C_Z ρ, blockContractAlpha_pos hf.hm hL_pos C_Z ρ, ?_⟩
  rintro α ⟨hα0, hαc⟩ μ₁ μ₂ hprob₁ hprob₂ hμ₁ hμ₂
  let : IsProbabilityMeasure μ₁ := hprob₁
  let : IsProbabilityMeasure μ₂ := hprob₂
  exact wJoint_comp_jointSgdKernel_pow_le hf hnoise hα0 hαc hμ₁ hμ₂

end BlockContraction

end Papers.arxiv_2609_39144
