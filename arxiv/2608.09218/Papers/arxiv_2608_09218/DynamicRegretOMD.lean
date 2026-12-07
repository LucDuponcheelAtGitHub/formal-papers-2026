module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Lillo, Giulia Livieri, Gianluca
   Palmari, "Online Learning of Scale Parameters in Score-Driven Filters", arXiv:2608.09218
   (v4), https://arxiv.org/abs/2608.09218. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2608_09218.ConditionalGain
public import Papers.arxiv_2608_09218.LinkSpecializations
public import Papers.arxiv_2608_09218.MirrorGeometry
public import Papers.arxiv_2608_09218.OracleAndBregmanGeometry
public import Papers.arxiv_2608_09218.ScorePullback
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Dynamic Regret of Projected Online Mirror Descent

Formalization of Section 5.3 and Appendix A.4 of Fabrizio Lillo, Giulia Livieri, and Gianluca
Palmari, *"Online Learning of Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `dualEvalPairing`, `restrictedSubdiff`, `realizedGainGrad_mem_restrictedSubdiff`.
- `bregmanPathVariation`, `sum_bregmanPathInc_div_le`, `sum_inv_sqrt_le`.
- `mirror_one_step_ineq`, `mirror_regret_one_step`, `bregman_telescope_le`.
- `dynamic_regret_omd`, `dynamic_regret_omd_bregmanProx`, `dynamic_regret_omd_grad_bound`,
  `dynamic_regret_omd_sqrt`, `dynamic_regret_omd_const`, `dynamic_regret_omd_sqrt_const`,
  `dynamic_regret_omd_logistic_clipBox`.
- `expected_dynamic_regret_condExp_omd`, `expected_dynamic_regret_omd`,
  `expected_dynamic_regret_omd_reachableOracle`, `expected_dynamic_regret_omd_const`.

## Source correspondence

- Section 5.3 (`thm:dynamic_regret_biom`, `eq:dynamic_regret_bound_biom`,
  `eq:dynamic_regret_sqrt_stepsize`, `cor::corollary`) and Appendix A.4 (`app::Appendix`,
  `app::proof_expected_regret`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

noncomputable section

/-! ### 1. Restricted convex subdifferential via `TauCeti.subdifferential` -/

section RestrictedSubdiff

/-- Canonical real bilinear evaluation pairing `⟨x, f⟩ = f x`. -/
def dualEvalPairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗ[ℝ] StrongDual ℝ E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (E' := E)).toLinearMap₁₂

theorem dualEvalPairing_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    dualEvalPairing E = (ContinuousLinearMap.apply ℝ ℝ (E' := E)).toLinearMap₁₂ := rfl

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp] theorem dualEvalPairing_apply (x : E) (f : StrongDual ℝ E) :
    dualEvalPairing E x f = f x := rfl

/-- Restricted convex subdifferential $\partial f(\alpha)$ on $\mathcal{K} \subseteq E$,
via `TauCeti.subdifferential` of $f$ extended by $+\infty$ outside $\mathcal{K}$. -/
def restrictedSubdiff (𝒦 : Set E) (f : E → ℝ) (α : E) : Set (StrongDual ℝ E) :=
  TauCeti.subdifferential (dualEvalPairing E)
    (fun x ↦ @ite EReal (x ∈ 𝒦) (Classical.propDecidable _) (f x : EReal) ⊤) α

theorem restrictedSubdiff_def (𝒦 : Set E) (f : E → ℝ) (α : E) :
    restrictedSubdiff 𝒦 f α = TauCeti.subdifferential (dualEvalPairing E)
      (fun x ↦ @ite EReal (x ∈ 𝒦) (Classical.propDecidable _) (f x : EReal) ⊤) α := rfl

theorem mem_restrictedSubdiff_iff {𝒦 : Set E} {f : E → ℝ} {α : E} (hα : α ∈ 𝒦)
    {ξ : StrongDual ℝ E} : ξ ∈ restrictedSubdiff 𝒦 f α ↔ ∀ x ∈ 𝒦, f α + ξ (x - α) ≤ f x := by
  rw [restrictedSubdiff_def]
  exact @TauCeti.mem_subdifferential_ite_iff E (StrongDual ℝ E) _ _ _ _ (dualEvalPairing E)
    _ _ 𝒦 (fun x ↦ Classical.propDecidable (x ∈ 𝒦)) f hα

theorem mem_of_mem_restrictedSubdiff {𝒦 : Set E} {f : E → ℝ} {α : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ restrictedSubdiff 𝒦 f α) : α ∈ 𝒦 := by
  by_contra hnot
  exact TauCeti.ne_top_of_mem_subdifferential (dualEvalPairing E) hξ (by simp [hnot])

/-- Step 2 (`eq::lin_step`, `main.tex:2605–2609`): $f(\alpha) - f(\gamma) \le \xi(\alpha - \gamma)$.
-/
theorem sub_le_of_mem_restrictedSubdiff {𝒦 : Set E} {f : E → ℝ} {α γ : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ restrictedSubdiff 𝒦 f α) (hα : α ∈ 𝒦) (hγ : γ ∈ 𝒦) :
    f α - f γ ≤ ξ (α - γ) := by
  have hle := (mem_restrictedSubdiff_iff hα).mp hξ γ hγ
  have hneg : ξ (γ - α) = -ξ (α - γ) := by rw [show γ - α = -(α - γ) by abel, map_neg]
  linarith

theorem hasFDerivWithinAt_mem_restrictedSubdiff {𝒦 : Set E} {f : E → ℝ} {f' : StrongDual ℝ E}
    {α : E} (hf : ConvexOn ℝ 𝒦 f) (hα : α ∈ 𝒦) (hf' : HasFDerivWithinAt f f' 𝒦 α) :
    f' ∈ restrictedSubdiff 𝒦 f α := (mem_restrictedSubdiff_iff hα).mpr fun x hx ↦ by
  linarith [(strongConvexOn_zero.mpr hf).add_add_le_of_hasFDerivWithinAt hα hx hf']

theorem hasFDerivAt_mem_restrictedSubdiff {𝒦 : Set E} {f : E → ℝ} {f' : StrongDual ℝ E} {α : E}
    (hf : ConvexOn ℝ 𝒦 f) (hα : α ∈ 𝒦) (hf' : HasFDerivAt f f' α) :
    f' ∈ restrictedSubdiff 𝒦 f α :=
  hasFDerivWithinAt_mem_restrictedSubdiff hf hα hf'.hasFDerivWithinAt
end Normed

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem hasGradientAt_mem_restrictedSubdiff {𝒦 : Set H} {f : H → ℝ} {g α : H}
    (hf : ConvexOn ℝ 𝒦 f) (hα : α ∈ 𝒦) (hg : HasGradientAt f g α) :
    innerSL ℝ g ∈ restrictedSubdiff 𝒦 f α := by
  refine hasFDerivAt_mem_restrictedSubdiff hf hα ?_
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  convert hg using 1; ext w; simp [InnerProductSpace.toDual_apply_apply]

theorem gradient_mem_restrictedSubdiff {𝒦 : Set H} {f : H → ℝ} {α : H}
    (hf : ConvexOn ℝ 𝒦 f) (hα : α ∈ 𝒦) (hd : DifferentiableAt ℝ f α) :
    innerSL ℝ (gradient f α) ∈ restrictedSubdiff 𝒦 f α :=
  hasGradientAt_mem_restrictedSubdiff hf hα hd.hasGradientAt
end Hilbert

/-- Realized score pullback $G_{t+1}(\alpha)$ induces a restricted subgradient of convex
realized log-loss $L_{t+1}$. -/
theorem realizedGainGrad_mem_restrictedSubdiff {𝒴 : Type*} {m k : ℕ}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : 𝒴} {b : EuclideanSpace ℝ (Fin m)}
    {H : Matrix (Fin m) (Fin k) ℝ} {𝒦 : Set (EuclideanSpace ℝ (Fin k))}
    {α : EuclideanSpace ℝ (Fin k)} (hL : ConvexOn ℝ 𝒦 (realizedLoss p yNext b H))
    (hα : α ∈ 𝒦) (hlog : DifferentiableAt ℝ (fun l ↦ Real.log (p yNext l)) (hatLambda b H α)) :
    innerSL ℝ (realizedGainGrad p yNext b H α) ∈
      restrictedSubdiff 𝒦 (realizedLoss p yNext b H) α :=
  hasGradientAt_mem_restrictedSubdiff hL hα (hasGradientAt_realizedLoss hlog)

end RestrictedSubdiff

/-! ### 2. Bregman path variation and $\sqrt{t}$ schedule bounds -/

section PathVariationAndSchedule
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cumulative Bregman path variation $V_N^{\Psi,\mathcal{K}}(\gamma) =
\sum_{t=2}^N \Delta_{\Psi,\mathcal{K}}(\gamma_t, \gamma_{t-1})$ (`main.tex:1514–1516`). -/
def bregmanPathVariation (Ψ : E → ℝ) (𝒦 : Set E) (γ : ℕ → E) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1))

theorem bregmanPathVariation_def (Ψ : E → ℝ) (𝒦 : Set E) (γ : ℕ → E) (N : ℕ) :
    bregmanPathVariation Ψ 𝒦 γ N =
      ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) := rfl

theorem bregmanPathVariation_nonneg {Ψ : E → ℝ} {𝒦 : Set E} (hfin : HasFiniteBregmanDiam Ψ 𝒦)
    (hconv : ConvexOn ℝ 𝒦 Ψ) (hdiff : ∀ α ∈ 𝒦, DifferentiableAt ℝ Ψ α) {γ : ℕ → E} {N : ℕ}
    (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) : 0 ≤ bregmanPathVariation Ψ 𝒦 γ N := by
  rw [bregmanPathVariation_def]; refine Finset.sum_nonneg fun t ht ↦ ?_
  obtain ⟨ht2, htN⟩ := Finset.mem_Icc.mp ht
  have h1 := hγ t (Finset.mem_Icc.mpr ⟨by omega, htN⟩)
  have h2 := hγ (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact bregmanPathInc_nonneg (bddAbove_bregmanPathInc hfin hconv hdiff h1 h2) hconv hdiff h1 h2

@[simp] theorem bregmanPathVariation_const (Ψ : E → ℝ) {𝒦 : Set E} (hne : 𝒦.Nonempty)
    (c : E) (N : ℕ) : bregmanPathVariation Ψ 𝒦 (fun _ ↦ c) N = 0 := by
  simp [bregmanPathVariation_def, bregmanPathInc_self hne c]

theorem sum_bregmanPathInc_div_le {Ψ : E → ℝ} {𝒦 : Set E} (hfin : HasFiniteBregmanDiam Ψ 𝒦)
    (hconv : ConvexOn ℝ 𝒦 Ψ) (hdiff : ∀ α ∈ 𝒦, DifferentiableAt ℝ Ψ α) {γ : ℕ → E} {N : ℕ}
    (hN : 1 ≤ N) (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) {η : ℕ → ℝ}
    (hη_pos : ∀ t ∈ Finset.Icc 1 N, 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 N)) :
    ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t ≤
      bregmanPathVariation Ψ 𝒦 γ N / η N := by
  rw [bregmanPathVariation_def, Finset.sum_div]; refine Finset.sum_le_sum fun t ht ↦ ?_
  obtain ⟨ht2, htN⟩ := Finset.mem_Icc.mp ht
  have h1 := hγ t (Finset.mem_Icc.mpr ⟨by omega, htN⟩)
  have h2 := hγ (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact div_le_div_of_nonneg_left
    (bregmanPathInc_nonneg (bddAbove_bregmanPathInc hfin hconv hdiff h1 h2) hconv hdiff h1 h2)
    (hη_pos N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)) (hη_anti ⟨by omega, htN⟩ ⟨hN, le_rfl⟩ htN)
end Normed

/-- Harmonic square-root step bound $\sum_{t=1}^N t^{-1/2} \le 2\sqrt{N}$ (`main.tex:1517`). -/
theorem sum_inv_sqrt_le (N : ℕ) : ∑ t ∈ Finset.Icc 1 N, (Real.sqrt t)⁻¹ ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hpos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : (2 * Real.sqrt ((N + 1 : ℕ) : ℝ) * Real.sqrt (N : ℝ)) ^ 2 ≤
        (2 * (N : ℝ) + 1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; nlinarith
    have hprod := le_of_sq_le_sq hsq (by positivity)
    have hsq1 : Real.sqrt ((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
      rw [← sq, Real.sq_sqrt (by positivity)]; push_cast; ring
    have hstep : (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ) :=
      (inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith)
    linarith

theorem sum_sqrt_stepsize_le {η₀ : ℝ} (hη₀ : 0 < η₀) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, η₀ / Real.sqrt t ≤ 2 * η₀ * Real.sqrt N := by
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) hη₀.le).trans_eq (by ring)

end PathVariationAndSchedule

/-! ### 3. Pathwise dynamic regret of projected OMD (`thm:dynamic_regret_biom`, `app::Appendix`) -/

section PathwiseDynamicRegretOMD

private lemma mem_iterate_of_step {E : Type*} {𝒦 : Set E} {α : ℕ → E} {N : ℕ}
    (hα1 : α 1 ∈ 𝒦) (hstep : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (N + 1)) : α t ∈ 𝒦 := by
  obtain ⟨ht1, htN⟩ := Finset.mem_Icc.mp ht
  rcases Nat.eq_or_lt_of_le ht1 with rfl | _
  · exact hα1
  · have hsub : t - 1 + 1 = t := by omega
    simpa [hsub] using hstep (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma telescoping_inv_eta (w : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    w 1 + ∑ t ∈ Finset.Icc 2 N, (w t - w (t - 1)) = w N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]; linarith

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Step 1 (`eq::mirror_three_point`, `main.tex:2577–2602`): geometric one-step mirror
inequality for `Optimization.bregmanProxObj` with step size `η > 0`. -/
theorem mirror_one_step_ineq {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ} {ξ : StrongDual ℝ E} {η : ℝ}
    {β α_next u : E} (hΨ : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hη : 0 < η)
    (hα_next : α_next ∈ 𝒦) (hβ : β ∈ 𝒦) (hu : u ∈ 𝒦)
    (hmin : IsMinOn (Optimization.bregmanProxObj Ψ ξ η⁻¹ β) 𝒦 α_next)
    (hdiff_next : DifferentiableAt ℝ Ψ α_next) (hdiff_β : DifferentiableAt ℝ Ψ β) :
    ξ (β - u) ≤ (bregmanDivergence Ψ u β - bregmanDivergence Ψ u α_next) / η +
      η * ‖ξ‖ ^ 2 / (2 * σ_Ψ) := by
  have hstep := Optimization.bregman_prox_mirror_step_le hΨ hσ (inv_pos.mpr hη)
    hα_next hβ hu hmin hdiff_next hdiff_β
  have h1 : η⁻¹ * (bregmanDivergence Ψ u β - bregmanDivergence Ψ u α_next) =
      (bregmanDivergence Ψ u β - bregmanDivergence Ψ u α_next) / η := inv_mul_eq_div _ _
  have h2 : ‖ξ‖ ^ 2 / (2 * σ_Ψ * η⁻¹) = η * ‖ξ‖ ^ 2 / (2 * σ_Ψ) := by
    have := hη.ne'; have := hσ.ne'; field_simp
  linarith

/-- Steps 2–3 (`eq::lin_step`, `eq::mirror_applied`, `main.tex:2605–2623`): one-step regret
bound combining subgradient linearisation and the mirror inequality. -/
theorem mirror_regret_one_step {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ} {ℓ : E → ℝ}
    {ξ : StrongDual ℝ E} {η : ℝ} {α α_next γ : E} (hΨ : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ)
    (hη : 0 < η) (hα : α ∈ 𝒦) (hα_next : α_next ∈ 𝒦) (hγ : γ ∈ 𝒦)
    (hmin : IsMinOn (Optimization.bregmanProxObj Ψ ξ η⁻¹ α) 𝒦 α_next)
    (hξ : ξ ∈ restrictedSubdiff 𝒦 ℓ α)
    (hdiff_next : DifferentiableAt ℝ Ψ α_next) (hdiff_α : DifferentiableAt ℝ Ψ α) :
    ℓ α - ℓ γ ≤ (bregmanDivergence Ψ γ α - bregmanDivergence Ψ γ α_next) / η +
      η * ‖ξ‖ ^ 2 / (2 * σ_Ψ) :=
  (sub_le_of_mem_restrictedSubdiff hξ hα hγ).trans
    (mirror_one_step_ineq hΨ hσ hη hα_next hα hγ hmin hdiff_next hdiff_α)

/-- Step 4 (`app::Appendix`, `main.tex:2629–2670`): telescoping bound on the weighted Bregman
difference sum $\mathcal{S}_N$ for positive non-increasing step sizes $(\eta_t)_{t=1}^N$. -/
theorem bregman_telescope_le {𝒦 : Set E} {Ψ : E → ℝ} (hconv : ConvexOn ℝ 𝒦 Ψ)
    (hdiam : HasFiniteBregmanDiam Ψ 𝒦) (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x)
    {N : ℕ} (hN : 1 ≤ N) {η : ℕ → ℝ} (hη_pos : ∀ t ∈ Finset.Icc 1 N, 0 < η t)
    (hη_anti : AntitoneOn η (Set.Icc 1 N)) {α γ : ℕ → E}
    (hα : ∀ t ∈ Finset.Icc 1 (N + 1), α t ∈ 𝒦) (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N,
        (bregmanDivergence Ψ (γ t) (α t) - bregmanDivergence Ψ (γ t) (α (t + 1))) / η t ≤
      bregmanDiam Ψ 𝒦 / η N +
        ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t := by
  let w : ℕ → ℝ := fun t ↦ (η t)⁻¹
  let B : ℕ → ℕ → ℝ := fun s t ↦ bregmanDivergence Ψ (γ s) (α t)
  let Δ : ℕ → ℝ := fun t ↦ bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1))
  let Ω : ℝ := bregmanDiam Ψ 𝒦
  have hsum_split : ∑ t ∈ Finset.Icc 1 N, (B t t - B t (t + 1)) / η t =
      (∑ t ∈ Finset.Icc 1 N, w t * B t t) - ∑ t ∈ Finset.Icc 1 N, w t * B t (t + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [w, div_eq_mul_inv]; ring
  have hfirst : ∑ t ∈ Finset.Icc 1 N, w t * B t t =
      w 1 * B 1 1 + ∑ t ∈ Finset.Icc 2 N, w t * B t t := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hN,
      show Finset.Ioc 1 N = Finset.Icc 2 N by ext x; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega]
  have hsecond : ∑ t ∈ Finset.Icc 1 N, w t * B t (t + 1) =
      (∑ t ∈ Finset.Icc 2 N, w (t - 1) * B (t - 1) t) + w N * B N (N + 1) := by
    rw [show Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega), add_comm]; congr 1
    refine Finset.sum_nbij' (· + 1) (· - 1) (fun t ht ↦ by rw [Finset.mem_Icc] at ht ⊢; omega)
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht ⊢; omega) (fun t _ ↦ Nat.add_sub_cancel t 1)
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht; omega) (fun t _ ↦ by rw [Nat.add_sub_cancel])
  have hrearr : (∑ t ∈ Finset.Icc 2 N, w t * B t t) -
      ∑ t ∈ Finset.Icc 2 N, w (t - 1) * B (t - 1) t = ∑ t ∈ Finset.Icc 2 N,
        (w (t - 1) * (B t t - B (t - 1) t) + (w t - w (t - 1)) * B t t) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hw_pos : ∀ t ∈ Finset.Icc 1 N, 0 < w t := fun t ht ↦ inv_pos.mpr (hη_pos t ht)
  have hwN_nn : 0 ≤ w N * B N (N + 1) := mul_nonneg (hw_pos N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).le
    (bregmanDivergence_nonneg_of_convexOn hconv hdiff (hγ N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩))
      (hα (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
  have hw1_le : w 1 * B 1 1 ≤ w 1 * Ω := mul_le_mul_of_nonneg_left
    (bregmanDivergence_le_bregmanDiam hdiam (hγ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
      (hα 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))
    (hw_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).le
  have hsum_terms :
      ∑ t ∈ Finset.Icc 2 N, (w (t - 1) * (B t t - B (t - 1) t) + (w t - w (t - 1)) * B t t) ≤
        ∑ t ∈ Finset.Icc 2 N, (w t * Δ t + (w t - w (t - 1)) * Ω) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    obtain ⟨ht2, htN⟩ := Finset.mem_Icc.mp ht
    have htm : t - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have htm' : t ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, htN⟩
    have hw_le : w (t - 1) ≤ w t :=
      inv_anti₀ (hη_pos t htm') (hη_anti ⟨by omega, by omega⟩ ⟨by omega, htN⟩ (by omega))
    have hbdd := bddAbove_bregmanPathInc hdiam hconv hdiff (hγ t htm') (hγ (t - 1) htm)
    have hαt := hα t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact add_le_add ((mul_le_mul_of_nonneg_left (bregmanDivergence_sub_le_bregmanPathInc hbdd hαt)
      (hw_pos (t - 1) htm).le).trans (mul_le_mul_of_nonneg_right hw_le
      (bregmanPathInc_nonneg hbdd hconv hdiff (hγ t htm') (hγ (t - 1) htm))))
      (mul_le_mul_of_nonneg_left (bregmanDivergence_le_bregmanDiam hdiam (hγ t htm') hαt)
      (sub_nonneg.mpr hw_le))
  have htele : w 1 * Ω + ∑ t ∈ Finset.Icc 2 N, (w t - w (t - 1)) * Ω = Ω / η N := by
    rw [← Finset.sum_mul, ← add_mul, telescoping_inv_eta w hN]
    simp only [w, div_eq_mul_inv, mul_comm]
  have hsplit_rhs : ∑ t ∈ Finset.Icc 2 N, (w t * Δ t + (w t - w (t - 1)) * Ω) =
      (∑ t ∈ Finset.Icc 2 N, Δ t / η t) + ∑ t ∈ Finset.Icc 2 N, (w t - w (t - 1)) * Ω := by
    rw [Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [w, div_eq_mul_inv, mul_comm]
  change ∑ t ∈ Finset.Icc 1 N, (B t t - B t (t + 1)) / η t ≤
    Ω / η N + ∑ t ∈ Finset.Icc 2 N, Δ t / η t
  linarith

/-- **Theorem (`thm:dynamic_regret_biom`, `eq:dynamic_regret_bound_biom`)**: dynamic regret
bound for projected online mirror descent on an arbitrary real normed vector space `E`. -/
theorem dynamic_regret_omd {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ} (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ)
    (hσ : 0 < σ_Ψ) (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦)
    (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) {η : ℕ → ℝ}
    (hη_pos : ∀ t ∈ Finset.Icc 1 N, 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 N))
    {ℓ : ℕ → E → ℝ} {α γ : ℕ → E} {ξ : ℕ → StrongDual ℝ E} (hα1 : α 1 ∈ 𝒦)
    (hupd : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t) (η t)⁻¹ (α t)) 𝒦 (α (t + 1)))
    (hξ : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ bregmanDiam Ψ 𝒦 / η N +
      ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t +
      (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 := by
  have hα_mem : ∀ t ∈ Finset.Icc 1 (N + 1), α t ∈ 𝒦 := fun _ ht ↦
    mem_iterate_of_step hα1 (fun s hs ↦ (hupd s hs).1) ht
  have hstep_sum : ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ (∑ t ∈ Finset.Icc 1 N,
      (bregmanDivergence Ψ (γ t) (α t) - bregmanDivergence Ψ (γ t) (α (t + 1))) / η t) +
      ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 / (2 * σ_Ψ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t ht ↦ ?_
    obtain ⟨ht1, htN⟩ := Finset.mem_Icc.mp ht
    have hαt := hα_mem t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
    exact mirror_regret_one_step hΨ_sc hσ (hη_pos t ht) hαt (hupd t ht).1 (hγ t ht)
      (hupd t ht).2 (hξ t ht) (hΨ_diff _ (hupd t ht).1) (hΨ_diff _ hαt)
  have htele := bregman_telescope_le (strongConvexOn_zero.mp (hΨ_sc.mono hσ.le))
    hΨ_diam hΨ_diff hN hη_pos hη_anti hα_mem hγ
  have henergy : ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 / (2 * σ_Ψ) =
      (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

/-- Specialization of `dynamic_regret_omd` to `Optimization.bregmanProx` on compact `𝒦`. -/
theorem dynamic_regret_omd_bregmanProx {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ}
    (h𝒦_comp : IsCompact 𝒦) (hΨ_cont : ContinuousOn Ψ 𝒦) (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ)
    (hσ : 0 < σ_Ψ) (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦)
    (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) {η : ℕ → ℝ}
    (hη_pos : ∀ t ∈ Finset.Icc 1 N, 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 N))
    {ℓ : ℕ → E → ℝ} {α γ : ℕ → E} {ξ : ℕ → StrongDual ℝ E} (hα1 : α 1 ∈ 𝒦)
    (hα_rec : ∀ t ∈ Finset.Icc 1 N,
      α (t + 1) = Optimization.bregmanProx 𝒦 Ψ (ξ t) (η t)⁻¹ (α t))
    (hξ : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ bregmanDiam Ψ 𝒦 / η N +
      ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t +
      (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 :=
  dynamic_regret_omd hΨ_sc hσ hΨ_diam hΨ_diff hN hη_pos hη_anti hα1 (fun t ht ↦ by
    rw [hα_rec t ht]
    exact ⟨Optimization.bregmanProx_mem (ξ t) (η t)⁻¹ (α t) h𝒦_comp ⟨α 1, hα1⟩ hΨ_cont,
      Optimization.isMinOn_bregmanProx (ξ t) (η t)⁻¹ (α t) h𝒦_comp ⟨α 1, hα1⟩ hΨ_cont⟩) hξ hγ

/-- Uniform dual-norm bound consequence (`main.tex:1456–1458`). -/
theorem dynamic_regret_omd_grad_bound {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ G : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦)
    (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) {η : ℕ → ℝ}
    (hη_pos : ∀ t ∈ Finset.Icc 1 N, 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 N))
    {ℓ : ℕ → E → ℝ} {α γ : ℕ → E} {ξ : ℕ → StrongDual ℝ E} (hα1 : α 1 ∈ 𝒦)
    (hupd : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t) (η t)⁻¹ (α t)) 𝒦 (α (t + 1)))
    (hξ : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hG : ∀ t ∈ Finset.Icc 1 N, ‖ξ t‖ ≤ G) (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ bregmanDiam Ψ 𝒦 / η N +
      ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t +
      (G ^ 2 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t := by
  have hbase := dynamic_regret_omd hΨ_sc hσ hΨ_diam hΨ_diff hN hη_pos hη_anti hα1 hupd hξ hγ
  have hsum_le : ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 ≤ ∑ t ∈ Finset.Icc 1 N, η t * G ^ 2 :=
    Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (ξ t), hG t ht]) (hG t ht)) (hη_pos t ht).le
  have hscaled : (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 ≤
      (G ^ 2 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t :=
    (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by rw [← Finset.sum_mul]; ring)
  linarith

/-- Square-root step-size bound (`eq:dynamic_regret_sqrt_stepsize`, `main.tex:1508–1524`). -/
theorem dynamic_regret_omd_sqrt {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ η₀ G : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦)
    (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) (hη₀ : 0 < η₀)
    {ℓ : ℕ → E → ℝ} {α γ : ℕ → E} {ξ : ℕ → StrongDual ℝ E} (hα1 : α 1 ∈ 𝒦)
    (hupd : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t) (η₀ / Real.sqrt t)⁻¹ (α t))
        𝒦 (α (t + 1)))
    (hξ : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hG : ∀ t ∈ Finset.Icc 1 N, ‖ξ t‖ ≤ G) (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ bregmanDiam Ψ 𝒦 * Real.sqrt N / η₀ +
      (Real.sqrt N / η₀) * bregmanPathVariation Ψ 𝒦 γ N +
      (η₀ * G ^ 2 / σ_Ψ) * Real.sqrt N := by
  let η : ℕ → ℝ := fun t ↦ η₀ / Real.sqrt t
  have hη_pos : ∀ t ∈ Finset.Icc 1 N, 0 < η t := fun t ht ↦
    div_pos hη₀ (Real.sqrt_pos.mpr (by exact_mod_cast (Finset.mem_Icc.mp ht).1))
  have hη_anti : AntitoneOn η (Set.Icc 1 N) := fun s hs t _ hst ↦ div_le_div_of_nonneg_left hη₀.le
    (Real.sqrt_pos.mpr (by exact_mod_cast hs.1)) (Real.sqrt_le_sqrt (by exact_mod_cast hst))
  have hbase :=
    dynamic_regret_omd_grad_bound hΨ_sc hσ hΨ_diam hΨ_diff hN hη_pos hη_anti hα1 hupd hξ hG hγ
  have hdiam_eq : bregmanDiam Ψ 𝒦 / η N = bregmanDiam Ψ 𝒦 * Real.sqrt N / η₀ := by
    simp only [η, div_div_eq_mul_div]
  have hpath_le : ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t ≤
      (Real.sqrt N / η₀) * bregmanPathVariation Ψ 𝒦 γ N :=
    (sum_bregmanPathInc_div_le hΨ_diam (strongConvexOn_zero.mp (hΨ_sc.mono hσ.le)) hΨ_diff hN hγ
      hη_pos hη_anti).trans_eq (by simp only [η, div_div_eq_mul_div]; ring)
  have henergy_le :
      (G ^ 2 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t ≤ (η₀ * G ^ 2 / σ_Ψ) * Real.sqrt N :=
    (mul_le_mul_of_nonneg_left (sum_sqrt_stepsize_le hη₀ N) (by positivity)).trans_eq
      (by have := hσ.ne'; field_simp)
  linarith

/-- Fixed-comparator specialization (`main.tex:1496–1506`). -/
theorem dynamic_regret_omd_const {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦)
    (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) {η : ℕ → ℝ}
    (hη_pos : ∀ t ∈ Finset.Icc 1 N, 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 N))
    {ℓ : ℕ → E → ℝ} {α : ℕ → E} {ξ : ℕ → StrongDual ℝ E} (hα1 : α 1 ∈ 𝒦)
    (hupd : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t) (η t)⁻¹ (α t)) 𝒦 (α (t + 1)))
    (hξ : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    {α_bar : E} (hα_bar : α_bar ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t α_bar) ≤
      bregmanDiam Ψ 𝒦 / η N + (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 := by
  simpa [bregmanPathInc_self ⟨α 1, hα1⟩ α_bar] using
    dynamic_regret_omd hΨ_sc hσ hΨ_diam hΨ_diff hN hη_pos hη_anti hα1 hupd hξ
      (γ := fun _ ↦ α_bar) (fun _ _ ↦ hα_bar)

/-- Fixed-comparator $\sqrt{t}$ specialization (`main.tex:1526–1528`), giving $O(\sqrt{N})$
regret. -/
theorem dynamic_regret_omd_sqrt_const {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ η₀ G : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦)
    (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) (hη₀ : 0 < η₀)
    {ℓ : ℕ → E → ℝ} {α : ℕ → E} {ξ : ℕ → StrongDual ℝ E} (hα1 : α 1 ∈ 𝒦)
    (hupd : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t) (η₀ / Real.sqrt t)⁻¹ (α t))
        𝒦 (α (t + 1)))
    (hξ : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hG : ∀ t ∈ Finset.Icc 1 N, ‖ξ t‖ ≤ G) {α_bar : E} (hα_bar : α_bar ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t α_bar) ≤
      (bregmanDiam Ψ 𝒦 / η₀ + η₀ * G ^ 2 / σ_Ψ) * Real.sqrt N := by
  have hbase := dynamic_regret_omd_sqrt hΨ_sc hσ hΨ_diam hΨ_diff hN hη₀ hα1 hupd hξ hG
    (γ := fun _ ↦ α_bar) (fun _ _ ↦ hα_bar)
  rw [bregmanPathVariation_const _ ⟨α 1, hα1⟩ α_bar N, mul_zero, add_zero] at hbase
  exact hbase.trans_eq (by ring)
end Normed

/-- Interior-localised logistic-link OMD regret via coordinatewise clipping on
$\mathcal{A}_\varepsilon$ (`main.tex:1535–1540`). -/
theorem dynamic_regret_omd_logistic_clipBox {k : ℕ} (hk : 0 < k) {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {N : ℕ} (hN : 1 ≤ N) {η : ℕ → ℝ}
    (hη_pos : ∀ t ∈ Finset.Icc 1 N, 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 N))
    {ℓ : ℕ → EuclideanSpace ℝ (Fin k) → ℝ} {α γ g : ℕ → EuclideanSpace ℝ (Fin k)}
    (hα1 : α 1 ∈ locBox α_L α_H ε)
    (hclip : ∀ t ∈ Finset.Icc 1 N,
      α (t + 1) = clipBox (fun j ↦ α_L j + ε * (α_H j - α_L j))
        (fun j ↦ α_H j - ε * (α_H j - α_L j))
        (vecLink (logisticLink α_L α_H)
          (vecInvLink (logisticLink α_L α_H) (α t) - η t • g t)))
    (hg : ∀ t ∈ Finset.Icc 1 N,
      innerSL ℝ (g t) ∈ restrictedSubdiff (locBox α_L α_H ε) (ℓ t) (α t))
    (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ locBox α_L α_H ε) :
    let Ψ := linkPotential (logisticLink α_L α_H) α₀
    let 𝒦 := locBox α_L α_H ε
    let σ := logisticStrongConvexModulus hk α_L α_H
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤
      (∑ j : Fin k, (α_H j - α_L j)) * Real.log ε⁻¹ / η N +
        ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t +
        (1 / (2 * σ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖g t‖ ^ 2 := by
  intro Ψ 𝒦 σ
  have hg_link := isC1GainLink_logisticLink hLH; have hsub := locBox_subset_boxOpen hLH hε0
  have hdiam_le : bregmanDiam Ψ 𝒦 ≤ (∑ j : Fin k, (α_H j - α_L j)) * Real.log ε⁻¹ := by
    rw [bregmanDiam_def]
    refine csSup_le ((nonempty_locBox (fun j ↦ (hLH j).le) hε1).prod
      (nonempty_locBox (fun j ↦ (hLH j).le) hε1) |>.image _) ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact bregmanDivergence_logisticLink_le_inv_of_mem_locBox hLH hα₀ hε0 hx hy
  have hα_mem : ∀ t ∈ Finset.Icc 1 N, α t ∈ 𝒦 := fun t ht ↦ by
    obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
    induction t, ht1 using Nat.le_induction with
    | base => exact hα1
    | succ s hs _ =>
      rw [hclip s (Finset.mem_Icc.mpr ⟨hs, by omega⟩)]
      exact clipBox_mem_box (fun j ↦ by have hD := (sub_pos.mpr (hLH j)).le; nlinarith) _
  have hupd : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (innerSL ℝ (g t)) (η t)⁻¹ (α t)) 𝒦 (α (t + 1)) := by
    intro t ht
    obtain ⟨hm, hmin, -⟩ := isMinOn_bregmanProxObj_clipBox hg_link hα₀ (hsub (hα_mem t ht))
      (hη_pos t ht) (fun j ↦ by have hD := (sub_pos.mpr (hLH j)).le; nlinarith) hsub (ξ := g t)
    rw [← hclip t ht] at hm hmin; exact ⟨hm, hmin⟩
  have hreg := dynamic_regret_omd (strongConvexOn_locBox_logisticLink hk hLH hα₀ hε0)
    (logisticStrongConvexModulus_pos hk hLH) (hasFiniteBregmanDiam_iff.mpr ⟨_, by
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact bregmanDivergence_logisticLink_le_inv_of_mem_locBox hLH hα₀ hε0 hx hy⟩)
    (fun _ hx ↦ differentiableAt_linkPotential hg_link hα₀ (hsub hx))
    hN hη_pos hη_anti hα1 hupd hg hγ
  simp_rw [innerSL_apply_norm ℝ] at hreg
  have hdiv_le := div_le_div_of_nonneg_right hdiam_le
    (hη_pos N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).le
  linarith

end PathwiseDynamicRegretOMD

/-! ### 4. Expected dynamic regret (`cor::corollary`, `app::proof_expected_regret`) -/

section ExpectedDynamicRegretOMD

private lemma ae_all_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a b : ℕ} {Q : ℕ → Ω → Prop} (hQ : ∀ t ∈ Finset.Icc a b, ∀ᵐ ω ∂P, Q t ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc a b, Q t ω :=
  (ae_ball_iff (Finset.countable_toSet (Finset.Icc a b))).mpr hQ

/-- General conditional-expectation form of `cor::corollary` (`app::proof_expected_regret`). -/
theorem expected_dynamic_regret_condExp_omd {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ} (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ)
    (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦) (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x)
    {T : ℕ} (hT : 2 ≤ T) {η : ℕ → ℝ} (hη_pos : ∀ t ∈ Finset.Icc 1 (T - 1), 0 < η t)
    (hη_anti : AntitoneOn η (Set.Icc 1 (T - 1))) {L : ℤ → Ω → E → ℝ} {α γ : ℕ → Ω → E}
    {ξ : ℕ → Ω → StrongDual ℝ E} (hα1 : ∀ᵐ ω ∂P, α 1 ω ∈ 𝒦)
    (hupd : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, α (t + 1) ω ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t ω) (η t)⁻¹ (α t ω)) 𝒦 (α (t + 1) ω))
    (hξ : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P,
      ξ t ω ∈ restrictedSubdiff 𝒦 (L ((t : ℤ) + 1) ω) (α t ω))
    (hγ_mem : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, γ t ω ∈ 𝒦)
    (hLα_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable (fun ω ↦ L ((t : ℤ) + 1) ω (α t ω)) P)
    (hLγ_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable (fun ω ↦ L ((t : ℤ) + 1) ω (γ t ω)) P)
    (hΔ_int : ∀ t ∈ Finset.Icc 2 (T - 1),
      Integrable (fun ω ↦ bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω)) P)
    (hξ_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) P) :
    ∑ t ∈ Finset.Icc 1 (T - 1), ∫ ω,
        (P[fun ω' ↦ L ((t : ℤ) + 1) ω' (α t ω') | ℱ (t : ℤ)] ω -
          P[fun ω' ↦ L ((t : ℤ) + 1) ω' (γ t ω') | ℱ (t : ℤ)] ω) ∂P ≤
      bregmanDiam Ψ 𝒦 / η (T - 1) + ∑ t ∈ Finset.Icc 2 (T - 1),
          (∫ ω, bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω) ∂P) / η t +
        (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 (T - 1), η t * ∫ ω, ‖ξ t ω‖ ^ 2 ∂P := by
  let fLHS : Ω → ℝ := fun ω ↦
    ∑ t ∈ Finset.Icc 1 (T - 1), (L ((t : ℤ) + 1) ω (α t ω) - L ((t : ℤ) + 1) ω (γ t ω))
  let fC : Ω → ℝ := fun _ ↦ bregmanDiam Ψ 𝒦 / η (T - 1)
  let fΔ : Ω → ℝ := fun ω ↦
    ∑ t ∈ Finset.Icc 2 (T - 1), bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω) / η t
  let fξ : Ω → ℝ := fun ω ↦ (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 (T - 1), η t * ‖ξ t ω‖ ^ 2
  have hae : ∀ᵐ ω ∂P, fLHS ω ≤ fC ω + fΔ ω + fξ ω := by
    filter_upwards [hα1, ae_all_Icc hupd, ae_all_Icc hξ, ae_all_Icc hγ_mem] with ω h1 h2 h3 h4
    exact dynamic_regret_omd hΨ_sc hσ hΨ_diam hΨ_diff (by omega : 1 ≤ T - 1) hη_pos hη_anti
      (ℓ := fun t ↦ L ((t : ℤ) + 1) ω) (α := fun t ↦ α t ω) (γ := fun t ↦ γ t ω)
      (ξ := fun t ↦ ξ t ω) h1 h2 h3 h4
  have hsub : ∀ t ∈ Finset.Icc 1 (T - 1),
      Integrable (fun ω ↦ L ((t : ℤ) + 1) ω (α t ω) - L ((t : ℤ) + 1) ω (γ t ω)) P :=
    fun t ht ↦ (hLα_int t ht).sub (hLγ_int t ht)
  have hΔt : ∀ t ∈ Finset.Icc 2 (T - 1),
      Integrable (fun ω ↦ bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω) / η t) P :=
    fun t ht ↦ (hΔ_int t ht).div_const (η t)
  have hξt : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable (fun ω ↦ η t * ‖ξ t ω‖ ^ 2) P :=
    fun t ht ↦ (hξ_int t ht).const_mul (η t)
  have hC : Integrable fC P := integrable_const _
  have hΔ' : Integrable fΔ P := integrable_finsetSum _ hΔt
  have hξ' : Integrable fξ P := (integrable_finsetSum _ hξt).const_mul _
  have hCΔ : Integrable (fun ω ↦ fC ω + fΔ ω) P := hC.add hΔ'
  have hmono : ∫ ω, fLHS ω ∂P ≤ ∫ ω, fC ω + fΔ ω + fξ ω ∂P :=
    integral_mono_ae (integrable_finsetSum _ hsub) (hCΔ.add hξ') hae
  have hL : ∑ t ∈ Finset.Icc 1 (T - 1), ∫ ω,
        (P[fun ω' ↦ L ((t : ℤ) + 1) ω' (α t ω') | ℱ (t : ℤ)] ω -
          P[fun ω' ↦ L ((t : ℤ) + 1) ω' (γ t ω') | ℱ (t : ℤ)] ω) ∂P = ∫ ω, fLHS ω ∂P := by
    rw [integral_finsetSum _ hsub]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [integral_sub integrable_condExp integrable_condExp, integral_condExp (ℱ.le (t : ℤ)),
      integral_condExp (ℱ.le (t : ℤ)), integral_sub (hLα_int t ht) (hLγ_int t ht)]
  have hR : ∫ ω, fC ω + fΔ ω + fξ ω ∂P = bregmanDiam Ψ 𝒦 / η (T - 1) +
        ∑ t ∈ Finset.Icc 2 (T - 1),
          (∫ ω, bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω) ∂P) / η t +
        (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 (T - 1), η t * ∫ ω, ‖ξ t ω‖ ^ 2 ∂P := by
    rw [integral_add hCΔ hξ', integral_add hC hΔ', integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul, integral_finsetSum _ hΔt, integral_const_mul,
      integral_finsetSum _ hξt]
    congr 1; · congr 1; exact Finset.sum_congr rfl fun t _ ↦ integral_div (η t) _
    · congr 1; exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul (η t) _
  linarith

section CondLoss
variable {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]

/-- **Corollary (`cor::corollary`, `app::proof_expected_regret`)**: expected dynamic regret bound
for `condLossVersion` $J_{t+1\mid t}$ using measurable substitution for $\mathcal{F}_t$-measurable
iterates $\alpha_t$ and comparators $\gamma_t$. -/
theorem expected_dynamic_regret_omd (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (y : ℤ → Ω → 𝒴)
    (b : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (H : ℤ → Ω → Matrix (Fin m) (Fin k) ℝ)
    {𝒦 : Set (EuclideanSpace ℝ (Fin k))} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} {σ_Ψ : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦)
    (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {T : ℕ} (hT : 2 ≤ T) {η : ℕ → ℝ}
    (hη_pos : ∀ t ∈ Finset.Icc 1 (T - 1), 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 (T - 1)))
    {α γ : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {ξ : ℕ → Ω → StrongDual ℝ (EuclideanSpace ℝ (Fin k))}
    (hb_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (b (t : ℤ)))
    (hH_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (H (t : ℤ)))
    (hα_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (α t))
    (hγ_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (γ t))
    (hα1 : ∀ᵐ ω ∂P, α 1 ω ∈ 𝒦)
    (hupd : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, α (t + 1) ω ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t ω) (η t)⁻¹ (α t ω)) 𝒦 (α (t + 1) ω))
    (hξ : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, ξ t ω ∈ restrictedSubdiff 𝒦
      (realizedLoss p (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω)) (α t ω))
    (hγ_mem : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, γ t ω ∈ 𝒦)
    (hLα_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable
      (fun ω ↦ realizedLoss p (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω) (α t ω)) P)
    (hLγ_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable
      (fun ω ↦ realizedLoss p (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω) (γ t ω)) P)
    (hΔ_int : ∀ t ∈ Finset.Icc 2 (T - 1),
      Integrable (fun ω ↦ bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω)) P)
    (hξ_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) P) :
    ∑ t ∈ Finset.Icc 1 (T - 1), ∫ ω,
        (condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ) ω (α t ω) -
          condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ) ω
            (γ t ω)) ∂P ≤
      bregmanDiam Ψ 𝒦 / η (T - 1) + ∑ t ∈ Finset.Icc 2 (T - 1),
          (∫ ω, bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω) ∂P) / η t +
        (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 (T - 1), η t * ∫ ω, ‖ξ t ω‖ ^ 2 ∂P := by
  let L : ℤ → Ω → EuclideanSpace ℝ (Fin k) → ℝ := fun s ω u ↦
    realizedLoss p (y s ω) (b (s - 1) ω) (H (s - 1) ω) u
  have hL_fun : ∀ t : ℕ, ∀ ω, L ((t : ℤ) + 1) ω =
      realizedLoss p (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω) := fun t ω ↦
    funext fun u ↦ by simp only [L, add_sub_cancel_right]
  have hce := expected_dynamic_regret_condExp_omd ℱ P hΨ_sc hσ hΨ_diam hΨ_diff hT hη_pos hη_anti
    (L := L) hα1 hupd (fun t ht ↦ (hξ t ht).mono fun ω h ↦ by rwa [hL_fun t ω]) hγ_mem
    (fun t ht ↦ by simp_rw [hL_fun t]; exact hLα_int t ht)
    (fun t ht ↦ by simp_rw [hL_fun t]; exact hLγ_int t ht) hΔ_int hξ_int
  have hLHS_eq : ∑ t ∈ Finset.Icc 1 (T - 1), ∫ ω,
        (condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ) ω (α t ω) -
          condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ) ω
            (γ t ω)) ∂P =
      ∑ t ∈ Finset.Icc 1 (T - 1), ∫ ω,
        (P[fun ω' ↦ L ((t : ℤ) + 1) ω' (α t ω') | ℱ (t : ℤ)] ω -
          P[fun ω' ↦ L ((t : ℤ) + 1) ω' (γ t ω') | ℱ (t : ℤ)] ω) ∂P := by
    refine Finset.sum_congr rfl fun t ht ↦ integral_congr_ae ?_
    filter_upwards [condLossVersion_ae_eq_condExp ℱ P p (y ((t : ℤ) + 1)) (t : ℤ)
      (hb_meas t ht) (hH_meas t ht) (hα_meas t ht) (hLα_int t ht),
      condLossVersion_ae_eq_condExp ℱ P p (y ((t : ℤ) + 1)) (t : ℤ)
      (hb_meas t ht) (hH_meas t ht) (hγ_meas t ht) (hLγ_int t ht)] with ω hαω hγω
    simp_rw [hL_fun t]; rw [hαω, hγω]
  linarith

/-- Specialization of expected dynamic regret to the measurable reachable oracle
$\gamma_t = \alpha_t^\star$ under `P`-almost-sure continuity on `𝒜`, bounding the cumulative
expected algorithmic gap. -/
theorem expected_dynamic_regret_omd_reachableOracle (ℱ : Filtration ℤ mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (y : ℤ → Ω → 𝒴)
    (b : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (H : ℤ → Ω → Matrix (Fin m) (Fin k) ℝ)
    {𝒜 𝒦 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜_ne : 𝒜.Nonempty) (h𝒜_compact : IsCompact 𝒜)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} {σ_Ψ : ℝ} (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ)
    (hσ : 0 < σ_Ψ) (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦)
    (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {T : ℕ} (hT : 2 ≤ T) {η : ℕ → ℝ}
    (hη_pos : ∀ t ∈ Finset.Icc 1 (T - 1), 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 (T - 1)))
    (hb_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (b (t : ℤ)))
    (hH_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (H (t : ℤ)))
    (hJ_meas : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ u ∈ 𝒜, Measurable[ℱ (t : ℤ)]
      (fun ω ↦ condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ) ω u))
    (hJ_cont : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, ContinuousOn
      (condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ) ω) 𝒜)
    {α : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {ξ : ℕ → Ω → StrongDual ℝ (EuclideanSpace ℝ (Fin k))}
    (hα_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (α t))
    (hα1 : ∀ᵐ ω ∂P, α 1 ω ∈ 𝒦)
    (hupd : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, α (t + 1) ω ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t ω) (η t)⁻¹ (α t ω)) 𝒦 (α (t + 1) ω))
    (hξ : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, ξ t ω ∈ restrictedSubdiff 𝒦
      (realizedLoss p (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω)) (α t ω))
    (hαStar_mem : ∀ t (ht : t ∈ Finset.Icc 1 (T - 1)), ∀ᵐ ω ∂P,
      reachableOracleSelectorAE (ℱ (t : ℤ)) P h𝒜_ne h𝒜_compact
        (condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ))
        (hJ_meas t ht) (hJ_cont t ht) ω ∈ 𝒦)
    (hLα_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable
      (fun ω ↦ realizedLoss p (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω) (α t ω)) P)
    (hLStar_int : ∀ t (ht : t ∈ Finset.Icc 1 (T - 1)), Integrable (fun ω ↦ realizedLoss p
      (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω)
      (reachableOracleSelectorAE (ℱ (t : ℤ)) P h𝒜_ne h𝒜_compact
        (condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ))
        (hJ_meas t ht) (hJ_cont t ht) ω)) P)
    (hΔ_int : ∀ t (ht : t ∈ Finset.Icc 2 (T - 1)), Integrable (fun ω ↦ bregmanPathInc Ψ 𝒦
      (reachableOracleSelectorAE (ℱ (t : ℤ)) P h𝒜_ne h𝒜_compact
        (condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ))
        (hJ_meas t (by rw [Finset.mem_Icc] at ht ⊢; omega))
        (hJ_cont t (by rw [Finset.mem_Icc] at ht ⊢; omega)) ω)
      (reachableOracleSelectorAE (ℱ ((t - 1 : ℕ) : ℤ)) P h𝒜_ne h𝒜_compact
        (condLossVersion ℱ P p (y (((t - 1 : ℕ) : ℤ) + 1)) (b ((t - 1 : ℕ) : ℤ))
          (H ((t - 1 : ℕ) : ℤ)) ((t - 1 : ℕ) : ℤ))
        (hJ_meas (t - 1) (by rw [Finset.mem_Icc] at ht ⊢; omega))
        (hJ_cont (t - 1) (by rw [Finset.mem_Icc] at ht ⊢; omega)) ω)) P)
    (hξ_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) P) :
    let αStar : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun t ↦
      if ht : t ∈ Finset.Icc 1 (T - 1) then
        reachableOracleSelectorAE (ℱ (t : ℤ)) P h𝒜_ne h𝒜_compact
          (condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ))
          (hJ_meas t ht) (hJ_cont t ht)
      else fun _ ↦ 0
    ∑ t ∈ Finset.Icc 1 (T - 1), ∫ ω, algGap
        (condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ))
        𝒜 ω (α t ω) ∂P ≤
      bregmanDiam Ψ 𝒦 / η (T - 1) + ∑ t ∈ Finset.Icc 2 (T - 1),
          (∫ ω, bregmanPathInc Ψ 𝒦 (αStar t ω) (αStar (t - 1) ω) ∂P) / η t +
        (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 (T - 1), η t * ∫ ω, ‖ξ t ω‖ ^ 2 ∂P := by
  classical
  intro αStar
  let J (t : ℕ) := condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ)
  have hαStar_eq : ∀ t (ht : t ∈ Finset.Icc 1 (T - 1)),
      αStar t = reachableOracleSelectorAE (ℱ (t : ℤ)) P h𝒜_ne h𝒜_compact (J t)
        (hJ_meas t ht) (hJ_cont t ht) := fun t ht ↦ dite_eq_left_of_eq_true (eq_true ht)
  have hγ_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (αStar t) := fun t ht ↦ by
    rw [hαStar_eq t ht]
    exact (reachableOracleSelectorAE_spec _ P h𝒜_ne h𝒜_compact _ (hJ_meas t ht) (hJ_cont t ht)).1
  have hΔ_int' : ∀ t ∈ Finset.Icc 2 (T - 1),
      Integrable (fun ω ↦ bregmanPathInc Ψ 𝒦 (αStar t ω) (αStar (t - 1) ω)) P := fun t ht ↦ by
    have ht1 : t ∈ Finset.Icc 1 (T - 1) := by rw [Finset.mem_Icc] at ht ⊢; omega
    have htm1 : t - 1 ∈ Finset.Icc 1 (T - 1) := by rw [Finset.mem_Icc] at ht ⊢; omega
    simpa only [hαStar_eq t ht1, hαStar_eq (t - 1) htm1] using hΔ_int t ht
  have hexp := expected_dynamic_regret_omd ℱ P p y b H hΨ_sc hσ hΨ_diam hΨ_diff hT hη_pos
    hη_anti hb_meas hH_meas hα_meas hγ_meas hα1 hupd hξ
    (fun t ht ↦ by rw [hαStar_eq t ht]; exact hαStar_mem t ht) hLα_int
    (fun t ht ↦ by rw [hαStar_eq t ht]; exact hLStar_int t ht) hΔ_int' hξ_int
  have hgap_eq : ∑ t ∈ Finset.Icc 1 (T - 1), ∫ ω, algGap (J t) 𝒜 ω (α t ω) ∂P =
      ∑ t ∈ Finset.Icc 1 (T - 1), ∫ ω, (J t ω (α t ω) - J t ω (αStar t ω)) ∂P := by
    refine Finset.sum_congr rfl fun t ht ↦ integral_congr_ae ?_
    have hspec :=
      reachableOracleSelectorAE_spec (ℱ (t : ℤ)) P h𝒜_ne h𝒜_compact (J t)
        (hJ_meas t ht) (hJ_cont t ht)
    filter_upwards [hspec.2.2, hJ_cont t ht] with ω hmin hcont
    have horacle : J t ω (αStar t ω) = oracleReachableRisk (J t) 𝒜 ω := by
      rw [hαStar_eq t ht]
      exact le_antisymm (le_oracleReachableRisk _ 𝒜 ω h𝒜_ne fun u hu ↦ hmin hu)
        (oracleReachableRisk_le _ 𝒜 ω (h𝒜_compact.bddBelow_image hcont) (hspec.2.1 ω))
    rw [algGap_def, horacle]
  linarith

/-- Fixed-comparator specialization of `cor::corollary` (`main.tex:1496–1501`). -/
theorem expected_dynamic_regret_omd_const (ℱ : Filtration ℤ mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (y : ℤ → Ω → 𝒴)
    (b : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (H : ℤ → Ω → Matrix (Fin m) (Fin k) ℝ)
    {𝒦 : Set (EuclideanSpace ℝ (Fin k))} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} {σ_Ψ : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hΨ_diam : HasFiniteBregmanDiam Ψ 𝒦)
    (hΨ_diff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {T : ℕ} (hT : 2 ≤ T) {η : ℕ → ℝ}
    (hη_pos : ∀ t ∈ Finset.Icc 1 (T - 1), 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 (T - 1)))
    {α : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {ξ : ℕ → Ω → StrongDual ℝ (EuclideanSpace ℝ (Fin k))}
    (hb_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (b (t : ℤ)))
    (hH_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (H (t : ℤ)))
    (hα_meas : ∀ t ∈ Finset.Icc 1 (T - 1), Measurable[ℱ (t : ℤ)] (α t))
    (hα1 : ∀ᵐ ω ∂P, α 1 ω ∈ 𝒦)
    (hupd : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, α (t + 1) ω ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t ω) (η t)⁻¹ (α t ω)) 𝒦 (α (t + 1) ω))
    (hξ : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ᵐ ω ∂P, ξ t ω ∈ restrictedSubdiff 𝒦
      (realizedLoss p (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω)) (α t ω))
    {α_bar : EuclideanSpace ℝ (Fin k)} (hα_bar : α_bar ∈ 𝒦)
    (hLα_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable
      (fun ω ↦ realizedLoss p (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω) (α t ω)) P)
    (hLbar_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable
      (fun ω ↦ realizedLoss p (y ((t : ℤ) + 1) ω) (b (t : ℤ) ω) (H (t : ℤ) ω) α_bar) P)
    (hξ_int : ∀ t ∈ Finset.Icc 1 (T - 1), Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) P) :
    ∑ t ∈ Finset.Icc 1 (T - 1), ∫ ω,
        (condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ) ω (α t ω) -
          condLossVersion ℱ P p (y ((t : ℤ) + 1)) (b (t : ℤ)) (H (t : ℤ)) (t : ℤ) ω α_bar) ∂P ≤
      bregmanDiam Ψ 𝒦 / η (T - 1) +
        (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 (T - 1), η t * ∫ ω, ‖ξ t ω‖ ^ 2 ∂P := by
  have hbase := expected_dynamic_regret_omd ℱ P p y b H hΨ_sc hσ hΨ_diam hΨ_diff hT hη_pos
    hη_anti hb_meas hH_meas hα_meas (γ := fun _ _ ↦ α_bar) (fun _ _ ↦ measurable_const)
    hα1 hupd hξ (fun _ _ ↦ ae_of_all P fun _ ↦ hα_bar) hLα_int hLbar_int
    (fun _ _ ↦ by simp [bregmanPathInc_self ⟨α_bar, hα_bar⟩ α_bar]) hξ_int
  simpa [bregmanPathInc_self ⟨α_bar, hα_bar⟩ α_bar] using hbase

end CondLoss
end ExpectedDynamicRegretOMD

end

end Papers.arxiv_2608_09218
