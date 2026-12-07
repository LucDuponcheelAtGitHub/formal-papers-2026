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
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2608_09218.ConditionalGain
public import Papers.arxiv_2608_09218.DynamicRegretOMD
public import Papers.arxiv_2608_09218.MirrorGeometry
public import Papers.arxiv_2608_09218.OracleAndBregmanGeometry
public import Papers.arxiv_2608_09218.ScorePullback
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Strong

/-!
# Dynamic Regret of Discounted Mirror Descent

Formalization of Section 5.3 and Appendix A.4 of Fabrizio Lillo, Giulia Livieri, and Gianluca
Palmari, *"Online Learning of Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `discountedBregmanObj`, `isMinOn_discountedBregmanObj_iff_variational`,
  `isMinOn_discountedBregmanObj_of_interior_link`.
- `dmd_three_point_ineq`, `dmd_fenchel_young_bregman`, `dmd_one_step_ineq`,
  `dmd_weighted_telescope_le`, `refGainRemainder`.
- `dynamic_regret_dmd`, `dynamic_regret_dmd_loose`, `dynamic_regret_dmd_rho_one`.
- `dynamic_regret_dmd_sqrt`, `dynamic_regret_dmd_coupled`, `limsup_avg_regret_dmd_coupled`.
- `expected_dynamic_regret_dmd`, `expected_dynamic_regret_dmd_condLossVersion`.

## Source correspondence

- Section 5.3 (`thm:dynamic_regret_dmd`, `eq:dynamic_regret_dmd_bound`,
  `eq:dynamic_regret_dmd_bound_loose`, `cor::dmd_sqrt`, `cor::dmd_coupled`, expectation DMD bound)
  and Appendix A.4 (`app::AppendixDMD`, `app::proof_dmd_sqrt`, `app::proof_dmd_coupled`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology InnerProductSpace

noncomputable section

/-! ### 1. Two-centre discounted mirror-descent objective and variational inequality -/

section DiscountedObjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-centre discounted mirror-descent objective (`eq::objective_gas`). -/
def discountedBregmanObj (Ψ : E → ℝ) (ξ : StrongDual ℝ E) (η ρ : ℝ) (α_bar α_t α : E) : ℝ :=
  η * ξ α + (1 - ρ) * bregmanDivergence Ψ α α_bar + ρ * bregmanDivergence Ψ α α_t

theorem discountedBregmanObj_def (Ψ : E → ℝ) (ξ : StrongDual ℝ E) (η ρ : ℝ) (α_bar α_t α : E) :
    discountedBregmanObj Ψ ξ η ρ α_bar α_t α =
      η * ξ α + (1 - ρ) * bregmanDivergence Ψ α α_bar + ρ * bregmanDivergence Ψ α α_t := rfl

private lemma discountedBregmanObj_eq_bregmanProxObj_add (Ψ : E → ℝ) (ξ : StrongDual ℝ E)
    (η ρ : ℝ) (α_bar α_t : E) : discountedBregmanObj Ψ ξ η ρ α_bar α_t = fun α ↦
      Optimization.bregmanProxObj Ψ (η • ξ + (1 - ρ) • (fderiv ℝ Ψ α_t - fderiv ℝ Ψ α_bar)) 1
        α_t α + (1 - ρ) * ((fderiv ℝ Ψ α_bar α_bar - Ψ α_bar) - (fderiv ℝ Ψ α_t α_t - Ψ α_t)) :=
  funext fun α ↦ by rw [discountedBregmanObj_def, Optimization.bregmanProxObj_def,
    bregmanDivergence_def, bregmanDivergence_def]; simp only [add_apply, sub_apply, smul_apply,
    smul_eq_mul, map_sub]; ring

theorem hasFDerivWithinAt_discountedBregmanObj {𝒦 : Set E} {Ψ : E → ℝ} {Ψ' : StrongDual ℝ E}
    (ξ : StrongDual ℝ E) (η ρ : ℝ) (α_bar α_t : E) {α : E} (hΨ' : HasFDerivWithinAt Ψ Ψ' 𝒦 α) :
    HasFDerivWithinAt (discountedBregmanObj Ψ ξ η ρ α_bar α_t)
      (η • ξ + (1 - ρ) • (Ψ' - fderiv ℝ Ψ α_bar) + ρ • (Ψ' - fderiv ℝ Ψ α_t)) 𝒦 α := by
  rw [discountedBregmanObj_eq_bregmanProxObj_add]
  convert (Optimization.hasFDerivWithinAt_bregmanProxObj
    (η • ξ + (1 - ρ) • (fderiv ℝ Ψ α_t - fderiv ℝ Ψ α_bar)) 1 α_t hΨ').add_const
    ((1 - ρ) * ((fderiv ℝ Ψ α_bar α_bar - Ψ α_bar) - (fderiv ℝ Ψ α_t α_t - Ψ α_t))) using 1
  ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

theorem hasFDerivAt_discountedBregmanObj {Ψ : E → ℝ} {Ψ' : StrongDual ℝ E} (ξ : StrongDual ℝ E)
    (η ρ : ℝ) (α_bar α_t : E) {α : E} (hΨ' : HasFDerivAt Ψ Ψ' α) :
    HasFDerivAt (discountedBregmanObj Ψ ξ η ρ α_bar α_t)
      (η • ξ + (1 - ρ) • (Ψ' - fderiv ℝ Ψ α_bar) + ρ • (Ψ' - fderiv ℝ Ψ α_t)) α := by
  rw [← hasFDerivWithinAt_univ] at hΨ' ⊢
  exact hasFDerivWithinAt_discountedBregmanObj ξ η ρ α_bar α_t hΨ'

/-- `discountedBregmanObj` inherits `m`-strong convexity from `Ψ` since `(1 - ρ) + ρ = 1`. -/
theorem strongConvexOn_discountedBregmanObj {𝒦 : Set E} {Ψ : E → ℝ} {m : ℝ} (ξ : StrongDual ℝ E)
    (η ρ : ℝ) (α_bar α_t : E) (hΨ : StrongConvexOn 𝒦 m Ψ) :
    StrongConvexOn 𝒦 m (discountedBregmanObj Ψ ξ η ρ α_bar α_t) := by
  rw [discountedBregmanObj_eq_bregmanProxObj_add]
  have hsc := Optimization.strongConvexOn_bregmanProxObj
    (η • ξ + (1 - ρ) • (fderiv ℝ Ψ α_t - fderiv ℝ Ψ α_bar)) α_t hΨ zero_le_one
  rw [one_mul] at hsc; refine ⟨hsc.1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have h := hsc.2 hx₁ hx₂ ha hb hab; dsimp only at h ⊢; simp only [smul_eq_mul] at h ⊢
  have hc : ∀ c : ℝ, c = a * c + b * c := fun c ↦ by rw [← add_mul, hab, one_mul]
  linarith [hc ((1 - ρ) * ((fderiv ℝ Ψ α_bar α_bar - Ψ α_bar) - (fderiv ℝ Ψ α_t α_t - Ψ α_t)))]

theorem convexOn_discountedBregmanObj {𝒦 : Set E} {Ψ : E → ℝ} (ξ : StrongDual ℝ E) (η ρ : ℝ)
    (α_bar α_t : E) (hΨ : ConvexOn ℝ 𝒦 Ψ) :
    ConvexOn ℝ 𝒦 (discountedBregmanObj Ψ ξ η ρ α_bar α_t) :=
  strongConvexOn_zero.mp (strongConvexOn_discountedBregmanObj ξ η ρ α_bar α_t
    (strongConvexOn_zero.mpr hΨ))

theorem discountedBregmanObj_one_eq_mul_bregmanProxObj {Ψ : E → ℝ} (ξ : StrongDual ℝ E) {η : ℝ}
    (hη : η ≠ 0) (α_bar α_t α : E) :
    discountedBregmanObj Ψ ξ η 1 α_bar α_t α = η * Optimization.bregmanProxObj Ψ ξ η⁻¹ α_t α := by
  rw [discountedBregmanObj_def, Optimization.bregmanProxObj_def]
  simp only [sub_self, zero_mul, add_zero, one_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hη]

theorem isMinOn_discountedBregmanObj_one_iff {𝒦 : Set E} {Ψ : E → ℝ} (ξ : StrongDual ℝ E) {η : ℝ}
    (hη : 0 < η) (α_bar α_t α_next : E) :
    IsMinOn (discountedBregmanObj Ψ ξ η 1 α_bar α_t) 𝒦 α_next ↔
      IsMinOn (Optimization.bregmanProxObj Ψ ξ η⁻¹ α_t) 𝒦 α_next := by
  simp only [isMinOn_iff, discountedBregmanObj_one_eq_mul_bregmanProxObj ξ hη.ne' α_bar α_t]
  exact forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ hη

/-- **First-order variational characterization** (`eq::dmd_VI`) of minimizers on `𝒦`. -/
theorem isMinOn_discountedBregmanObj_iff_variational {𝒦 : Set E} {Ψ : E → ℝ}
    {Ψ' : StrongDual ℝ E} {ξ : StrongDual ℝ E} {η ρ : ℝ} {α_bar α_t α_next : E}
    (hΨ : ConvexOn ℝ 𝒦 Ψ) (hα_next : α_next ∈ 𝒦) (hΨ' : HasFDerivWithinAt Ψ Ψ' 𝒦 α_next) :
    IsMinOn (discountedBregmanObj Ψ ξ η ρ α_bar α_t) 𝒦 α_next ↔
      ∀ u ∈ 𝒦, 0 ≤ η * ξ (u - α_next) + (1 - ρ) * (Ψ' - fderiv ℝ Ψ α_bar) (u - α_next) +
        ρ * (Ψ' - fderiv ℝ Ψ α_t) (u - α_next) := by
  have hmin : ∀ (f : E → ℝ) (c : ℝ), IsMinOn (fun α ↦ f α + c) 𝒦 α_next ↔ IsMinOn f 𝒦 α_next :=
    fun _ _ ↦ by simp only [isMinOn_iff, add_le_add_iff_right]
  rw [discountedBregmanObj_eq_bregmanProxObj_add, hmin,
    Optimization.isMinOn_bregmanProxObj_iff_variational hΨ zero_le_one hα_next hΨ']
  refine forall₂_congr fun u _ ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; constructor <;> intro h <;> linarith

theorem dmd_variational_ineq {𝒦 : Set E} {Ψ : E → ℝ} {ξ : StrongDual ℝ E} {η ρ : ℝ}
    {α_bar α_t α_next : E} (hΨ : ConvexOn ℝ 𝒦 Ψ) (hα_next : α_next ∈ 𝒦)
    (hdiff : DifferentiableAt ℝ Ψ α_next)
    (hmin : IsMinOn (discountedBregmanObj Ψ ξ η ρ α_bar α_t) 𝒦 α_next) :
    ∀ u ∈ 𝒦, 0 ≤ η * ξ (u - α_next) + (1 - ρ) * (fderiv ℝ Ψ α_next - fderiv ℝ Ψ α_bar)
      (u - α_next) + ρ * (fderiv ℝ Ψ α_next - fderiv ℝ Ψ α_t) (u - α_next) :=
  (isMinOn_discountedBregmanObj_iff_variational hΨ hα_next
    hdiff.hasFDerivAt.hasFDerivWithinAt).mp hmin

/-- **Interior-link bridge** (`thm:dynamic_regret_dmd`, `prop::discounted_md`). -/
theorem isMinOn_discountedBregmanObj_of_interior_link {k : ℕ} {I : Fin k → Set ℝ}
    {g : Fin k → ℝ → ℝ} (hg : IsC1GainLink I g) {𝒦 : Set (EuclideanSpace ℝ (Fin k))}
    (h𝒦 : 𝒦 ⊆ boxOpen I) {α₀ ϑ_bar α_t gvec : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα_t : α_t ∈ boxOpen I) (η ρ : ℝ) :
    let α_next := vecLink g ((1 - ρ) • ϑ_bar + ρ • vecInvLink g α_t - η • gvec)
    let obj := discountedBregmanObj (linkPotential g α₀) (innerSL ℝ gvec) η ρ
      (vecLink g ϑ_bar) α_t
    IsMinOn obj 𝒦 α_next ∧ ∀ α ∈ 𝒦, α ≠ α_next → obj α_next < obj α := by
  intro α_next obj
  obtain ⟨_, hmin, hstrict, -⟩ := prop_discounted_md hg hα₀ hα_t (ϑ_bar := ϑ_bar) (ξ := gvec) η ρ
  have hobj : obj = fun α ↦ η * ⟪gvec, α⟫_ℝ + (1 - ρ) * bregmanDivergence (linkPotential g α₀) α
      (vecLink g ϑ_bar) + ρ * bregmanDivergence (linkPotential g α₀) α α_t :=
    funext fun α ↦ by dsimp only [obj]; rw [discountedBregmanObj_def, innerSL_apply_apply]
  rw [hobj]; exact ⟨fun α hα ↦ hmin (h𝒦 hα), fun α hα hne ↦ hstrict α (h𝒦 hα) hne⟩

end DiscountedObjective

/-! ### 3. Appendix A.4 four-step proof and Theorem `thm:dynamic_regret_dmd` -/

section DynamicRegretDMD

private lemma mem_iterate_Icc {E : Type*} {𝒦 : Set E} {α : ℕ → E} {N : ℕ} (hα1 : α 1 ∈ 𝒦)
    (hstep : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦) {t : ℕ} (ht : t ∈ Finset.Icc 1 (N + 1)) :
    α t ∈ 𝒦 := by
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp ht).1 with rfl | _; · exact hα1
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  exact hstep k (Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp ht).2; omega⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bregman_step_le_diam {𝒦 : Set E} {Ψ : E → ℝ} (hfin : HasFiniteBregmanDiam Ψ 𝒦)
    {α : ℕ → E} {N t : ℕ} (hα1 : α 1 ∈ 𝒦) (hstep : ∀ s ∈ Finset.Icc 1 N, α (s + 1) ∈ 𝒦)
    (ht : t ∈ Finset.Icc 1 N) : bregmanDivergence Ψ (α (t + 1)) (α t) ≤ bregmanDiam Ψ 𝒦 :=
  bregmanDivergence_le_bregmanDiam hfin (hstep t ht) (mem_iterate_Icc hα1 hstep
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩))

/-- **Step 1 (`eq::dmd_threepoint`)**: variational inequality + Bregman three-point identity. -/
theorem dmd_three_point_ineq {𝒦 : Set E} {Ψ : E → ℝ} {ξ : StrongDual ℝ E} {η ρ : ℝ}
    {α_bar α_t α_next γ : E} (hΨ : ConvexOn ℝ 𝒦 Ψ) (hα_next : α_next ∈ 𝒦) (hγ : γ ∈ 𝒦)
    (hdiff : DifferentiableAt ℝ Ψ α_next)
    (hmin : IsMinOn (discountedBregmanObj Ψ ξ η ρ α_bar α_t) 𝒦 α_next) :
    η * ξ (α_next - γ) ≤ ρ * (bregmanDivergence Ψ γ α_t - bregmanDivergence Ψ γ α_next -
        bregmanDivergence Ψ α_next α_t) + (1 - ρ) * (bregmanDivergence Ψ γ α_bar -
        bregmanDivergence Ψ γ α_next - bregmanDivergence Ψ α_next α_bar) := by
  have hvi := dmd_variational_ineq hΨ hα_next hdiff hmin γ hγ
  have h3p : ∀ c, (fderiv ℝ Ψ α_next - fderiv ℝ Ψ c) (γ - α_next) = bregmanDivergence Ψ γ c -
      bregmanDivergence Ψ γ α_next - bregmanDivergence Ψ α_next c :=
    fun c ↦ by linarith [bregmanDivergence_three_point Ψ γ α_next c]
  rw [h3p α_t, h3p α_bar, show γ - α_next = -(α_next - γ) by abel, map_neg] at hvi; linarith

/-- Fenchel--Young plus strong-convexity curvature bound (`eq::dmd_FY`). -/
theorem dmd_fenchel_young_bregman {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ} {ξ : StrongDual ℝ E}
    {η : ℝ} {α_t α_next : E} (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ)
    (hα_next : α_next ∈ 𝒦) (hα_t : α_t ∈ 𝒦) (hdiff_t : DifferentiableAt ℝ Ψ α_t) :
    η * ξ (α_t - α_next) ≤ η ^ 2 * ‖ξ‖ ^ 2 / (2 * σ_Ψ) + bregmanDivergence Ψ α_next α_t := by
  have hquad := Optimization.bregmanDivergence_ge_half_mul_norm_sq hΨ_sc hα_next hα_t hdiff_t
  have hop : η * ξ (α_t - α_next) ≤ |η| * ‖ξ‖ * ‖α_next - α_t‖ := (le_abs_self _).trans <| by
    rw [abs_mul, ← Real.norm_eq_abs (ξ _), mul_assoc, ← norm_sub_rev α_t]
    exact mul_le_mul_of_nonneg_left (ξ.le_opNorm _) (abs_nonneg _)
  have hfy : |η| * ‖ξ‖ * ‖α_next - α_t‖ - σ_Ψ / 2 * ‖α_next - α_t‖ ^ 2 ≤
      η ^ 2 * ‖ξ‖ ^ 2 / (2 * σ_Ψ) := (le_div_iff₀ (by positivity)).mpr <| by
    nlinarith [sq_nonneg (σ_Ψ * ‖α_next - α_t‖ - |η| * ‖ξ‖), sq_abs η]
  linarith

/-- One-step discounted mirror-descent regret inequality combining the two-centre three-point
inequality, restricted subgradient inequality, and Fenchel--Young Bregman bound. -/
theorem dmd_one_step_ineq {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ} {ℓ : E → ℝ} {ξ : StrongDual ℝ E}
    {η ρ : ℝ} {α_bar α_t α_next γ : E} (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ)
    (hη : 0 < η) (hρ1 : ρ ≤ 1) (hα_bar : α_bar ∈ 𝒦) (hα_t : α_t ∈ 𝒦) (hα_next : α_next ∈ 𝒦)
    (hγ : γ ∈ 𝒦) (hdiff_next : DifferentiableAt ℝ Ψ α_next) (hdiff_t : DifferentiableAt ℝ Ψ α_t)
    (hdiff_bar : DifferentiableAt ℝ Ψ α_bar)
    (hmin : IsMinOn (discountedBregmanObj Ψ ξ η ρ α_bar α_t) 𝒦 α_next)
    (hsub : ξ ∈ restrictedSubdiff 𝒦 ℓ α_t) :
    ℓ α_t - ℓ γ ≤ (ρ / η) * (bregmanDivergence Ψ γ α_t - bregmanDivergence Ψ γ α_next) +
      ((1 - ρ) / η) * bregmanDivergence Ψ γ α_bar +
      ((1 - ρ) / η) * bregmanDivergence Ψ α_next α_t + η * ‖ξ‖ ^ 2 / (2 * σ_Ψ) := by
  have hconv := strongConvexOn_zero.mp (hΨ_sc.mono hσ.le)
  have h3 := dmd_three_point_ineq hconv hα_next hγ hdiff_next hmin
  have hfy := dmd_fenchel_young_bregman hΨ_sc hσ (η := η) (ξ := ξ) hα_next hα_t hdiff_t
  have hmul_lin : η * (ℓ α_t - ℓ γ) ≤ η * ξ (α_next - γ) + η * ξ (α_t - α_next) := by
    have hsg := (mem_restrictedSubdiff_iff hα_t).mp hsub γ hγ
    rw [show γ - α_t = -(α_t - γ) by abel, map_neg] at hsg
    have h1 := mul_le_mul_of_nonneg_left (by linarith : ℓ α_t - ℓ γ ≤ ξ (α_t - γ)) hη.le
    rwa [show α_t - γ = (α_next - γ) + (α_t - α_next) by abel, map_add, mul_add] at h1
  have hb_nn : ∀ {x y : E}, x ∈ 𝒦 → y ∈ 𝒦 → DifferentiableAt ℝ Ψ y →
      0 ≤ bregmanDivergence Ψ x y := fun hx hy hdy ↦ by
    have := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt hy hx
      hdy.hasFDerivAt.hasFDerivWithinAt; rw [bregmanDivergence_def]; linarith
  have hb1 := mul_nonneg (sub_nonneg.mpr hρ1) (hb_nn hγ hα_next hdiff_next)
  have hb2 := mul_nonneg (sub_nonneg.mpr hρ1) (hb_nn hα_next hα_bar hdiff_bar)
  have hdiv := div_le_div_of_nonneg_right (by linarith : η * (ℓ α_t - ℓ γ) ≤
    ρ * (bregmanDivergence Ψ γ α_t - bregmanDivergence Ψ γ α_next) + (1 - ρ) *
    bregmanDivergence Ψ γ α_bar + (1 - ρ) * bregmanDivergence Ψ α_next α_t +
    η ^ 2 * ‖ξ‖ ^ 2 / (2 * σ_Ψ)) hη.le
  rw [mul_div_cancel_left₀ _ hη.ne'] at hdiv; refine hdiv.trans_eq ?_; field_simp [hη.ne']

private lemma weighted_bregman_telescope_eq (B : ℕ → ℕ → ℝ) (w : ℕ → ℝ) :
    ∀ N : ℕ, 1 ≤ N → ∑ t ∈ Finset.Icc 1 N, w t * (B t t - B t (t + 1)) = w 1 * B 1 1 -
      w N * B N (N + 1) + ∑ t ∈ Finset.Icc 2 N, (w (t - 1) * (B t t - B (t - 1) t) +
      (w t - w (t - 1)) * B t t)
  | 0, h => by omega | 1, _ => by simp [Finset.Icc_self]; ring
  | N + 2, _ => by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 2), weighted_bregman_telescope_eq B w (N + 1)
      (by omega), Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 2), Nat.add_sub_cancel]; ring

private lemma weighted_diam_telescope_eq (w : ℕ → ℝ) (Ω : ℝ) :
    ∀ N : ℕ, 1 ≤ N → w 1 * Ω + ∑ t ∈ Finset.Icc 2 N, (w t - w (t - 1)) * Ω = w N * Ω
  | 0, h => by omega | 1, _ => by simp
  | N + 2, _ => by
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 2), Nat.add_sub_cancel, ← add_assoc,
      weighted_diam_telescope_eq w Ω (N + 1) (by omega)]; ring

/-- Telescoping upper bound on the `ρ_t / η_t`-weighted memory-centre Bregman sum over `1..N`. -/
theorem dmd_weighted_telescope_le {𝒦 : Set E} {Ψ : E → ℝ} (hconv : ConvexOn ℝ 𝒦 Ψ)
    (hfin : HasFiniteBregmanDiam Ψ 𝒦) (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x)
    {N : ℕ} (hN : 1 ≤ N) {α γ : ℕ → E} {η ρ : ℕ → ℝ} (hη : ∀ t ∈ Finset.Icc 1 N, 0 < η t)
    (hρ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ ρ t) (hw : MonotoneOn (fun t ↦ ρ t / η t) (Set.Icc 1 N))
    (hα : ∀ t ∈ Finset.Icc 1 (N + 1), α t ∈ 𝒦) (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ρ t / η t) * (bregmanDivergence Ψ (γ t) (α t) -
        bregmanDivergence Ψ (γ t) (α (t + 1))) ≤ ρ N * bregmanDiam Ψ 𝒦 / η N +
      ∑ t ∈ Finset.Icc 2 N, (ρ (t - 1) / η (t - 1)) * bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) := by
  let w : ℕ → ℝ := fun t ↦ ρ t / η t
  let B : ℕ → ℕ → ℝ := fun s t ↦ bregmanDivergence Ψ (γ s) (α t)
  have hm : ∀ s, 1 ≤ s → s ≤ N → s ∈ Finset.Icc 1 N := fun _ h1 h2 ↦ Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hw_nn : ∀ t ∈ Finset.Icc 1 N, 0 ≤ w t := fun t ht ↦ div_nonneg (hρ t ht) (hη t ht).le
  have htermN := mul_nonneg (hw_nn N (hm N hN le_rfl)) (bregmanDivergence_nonneg_of_convexOn hconv
    hdiff (hγ N (hm N hN le_rfl)) (hα (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
  have h1le := mul_le_mul_of_nonneg_left (bregmanDivergence_le_bregmanDiam hfin
    (hγ 1 (hm 1 le_rfl hN)) (hα 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))
    (hw_nn 1 (hm 1 le_rfl hN))
  have hsum_le : ∑ t ∈ Finset.Icc 2 N, (w (t - 1) * (B t t - B (t - 1) t) + (w t - w (t - 1)) *
        B t t) ≤ ∑ t ∈ Finset.Icc 2 N, (w (t - 1) * bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) +
        (w t - w (t - 1)) * bregmanDiam Ψ 𝒦) := Finset.sum_le_sum fun t ht ↦ by
    obtain ⟨_, htN⟩ := Finset.mem_Icc.mp ht
    have ht1 := hm (t - 1) (by omega) (by omega); have htm := hm t (by omega) htN
    have hta : t ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (bregmanDivergence_sub_le_bregmanPathInc
      (bddAbove_bregmanPathInc hfin hconv hdiff (hγ t htm) (hγ (t - 1) ht1)) (hα t hta))
      (hw_nn (t - 1) ht1)) (mul_le_mul_of_nonneg_left (bregmanDivergence_le_bregmanDiam hfin
      (hγ t htm) (hα t hta)) (sub_nonneg.mpr (hw (Finset.mem_Icc.mp ht1)
      (Finset.mem_Icc.mp htm) (Nat.sub_le t 1))))
  have hid := weighted_bregman_telescope_eq B w N hN
  simp_rw [Finset.sum_add_distrib] at hid hsum_le
  change ∑ t ∈ Finset.Icc 1 N, w t * (B t t - B t (t + 1)) ≤ _
  rw [show ρ N * bregmanDiam Ψ 𝒦 / η N = w N * bregmanDiam Ψ 𝒦 by simp only [w]; ring]
  linarith [weighted_diam_telescope_eq w (bregmanDiam Ψ 𝒦) N hN]

private lemma sum_pathInc_weighted_le {𝒦 : Set E} {Ψ : E → ℝ} (hconv : ConvexOn ℝ 𝒦 Ψ)
    (hfin : HasFiniteBregmanDiam Ψ 𝒦) (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ}
    {γ : ℕ → E} (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) {a b : ℕ → ℝ}
    (hab : ∀ t ∈ Finset.Icc 2 N, a t ≤ b t) :
    ∑ t ∈ Finset.Icc 2 N, a t * bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) ≤
      ∑ t ∈ Finset.Icc 2 N, b t * bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) :=
  Finset.sum_le_sum fun t ht ↦ by
    have ht1 := hγ (t - 1) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
      by have := (Finset.mem_Icc.mp ht).2; omega⟩)
    have htt := hγ t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
      (Finset.mem_Icc.mp ht).2⟩)
    exact mul_le_mul_of_nonneg_right (hab t ht)
      (bregmanPathInc_nonneg (bddAbove_bregmanPathInc hfin hconv hdiff htt ht1) hconv hdiff htt ht1)

/-- Reference-gain remainder $\mathcal{B}_N^{\mathrm{ref}}$ in the tight discounted mirror-descent
dynamic-regret bound. -/
def refGainRemainder (Ψ : E → ℝ) (η ρ : ℕ → ℝ) (α_bar : E) (α γ : ℕ → E) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 N, ((1 - ρ t) / η t) *
    (bregmanDivergence Ψ (γ t) α_bar + bregmanDivergence Ψ (α (t + 1)) (α t))

theorem refGainRemainder_def (Ψ : E → ℝ) (η ρ : ℕ → ℝ) (α_bar : E) (α γ : ℕ → E) (N : ℕ) :
    refGainRemainder Ψ η ρ α_bar α γ N = ∑ t ∈ Finset.Icc 1 N, ((1 - ρ t) / η t) *
      (bregmanDivergence Ψ (γ t) α_bar + bregmanDivergence Ψ (α (t + 1)) (α t)) := rfl

@[simp] theorem refGainRemainder_eq_zero_of_rho_one (Ψ : E → ℝ) (η : ℕ → ℝ) (α_bar : E)
    (α γ : ℕ → E) (N : ℕ) : refGainRemainder Ψ η (fun _ ↦ 1) α_bar α γ N = 0 := by
  simp [refGainRemainder_def]

/-- Pathwise tight dynamic-regret bound for two-centre discounted mirror descent over `𝒦 ⊆ E`
with nondecreasing weight schedule `ρ_t / η_t` and reference-gain remainder `refGainRemainder`. -/
theorem dynamic_regret_dmd {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ} (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ)
    (hσ : 0 < σ_Ψ) (hfin : HasFiniteBregmanDiam Ψ 𝒦) (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x)
    {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ → E → ℝ} {α γ : ℕ → E} {ξ : ℕ → StrongDual ℝ E} {η ρ : ℕ → ℝ}
    {α_bar : E} (hη : ∀ t ∈ Finset.Icc 1 N, 0 < η t) (hρ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ ρ t ∧ ρ t ≤ 1)
    (hw : MonotoneOn (fun t ↦ ρ t / η t) (Set.Icc 1 N)) (hα_bar : α_bar ∈ 𝒦) (hα_init : α 1 ∈ 𝒦)
    (hstep : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (discountedBregmanObj Ψ (ξ t) (η t) (ρ t) α_bar (α t)) 𝒦 (α (t + 1)))
    (hsub : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ ρ N * bregmanDiam Ψ 𝒦 / η N +
      ∑ t ∈ Finset.Icc 2 N, (ρ (t - 1) / η (t - 1)) * bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) +
      (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 +
      refGainRemainder Ψ η ρ α_bar α γ N := by
  have hα_mem : ∀ t ∈ Finset.Icc 1 (N + 1), α t ∈ 𝒦 :=
    fun _ ht ↦ mem_iterate_Icc hα_init (fun s hs ↦ (hstep s hs).1) ht
  have hsum : ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ ∑ t ∈ Finset.Icc 1 N, ((ρ t / η t) *
      (bregmanDivergence Ψ (γ t) (α t) - bregmanDivergence Ψ (γ t) (α (t + 1))) + ((1 - ρ t) /
        η t) * (bregmanDivergence Ψ (γ t) α_bar + bregmanDivergence Ψ (α (t + 1)) (α t)) +
      (1 / (2 * σ_Ψ)) * (η t * ‖ξ t‖ ^ 2)) := Finset.sum_le_sum fun t ht ↦ by
    have hta : t ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    exact (dmd_one_step_ineq hΨ_sc hσ (hη t ht) (hρ t ht).2 hα_bar (hα_mem t hta)
      (hstep t ht).1 (hγ t ht) (hdiff _ (hstep t ht).1) (hdiff _ (hα_mem t hta))
      (hdiff _ hα_bar) (hstep t ht).2 (hsub t ht)).trans_eq (by ring)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; rw [refGainRemainder_def]
  linarith [dmd_weighted_telescope_le (strongConvexOn_zero.mp (hΨ_sc.mono hσ.le)) hfin hdiff hN
    hη (fun t ht ↦ (hρ t ht).1) hw hα_mem hγ]

/-- Pathwise dynamic-regret bound for two-centre discounted mirror descent under nonincreasing step
sizes `η_t` and shrinkage penalty `(1 - ρ_t) / η_t`. -/
theorem dynamic_regret_dmd_loose {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hfin : HasFiniteBregmanDiam Ψ 𝒦)
    (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ → E → ℝ}
    {α γ : ℕ → E} {ξ : ℕ → StrongDual ℝ E} {η ρ : ℕ → ℝ} {α_bar : E}
    (hη : ∀ t ∈ Finset.Icc 1 N, 0 < η t) (hη_anti : AntitoneOn η (Set.Icc 1 N))
    (hρ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ ρ t ∧ ρ t ≤ 1)
    (hw : MonotoneOn (fun t ↦ ρ t / η t) (Set.Icc 1 N)) (hα_bar : α_bar ∈ 𝒦) (hα_init : α 1 ∈ 𝒦)
    (hstep : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (discountedBregmanObj Ψ (ξ t) (η t) (ρ t) α_bar (α t)) 𝒦 (α (t + 1)))
    (hsub : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ bregmanDiam Ψ 𝒦 / η N +
      ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t +
      (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 +
      ∑ t ∈ Finset.Icc 1 N, ((1 - ρ t) / η t) * bregmanDivergence Ψ (γ t) α_bar +
      bregmanDiam Ψ 𝒦 * ∑ t ∈ Finset.Icc 1 N, (1 - ρ t) / η t := by
  have htight := dynamic_regret_dmd hΨ_sc hσ hfin hdiff hN hη hρ hw hα_bar hα_init hstep hsub hγ
  have hNm : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have h1 := div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (hρ N hNm).2
    (bregmanDiam_nonneg ⟨α_bar, hα_bar⟩ hfin)).trans_eq (one_mul _)) (hη N hNm).le
  have h2 : ∑ t ∈ Finset.Icc 2 N, (ρ (t - 1) / η (t - 1)) * bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) ≤
      ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t := by
    simp_rw [div_eq_mul_inv (bregmanPathInc Ψ 𝒦 _ _), mul_comm (bregmanPathInc Ψ 𝒦 _ _)]
    refine sum_pathInc_weighted_le (strongConvexOn_zero.mp (hΨ_sc.mono hσ.le)) hfin hdiff hγ
      fun t ht ↦ ?_
    obtain ⟨_, htN⟩ := Finset.mem_Icc.mp ht
    have ht1 : t - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have htm : t ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, htN⟩; rw [div_eq_mul_inv]
    exact ((mul_le_mul_of_nonneg_right (hρ (t - 1) ht1).2 (inv_nonneg.mpr
      (hη (t - 1) ht1).le)).trans_eq (one_mul _)).trans ((inv_le_inv₀ (hη (t - 1) ht1)
        (hη t htm)).mpr (hη_anti (Finset.mem_Icc.mp ht1) (Finset.mem_Icc.mp htm) (Nat.sub_le t 1)))
  have h3 : refGainRemainder Ψ η ρ α_bar α γ N ≤
      ∑ t ∈ Finset.Icc 1 N, ((1 - ρ t) / η t) * bregmanDivergence Ψ (γ t) α_bar +
      bregmanDiam Ψ 𝒦 * ∑ t ∈ Finset.Icc 1 N, (1 - ρ t) / η t := by
    rw [refGainRemainder_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hbd := bregman_step_le_diam hfin hα_init (fun s hs ↦ (hstep s hs).1) ht
    nlinarith [mul_le_mul_of_nonneg_left hbd (div_nonneg (sub_nonneg.mpr (hρ t ht).2) (hη t ht).le)]
  linarith

/-- Specialization of `dynamic_regret_dmd` at unit persistence `ρ_t ≡ 1`, recovering the
projected online mirror-descent dynamic-regret bound. -/
theorem dynamic_regret_dmd_rho_one {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hfin : HasFiniteBregmanDiam Ψ 𝒦)
    (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ → E → ℝ}
    {α γ : ℕ → E} {ξ : ℕ → StrongDual ℝ E} {η : ℕ → ℝ} (hη : ∀ t ∈ Finset.Icc 1 N, 0 < η t)
    (hη_anti : AntitoneOn η (Set.Icc 1 N)) (hα_init : α 1 ∈ 𝒦)
    (hstep : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (ξ t) (η t)⁻¹ (α t)) 𝒦 (α (t + 1)))
    (hsub : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ bregmanDiam Ψ 𝒦 / η N +
      ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / η t +
      (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t‖ ^ 2 := by
  have hw : MonotoneOn (fun t ↦ (1 : ℝ) / η t) (Set.Icc 1 N) := fun a ha b hb hab ↦
    one_div_le_one_div_of_le (hη b (Finset.mem_Icc.mpr hb)) (hη_anti ha hb hab)
  simpa only [sub_self, zero_div, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] using
    dynamic_regret_dmd_loose hΨ_sc hσ hfin hdiff hN hη hη_anti (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
      hw hα_init hα_init (fun t ht ↦ ⟨(hstep t ht).1,
        (isMinOn_discountedBregmanObj_one_iff _ (hη t ht) _ _ _).mpr (hstep t ht).2⟩) hsub hγ

end DynamicRegretDMD

/-! ### 3. Schedule corollaries (`cor::dmd_sqrt`, `cor::dmd_coupled`) -/

section ScheduleCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sqrt_step_antitoneOn (η : ℝ) (hη : 0 < η) (N : ℕ) :
    AntitoneOn (fun t : ℕ ↦ η / Real.sqrt (t : ℝ)) (Set.Icc 1 N) := fun _ ha _ _ hab ↦
  div_le_div_of_nonneg_left hη.le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha.1))
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hab))

private lemma sum_eta_norm_sq_le {N : ℕ} {ξ : ℕ → StrongDual ℝ E} {η σ_Ψ G : ℝ}
    (hσ : 0 < σ_Ψ) (hη : 0 < η) (hξ : ∀ t ∈ Finset.Icc 1 N, ‖ξ t‖ ≤ G) :
    (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, (η / Real.sqrt (t : ℝ)) * ‖ξ t‖ ^ 2 ≤
      (η * G ^ 2 / σ_Ψ) * Real.sqrt (N : ℝ) := by
  have hsum : ∑ t ∈ Finset.Icc 1 N, (η / Real.sqrt (t : ℝ)) * ‖ξ t‖ ^ 2 ≤
      (η * G ^ 2) * ∑ t ∈ Finset.Icc 1 N, (Real.sqrt (t : ℝ))⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    exact (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (ξ t), hξ t ht])
      (hξ t ht)) (div_nonneg hη.le (Real.sqrt_nonneg _))).trans_eq (by rw [div_eq_mul_inv]; ring)
  exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
    (sum_inv_sqrt_le N) (by positivity))) (by positivity : 0 ≤ 1 / (2 * σ_Ψ))).trans_eq
    (by field_simp [hσ.ne'])

/-- Dynamic-regret bound for discounted mirror descent under constant persistence `ρ ∈ [0, 1)`,
square-root step size `η_t = η / √t`, and dual subgradient norm bound `‖ξ t‖ ≤ G`. -/
theorem dynamic_regret_dmd_sqrt {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hfin : HasFiniteBregmanDiam Ψ 𝒦)
    (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ → E → ℝ}
    {α γ : ℕ → E} {ξ : ℕ → StrongDual ℝ E} {η ρ G : ℝ} {α_bar : E} (hη : 0 < η) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hξ : ∀ t ∈ Finset.Icc 1 N, ‖ξ t‖ ≤ G) (hα_bar : α_bar ∈ 𝒦)
    (hα_init : α 1 ∈ 𝒦) (hstep : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (discountedBregmanObj Ψ (ξ t) (η / Real.sqrt (t : ℝ)) ρ α_bar (α t)) 𝒦 (α (t + 1)))
    (hsub : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ ρ * bregmanDiam Ψ 𝒦 * Real.sqrt (N : ℝ) / η +
      (ρ * Real.sqrt (N : ℝ) / η) * bregmanPathVariation Ψ 𝒦 γ N +
      (η * G ^ 2 / σ_Ψ) * Real.sqrt (N : ℝ) + ((1 - ρ) / η) * ∑ t ∈ Finset.Icc 1 N,
        Real.sqrt (t : ℝ) * (bregmanDivergence Ψ (γ t) α_bar + bregmanDiam Ψ 𝒦) := by
  let ηSeq : ℕ → ℝ := fun t ↦ η / Real.sqrt (t : ℝ); let ρSeq : ℕ → ℝ := fun _ ↦ ρ
  have hw : MonotoneOn (fun t ↦ ρSeq t / ηSeq t) (Set.Icc 1 N) := fun a _ b _ hab ↦ by
    simp only [ρSeq, ηSeq, div_div_eq_mul_div]; exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hab)) hρ0) hη.le
  have htight := dynamic_regret_dmd hΨ_sc hσ hfin hdiff hN
    (fun t ht ↦ div_pos hη (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1)))
    (fun _ _ ↦ ⟨hρ0, hρ1.le⟩) hw hα_bar hα_init hstep hsub hγ
  have h2 : ∑ t ∈ Finset.Icc 2 N, (ρSeq (t - 1) / ηSeq (t - 1)) *
        bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) ≤
      (ρ * Real.sqrt (N : ℝ) / η) * bregmanPathVariation Ψ 𝒦 γ N := by
    rw [bregmanPathVariation_def, Finset.mul_sum]; refine sum_pathInc_weighted_le
      (strongConvexOn_zero.mp (hΨ_sc.mono hσ.le)) hfin hdiff hγ fun t ht ↦ ?_
    obtain ⟨_, htN⟩ := Finset.mem_Icc.mp ht
    exact (hw ⟨by omega, by omega⟩ ⟨hN, le_rfl⟩ (by omega)).trans_eq
      (by simp only [ρSeq, ηSeq, div_div_eq_mul_div])
  have h4 : refGainRemainder Ψ ηSeq ρSeq α_bar α γ N ≤ ((1 - ρ) / η) * ∑ t ∈ Finset.Icc 1 N,
        Real.sqrt (t : ℝ) * (bregmanDivergence Ψ (γ t) α_bar + bregmanDiam Ψ 𝒦) := by
    rw [refGainRemainder_def, Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [show (1 - ρSeq t) / ηSeq t = ((1 - ρ) / η) * Real.sqrt (t : ℝ) by
      simp only [ρSeq, ηSeq, div_div_eq_mul_div]; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (bregman_step_le_diam hfin hα_init (fun s hs ↦ (hstep s hs).1) ht)) (Real.sqrt_nonneg _))
      (div_nonneg (sub_nonneg.mpr hρ1.le) hη.le)
  simp only [ρSeq, ηSeq, div_div_eq_mul_div] at htight h2 h4
  linarith [sum_eta_norm_sq_le hσ hη hξ]

private lemma coupled_schedule_props {η κ : ℝ} (hη : 0 < η) (hκ : 0 ≤ κ) (hκη : κ * η ≤ 1)
    (N : ℕ) : let ηSeq : ℕ → ℝ := fun t ↦ η / Real.sqrt (t : ℝ)
    let ρSeq : ℕ → ℝ := fun t ↦ 1 - κ * (η / Real.sqrt (t : ℝ))
    (∀ t ∈ Finset.Icc 1 N, 0 < ηSeq t) ∧ (∀ t ∈ Finset.Icc 1 N, 0 ≤ ρSeq t ∧ ρSeq t ≤ 1) ∧
    MonotoneOn (fun t ↦ ρSeq t / ηSeq t) (Set.Icc 1 N) ∧
    (∀ t ∈ Finset.Icc 1 N, (1 - ρSeq t) / ηSeq t = κ) := by
  intro ηSeq ρSeq
  have hη_pos : ∀ t ∈ Finset.Icc 1 N, 0 < ηSeq t := fun t ht ↦
    div_pos hη (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1))
  refine ⟨hη_pos, fun t ht ↦ ?_, fun a ha b hb hab ↦ ?_, fun t ht ↦ ?_⟩
  · have hle : κ * ηSeq t ≤ 1 := (mul_le_mul_of_nonneg_left (div_le_self hη.le
      (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Finset.mem_Icc.mp ht).1))) hκ).trans hκη
    have hnn := mul_nonneg hκ (hη_pos t ht).le
    dsimp only [ρSeq, ηSeq] at hle hnn ⊢; exact ⟨by linarith, by linarith⟩
  · have heq : ∀ s ∈ Set.Icc 1 N, ρSeq s / ηSeq s = (ηSeq s)⁻¹ - κ := fun s hs ↦ by
      have hp := hη_pos s (Finset.mem_Icc.mpr hs)
      dsimp only [ρSeq, ηSeq] at hp ⊢; rw [sub_div, one_div, mul_div_cancel_right₀ _ hp.ne']
    dsimp only; rw [heq a ha, heq b hb]; exact sub_le_sub_right (inv_anti₀
      (hη_pos b (Finset.mem_Icc.mpr hb)) (sqrt_step_antitoneOn η hη N ha hb hab)) κ
  · dsimp only [ρSeq, ηSeq]; rw [sub_sub_cancel, mul_div_cancel_right₀ _ (hη_pos t ht).ne']

/-- Finite-horizon cumulative and average dynamic-regret bounds for discounted mirror descent under
the coupled schedule `η_t = η / √t` and `ρ_t = 1 - κ * η_t` (`0 ≤ κ`, `κ * η ≤ 1`). -/
theorem dynamic_regret_dmd_coupled {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hfin : HasFiniteBregmanDiam Ψ 𝒦)
    (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ → E → ℝ}
    {α γ : ℕ → E} {ξ : ℕ → StrongDual ℝ E} {η κ G : ℝ} {α_bar : E} (hη : 0 < η) (hκ : 0 ≤ κ)
    (hκη : κ * η ≤ 1) (hξ : ∀ t ∈ Finset.Icc 1 N, ‖ξ t‖ ≤ G) (hα_bar : α_bar ∈ 𝒦)
    (hα_init : α 1 ∈ 𝒦) (hstep : ∀ t ∈ Finset.Icc 1 N, α (t + 1) ∈ 𝒦 ∧
      IsMinOn (discountedBregmanObj Ψ (ξ t) (η / Real.sqrt (t : ℝ))
        (1 - κ * (η / Real.sqrt (t : ℝ))) α_bar (α t)) 𝒦 (α (t + 1)))
    (hsub : ∀ t ∈ Finset.Icc 1 N, ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hγ : ∀ t ∈ Finset.Icc 1 N, γ t ∈ 𝒦) :
    (∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ bregmanDiam Ψ 𝒦 * Real.sqrt (N : ℝ) / η +
      (Real.sqrt (N : ℝ) / η) * bregmanPathVariation Ψ 𝒦 γ N +
      (η * G ^ 2 / σ_Ψ) * Real.sqrt (N : ℝ) +
      κ * ∑ t ∈ Finset.Icc 1 N, bregmanDivergence Ψ (γ t) α_bar +
      κ * (N : ℝ) * bregmanDiam Ψ 𝒦) ∧
    ((N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤
      bregmanDiam Ψ 𝒦 / (η * Real.sqrt (N : ℝ)) +
      bregmanPathVariation Ψ 𝒦 γ N / (η * Real.sqrt (N : ℝ)) +
      η * G ^ 2 / (σ_Ψ * Real.sqrt (N : ℝ)) + κ * (bregmanDiam Ψ 𝒦 +
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, bregmanDivergence Ψ (γ t) α_bar)) := by
  let ηSeq : ℕ → ℝ := fun t ↦ η / Real.sqrt (t : ℝ)
  let ρSeq : ℕ → ℝ := fun t ↦ 1 - κ * (η / Real.sqrt (t : ℝ))
  obtain ⟨hη_pos, hρ_mem, hw, hκ_eq⟩ := coupled_schedule_props hη hκ hκη N
  have hloose := dynamic_regret_dmd_loose hΨ_sc hσ hfin hdiff hN hη_pos
    (sqrt_step_antitoneOn η hη N) hρ_mem hw hα_bar hα_init hstep hsub hγ
  have h2 : ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t) (γ (t - 1)) / ηSeq t ≤
      (Real.sqrt (N : ℝ) / η) * bregmanPathVariation Ψ 𝒦 γ N := by
    rw [bregmanPathVariation_def, Finset.mul_sum]; simp_rw [div_eq_mul_inv (bregmanPathInc Ψ 𝒦 _ _),
      mul_comm (bregmanPathInc Ψ 𝒦 _ _)]
    refine sum_pathInc_weighted_le (strongConvexOn_zero.mp (hΨ_sc.mono hσ.le)) hfin hdiff hγ
      fun t ht ↦ ?_
    simpa only [ηSeq, inv_div] using div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2)) hη.le
  have h4 : ∑ t ∈ Finset.Icc 1 N, ((1 - ρSeq t) / ηSeq t) * bregmanDivergence Ψ (γ t) α_bar =
      κ * ∑ t ∈ Finset.Icc 1 N, bregmanDivergence Ψ (γ t) α_bar := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t ht ↦ by rw [hκ_eq t ht]
  have h5 : bregmanDiam Ψ 𝒦 * ∑ t ∈ Finset.Icc 1 N, (1 - ρSeq t) / ηSeq t =
      κ * (N : ℝ) * bregmanDiam Ψ 𝒦 := by
    rw [Finset.sum_congr rfl fun t ht ↦ hκ_eq t ht, Finset.sum_const, Nat.card_Icc,
      show N + 1 - 1 = N by omega, nsmul_eq_mul]; ring
  dsimp only [ηSeq, ρSeq] at hloose h2 h4 h5; rw [div_div_eq_mul_div] at hloose
  have hsum : ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t)) ≤ bregmanDiam Ψ 𝒦 * Real.sqrt N / η +
      (Real.sqrt N / η) * bregmanPathVariation Ψ 𝒦 γ N +
      (η * G ^ 2 / σ_Ψ) * Real.sqrt N + κ * ∑ t ∈ Finset.Icc 1 N, bregmanDivergence Ψ (γ t) α_bar +
      κ * N * bregmanDiam Ψ 𝒦 := by linarith [sum_eta_norm_sq_le hσ hη hξ]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨hsum, (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)).trans_eq ?_⟩
  field_simp [hNpos.ne', hη.ne', hσ.ne', (Real.sqrt_pos.mpr hNpos).ne']
  rw [mul_add, mul_add, ← mul_assoc, Real.mul_self_sqrt hNpos.le]; ring

private lemma tendsto_const_div_mul_sqrt_atTop (c d : ℝ) :
    Tendsto (fun N : ℕ ↦ c / (d * Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ let ⟨K, hK⟩ := exists_nat_ge (max b 0); ⟨K ^ 2, fun N hN ↦
      ((le_max_left b 0).trans hK).trans <| (Real.sqrt_sq (Nat.cast_nonneg K)).symm.trans_le
        (Real.sqrt_le_sqrt (by exact_mod_cast hN))⟩
  simpa [mul_zero] using ((tendsto_const_nhds (x := c / d)).mul
    (tendsto_inv_atTop_zero.comp hsqrt)).congr fun N ↦ by dsimp; ring

/-- Asymptotic `EReal`-valued `Filter.limsup` and eventual upper bound on time-averaged dynamic
regret under the coupled schedule `η_t = η / √t`, `ρ_t = 1 - κ * η_t`, when
`bregmanPathVariation Ψ 𝒦 γ N / √N → 0` and the average reference Bregman divergence converges to
`Bbar`. -/
theorem limsup_avg_regret_dmd_coupled {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hfin : HasFiniteBregmanDiam Ψ 𝒦)
    (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {ℓ : ℕ → E → ℝ} {α γ : ℕ → E}
    {ξ : ℕ → StrongDual ℝ E} {η κ G Bbar : ℝ} {α_bar : E} (hη : 0 < η) (hκ : 0 ≤ κ)
    (hκη : κ * η ≤ 1) (hξ : ∀ t : ℕ, 1 ≤ t → ‖ξ t‖ ≤ G) (hα_bar : α_bar ∈ 𝒦)
    (hα_init : α 1 ∈ 𝒦) (hstep : ∀ t : ℕ, 1 ≤ t → α (t + 1) ∈ 𝒦 ∧
      IsMinOn (discountedBregmanObj Ψ (ξ t) (η / Real.sqrt (t : ℝ))
        (1 - κ * (η / Real.sqrt (t : ℝ))) α_bar (α t)) 𝒦 (α (t + 1)))
    (hsub : ∀ t : ℕ, 1 ≤ t → ξ t ∈ restrictedSubdiff 𝒦 (ℓ t) (α t))
    (hγ : ∀ t : ℕ, 1 ≤ t → γ t ∈ 𝒦)
    (hV : Tendsto (fun N : ℕ ↦ bregmanPathVariation Ψ 𝒦 γ N / Real.sqrt (N : ℝ)) atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, bregmanDivergence Ψ (γ t) α_bar)
      atTop (𝓝 Bbar)) :
    Filter.limsup
        (fun N : ℕ ↦
          (((N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℕ) N, (ℓ t (α t) - ℓ t (γ t)) : ℝ) : EReal))
        Filter.atTop ≤ ((κ * (bregmanDiam Ψ 𝒦 + Bbar) : ℝ) : EReal) ∧
      ∀ (ε : ℝ), 0 < ε → ∀ᶠ (N : ℕ) in Filter.atTop,
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℕ) N, (ℓ t (α t) - ℓ t (γ t)) ≤
          κ * (bregmanDiam Ψ 𝒦 + Bbar) + ε := by
  let u : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, (ℓ t (α t) - ℓ t (γ t))
  let v : ℕ → ℝ := fun N ↦ bregmanDiam Ψ 𝒦 / (η * Real.sqrt (N : ℝ)) +
    bregmanPathVariation Ψ 𝒦 γ N / (η * Real.sqrt (N : ℝ)) +
    η * G ^ 2 / (σ_Ψ * Real.sqrt (N : ℝ)) +
    κ * (bregmanDiam Ψ 𝒦 + (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, bregmanDivergence Ψ (γ t) α_bar)
  have hev : ∀ᶠ N in atTop, u N ≤ v N := (eventually_ge_atTop 1).mono fun N hN ↦
    (dynamic_regret_dmd_coupled hΨ_sc hσ hfin hdiff hN hη hκ hκη
      (fun t ht ↦ hξ t (Finset.mem_Icc.mp ht).1) hα_bar hα_init
      (fun t ht ↦ hstep t (Finset.mem_Icc.mp ht).1) (fun t ht ↦ hsub t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hγ t (Finset.mem_Icc.mp ht).1)).2
  have hv2 : Tendsto (fun N : ℕ ↦ bregmanPathVariation Ψ 𝒦 γ N / (η * Real.sqrt (N : ℝ)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_const_nhds (x := η⁻¹)).mul hV).congr fun N ↦ by ring
  have hv : Tendsto v atTop (𝓝 (κ * (bregmanDiam Ψ 𝒦 + Bbar))) := by
    simpa only [zero_add] using (((tendsto_const_div_mul_sqrt_atTop _ η).add hv2).add
      (tendsto_const_div_mul_sqrt_atTop _ σ_Ψ)).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.add hB))
  have hv_ereal : Tendsto (fun N ↦ (v N : EReal)) atTop
      (𝓝 ((κ * (bregmanDiam Ψ 𝒦 + Bbar) : ℝ) : EReal)) := EReal.tendsto_coe.mpr hv
  have hev_ereal : ∀ᶠ N in atTop, (u N : EReal) ≤ (v N : EReal) :=
    hev.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h
  refine ⟨(Filter.limsup_le_limsup hev_ereal).trans_eq hv_ereal.limsup_eq, fun ε hε ↦ ?_⟩
  have hv_lt : ∀ᶠ N in atTop, v N < κ * (bregmanDiam Ψ 𝒦 + Bbar) + ε :=
    hv.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, hv_lt] with N h1 h2
  exact h1.trans h2.le

end ScheduleCorollaries

/-! ### 4. Expectation DMD bound -/

section ExpectedDynamicRegretDMD

/-- Expected dynamic-regret bound for two-centre discounted mirror descent with deterministic
schedules `(η_t, ρ_t)` obtained via the tower property of conditional expectation. -/
theorem expected_dynamic_regret_dmd {Ω E : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℤ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒦 : Set E} {Ψ : E → ℝ} {σ_Ψ : ℝ} (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ)
    (hfin : HasFiniteBregmanDiam Ψ 𝒦) (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ}
    (hN : 1 ≤ N) {L_next J : ℕ → Ω → E → ℝ} {α γ : ℕ → Ω → E} {ξ : ℕ → Ω → StrongDual ℝ E}
    {η ρ : ℕ → ℝ} {α_bar : E} (hη : ∀ t ∈ Finset.Icc 1 N, 0 < η t)
    (hη_anti : AntitoneOn η (Set.Icc 1 N)) (hρ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ ρ t ∧ ρ t ≤ 1)
    (hw : MonotoneOn (fun t ↦ ρ t / η t) (Set.Icc 1 N)) (hα_bar : α_bar ∈ 𝒦)
    (hpath : ∀ᵐ ω ∂P, α 1 ω ∈ 𝒦 ∧ (∀ t ∈ Finset.Icc 1 N, α (t + 1) ω ∈ 𝒦 ∧
        IsMinOn (discountedBregmanObj Ψ (ξ t ω) (η t) (ρ t) α_bar (α t ω)) 𝒦 (α (t + 1) ω)) ∧
      (∀ t ∈ Finset.Icc 1 N, ξ t ω ∈ restrictedSubdiff 𝒦 (L_next t ω) (α t ω)) ∧
      (∀ t ∈ Finset.Icc 1 N, γ t ω ∈ 𝒦))
    (hJα : ∀ t ∈ Finset.Icc 1 N,
      (fun ω ↦ J t ω (α t ω)) =ᵐ[P] P[fun ω' ↦ L_next t ω' (α t ω') | ℱ (t : ℤ)])
    (hJγ : ∀ t ∈ Finset.Icc 1 N,
      (fun ω ↦ J t ω (γ t ω)) =ᵐ[P] P[fun ω' ↦ L_next t ω' (γ t ω') | ℱ (t : ℤ)])
    (hLα_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ L_next t ω (α t ω)) P)
    (hLγ_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ L_next t ω (γ t ω)) P)
    (hinc_int : ∀ t ∈ Finset.Icc 2 N,
      Integrable (fun ω ↦ bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω)) P)
    (hBbar_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ bregmanDivergence Ψ (γ t ω) α_bar) P)
    (hξ_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) P) :
    ∑ t ∈ Finset.Icc 1 N, ∫ ω, (J t ω (α t ω) - J t ω (γ t ω)) ∂P ≤ bregmanDiam Ψ 𝒦 / η N +
      ∑ t ∈ Finset.Icc 2 N, (∫ ω, bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω) ∂P) / η t +
      (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * (∫ ω, ‖ξ t ω‖ ^ 2 ∂P) +
      ∑ t ∈ Finset.Icc 1 N, ((1 - ρ t) / η t) * ∫ ω, bregmanDivergence Ψ (γ t ω) α_bar ∂P +
      bregmanDiam Ψ 𝒦 * ∑ t ∈ Finset.Icc 1 N, (1 - ρ t) / η t := by
  let c0 : ℝ := bregmanDiam Ψ 𝒦 / η N + bregmanDiam Ψ 𝒦 * ∑ t ∈ Finset.Icc 1 N, (1 - ρ t) / η t
  let f1 : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 2 N, bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω) / η t
  let f2 : Ω → ℝ := fun ω ↦ (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t * ‖ξ t ω‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦
    ∑ t ∈ Finset.Icc 1 N, ((1 - ρ t) / η t) * bregmanDivergence Ψ (γ t ω) α_bar
  have hi1 : Integrable f1 P := integrable_finsetSum _ fun t ht ↦ (hinc_int t ht).div_const _
  have hi2 : Integrable f2 P :=
    (integrable_finsetSum _ fun t ht ↦ (hξ_int t ht).const_mul _).const_mul _
  have hi3 : Integrable f3 P := integrable_finsetSum _ fun t ht ↦ (hBbar_int t ht).const_mul _
  have hint : ∫ ω, (∑ t ∈ Finset.Icc 1 N, (L_next t ω (α t ω) - L_next t ω (γ t ω))) ∂P ≤
      ∫ ω, c0 + f1 ω + f2 ω + f3 ω ∂P := integral_mono_ae
    (integrable_finsetSum _ fun t ht ↦ (hLα_int t ht).sub (hLγ_int t ht))
    ((((integrable_const c0).add hi1).add hi2).add hi3) (hpath.mono fun ω ⟨h1, h2, h3, h4⟩ ↦
      (dynamic_regret_dmd_loose hΨ_sc hσ hfin hdiff hN hη hη_anti hρ hw hα_bar h1 h2 h3 h4).trans_eq
        (by dsimp only [c0, f1, f2, f3]; ring))
  have hlhs : ∫ ω, (∑ t ∈ Finset.Icc 1 N, (L_next t ω (α t ω) - L_next t ω (γ t ω))) ∂P =
      ∑ t ∈ Finset.Icc 1 N, ∫ ω, (J t ω (α t ω) - J t ω (γ t ω)) ∂P := by
    rw [integral_finsetSum _ (f := fun t ω ↦ L_next t ω (α t ω) - L_next t ω (γ t ω))
      fun t ht ↦ (hLα_int t ht).sub (hLγ_int t ht)]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [integral_sub (hLα_int t ht) (hLγ_int t ht),
      integral_sub (integrable_condExp.congr (hJα t ht).symm)
        (integrable_condExp.congr (hJγ t ht).symm), integral_congr_ae (hJα t ht),
      integral_congr_ae (hJγ t ht), integral_condExp (ℱ.le (t : ℤ)),
      integral_condExp (ℱ.le (t : ℤ))]
  rw [integral_add (f := fun ω ↦ c0 + f1 ω + f2 ω) (((integrable_const c0).add hi1).add hi2) hi3,
    integral_add (f := fun ω ↦ c0 + f1 ω) ((integrable_const c0).add hi1) hi2,
    integral_add (f := fun _ ↦ c0) (integrable_const c0) hi1, integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
  dsimp only [c0, f1, f2, f3] at hint
  rw [integral_finsetSum _ fun t ht ↦ (hinc_int t ht).div_const _, integral_const_mul,
    integral_finsetSum _ fun t ht ↦ (hξ_int t ht).const_mul _,
    integral_finsetSum _ fun t ht ↦ (hBbar_int t ht).const_mul _] at hint
  simp_rw [integral_div, integral_const_mul] at hint; linarith

/-- Expected dynamic-regret bound for discounted mirror descent specialized to `condLossVersion` on
a standard Borel space `Ω`. -/
theorem expected_dynamic_regret_dmd_condLossVersion {Ω 𝒴 : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : ℕ → Ω → 𝒴)
    (b : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (H : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ)
    {𝒦 : Set (EuclideanSpace ℝ (Fin k))} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} {σ_Ψ : ℝ}
    (hΨ_sc : StrongConvexOn 𝒦 σ_Ψ Ψ) (hσ : 0 < σ_Ψ) (hfin : HasFiniteBregmanDiam Ψ 𝒦)
    (hdiff : ∀ x ∈ 𝒦, DifferentiableAt ℝ Ψ x) {N : ℕ} (hN : 1 ≤ N)
    {α γ : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {ξ : ℕ → Ω → StrongDual ℝ (EuclideanSpace ℝ (Fin k))}
    {η ρ : ℕ → ℝ} {α_bar : EuclideanSpace ℝ (Fin k)} (hη : ∀ t ∈ Finset.Icc 1 N, 0 < η t)
    (hη_anti : AntitoneOn η (Set.Icc 1 N)) (hρ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ ρ t ∧ ρ t ≤ 1)
    (hw : MonotoneOn (fun t ↦ ρ t / η t) (Set.Icc 1 N)) (hα_bar : α_bar ∈ 𝒦)
    (hb : ∀ t ∈ Finset.Icc 1 N, Measurable[ℱ (t : ℤ)] (b t))
    (hH : ∀ t ∈ Finset.Icc 1 N, Measurable[ℱ (t : ℤ)] (H t))
    (hα_meas : ∀ t ∈ Finset.Icc 1 N, Measurable[ℱ (t : ℤ)] (α t))
    (hγ_meas : ∀ t ∈ Finset.Icc 1 N, Measurable[ℱ (t : ℤ)] (γ t))
    (hpath : ∀ᵐ ω ∂P, α 1 ω ∈ 𝒦 ∧ (∀ t ∈ Finset.Icc 1 N, α (t + 1) ω ∈ 𝒦 ∧
        IsMinOn (discountedBregmanObj Ψ (ξ t ω) (η t) (ρ t) α_bar (α t ω)) 𝒦 (α (t + 1) ω)) ∧
      (∀ t ∈ Finset.Icc 1 N, ξ t ω ∈
        restrictedSubdiff 𝒦 (realizedLoss p (yNext (t + 1) ω) (b t ω) (H t ω)) (α t ω)) ∧
      (∀ t ∈ Finset.Icc 1 N, γ t ω ∈ 𝒦))
    (hLα_int : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ realizedLoss p (yNext (t + 1) ω) (b t ω) (H t ω) (α t ω)) P)
    (hLγ_int : ∀ t ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ realizedLoss p (yNext (t + 1) ω) (b t ω) (H t ω) (γ t ω)) P)
    (hinc_int : ∀ t ∈ Finset.Icc 2 N,
      Integrable (fun ω ↦ bregmanPathInc Ψ 𝒦 (γ t ω) (γ (t - 1) ω)) P)
    (hBbar_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ bregmanDivergence Ψ (γ t ω) α_bar) P)
    (hξ_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) P) :
    ∑ t ∈ Finset.Icc 1 N, ∫ ω,
        (condLossVersion ℱ P p (yNext (t + 1)) (b t) (H t) (t : ℤ) ω (α t ω) -
          condLossVersion ℱ P p (yNext (t + 1)) (b t) (H t) (t : ℤ) ω (γ t ω)) ∂P ≤
      bregmanDiam Ψ 𝒦 / η N + ∑ t ∈ Finset.Icc 2 N, (∫ ω, bregmanPathInc Ψ 𝒦 (γ t ω)
        (γ (t - 1) ω) ∂P) / η t + (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 N, η t *
        (∫ ω, ‖ξ t ω‖ ^ 2 ∂P) + ∑ t ∈ Finset.Icc 1 N, ((1 - ρ t) / η t) *
        ∫ ω, bregmanDivergence Ψ (γ t ω) α_bar ∂P + bregmanDiam Ψ 𝒦 *
        ∑ t ∈ Finset.Icc 1 N, (1 - ρ t) / η t :=
  expected_dynamic_regret_dmd ℱ P hΨ_sc hσ hfin hdiff hN hη hη_anti hρ hw hα_bar hpath
    (fun t ht ↦ condLossVersion_ae_eq_condExp ℱ P p (yNext (t + 1)) (t : ℤ)
      (hb t ht) (hH t ht) (hα_meas t ht) (hLα_int t ht))
    (fun t ht ↦ condLossVersion_ae_eq_condExp ℱ P p (yNext (t + 1)) (t : ℤ)
      (hb t ht) (hH t ht) (hγ_meas t ht) (hLγ_int t ht))
    hLα_int hLγ_int hinc_int hBbar_int hξ_int

end ExpectedDynamicRegretDMD

end

end Papers.arxiv_2608_09218
