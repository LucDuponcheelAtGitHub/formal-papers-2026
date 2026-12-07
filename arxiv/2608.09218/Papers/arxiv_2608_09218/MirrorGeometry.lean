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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Mirror Geometry of Adaptive Gains

Formalization of Section 4 and Appendix A.3 of Lillo, Livieri, and Palmari (arXiv:2608.09218v4),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Bregman divergence & mirror optimality (`eq::Bregman`, `eq::stepMD`):
  `bregmanDivergence_eq_sub_inner_gradient`, `existsUnique_isMinOn_md_of_strictConvexOn`,
  `isMinOn_bregmanProxObj_iff_grad_eq`, `isMinOn_bregmanProxObj_iff_grad_eq_of_subset`,
  `bregmanProx_eq_of_grad_eq`.
- Componentwise `C^1` gain link (`ass::link`): `boxOpen`, `IsC1GainLink`, `invCoord`, `vecLink`,
  `vecInvLink`, `hasDerivAt_invCoord`, `continuousOn_deriv_invCoord`.
- Potential, diagonal Hessian & strict convexity (`eq::phi_g`, `eq::Hessian`): `linkPotential`,
  `linkPotential_base_shift`, `hasFDerivAt_linkPotential`, `gradient_linkPotential`,
  `hasDerivAt_deriv_coordPotential`, `hasDerivAt_gradient_linkPotential_coord`,
  `strictConvexOn_linkPotential`.
- Discounted MD (`prop::discounted_md`, `eq::update`): `prop_discounted_md`,
  `eq_update_interior_md`.
- `C^2` Taylor mobility, persistence & aGAS (`eq::mobility`, `eq::recursionpersistence`..`4`,
  `rem::agas`): `localMobility`, `taylor_localMobility_eq`, `taylor_localMobility_compact_bound`,
  `taylor_localMobility_fixed_dir_bound`, `recursion_persistence_centred`,
  `recursion_persistence_expansion`, `recursion_persistence_expansion_one_based`,
  `recursion_persistence_intercept`, `recursion_persistence_shrinkage`,
  `coupled_schedule_shrinkage`, `agas_eq_discounted_md_scaled`, `agas_composite_schedule`,
  `expLink`, `isC1GainLink_expLink`, `linkPotential_expLink`.

## Source correspondence

- Section 4 (`eq::Bregman`, `eq::stepMD`, `ass::link`, `eq::phi_g`, `eq::Hessian`, `eq::update`,
  `remarkdue`, `prop::discounted_md`, `eq::objective_gas`, `eq::mobility`,
  `eq::recursionpersistence`..`eq::recursionpersistence4`, `rem::agas`) and Appendix A.3
  (`app::proof_discounted_md`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Bregman divergence and interior first-order mirror-descent optimality -/

section MirrorOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence and uniqueness of the projected mirror-descent minimizer (`eq::stepMD`) on a
nonempty compact convex set for any continuous strictly convex potential `Ψ`. -/
theorem existsUnique_isMinOn_md_of_strictConvexOn {𝒦 : Set H} {Ψ : H → ℝ} {β xi : H} {η : ℝ}
    (h𝒦_comp : IsCompact 𝒦) (h𝒦_ne : 𝒦.Nonempty) (hΨ_cont : ContinuousOn Ψ 𝒦)
    (hΨ_sc : StrictConvexOn ℝ 𝒦 Ψ) (hη : 0 < η) :
    ∃! αStar, αStar ∈ 𝒦 ∧
      IsMinOn (Optimization.bregmanProxObj Ψ (innerSL ℝ xi) η⁻¹ β) 𝒦 αStar := by
  let obj := Optimization.bregmanProxObj Ψ (innerSL ℝ xi) η⁻¹ β
  obtain ⟨αStar, hαStar, hmin⟩ :=
    h𝒦_comp.exists_isMinOn h𝒦_ne (Optimization.continuousOn_bregmanProxObj _ η⁻¹ β hΨ_cont)
  refine ⟨αStar, ⟨hαStar, hmin⟩, fun α ⟨hα, hmin_α⟩ ↦ ?_⟩
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hΨ_lt := hΨ_sc.2 hα hαStar hne hhalf hhalf (by norm_num)
  have hmem := hΨ_sc.1 hα hαStar hhalf.le hhalf.le (by norm_num)
  have hobj_lt : obj ((1 / 2 : ℝ) • α + (1 / 2 : ℝ) • αStar) <
      (1 / 2 : ℝ) * obj α + (1 / 2 : ℝ) * obj αStar := by
    simp only [obj, Optimization.bregmanProxObj_def, bregmanDivergence_def, map_add, map_smul,
      smul_eq_mul, map_sub] at hΨ_lt ⊢
    have hη_lt := mul_lt_mul_of_pos_left hΨ_lt (inv_pos.mpr hη); linarith
  have h1 : obj αStar ≤ obj ((1 / 2 : ℝ) • α + (1 / 2 : ℝ) • αStar) := hmin hmem
  have h2 : obj αStar ≤ obj α := hmin hα; have h3 : obj α ≤ obj αStar := hmin_α hαStar; linarith

variable [CompleteSpace H]

/-- Inner-product representation of `bregmanDivergence` via `gradient` (`eq::Bregman`). -/
theorem bregmanDivergence_eq_sub_inner_gradient (Ψ : H → ℝ) (α β : H) :
    bregmanDivergence Ψ α β = Ψ α - Ψ β - ⟪gradient Ψ β, α - β⟫_ℝ := by
  rw [bregmanDivergence_def, inner_gradient_left]

/-- **Interior first-order optimality for projected mirror descent**: for `Ψ` convex on `𝒦`,
differentiable at `xStar ∈ interior 𝒦`, and `0 < η`, `xStar` minimizes
`bregmanProxObj Ψ (innerSL ℝ xi) η⁻¹ β` on `𝒦` iff `gradient Ψ xStar = gradient Ψ β - η • xi`. -/
theorem isMinOn_bregmanProxObj_iff_grad_eq {𝒦 : Set H} {Ψ : H → ℝ} {β xi xStar : H} {η : ℝ}
    (hΨ : ConvexOn ℝ 𝒦 Ψ) (hxStar : xStar ∈ interior 𝒦)
    (hdiff : DifferentiableAt ℝ Ψ xStar) (hη : 0 < η) :
    IsMinOn (Optimization.bregmanProxObj Ψ (innerSL ℝ xi) η⁻¹ β) 𝒦 xStar ↔
      gradient Ψ xStar = gradient Ψ β - η • xi := by
  have hclm : innerSL ℝ xi + η⁻¹ • (fderiv ℝ Ψ xStar - fderiv ℝ Ψ β) =
      innerSL ℝ (xi + η⁻¹ • (gradient Ψ xStar - gradient Ψ β)) := by
    ext w; simp only [add_apply, smul_apply, sub_apply, innerSL_apply_apply, inner_gradient_left,
      smul_eq_mul, inner_add_left, inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial]
  have hzero_iff : xi + η⁻¹ • (gradient Ψ xStar - gradient Ψ β) = 0 ↔
      gradient Ψ xStar = gradient Ψ β - η • xi := by
    constructor <;> intro h
    · have hmul : η • xi + (gradient Ψ xStar - gradient Ψ β) = 0 := by
        simpa [smul_add, smul_smul, mul_inv_cancel₀ hη.ne'] using congrArg (η • ·) h
      rw [← sub_eq_zero, show gradient Ψ xStar - (gradient Ψ β - η • xi) =
        η • xi + (gradient Ψ xStar - gradient Ψ β) by abel, hmul]
    · rw [show gradient Ψ xStar - gradient Ψ β = -(η • xi) by rw [h]; abel,
        smul_neg, smul_smul, inv_mul_cancel₀ hη.ne', one_smul, add_neg_cancel]
  constructor
  · intro hmin
    have heq0 := (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hxStar)).hasFDerivAt_eq_zero
      (Optimization.hasFDerivAt_bregmanProxObj (innerSL ℝ xi) η⁻¹ β hdiff.hasFDerivAt)
    rw [hclm] at heq0
    refine hzero_iff.mp (ext_inner_right ℝ fun w ↦ ?_)
    have h0 := congrArg (fun L : H →L[ℝ] ℝ ↦ L w) heq0
    simpa only [innerSL_apply_apply, zero_apply, inner_zero_left] using h0
  · intro hgrad
    rw [Optimization.isMinOn_bregmanProxObj_iff_variational hΨ (inv_nonneg.mpr hη.le)
      (interior_subset hxStar) hdiff.hasFDerivAt.hasFDerivWithinAt]
    intro x _; change (innerSL ℝ xi + η⁻¹ • (fderiv ℝ Ψ xStar - fderiv ℝ Ψ β)) (x - xStar) ≥ 0
    rw [hclm, hzero_iff.mpr hgrad, map_zero, zero_apply]

/-- Ambient open-convex domain version of `isMinOn_bregmanProxObj_iff_grad_eq`. -/
theorem isMinOn_bregmanProxObj_iff_grad_eq_of_subset {k : ℕ}
    {𝒰 𝒦 : Set (EuclideanSpace ℝ (Fin k))} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    {β xi xStar : EuclideanSpace ℝ (Fin k)} {η : ℝ} (h𝒦_conv : Convex ℝ 𝒦)
    (h𝒦𝒰 : 𝒦 ⊆ 𝒰) (hΨ : ConvexOn ℝ 𝒰 Ψ) (hxStar : xStar ∈ interior 𝒦)
    (hdiff : DifferentiableAt ℝ Ψ xStar) (hη : 0 < η) :
    IsMinOn (Optimization.bregmanProxObj Ψ (innerSL ℝ xi) η⁻¹ β) 𝒦 xStar ↔
      gradient Ψ xStar = gradient Ψ β - η • xi :=
  isMinOn_bregmanProxObj_iff_grad_eq (hΨ.subset h𝒦𝒰 h𝒦_conv) hxStar hdiff hη

/-- Identification of `Optimization.bregmanProx` at an interior stationary point (`0 < m`). -/
theorem bregmanProx_eq_of_grad_eq {𝒦 : Set H} {Ψ : H → ℝ} {m : ℝ} {β xi xStar : H} {η : ℝ}
    (hΨ : StrongConvexOn 𝒦 m Ψ) (hm : 0 < m) (hη : 0 < η) (hxStar : xStar ∈ interior 𝒦)
    (hdiff : DifferentiableAt ℝ Ψ xStar) (hgrad : gradient Ψ xStar = gradient Ψ β - η • xi) :
    Optimization.bregmanProx 𝒦 Ψ (innerSL ℝ xi) η⁻¹ β = xStar :=
  Optimization.bregmanProx_eq_of_isMinOn hΨ hm (inv_pos.mpr hη) (interior_subset hxStar)
    ((isMinOn_bregmanProxObj_iff_grad_eq (strongConvexOn_zero.mp (hΨ.mono hm.le))
      hxStar hdiff hη).mpr hgrad)

end MirrorOptimality

/-! ### 2. Componentwise `C^1` gain link and inverse (`ass::link`) -/

section LinkMaps

variable {k : ℕ} {I : Fin k → Set ℝ} {g : Fin k → ℝ → ℝ}

/-- Open box product `∏_{j=1}^k I_j` in `EuclideanSpace ℝ (Fin k)`. -/
def boxOpen (I : Fin k → Set ℝ) : Set (EuclideanSpace ℝ (Fin k)) := {α | ∀ j, α j ∈ I j}
theorem boxOpen_def (I : Fin k → Set ℝ) : boxOpen I = {α | ∀ j, α j ∈ I j} := rfl

@[simp] theorem mem_boxOpen {α : EuclideanSpace ℝ (Fin k)} : α ∈ boxOpen I ↔ ∀ j, α j ∈ I j :=
  Iff.rfl

theorem isOpen_boxOpen (hI : ∀ j, IsOpen (I j)) : IsOpen (boxOpen I) := by
  have heq : boxOpen I = ⋂ j : Fin k, (EuclideanSpace.proj j) ⁻¹' I j := by
    ext α; simp [boxOpen, EuclideanSpace.proj]
  rw [heq]; exact isOpen_iInter_of_finite fun j ↦ (hI j).preimage (EuclideanSpace.proj j).continuous

theorem convex_boxOpen (hI : ∀ j, Convex ℝ (I j)) : Convex ℝ (boxOpen I) :=
  fun _ hx _ hy _ _ ha hb hab j ↦ (hI j) (hx j) (hy j) ha hb hab

/-- Componentwise `C^1` diffeomorphism assumption (`ass::link`): each coordinate link `g j`
maps `ℝ` onto the nonempty open interval `I j` strictly monotonically, is `C^1`, and satisfies
`0 < deriv (g j) θ` everywhere. -/
def IsC1GainLink (I : Fin k → Set ℝ) (g : Fin k → ℝ → ℝ) : Prop :=
  ∀ j : Fin k, IsOpen (I j) ∧ (I j).Nonempty ∧ Convex ℝ (I j) ∧ StrictMono (g j) ∧
    ContDiff ℝ 1 (g j) ∧ (∀ θ : ℝ, 0 < deriv (g j) θ) ∧ Set.range (g j) = I j

theorem isC1GainLink_def (I : Fin k → Set ℝ) (g : Fin k → ℝ → ℝ) :
    IsC1GainLink I g ↔ ∀ j : Fin k, IsOpen (I j) ∧ (I j).Nonempty ∧ Convex ℝ (I j) ∧
      StrictMono (g j) ∧ ContDiff ℝ 1 (g j) ∧ (∀ θ : ℝ, 0 < deriv (g j) θ) ∧
        Set.range (g j) = I j := Iff.rfl

/-- Coordinatewise inverse of a scalar link function `f : ℝ → ℝ`. -/
noncomputable def invCoord (f : ℝ → ℝ) (u : ℝ) : ℝ := Function.invFun f u
theorem invCoord_def (f : ℝ → ℝ) (u : ℝ) : invCoord f u = Function.invFun f u := rfl

/-- Vector gain link `g(θ) = (g_1(θ_1), …, g_k(θ_k))`. -/
def vecLink (g : Fin k → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ g j (θ j))
@[simp] theorem vecLink_apply (g : Fin k → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    vecLink g θ j = g j (θ j) := rfl

/-- Vector inverse gain link `g⁻¹(α) = (g_1⁻¹(α_1), …, g_k⁻¹(α_k))`. -/
noncomputable def vecInvLink (g : Fin k → ℝ → ℝ) (α : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ invCoord (g j) (α j))
@[simp] theorem vecInvLink_apply (g : Fin k → ℝ → ℝ) (α : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    vecInvLink g α j = invCoord (g j) (α j) := rfl

theorem vecLink_mem_boxOpen (hg : IsC1GainLink I g) (θ : EuclideanSpace ℝ (Fin k)) :
    vecLink g θ ∈ boxOpen I :=
  fun j ↦ by rw [vecLink_apply, ← (hg j).2.2.2.2.2.2]; exact ⟨θ j, rfl⟩

theorem invCoord_comp_self {f : ℝ → ℝ} (hf : StrictMono f) (θ : ℝ) : invCoord f (f θ) = θ :=
  Function.leftInverse_invFun hf.injective θ
theorem self_comp_invCoord {f : ℝ → ℝ} {s : Set ℝ} (hrange : Set.range f = s) {u : ℝ}
    (hu : u ∈ s) : f (invCoord f u) = u := Function.invFun_eq (show u ∈ Set.range f by rwa [hrange])
theorem vecInvLink_vecLink (hg : IsC1GainLink I g) (θ : EuclideanSpace ℝ (Fin k)) :
    vecInvLink g (vecLink g θ) = θ := by ext j; exact invCoord_comp_self (hg j).2.2.2.1 (θ j)
theorem vecLink_vecInvLink (hg : IsC1GainLink I g) {α : EuclideanSpace ℝ (Fin k)}
    (hα : α ∈ boxOpen I) : vecLink g (vecInvLink g α) = α := by
  ext j; exact self_comp_invCoord (hg j).2.2.2.2.2.2 (hα j)

theorem strictMonoOn_invCoord {f : ℝ → ℝ} {s : Set ℝ} (hf : StrictMono f)
    (hrange : Set.range f = s) : StrictMonoOn (invCoord f) s := fun u₁ hu₁ u₂ hu₂ hlt ↦
  hf.lt_iff_lt.mp (by rwa [self_comp_invCoord hrange hu₁, self_comp_invCoord hrange hu₂])

theorem continuousAt_invCoord {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hf : StrictMono f)
    (hrange : Set.range f = s) {u : ℝ} (hu : u ∈ s) : ContinuousAt (invCoord f) u :=
  (strictMonoOn_invCoord hf hrange).continuousAt_of_exists_between (hs.mem_nhds hu)
    (fun b hb ↦ ⟨f b, hrange ▸ ⟨b, rfl⟩, by rw [invCoord_comp_self hf b]; exact ⟨le_rfl, hb⟩⟩)
    (fun b hb ↦ ⟨f b, hrange ▸ ⟨b, rfl⟩, by rw [invCoord_comp_self hf b]; exact ⟨hb, le_rfl⟩⟩)
theorem continuousOn_invCoord {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hf : StrictMono f)
    (hrange : Set.range f = s) : ContinuousOn (invCoord f) s :=
  fun _ hu ↦ (continuousAt_invCoord hs hf hrange hu).continuousWithinAt
theorem continuous_vecLink (hg : IsC1GainLink I g) : Continuous (vecLink g) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp <|
    continuous_pi fun j ↦ (hg j).2.2.2.2.1.continuous.comp (EuclideanSpace.proj j).continuous
theorem continuousOn_vecInvLink (hg : IsC1GainLink I g) : ContinuousOn (vecInvLink g) (boxOpen I) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp_continuousOn <| continuousOn_pi.mpr fun j ↦
    (continuousOn_invCoord (hg j).1 (hg j).2.2.2.1 (hg j).2.2.2.2.2.2).comp
      (EuclideanSpace.proj j).continuous.continuousOn fun _ hα ↦ hα j
theorem hasDerivAt_invCoord (hg : IsC1GainLink I g) (j : Fin k) {u : ℝ} (hu : u ∈ I j) :
    HasDerivAt (invCoord (g j)) (deriv (g j) (invCoord (g j) u))⁻¹ u :=
  ((hg j).2.2.2.2.1.differentiable one_ne_zero _).hasDerivAt.of_local_left_inverse
    (continuousAt_invCoord (hg j).1 (hg j).2.2.2.1 (hg j).2.2.2.2.2.2 hu)
    ((hg j).2.2.2.2.2.1 _).ne' (Filter.eventually_of_mem ((hg j).1.mem_nhds hu) fun _ hy ↦
      self_comp_invCoord (hg j).2.2.2.2.2.2 hy)
theorem deriv_invCoord (hg : IsC1GainLink I g) (j : Fin k) {u : ℝ} (hu : u ∈ I j) :
    deriv (invCoord (g j)) u = (deriv (g j) (invCoord (g j) u))⁻¹ :=
  (hasDerivAt_invCoord hg j hu).deriv
theorem continuousOn_deriv_invCoord (hg : IsC1GainLink I g) (j : Fin k) :
    ContinuousOn (fun u ↦ (deriv (g j) (invCoord (g j) u))⁻¹) (I j) :=
  (((hg j).2.2.2.2.1.continuous_deriv le_rfl).comp_continuousOn
    (continuousOn_invCoord (hg j).1 (hg j).2.2.2.1 (hg j).2.2.2.2.2.2)).inv₀
      fun _ _ ↦ ((hg j).2.2.2.2.2.1 _).ne'
theorem deriv_invCoord_pos (hg : IsC1GainLink I g) (j : Fin k) (u : ℝ) :
    0 < (deriv (g j) (invCoord (g j) u))⁻¹ := inv_pos.mpr ((hg j).2.2.2.2.2.1 _)

end LinkMaps

/-! ### 3. Link-induced potential, gradient, diagonal Hessian, and strict convexity -/

section LinkPotential

variable {k : ℕ} {I : Fin k → Set ℝ} {g : Fin k → ℝ → ℝ}

/-- Link-induced distance-generating potential (`eq::phi_g`):
`Ψ_g(α) = ∑ j, ∫ u in (α₀ j)..(α j), invCoord (g j) u`. -/
noncomputable def linkPotential (g : Fin k → ℝ → ℝ) (α₀ α : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ j : Fin k, ∫ u in (α₀ j)..(α j), invCoord (g j) u
theorem linkPotential_def (g : Fin k → ℝ → ℝ) (α₀ α : EuclideanSpace ℝ (Fin k)) :
    linkPotential g α₀ α = ∑ j : Fin k, ∫ u in (α₀ j)..(α j), invCoord (g j) u := rfl

private lemma invCoord_intervalIntegrable (hg : IsC1GainLink I g) (j : Fin k) {a b : ℝ}
    (ha : a ∈ I j) (hb : b ∈ I j) : IntervalIntegrable (invCoord (g j)) MeasureTheory.volume a b :=
  ((continuousOn_invCoord (hg j).1 (hg j).2.2.2.1 (hg j).2.2.2.2.2.2).mono
    ((convex_iff_ordConnected.mp (hg j).2.2.1).uIcc_subset ha hb)).intervalIntegrable

/-- Base-point shift invariance (`eq::phi_g`): changing `α₀` to `α₁` shifts `linkPotential` by
the constant `linkPotential g α₀ α₁`. -/
theorem linkPotential_base_shift (hg : IsC1GainLink I g) {α₀ α₁ α : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα₁ : α₁ ∈ boxOpen I) (hα : α ∈ boxOpen I) :
    linkPotential g α₀ α = linkPotential g α₀ α₁ + linkPotential g α₁ α := by
  simp only [linkPotential_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_add_adjacent_intervals
    (invCoord_intervalIntegrable hg j (hα₀ j) (hα₁ j))
    (invCoord_intervalIntegrable hg j (hα₁ j) (hα j))).symm

/-- Fundamental theorem of calculus for each coordinate integral of `linkPotential`. -/
theorem hasDerivAt_coordPotential (hg : IsC1GainLink I g) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (j : Fin k) {u : ℝ} (hu : u ∈ I j) :
    HasDerivAt (fun t ↦ ∫ s in (α₀ j)..t, invCoord (g j) s) (invCoord (g j) u) u :=
  intervalIntegral.integral_hasDerivAt_right (invCoord_intervalIntegrable hg j (hα₀ j) hu)
    ((continuousOn_invCoord (hg j).1 (hg j).2.2.2.1 (hg j).2.2.2.2.2.2).stronglyMeasurableAtFilter
      (μ := MeasureTheory.volume) (hg j).1 u hu)
    (continuousAt_invCoord (hg j).1 (hg j).2.2.2.1 (hg j).2.2.2.2.2.2 hu)

theorem hasFDerivAt_linkPotential (hg : IsC1GainLink I g) {α₀ α : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα : α ∈ boxOpen I) :
    HasFDerivAt (linkPotential g α₀) (innerSL ℝ (vecInvLink g α)) α := by
  have hcoord : ∀ j : Fin k,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ ∫ s in (α₀ j)..(x j), invCoord (g j) s)
        (invCoord (g j) (α j) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ↦ ℝ) j) α := fun j ↦ by
    have hproj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ↦ ℝ) j).hasFDerivAt (x := α)
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (hasDerivAt_coordPotential hg hα₀ j (hα j)).comp_hasFDerivAt α hproj
  have hclm : (∑ j : Fin k, invCoord (g j) (α j) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ↦ ℝ) j) =
      innerSL ℝ (vecInvLink g α) := by ext v; simp [PiLp.inner_apply, mul_comm]
  have hlink : linkPotential g α₀ =
      fun a ↦ ∑ j : Fin k, ∫ s in (α₀ j)..(a j), invCoord (g j) s := funext fun _ ↦ rfl
  rw [← hclm, hlink]
  exact HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin k))) fun j _ ↦ hcoord j

theorem hasGradientAt_linkPotential (hg : IsC1GainLink I g) {α₀ α : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα : α ∈ boxOpen I) :
    HasGradientAt (linkPotential g α₀) (vecInvLink g α) α := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) (vecInvLink g α) =
      innerSL ℝ (vecInvLink g α) := by ext v; simp [InnerProductSpace.toDual_apply_apply]
  rw [heq]; exact hasFDerivAt_linkPotential hg hα₀ hα
/-- Gradient of the link-induced potential (`eq::phi_g`): `∇ Ψ_g(α) = g⁻¹(α)` on `boxOpen I`. -/
theorem gradient_linkPotential (hg : IsC1GainLink I g) {α₀ α : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα : α ∈ boxOpen I) :
    gradient (linkPotential g α₀) α = vecInvLink g α :=
  (hasGradientAt_linkPotential hg hα₀ hα).gradient
theorem differentiableAt_linkPotential (hg : IsC1GainLink I g) {α₀ α : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα : α ∈ boxOpen I) : DifferentiableAt ℝ (linkPotential g α₀) α :=
  (hasFDerivAt_linkPotential hg hα₀ hα).differentiableAt
theorem continuousOn_linkPotential (hg : IsC1GainLink I g) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) : ContinuousOn (linkPotential g α₀) (boxOpen I) :=
  fun _ hα ↦ (differentiableAt_linkPotential hg hα₀ hα).continuousAt.continuousWithinAt

/-- Diagonal Hessian entry (`eq::Hessian`, 1D coordinate potential form): the derivative of the
`j`-th coordinate potential has derivative `(g_j'(g_j⁻¹(u)))⁻¹ > 0` on `I j`. -/
theorem hasDerivAt_deriv_coordPotential (hg : IsC1GainLink I g) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (j : Fin k) {u : ℝ} (hu : u ∈ I j) :
    HasDerivAt (deriv fun t ↦ ∫ s in (α₀ j)..t, invCoord (g j) s)
      (deriv (g j) (invCoord (g j) u))⁻¹ u :=
  (hasDerivAt_invCoord hg j hu).congr_of_eventuallyEq <|
    Filter.eventually_of_mem ((hg j).1.mem_nhds hu) fun _ hy ↦
      (hasDerivAt_coordPotential hg hα₀ j hy).deriv

/-- Value and strict positivity of the `j`-th diagonal Hessian entry (`eq::Hessian`). -/
theorem deriv_deriv_coordPotential (hg : IsC1GainLink I g) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (j : Fin k) {u : ℝ} (hu : u ∈ I j) :
    deriv (deriv fun t ↦ ∫ s in (α₀ j)..t, invCoord (g j) s) u =
        (deriv (g j) (invCoord (g j) u))⁻¹ ∧ 0 < (deriv (g j) (invCoord (g j) u))⁻¹ :=
  ⟨(hasDerivAt_deriv_coordPotential hg hα₀ j hu).deriv, deriv_invCoord_pos hg j u⟩

/-- Full diagonal Hessian matrix identity (`eq::Hessian`): differentiating the `i`-th coordinate
of `∇ Ψ_g` along coordinate `j` at `α ∈ boxOpen I` yields `δ_{ij} (g_j'(g_j⁻¹(α_j)))⁻¹`. -/
theorem hasDerivAt_gradient_linkPotential_coord (hg : IsC1GainLink I g)
    {α₀ α : EuclideanSpace ℝ (Fin k)} (hα₀ : α₀ ∈ boxOpen I) (hα : α ∈ boxOpen I) (i j : Fin k) :
    HasDerivAt
      (fun t : ℝ ↦ gradient (linkPotential g α₀) (WithLp.toLp 2 (Function.update (⇑α) j t)) i)
      (if i = j then (deriv (g j) (invCoord (g j) (α j)))⁻¹ else 0) (α j) := by
  have hmem : ∀ t ∈ I j, WithLp.toLp 2 (Function.update (⇑α) j t) ∈ boxOpen I := fun t ht r ↦ by
    change Function.update (⇑α) j t r ∈ I r
    by_cases hr : r = j <;> simp [Function.update, hr, ht, hα r]
  have hev : (fun t : ℝ ↦
      gradient (linkPotential g α₀) (WithLp.toLp 2 (Function.update (⇑α) j t)) i) =ᶠ[𝓝 (α j)]
      fun t : ℝ ↦ if i = j then invCoord (g j) t else invCoord (g i) (α i) := by
    refine Filter.eventually_of_mem ((hg j).1.mem_nhds (hα j)) fun t ht ↦ ?_
    dsimp only; rw [gradient_linkPotential hg hα₀ (hmem t ht), vecInvLink_apply]
    change invCoord (g i) (Function.update (⇑α) j t i) = _
    by_cases hij : i = j <;> simp [Function.update, hij]
  by_cases hij : i = j
  · subst hij; simpa only [↓reduceIte] using (hasDerivAt_invCoord hg i (hα i)).congr_of_eventuallyEq
      (by simpa only [↓reduceIte] using hev)
  · simpa only [hij, ↓reduceIte] using
      (hasDerivAt_const (α j) (invCoord (g i) (α i))).congr_of_eventuallyEq
        (by simpa only [hij, ↓reduceIte] using hev)

/-- **Strict convexity of the link-induced potential**: `Ψ_g` is strictly convex on `boxOpen I`. -/
theorem strictConvexOn_linkPotential (hg : IsC1GainLink I g) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) : StrictConvexOn ℝ (boxOpen I) (linkPotential g α₀) := by
  let φ : Fin k → ℝ → ℝ := fun j u ↦ ∫ t in (α₀ j)..u, invCoord (g j) t
  have hcoord : ∀ j : Fin k, StrictConvexOn ℝ (I j) (φ j) := fun j ↦ by
    have hd_mono : StrictMonoOn (deriv (φ j)) (interior (I j)) := by
      rw [(hg j).1.interior_eq]; intro u₁ hu₁ u₂ hu₂ hlt
      rw [(hasDerivAt_coordPotential hg hα₀ j hu₁).deriv,
        (hasDerivAt_coordPotential hg hα₀ j hu₂).deriv]
      exact strictMonoOn_invCoord (hg j).2.2.2.1 (hg j).2.2.2.2.2.2 hu₁ hu₂ hlt
    exact hd_mono.strictConvexOn_of_deriv (hg j).2.2.1
      fun u hu ↦ (hasDerivAt_coordPotential hg hα₀ j hu).continuousAt.continuousWithinAt
  refine ⟨convex_boxOpen fun j ↦ (hg j).2.2.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hle : ∀ j : Fin k, φ j ((a • x + b • y) j) ≤ a * φ j (x j) + b * φ j (y j) := fun j ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (hcoord j).convexOn.2 (hx j) (hy j) ha.le hb.le hab
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, x j₀ ≠ y j₀ := by
    by_contra h; push Not at h; exact hxy (PiLp.ext h)
  have hlt : φ j₀ ((a • x + b • y) j₀) < a * φ j₀ (x j₀) + b * φ j₀ (y j₀) := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (hcoord j₀).2 (hx j₀) (hy j₀) hj₀ ha hb hab
  simpa only [linkPotential_def, φ, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum] using
    Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨j₀, Finset.mem_univ j₀, hlt⟩

end LinkPotential

/-! ### 4. Discounted link recursion as mirror descent (`eq::update`, `prop::discounted_md`) -/

section DiscountedMD

variable {k : ℕ} {I : Fin k → Set ℝ} {g : Fin k → ℝ → ℝ}

/-- Bregman divergence of `linkPotential g α₀` at an anchor `β ∈ boxOpen I`. -/
theorem bregmanDivergence_linkPotential (hg : IsC1GainLink I g) {α₀ β : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hβ : β ∈ boxOpen I) (α : EuclideanSpace ℝ (Fin k)) :
    bregmanDivergence (linkPotential g α₀) α β =
      linkPotential g α₀ α - linkPotential g α₀ β - ⟪vecInvLink g β, α - β⟫_ℝ := by
  rw [(hasFDerivAt_linkPotential hg hα₀ hβ).bregmanDivergence_eq α, innerSL_apply_apply]

/-- Key algebraic excess identity for the discounted mirror-descent objective in Appendix A.3:
`F(α) - F(α_{t+1}) = B_{Ψ_g}(α, α_{t+1})`. -/
theorem discountedMDObj_sub_eq_bregmanDivergence (hg : IsC1GainLink I g)
    {α₀ : EuclideanSpace ℝ (Fin k)} (ϑ_bar : EuclideanSpace ℝ (Fin k))
    {α_t : EuclideanSpace ℝ (Fin k)} (ξ : EuclideanSpace ℝ (Fin k))
    (hα₀ : α₀ ∈ boxOpen I) (hα_t : α_t ∈ boxOpen I) (η ρ : ℝ) (α : EuclideanSpace ℝ (Fin k)) :
    let α_bar := vecLink g ϑ_bar; let ϑ_t := vecInvLink g α_t
    let ϑ_next := (1 - ρ) • ϑ_bar + ρ • ϑ_t - η • ξ; let α_next := vecLink g ϑ_next
    (η * ⟪ξ, α⟫_ℝ + (1 - ρ) * bregmanDivergence (linkPotential g α₀) α α_bar +
        ρ * bregmanDivergence (linkPotential g α₀) α α_t) -
      (η * ⟪ξ, α_next⟫_ℝ + (1 - ρ) * bregmanDivergence (linkPotential g α₀) α_next α_bar +
        ρ * bregmanDivergence (linkPotential g α₀) α_next α_t) =
      bregmanDivergence (linkPotential g α₀) α α_next := by
  intro α_bar ϑ_t ϑ_next α_next
  rw [bregmanDivergence_linkPotential hg hα₀ (vecLink_mem_boxOpen hg ϑ_bar) α,
    bregmanDivergence_linkPotential hg hα₀ (vecLink_mem_boxOpen hg ϑ_bar) α_next,
    bregmanDivergence_linkPotential hg hα₀ hα_t α,
    bregmanDivergence_linkPotential hg hα₀ hα_t α_next,
    bregmanDivergence_linkPotential hg hα₀ (vecLink_mem_boxOpen hg ϑ_next) α,
    vecInvLink_vecLink hg ϑ_bar, vecInvLink_vecLink hg ϑ_next]
  have hlin : ⟪ϑ_next, α - α_next⟫_ℝ = (1 - ρ) * ⟪ϑ_bar, α - α_next⟫_ℝ +
      ρ * ⟪ϑ_t, α - α_next⟫_ℝ - η * ⟪ξ, α - α_next⟫_ℝ := by
    simp only [ϑ_next, inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply,
      star_trivial]
  have hξ : η * ⟪ξ, α⟫_ℝ - η * ⟪ξ, α_next⟫_ℝ = η * ⟪ξ, α - α_next⟫_ℝ := by
    rw [inner_sub_right]; ring
  have hbar : ⟪ϑ_bar, α - α_bar⟫_ℝ - ⟪ϑ_bar, α_next - α_bar⟫_ℝ = ⟪ϑ_bar, α - α_next⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have ht : ⟪ϑ_t, α - α_t⟫_ℝ - ⟪ϑ_t, α_next - α_t⟫_ℝ = ⟪ϑ_t, α - α_next⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [hlin]; linear_combination hξ - (1 - ρ) * hbar - ρ * ht

/-- **Discounted link recursion as mirror descent (`prop::discounted_md`, Appendix A.3)**:
`α_{t+1} = g((1 - ρ) ϑ̄ + ρ g⁻¹(α_t) - η ξ)` lies in `boxOpen I` and is the unique minimizer
over `boxOpen I` of `α ↦ η ⟪ξ, α⟫ + (1 - ρ) B_{Ψ_g}(α, ᾱ) + ρ B_{Ψ_g}(α, α_t)`. -/
theorem prop_discounted_md (hg : IsC1GainLink I g) {α₀ ϑ_bar α_t ξ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα_t : α_t ∈ boxOpen I) (η ρ : ℝ) :
    let α_bar := vecLink g ϑ_bar; let ϑ_t := vecInvLink g α_t
    let ϑ_next := (1 - ρ) • ϑ_bar + ρ • ϑ_t - η • ξ; let α_next := vecLink g ϑ_next
    let F : EuclideanSpace ℝ (Fin k) → ℝ := fun α ↦ η * ⟪ξ, α⟫_ℝ +
      (1 - ρ) * bregmanDivergence (linkPotential g α₀) α α_bar +
        ρ * bregmanDivergence (linkPotential g α₀) α α_t
    α_next ∈ boxOpen I ∧ IsMinOn F (boxOpen I) α_next ∧
      (∀ α ∈ boxOpen I, α ≠ α_next → F α_next < F α) ∧
      (∀ α ∈ boxOpen I, IsMinOn F (boxOpen I) α → α = α_next) := by
  intro α_bar ϑ_t ϑ_next α_next F
  have hα_next : α_next ∈ boxOpen I := vecLink_mem_boxOpen hg ϑ_next
  have hstrict_F : ∀ α ∈ boxOpen I, α ≠ α_next → F α_next < F α := fun α hα hne ↦ by
    have htan := (strictConvexOn_iff_tangent_lt_of_hasFDerivWithinAt
      (convex_boxOpen fun j ↦ (hg j).2.2.1)
      (fun z hz ↦ (hasFDerivAt_linkPotential hg hα₀ hz).hasFDerivWithinAt)).mp
      (strictConvexOn_linkPotential hg hα₀) α hα α_next hα_next hne
    have hpos : 0 < bregmanDivergence (linkPotential g α₀) α α_next := by
      rw [(hasFDerivAt_linkPotential hg hα₀ hα_next).bregmanDivergence_eq α]; linarith
    have hdiff := discountedMDObj_sub_eq_bregmanDivergence hg ϑ_bar ξ hα₀ hα_t η ρ α
    change F α - F α_next = bregmanDivergence (linkPotential g α₀) α α_next at hdiff; linarith
  have hmin : IsMinOn F (boxOpen I) α_next := fun α hα ↦ by
    change F α_next ≤ F α; by_cases hne : α = α_next <;> [rw [hne]; exact (hstrict_F α hα hne).le]
  refine ⟨hα_next, hmin, hstrict_F, fun α hα hmin_α ↦ ?_⟩
  by_contra hne; exact (hstrict_F α hα hne).not_ge (hmin_α hα_next)

/-- Undiscounted (`ρ = 1`) interior mirror-descent update (`eq::update`):
`α_{t+1} = g(g⁻¹(α_t) - η ξ)` uniquely minimizes `bregmanProxObj Ψ_g (innerSL ℝ ξ) η⁻¹ α_t`
over `boxOpen I`. -/
theorem eq_update_interior_md (hg : IsC1GainLink I g) {α₀ α_t ξ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα_t : α_t ∈ boxOpen I) {η : ℝ} (hη : 0 < η) :
    let α_next := vecLink g (vecInvLink g α_t - η • ξ)
    let obj := Optimization.bregmanProxObj (linkPotential g α₀) (innerSL ℝ ξ) η⁻¹ α_t
    α_next ∈ boxOpen I ∧ IsMinOn obj (boxOpen I) α_next ∧
      (∀ α ∈ boxOpen I, α ≠ α_next → obj α_next < obj α) := by
  intro α_next obj
  have hmd := prop_discounted_md hg hα₀ hα_t (ϑ_bar := 0) (ξ := ξ) η 1
  simp only [sub_self, zero_smul, zero_add, one_smul, zero_mul, add_zero, one_mul] at hmd
  rcases hmd with ⟨hmem, hminF, hltF, -⟩
  have hscale : ∀ α, η * obj α =
      η * ⟪ξ, α⟫_ℝ + bregmanDivergence (linkPotential g α₀) α α_t := fun α ↦ by
    dsimp only [obj]
    rw [Optimization.bregmanProxObj_def, innerSL_apply_apply, mul_add, ← mul_assoc,
      mul_inv_cancel₀ hη.ne', one_mul]
  refine ⟨hmem, fun α hα ↦ le_of_mul_le_mul_left (by rw [hscale, hscale]; exact hminF hα) hη,
    fun α hα hne ↦ lt_of_mul_lt_mul_left (by rw [hscale, hscale]; exact hltF α hα hne) hη.le⟩

end DiscountedMD

/-! ### 5. `C^2` Taylor local mobility, persistence recursions, aGAS, and exponential link -/

section LocalMobilityAndPersistence

section Mobility

variable {k : ℕ} {I : Fin k → Set ℝ} {g : Fin k → ℝ → ℝ}

/-- First-order local mobility in coordinate `j` (`eq::mobility`): `m_j(u) = g_j'(g_j⁻¹(u))`. -/
noncomputable def localMobility (g : Fin k → ℝ → ℝ) (j : Fin k) (u : ℝ) : ℝ :=
  deriv (g j) (invCoord (g j) u)
theorem localMobility_def (g : Fin k → ℝ → ℝ) (j : Fin k) (u : ℝ) :
    localMobility g j u = deriv (g j) (invCoord (g j) u) := rfl
theorem localMobility_pos (hg : IsC1GainLink I g) (j : Fin k) (u : ℝ) :
    0 < localMobility g j u := (hg j).2.2.2.2.2.1 _
theorem deriv_invCoord_eq_inv_localMobility (hg : IsC1GainLink I g) (j : Fin k) {u : ℝ}
    (hu : u ∈ I j) : deriv (invCoord (g j)) u = (localMobility g j u)⁻¹ := deriv_invCoord hg j hu
theorem continuousOn_localMobility (hg : IsC1GainLink I g) (j : Fin k) :
    ContinuousOn (localMobility g j) (I j) :=
  ((hg j).2.2.2.2.1.continuous_deriv le_rfl).comp_continuousOn
    (continuousOn_invCoord (hg j).1 (hg j).2.2.2.1 (hg j).2.2.2.2.2.2)

/-- Second-order Taylor expansion with Lagrange remainder for `C^2` links (`eq::mobility`). -/
theorem taylor_localMobility_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (θ ξ η : ℝ) :
    ∃ θ_tilde ∈ uIcc θ (θ - η * ξ), f (θ - η * ξ) - f θ =
      -η * deriv f θ * ξ + (η ^ 2 / 2) * deriv (deriv f) θ_tilde * ξ ^ 2 := by
  by_cases h0 : η * ξ = 0
  · refine ⟨θ, left_mem_uIcc, ?_⟩
    rw [h0, sub_zero, sub_self]; rcases mul_eq_zero.mp h0 with rfl | rfl <;> ring
  · have hneq : θ ≠ θ - η * ξ := fun heq ↦ h0 (by linarith)
    rcases taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := θ - η * ξ)
        (x₀ := θ) (n := 1) hneq hf.contDiffOn with ⟨θ_tilde, hmem_oo, hrem_eq⟩
    refine ⟨θ_tilde, Ioo_subset_Icc_self hmem_oo, ?_⟩
    have hd_within : derivWithin f (uIcc θ (θ - η * ξ)) θ = deriv f θ :=
      ((hf.differentiable (by norm_num) θ).hasDerivAt.hasDerivWithinAt).derivWithin
        ((uniqueDiffOn_uIcc hneq) θ left_mem_uIcc)
    have htaylor :
        taylorWithinEval f 1 (uIcc θ (θ - η * ξ)) θ (θ - η * ξ) = f θ + -(η * ξ) * deriv f θ := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd_within]
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one, smul_eq_mul]; ring
    have hiter2 : iteratedDeriv (1 + 1) f θ_tilde = deriv (deriv f) θ_tilde := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfact : ((1 + 1).factorial : ℝ) = 2 := by norm_num
    rw [htaylor, hiter2, hfact] at hrem_eq; linear_combination hrem_eq

/-- Coordinatewise `C^2` Taylor expansion centered at `u ∈ I j` with local mobility `m_j(u)`. -/
theorem taylor_localMobility_coord_eq (hg : IsC1GainLink I g) {j : Fin k} (hc2 : ContDiff ℝ 2 (g j))
    {u : ℝ} (hu : u ∈ I j) (ξ η : ℝ) :
    ∃ θ_tilde ∈ uIcc (invCoord (g j) u) (invCoord (g j) u - η * ξ),
      g j (invCoord (g j) u - η * ξ) - u =
        -η * localMobility g j u * ξ + (η ^ 2 / 2) * deriv (deriv (g j)) θ_tilde * ξ ^ 2 := by
  obtain ⟨θ_tilde, hmem, heq⟩ := taylor_localMobility_eq hc2 (invCoord (g j) u) ξ η
  rw [self_comp_invCoord (hg j).2.2.2.2.2.2 hu] at heq
  exact ⟨θ_tilde, hmem, by simpa [localMobility] using heq⟩

/-- Uniform `C^2` remainder bound (`O(η^2)`) on any compact gain localization `𝒦 ⊆ boxOpen I`. -/
theorem taylor_localMobility_compact_bound (hg : IsC1GainLink I g)
    (hc2 : ∀ j : Fin k, ContDiff ℝ 2 (g j)) {𝒦 : Set (EuclideanSpace ℝ (Fin k))}
    (h𝒦_sub : 𝒦 ⊆ boxOpen I) (h𝒦_comp : IsCompact 𝒦) (δ : ℝ) :
    ∃ M ≥ 0, ∀ α ∈ 𝒦, ∀ ξ : EuclideanSpace ℝ (Fin k), ∀ η : ℝ, (∀ j, |η * ξ j| ≤ δ) →
      ∀ j, |vecLink g (vecInvLink g α - η • ξ) j - α j -
          (-η * localMobility g j (α j) * ξ j)| ≤ (M / 2) * η ^ 2 * (ξ j) ^ 2 := by
  obtain ⟨R, hR⟩ := (h𝒦_comp.image_of_continuousOn
    ((continuousOn_vecInvLink hg).mono h𝒦_sub)).isBounded.subset_closedBall 0
  let B : Set ℝ := Icc (-(max R 0 + δ)) (max R 0 + δ)
  have hcoord_bound : ∀ j : Fin k, ∃ M_j ≥ 0, ∀ t ∈ B, |deriv (deriv (g j)) t| ≤ M_j := fun j ↦ by
    have hd2_cont : Continuous (deriv (deriv (g j))) := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hc2 j).continuous_iteratedDeriv 2 le_rfl
    obtain ⟨M_j, hM_j⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont.continuousOn
    refine ⟨max M_j 0, le_max_right _ _, fun t ht ↦ le_trans ?_ (le_max_left _ _)⟩
    simpa [Real.norm_eq_abs] using hM_j t ht
  choose M_j hM_nn hM_le using hcoord_bound
  refine ⟨∑ j : Fin k, M_j j, Finset.sum_nonneg fun j _ ↦ hM_nn j, fun α hα ξ η hηξ j ↦ ?_⟩
  obtain ⟨θ_tilde, hmem, heq⟩ := taylor_localMobility_coord_eq hg (hc2 j) (h𝒦_sub hα j) (ξ j) η
  have hcoord_le : |invCoord (g j) (α j)| ≤ max R 0 :=
    ((by simpa [Real.norm_eq_abs, vecInvLink_apply] using
        PiLp.norm_apply_le (vecInvLink g α) j : |invCoord (g j) (α j)| ≤ ‖vecInvLink g α‖).trans
      (by simpa [dist_zero_right] using hR ⟨α, hα, rfl⟩)).trans (le_max_left R 0)
  have htilde_B : θ_tilde ∈ B := by
    have hsub : |θ_tilde - invCoord (g j) (α j)| ≤ |η * ξ j| := by
      rcases mem_uIcc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le (η * ξ j), le_abs_self (η * ξ j), abs_nonneg (η * ξ j)]
    exact abs_le.mp <| by
      calc |θ_tilde| = |invCoord (g j) (α j) + (θ_tilde - invCoord (g j) (α j))| := by ring_nf
        _ ≤ |invCoord (g j) (α j)| + |θ_tilde - invCoord (g j) (α j)| := abs_add_le _ _
        _ ≤ max R 0 + δ := add_le_add hcoord_le (hsub.trans (hηξ j))
  have hle_M : |deriv (deriv (g j)) θ_tilde| ≤ ∑ r : Fin k, M_j r :=
    (hM_le j θ_tilde htilde_B).trans (Finset.single_le_sum (fun r _ ↦ hM_nn r) (Finset.mem_univ j))
  have hdiff : vecLink g (vecInvLink g α - η • ξ) j - α j -
      (-η * localMobility g j (α j) * ξ j) =
      (η ^ 2 / 2) * deriv (deriv (g j)) θ_tilde * (ξ j) ^ 2 := by
    simp only [vecLink_apply, PiLp.sub_apply, PiLp.smul_apply, vecInvLink_apply, smul_eq_mul]
    linarith
  rw [hdiff, abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg η),
    abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg (ξ j))]
  calc η ^ 2 / 2 * |deriv (deriv (g j)) θ_tilde| * (ξ j) ^ 2
      ≤ η ^ 2 / 2 * (∑ r : Fin k, M_j r) * (ξ j) ^ 2 := by gcongr
    _ = (∑ r : Fin k, M_j r) / 2 * η ^ 2 * (ξ j) ^ 2 := by ring

/-- Fixed-direction `O(η^2)` corollary of `taylor_localMobility_compact_bound` (`eq::mobility`). -/
theorem taylor_localMobility_fixed_dir_bound (hg : IsC1GainLink I g)
    (hc2 : ∀ j : Fin k, ContDiff ℝ 2 (g j)) {𝒦 : Set (EuclideanSpace ℝ (Fin k))}
    (h𝒦_sub : 𝒦 ⊆ boxOpen I) (h𝒦_comp : IsCompact 𝒦) (ξ : EuclideanSpace ℝ (Fin k)) :
    ∃ C ≥ 0, ∃ η₀ > 0, ∀ α ∈ 𝒦, ∀ η : ℝ, |η| ≤ η₀ → ∀ j,
      |vecLink g (vecInvLink g α - η • ξ) j - α j - (-η * localMobility g j (α j) * ξ j)| ≤
        C * η ^ 2 := by
  obtain ⟨M, hM, hbound⟩ := taylor_localMobility_compact_bound hg hc2 h𝒦_sub h𝒦_comp 1
  let S : ℝ := ∑ j : Fin k, (ξ j) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg (ξ j)
  refine ⟨(M / 2) * S, by positivity, (1 + ‖ξ‖)⁻¹, by positivity, fun α hα η hη j ↦ ?_⟩
  have hηξ : ∀ r, |η * ξ r| ≤ 1 := fun r ↦ by
    have hr : |ξ r| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ r
    rw [abs_mul]; calc |η| * |ξ r| ≤ (1 + ‖ξ‖)⁻¹ * ‖ξ‖ := by gcongr
      _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have hsq : (ξ j) ^ 2 ≤ S := Finset.single_le_sum (fun r _ ↦ sq_nonneg (ξ r)) (Finset.mem_univ j)
  calc |vecLink g (vecInvLink g α - η • ξ) j - α j - (-η * localMobility g j (α j) * ξ j)|
      ≤ M / 2 * η ^ 2 * (ξ j) ^ 2 := hbound α hα ξ η hηξ j
    _ ≤ M / 2 * η ^ 2 * S := by gcongr
    _ = M / 2 * S * η ^ 2 := by ring

end Mobility

section PersistenceIdentities

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Centred form of the discounted persistence recursion (`eq::recursionpersistence2`). -/
theorem recursion_persistence_centred {ϑ_bar ϑ_cur ϑ_next ξ : V} {ρ η : ℝ}
    (hstep : ϑ_next = (1 - ρ) • ϑ_bar + ρ • ϑ_cur - η • ξ) :
    ϑ_next - ϑ_bar = ρ • (ϑ_cur - ϑ_bar) - η • ξ := by rw [hstep]; module

/-- Geometric expansion of the constant-persistence recursion (`eq::recursionpersistence3`,
`0`-based `t : ℕ`). -/
theorem recursion_persistence_expansion (ϑ ξ : ℕ → V) (η : ℕ → ℝ) (ϑ_bar : V) (ρ : ℝ)
    (hstep : ∀ i : ℕ, ϑ (i + 1) = (1 - ρ) • ϑ_bar + ρ • ϑ i - η i • ξ i) :
    ∀ t : ℕ, ϑ t - ϑ_bar =
      ρ ^ t • (ϑ 0 - ϑ_bar) - ∑ i ∈ Finset.range t, (ρ ^ (t - 1 - i) * η i) • ξ i := by
  intro t; induction t with
  | zero => simp
  | succ t ih =>
    rw [recursion_persistence_centred (hstep t), ih, Finset.sum_range_succ, smul_sub, smul_smul,
      ← pow_succ', Finset.smul_sum]
    have hsum : (∑ i ∈ Finset.range t, ρ • (ρ ^ (t - 1 - i) * η i) • ξ i) =
        ∑ i ∈ Finset.range t, (ρ ^ (t + 1 - 1 - i) * η i) • ξ i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [smul_smul, show t + 1 - 1 - i = (t - 1 - i) + 1 by omega, pow_succ', mul_assoc]
    rw [hsum, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]; abel

/-- `1`-based geometric expansion (`eq::recursionpersistence3` matching `ϑ_{t+1} - ϑ̄`). -/
theorem recursion_persistence_expansion_one_based (ϑ ξ : ℕ → V) (η : ℕ → ℝ) (ϑ_bar : V) (ρ : ℝ)
    (hstep : ∀ i : ℕ, ϑ (i + 1) = (1 - ρ) • ϑ_bar + ρ • ϑ i - η i • ξ i) :
    ∀ t : ℕ, ϑ (t + 1) - ϑ_bar =
      ρ ^ t • (ϑ 1 - ϑ_bar) - ∑ i ∈ Finset.Icc 1 t, (ρ ^ (t - i) * η i) • ξ i := by
  intro t; induction t with
  | zero => simp
  | succ t ih =>
    rw [recursion_persistence_centred (hstep (t + 1)), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), smul_sub, smul_smul, ← pow_succ',
      Finset.smul_sum]
    have hsum : (∑ i ∈ Finset.Icc 1 t, ρ • (ρ ^ (t - i) * η i) • ξ i) =
        ∑ i ∈ Finset.Icc 1 t, (ρ ^ (t + 1 - i) * η i) • ξ i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rw [smul_smul, show t + 1 - i = (t - i) + 1 by omega, pow_succ', mul_assoc]
    rw [hsum, Nat.sub_self, pow_zero, one_mul]; abel

/-- Equivalence between intercept form and reference-gain form (`eq::recursionpersistence4`). -/
theorem recursion_persistence_intercept {ω ϑ_bar ϑ_t ξ : V} {ρ η : ℝ} (hρ : ρ ≠ 1)
    (hω : ω = (1 - ρ) • ϑ_bar) :
    ω + ρ • ϑ_t - η • ξ = (1 - ρ) • ϑ_bar + ρ • ϑ_t - η • ξ ∧ ϑ_bar = (1 - ρ)⁻¹ • ω :=
  ⟨by rw [hω], by rw [hω, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hρ.symm), one_smul]⟩

/-- Effective dual-coordinate shrinkage reformulation `κ = (1 - ρ) / η`. -/
theorem recursion_persistence_shrinkage {ϑ_bar ϑ_t ξ : V} {ρ η : ℝ} (hη : η ≠ 0) :
    let κ := (1 - ρ) / η
    (1 - ρ) • ϑ_bar + ρ • ϑ_t - η • ξ = ϑ_t - η • (ξ + κ • (ϑ_t - ϑ_bar)) := by
  intro κ; calc (1 - ρ) • ϑ_bar + ρ • ϑ_t - η • ξ
      = ϑ_t - (η • ξ + (1 - ρ) • (ϑ_t - ϑ_bar)) := by module
    _ = ϑ_t - η • (ξ + κ • (ϑ_t - ϑ_bar)) := by rw [smul_add, smul_smul, mul_div_cancel₀ _ hη]

/-- Coupled schedule `ρ = 1 - κ * η` preserves `[0, 1]` and keeps effective shrinkage `κ`. -/
theorem coupled_schedule_shrinkage {κ η : ℝ} (hη : 0 < η) (h0 : 0 ≤ κ * η) (h1 : κ * η ≤ 1) :
    let ρ := 1 - κ * η; 0 ≤ ρ ∧ ρ ≤ 1 ∧ (1 - ρ) / η = κ := by
  intro ρ; exact ⟨by linarith, by linarith, by rw [show 1 - ρ = κ * η by ring,
    mul_div_cancel_right₀ _ hη.ne']⟩

end PersistenceIdentities

/-- **Algebraic recovery of scalar `aGAS` (`rem::agas`)**: the calendar-time aGAS recursion
`f_{t+1} = ω_f + β_f f_t + α_f C_{f,t} u_t u_{t-1}` coincides with the discounted mirror-descent
latent update `ϑ_{t+1} = (1 - ρ) ϑ̄ + ρ ϑ_t - η_t ξ_t` for `ϑ_t = f_{t+1}`, `ρ = β_f`,
`ξ_t = -S_t u_t u_{t+1}`, and `η_t = α_f C_{f,t+1} / S_t`. -/
theorem agas_eq_discounted_md_scaled {ω_f β_f α_f : ℝ} (f C u S : ℕ → ℝ)
    (hβ : (0 ≤ β_f ∧ β_f < 1) ∨ (β_f = 1 ∧ ω_f = 0))
    (h_rec : ∀ t : ℕ, 1 ≤ t → f (t + 1) = ω_f + β_f * f t + α_f * C t * u t * u (t - 1))
    (hS : ∀ t : ℕ, 0 < S t) :
    let ϑ : ℕ → ℝ := fun t ↦ f (t + 1); let ϑ_bar : ℝ := if β_f < 1 then ω_f / (1 - β_f) else 0
    let ξ : ℕ → ℝ := fun t ↦ -(S t * u t * u (t + 1))
    let η : ℕ → ℝ := fun t ↦ α_f * C (t + 1) / S t
    0 ≤ β_f ∧ β_f ≤ 1 ∧ ∀ t : ℕ, ϑ (t + 1) = (1 - β_f) * ϑ_bar + β_f * ϑ t - η t * ξ t := by
  intro ϑ ϑ_bar ξ η
  refine ⟨by rcases hβ with ⟨h0, _⟩ | ⟨rfl, _⟩ <;> linarith,
    by rcases hβ with ⟨_, h1⟩ | ⟨rfl, _⟩ <;> linarith, fun t ↦ ?_⟩
  have hstep := h_rec (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
  rw [Nat.add_sub_cancel] at hstep
  have hω : (1 - β_f) * ϑ_bar = ω_f := by
    rcases hβ with ⟨_, h1⟩ | ⟨rfl, rfl⟩
    · simp [ϑ_bar, h1, mul_div_cancel₀ _ (sub_ne_zero.mpr h1.ne')]
    · simp [ϑ_bar]
  have hηξ : -(η t * ξ t) = α_f * C (t + 1) * u (t + 1) * u t := by
    simp only [η, ξ]; field_simp [(hS t).ne']
  change f (t + 1 + 1) = (1 - β_f) * ϑ_bar + β_f * f (t + 1) - η t * ξ t
  rw [hω, hstep]; linarith [hηξ]

/-- Composite regret-weight schedule `w_t = ρ / η_t = β_f S_t / (α_f C_{f,t+1})` (`rem::agas`). -/
theorem agas_composite_schedule {β_f α_f C_next S_t : ℝ} (hS : S_t ≠ 0) :
    let η_t := α_f * C_next / S_t; β_f / η_t = β_f * S_t / (α_f * C_next) := by
  intro η_t; dsimp only [η_t]; by_cases h0 : α_f * C_next = 0 <;> [simp [h0]; field_simp [hS, h0]]

/-- Exponential link on `(0, ∞)` (`rem::agas`): `g_j(θ) = exp(θ)`. -/
noncomputable def expLink {k : ℕ} (_ : Fin k) : ℝ → ℝ := Real.exp
theorem isC1GainLink_expLink {k : ℕ} :
    IsC1GainLink (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) expLink := fun _ ↦
  ⟨isOpen_Ioi, ⟨1, one_pos⟩, convex_Ioi 0, Real.exp_strictMono,
    Real.contDiff_exp.of_le le_top, fun θ ↦ by simp [expLink, Real.exp_pos], Real.range_exp⟩
theorem invCoord_expLink {k : ℕ} (j : Fin k) {u : ℝ} (hu : 0 < u) :
    invCoord (expLink j) u = Real.log u := by
  change Function.invFun Real.exp u = Real.log u; conv_lhs => rw [← Real.exp_log hu]
  exact Function.leftInverse_invFun Real.exp_strictMono.injective _

/-- Closed-form potential for the exponential link (`rem::agas`):
`Ψ_exp(α) = ∑ j, (α_j log α_j - α_j - (α₀_j log α₀_j - α₀_j))`. -/
theorem linkPotential_expLink {k : ℕ} {α₀ α : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)))
    (hα : α ∈ boxOpen (fun _ : Fin k ↦ Set.Ioi (0 : ℝ))) :
    linkPotential expLink α₀ α =
      ∑ j : Fin k, (α j * Real.log (α j) - α j - (α₀ j * Real.log (α₀ j) - α₀ j)) := by
  simp only [linkPotential_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : uIcc (α₀ j) (α j) ⊆ Set.Ioi (0 : ℝ) :=
    (convex_iff_ordConnected.mp (convex_Ioi 0)).uIcc_subset (hα₀ j) (hα j)
  rw [intervalIntegral.integral_congr fun _ hu ↦ invCoord_expLink j (hsub hu)]
  have hderiv : ∀ x ∈ uIcc (α₀ j) (α j),
      HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hsub hx).ne'
    convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0)).sub (hasDerivAt_id' x) using 1
    field_simp [hx0]; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuousOn_log.mono fun x hx ↦ (hsub hx).ne').intervalIntegrable)

end LocalMobilityAndPersistence

end Papers.arxiv_2608_09218
