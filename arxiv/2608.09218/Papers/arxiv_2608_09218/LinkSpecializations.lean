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
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2608_09218.MirrorGeometry

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Link Specializations, Geometry Constants, and Interior Localization

Formalization of concrete bounded-gain links (Section 4, Appendix B.1 )
and geometry constants, boundary blow-up, interior localization `\mathcal A_\varepsilon`, and
clipping = Bregman projection of Lillo, Livieri, and Palmari
(arXiv:2608.09218v4), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- Links (`ass::link`, `app::protocol`): `logisticLink`, `cloglogLink`, `revCloglogLink`, their
  `IsC1GainLink`, `ContDiff ℝ 2`, `invCoord`, `localMobility` formulas, and
  `deriv_logisticLink_le` / `iSup_deriv_logisticLink`.
- Strong convexity & boundary blow-up (`rem::geometry_constants`):
  `strongConvexOn_linkPotential_of_deriv_le`, `logisticStrongConvexModulus`,
  `strongConvexOn_linkPotential_logisticLink`, `linkPotential_logisticLink`,
  `bregmanDivergence_logisticLink_eq`, `tendsto_bregmanDivergence_logisticLink_boundary`,
  `exists_bregmanDivergence_logisticLink_gt`.
- Localization `\mathcal A_\varepsilon` & clipping: `locBox`, `isCompact_locBox`, `convex_locBox`,
  `nonempty_locBox`, `locBox_subset_boxOpen`, `strongConvexOn_locBox_logisticLink`, `clipBox`,
  `strongConvexOn_linkPotential_on_box`, `isMinOn_bregmanProxObj_clipBox`,
  `bregmanProx_box_eq_clipBox`, `bregmanProx_locBox_eq_clipBox`,
  `bregmanDivergence_logisticLink_le_of_mem_locBox`,
  `bregmanDivergence_logisticLink_le_inv_of_mem_locBox`.

## Source correspondence

- Section 4, Section 5.3 (`rem::geometry_constants`), and Appendix B.1 (`app::protocol`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Concrete componentwise bounded links (`ass::link`, `app::protocol`) -/

section ConcreteLinks
private lemma unitRatio_mem_Ioo {a b u : ℝ} (hu : u ∈ Set.Ioo a b) :
    (u - a) / (b - a) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos (sub_pos.mpr hu.1) (sub_pos.mpr (hu.1.trans hu.2)),
    (div_lt_one (sub_pos.mpr (hu.1.trans hu.2))).mpr (sub_lt_sub_right hu.2 _)⟩
private lemma one_sub_unitRatio_mem_Ioo {a b u : ℝ} (hu : u ∈ Set.Ioo a b) :
    1 - (u - a) / (b - a) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm := unitRatio_mem_Ioo hu; exact ⟨sub_pos.mpr hm.2, sub_lt_self _ hm.1⟩
private lemma affine_range_eq_Ioo {φ : ℝ → ℝ} (h_range : Set.range φ = Set.Ioo (0 : ℝ) 1)
    {a b : ℝ} (hab : a < b) : Set.range (fun θ ↦ a + (b - a) * φ θ) = Set.Ioo a b := by
  have hD := sub_pos.mpr hab; ext u; simp only [Set.mem_range, Set.mem_Ioo]; constructor
  · rintro ⟨θ, rfl⟩; have hm : φ θ ∈ Set.Ioo (0 : ℝ) 1 := h_range ▸ ⟨θ, rfl⟩
    exact ⟨lt_add_of_pos_right _ (mul_pos hD hm.1),
      by have := mul_lt_mul_of_pos_left hm.2 hD; linarith⟩
  · intro hu; rcases h_range ▸ unitRatio_mem_Ioo hu with ⟨θ, hθ⟩
    exact ⟨θ, by rw [hθ, mul_div_cancel₀ _ hD.ne']; ring⟩
private lemma affine_isC1GainLink {k : ℕ} {α_L α_H : Fin k → ℝ} (hLH : ∀ j, α_L j < α_H j)
    {g : Fin k → ℝ → ℝ} {φ : ℝ → ℝ} (hg_eq : ∀ j θ, g j θ = α_L j + (α_H j - α_L j) * φ θ)
    (hmono : StrictMono φ) (hc2 : ∀ j, ContDiff ℝ 2 (g j))
    (hderiv : ∀ j θ, 0 < deriv (g j) θ) (hrange : Set.range φ = Set.Ioo (0 : ℝ) 1) :
    IsC1GainLink (fun j ↦ Set.Ioo (α_L j) (α_H j)) g := fun j ↦
  ⟨isOpen_Ioo, Set.nonempty_Ioo.mpr (hLH j), convex_Ioo _ _,
    fun θ₁ θ₂ hθ ↦ by
      rw [hg_eq j θ₁, hg_eq j θ₂]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (hmono hθ) (sub_pos.mpr (hLH j))) _,
    (hc2 j).of_le (by norm_num), hderiv j,
    by simp_rw [funext (hg_eq j)]; exact affine_range_eq_Ioo hrange (hLH j)⟩
private lemma affine_invCoord {f φ : ℝ → ℝ} {a b u θ : ℝ} (hab : a < b)
    (hf : ∀ t, f t = a + (b - a) * φ t) (hmono : StrictMono φ)
    (hφ : φ θ = (u - a) / (b - a)) : invCoord f u = θ := by
  have hfm : StrictMono f := fun t₁ t₂ ht ↦ by
    rw [hf t₁, hf t₂]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hmono ht) (sub_pos.mpr hab)) _
  have hself : f θ = u := by rw [hf θ, hφ, mul_div_cancel₀ _ (sub_pos.mpr hab).ne']; ring
  conv_lhs => rw [← hself]; exact invCoord_comp_self hfm θ

section Logistic
/-- Componentwise logistic link: `g_j(θ) = α_{L,j} + (α_{H,j} - α_{L,j}) σ(θ)`. -/
noncomputable def logisticLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) : ℝ :=
  α_L j + (α_H j - α_L j) * Real.sigmoid θ
theorem logisticLink_def {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) :
    logisticLink α_L α_H j θ = α_L j + (α_H j - α_L j) * Real.sigmoid θ := rfl
theorem hasDerivAt_logisticLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) :
    HasDerivAt (logisticLink α_L α_H j)
      ((α_H j - α_L j) * Real.sigmoid θ * (1 - Real.sigmoid θ)) θ := by
  change HasDerivAt (fun t ↦ α_L j + (α_H j - α_L j) * Real.sigmoid t) _ θ
  convert ((Real.hasDerivAt_sigmoid θ).const_mul (α_H j - α_L j)).const_add (α_L j) using 1; ring
theorem deriv_logisticLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) :
    deriv (logisticLink α_L α_H j) θ =
      (α_H j - α_L j) * Real.sigmoid θ * (1 - Real.sigmoid θ) :=
  (hasDerivAt_logisticLink α_L α_H j θ).deriv
theorem contDiff_logisticLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) :
    ContDiff ℝ 2 (logisticLink α_L α_H j) :=
  contDiff_const.add (contDiff_const.mul (contDiff_sigmoid.of_le le_top))
theorem range_logisticLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k) (hLH : α_L j < α_H j) :
    Set.range (logisticLink α_L α_H j) = Set.Ioo (α_L j) (α_H j) :=
  affine_range_eq_Ioo Real.range_sigmoid hLH

/-- The componentwise logistic link satisfies `IsC1GainLink` on `∏ j, (α_L j, α_H j)`. -/
theorem isC1GainLink_logisticLink {k : ℕ} {α_L α_H : Fin k → ℝ} (hLH : ∀ j, α_L j < α_H j) :
    IsC1GainLink (fun j ↦ Set.Ioo (α_L j) (α_H j)) (logisticLink α_L α_H) :=
  affine_isC1GainLink hLH (logisticLink_def α_L α_H) Real.sigmoid_strictMono
    (contDiff_logisticLink α_L α_H)
    (fun j θ ↦ by
      rw [deriv_logisticLink]
      exact mul_pos (mul_pos (sub_pos.mpr (hLH j)) (Real.sigmoid_pos θ))
        (sub_pos.mpr (Real.sigmoid_lt_one θ)))
    Real.range_sigmoid

/-- Closed-form inverse of the logistic link (`g_j⁻¹(u) = log ((u - α_{L,j}) / (α_{H,j} - u))`). -/
theorem invCoord_logisticLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k) {u : ℝ}
    (hu : u ∈ Set.Ioo (α_L j) (α_H j)) :
    invCoord (logisticLink α_L α_H j) u = Real.log ((u - α_L j) / (α_H j - u)) := by
  have hD := sub_pos.mpr (hu.1.trans hu.2); have hr := unitRatio_mem_Ioo hu
  have hfrac : ((u - α_L j) / (α_H j - α_L j)) / (1 - (u - α_L j) / (α_H j - α_L j)) =
      (u - α_L j) / (α_H j - u) := by field_simp [hD.ne', (sub_pos.mpr hu.2).ne']; ring
  refine affine_invCoord (hu.1.trans hu.2) (logisticLink_def α_L α_H j) Real.sigmoid_strictMono ?_
  rw [← hfrac, Real.sigmoid_log_div_one_sub hr.1 hr.2]

/-- Local mobility of the logistic link (`app::protocol`): `D u_rel (1 - u_rel)`. -/
theorem localMobility_logisticLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k) {u : ℝ}
    (hu : u ∈ Set.Ioo (α_L j) (α_H j)) :
    localMobility (logisticLink α_L α_H) j u =
      (α_H j - α_L j) * ((u - α_L j) / (α_H j - α_L j)) *
        (1 - (u - α_L j) / (α_H j - α_L j)) := by
  have hLH := hu.1.trans hu.2
  have hcomp := self_comp_invCoord (range_logisticLink j hLH) hu
  have hsig : Real.sigmoid (invCoord (logisticLink α_L α_H j) u) =
      (u - α_L j) / (α_H j - α_L j) := by
    rw [logisticLink_def] at hcomp
    exact (eq_div_iff_mul_eq (sub_pos.mpr hLH).ne').mpr (by linarith)
  rw [localMobility_def, deriv_logisticLink, hsig]

theorem deriv_logisticLink_le {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k)
    (hLH : α_L j ≤ α_H j) (θ : ℝ) : deriv (logisticLink α_L α_H j) θ ≤ (α_H j - α_L j) / 4 := by
  rw [deriv_logisticLink, mul_assoc]
  have hq : Real.sigmoid θ * (1 - Real.sigmoid θ) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Real.sigmoid θ - 1 / 2)]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hLH)
theorem deriv_logisticLink_zero {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) :
    deriv (logisticLink α_L α_H j) 0 = (α_H j - α_L j) / 4 := by
  rw [deriv_logisticLink, Real.sigmoid_zero]; ring
theorem iSup_deriv_logisticLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k)
    (hLH : α_L j ≤ α_H j) : ⨆ θ : ℝ, deriv (logisticLink α_L α_H j) θ = (α_H j - α_L j) / 4 := by
  refine le_antisymm (ciSup_le fun θ ↦ deriv_logisticLink_le j hLH θ) ?_
  rw [← deriv_logisticLink_zero α_L α_H j]
  exact le_ciSup ⟨(α_H j - α_L j) / 4, Set.forall_mem_range.mpr (deriv_logisticLink_le j hLH)⟩ 0

end Logistic

section Cloglog

/-- Componentwise cloglog link: `g_j(θ) = α_{L,j} + (α_{H,j} - α_{L,j}) (1 - exp(-exp(θ)))`. -/
noncomputable def cloglogLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) : ℝ :=
  α_L j + (α_H j - α_L j) * (1 - Real.exp (-Real.exp θ))
theorem cloglogLink_def {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) :
    cloglogLink α_L α_H j θ = α_L j + (α_H j - α_L j) * (1 - Real.exp (-Real.exp θ)) := rfl
theorem hasDerivAt_cloglogLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) :
    HasDerivAt (cloglogLink α_L α_H j)
      ((α_H j - α_L j) * Real.exp θ * Real.exp (-Real.exp θ)) θ := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (-Real.exp t))
      (Real.exp (-Real.exp θ) * (-Real.exp θ)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp θ (Real.hasDerivAt_exp θ).neg
  change HasDerivAt (fun t ↦ α_L j + (α_H j - α_L j) * (1 - Real.exp (-Real.exp t))) _ θ
  convert ((h1.const_sub 1).const_mul (α_H j - α_L j)).const_add (α_L j) using 1; ring
theorem deriv_cloglogLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) :
    deriv (cloglogLink α_L α_H j) θ =
      (α_H j - α_L j) * Real.exp θ * Real.exp (-Real.exp θ) :=
  (hasDerivAt_cloglogLink α_L α_H j θ).deriv
theorem contDiff_cloglogLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) :
    ContDiff ℝ 2 (cloglogLink α_L α_H j) :=
  contDiff_const.add
    (contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp Real.contDiff_exp.neg)))

private lemma range_unit_cloglog :
    Set.range (fun θ : ℝ ↦ 1 - Real.exp (-Real.exp θ)) = Set.Ioo (0 : ℝ) 1 := by
  ext s; simp only [Set.mem_range, Set.mem_Ioo]; constructor
  · rintro ⟨θ, rfl⟩; exact ⟨sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos θ))), sub_lt_self _ (Real.exp_pos _)⟩
  · intro hs; have hlog := neg_pos.mpr (Real.log_neg (sub_pos.mpr hs.2) (sub_lt_self _ hs.1))
    exact ⟨Real.log (-Real.log (1 - s)),
      by rw [Real.exp_log hlog, neg_neg, Real.exp_log (sub_pos.mpr hs.2)]; ring⟩

theorem range_cloglogLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k) (hLH : α_L j < α_H j) :
    Set.range (cloglogLink α_L α_H j) = Set.Ioo (α_L j) (α_H j) :=
  affine_range_eq_Ioo range_unit_cloglog hLH
/-- The componentwise cloglog link satisfies `IsC1GainLink` on `∏ j, (α_L j, α_H j)`. -/
theorem isC1GainLink_cloglogLink {k : ℕ} {α_L α_H : Fin k → ℝ} (hLH : ∀ j, α_L j < α_H j) :
    IsC1GainLink (fun j ↦ Set.Ioo (α_L j) (α_H j)) (cloglogLink α_L α_H) :=
  affine_isC1GainLink hLH (cloglogLink_def α_L α_H)
    (fun _ _ hθ ↦ sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr hθ))) 1)
    (contDiff_cloglogLink α_L α_H)
    (fun j θ ↦ by rw [deriv_cloglogLink]; have := sub_pos.mpr (hLH j); positivity)
    range_unit_cloglog

/-- Inverse of the cloglog link: `g_j⁻¹(u) = log (-log (1 - (u - α_{L,j}) / D_j))`. -/
theorem invCoord_cloglogLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k) {u : ℝ}
    (hu : u ∈ Set.Ioo (α_L j) (α_H j)) :
    invCoord (cloglogLink α_L α_H j) u =
      Real.log (-Real.log (1 - (u - α_L j) / (α_H j - α_L j))) := by
  have hs := one_sub_unitRatio_mem_Ioo hu
  refine affine_invCoord (hu.1.trans hu.2) (cloglogLink_def α_L α_H j)
    (fun _ _ hθ ↦ sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr hθ))) 1) ?_
  rw [Real.exp_log (neg_pos.mpr (Real.log_neg hs.1 hs.2)), neg_neg, Real.exp_log hs.1]; ring

/-- Local mobility of the cloglog link (`app::protocol`): `D (1 - u_rel) (-log (1 - u_rel))`. -/
theorem localMobility_cloglogLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k) {u : ℝ}
    (hu : u ∈ Set.Ioo (α_L j) (α_H j)) :
    localMobility (cloglogLink α_L α_H) j u =
      (α_H j - α_L j) * (1 - (u - α_L j) / (α_H j - α_L j)) *
        (-Real.log (1 - (u - α_L j) / (α_H j - α_L j))) := by
  have hs := one_sub_unitRatio_mem_Ioo hu
  rw [localMobility_def, invCoord_cloglogLink j hu, deriv_cloglogLink,
    Real.exp_log (neg_pos.mpr (Real.log_neg hs.1 hs.2)), neg_neg, Real.exp_log hs.1]; ring

end Cloglog

section RevCloglog

/-- Componentwise reverse-cloglog link: `g_j(θ) = α_{L,j} + (α_{H,j} - α_{L,j}) exp(-exp(-θ))`. -/
noncomputable def revCloglogLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) : ℝ :=
  α_L j + (α_H j - α_L j) * Real.exp (-Real.exp (-θ))
theorem revCloglogLink_def {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) :
    revCloglogLink α_L α_H j θ = α_L j + (α_H j - α_L j) * Real.exp (-Real.exp (-θ)) := rfl
theorem hasDerivAt_revCloglogLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) :
    HasDerivAt (revCloglogLink α_L α_H j)
      ((α_H j - α_L j) * Real.exp (-θ) * Real.exp (-Real.exp (-θ))) θ := by
  have hneg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-θ)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-θ)).comp θ (hasDerivAt_neg θ)
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.exp (-t)))
      (Real.exp (-Real.exp (-θ)) * Real.exp (-θ)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-Real.exp (-θ))).comp θ hneg.neg
  change HasDerivAt (fun t ↦ α_L j + (α_H j - α_L j) * Real.exp (-Real.exp (-t))) _ θ
  convert (hcomp.const_mul (α_H j - α_L j)).const_add (α_L j) using 1; ring
theorem deriv_revCloglogLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) (θ : ℝ) :
    deriv (revCloglogLink α_L α_H j) θ =
      (α_H j - α_L j) * Real.exp (-θ) * Real.exp (-Real.exp (-θ)) :=
  (hasDerivAt_revCloglogLink α_L α_H j θ).deriv
theorem contDiff_revCloglogLink {k : ℕ} (α_L α_H : Fin k → ℝ) (j : Fin k) :
    ContDiff ℝ 2 (revCloglogLink α_L α_H j) :=
  contDiff_const.add (contDiff_const.mul
    (Real.contDiff_exp.comp (Real.contDiff_exp.comp contDiff_neg).neg))

private lemma range_unit_revCloglog :
    Set.range (fun θ : ℝ ↦ Real.exp (-Real.exp (-θ))) = Set.Ioo (0 : ℝ) 1 := by
  ext r; simp only [Set.mem_range, Set.mem_Ioo]; constructor
  · rintro ⟨θ, rfl⟩; exact ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))⟩
  · intro hr; exact ⟨-Real.log (-Real.log r), by rw [neg_neg,
      Real.exp_log (neg_pos.mpr (Real.log_neg hr.1 hr.2)), neg_neg, Real.exp_log hr.1]⟩

theorem range_revCloglogLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k) (hLH : α_L j < α_H j) :
    Set.range (revCloglogLink α_L α_H j) = Set.Ioo (α_L j) (α_H j) :=
  affine_range_eq_Ioo range_unit_revCloglog hLH
/-- The componentwise reverse-cloglog link satisfies `IsC1GainLink` on `∏ j, (α_L j, α_H j)`. -/
theorem isC1GainLink_revCloglogLink {k : ℕ} {α_L α_H : Fin k → ℝ} (hLH : ∀ j, α_L j < α_H j) :
    IsC1GainLink (fun j ↦ Set.Ioo (α_L j) (α_H j)) (revCloglogLink α_L α_H) :=
  affine_isC1GainLink hLH (revCloglogLink_def α_L α_H)
    (fun _ _ hθ ↦ Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hθ))))
    (contDiff_revCloglogLink α_L α_H)
    (fun j θ ↦ by rw [deriv_revCloglogLink]; have := sub_pos.mpr (hLH j); positivity)
    range_unit_revCloglog

/-- Inverse of the reverse-cloglog link: `g_j⁻¹(u) = -log (-log ((u - α_{L,j}) / D_j))`. -/
theorem invCoord_revCloglogLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k) {u : ℝ}
    (hu : u ∈ Set.Ioo (α_L j) (α_H j)) :
    invCoord (revCloglogLink α_L α_H j) u =
      -Real.log (-Real.log ((u - α_L j) / (α_H j - α_L j))) := by
  have hr := unitRatio_mem_Ioo hu
  refine affine_invCoord (hu.1.trans hu.2) (revCloglogLink_def α_L α_H j)
    (fun _ _ hθ ↦ Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hθ)))) ?_
  rw [neg_neg, Real.exp_log (neg_pos.mpr (Real.log_neg hr.1 hr.2)), neg_neg, Real.exp_log hr.1]

/-- Local mobility of the reverse-cloglog link (`app::protocol`): `D u_rel (-log u_rel)`. -/
theorem localMobility_revCloglogLink {k : ℕ} {α_L α_H : Fin k → ℝ} (j : Fin k) {u : ℝ}
    (hu : u ∈ Set.Ioo (α_L j) (α_H j)) :
    localMobility (revCloglogLink α_L α_H) j u =
      (α_H j - α_L j) * ((u - α_L j) / (α_H j - α_L j)) *
        (-Real.log ((u - α_L j) / (α_H j - α_L j))) := by
  have hr := unitRatio_mem_Ioo hu
  rw [localMobility_def, invCoord_revCloglogLink j hu, deriv_revCloglogLink, neg_neg,
    Real.exp_log (neg_pos.mpr (Real.log_neg hr.1 hr.2)), neg_neg, Real.exp_log hr.1]; ring

end RevCloglog

end ConcreteLinks

/-! ### 2. Uniform derivative bounds and strong convexity (`rem::geometry_constants`) -/

section StrongConvexity

private lemma strongConvexOn_linkPotential_of_box_deriv_inv_ge {k : ℕ} {I J : Fin k → Set ℝ}
    {g : Fin k → ℝ → ℝ} (hg : IsC1GainLink I g) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hJ_conv : ∀ j, Convex ℝ (J j)) (hJI : ∀ j, J j ⊆ I j)
    {σ : ℝ} (hσ : ∀ j, ∀ u ∈ J j, σ ≤ (deriv (g j) (invCoord (g j) u))⁻¹) :
    StrongConvexOn (boxOpen J) σ (linkPotential g α₀) := by
  let φ : Fin k → ℝ → ℝ := fun j u ↦ ∫ t in (α₀ j)..u, invCoord (g j) t
  have hcoord : ∀ j : Fin k, ConvexOn ℝ (J j) (fun u ↦ φ j u - σ / 2 * u ^ 2) := fun j ↦ by
    have hcont : ContinuousOn (fun u ↦ invCoord (g j) u - σ * u) (J j) :=
      ((continuousOn_invCoord (hg j).1 (hg j).2.2.2.1 (hg j).2.2.2.2.2.2).mono
        (hJI j)).sub (continuous_const.mul continuous_id).continuousOn
    have hderiv : ∀ u ∈ interior (J j), HasDerivWithinAt (fun t ↦ invCoord (g j) t - σ * t)
        ((deriv (g j) (invCoord (g j) u))⁻¹ - σ) (interior (J j)) u := fun u hu ↦
      ((hasDerivAt_invCoord hg j (hJI j (interior_subset hu))).sub
        (by simpa using (hasDerivAt_id u).const_mul σ)).hasDerivWithinAt
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (hJ_conv j) hcont hderiv fun u hu ↦
      sub_nonneg.mpr (hσ j u (interior_subset hu))
    simpa only [Real.norm_eq_abs, sq_abs] using strongConvexOn_iff_convex.mp
      ((PaperLib.Optimization.FirstOrder.strongConvexOn_iff_monotoneOn_deriv_sub (hJ_conv j)
        fun u hu ↦ hasDerivAt_coordPotential hg hα₀ j (hJI j hu)).mpr hmono)
  refine strongConvexOn_iff_convex.mpr ⟨convex_boxOpen hJ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsum_eq : ∀ z : EuclideanSpace ℝ (Fin k),
      linkPotential g α₀ z - σ / 2 * ‖z‖ ^ 2 = ∑ j : Fin k, (φ j (z j) - σ / 2 * (z j) ^ 2) :=
    fun z ↦ by rw [linkPotential_def, PiLp.norm_sq_eq_of_L2]; simp [Finset.mul_sum]; rfl
  dsimp only; rw [hsum_eq, hsum_eq, hsum_eq]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (hcoord j).2 (hx j) (hy j) ha hb hab

/-- **Strong convexity from uniform upper derivative bounds (`rem::geometry_constants`)**. -/
theorem strongConvexOn_linkPotential_of_deriv_le {k : ℕ} {I : Fin k → Set ℝ}
    {g : Fin k → ℝ → ℝ} (hg : IsC1GainLink I g) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (M : Fin k → ℝ) (hderiv : ∀ j θ, deriv (g j) θ ≤ M j)
    {σ : ℝ} (hσ : ∀ j, σ ≤ (M j)⁻¹) :
    StrongConvexOn (boxOpen I) σ (linkPotential g α₀) :=
  strongConvexOn_linkPotential_of_box_deriv_inv_ge hg hα₀ (fun j ↦ (hg j).2.2.1)
    (fun _ ↦ Subset.rfl) fun j _ _ ↦ (hσ j).trans (inv_anti₀ ((hg j).2.2.2.2.2.1 _) (hderiv j _))

/-- Strong-convexity modulus `σ_Ψ = min_j 4 / (α_H j - α_L j)` for the logistic link
(`rem::geometry_constants`, `0 < k`). -/
noncomputable def logisticStrongConvexModulus {k : ℕ} (hk : 0 < k) (α_L α_H : Fin k → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ 4 / (α_H j - α_L j))
theorem logisticStrongConvexModulus_def {k : ℕ} (hk : 0 < k) (α_L α_H : Fin k → ℝ) :
    logisticStrongConvexModulus hk α_L α_H = (Finset.univ : Finset (Fin k)).inf'
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ 4 / (α_H j - α_L j)) := rfl
theorem logisticStrongConvexModulus_pos {k : ℕ} (hk : 0 < k) {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) : 0 < logisticStrongConvexModulus hk α_L α_H :=
  (Finset.lt_inf'_iff _).mpr fun j _ ↦ div_pos (by norm_num) (sub_pos.mpr (hLH j))
theorem logisticStrongConvexModulus_le {k : ℕ} (hk : 0 < k) (α_L α_H : Fin k → ℝ) (j : Fin k) :
    logisticStrongConvexModulus hk α_L α_H ≤ 4 / (α_H j - α_L j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem strongConvexOn_linkPotential_logisticLink_of_le {k : ℕ} {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))) {σ : ℝ}
    (hσ : ∀ j, σ ≤ 4 / (α_H j - α_L j)) :
    StrongConvexOn (boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))) σ
      (linkPotential (logisticLink α_L α_H) α₀) :=
  strongConvexOn_linkPotential_of_deriv_le (isC1GainLink_logisticLink hLH) hα₀
    (fun j ↦ (α_H j - α_L j) / 4) (fun j θ ↦ deriv_logisticLink_le j (hLH j).le θ)
    fun j ↦ by rw [inv_div]; exact hσ j

/-- Strong convexity of the logistic potential on `int(𝒜)` with `σ_Ψ = min_j 4 / D_j`. -/
theorem strongConvexOn_linkPotential_logisticLink {k : ℕ} (hk : 0 < k) {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))) :
    StrongConvexOn (boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
      (logisticStrongConvexModulus hk α_L α_H) (linkPotential (logisticLink α_L α_H) α₀) :=
  strongConvexOn_linkPotential_logisticLink_of_le hLH hα₀
    (logisticStrongConvexModulus_le hk α_L α_H)

end StrongConvexity

/-! ### 3. Closed-form logistic potential, Bregman divergence, and boundary blow-up -/

section LogisticBregman

private lemma hasDerivAt_logisticCoordPotential {a b u : ℝ} (ha : a < u) (hb : u < b) :
    HasDerivAt (fun t ↦ (t - a) * Real.log (t - a) + (b - t) * Real.log (b - t))
      (Real.log ((u - a) / (b - u))) u := by
  have hau := (sub_pos.mpr ha).ne'; have hub := (sub_pos.mpr hb).ne'
  have hta : HasDerivAt (fun t : ℝ ↦ t - a) 1 u := by simpa using (hasDerivAt_id u).sub_const a
  have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (t - a)) (u - a)⁻¹ u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hau).comp u hta
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) * Real.log (t - a)) (Real.log (u - a) + 1) u := by
    convert hta.mul hlog1 using 1; field_simp [hau]
  have htb : HasDerivAt (fun t : ℝ ↦ b - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub b
  have hlog2 : HasDerivAt (fun t : ℝ ↦ Real.log (b - t)) ((b - u)⁻¹ * (-1)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hub).comp u htb
  have h2 : HasDerivAt (fun t : ℝ ↦ (b - t) * Real.log (b - t)) (-Real.log (b - u) - 1) u := by
    convert htb.mul hlog2 using 1; field_simp [hub]; ring
  convert h1.add h2 using 1; rw [Real.log_div hau hub]; ring

/-- Closed-form potential for the componentwise logistic link on `int(𝒜)`. -/
theorem linkPotential_logisticLink {k : ℕ} {α_L α_H : Fin k → ℝ}
    {α₀ α : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
    (hα : α ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))) :
    linkPotential (logisticLink α_L α_H) α₀ α = ∑ j : Fin k,
      ((α j - α_L j) * Real.log (α j - α_L j) + (α_H j - α j) * Real.log (α_H j - α j) -
        ((α₀ j - α_L j) * Real.log (α₀ j - α_L j) +
          (α_H j - α₀ j) * Real.log (α_H j - α₀ j))) := by
  rw [linkPotential_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub := (convex_iff_ordConnected.mp (convex_Ioo (α_L j) (α_H j))).uIcc_subset
    (hα₀ j) (hα j)
  rw [intervalIntegral.integral_congr fun _ hu ↦ invCoord_logisticLink j (hsub hu)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_logisticCoordPotential (hsub hx).1 (hsub hx).2)
    (Real.continuousOn_log.comp ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.sub continuousOn_id) fun x hx ↦ (sub_pos.mpr (hsub hx).2).ne')
      fun x hx ↦ (div_pos (sub_pos.mpr (hsub hx).1)
        (sub_pos.mpr (hsub hx).2)).ne').intervalIntegrable

/-- Exact scaled binary KL closed form of the logistic Bregman divergence on `int(𝒜)`. -/
theorem bregmanDivergence_logisticLink_eq {k : ℕ} {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {α₀ α β : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
    (hα : α ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
    (hβ : β ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))) :
    bregmanDivergence (linkPotential (logisticLink α_L α_H) α₀) α β =
      ∑ j : Fin k,
        ((α j - α_L j) * Real.log ((α j - α_L j) / (β j - α_L j)) +
          (α_H j - α j) * Real.log ((α_H j - α j) / (α_H j - β j))) := by
  rw [bregmanDivergence_linkPotential (isC1GainLink_logisticLink hLH) hα₀ hβ α,
    linkPotential_logisticLink hα₀ hα, linkPotential_logisticLink hα₀ hβ, PiLp.inner_apply]
  simp only [vecInvLink_apply, PiLp.sub_apply, Real.inner_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [invCoord_logisticLink j (hβ j),
    Real.log_div (sub_pos.mpr (hα j).1).ne' (sub_pos.mpr (hβ j).1).ne',
    Real.log_div (sub_pos.mpr (hα j).2).ne' (sub_pos.mpr (hβ j).2).ne',
    Real.log_div (sub_pos.mpr (hβ j).1).ne' (sub_pos.mpr (hβ j).2).ne']; ring

private lemma update_mem_boxOpen {k : ℕ} {α_L α_H : Fin k → ℝ}
    {α : EuclideanSpace ℝ (Fin k)} (hα : α ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
    (j₀ : Fin k) {t : ℝ} (ht : t ∈ Set.Ioo 0 (α j₀ - α_L j₀)) :
    WithLp.toLp 2 (Function.update (⇑α) j₀ (α_L j₀ + t)) ∈
      boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)) := fun j ↦ by
  change Function.update (⇑α) j₀ (α_L j₀ + t) j ∈ Set.Ioo (α_L j) (α_H j)
  rcases eq_or_ne j j₀ with rfl | hj
  · rw [Function.update_self]; exact ⟨lt_add_of_pos_right _ ht.1, by linarith [ht.2, (hα j).2]⟩
  · rw [Function.update_of_ne hj]; exact hα j

/-- Boundary blow-up of the logistic Bregman divergence (`rem::geometry_constants`). -/
theorem tendsto_bregmanDivergence_logisticLink_boundary {k : ℕ} {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {α₀ α : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
    (hα : α ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))) (j₀ : Fin k) :
    let β : ℝ → EuclideanSpace ℝ (Fin k) :=
      fun t ↦ WithLp.toLp 2 (Function.update (⇑α) j₀ (α_L j₀ + t))
    Tendsto (fun t ↦ bregmanDivergence (linkPotential (logisticLink α_L α_H) α₀) α (β t))
      (𝓝[>] 0) atTop := by
  intro β; have hd0 : 0 < α j₀ - α_L j₀ := sub_pos.mpr (hα j₀).1
  have heq : (fun t ↦ bregmanDivergence (linkPotential (logisticLink α_L α_H) α₀) α (β t))
      =ᶠ[𝓝[>] 0] fun t ↦ (α j₀ - α_L j₀) * Real.log ((α j₀ - α_L j₀) / t) +
        (α_H j₀ - α j₀) * Real.log ((α_H j₀ - α j₀) / (α_H j₀ - α_L j₀ - t)) := by
    filter_upwards [Ioo_mem_nhdsGT hd0] with t ht
    rw [bregmanDivergence_logisticLink_eq hLH hα₀ hα (update_mem_boxOpen hα j₀ ht),
      Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
    · rw [show β t j₀ = α_L j₀ + t from Function.update_self j₀ _ (⇑α),
        show α_L j₀ + t - α_L j₀ = t by ring,
        show α_H j₀ - (α_L j₀ + t) = α_H j₀ - α_L j₀ - t by ring]
    · rw [show β t j = α j from Function.update_of_ne hj _ (⇑α),
        div_self (sub_pos.mpr (hα j).1).ne', div_self (sub_pos.mpr (hα j).2).ne',
        Real.log_one, mul_zero, mul_zero, add_zero]
  have ht1 : Tendsto (fun t : ℝ ↦ (α j₀ - α_L j₀) * Real.log ((α j₀ - α_L j₀) / t))
      (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, div_eq_mul_inv] using (Filter.tendsto_const_mul_atTop_of_pos
      hd0).mpr (Real.tendsto_log_atTop.comp (tendsto_const_nhds.pos_mul_atTop hd0
      tendsto_inv_nhdsGT_zero))
  have ht2 : Tendsto
      (fun t : ℝ ↦ (α_H j₀ - α j₀) * Real.log ((α_H j₀ - α j₀) / (α_H j₀ - α_L j₀ - t)))
      (𝓝[>] 0) (𝓝 ((α_H j₀ - α j₀) * Real.log ((α_H j₀ - α j₀) / (α_H j₀ - α_L j₀)))) := by
    have hlog : ContinuousAt
        (fun t : ℝ ↦ Real.log ((α_H j₀ - α j₀) / (α_H j₀ - α_L j₀ - t))) 0 :=
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (by simpa using (sub_pos.mpr (hLH j₀)).ne')).log
        (by simpa using (div_pos (sub_pos.mpr (hα j₀).2) (sub_pos.mpr (hLH j₀))).ne')
    simpa only [sub_zero] using
      (hlog.const_mul (α_H j₀ - α j₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  let L : ℝ := (α_H j₀ - α j₀) * Real.log ((α_H j₀ - α j₀) / (α_H j₀ - α_L j₀))
  have hge := (ht2.eventually (Ici_mem_nhds (show L - 1 < L by linarith))).mono fun _ ht ↦ ht
  exact (Filter.tendsto_atTop_add_right_of_le' (𝓝[>] 0) (L - 1) ht1 hge).congr' heq.symm

/-- Infinite Bregman diameter of the logistic potential on `int(𝒜)` (`rem::geometry_constants`). -/
theorem exists_bregmanDivergence_logisticLink_gt {k : ℕ} (hk : 0 < k) {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))) (M : ℝ) :
    ∃ α ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)),
      ∃ β ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)),
        M < bregmanDivergence (linkPotential (logisticLink α_L α_H) α₀) α β := by
  let α : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ (α_L j + α_H j) / 2)
  have hα : α ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)) := fun j ↦ by
    change (α_L j + α_H j) / 2 ∈ Set.Ioo (α_L j) (α_H j)
    exact ⟨by linarith [hLH j], by linarith [hLH j]⟩
  let j₀ : Fin k := ⟨0, hk⟩
  have hIoo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (α j₀ - α_L j₀) :=
    Ioo_mem_nhdsGT (sub_pos.mpr (hα j₀).1)
  rcases (hIoo.and ((tendsto_bregmanDivergence_logisticLink_boundary hLH hα₀ hα j₀).eventually
    (Ioi_mem_atTop M))).exists with ⟨t, ht, hM⟩
  exact ⟨α, hα, WithLp.toLp 2 (Function.update (⇑α) j₀ (α_L j₀ + t)),
    update_mem_boxOpen hα j₀ ht, hM⟩

end LogisticBregman

/-! ### 4. Interior localization `𝒜_ε`, coordinatewise clipping, and `O(log(1/ε))` diameter -/

section InteriorLocalization

/-- Interior compact localization `𝒜_ε = ∏ j, [α_{L,j} + ε D_j, α_{H,j} - ε D_j]`. -/
def locBox {k : ℕ} (α_L α_H : Fin k → ℝ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {α | ∀ j, α j ∈ Set.Icc (α_L j + ε * (α_H j - α_L j)) (α_H j - ε * (α_H j - α_L j))}
@[simp] theorem mem_locBox {k : ℕ} {α_L α_H : Fin k → ℝ} {ε : ℝ}
    {α : EuclideanSpace ℝ (Fin k)} : α ∈ locBox α_L α_H ε ↔
      ∀ j, α j ∈ Set.Icc (α_L j + ε * (α_H j - α_L j)) (α_H j - ε * (α_H j - α_L j)) := Iff.rfl
theorem isCompact_locBox {k : ℕ} (α_L α_H : Fin k → ℝ) (ε : ℝ) : IsCompact (locBox α_L α_H ε) := by
  have heq : locBox α_L α_H ε = (WithLp.toLp 2) '' Set.pi Set.univ (fun j : Fin k ↦
      Set.Icc (α_L j + ε * (α_H j - α_L j)) (α_H j - ε * (α_H j - α_L j))) :=
    Set.ext fun α ↦ ⟨fun hα ↦ ⟨⇑α, fun j _ ↦ hα j, rfl⟩,
      fun ⟨_, hx, h⟩ ↦ h ▸ fun j ↦ hx j (Set.mem_univ j)⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ))
theorem convex_locBox {k : ℕ} (α_L α_H : Fin k → ℝ) (ε : ℝ) : Convex ℝ (locBox α_L α_H ε) :=
  fun _ hx _ hy _ _ ha hb hab j ↦ (convex_Icc _ _) (hx j) (hy j) ha hb hab
theorem nonempty_locBox {k : ℕ} {α_L α_H : Fin k → ℝ} (hLH : ∀ j, α_L j ≤ α_H j)
    {ε : ℝ} (hε : ε ≤ 1 / 2) : (locBox α_L α_H ε).Nonempty :=
  ⟨WithLp.toLp 2 (fun j ↦ (α_L j + α_H j) / 2), fun j ↦ by
    have hD := sub_nonneg.mpr (hLH j); exact ⟨by nlinarith, by nlinarith⟩⟩
theorem locBox_subset_boxOpen {k : ℕ} {α_L α_H : Fin k → ℝ} (hLH : ∀ j, α_L j < α_H j)
    {ε : ℝ} (hε : 0 < ε) :
    locBox α_L α_H ε ⊆ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)) := fun _ hα j ↦
  ⟨by linarith [(hα j).1, mul_pos hε (sub_pos.mpr (hLH j))],
    by linarith [(hα j).2, mul_pos hε (sub_pos.mpr (hLH j))]⟩

/-- Strong convexity of the logistic potential on `𝒜_ε` with `ε`-independent modulus. -/
theorem strongConvexOn_locBox_logisticLink {k : ℕ} (hk : 0 < k) {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {α₀ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j))) {ε : ℝ} (hε : 0 < ε) :
    StrongConvexOn (locBox α_L α_H ε) (logisticStrongConvexModulus hk α_L α_H)
      (linkPotential (logisticLink α_L α_H) α₀) :=
  strongConvexOn_iff_convex.mpr
    ((strongConvexOn_iff_convex.mp (strongConvexOn_linkPotential_logisticLink hk hLH hα₀)).subset
      (locBox_subset_boxOpen hLH hε) (convex_locBox α_L α_H ε))

/-- Coordinatewise clipping to the box `∏ j, [a j, b j]` (`rem::geometry_constants`). -/
def clipBox {k : ℕ} (a b : Fin k → ℝ) (α : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ max (a j) (min (b j) (α j)))
theorem clipBox_def {k : ℕ} (a b : Fin k → ℝ) (α : EuclideanSpace ℝ (Fin k)) :
    clipBox a b α = WithLp.toLp 2 (fun j ↦ max (a j) (min (b j) (α j))) := rfl
@[simp] theorem clipBox_apply {k : ℕ} (a b : Fin k → ℝ) (α : EuclideanSpace ℝ (Fin k))
    (j : Fin k) : clipBox a b α j = max (a j) (min (b j) (α j)) := rfl
theorem clipBox_mem_box {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ j, a j ≤ b j)
    (α : EuclideanSpace ℝ (Fin k)) :
    clipBox a b α ∈ {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (a j) (b j)} :=
  fun j ↦ ⟨le_max_left _ _, max_le (hab j) (min_le_left _ _)⟩

private lemma mem_I_of_box_subset {k : ℕ} {I : Fin k → Set ℝ} {a b : Fin k → ℝ}
    (hab : ∀ j, a j ≤ b j)
    (hB : {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (a j) (b j)} ⊆ boxOpen I)
    (j : Fin k) {u : ℝ} (hu : u ∈ Set.Icc (a j) (b j)) : u ∈ I j := by
  have hx : WithLp.toLp 2 (fun r ↦ if r = j then u else a r) ∈
      {x : EuclideanSpace ℝ (Fin k) | ∀ r, x r ∈ Set.Icc (a r) (b r)} := fun r ↦ by
    rcases eq_or_ne r j with rfl | hr; · simpa using hu
    · simpa [hr] using Set.left_mem_Icc.mpr (hab r)
  simpa using hB hx j

/-- Every `IsC1GainLink` potential is strongly convex on any closed box `B ⊆ boxOpen I`. -/
theorem strongConvexOn_linkPotential_on_box {k : ℕ} {I : Fin k → Set ℝ} {g : Fin k → ℝ → ℝ}
    (hg : IsC1GainLink I g) {α₀ : EuclideanSpace ℝ (Fin k)} (hα₀ : α₀ ∈ boxOpen I)
    {a b : Fin k → ℝ} (hab : ∀ j, a j ≤ b j)
    (hB : {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (a j) (b j)} ⊆ boxOpen I) :
    ∃ m > 0, StrongConvexOn {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (a j) (b j)} m
      (linkPotential g α₀) := by
  have hJI : ∀ j, Set.Icc (a j) (b j) ⊆ I j := fun j _ hu ↦ mem_I_of_box_subset hab hB j hu
  by_cases hk : k = 0
  · subst hk; exact ⟨1, one_pos, strongConvexOn_linkPotential_of_box_deriv_inv_ge
      (J := fun j ↦ Set.Icc (a j) (b j)) hg hα₀ (fun j ↦ Fin.elim0 j) hJI fun j ↦ Fin.elim0 j⟩
  · have hcoord : ∀ j : Fin k, ∃ m_j > 0,
        ∀ u ∈ Set.Icc (a j) (b j), m_j ≤ (deriv (g j) (invCoord (g j) u))⁻¹ := fun j ↦ by
      obtain ⟨u₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a j, Set.left_mem_Icc.mpr (hab j)⟩
        ((continuousOn_deriv_invCoord hg j).mono (hJI j))
      exact ⟨_, deriv_invCoord_pos hg j u₀, fun _ hu ↦ hmin hu⟩
    choose m_j hm_pos hm_le using hcoord
    let m := (Finset.univ : Finset (Fin k)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩) m_j
    exact ⟨m, (Finset.lt_inf'_iff _).mpr fun j _ ↦ hm_pos j,
      strongConvexOn_linkPotential_of_box_deriv_inv_ge hg hα₀ (fun _ ↦ convex_Icc _ _) hJI
        fun j u hu ↦ (Finset.inf'_le m_j (Finset.mem_univ j)).trans (hm_le j u hu)⟩

/-- Coordinatewise clipping uniquely minimizes `bregmanProxObj` on any closed box `B ⊆ boxOpen I`
(`rem::geometry_constants`, lines 997–999, 1584–1586). -/
theorem isMinOn_bregmanProxObj_clipBox {k : ℕ} {I : Fin k → Set ℝ} {g : Fin k → ℝ → ℝ}
    (hg : IsC1GainLink I g) {α₀ α_t ξ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα_t : α_t ∈ boxOpen I) {η : ℝ} (hη : 0 < η)
    {a b : Fin k → ℝ} (hab : ∀ j, a j ≤ b j)
    (hB : {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (a j) (b j)} ⊆ boxOpen I) :
    let B : Set (EuclideanSpace ℝ (Fin k)) := {x | ∀ j, x j ∈ Set.Icc (a j) (b j)}
    let xStar := clipBox a b (vecLink g (vecInvLink g α_t - η • ξ))
    let obj := Optimization.bregmanProxObj (linkPotential g α₀) (innerSL ℝ ξ) η⁻¹ α_t
    xStar ∈ B ∧ IsMinOn obj B xStar ∧ (∀ x ∈ B, x ≠ xStar → obj xStar < obj x) := by
  intro B xStar obj
  have hxStarB : xStar ∈ B := clipBox_mem_box hab _; have hxStarI : xStar ∈ boxOpen I := hB hxStarB
  have hB_conv : Convex ℝ B :=
    fun _ hx _ hy _ _ hc hd hcd j ↦ (convex_Icc _ _) (hx j) (hy j) hc hd hcd
  have hmin : IsMinOn obj B xStar := by
    rw [Optimization.isMinOn_bregmanProxObj_iff_variational
      ((strictConvexOn_linkPotential hg hα₀).convexOn.subset hB hB_conv)
      (inv_nonneg.mpr hη.le) hxStarB (hasFDerivAt_linkPotential hg hα₀ hxStarI).hasFDerivWithinAt]
    intro x hx; rw [(hasFDerivAt_linkPotential hg hα₀ hα_t).fderiv]
    let θ_unc : EuclideanSpace ℝ (Fin k) := vecInvLink g α_t - η • ξ
    let α_unc : EuclideanSpace ℝ (Fin k) := vecLink g θ_unc
    have hsum_eq : η * (innerSL ℝ ξ (x - xStar) +
        η⁻¹ * (innerSL ℝ (vecInvLink g xStar) - innerSL ℝ (vecInvLink g α_t)) (x - xStar)) =
        ∑ j : Fin k, (invCoord (g j) (xStar j) - θ_unc j) * (x j - xStar j) := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
      simp only [innerSL_apply_apply, sub_apply, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply,
        vecInvLink_apply, Real.inner_apply, smul_eq_mul, θ_unc, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hnonneg : 0 ≤ ∑ j : Fin k, (invCoord (g j) (xStar j) - θ_unc j) * (x j - xStar j) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hα_unc_I : α_unc j ∈ I j := (hg j).2.2.2.2.2.2 ▸ ⟨θ_unc j, rfl⟩
      have hinv_unc : invCoord (g j) (α_unc j) = θ_unc j :=
        invCoord_comp_self (hg j).2.2.2.1 (θ_unc j)
      have hsmono := strictMonoOn_invCoord (hg j).2.2.2.1 (hg j).2.2.2.2.2.2
      by_cases hlow : α_unc j < a j
      · have hxStar_j : xStar j = a j := (congrArg (max (a j))
          (min_eq_right (hlow.le.trans (hab j)))).trans (max_eq_left hlow.le)
        have h1 : 0 ≤ invCoord (g j) (xStar j) - θ_unc j :=
          hinv_unc ▸ sub_nonneg.mpr (hsmono hα_unc_I (hxStarI j) (hxStar_j ▸ hlow)).le
        exact mul_nonneg h1 (sub_nonneg.mpr (hxStar_j ▸ (hx j).1))
      · push Not at hlow; by_cases hhigh : b j < α_unc j
        · have hxStar_j : xStar j = b j :=
            (congrArg (max (a j)) (min_eq_left hhigh.le)).trans (max_eq_right (hab j))
          have h1 : invCoord (g j) (xStar j) - θ_unc j ≤ 0 :=
            hinv_unc ▸ sub_nonpos.mpr (hsmono (hxStarI j) hα_unc_I (hxStar_j ▸ hhigh)).le
          exact mul_nonneg_of_nonpos_of_nonpos h1 (sub_nonpos.mpr (hxStar_j ▸ (hx j).2))
        · push Not at hhigh
          rw [show xStar j = α_unc j from (congrArg (max (a j)) (min_eq_right hhigh)).trans
            (max_eq_right hlow), hinv_unc, sub_self, zero_mul]
    exact nonneg_of_mul_nonneg_right (hsum_eq.symm ▸ hnonneg) hη
  refine ⟨hxStarB, hmin, fun x hx hne ↦ ?_⟩
  by_contra hle; push Not at hle
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hmid := hB_conv hx hxStarB hh.le hh.le (by norm_num)
  have hlt := mul_lt_mul_of_pos_left
    ((strictConvexOn_linkPotential hg hα₀).2 (hB hx) hxStarI hne hh hh (by norm_num))
    (inv_pos.mpr hη)
  have hobj : obj ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar) <
      (1 / 2 : ℝ) * obj x + (1 / 2 : ℝ) * obj xStar := by
    simp only [obj, Optimization.bregmanProxObj_def, bregmanDivergence_def, map_add, map_smul,
      map_sub, smul_eq_mul] at hlt ⊢; linear_combination hlt
  have hmin_mid : obj xStar ≤ obj ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar) := hmin hmid
  linarith

/-- Coordinatewise clipping equals `Optimization.bregmanProx` on any closed box `B ⊆ boxOpen I`. -/
theorem bregmanProx_box_eq_clipBox {k : ℕ} {I : Fin k → Set ℝ} {g : Fin k → ℝ → ℝ}
    (hg : IsC1GainLink I g) {α₀ α_t ξ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen I) (hα_t : α_t ∈ boxOpen I) {η : ℝ} (hη : 0 < η)
    {a b : Fin k → ℝ} (hab : ∀ j, a j ≤ b j)
    (hB : {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (a j) (b j)} ⊆ boxOpen I) :
    Optimization.bregmanProx {x | ∀ j, x j ∈ Set.Icc (a j) (b j)}
        (linkPotential g α₀) (innerSL ℝ ξ) η⁻¹ α_t =
      clipBox a b (vecLink g (vecInvLink g α_t - η • ξ)) := by
  obtain ⟨m, hm, hsc⟩ := strongConvexOn_linkPotential_on_box hg hα₀ hab hB
  obtain ⟨hxStar, hmin, -⟩ := isMinOn_bregmanProxObj_clipBox hg hα₀ hα_t hη hab hB
  exact Optimization.bregmanProx_eq_of_isMinOn hsc hm (inv_pos.mpr hη) hxStar hmin

/-- On `𝒜_ε`, `Optimization.bregmanProx` coincides with coordinatewise clipping to `𝒜_ε`. -/
theorem bregmanProx_locBox_eq_clipBox {k : ℕ} {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {g : Fin k → ℝ → ℝ}
    (hg : IsC1GainLink (fun j ↦ Set.Ioo (α_L j) (α_H j)) g)
    {α₀ α_t ξ : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
    (hα_t : α_t ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
    {η ε : ℝ} (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Optimization.bregmanProx (locBox α_L α_H ε)
        (linkPotential g α₀) (innerSL ℝ ξ) η⁻¹ α_t =
      clipBox (fun j ↦ α_L j + ε * (α_H j - α_L j))
        (fun j ↦ α_H j - ε * (α_H j - α_L j)) (vecLink g (vecInvLink g α_t - η • ξ)) :=
  bregmanProx_box_eq_clipBox hg hα₀ hα_t hη
    (fun j ↦ by have hD := (sub_pos.mpr (hLH j)).le; nlinarith) (locBox_subset_boxOpen hLH hε0)

/-- Exact `O(log(1/ε))` Bregman diameter bound for the logistic link on `𝒜_ε`
(`rem::geometry_constants`): `B_{Ψ_g}(α, β) ≤ (∑ j, (α_H j - α_L j)) * log ((1 - ε) / ε)`. -/
theorem bregmanDivergence_logisticLink_le_of_mem_locBox {k : ℕ} {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {α₀ α β : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
    {ε : ℝ} (hε : 0 < ε) (hα : α ∈ locBox α_L α_H ε) (hβ : β ∈ locBox α_L α_H ε) :
    bregmanDivergence (linkPotential (logisticLink α_L α_H) α₀) α β ≤
      (∑ j : Fin k, (α_H j - α_L j)) * Real.log ((1 - ε) / ε) := by
  have hsub := locBox_subset_boxOpen hLH hε
  rw [bregmanDivergence_logisticLink_eq hLH hα₀ (hsub hα) (hsub hβ), Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hD := sub_pos.mpr (hLH j)
  have h1ε : 0 < 1 - ε := by have h1 := (hα j).1; have h2 := (hα j).2; nlinarith [hD]
  have ha1 := sub_pos.mpr (hsub hα j).1; have ha2 := sub_pos.mpr (hsub hα j).2
  have hr1 : (α j - α_L j) / (β j - α_L j) ≤ (1 - ε) / ε :=
    (div_le_div₀ (mul_nonneg h1ε.le hD.le) (by linarith [(hα j).2])
      (mul_pos hε hD) (by linarith [(hβ j).1])).trans_eq (by field_simp [hD.ne'])
  have hr2 : (α_H j - α j) / (α_H j - β j) ≤ (1 - ε) / ε :=
    (div_le_div₀ (mul_nonneg h1ε.le hD.le) (by linarith [(hα j).1])
      (mul_pos hε hD) (by linarith [(hβ j).2])).trans_eq (by field_simp [hD.ne'])
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos ha1 (sub_pos.mpr (hsub hβ j).1)) hr1)
      ha1.le)
    (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos ha2 (sub_pos.mpr (hsub hβ j).2)) hr2)
      ha2.le)).trans_eq (by ring)

/-- `log (1/ε)` form of the logistic Bregman diameter bound on `𝒜_ε`. -/
theorem bregmanDivergence_logisticLink_le_inv_of_mem_locBox {k : ℕ} {α_L α_H : Fin k → ℝ}
    (hLH : ∀ j, α_L j < α_H j) {α₀ α β : EuclideanSpace ℝ (Fin k)}
    (hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (α_L j) (α_H j)))
    {ε : ℝ} (hε : 0 < ε) (hα : α ∈ locBox α_L α_H ε) (hβ : β ∈ locBox α_L α_H ε) :
    bregmanDivergence (linkPotential (logisticLink α_L α_H) α₀) α β ≤
      (∑ j : Fin k, (α_H j - α_L j)) * Real.log ε⁻¹ := by
  by_cases hk : k = 0
  · subst hk; rw [Subsingleton.elim α β]; simp
  · have hD := sub_pos.mpr (hLH ⟨0, Nat.pos_of_ne_zero hk⟩)
    have h1ε : 0 < 1 - ε := by
      have := (hα ⟨0, Nat.pos_of_ne_zero hk⟩).1; have := (hα ⟨0, Nat.pos_of_ne_zero hk⟩).2
      nlinarith [hD]
    have hlog : Real.log ((1 - ε) / ε) ≤ Real.log ε⁻¹ := Real.log_le_log (div_pos h1ε hε)
      (by rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) hε.le)
    exact (bregmanDivergence_logisticLink_le_of_mem_locBox hLH hα₀ hε hα hβ).trans
      (mul_le_mul_of_nonneg_left hlog (Finset.sum_nonneg fun j _ ↦ (sub_pos.mpr (hLH j)).le))
end InteriorLocalization
end Papers.arxiv_2608_09218
