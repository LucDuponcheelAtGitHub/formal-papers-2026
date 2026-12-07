module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07851.ProximalOperators

import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Convergence of the Inconsistent Douglas–Rachford Algorithm (Theorem 3)

Hilbert-space convergence of the relaxed Douglas–Rachford (DR) splitting algorithm for possibly
inconsistent proper convex lower semicontinuous functions from Section 4
(Theorem 3, lines 774–799) of Burachik--Caldwell--Kaya--Moursi
(*Best Approximation Optimal Control for Infeasible Double Integrator and Douglas--Rachford
Algorithm*, `arXiv:2602.07851v2`):

1. Minimal-displacement gap vector `drGapVec f g = P_{closure (dom f - dom g)}(0)`,
   subdifferential-sum attainment set `drPrimalSet f g = {x | v ∈ ∂f(x) + ∂g(x - v)}`, and
   shifted-objective minimizers `drShiftedArgmin f g = argmin(-⟪·, v⟫ + f + g(· - v))`
   (the set `Z` in Theorem 3, `infeasible_DI.tex:782`, with corrected minimal displacement
   `drGapVec f g`).
2. `[Theorem 5.3]{incon2024}` (`existsUnique_drPrimalSet_and_tendsto_relaxedDROpOne`): whenever
   `drPrimalSet f g` is nonempty (strengthening Theorem 3's `argmin` condition
   `(drShiftedArgmin f g).Nonempty`, since `drPrimalSet f g ⊆ drShiftedArgmin f g` can be strict)
   and at least one of `f, g` is uniformly convex, `drPrimalSet f g = {xBar} = drShiftedArgmin f g`
   and the shadow sequences `proximalOp f 1 (T^[n] x)` and
   `proximalOp g 1 (reflectedProx f 1 (T^[n] x))` converge strongly to `xBar` and `xBar - v`.

## Main declarations

* `Papers.arxiv_2602_07851.drDomainDiffClosure`, `Papers.arxiv_2602_07851.drGapVec`,
  `Papers.arxiv_2602_07851.drPrimalSet`, `Papers.arxiv_2602_07851.drShiftedObj`,
  `Papers.arxiv_2602_07851.drShiftedArgmin`
* `Papers.arxiv_2602_07851.drPrimalSet_subset_drShiftedArgmin`,
  `Papers.arxiv_2602_07851.eq_of_mem_drShiftedArgmin_of_isUniformlyConvex`,
  `Papers.arxiv_2602_07851.existsUnique_drPrimalSet_and_tendsto_relaxedDROpOne`

## Source correspondence

* `infeasible_DI.tex`, Section 4 (lines 774–799):
  Theorem 3 (parts (a)–(b)).
-/

public section

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2602_07851

section InconsistentDRDefs

/-- Closure of the difference of effective domains `closure (dom f - dom g)`. -/
def drDomainDiffClosure {X : Type*} [Sub X] [TopologicalSpace X] (f g : X → EReal) : Set X :=
  closure ({x : X | f x ≠ ⊤} - {y : X | g y ≠ ⊤})

/-- Definitional unfolding of `drDomainDiffClosure`. -/
theorem drDomainDiffClosure_def {X : Type*} [Sub X] [TopologicalSpace X] (f g : X → EReal) :
    drDomainDiffClosure f g = closure ({x : X | f x ≠ ⊤} - {y : X | g y ≠ ⊤}) := by
  unfold drDomainDiffClosure; rfl

/-- Membership characterization for `drDomainDiffClosure`. -/
@[simp, grind =] theorem mem_drDomainDiffClosure_iff {X : Type*} [Sub X] [TopologicalSpace X]
    {f g : X → EReal} {z : X} :
    z ∈ drDomainDiffClosure f g ↔ z ∈ closure ({x : X | f x ≠ ⊤} - {y : X | g y ≠ ⊤}) := by
  unfold drDomainDiffClosure; rfl

/-- `drDomainDiffClosure f g` is nonempty when `f` and `g` have nonempty effective domains. -/
theorem nonempty_drDomainDiffClosure {X : Type*} [Sub X] [TopologicalSpace X] {f g : X → EReal}
    (hf : IsProperPotential f) (hg : IsProperPotential g) :
    (drDomainDiffClosure f g).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top; obtain ⟨y₀, hy₀⟩ := hg.exists_ne_top
  rw [drDomainDiffClosure_def]; exact ((Set.Nonempty.sub ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩)).closure

/-- `drDomainDiffClosure f g` is closed. -/
theorem isClosed_drDomainDiffClosure {X : Type*} [Sub X] [TopologicalSpace X] (f g : X → EReal) :
    IsClosed (drDomainDiffClosure f g) := isClosed_closure

/-- `drDomainDiffClosure f g` is convex when `f` and `g` have convex real epigraphs. -/
theorem convex_drDomainDiffClosure {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → EReal} (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) : Convex ℝ (drDomainDiffClosure f g) := by
  rw [drDomainDiffClosure_def]
  exact ((TauCeti.convex_setOf_ne_top hf_conv).sub (TauCeti.convex_setOf_ne_top hg_conv)).closure

/-- The minimal-displacement gap vector `v = P_{closure (dom f - dom g)}(0)`. -/
noncomputable def drGapVec {X : Type*} [NormedAddCommGroup X] (f g : X → EReal) : X :=
  Metric.nearestPointProj (drDomainDiffClosure f g) 0

/-- Definitional unfolding of `drGapVec`. -/
theorem drGapVec_def {X : Type*} [NormedAddCommGroup X] (f g : X → EReal) :
    drGapVec f g = Metric.nearestPointProj (drDomainDiffClosure f g) 0 := by
  unfold drGapVec; rfl

/-- The subdifferential-sum primal attainment set `{x | v ∈ ∂f(x) + ∂g(x - v)}` for
inconsistent DR splitting (`[Theorem 5.3]{incon2024}`; a subset of `drShiftedArgmin f g`). -/
def drPrimalSet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f g : X → EReal) : Set X :=
  {x : X | drGapVec f g ∈
    TauCeti.subdifferential (innerₗ X) f x +
      TauCeti.subdifferential (innerₗ X) g (x - drGapVec f g)}

/-- Definitional unfolding of `drPrimalSet`. -/
theorem drPrimalSet_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f g : X → EReal) :
    drPrimalSet f g = {x : X | drGapVec f g ∈
      TauCeti.subdifferential (innerₗ X) f x +
        TauCeti.subdifferential (innerₗ X) g (x - drGapVec f g)} := by
  unfold drPrimalSet; rfl

/-- Membership characterization for `drPrimalSet`. -/
@[simp, grind =] theorem mem_drPrimalSet_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f g : X → EReal} {x : X} :
    x ∈ drPrimalSet f g ↔ drGapVec f g ∈
      TauCeti.subdifferential (innerₗ X) f x +
        TauCeti.subdifferential (innerₗ X) g (x - drGapVec f g) := by
  unfold drPrimalSet; rfl

/-- The shifted objective `z ↦ -⟪z, v⟫ + f(z) + g(z - v)` associated with inconsistent DR. -/
noncomputable def drShiftedObj {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f g : X → EReal) (z : X) : EReal :=
  ((-⟪z, drGapVec f g⟫_ℝ : ℝ) : EReal) + f z + g (z - drGapVec f g)

/-- Definitional unfolding of `drShiftedObj`. -/
theorem drShiftedObj_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f g : X → EReal) (z : X) :
    drShiftedObj f g z = ((-⟪z, drGapVec f g⟫_ℝ : ℝ) : EReal) + f z + g (z - drGapVec f g) := by
  unfold drShiftedObj; rfl

/-- The global minimizer set `argmin(-⟪·, v⟫ + f + g(· - v))`. -/
def drShiftedArgmin {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f g : X → EReal) : Set X :=
  {x : X | drShiftedObj f g x ≠ ⊤ ∧ ∀ z : X, drShiftedObj f g x ≤ drShiftedObj f g z}

/-- Definitional unfolding of `drShiftedArgmin`. -/
theorem drShiftedArgmin_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f g : X → EReal) :
    drShiftedArgmin f g =
      {x : X | drShiftedObj f g x ≠ ⊤ ∧ ∀ z : X, drShiftedObj f g x ≤ drShiftedObj f g z} := by
  unfold drShiftedArgmin; rfl

/-- Membership characterization for `drShiftedArgmin`. -/
@[grind =] theorem mem_drShiftedArgmin_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f g : X → EReal} {x : X} :
    x ∈ drShiftedArgmin f g ↔
      drShiftedObj f g x ≠ ⊤ ∧ ∀ z : X, drShiftedObj f g x ≤ drShiftedObj f g z := by
  unfold drShiftedArgmin; rfl

end InconsistentDRDefs

section InconsistentDRTheory

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma neg_drGapVec_mem_convexNormalCone {f g : X → EReal}
    (hf : IsProperPotential f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hg : IsProperPotential g) (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) :
    -(drGapVec f g) ∈ convexNormalCone (drDomainDiffClosure f g) (drGapVec f g) := by
  have hne := nonempty_drDomainDiffClosure hf hg
  have hcl := isClosed_drDomainDiffClosure f g
  have hcv := convex_drDomainDiffClosure hf_conv hg_conv
  simpa only [zero_sub, drGapVec_def] using
    VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hne hcl hcv 0

omit [CompleteSpace X] in
private lemma drShiftedObj_ne_bot {f g : X → EReal}
    (hf : IsProperPotential f) (hg : IsProperPotential g) (z : X) :
    drShiftedObj f g z ≠ ⊥ := by
  rw [drShiftedObj_def]
  refine EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hf.ne_bot z⟩,
    hg.ne_bot (z - drGapVec f g)⟩

omit [CompleteSpace X] in
private lemma ne_top_of_drShiftedObj_ne_top {f g : X → EReal}
    (hf : IsProperPotential f) (hg : IsProperPotential g) {x : X}
    (hx : drShiftedObj f g x ≠ ⊤) :
    f x ≠ ⊤ ∧ g (x - drGapVec f g) ≠ ⊤ := by
  rw [drShiftedObj_def] at hx
  refine ⟨fun hft ↦ hx ?_, fun hgt ↦ hx ?_⟩
  · rw [hft, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (hg.ne_bot _)]
  · rw [hgt, EReal.add_top_of_ne_bot
      (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hf.ne_bot x⟩)]

omit [CompleteSpace X] in
private lemma toReal_drShiftedObj_eq {f g : X → EReal}
    (hf : IsProperPotential f) (hg : IsProperPotential g) {x : X}
    (hx : drShiftedObj f g x ≠ ⊤) :
    (drShiftedObj f g x).toReal =
      -⟪x, drGapVec f g⟫_ℝ + (f x).toReal + (g (x - drGapVec f g)).toReal := by
  obtain ⟨hfx, hgx⟩ := ne_top_of_drShiftedObj_ne_top hf hg hx
  have hfx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfx (hf.ne_bot x)).symm
  have hgx_eq : g (x - drGapVec f g) = ((g (x - drGapVec f g)).toReal : EReal) :=
    (EReal.coe_toReal hgx (hg.ne_bot _)).symm
  rw [drShiftedObj_def]
  conv_lhs => rw [hfx_eq, hgx_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]

omit [CompleteSpace X] in
/-- Every point of `drPrimalSet f g` belongs to `drShiftedArgmin f g`. -/
theorem drPrimalSet_subset_drShiftedArgmin {f g : X → EReal}
    (hf : IsProperPotential f) (hg : IsProperPotential g) :
    drPrimalSet f g ⊆ drShiftedArgmin f g := by
  intro xBar hxBar
  rw [mem_drPrimalSet_iff] at hxBar
  obtain ⟨u_star, hu_star, w_star, hw_star, huw⟩ := Set.mem_add.mp hxBar
  set v : X := drGapVec f g
  have hx_fin := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hu_star
  have hxv_fin := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hw_star
  have hobj_top : drShiftedObj f g xBar ≠ ⊤ := by
    rw [drShiftedObj_def]
    exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hx_fin) hxv_fin
  refine ⟨hobj_top, fun z ↦ ?_⟩
  rcases eq_or_ne (f z) ⊤ with hfz | hfz
  · conv_rhs => rw [drShiftedObj_def, hfz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (hg.ne_bot _)]
    exact le_top
  rcases eq_or_ne (g (z - v)) ⊤ with hgz | hgz
  · conv_rhs => rw [drShiftedObj_def, hgz, EReal.add_top_of_ne_bot
      (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hf.ne_bot z⟩)]
    exact le_top
  have hobj_z_top : drShiftedObj f g z ≠ ⊤ := by
    rw [drShiftedObj_def]; exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hfz) hgz
  have hf_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hu_star hfz
  have hg_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hw_star hgz
  rw [innerₗ_apply_apply] at hf_le hg_le
  rw [show (z - v) - (xBar - v) = z - xBar by abel] at hg_le
  have hinner : ⟪z - xBar, u_star⟫_ℝ + ⟪z - xBar, w_star⟫_ℝ = ⟪z, v⟫_ℝ - ⟪xBar, v⟫_ℝ := by
    rw [← inner_add_right, huw, inner_sub_left]
  rw [← EReal.coe_toReal hobj_top (drShiftedObj_ne_bot hf hg xBar),
    ← EReal.coe_toReal hobj_z_top (drShiftedObj_ne_bot hf hg z), EReal.coe_le_coe_iff,
    toReal_drShiftedObj_eq hf hg hobj_top, toReal_drShiftedObj_eq hf hg hobj_z_top]
  linarith

omit [CompleteSpace X] in
private lemma eq_of_midpoint_bound {F G : X → EReal}
    (hF : IsProperPotential F) (hG : IsProperPotential G)
    (hG_conv : Convex ℝ {p : X × ℝ | G p.1 ≤ p.2})
    (hF_uc : IsUniformlyConvex F) (v : X)
    {x₁ x₂ : X}
    (hmin₁ : ∀ z, ((-⟪x₁, v⟫_ℝ : ℝ) : EReal) + F x₁ + G x₁ ≤
      ((-⟪z, v⟫_ℝ : ℝ) : EReal) + F z + G z)
    (hmin₂ : ∀ z, ((-⟪x₂, v⟫_ℝ : ℝ) : EReal) + F x₂ + G x₂ ≤
      ((-⟪z, v⟫_ℝ : ℝ) : EReal) + F z + G z)
    (hx₁F : F x₁ ≠ ⊤) (hx₁G : G x₁ ≠ ⊤) (hx₂F : F x₂ ≠ ⊤) (hx₂G : G x₂ ≠ ⊤) :
    x₁ = x₂ := by
  obtain ⟨-, φ, hφ, huc⟩ := hF_uc
  set m : X := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hm_eq : (1 - (1 / 2 : ℝ)) • x₁ + (1 / 2 : ℝ) • x₂ = m := by dsimp only [m]; module
  have hFx₁ : F x₁ = ((F x₁).toReal : EReal) := (EReal.coe_toReal hx₁F (hF.ne_bot x₁)).symm
  have hFx₂ : F x₂ = ((F x₂).toReal : EReal) := (EReal.coe_toReal hx₂F (hF.ne_bot x₂)).symm
  have hF_mid := huc (lam := 1 / 2) ⟨by norm_num, by norm_num⟩ (x := x₁) (y := x₂)
  rw [hm_eq, hFx₁, hFx₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hF_mid
  have hG_mid := TauCeti.le_coe_of_convex_epigraph hG_conv hx₁G hx₂G
    (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hm_eq] at hG_mid
  have hφ_fin : φ ‖x₁ - x₂‖ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (by norm_num),
      EReal.add_top_of_ne_bot (hF.ne_bot m)] at hF_mid
    exact EReal.coe_ne_top _ (top_le_iff.mp hF_mid)
  have hFm_fin : F m ≠ ⊤ := fun htop ↦ by
    have hnb : ((1 / 2 * (1 - 1 / 2) : ℝ) : EReal) * (φ ‖x₁ - x₂‖ : EReal) ≠ ⊥ := by
      rw [← EReal.coe_ennreal_toReal hφ_fin, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    rw [htop, EReal.top_add_of_ne_bot hnb] at hF_mid
    exact EReal.coe_ne_top _ (top_le_iff.mp hF_mid)
  have hGm_fin : G m ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hG_mid
  have hF_real : (F m).toReal + (1 / 4 : ℝ) * (φ ‖x₁ - x₂‖).toReal ≤
      (1 / 2 : ℝ) * (F x₁).toReal + (1 / 2 : ℝ) * (F x₂).toReal := by
    rw [← EReal.coe_toReal hFm_fin (hF.ne_bot m), ← EReal.coe_ennreal_toReal hφ_fin,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hF_mid
    linarith
  have hG_real : (G m).toReal ≤ (1 / 2 : ℝ) * (G x₁).toReal + (1 / 2 : ℝ) * (G x₂).toReal := by
    rw [← EReal.coe_toReal hGm_fin (hG.ne_bot m), EReal.coe_le_coe_iff] at hG_mid
    linarith
  have hobj_real (z : X) (hzF : F z ≠ ⊤) (hzG : G z ≠ ⊤) :
      (((-⟪z, v⟫_ℝ : ℝ) : EReal) + F z + G z) =
        ((-⟪z, v⟫_ℝ + (F z).toReal + (G z).toReal : ℝ) : EReal) := by
    have hzF' : F z = ((F z).toReal : EReal) := (EReal.coe_toReal hzF (hF.ne_bot z)).symm
    have hzG' : G z = ((G z).toReal : EReal) := (EReal.coe_toReal hzG (hG.ne_bot z)).symm
    conv_lhs => rw [hzF', hzG', ← EReal.coe_add, ← EReal.coe_add]
  have h1 := hmin₁ m
  have h2 := hmin₂ m
  rw [hobj_real x₁ hx₁F hx₁G, hobj_real m hFm_fin hGm_fin, EReal.coe_le_coe_iff] at h1
  rw [hobj_real x₂ hx₂F hx₂G, hobj_real m hFm_fin hGm_fin, EReal.coe_le_coe_iff] at h2
  have hin_m : -⟪m, v⟫_ℝ = (1 / 2 : ℝ) * (-⟪x₁, v⟫_ℝ) + (1 / 2 : ℝ) * (-⟪x₂, v⟫_ℝ) := by
    dsimp only [m]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hφ_le : (φ ‖x₁ - x₂‖).toReal ≤ 0 := by linarith
  have hφ0 : φ ‖x₁ - x₂‖ = 0 := by
    rw [← ENNReal.ofReal_toReal hφ_fin, le_antisymm hφ_le ENNReal.toReal_nonneg,
      ENNReal.ofReal_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp ((hφ.eq_zero_iff (norm_nonneg _)).mp hφ0))

omit [CompleteSpace X] in
/-- If `f` or `g` is uniformly convex, `drShiftedArgmin f g` has at most one element. -/
theorem eq_of_mem_drShiftedArgmin_of_isUniformlyConvex {f g : X → EReal}
    (hf : IsProperPotential f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hg : IsProperPotential g) (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2})
    (huc : IsUniformlyConvex f ∨ IsUniformlyConvex g)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ drShiftedArgmin f g) (hx₂ : x₂ ∈ drShiftedArgmin f g) : x₁ = x₂ := by
  set v : X := drGapVec f g
  obtain ⟨hx₁_top, hx₁_min⟩ := mem_drShiftedArgmin_iff.mp hx₁
  obtain ⟨hx₂_top, hx₂_min⟩ := mem_drShiftedArgmin_iff.mp hx₂
  obtain ⟨hf₁, hg₁⟩ := ne_top_of_drShiftedObj_ne_top hf hg hx₁_top
  obtain ⟨hf₂, hg₂⟩ := ne_top_of_drShiftedObj_ne_top hf hg hx₂_top
  let gShift : X → EReal := fun z ↦ g (z - v)
  have hgS_prop : IsProperPotential gShift := ⟨fun z ↦ hg.ne_bot (z - v),
    let ⟨z₀, hz₀⟩ := hg.exists_ne_top; ⟨z₀ + v, by dsimp only [gShift]; rwa [add_sub_cancel_right]⟩⟩
  have hgS_conv : Convex ℝ {p : X × ℝ | gShift p.1 ≤ p.2} := fun a ha b hb s t hs ht hst ↦ by
    have hmem := hg_conv (x := (a.1 - v, a.2)) (y := (b.1 - v, b.2)) ha hb hs ht hst
    have hfst : s • a.1 + t • b.1 - v = s • (a.1 - v) + t • (b.1 - v) := by
      rw [smul_sub, smul_sub, show s • a.1 - s • v + (t • b.1 - t • v) =
        s • a.1 + t • b.1 - (s + t) • v by rw [add_smul]; abel, hst, one_smul]
    simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, gShift, hfst] using hmem
  rcases huc with hf_uc | hg_uc
  · exact eq_of_midpoint_bound hf hgS_prop hgS_conv hf_uc v
      (fun z ↦ by simpa only [drShiftedObj_def] using hx₁_min z)
      (fun z ↦ by simpa only [drShiftedObj_def] using hx₂_min z) hf₁ hg₁ hf₂ hg₂
  · obtain ⟨-, φ, hφ, hg_uc_with⟩ := hg_uc
    have hgS_uc : IsUniformlyConvex gShift := ⟨hgS_prop, φ, hφ, fun {x y lam} hlam ↦ by
      have h := hg_uc_with hlam (x := x - v) (y := y - v)
      have hcomb : (1 - lam) • (x - v) + lam • (y - v) = ((1 - lam) • x + lam • y) - v := by
        module
      simpa only [gShift, hcomb, show (x - v) - (y - v) = x - y by abel] using h⟩
    have hmin_swap (x₀ : X) (hx₀ : ∀ z, drShiftedObj f g x₀ ≤ drShiftedObj f g z) (z : X) :
        ((-⟪x₀, v⟫_ℝ : ℝ) : EReal) + gShift x₀ + f x₀ ≤
          ((-⟪z, v⟫_ℝ : ℝ) : EReal) + gShift z + f z := by
      have h := hx₀ z; rw [drShiftedObj_def, drShiftedObj_def] at h; dsimp only [v]
      simpa only [add_assoc, add_comm (f x₀) (g (x₀ - drGapVec f g)),
        add_comm (f z) (g (z - drGapVec f g)), gShift] using h
    exact eq_of_midpoint_bound hgS_prop hf hf_conv hgS_uc v
      (hmin_swap x₁ hx₁_min) (hmin_swap x₂ hx₂_min) hg₁ hf₁ hg₂ hf₂

private lemma sub_smul_drGapVec_mem_subdifferential {f g : X → EReal}
    (hf : IsProperPotential f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hg : IsProperPotential g) (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2})
    {xBar u_star w_star : X} (hu : u_star ∈ TauCeti.subdifferential (innerₗ X) f xBar)
    (hw : w_star ∈ TauCeti.subdifferential (innerₗ X) g (xBar - drGapVec f g))
    {c : ℝ} (hc : 0 ≤ c) :
    u_star - c • drGapVec f g ∈ TauCeti.subdifferential (innerₗ X) f xBar ∧
      w_star + c • drGapVec f g ∈ TauCeti.subdifferential (innerₗ X) g (xBar - drGapVec f g) := by
  set v : X := drGapVec f g
  have hnorm_v := neg_drGapVec_mem_convexNormalCone hf hf_conv hg hg_conv
  have hfx_fin : f xBar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hu
  have hgx_fin : g (xBar - v) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hw
  refine ⟨(TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ X)
      hf.ne_bot hfx_fin).2 fun y hy ↦ ?_,
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ X)
      hg.ne_bot hgx_fin).2 fun z hz ↦ ?_⟩
  · have hle_cone := hnorm_v.2 (y - (xBar - v)) (subset_closure (Set.sub_mem_sub hy hgx_fin))
    rw [show (y - (xBar - v)) - v = y - xBar by abel, inner_neg_left] at hle_cone
    have hf_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hu hy
    rw [innerₗ_apply_apply] at hf_le ⊢
    have hcomm : ⟪y - xBar, v⟫_ℝ = ⟪v, y - xBar⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right, real_inner_smul_right, hcomm]; nlinarith
  · have hle_cone := hnorm_v.2 (xBar - z) (subset_closure (Set.sub_mem_sub hfx_fin hz))
    rw [show (xBar - z) - v = -(z - (xBar - v)) by abel, inner_neg_left, inner_neg_right,
      neg_neg] at hle_cone
    have hg_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hw hz
    rw [innerₗ_apply_apply] at hg_le ⊢
    have hcomm : ⟪z - (xBar - v), v⟫_ℝ = ⟪v, z - (xBar - v)⟫_ℝ := real_inner_comm _ _
    rw [inner_add_right, real_inner_smul_right, hcomm]; nlinarith

omit [CompleteSpace X] in
private lemma reflectedProx_norm_sub_sq_le_of_isFirmlyNonexpansiveWithModulus {h : X → EReal}
    {φ : ℝ → ℝ≥0∞} (hmod : IsFirmlyNonexpansiveWithModulus φ (proximalOp h 1)) (x y : X) :
    φ ‖proximalOp h 1 x - proximalOp h 1 y‖ ≠ ⊤ ∧
      ‖reflectedProx h 1 x - reflectedProx h 1 y‖ ^ 2 +
        4 * (φ ‖proximalOp h 1 x - proximalOp h 1 y‖).toReal ≤ ‖x - y‖ ^ 2 := by
  set px := proximalOp h 1 x; set py := proximalOp h 1 y
  have hineq := hmod x y
  have hφ_fin : φ ‖px - py‖ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hineq
    exact EReal.coe_ne_top _ (top_le_iff.mp hineq)
  refine ⟨hφ_fin, ?_⟩
  rw [← EReal.coe_ennreal_toReal hφ_fin, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  have hsub : reflectedProx h 1 x - reflectedProx h 1 y = (2 : ℝ) • (px - py) - (x - y) := by
    simp only [reflectedProx_apply]; module
  have hexp : ‖(2 : ℝ) • (px - py) - (x - y)‖ ^ 2 =
      4 * ‖px - py‖ ^ 2 - 4 * ⟪px - py, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real ((2 : ℝ) • (px - py)) (x - y), norm_smul, Real.norm_ofNat,
      real_inner_smul_left]; ring
  rw [hsub, hexp]; linarith

private lemma firmlyNonexpansiveWithModulus_proximalOp_one {h : X → EReal}
    (hh : IsProperPotential h) (hconv : Convex ℝ {p : X × ℝ | h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous h) (huc : IsUniformlyConvex h) :
    ∃ φ : ℝ → ℝ≥0∞, IsIncreasingModulus φ ∧
      IsFirmlyNonexpansiveWithModulus φ (proximalOp h 1) := by
  obtain ⟨hinc, -, -, hmono⟩ := isMonotoneWithModulus_two_mul_biconj_subdifferential huc
  refine ⟨fun t ↦ 2 * scalarConj (scalarConj (uniformConvexityGauge h)) t, hinc, ?_⟩
  have hres := (isMonotoneWithModulus_iff_isFirmlyNonexpansiveWithModulus_resolvent_one
    (MonotoneOperator.isMaximalMonotone_subdifferential hh hconv hlsc) _).mp hmono
  have heq : MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ X) h) 1 =
      proximalOp h 1 := funext fun u ↦
    MonotoneOperator.resolvent_subdifferential_eq_proximalOp hh hconv hlsc zero_lt_one u
  rwa [heq] at hres

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
private lemma dr_telescoping_step
    {φ : ℝ → ℝ≥0∞} (hφ : IsIncreasingModulus φ) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {d r : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) (hr : ∀ n, 0 ≤ r n) (hr_fin : ∀ n, φ (r n) ≠ ⊤)
    {p q : ℕ → X} {v : X}
    (hrec : ∀ n, d (n + 1) + 4 * lam * (φ (r n)).toReal +
      4 * lam * (1 - lam) * ‖p n - q n - v‖ ^ 2 ≤ d n) :
    Tendsto r atTop (𝓝 0) ∧ Tendsto (fun n ↦ p n - q n - v) atTop (𝓝 0) := by
  have hlam_pos : 0 < lam := hlam.1
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam.2
  have ha_nn (n : ℕ) : 0 ≤ 4 * lam * (φ (r n)).toReal :=
    mul_nonneg (mul_nonneg (by norm_num) hlam_pos.le) ENNReal.toReal_nonneg
  have hb_nn (n : ℕ) : 0 ≤ 4 * lam * (1 - lam) * ‖p n - q n - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam_pos.le) h1m.le) (sq_nonneg _)
  have hqf := quasi_fejer_additive hd (fun n ↦ add_nonneg (ha_nn n) (hb_nn n))
    (fun _ ↦ le_rfl) (fun n ↦ by linarith [hrec n]) summable_zero
  have hφ_lim := squeeze_zero ha_nn (fun n ↦ le_add_of_nonneg_right (hb_nn n)) hqf.2.1
  have hgap_lim := squeeze_zero hb_nn (fun n ↦ le_add_of_nonneg_left (ha_nn n)) hqf.2.1
  have hφ_toReal : Tendsto (fun n ↦ (φ (r n)).toReal) atTop (𝓝 0) := by
    have hm := hφ_lim.const_mul (4 * lam)⁻¹; rw [mul_zero] at hm
    exact hm.congr fun n ↦ by field_simp [hlam_pos.ne']
  have hofReal : Tendsto (fun n ↦ φ (r n)) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hφ_toReal; rw [ENNReal.ofReal_zero] at h0
    exact h0.congr fun n ↦ ENNReal.ofReal_toReal (hr_fin n)
  have hr_lim : Tendsto r atTop (𝓝 0) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
    filter_upwards [hofReal.eventually (Iio_mem_nhds (hφ.1.2 ε hε))] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr n)]
    by_contra! hge; exact not_lt_of_ge (hφ.2 hε.le (hr n) hge) hn
  have hgap_sq : Tendsto (fun n ↦ ‖p n - q n - v‖ ^ 2) atTop (𝓝 0) := by
    have hm := hgap_lim.const_mul (4 * lam * (1 - lam))⁻¹; rw [mul_zero] at hm
    exact hm.congr fun n ↦ by field_simp [hlam_pos.ne', h1m.ne']
  have hgap_norm : Tendsto (fun n ↦ ‖p n - q n - v‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hgap_sq
  exact ⟨hr_lim, tendsto_zero_iff_norm_tendsto_zero.mpr hgap_norm⟩

private lemma dr_anchor_step {f g : X → EReal}
    (hf : IsProperPotential f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : IsProperPotential g) (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {xBar u_star w_star : X}
    (hu_star : u_star ∈ TauCeti.subdifferential (innerₗ X) f xBar)
    (hw_star : w_star ∈ TauCeti.subdifferential (innerₗ X) g (xBar - drGapVec f g))
    (huw : u_star + w_star = drGapVec f g) {lam : ℝ} (hlam_pos : 0 < lam) (n : ℕ) :
    proximalOp f 1 ((xBar + u_star) - (2 * lam * (n : ℝ)) • drGapVec f g) = xBar ∧
      reflectedProx f 1 ((xBar + u_star) - (2 * lam * (n : ℝ)) • drGapVec f g) =
        (xBar - u_star) + (2 * lam * (n : ℝ)) • drGapVec f g ∧
      proximalOp g 1 (reflectedProx f 1
        ((xBar + u_star) - (2 * lam * (n : ℝ)) • drGapVec f g)) = xBar - drGapVec f g ∧
      relaxedDROpOne f g lam ((xBar + u_star) - (2 * lam * (n : ℝ)) • drGapVec f g) =
        (xBar + u_star) - (2 * lam * ((n + 1 : ℕ) : ℝ)) • drGapVec f g := by
  set v : X := drGapVec f g
  have hcn_nn : 0 ≤ 2 * lam * (n : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two hlam_pos.le) (Nat.cast_nonneg n)
  have hsub := sub_smul_drGapVec_mem_subdifferential hf hf_conv hg hg_conv hu_star hw_star hcn_nn
  set zStar : X := (xBar + u_star) - (2 * lam * (n : ℝ)) • v
  have hp : proximalOp f 1 zStar = xBar := by
    symm
    rw [eq_proximalOp_iff_mem_subdifferential hf hf_conv hf_lsc zero_lt_one,
      NNReal.coe_one, inv_one, one_smul,
      show zStar - xBar = u_star - (2 * lam * (n : ℝ)) • v from by dsimp only [zStar]; abel]
    exact hsub.1
  have hr : reflectedProx f 1 zStar = (xBar - u_star) + (2 * lam * (n : ℝ)) • v := by
    rw [reflectedProx_apply, hp]; dsimp only [zStar]; module
  have hq : proximalOp g 1 (reflectedProx f 1 zStar) = xBar - v := by
    symm
    rw [eq_proximalOp_iff_mem_subdifferential hg hg_conv hg_lsc zero_lt_one,
      NNReal.coe_one, inv_one, one_smul,
      show reflectedProx f 1 zStar - (xBar - v) = w_star + (2 * lam * (n : ℝ)) • v from by
        rw [hr, ← huw]; abel]
    exact hsub.2
  refine ⟨hp, hr, hq, ?_⟩
  rw [relaxedDROpOne_apply, relaxedDROp_eq_add_smul_sub, hp,
    show (2 : ℝ) • xBar - zStar = reflectedProx f 1 zStar from by rw [reflectedProx_apply, hp], hq]
  dsimp only [zStar]; push_cast; module

/-- Convergence of the relaxed Douglas–Rachford splitting algorithm for possibly inconsistent
proper convex lower semicontinuous functions `f` and `g` (`[Theorem 5.3]{incon2024}`, invoked in
Theorem 3's proof; assumes `(drPrimalSet f g).Nonempty`, strengthening Theorem 3's printed `argmin`
hypothesis `(drShiftedArgmin f g).Nonempty`). -/
theorem existsUnique_drPrimalSet_and_tendsto_relaxedDROpOne {f g : X → EReal}
    (hf : IsProperPotential f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : IsProperPotential g) (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hZ : (drPrimalSet f g).Nonempty)
    (huc : IsUniformlyConvex f ∨ IsUniformlyConvex g) :
    ∃ xBar : X, (drPrimalSet f g = {xBar} ∧ drShiftedArgmin f g = {xBar}) ∧
      ∀ x : X,
        Tendsto (fun n : ℕ ↦ proximalOp f 1 ((relaxedDROpOne f g lam)^[n] x))
          atTop (𝓝 xBar) ∧
        Tendsto (fun n : ℕ ↦ proximalOp g 1 (reflectedProx f 1 ((relaxedDROpOne f g lam)^[n] x)))
          atTop (𝓝 (xBar - drGapVec f g)) := by
  obtain ⟨xBar, hxBar⟩ := hZ
  have hxBar_argmin : xBar ∈ drShiftedArgmin f g :=
    drPrimalSet_subset_drShiftedArgmin hf hg hxBar
  have hZ_eq : drPrimalSet f g = {xBar} := by
    ext y
    exact ⟨fun hy ↦ Set.mem_singleton_iff.mpr (eq_of_mem_drShiftedArgmin_of_isUniformlyConvex
        hf hf_conv hg hg_conv huc (drPrimalSet_subset_drShiftedArgmin hf hg hy) hxBar_argmin),
      fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hxBar⟩
  have hArg_eq : drShiftedArgmin f g = {xBar} := by
    ext y
    exact ⟨fun hy ↦ Set.mem_singleton_iff.mpr (eq_of_mem_drShiftedArgmin_of_isUniformlyConvex
        hf hf_conv hg hg_conv huc hy hxBar_argmin),
      fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hxBar_argmin⟩
  refine ⟨xBar, ⟨hZ_eq, hArg_eq⟩, fun x ↦ ?_⟩
  rw [mem_drPrimalSet_iff] at hxBar
  obtain ⟨u_star, hu_star, w_star, hw_star, huw⟩ := Set.mem_add.mp hxBar
  set v : X := drGapVec f g
  set T : X → X := relaxedDROpOne f g lam
  have hlam_pos : 0 < lam := hlam.1
  let zStar : ℕ → X := fun n ↦ (xBar + u_star) - (2 * lam * (n : ℝ)) • v
  have hA (n : ℕ) := dr_anchor_step hf hf_conv hf_lsc hg hg_conv hg_lsc hu_star hw_star huw
    hlam_pos n
  let z : ℕ → X := fun n ↦ T^[n] x
  let p : ℕ → X := fun n ↦ proximalOp f 1 (z n)
  let r : ℕ → X := fun n ↦ reflectedProx f 1 (z n)
  let q : ℕ → X := fun n ↦ proximalOp g 1 (r n)
  let s : ℕ → X := fun n ↦ reflectedProx g 1 (r n)
  have hRf_lip := lipschitzWith_one_reflectedProx hf hf_conv hf_lsc zero_lt_one
  have hRg_lip := lipschitzWith_one_reflectedProx hg hg_conv hg_lsc zero_lt_one
  have hstep_base (n : ℕ) :
      ‖z (n + 1) - zStar (n + 1)‖ ^ 2 + 4 * lam * (1 - lam) * ‖p n - q n - v‖ ^ 2 ≤
        (1 - lam) * ‖z n - zStar n‖ ^ 2 +
          lam * ‖s n - reflectedProx g 1 (reflectedProx f 1 (zStar n))‖ ^ 2 := by
    have hz1 : z (n + 1) = (1 - lam) • z n + lam • s n := by
      dsimp only [z, s, r]
      rw [show (n + 1 : ℕ) = Nat.succ n from rfl, Function.iterate_succ_apply']
      dsimp only [T]; rw [relaxedDROpOne_apply, relaxedDROp_apply]
    have hzs1 : zStar (n + 1) =
        (1 - lam) • zStar n + lam • reflectedProx g 1 (reflectedProx f 1 (zStar n)) := by
      have hstep := (hA n).2.2.2
      change zStar (n + 1) = _
      dsimp only [zStar] at hstep ⊢
      push_cast at hstep ⊢
      rw [← hstep, relaxedDROpOne_apply, relaxedDROp_apply]
    have hcomb : z (n + 1) - zStar (n + 1) = (1 - lam) • (z n - zStar n) +
        lam • (s n - reflectedProx g 1 (reflectedProx f 1 (zStar n))) := by
      rw [hz1, hzs1]; module
    have hdiff : (z n - zStar n) -
        (s n - reflectedProx g 1 (reflectedProx f 1 (zStar n))) = (2 : ℝ) • ((p n - q n) - v) := by
      have hzs : z n - s n = (2 : ℝ) • (p n - q n) := by
        dsimp only [s, r, p, q]; rw [reflectedProx_apply, reflectedProx_apply]; module
      have hstar : zStar n - reflectedProx g 1 (reflectedProx f 1 (zStar n)) = (2 : ℝ) • v := by
        rw [reflectedProx_apply, (hA n).2.2.1, (hA n).2.1]; dsimp only [zStar]; module
      rw [show (z n - zStar n) - (s n - reflectedProx g 1 (reflectedProx f 1 (zStar n))) =
        (z n - s n) - (zStar n - reflectedProx g 1 (reflectedProx f 1 (zStar n))) by abel,
        hzs, hstar, ← smul_sub]
    rw [hcomb, norm_one_sub_smul_add_smul_sq, hdiff, norm_smul, Real.norm_ofNat, mul_pow]
    linarith
  rcases huc with hf_uc | hg_uc
  · obtain ⟨φ, hφ, hmod⟩ := firmlyNonexpansiveWithModulus_proximalOp_one hf hf_conv hf_lsc hf_uc
    have hR_bound (n : ℕ) : φ ‖p n - xBar‖ ≠ ⊤ ∧
        ‖r n - reflectedProx f 1 (zStar n)‖ ^ 2 + 4 * (φ ‖p n - xBar‖).toReal ≤
          ‖z n - zStar n‖ ^ 2 := by
      have hb := reflectedProx_norm_sub_sq_le_of_isFirmlyNonexpansiveWithModulus
        hmod (z n) (zStar n)
      dsimp only [p, r, zStar] at hb ⊢
      rwa [(hA n).1] at hb
    have hS_le (n : ℕ) : ‖s n - reflectedProx g 1 (reflectedProx f 1 (zStar n))‖ ^ 2 ≤
        ‖r n - reflectedProx f 1 (zStar n)‖ ^ 2 := by
      have hd : ‖s n - reflectedProx g 1 (reflectedProx f 1 (zStar n))‖ ≤
          ‖r n - reflectedProx f 1 (zStar n)‖ := by
        simpa [s, dist_eq_norm] using hRg_lip.dist_le_mul (r n) (reflectedProx f 1 (zStar n))
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    obtain ⟨hp_norm_lim, hgap_vec⟩ := dr_telescoping_step hφ hlam
      (d := fun n ↦ ‖z n - zStar n‖ ^ 2) (r := fun n ↦ ‖p n - xBar‖)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_nonneg _) (fun n ↦ (hR_bound n).1) fun n ↦ by
        have h1 := hstep_base n
        have h2 := mul_le_mul_of_nonneg_left (hS_le n) hlam_pos.le
        have h3 := mul_le_mul_of_nonneg_left (hR_bound n).2 hlam_pos.le
        linarith
    have hp_lim : Tendsto p atTop (𝓝 xBar) := tendsto_iff_norm_sub_tendsto_zero.mpr hp_norm_lim
    have hq_lim : Tendsto q atTop (𝓝 (xBar - v)) := by
      have hsub := (hp_lim.sub hgap_vec).sub (tendsto_const_nhds (x := v))
      rw [sub_zero] at hsub; exact hsub.congr fun n ↦ by abel
    exact ⟨hp_lim, hq_lim⟩
  · obtain ⟨φ, hφ, hmod⟩ := firmlyNonexpansiveWithModulus_proximalOp_one hg hg_conv hg_lsc hg_uc
    have hS_bound (n : ℕ) : φ ‖q n - (xBar - v)‖ ≠ ⊤ ∧
        ‖s n - reflectedProx g 1 (reflectedProx f 1 (zStar n))‖ ^ 2 +
          4 * (φ ‖q n - (xBar - v)‖).toReal ≤ ‖r n - reflectedProx f 1 (zStar n)‖ ^ 2 := by
      have hb := reflectedProx_norm_sub_sq_le_of_isFirmlyNonexpansiveWithModulus hmod (r n)
        (reflectedProx f 1 (zStar n))
      dsimp only [s, q, zStar] at hb ⊢
      rwa [(hA n).2.2.1] at hb
    have hR_le (n : ℕ) : ‖r n - reflectedProx f 1 (zStar n)‖ ^ 2 ≤ ‖z n - zStar n‖ ^ 2 := by
      have hd : ‖r n - reflectedProx f 1 (zStar n)‖ ≤ ‖z n - zStar n‖ := by
        simpa [r, dist_eq_norm] using hRf_lip.dist_le_mul (z n) (zStar n)
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    obtain ⟨hq_norm_lim, hgap_vec⟩ := dr_telescoping_step hφ hlam
      (d := fun n ↦ ‖z n - zStar n‖ ^ 2) (r := fun n ↦ ‖q n - (xBar - v)‖)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_nonneg _) (fun n ↦ (hS_bound n).1) fun n ↦ by
        have h1 := hstep_base n
        have h2 := mul_le_mul_of_nonneg_left ((hS_bound n).2.trans (hR_le n)) hlam_pos.le
        linarith
    have hq_lim : Tendsto q atTop (𝓝 (xBar - v)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hq_norm_lim
    have hp_lim : Tendsto p atTop (𝓝 xBar) := by
      have hadd := (hgap_vec.add hq_lim).add (tendsto_const_nhds (x := v))
      rw [zero_add, sub_add_cancel] at hadd; exact hadd.congr fun n ↦ by abel
    exact ⟨hp_lim, hq_lim⟩

end InconsistentDRTheory

end Papers.arxiv_2602_07851
