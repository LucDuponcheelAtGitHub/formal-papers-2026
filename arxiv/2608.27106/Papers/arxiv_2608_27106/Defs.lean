module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana-Elena Mirciu, Martin Benning, Elena
   Resmerita, "Primal-dual methods and acceleration for Morozov and equality constrained
   regularization", arXiv:2608.27106, https://arxiv.org/abs/2608.27106. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Section 2 Preliminaries: Bregman Divergences, Exact/Noisy Setup, and Generalized Schmidt Lemma

Shared mathematical definitions and Section 2 results for `arXiv:2608.27106v1` (compiled `.tex`
Section 2, lines 321–538, and Appendix A.1, lines 2699–2731):

## Main declarations
- Subgradient-based Bregman divergence `bregmanDiv` and symmetric Bregman divergence
  `symmBregmanDiv` over real dual pairs `(E, F, B)`, with bridges to
  `Optimization.subgradBregmanDiv` and `bregmanDivergence`, nonnegativity, three-point identity,
  and ergodic Jensen inequalities.
- Smoothness predicate `IsExpSmooth`, exact data fidelity `exactDataFidelity`, constrained-vs-
  composite equivalence `exact_problem_equiv_composite`, source condition `SourceCondition`,
  subgradient optimality equivalences, Fenchel dual `fenchelDualObj`, Lagrangian `lagrangian`,
  and saddle-point characterization `sourceCondition_iff_isSaddlePoint`.
- Generalized Schmidt sequence-boundedness theorem `lemma_schmidt_gen` and quadratic Schmidt bound
  `lemma_schmidt`.

## Source correspondence
- `(A4)` (`IsExpSmooth`), `(A5)` (`exact_optimality_from_A5`), `(A6)` (`SourceCondition`).
- Equations (3)–(9) and (14) (constrained/composite problem, `H_f`, optimality conditions,
  Fenchel dual, and saddle-point problem).
- Theorem 2.1 (`lemma_schmidt_gen`, L513; proof in Appendix A.1, L2699) and Proposition 2.2
  (`lemma_schmidt`, L529).
-/

public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2608_27106

/-! ### Bregman and symmetric Bregman divergences over real dual pairs -/

section BregmanDivergenceDualPair

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- Bregman divergence `D_g^ξ(x, y) = g(x) - g(y) - B (x - y) ξ` of an extended-real functional
`g : E → EReal` anchored at `y` with subgradient `ξ : F`, evaluated via real representatives;
analytical properties are guarded by finiteness (`g x ≠ ⊥`, `g x ≠ ⊤`) or subgradient
membership. -/
@[expose] noncomputable def bregmanDiv (g : E → EReal) (ξ : F) (x y : E) : ℝ :=
  (g x).toReal - (g y).toReal - B (x - y) ξ

theorem bregmanDiv_def (g : E → EReal) (ξ : F) (x y : E) :
    bregmanDiv B g ξ x y = (g x).toReal - (g y).toReal - B (x - y) ξ := rfl

@[simp, grind =]
theorem bregmanDiv_self (g : E → EReal) (ξ : F) (x : E) :
    bregmanDiv B g ξ x x = 0 := by
  simp [bregmanDiv_def]

/-- Symmetric Bregman divergence `D_g^s(x, y) = D_g(x, y) + D_g(y, x)` anchored by `ξx` at `x`
and `ξy` at `y`. -/
@[expose] noncomputable def symmBregmanDiv (g : E → EReal) (ξx ξy : F) (x y : E) : ℝ :=
  bregmanDiv B g ξy x y + bregmanDiv B g ξx y x

theorem symmBregmanDiv_def (g : E → EReal) (ξx ξy : F) (x y : E) :
    symmBregmanDiv B g ξx ξy x y = bregmanDiv B g ξy x y + bregmanDiv B g ξx y x := rfl

@[simp, grind =]
theorem symmBregmanDiv_self (g : E → EReal) (ξ : F) (x : E) :
    symmBregmanDiv B g ξ ξ x x = 0 := by
  simp [symmBregmanDiv_def]

theorem bregmanDiv_add_const {g : E → EReal} {c : ℝ} {ξ : F} {x y : E}
    (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤) (hy_bot : g y ≠ ⊥) (hy_top : g y ≠ ⊤) :
    bregmanDiv B (fun z ↦ g z + (c : EReal)) ξ x y = bregmanDiv B g ξ x y := by
  set rx : ℝ := (g x).toReal
  set ry : ℝ := (g y).toReal
  have hrx : g x = (rx : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  have hry : g y = (ry : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
  rw [bregmanDiv_def, bregmanDiv_def, hrx, hry, ← EReal.coe_add, ← EReal.coe_add,
    EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
  ring

theorem bregmanDiv_add_coe {g : E → EReal} {h : E → ℝ} {η ζ : F} {x y : E}
    (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤) (hy_bot : g y ≠ ⊥) (hy_top : g y ≠ ⊤) :
    bregmanDiv B (fun z ↦ g z + (h z : EReal)) (η + ζ) x y =
      bregmanDiv B g η x y + bregmanDiv B (fun z ↦ (h z : EReal)) ζ x y := by
  set rx : ℝ := (g x).toReal
  set ry : ℝ := (g y).toReal
  have hrx : g x = (rx : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  have hry : g y = (ry : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
  rw [bregmanDiv_def, bregmanDiv_def, bregmanDiv_def, hrx, hry, ← EReal.coe_add,
    ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe,
    EReal.toReal_coe, EReal.toReal_coe, map_add]
  ring

theorem bregmanDiv_nonneg_of_mem_subdifferential {g : E → EReal} {ξ : F} {x y : E}
    (hξ : ξ ∈ TauCeti.subdifferential B g y) (hx : g x ≠ ⊤) :
    0 ≤ bregmanDiv B g ξ x y := by
  rw [bregmanDiv_def]
  linarith [TauCeti.toReal_add_le_toReal_of_mem_subdifferential B hξ hx]

theorem bregmanDiv_three_point (g : E → EReal) (ξy ξz : F) (x y z : E) :
    bregmanDiv B g ξy x y + bregmanDiv B g ξz y z - bregmanDiv B g ξz x z =
      B (x - y) ξz - B (x - y) ξy := by
  simp only [bregmanDiv_def]
  have hsub : x - z = (x - y) + (y - z) := by abel
  rw [hsub, map_add, LinearMap.add_apply]
  ring

/-- Ergodic average finiteness and Jensen inequality for `bregmanDiv` over `Finset.Icc 1 n`. -/
theorem bregmanDiv_ergodic_le {g : E → EReal} (hbot : ∀ z, g z ≠ ⊥)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    {n : ℕ} (hn : 1 ≤ n) {u : ℕ → E} (hfin : ∀ k ∈ Finset.Icc 1 n, g (u k) ≠ ⊤)
    (ξ : F) (y : E) :
    let uBar : E := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, u k
    g uBar ≠ ⊤ ∧
      bregmanDiv B g ξ uBar y ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, bregmanDiv B g ξ (u k) y := by
  intro uBar
  set s : Finset ℕ := Finset.Icc 1 n
  set w : ℕ → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < n := by positivity
  have hw_nonneg : ∀ k ∈ s, 0 ≤ w k := fun _ _ ↦ inv_nonneg.2 hn_pos.le
  have hw_sum : ∑ k ∈ s, w k = 1 := by
    simp [s, w, Nat.card_Icc, hn_pos.ne']
  have huBar_eq : uBar = ∑ k ∈ s, w k • u k := by
    simp [uBar, w, s, Finset.smul_sum]
  have hdom_conv : Convex ℝ {z : E | g z ≠ ⊤} := TauCeti.convex_setOf_ne_top hconv
  have huBar_top : g uBar ≠ ⊤ := by
    rw [huBar_eq]
    exact hdom_conv.sum_mem hw_nonneg hw_sum fun k hk ↦ hfin k hk
  refine ⟨huBar_top, ?_⟩
  have hg_convOn : ConvexOn ℝ {z : E | g z ≠ ⊤} (fun z ↦ (g z).toReal) :=
    TauCeti.convexOn_toReal hconv hbot
  have hjensen := hg_convOn.map_sum_le hw_nonneg hw_sum fun k hk ↦ hfin k hk
  simp only [smul_eq_mul, ← huBar_eq] at hjensen
  have hB_eq : B (uBar - y) ξ = ∑ k ∈ s, w k * B (u k - y) ξ := by
    have hdiff : uBar - y = ∑ k ∈ s, w k • (u k - y) := by
      simp only [huBar_eq, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum,
        one_smul]
    rw [hdiff, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hconst : (g y).toReal = ∑ k ∈ s, w k * (g y).toReal := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  rw [bregmanDiv_def, hB_eq]
  have hrhs : (n : ℝ)⁻¹ * ∑ k ∈ s, bregmanDiv B g ξ (u k) y =
      ∑ k ∈ s, w k * ((g (u k)).toReal - (g y).toReal - B (u k - y) ξ) := by
    rw [Finset.mul_sum]; rfl
  rw [hrhs]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← hconst]
  linarith

end BregmanDivergenceDualPair

section AddCommGroupDual

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

theorem symmBregmanDiv_eq_pairing (g : E → EReal) (ξx ξy : F) (x y : E) :
    symmBregmanDiv B g ξx ξy x y = B (x - y) (ξx - ξy) := by
  simp only [symmBregmanDiv_def, bregmanDiv_def]
  have hxy : y - x = -(x - y) := by abel
  have hsub : B (x - y) (ξx - ξy) = B (x - y) ξx - B (x - y) ξy := map_sub (B (x - y)) ξx ξy
  rw [hxy, map_neg, LinearMap.neg_apply, hsub]
  ring

theorem symmBregmanDiv_nonneg_of_mem_subdifferential {g : E → EReal} {ξx ξy : F} {x y : E}
    (hξx : ξx ∈ TauCeti.subdifferential B g x) (hξy : ξy ∈ TauCeti.subdifferential B g y) :
    0 ≤ symmBregmanDiv B g ξx ξy x y :=
  add_nonneg
    (bregmanDiv_nonneg_of_mem_subdifferential B hξy (TauCeti.ne_top_of_mem_subdifferential B hξx))
    (bregmanDiv_nonneg_of_mem_subdifferential B hξx (TauCeti.ne_top_of_mem_subdifferential B hξy))

theorem bregmanDiv_le_symmBregmanDiv {g : E → EReal} {ξx ξy : F} {x y : E}
    (hξx : ξx ∈ TauCeti.subdifferential B g x) (hξy : ξy ∈ TauCeti.subdifferential B g y) :
    bregmanDiv B g ξy x y ≤ symmBregmanDiv B g ξx ξy x y := by
  rw [symmBregmanDiv_def]
  linarith [bregmanDiv_nonneg_of_mem_subdifferential B hξx
    (TauCeti.ne_top_of_mem_subdifferential B hξy)]

theorem symmBregmanDiv_add_coe (g : E → EReal) (h : E → ℝ) (ηx ηy ζx ζy : F) (x y : E) :
    symmBregmanDiv B (fun z ↦ g z + (h z : EReal)) (ηx + ζx) (ηy + ζy) x y =
      symmBregmanDiv B g ηx ηy x y + symmBregmanDiv B (fun z ↦ (h z : EReal)) ζx ζy x y := by
  simp_rw [symmBregmanDiv_eq_pairing]
  rw [show (ηx + ζx) - (ηy + ζy) = (ηx - ηy) + (ζx - ζy) by abel, map_add]

end AddCommGroupDual

section BridgesToPaperLib

/-- Bridge from `bregmanDiv` with `innerₗ H` to `Optimization.subgradBregmanDiv`. -/
theorem bregmanDiv_innerₗ_coe_eq_subgradBregmanDiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H → ℝ) (ξ x y : H) :
    bregmanDiv (innerₗ H) (fun z ↦ (g z : EReal)) ξ x y =
      Optimization.subgradBregmanDiv g ξ x y := by
  rw [bregmanDiv_def, Optimization.subgradBregmanDiv_def, innerₗ_apply_apply, real_inner_comm]
  simp

/-- Bridge from `bregmanDiv` with `(topDualPairing ℝ E).flip` and `fderiv ℝ g y` to
`bregmanDivergence`. -/
theorem bregmanDiv_topDualPairing_eq_bregmanDivergence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → ℝ) (x y : E) :
    bregmanDiv (topDualPairing ℝ E).flip (fun z ↦ (g z : EReal)) (fderiv ℝ g y) x y =
      bregmanDivergence g x y := by
  rw [bregmanDiv_def, bregmanDivergence_def, LinearMap.flip_apply, topDualPairing_apply]
  simp

/-- Symmetric Fréchet-derivative Bregman divergence equals the monotone pairing
`(Df(x) - Df(y))(x - y)`. -/
theorem symmBregmanDiv_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (x y : E) :
    bregmanDivergence g x y + bregmanDivergence g y x =
      (fderiv ℝ g x - fderiv ℝ g y) (x - y) := by
  rw [← bregmanDiv_topDualPairing_eq_bregmanDivergence,
    ← bregmanDiv_topDualPairing_eq_bregmanDivergence]
  exact symmBregmanDiv_eq_pairing (topDualPairing ℝ E).flip (fun z ↦ (g z : EReal))
    (fderiv ℝ g x) (fderiv ℝ g y) x y

end BridgesToPaperLib

/-! ### Assumption (A4): Convexity, Fréchet differentiability, and `(p, L)`-smoothness of `G` -/

section SmoothnessA4

/-- Exponent-smoothness condition for a Fréchet differentiable convex functional `G : E → ℝ` with
exponent `p` and constant `L ≥ 0`: `D_G(u₁, u₂) ≤ (L / p) ‖u₁ - u₂‖ ^ p` everywhere. -/
@[expose] def IsExpSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℝ) (p L : ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ G ∧ ConvexOn ℝ Set.univ G ∧
    ∀ u₁ u₂ : E, bregmanDivergence G u₁ u₂ ≤ L / p * ‖u₁ - u₂‖ ^ p

theorem isExpSmooth_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℝ) (p L : ℝ) :
    IsExpSmooth G p L = (0 ≤ L ∧ Differentiable ℝ G ∧ ConvexOn ℝ Set.univ G ∧
      ∀ u₁ u₂ : E, bregmanDivergence G u₁ u₂ ≤ L / p * ‖u₁ - u₂‖ ^ p) := rfl

@[simp, grind =]
theorem isExpSmooth_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {p L : ℝ} :
    IsExpSmooth G p L ↔ 0 ≤ L ∧ Differentiable ℝ G ∧ ConvexOn ℝ Set.univ G ∧
      ∀ u₁ u₂ : E, bregmanDivergence G u₁ u₂ ≤ L / p * ‖u₁ - u₂‖ ^ p := Iff.rfl

theorem isExpSmooth_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) :
    IsExpSmooth (fun _ : E ↦ (0 : ℝ)) p 0 := by
  refine ⟨le_rfl, differentiable_const _, convexOn_const 0 convex_univ, fun u₁ u₂ ↦ ?_⟩
  simp [bregmanDivergence_def]

namespace IsExpSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {p L : ℝ}

theorem inGamma0 (hG : IsExpSmooth G p L) : VariationalAnalysis.InGamma0 (fun z ↦ (G z : EReal)) :=
  ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    continuous_coe_real_ereal.comp hG.2.1.continuous |>.lowerSemicontinuous,
    by simpa using hG.2.2.1.convex_epigraph⟩

theorem fderiv_mem_subdifferential (hG : IsExpSmooth G p L) (y : E) :
    fderiv ℝ G y ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (G z : EReal)) y := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro x
  rw [LinearMap.flip_apply, topDualPairing_apply]
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (hG.2.1 z).hasFDerivAt.hasFDerivWithinAt)).1 hG.2.2.1 x (mem_univ x) y (mem_univ y)
  linarith

theorem bregmanDivergence_le (hG : IsExpSmooth G p L) (u₁ u₂ : E) :
    bregmanDivergence G u₁ u₂ ≤ L / p * ‖u₁ - u₂‖ ^ p :=
  hG.2.2.2 u₁ u₂

theorem symmBregmanDiv_fderiv_le (hG : IsExpSmooth G p L) (u₁ u₂ : E) :
    (fderiv ℝ G u₁ - fderiv ℝ G u₂) (u₁ - u₂) ≤ (2 * L / p) * ‖u₁ - u₂‖ ^ p := by
  rw [← symmBregmanDiv_fderiv_eq]
  have h1 := hG.bregmanDivergence_le u₁ u₂
  have h2 := hG.bregmanDivergence_le u₂ u₁
  rw [norm_sub_rev u₂ u₁] at h2
  have hring : L / p * ‖u₁ - u₂‖ ^ p + L / p * ‖u₁ - u₂‖ ^ p =
      (2 * L / p) * ‖u₁ - u₂‖ ^ p := by ring
  linarith

end IsExpSmooth

section HilbertSmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem IsExpSmooth.gradient_mem_subdifferential {G : H → ℝ} {p L : ℝ}
    (hG : IsExpSmooth G p L) (y : H) :
    gradient G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (G z : EReal)) y := by
  rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff]
  have hto : InnerProductSpace.toDual ℝ H (gradient G y) = fderiv ℝ G y := by
    rw [gradient]
    exact (InnerProductSpace.toDual ℝ H).apply_symm_apply _
  rw [hto]
  exact hG.fderiv_mem_subdifferential y

theorem bregmanDiv_innerₗ_gradient_eq {G : H → ℝ} (x y : H) :
    bregmanDiv (innerₗ H) (fun z ↦ (G z : EReal)) (gradient G y) x y =
      bregmanDivergence G x y := by
  rw [bregmanDiv_def, bregmanDivergence_def, EReal.toReal_coe, EReal.toReal_coe,
    innerₗ_apply_apply, gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]

theorem symmBregmanDiv_gradient_eq {G : H → ℝ} (x y : H) :
    symmBregmanDiv (innerₗ H) (fun z ↦ (G z : EReal)) (gradient G x) (gradient G y) x y =
      ⟪gradient G x - gradient G y, x - y⟫_ℝ := by
  rw [symmBregmanDiv_eq_pairing, innerₗ_apply_apply, real_inner_comm]

theorem IsExpSmooth.symmBregmanDiv_gradient_le {G : H → ℝ} {p L : ℝ}
    (hG : IsExpSmooth G p L) (u₁ u₂ : H) :
    ⟪gradient G u₁ - gradient G u₂, u₁ - u₂⟫_ℝ ≤ (2 * L / p) * ‖u₁ - u₂‖ ^ p := by
  rw [← symmBregmanDiv_gradient_eq, symmBregmanDiv_def, bregmanDiv_innerₗ_gradient_eq,
    bregmanDiv_innerₗ_gradient_eq, symmBregmanDiv_fderiv_eq]
  exact hG.symmBregmanDiv_fderiv_le u₁ u₂

end HilbertSmooth

end SmoothnessA4

/-! ### Exact/noisy problem formulation, source condition `(A6)`, duality, and Lagrangian `(12)` -/

section ExactFidelity

/-- Exact equality-constraint data fidelity `H_f = i_{\{f\}}`. -/
@[expose] noncomputable def exactDataFidelity {Y : Type*} (f : Y) : Y → EReal :=
  VariationalAnalysis.charIndicator {f}

theorem exactDataFidelity_def {Y : Type*} (f : Y) :
    exactDataFidelity f = VariationalAnalysis.charIndicator {f} := rfl

@[simp, grind =]
theorem exactDataFidelity_self {Y : Type*} (f : Y) : exactDataFidelity f f = 0 :=
  VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton f)

@[simp, grind =]
theorem exactDataFidelity_of_ne {Y : Type*} {f z : Y} (hz : z ≠ f) :
    exactDataFidelity f z = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hz

end ExactFidelity

section ProblemFormulation

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Equivalence between the equality-constrained variational problem `inf_{K u = f} (R u + G u)`
and its unconstrained composite formulation using `exactDataFidelity`. -/
theorem exact_problem_equiv_composite (K : X →L[ℝ] Y) (f : Y) (R : X → EReal) (G : X → ℝ)
    (hR_bot : ∀ u, R u ≠ ⊥) :
    (⨅ u : {u : X // K u = f}, (R u.1 + (G u.1 : EReal))) =
      ⨅ u : X, (exactDataFidelity f (K u) + R u + (G u : EReal)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u ↦ ?_
    by_cases hu : K u = f
    · simpa [exactDataFidelity_def, hu] using
        iInf_le (fun w : {w : X // K w = f} ↦ R w.1 + (G w.1 : EReal)) ⟨u, hu⟩
    · rw [exactDataFidelity_of_ne hu, EReal.top_add_of_ne_bot (hR_bot u),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · refine le_iInf fun ⟨u, hu⟩ ↦ ?_
    simpa [exactDataFidelity_def, hu] using
      iInf_le (fun w : X ↦ exactDataFidelity f (K w) + R w + (G w : EReal)) u

/-- Primal–dual source condition `-K^* v† ∈ ∂(R + G)(u†)`. -/
@[expose] def SourceCondition [CompleteSpace X] [CompleteSpace Y] (K : X →L[ℝ] Y) (R : X → EReal)
    (G : X → ℝ) (uDag : X) (vDag : Y) : Prop :=
  -(ContinuousLinearMap.adjoint K vDag) ∈
    TauCeti.subdifferential (innerₗ X) (fun u ↦ R u + (G u : EReal)) uDag

theorem sourceCondition_def [CompleteSpace X] [CompleteSpace Y] (K : X →L[ℝ] Y) (R : X → EReal)
    (G : X → ℝ) (uDag : X) (vDag : Y) :
    SourceCondition K R G uDag vDag =
      (-(ContinuousLinearMap.adjoint K vDag) ∈
        TauCeti.subdifferential (innerₗ X) (fun u ↦ R u + (G u : EReal)) uDag) := rfl

@[simp, grind =]
theorem sourceCondition_iff [CompleteSpace X] [CompleteSpace Y] (K : X →L[ℝ] Y) (R : X → EReal)
    (G : X → ℝ) (uDag : X) (vDag : Y) :
    SourceCondition K R G uDag vDag ↔
      -(ContinuousLinearMap.adjoint K vDag) ∈
        TauCeti.subdifferential (innerₗ X) (fun u ↦ R u + (G u : EReal)) uDag := Iff.rfl

/-- Subdifferential inclusion `v ∈ ∂(exactDataFidelity f)(K u†)` for exact equality constraints. -/
theorem exact_data_subdiff_incl {K : X →L[ℝ] Y} {f : Y} {uDag : X} (hKu : K uDag = f) (v : Y) :
    v ∈ TauCeti.subdifferential (innerₗ Y) (exactDataFidelity f) (K uDag) := by
  rw [exactDataFidelity_def, VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  refine ⟨hKu, fun z hz ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hz, hKu, sub_self, map_zero, LinearMap.zero_apply]

/-- Conjugate-subgradient reciprocity equivalence for `H_f ∈ Γ₀(Y)`. -/
theorem mem_subdifferential_exact_iff_conjugate [CompleteSpace Y] {H_f : Y → EReal}
    (hHf : VariationalAnalysis.InGamma0 H_f) (K : X →L[ℝ] Y) (uDag : X) (vDag : Y) :
    vDag ∈ TauCeti.subdifferential (innerₗ Y) H_f (K uDag) ↔
      K uDag ∈ TauCeti.subdifferential (innerₗ Y)
        (TauCeti.fenchelConjugate (innerₗ Y) H_f) vDag :=
  (hHf.mem_subdifferential_fenchelConjugate_iff).symm

/-- Moreau–Rockafellar optimality decomposition under a continuity qualification point
`uBar ∈ dom (H_f ∘ K) ∩ dom R`: `0 ∈ ∂(H_f ∘ K + R + G)(u†)` splits additively. -/
theorem exact_optimality_from_A5 [CompleteSpace X] (K : X →L[ℝ] Y) {H_f : Y → EReal}
    {R : X → EReal} {G : X → ℝ} (hHf : VariationalAnalysis.InGamma0 H_f)
    (hR : VariationalAnalysis.InGamma0 R) {p L : ℝ} (hG : IsExpSmooth G p L)
    (hA5 : ∃ uBar : X, H_f (K uBar) ≠ ⊤ ∧ R uBar ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ u in 𝓝 uBar, R u + (G u : EReal) ≤ (M : EReal))
    {uDag : X}
    (hopt : (0 : X) ∈ TauCeti.subdifferential (innerₗ X)
      (fun u ↦ H_f (K u) + (R u + (G u : EReal))) uDag) :
    ∃ ξ : X, ξ ∈ TauCeti.subdifferential (innerₗ X) (fun u ↦ H_f (K u)) uDag ∧
      -ξ ∈ TauCeti.subdifferential (innerₗ X) (fun u ↦ R u + (G u : EReal)) uDag := by
  have hHK_conv : Convex ℝ {q : X × ℝ | H_f (K q.1) ≤ (q.2 : EReal)} := by
    let Lmap : X × ℝ →ₗ[ℝ] Y × ℝ := K.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    change Convex ℝ (Lmap ⁻¹' {p : Y × ℝ | H_f p.1 ≤ (p.2 : EReal)})
    exact hHf.convex_epigraph.linear_preimage Lmap
  have hRG_in : VariationalAnalysis.InGamma0 (fun u ↦ R u + (G u : EReal)) :=
    hR.add_of_exists_ne_top hG.inGamma0
      (let ⟨x₀, hx₀⟩ := hR.exists_ne_top; ⟨x₀, hx₀, EReal.coe_ne_top _⟩)
  obtain ⟨uBar, hHK, hR_u, M, hM⟩ := hA5
  have hqual : ∃ x₀ : X, H_f (K x₀) ≠ ⊤ ∧ R x₀ + (G x₀ : EReal) ≠ ⊤ ∧
      ∃ M' : ℝ, ∀ᶠ u in 𝓝 x₀, R u + (G u : EReal) ≤ (M' : EReal) :=
    ⟨uBar, hHK, EReal.add_ne_top hR_u (EReal.coe_ne_top _), M, hM⟩
  have hsum := TauCeti.subdifferential_innerₗ_add_eq hHK_conv hRG_in.convex_epigraph
    (fun z ↦ hHf.ne_bot (K z)) hRG_in.ne_bot hqual uDag
  change (0 : X) ∈ TauCeti.subdifferential (innerₗ X)
    ((fun u ↦ H_f (K u)) + (fun u ↦ R u + (G u : EReal))) uDag at hopt
  rw [hsum, Set.mem_add] at hopt
  obtain ⟨ξ, hξ, η, hη, hzero⟩ := hopt
  refine ⟨ξ, hξ, ?_⟩
  have hneg : -ξ = η := (eq_neg_of_add_eq_zero_right hzero).symm
  rw [hneg]
  exact hη

/-- Fenchel dual objective `-H_f^*(v) - (R + G)^*(-K^* v)`. -/
@[expose] noncomputable def fenchelDualObj [CompleteSpace X] [CompleteSpace Y] (H_f : Y → EReal)
    (R : X → EReal) (G : X → ℝ) (K : X →L[ℝ] Y) (v : Y) : EReal :=
  -TauCeti.fenchelConjugate (innerₗ Y) H_f v -
    TauCeti.fenchelConjugate (innerₗ X) (fun u ↦ R u + (G u : EReal))
      (-(ContinuousLinearMap.adjoint K v))

theorem fenchelDualObj_def [CompleteSpace X] [CompleteSpace Y] (H_f : Y → EReal)
    (R : X → EReal) (G : X → ℝ) (K : X →L[ℝ] Y) (v : Y) :
    fenchelDualObj H_f R G K v = -TauCeti.fenchelConjugate (innerₗ Y) H_f v -
      TauCeti.fenchelConjugate (innerₗ X) (fun u ↦ R u + (G u : EReal))
        (-(ContinuousLinearMap.adjoint K v)) := rfl

/-- Primal–dual Lagrangian `L(u, v) = R(u) + G(u) + ⟨v, K u⟩ - H_f^*(v)`. -/
@[expose] noncomputable def lagrangian (H_f : Y → EReal) (R : X → EReal) (G : X → ℝ)
    (K : X →L[ℝ] Y) (u : X) (v : Y) : EReal :=
  R u + (G u : EReal) + ((⟪v, K u⟫_ℝ : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ Y) H_f v

theorem lagrangian_def (H_f : Y → EReal) (R : X → EReal) (G : X → ℝ)
    (K : X →L[ℝ] Y) (u : X) (v : Y) :
    lagrangian H_f R G K u v = R u + (G u : EReal) + ((⟪v, K u⟫_ℝ : ℝ) : EReal) -
      TauCeti.fenchelConjugate (innerₗ Y) H_f v := rfl

/-- Exact identity between the Lagrangian primal–dual gap and the sum of one-sided Bregman
divergences `D_{R+G}(u, u†) + D_{H_f^*}(v, v†)`. -/
theorem lagrangian_gap_eq_bregmanDiv [CompleteSpace X] [CompleteSpace Y]
    {H_f : Y → EReal} {R : X → EReal} {G : X → ℝ}
    {K : X →L[ℝ] Y} {uDag u : X} {vDag v : Y}
    (hR_bot : R u ≠ ⊥) (hR_top : R u ≠ ⊤) (hRD_bot : R uDag ≠ ⊥) (hRD_top : R uDag ≠ ⊤)
    (hHf_bot : TauCeti.fenchelConjugate (innerₗ Y) H_f v ≠ ⊥)
    (hHf_top : TauCeti.fenchelConjugate (innerₗ Y) H_f v ≠ ⊤)
    (hHfD_bot : TauCeti.fenchelConjugate (innerₗ Y) H_f vDag ≠ ⊥)
    (hHfD_top : TauCeti.fenchelConjugate (innerₗ Y) H_f vDag ≠ ⊤) :
    (lagrangian H_f R G K u vDag - lagrangian H_f R G K uDag v).toReal =
      bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(ContinuousLinearMap.adjoint K vDag))
        u uDag +
      bregmanDiv (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) H_f) (K uDag) v vDag := by
  set ru : ℝ := (R u).toReal
  set ruD : ℝ := (R uDag).toReal
  set hfv : ℝ := (TauCeti.fenchelConjugate (innerₗ Y) H_f v).toReal
  set hfvD : ℝ := (TauCeti.fenchelConjugate (innerₗ Y) H_f vDag).toReal
  have hru : R u = (ru : EReal) := (EReal.coe_toReal hR_top hR_bot).symm
  have hruD : R uDag = (ruD : EReal) := (EReal.coe_toReal hRD_top hRD_bot).symm
  have hhv : TauCeti.fenchelConjugate (innerₗ Y) H_f v = (hfv : EReal) :=
    (EReal.coe_toReal hHf_top hHf_bot).symm
  have hhvD : TauCeti.fenchelConjugate (innerₗ Y) H_f vDag = (hfvD : EReal) :=
    (EReal.coe_toReal hHfD_top hHfD_bot).symm
  have h1 : ⟪vDag, K u⟫_ℝ = ⟪K u, vDag⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪vDag, K uDag⟫_ℝ = ⟪K uDag, vDag⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪v - vDag, K uDag⟫_ℝ = ⟪v, K uDag⟫_ℝ - ⟪vDag, K uDag⟫_ℝ := inner_sub_left _ _ _
  rw [lagrangian_def, lagrangian_def, bregmanDiv_def, bregmanDiv_def, hru, hruD, hhv, hhvD,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, EReal.toReal_coe,
    EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe,
    innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left, h1, h3, h2]
  ring

/-- Saddle-point characterization of primal–dual optimality: when `u† ∈ dom R` and
`v† ∈ dom H_f^*`, `SourceCondition K R G u† v† ∧ v† ∈ ∂H_f(K u†)` holds iff `(u†, v†)` is a
saddle point of `lagrangian H_f R G K`. -/
theorem sourceCondition_iff_isSaddlePoint [CompleteSpace X] [CompleteSpace Y]
    {H_f : Y → EReal} {R : X → EReal} {G : X → ℝ}
    (hHf : VariationalAnalysis.InGamma0 H_f) (hR_bot : ∀ z, R z ≠ ⊥)
    (K : X →L[ℝ] Y) {uDag : X} {vDag : Y}
    (hRD : R uDag ≠ ⊤)
    (hHfD : TauCeti.fenchelConjugate (innerₗ Y) H_f vDag ≠ ⊤) :
    (SourceCondition K R G uDag vDag ∧ vDag ∈ TauCeti.subdifferential (innerₗ Y) H_f (K uDag)) ↔
      ∀ u v, lagrangian H_f R G K uDag v ≤ lagrangian H_f R G K u vDag := by
  have hHfD_bot : TauCeti.fenchelConjugate (innerₗ Y) H_f vDag ≠ ⊥ := by
    obtain ⟨y₀, hy₀⟩ := hHf.exists_ne_top
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hy₀ vDag
  constructor
  · rintro ⟨hSC, hv⟩ u v
    rcases eq_or_ne (R u) ⊤ with hu | hu
    · set hfvD : ℝ := (TauCeti.fenchelConjugate (innerₗ Y) H_f vDag).toReal
      have hhvD : TauCeti.fenchelConjugate (innerₗ Y) H_f vDag = (hfvD : EReal) :=
        (EReal.coe_toReal hHfD hHfD_bot).symm
      rw [lagrangian_def, lagrangian_def, hu, hhvD,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub_coe]
      exact le_top
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) H_f v) ⊤ with hfv | hfv
    · set ruD : ℝ := (R uDag).toReal
      have hruD : R uDag = (ruD : EReal) := (EReal.coe_toReal hRD (hR_bot uDag)).symm
      rw [lagrangian_def, hruD, hfv, ← EReal.coe_add, ← EReal.coe_add, EReal.sub_top]
      exact bot_le
    have hfv_bot : TauCeti.fenchelConjugate (innerₗ Y) H_f v ≠ ⊥ := by
      obtain ⟨y₀, hy₀⟩ := hHf.exists_ne_top
      exact TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hy₀ v
    have hKu : K uDag ∈ TauCeti.subdifferential (innerₗ Y)
        (TauCeti.fenchelConjugate (innerₗ Y) H_f) vDag :=
      (mem_subdifferential_exact_iff_conjugate hHf K uDag vDag).1 hv
    have hgap_nonneg := add_nonneg
      (bregmanDiv_nonneg_of_mem_subdifferential (innerₗ X) hSC
        (EReal.add_ne_top hu (EReal.coe_ne_top _)))
      (bregmanDiv_nonneg_of_mem_subdifferential (innerₗ Y) hKu hfv)
    rw [← lagrangian_gap_eq_bregmanDiv (hR_bot u) hu (hR_bot uDag) hRD hfv_bot hfv hHfD_bot hHfD]
      at hgap_nonneg
    set ru : ℝ := (R u).toReal
    set ruD : ℝ := (R uDag).toReal
    set hfv_r : ℝ := (TauCeti.fenchelConjugate (innerₗ Y) H_f v).toReal
    set hfvD_r : ℝ := (TauCeti.fenchelConjugate (innerₗ Y) H_f vDag).toReal
    have hru : R u = (ru : EReal) := (EReal.coe_toReal hu (hR_bot u)).symm
    have hruD : R uDag = (ruD : EReal) := (EReal.coe_toReal hRD (hR_bot uDag)).symm
    have hhv : TauCeti.fenchelConjugate (innerₗ Y) H_f v = (hfv_r : EReal) :=
      (EReal.coe_toReal hfv hfv_bot).symm
    have hhvD : TauCeti.fenchelConjugate (innerₗ Y) H_f vDag = (hfvD_r : EReal) :=
      (EReal.coe_toReal hHfD hHfD_bot).symm
    rw [lagrangian_def, lagrangian_def, hru, hruD, hhv, hhvD,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_sub, ← EReal.coe_sub] at hgap_nonneg ⊢
    rw [← EReal.coe_sub, EReal.toReal_coe] at hgap_nonneg
    rw [EReal.coe_le_coe_iff]
    linarith
  · intro hsaddle
    refine ⟨?_, ?_⟩
    · rw [sourceCondition_iff, TauCeti.mem_subdifferential_iff]
      refine ⟨EReal.add_ne_bot_iff.2 ⟨hR_bot uDag, EReal.coe_ne_bot _⟩,
        EReal.add_ne_top hRD (EReal.coe_ne_top _), fun u ↦ ?_⟩
      rcases eq_or_ne (R u) ⊤ with hu | hu
      · rw [hu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      have hle := hsaddle u vDag
      set ru : ℝ := (R u).toReal
      set ruD : ℝ := (R uDag).toReal
      set hfvD : ℝ := (TauCeti.fenchelConjugate (innerₗ Y) H_f vDag).toReal
      have hru : R u = (ru : EReal) := (EReal.coe_toReal hu (hR_bot u)).symm
      have hruD : R uDag = (ruD : EReal) := (EReal.coe_toReal hRD (hR_bot uDag)).symm
      have hhvD : TauCeti.fenchelConjugate (innerₗ Y) H_f vDag = (hfvD : EReal) :=
        (EReal.coe_toReal hHfD hHfD_bot).symm
      rw [lagrangian_def, lagrangian_def, hru, hruD, hhvD] at hle
      simp_rw [← EReal.coe_add, ← EReal.coe_sub] at hle
      rw [EReal.coe_le_coe_iff] at hle
      have h1 : ⟪vDag, K u⟫_ℝ = ⟪K u, vDag⟫_ℝ := real_inner_comm _ _
      have h2 : ⟪vDag, K uDag⟫_ℝ = ⟪K uDag, vDag⟫_ℝ := real_inner_comm _ _
      rw [hru, hruD, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        map_sub, inner_sub_left]
      rw [h1, h2] at hle
      linarith
    · rw [mem_subdifferential_exact_iff_conjugate hHf K uDag vDag, TauCeti.mem_subdifferential_iff]
      refine ⟨hHfD_bot, hHfD, fun v ↦ ?_⟩
      rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) H_f v) ⊤ with hfv | hfv
      · rw [hfv]; exact le_top
      have hfv_bot : TauCeti.fenchelConjugate (innerₗ Y) H_f v ≠ ⊥ := by
        obtain ⟨y₀, hy₀⟩ := hHf.exists_ne_top
        exact TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hy₀ v
      have hle := hsaddle uDag v
      set ruD : ℝ := (R uDag).toReal
      set hfv_r : ℝ := (TauCeti.fenchelConjugate (innerₗ Y) H_f v).toReal
      set hfvD : ℝ := (TauCeti.fenchelConjugate (innerₗ Y) H_f vDag).toReal
      have hruD : R uDag = (ruD : EReal) := (EReal.coe_toReal hRD (hR_bot uDag)).symm
      have hhv : TauCeti.fenchelConjugate (innerₗ Y) H_f v = (hfv_r : EReal) :=
        (EReal.coe_toReal hfv hfv_bot).symm
      have hhvD : TauCeti.fenchelConjugate (innerₗ Y) H_f vDag = (hfvD : EReal) :=
        (EReal.coe_toReal hHfD hHfD_bot).symm
      rw [lagrangian_def, lagrangian_def, hruD, hhv, hhvD] at hle
      simp_rw [← EReal.coe_add, ← EReal.coe_sub] at hle
      rw [EReal.coe_le_coe_iff] at hle
      rw [hhv, hhvD, ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_sub_left]
      linarith

end ProblemFormulation

/-! ### Section 2 Sequence Boundedness Lemmas (`lemma-Schmidt-gen` and `lemma-Schmidt`) -/

section SchmidtLemmas

/-- Generalized Schmidt sequence-boundedness inequality for non-negative sequences with exponent
`q > 1` and Hölder conjugate `p > 1` (`1 / p + 1 / q = 1`). -/
theorem lemma_schmidt_gen {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {a lam S : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) (hlam : ∀ n, 1 ≤ n → 0 ≤ lam n)
    (hS : ∀ m n, 1 ≤ m → m ≤ n → S m ≤ S n)
    (hineq : ∀ n, 1 ≤ n → a n ^ q ≤ S n + ∑ k ∈ Finset.Icc 1 n, lam k * a k) :
    ∀ n, 1 ≤ n →
      a n ≤ (q / (q - 1) * S n + (∑ i ∈ Finset.Icc 1 n, lam i) ^ p) ^ (1 / q) := by
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by simpa using hpq⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  intro n hn
  set s := Finset.Icc 1 n
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  set b := s.sup' hs_ne a
  have ha_le_b : ∀ k ∈ s, a k ≤ b := fun k hk ↦ Finset.le_sup' a hk
  have hb_nonneg : 0 ≤ b := (ha 1 le_rfl).trans (ha_le_b 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
  have hsum_lam_nonneg : 0 ≤ ∑ i ∈ s, lam i :=
    Finset.sum_nonneg fun i hi ↦ hlam i (Finset.mem_Icc.mp hi).1
  have hk_bound : ∀ k ∈ s, a k ^ q ≤ S n + b * ∑ i ∈ s, lam i := by
    intro k hk
    have hk_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsub : Finset.Icc 1 k ⊆ s := Finset.Icc_subset_Icc_right hkn
    calc a k ^ q ≤ S k + ∑ i ∈ Finset.Icc 1 k, lam i * a i := hineq k hk_ge
      _ ≤ S n + ∑ i ∈ Finset.Icc 1 k, lam i * b := by
          gcongr with i hi
          · exact hS k n hk_ge hkn
          · exact hlam i (Finset.mem_Icc.mp hi).1
          · exact ha_le_b i (hsub hi)
      _ ≤ S n + ∑ i ∈ s, lam i * b :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun i hi _ ↦ mul_nonneg (hlam i (Finset.mem_Icc.mp hi).1) hb_nonneg)
      _ = S n + b * ∑ i ∈ s, lam i := by rw [← Finset.sum_mul, mul_comm]
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_sup' hs_ne a
  have hb_eq : b = a k₀ := hk₀_eq
  have hb_ineq : b ^ q ≤ S n + b * ∑ i ∈ s, lam i := calc
    b ^ q = a k₀ ^ q := by rw [hb_eq]
    _ ≤ S n + b * ∑ i ∈ s, lam i := hk_bound k₀ hk₀_mem
  have hyoung : (∑ i ∈ s, lam i) * b ≤ (∑ i ∈ s, lam i) ^ p / p + b ^ q / q :=
    Real.young_inequality_of_nonneg hsum_lam_nonneg hb_nonneg hconj
  have hcoeff : ((q - 1) / q) * b ^ q ≤ S n + (∑ i ∈ s, lam i) ^ p / p := by
    have : ((q - 1) / q) * b ^ q = b ^ q - b ^ q / q := by field_simp [hq0.ne']
    linarith [mul_comm b (∑ i ∈ s, lam i)]
  have hmul := mul_le_mul_of_nonneg_left hcoeff (show 0 ≤ q / (q - 1) by positivity)
  have hlhs : (q / (q - 1)) * (((q - 1) / q) * b ^ q) = b ^ q := by
    field_simp [hq0.ne', hq1.ne']
  have hcoeff_p : (q / (q - 1)) * ((∑ i ∈ s, lam i) ^ p / p) = (∑ i ∈ s, lam i) ^ p := by
    have hpq_rel : q / (q - 1) = p := by
      have hinv : 1 / p = (q - 1) / q := by
        calc 1 / p = 1 - 1 / q := by linarith
          _ = (q - 1) / q := by field_simp [hq0.ne']
      calc q / (q - 1) = 1 / ((q - 1) / q) := by field_simp [hq0.ne', hq1.ne']
        _ = 1 / (1 / p) := by rw [← hinv]
        _ = p := one_div_one_div p
    rw [← mul_div_assoc, hpq_rel, mul_div_cancel_left₀ _ hp0.ne']
  rw [hlhs, mul_add, hcoeff_p] at hmul
  have han_le_b : a n ≤ b := ha_le_b n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  calc a n ≤ b := han_le_b
    _ = (b ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul hb_nonneg, mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ (q / (q - 1) * S n + (∑ i ∈ s, lam i) ^ p) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hb_nonneg q) hmul (by positivity)

/-- Quadratic Schmidt sequence-boundedness bound (`q = 2`).
(Note: the base case bound at `n = 1` follows directly from `hineq 1` and is not needed as a
separate hypothesis.) -/
theorem lemma_schmidt {a lam S : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hlam : ∀ n, 1 ≤ n → 0 ≤ lam n) (hS : ∀ m n, 1 ≤ m → m ≤ n → S m ≤ S n)
    (hineq : ∀ n, 1 ≤ n → a n ^ 2 ≤ S n + ∑ k ∈ Finset.Icc 1 n, lam k * a k) :
    ∀ n, 1 ≤ n →
      a n ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, lam k +
        Real.sqrt (S n + ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, lam k) ^ 2) := by
  intro n hn
  set s := Finset.Icc 1 n
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  set b := s.sup' hs_ne a
  have ha_le_b : ∀ k ∈ s, a k ≤ b := fun k hk ↦ Finset.le_sup' a hk
  have hb_nonneg : 0 ≤ b := (ha 1 le_rfl).trans (ha_le_b 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
  have hk_bound : ∀ k ∈ s, a k ^ 2 ≤ S n + b * ∑ i ∈ s, lam i := by
    intro k hk
    have hk_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsub : Finset.Icc 1 k ⊆ s := Finset.Icc_subset_Icc_right hkn
    calc a k ^ 2 ≤ S k + ∑ i ∈ Finset.Icc 1 k, lam i * a i := hineq k hk_ge
      _ ≤ S n + ∑ i ∈ Finset.Icc 1 k, lam i * b := by
          gcongr with i hi
          · exact hS k n hk_ge hkn
          · exact hlam i (Finset.mem_Icc.mp hi).1
          · exact ha_le_b i (hsub hi)
      _ ≤ S n + ∑ i ∈ s, lam i * b :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun i hi _ ↦ mul_nonneg (hlam i (Finset.mem_Icc.mp hi).1) hb_nonneg)
      _ = S n + b * ∑ i ∈ s, lam i := by rw [← Finset.sum_mul, mul_comm]
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_sup' hs_ne a
  have hb_eq : b = a k₀ := hk₀_eq
  have hb_ineq : b ^ 2 ≤ S n + b * ∑ i ∈ s, lam i := calc
    b ^ 2 = a k₀ ^ 2 := by rw [hb_eq]
    _ ≤ S n + b * ∑ i ∈ s, lam i := hk_bound k₀ hk₀_mem
  set halfL : ℝ := (1 / 2 : ℝ) * ∑ k ∈ s, lam k
  have hsq : (b - halfL) ^ 2 ≤ S n + halfL ^ 2 := by
    have : (b - halfL) ^ 2 = b ^ 2 - b * ∑ i ∈ s, lam i + halfL ^ 2 := by
      dsimp only [halfL]; ring
    linarith
  have hle_sqrt : b - halfL ≤ Real.sqrt (S n + halfL ^ 2) := Real.le_sqrt_of_sq_le hsq
  have han_le_b : a n ≤ b := ha_le_b n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  linarith

end SchmidtLemmas

end Papers.arxiv_2608_27106
