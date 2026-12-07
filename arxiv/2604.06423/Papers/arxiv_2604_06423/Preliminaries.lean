module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Upadhyaya, "The Chambolle--Pock method
   also converges weakly with $0 < \theta \le 1$ and $\tau\sigma\|L\|^{2} < 4\theta(2-\theta)/(1
   - 2\theta + 9\theta^{2} - 4\theta^{3})$", arXiv:2604.06423v2,
   https://arxiv.org/abs/2604.06423. Original paper copyright (c) 2026 Manu Upadhyaya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Chambolle--Pock Preliminaries, Duality Gap, Parameter Bounds, and Preconditioning Operator

Foundational definitions and preliminary lemmas for the primal-first Chambolle--Pock
(primal-dual hybrid gradient) algorithm in real Hilbert spaces `H` and `G` (`arXiv:2604.06423v2`):

- KKT optimality predicate `IsKKTPoint` and KKT sets `kktSet`, `kktLpSet`.
- Saddle-point Lagrangian `lagrangian` and primal-dual gap `dualityGap` (with real-valued
  counterpart `realDualityGap`), finiteness on `dom f × dom g*`, global nonnegativity, and
  ergodic Jensen inequality.
- Chambolle--Pock iteration `chambollePockStep`, `chambollePockIter`, and subdifferential
  optimality conditions at each iterate.
- Relaxation parameter polynomial `paramDenominator`, step-size parameter conditions `ParamCond`
  and `StrictParamCond`, and algebraic inequalities.
- Preconditioning operator `pdhgOperator` ($P$), induced bilinear form `pdhgInner`, quadratic form
  `pdhgNormSq`, seminorm `pdhgSeminorm`, strong positivity, Lax--Milgram bijectivity, induced
  Hilbert space `PDHGVec`, and equivalence of weak convergence.

## Main declarations

- `IsKKTPoint`, `kktSet`, `kktLpSet`.
- `lagrangian`, `dualityGap`, `realDualityGap`, `dualityGap_lt_top`, `dualityGap_nonneg`,
  `realDualityGap_ergodic_le`.
- `chambollePockStep`, `chambollePockIter`, `IsChambollePockSeq`,
  `chambollePockIter_fst_mem_subdifferential`, `chambollePockIter_snd_mem_subdifferential`.
- `paramDenominator`, `paramDenominator_pos`, `ParamCond`, `StrictParamCond`,
  `ParamCond.poly_nonneg`, `ParamCond.mul_sq_le`, `StrictParamCond.poly_pos`,
  `StrictParamCond.mul_sq_lt`.
- `pdhgOperator`, `pdhgInner`, `pdhgNormSq`, `pdhgNorm`, `isSymmetric_pdhgOperator`,
  `pdhgNormSq_sandwich`, `pdhgSeminorm`, `isMetricOperator_pdhgOperator`, `bijective_pdhgOperator`,
  `PDHGVec`, `tendsto_toWeakSpace_pdhgVec_iff`, `tendsto_toWeakSpace_prod_iff`.

## Source correspondence

Read against `main.tex`:
- `\label{eq:KKT_conditions}`: `IsKKTPoint`.
- `\label{eq:chambolle_pock_iteration}`: `chambollePockStep`, `chambollePockIter`,
  `IsChambollePockSeq`.
- `\label{eq:pd_gap_fcn}`, `\label{eq:D_nonnegative}`: `lagrangian`,
  `dualityGap`, `dualityGap_lt_top`, `dualityGap_nonneg`.
- `\label{rmk:denominator_positive}`: `paramDenominator`, `paramDenominator_pos`.
- `\label{lemma:parameters}`: `ParamCond.poly_nonneg`, `ParamCond.mul_sq_le`,
  `StrictParamCond.poly_pos`, `StrictParamCond.mul_sq_lt`.
- `\label{def:P}`, `\label{lem:P_properties}`: `pdhgOperator`, `pdhgInner`, `pdhgNormSq`,
  `isSymmetric_pdhgOperator`, `pdhgSeminorm`, `isMetricOperator_pdhgOperator`,
  `bijective_pdhgOperator`, `PDHGVec`, `tendsto_toWeakSpace_pdhgVec_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_06423

/-! ### KKT Points, Lagrangian, and Primal-Dual Duality Gap -/

section SaddlePointDefs

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The saddle-point Lagrangian `ℒ(x, y) = f(x) + ⟪y, L x⟫ - g*(y)`. -/
def lagrangian (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) (x : H) (y : G) : EReal :=
  f x + ((⟪y, L x⟫_ℝ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ G) g y

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) (x : H) (y : G) :
    lagrangian f g L x y =
      f x + ((⟪y, L x⟫_ℝ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ G) g y :=
  rfl

/-- The primal-dual duality gap `𝒟_{xStar, yStar}(x, y) = ℒ(x, yStar) - ℒ(xStar, y)`. -/
def dualityGap (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) (x : H) (y : G) : EReal :=
  lagrangian f g L x yStar - lagrangian f g L xStar y

/-- Definitional unfolding of `dualityGap`. -/
theorem dualityGap_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) (x : H) (y : G) :
    dualityGap f g L xStar yStar x y =
      lagrangian f g L x yStar - lagrangian f g L xStar y :=
  rfl

/-- Real-valued primal-dual duality gap on `dom f × dom g*`. -/
def realDualityGap (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) (x : H) (y : G) : ℝ :=
  (f x).toReal + (TauCeti.fenchelConjugate (innerₗ G) g y).toReal +
    ⟪yStar, L x⟫_ℝ - ⟪y, L xStar⟫_ℝ -
    (f xStar).toReal - (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal

/-- Definitional unfolding of `realDualityGap`. -/
theorem realDualityGap_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) (x : H) (y : G) :
    realDualityGap f g L xStar yStar x y =
      (f x).toReal + (TauCeti.fenchelConjugate (innerₗ G) g y).toReal +
        ⟪yStar, L x⟫_ℝ - ⟪y, L xStar⟫_ℝ -
        (f xStar).toReal - (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal :=
  rfl

end SaddlePointDefs

section SaddlePointAndGap

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace H] [CompleteSpace G]

/-- A pair `(xStar, yStar) ∈ H × G` is a *KKT point* for `(f, g, L)` when
`-L* yStar ∈ ∂f(xStar)` and `L xStar ∈ ∂g*(yStar)`. -/
def IsKKTPoint (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) : Prop :=
  -L.adjoint yStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
    L xStar ∈ TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) yStar

/-- Definitional unfolding of `IsKKTPoint`. -/
theorem isKKTPoint_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (xStar : H) (yStar : G) :
    IsKKTPoint f g L xStar yStar ↔
      -L.adjoint yStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
        L xStar ∈
          TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) yStar :=
  Iff.rfl

/-- Simp characterization of `IsKKTPoint`. -/
@[simp, grind =]
theorem isKKTPoint_iff {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    {xStar : H} {yStar : G} :
    IsKKTPoint f g L xStar yStar ↔
      -L.adjoint yStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
        L xStar ∈
          TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) yStar :=
  Iff.rfl

/-- At a KKT point `(xStar, yStar)`, `f xStar ≠ ⊥`. -/
theorem IsKKTPoint.apply_ne_bot {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    {xStar : H} {yStar : G} (h : IsKKTPoint f g L xStar yStar) : f xStar ≠ ⊥ :=
  TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) h.1

/-- At a KKT point `(xStar, yStar)`, `f xStar ≠ ⊤`. -/
theorem IsKKTPoint.apply_ne_top {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    {xStar : H} {yStar : G} (h : IsKKTPoint f g L xStar yStar) : f xStar ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H) h.1

/-- At a KKT point `(xStar, yStar)`, `g* yStar ≠ ⊥`. -/
theorem IsKKTPoint.fenchelConjugate_ne_bot {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    {xStar : H} {yStar : G} (h : IsKKTPoint f g L xStar yStar) :
    TauCeti.fenchelConjugate (innerₗ G) g yStar ≠ ⊥ :=
  TauCeti.ne_bot_of_mem_subdifferential (innerₗ G) h.2

/-- At a KKT point `(xStar, yStar)`, `g* yStar ≠ ⊤`. -/
theorem IsKKTPoint.fenchelConjugate_ne_top {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    {xStar : H} {yStar : G} (h : IsKKTPoint f g L xStar yStar) :
    TauCeti.fenchelConjugate (innerₗ G) g yStar ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ G) h.2

/-- The set `Z ⊆ H × G` of all KKT points for `(f, g, L)`. -/
def kktSet (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) : Set (H × G) :=
  {z | IsKKTPoint f g L z.1 z.2}

/-- Definitional unfolding of `kktSet`. -/
theorem kktSet_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) :
    kktSet f g L = {z | IsKKTPoint f g L z.1 z.2} :=
  rfl

/-- Membership characterization for `kktSet`. -/
@[simp, grind =]
theorem mem_kktSet_iff {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G} {z : H × G} :
    z ∈ kktSet f g L ↔ IsKKTPoint f g L z.1 z.2 :=
  Iff.rfl

/-- The set of all KKT points viewed in the Hilbert direct sum `WithLp 2 (H × G)`. -/
def kktLpSet (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) : Set (WithLp 2 (H × G)) :=
  {z | IsKKTPoint f g L z.ofLp.1 z.ofLp.2}

/-- Definitional unfolding of `kktLpSet`. -/
theorem kktLpSet_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) :
    kktLpSet f g L = {z | IsKKTPoint f g L z.ofLp.1 z.ofLp.2} :=
  rfl

/-- Membership characterization for `kktLpSet`. -/
@[simp, grind =]
theorem mem_kktLpSet_iff {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    {z : WithLp 2 (H × G)} :
    z ∈ kktLpSet f g L ↔ IsKKTPoint f g L z.ofLp.1 z.ofLp.2 :=
  Iff.rfl

/-- Expansion of `dualityGap` as `f x + g* y + coe(...)` valid everywhere on `H × G` when `f`
never takes `⊥`, `g` is proper, convex, and lower semicontinuous, and `(xStar, yStar)` is a KKT
point. -/
theorem dualityGap_eq_add_coe {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar) (x : H) (y : G) :
    dualityGap f g L xStar yStar x y =
      f x + TauCeti.fenchelConjugate (innerₗ G) g y +
        ((⟪yStar, L x⟫_ℝ - ⟪y, L xStar⟫_ℝ - (f xStar).toReal -
          (TauCeti.fenchelConjugate (innerₗ G) g yStar).toReal : ℝ) : EReal) := by
  set gStar := TauCeti.fenchelConjugate (innerₗ G) g
  have hgStar_bot : ∀ v, gStar v ≠ ⊥ :=
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc).ne_bot
  have hxStar_eq : f xStar = ((f xStar).toReal : EReal) :=
    (EReal.coe_toReal hkkt.apply_ne_top hkkt.apply_ne_bot).symm
  have hyStar_eq : gStar yStar = ((gStar yStar).toReal : EReal) :=
    (EReal.coe_toReal hkkt.fenchelConjugate_ne_top hkkt.fenchelConjugate_ne_bot).symm
  rw [dualityGap_def, lagrangian_def, lagrangian_def]
  change f x + ((⟪yStar, L x⟫_ℝ : ℝ) : EReal) - gStar yStar -
      (f xStar + ((⟪y, L xStar⟫_ℝ : ℝ) : EReal) - gStar y) =
    f x + gStar y +
      ((⟪yStar, L x⟫_ℝ - ⟪y, L xStar⟫_ℝ - (f xStar).toReal - (gStar yStar).toReal : ℝ) : EReal)
  rw [hxStar_eq, hyStar_eq]
  cases hx : f x using EReal.rec with
  | bot => exact False.elim (hf_bot x hx)
  | top =>
    have hg_ne_bot : gStar y ≠ ⊥ := hgStar_bot y
    have hL1 : (⊤ : EReal) + ((⟪yStar, L x⟫_ℝ : ℝ) : EReal) - ((gStar yStar).toReal : EReal) =
        ⊤ := by
      rw [EReal.top_add_coe, EReal.top_sub_coe]
    have hL2_ne_top :
        (((f xStar).toReal : EReal) + ((⟪y, L xStar⟫_ℝ : ℝ) : EReal) - gStar y) ≠ ⊤ := by
      rw [← EReal.coe_add, sub_eq_add_neg]
      refine EReal.add_ne_top (EReal.coe_ne_top _) ?_
      intro hneg
      rw [EReal.neg_eq_top_iff] at hneg
      exact hg_ne_bot hneg
    rw [hL1, EReal.top_sub hL2_ne_top, EReal.top_add_of_ne_bot hg_ne_bot, EReal.top_add_coe]
  | coe rx =>
    cases hy : gStar y using EReal.rec with
    | bot => exact False.elim (hgStar_bot y hy)
    | top =>
      have hL2 : ((f xStar).toReal : EReal) + ((⟪y, L xStar⟫_ℝ : ℝ) : EReal) - (⊤ : EReal) = ⊥ := by
        rw [EReal.sub_top]
      rw [hL2, EReal.sub_bot, EReal.coe_add_top, EReal.top_add_coe]
      rw [← EReal.coe_add, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
    | coe ry =>
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff, EReal.toReal_coe]
      ring

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  cases a using EReal.rec <;> cases b using EReal.rec <;> simp_all [← EReal.coe_add]

/-- At any KKT point, `dualityGap` never takes the value `⊥`. -/
theorem dualityGap_ne_bot {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar) (x : H) (y : G) :
    dualityGap f g L xStar yStar x y ≠ ⊥ := by
  rw [dualityGap_eq_add_coe L hf_bot hg_prop hg_conv hg_lsc hkkt x y]
  have hg_bot := (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc).ne_bot y
  exact ereal_add_ne_bot (ereal_add_ne_bot (hf_bot x) hg_bot) (EReal.coe_ne_bot _)

/-- On `dom f × dom g*`, `dualityGap` agrees with the coercion of `realDualityGap`. -/
theorem dualityGap_eq_coe {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : H} {y : G} (hx : f x ≠ ⊤)
    (hy : TauCeti.fenchelConjugate (innerₗ G) g y ≠ ⊤) :
    dualityGap f g L xStar yStar x y = ((realDualityGap f g L xStar yStar x y : ℝ) : EReal) := by
  have hg_bot := (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc).ne_bot y
  rw [dualityGap_eq_add_coe L hf_bot hg_prop hg_conv hg_lsc hkkt x y, realDualityGap_def]
  conv_lhs =>
    rw [← EReal.coe_toReal hx (hf_bot x), ← EReal.coe_toReal hy hg_bot]
  simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]
  ring

/-- On `dom f × dom g*`, `dualityGap` is finite (`< ⊤`). -/
theorem dualityGap_lt_top {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : H} {y : G} (hx : f x ≠ ⊤)
    (hy : TauCeti.fenchelConjugate (innerₗ G) g y ≠ ⊤) :
    dualityGap f g L xStar yStar x y < ⊤ := by
  rw [dualityGap_eq_coe L hf_bot hg_prop hg_conv hg_lsc hkkt hx hy]
  exact EReal.coe_lt_top _

/-- On `dom f × dom g*`, `dualityGap` is not `⊤`. -/
theorem dualityGap_ne_top {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : H} {y : G} (hx : f x ≠ ⊤)
    (hy : TauCeti.fenchelConjugate (innerₗ G) g y ≠ ⊤) :
    dualityGap f g L xStar yStar x y ≠ ⊤ :=
  (dualityGap_lt_top L hf_bot hg_prop hg_conv hg_lsc hkkt hx hy).ne

/-- Everywhere on `H × G`, `dualityGap` is nonnegative when `(xStar, yStar)` is a KKT point. -/
theorem dualityGap_nonneg {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar) (x : H) (y : G) :
    0 ≤ dualityGap f g L xStar yStar x y := by
  have hgStar_bot : ∀ v, TauCeti.fenchelConjugate (innerₗ G) g v ≠ ⊥ :=
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc).ne_bot
  rw [dualityGap_eq_add_coe L hf_bot hg_prop hg_conv hg_lsc hkkt x y]
  rcases eq_or_ne (f x) ⊤ with hx | hx
  · rw [hx, EReal.top_add_of_ne_bot (hgStar_bot y), EReal.top_add_coe]
    exact le_top
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ G) g y) ⊤ with hy | hy
  · rw [hy, EReal.add_top_of_ne_bot (hf_bot x), EReal.top_add_coe]
    exact le_top
  have hf_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hkkt.1 hx
  have hg_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hkkt.2 hy
  rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub,
    inner_sub_left, real_inner_comm yStar (L x), real_inner_comm yStar (L xStar)] at hf_sub
  rw [innerₗ_apply_apply, inner_sub_left] at hg_sub
  rw [← EReal.coe_toReal hx (hf_bot x), ← EReal.coe_toReal hy (hgStar_bot y),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  linarith

/-- On `dom f × dom g*`, `realDualityGap` is nonnegative. -/
theorem realDualityGap_nonneg {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : H} {y : G} (hx : f x ≠ ⊤)
    (hy : TauCeti.fenchelConjugate (innerₗ G) g y ≠ ⊤) :
    0 ≤ realDualityGap f g L xStar yStar x y := by
  have h := dualityGap_nonneg L hf_bot hg_prop hg_conv hg_lsc hkkt x y
  rwa [dualityGap_eq_coe L hf_bot hg_prop hg_conv hg_lsc hkkt hx hy, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at h

end SaddlePointAndGap

section ErgodicDualityGap

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Ergodic Jensen inequality for `realDualityGap` over `Finset.Icc 1 k` (`k ≥ 1`). -/
theorem realDualityGap_ergodic_le {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (xStar : H) (yStar : G)
    {x : ℕ → H} {y : ℕ → G} {k : ℕ} (hk : 0 < k)
    (hdom : ∀ i ∈ Finset.Icc 1 k,
      f (x i) ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ G) g (y i) ≠ ⊤) :
    (f ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, x i) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ G) g ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, y i) ≠ ⊤) ∧
      realDualityGap f g L xStar yStar
        ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, x i) ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, y i) ≤
        (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, realDualityGap f g L xStar yStar (x i) (y i) := by
  set gStar := TauCeti.fenchelConjugate (innerₗ G) g
  have hgStar_bot : ∀ v, gStar v ≠ ⊥ :=
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc).ne_bot
  have hgStar_conv : Convex ℝ {q : G × ℝ | gStar q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) g
  have hf_on : ConvexOn ℝ {u | f u ≠ ⊤} (fun u ↦ (f u).toReal) :=
    TauCeti.convexOn_toReal hf_conv hf_bot
  have hg_on : ConvexOn ℝ {v | gStar v ≠ ⊤} (fun v ↦ (gStar v).toReal) :=
    TauCeti.convexOn_toReal hgStar_conv hgStar_bot
  let t : Finset ℕ := Finset.Icc 1 k
  let w : ℕ → ℝ := fun _ ↦ (k : ℝ)⁻¹
  have hw0 : ∀ i ∈ t, 0 ≤ w i := fun _ _ ↦ by positivity
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hw1 : ∑ i ∈ t, w i = 1 := by
    dsimp only [t, w]
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ hk_ne]
  have hx_bar_eq : (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, x i = ∑ i ∈ t, w i • x i := by
    rw [Finset.smul_sum]
  have hy_bar_eq : (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, y i = ∑ i ∈ t, w i • y i := by
    rw [Finset.smul_sum]
  have hx_dom : f ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, x i) ≠ ⊤ := by
    rw [hx_bar_eq]
    exact (TauCeti.convex_setOf_ne_top hf_conv).sum_mem hw0 hw1 fun i hi ↦ (hdom i hi).1
  have hy_dom : gStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, y i) ≠ ⊤ := by
    rw [hy_bar_eq]
    exact (TauCeti.convex_setOf_ne_top hgStar_conv).sum_mem hw0 hw1 fun i hi ↦ (hdom i hi).2
  refine ⟨⟨hx_dom, hy_dom⟩, ?_⟩
  have hjen_f : (f ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, x i)).toReal ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, (f (x i)).toReal := by
    rw [hx_bar_eq, Finset.mul_sum]
    simpa only [smul_eq_mul] using hf_on.map_sum_le hw0 hw1 fun i hi ↦ (hdom i hi).1
  have hjen_g : (gStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, y i)).toReal ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, (gStar (y i)).toReal := by
    rw [hy_bar_eq, Finset.mul_sum]
    simpa only [smul_eq_mul] using hg_on.map_sum_le hw0 hw1 fun i hi ↦ (hdom i hi).2
  have hlin_x : ⟪yStar, L ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, x i)⟫_ℝ =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, ⟪yStar, L (x i)⟫_ℝ := by
    rw [map_smul, map_sum, real_inner_smul_right, inner_sum]
  have hlin_y : ⟪(k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, y i, L xStar⟫_ℝ =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, ⟪y i, L xStar⟫_ℝ := by
    rw [real_inner_smul_left, sum_inner]
  have hconst_f : (f xStar).toReal = (k : ℝ)⁻¹ * ∑ _i ∈ Finset.Icc 1 k, (f xStar).toReal := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hk_ne, one_mul]
  have hconst_g : (gStar yStar).toReal =
      (k : ℝ)⁻¹ * ∑ _i ∈ Finset.Icc 1 k, (gStar yStar).toReal := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hk_ne, one_mul]
  rw [realDualityGap_def]
  change (f ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, x i)).toReal +
      (gStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, y i)).toReal +
      ⟪yStar, L ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, x i)⟫_ℝ -
      ⟪(k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, y i, L xStar⟫_ℝ -
      (f xStar).toReal - (gStar yStar).toReal ≤
    (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
      ((f (x i)).toReal + (gStar (y i)).toReal + ⟪yStar, L (x i)⟫_ℝ -
        ⟪y i, L xStar⟫_ℝ - (f xStar).toReal - (gStar yStar).toReal)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
  linarith

end ErgodicDualityGap

/-! ### Chambolle--Pock Iteration -/

section Iteration

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace H] [CompleteSpace G]

/-- One primal-first Chambolle--Pock step `(x, y) ↦ (x⁺, y⁺)`. -/
def chambollePockStep (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (z : H × G) : H × G :=
  let xNext := TauCeti.proximalMap f (Real.toNNReal τ) (z.1 - τ • L.adjoint z.2)
  let yNext := TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ G) g) (Real.toNNReal σ)
    (z.2 + σ • L (xNext + θ • (xNext - z.1)))
  (xNext, yNext)

/-- Definitional unfolding of `chambollePockStep`. -/
theorem chambollePockStep_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (z : H × G) :
    chambollePockStep f g L τ σ θ z =
      (TauCeti.proximalMap f (Real.toNNReal τ) (z.1 - τ • L.adjoint z.2),
       TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ G) g) (Real.toNNReal σ)
         (z.2 + σ • L (TauCeti.proximalMap f (Real.toNNReal τ) (z.1 - τ • L.adjoint z.2) +
           θ • (TauCeti.proximalMap f (Real.toNNReal τ) (z.1 - τ • L.adjoint z.2) - z.1)))) :=
  rfl

/-- Primal component of `chambollePockStep`. -/
@[simp, grind =]
theorem chambollePockStep_fst (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (z : H × G) :
    (chambollePockStep f g L τ σ θ z).1 =
      TauCeti.proximalMap f (Real.toNNReal τ) (z.1 - τ • L.adjoint z.2) :=
  rfl

/-- Dual component of `chambollePockStep`. -/
@[simp, grind =]
theorem chambollePockStep_snd (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (z : H × G) :
    (chambollePockStep f g L τ σ θ z).2 =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ G) g) (Real.toNNReal σ)
        (z.2 + σ • L ((chambollePockStep f g L τ σ θ z).1 +
          θ • ((chambollePockStep f g L τ σ θ z).1 - z.1))) :=
  rfl

/-- Sequence `k ↦ (x^k, y^k)` generated by iterating `chambollePockStep` from `z₀`. -/
def chambollePockIter (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (z₀ : H × G) : ℕ → H × G
  | 0 => z₀
  | k + 1 => chambollePockStep f g L τ σ θ (chambollePockIter f g L τ σ θ z₀ k)

/-- Initial iterate of `chambollePockIter`. -/
@[simp]
theorem chambollePockIter_zero (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (z₀ : H × G) :
    chambollePockIter f g L τ σ θ z₀ 0 = z₀ :=
  rfl

/-- Recurrence relation for `chambollePockIter`. -/
@[simp]
theorem chambollePockIter_succ (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (z₀ : H × G) (k : ℕ) :
    chambollePockIter f g L τ σ θ z₀ (k + 1) =
      chambollePockStep f g L τ σ θ (chambollePockIter f g L τ σ θ z₀ k) :=
  rfl

/-- Relational specification of a Chambolle--Pock sequence `(x^k, y^k)_{k ∈ ℕ}`. -/
def IsChambollePockSeq (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (x : ℕ → H) (y : ℕ → G) : Prop :=
  ∀ k : ℕ,
    x (k + 1) = TauCeti.proximalMap f (Real.toNNReal τ) (x k - τ • L.adjoint (y k)) ∧
    y (k + 1) = TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ G) g) (Real.toNNReal σ)
      (y k + σ • L (x (k + 1) + θ • (x (k + 1) - x k)))

/-- Definitional unfolding of `IsChambollePockSeq`. -/
theorem isChambollePockSeq_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (x : ℕ → H) (y : ℕ → G) :
    IsChambollePockSeq f g L τ σ θ x y ↔
      ∀ k : ℕ,
        x (k + 1) = TauCeti.proximalMap f (Real.toNNReal τ) (x k - τ • L.adjoint (y k)) ∧
        y (k + 1) = TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ G) g) (Real.toNNReal σ)
          (y k + σ • L (x (k + 1) + θ • (x (k + 1) - x k))) :=
  Iff.rfl

/-- A pair of sequences `(x, y)` satisfies `IsChambollePockSeq` iff `(x k, y k)` equals
`chambollePockIter f g L τ σ θ (x 0, y 0) k` for all `k`. -/
theorem isChambollePockSeq_iff_eq_iter (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G)
    (τ σ θ : ℝ) (x : ℕ → H) (y : ℕ → G) :
    IsChambollePockSeq f g L τ σ θ x y ↔
      ∀ k : ℕ, (x k, y k) = chambollePockIter f g L τ σ θ (x 0, y 0) k := by
  constructor
  · intro h k
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨hx, hy⟩ := h k
      rw [chambollePockIter_succ, ← ih]
      refine Prod.ext hx ?_
      change y (k + 1) = (chambollePockStep f g L τ σ θ (x k, y k)).2
      rw [chambollePockStep_snd, chambollePockStep_fst, ← hx]
      exact hy
  · intro h k
    have hk := h (k + 1)
    rw [chambollePockIter_succ, ← h k] at hk
    have h1 : x (k + 1) =
        TauCeti.proximalMap f (Real.toNNReal τ) (x k - τ • L.adjoint (y k)) :=
      congrArg Prod.fst hk
    have h2 : y (k + 1) = (chambollePockStep f g L τ σ θ (x k, y k)).2 :=
      congrArg Prod.snd hk
    rw [chambollePockStep_snd, chambollePockStep_fst, ← h1] at h2
    exact ⟨h1, h2⟩

/-- Every positive-index primal iterate `x^{k+1}` belongs to `dom f`. -/
theorem chambollePockSeq_fst_ne_top {f : H → EReal} {g : G → EReal}
    (L : H →L[ℝ] G) (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {τ σ θ : ℝ} (hτ : 0 < τ) {x : ℕ → H} {y : ℕ → G}
    (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    f (x (k + 1)) ≠ ⊤ := by
  rw [(hseq k).1]
  exact TauCeti.apply_proximalMap_ne_top hf_prop hf_conv hf_lsc (Real.toNNReal_pos.mpr hτ) _

/-- Every positive-index dual iterate `y^{k+1}` belongs to `dom g*`. -/
theorem chambollePockSeq_snd_ne_top {f : H → EReal} {g : G → EReal}
    (L : H →L[ℝ] G) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hσ : 0 < σ) {x : ℕ → H} {y : ℕ → G}
    (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    TauCeti.fenchelConjugate (innerₗ G) g (y (k + 1)) ≠ ⊤ := by
  rw [(hseq k).2]
  exact TauCeti.apply_proximalMap_ne_top
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) g)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g) (Real.toNNReal_pos.mpr hσ) _

/-- Primal subdifferential inclusion at `x^{k+1}`:
`τ⁻¹ • (x^k - x^{k+1}) - L* y^k ∈ ∂f(x^{k+1})`. -/
theorem chambollePockSeq_fst_mem_subdifferential
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G) (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {τ σ θ : ℝ} (hτ : 0 < τ) {x : ℕ → H} {y : ℕ → G}
    (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    τ⁻¹ • (x k - x (k + 1)) - L.adjoint (y k) ∈
      TauCeti.subdifferential (innerₗ H) f (x (k + 1)) := by
  have hx := (hseq k).1
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hf_prop hf_conv hf_lsc
    (Real.toNNReal_pos.mpr hτ) (x k - τ • L.adjoint (y k))
  rw [← hx, Real.coe_toNNReal τ hτ.le] at hmem
  have heq : τ⁻¹ • ((x k - τ • L.adjoint (y k)) - x (k + 1)) =
      τ⁻¹ • (x k - x (k + 1)) - L.adjoint (y k) := by
    rw [show (x k - τ • L.adjoint (y k)) - x (k + 1) = (x k - x (k + 1)) - τ • L.adjoint (y k)
      by abel, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  rwa [heq] at hmem

/-- Dual subdifferential inclusion at `y^{k+1}`:
`-θ • L x^k + σ⁻¹ • y^k + (1 + θ) • L x^{k+1} - σ⁻¹ • y^{k+1} ∈ ∂g*(y^{k+1})`. -/
theorem chambollePockSeq_snd_mem_subdifferential
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hσ : 0 < σ) {x : ℕ → H} {y : ℕ → G}
    (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    -θ • L (x k) + σ⁻¹ • y k + (1 + θ) • L (x (k + 1)) - σ⁻¹ • y (k + 1) ∈
      TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) (y (k + 1)) := by
  have hy := (hseq k).2
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) g)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g)
    (Real.toNNReal_pos.mpr hσ) (y k + σ • L (x (k + 1) + θ • (x (k + 1) - x k)))
  rw [← hy, Real.coe_toNNReal σ hσ.le] at hmem
  have heq : σ⁻¹ • ((y k + σ • L (x (k + 1) + θ • (x (k + 1) - x k))) - y (k + 1)) =
      -θ • L (x k) + σ⁻¹ • y k + (1 + θ) • L (x (k + 1)) - σ⁻¹ • y (k + 1) := by
    rw [show (y k + σ • L (x (k + 1) + θ • (x (k + 1) - x k))) - y (k + 1) =
        (y k - y (k + 1)) + σ • L (x (k + 1) + θ • (x (k + 1) - x k)) by abel,
      smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, map_add, map_smul, map_sub]
    module
  rwa [heq] at hmem

end Iteration

/-! ### Step-Size and Relaxation Parameter Conditions -/

section ParameterConditions

/-- The denominator `1 - 2θ + 9θ^2 - 4θ^3` in the Chambolle--Pock step-size bound. -/
def paramDenominator (θ : ℝ) : ℝ :=
  1 - 2 * θ + 9 * θ ^ 2 - 4 * θ ^ 3

/-- Definitional unfolding of `paramDenominator`. -/
theorem paramDenominator_def (θ : ℝ) :
    paramDenominator θ = 1 - 2 * θ + 9 * θ ^ 2 - 4 * θ ^ 3 :=
  rfl

/-- Sum-of-squares factorization `1 - 2θ + 9θ^2 - 4θ^3 = (1 - θ)^2 + 4θ^2(2 - θ)`. -/
theorem paramDenominator_eq (θ : ℝ) :
    paramDenominator θ = (1 - θ) ^ 2 + 4 * θ ^ 2 * (2 - θ) := by
  rw [paramDenominator_def]
  ring

/-- Positivity of `paramDenominator θ` for `0 < θ ≤ 1`. -/
theorem paramDenominator_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < paramDenominator θ := by
  rw [paramDenominator_eq]
  have h1 : 0 ≤ (1 - θ) ^ 2 := sq_nonneg _
  have h2θ : 0 < 2 - θ := by linarith
  have h2 : 0 < 4 * θ ^ 2 * (2 - θ) := by positivity
  linarith

/-- Non-strict Chambolle--Pock step-size condition for `0 < θ ≤ 1`. -/
def ParamCond {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : H →L[ℝ] G) (τ σ θ : ℝ) : Prop :=
  0 < τ ∧ 0 < σ ∧ 0 < θ ∧ θ ≤ 1 ∧
    σ * τ * ‖L‖ ^ 2 ≤ 4 * θ * (2 - θ) / paramDenominator θ

/-- Definitional unfolding of `ParamCond`. -/
theorem paramCond_def {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : H →L[ℝ] G) (τ σ θ : ℝ) :
    ParamCond L τ σ θ ↔
      0 < τ ∧ 0 < σ ∧ 0 < θ ∧ θ ≤ 1 ∧
        σ * τ * ‖L‖ ^ 2 ≤ 4 * θ * (2 - θ) / paramDenominator θ :=
  Iff.rfl

/-- Strict Chambolle--Pock step-size condition for `0 < θ ≤ 1`. -/
def StrictParamCond {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : H →L[ℝ] G) (τ σ θ : ℝ) : Prop :=
  0 < τ ∧ 0 < σ ∧ 0 < θ ∧ θ ≤ 1 ∧
    σ * τ * ‖L‖ ^ 2 < 4 * θ * (2 - θ) / paramDenominator θ

/-- Definitional unfolding of `StrictParamCond`. -/
theorem strictParamCond_def {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : H →L[ℝ] G) (τ σ θ : ℝ) :
    StrictParamCond L τ σ θ ↔
      0 < τ ∧ 0 < σ ∧ 0 < θ ∧ θ ≤ 1 ∧
        σ * τ * ‖L‖ ^ 2 < 4 * θ * (2 - θ) / paramDenominator θ :=
  Iff.rfl

/-- Strict parameter condition implies the non-strict parameter condition. -/
theorem StrictParamCond.paramCond {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {L : H →L[ℝ] G} {τ σ θ : ℝ}
    (h : StrictParamCond L τ σ θ) : ParamCond L τ σ θ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.le⟩

section ParamLemmas

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {L : H →L[ℝ] G} {τ σ θ : ℝ}

/-- Cleared-denominator polynomial nonnegativity under `ParamCond`. -/
theorem ParamCond.poly_nonneg (h : ParamCond L τ σ θ) :
    0 ≤ 4 * θ * (2 - θ) - σ * τ * ‖L‖ ^ 2 * paramDenominator θ := by
  have hden := paramDenominator_pos h.2.2.1 h.2.2.2.1
  have hmul := (le_div_iff₀ hden).mp h.2.2.2.2
  linarith

/-- Product bound `σ * τ * ‖L‖ ^ 2 * (1 + θ) ^ 2 ≤ 4` under `ParamCond`. -/
theorem ParamCond.mul_sq_le (h : ParamCond L τ σ θ) :
    σ * τ * ‖L‖ ^ 2 * (1 + θ) ^ 2 ≤ 4 := by
  have hθ0 := h.2.2.1
  have hθ1 := h.2.2.2.1
  have hpoly := h.poly_nonneg
  have hid : paramDenominator θ - θ * (2 - θ) * (1 + θ) ^ 2 = (1 - θ) ^ 4 := by
    rw [paramDenominator_def]
    ring
  have hle_den : θ * (2 - θ) * (1 + θ) ^ 2 ≤ paramDenominator θ := by
    linarith [show (0 : ℝ) ≤ (1 - θ) ^ 4 by positivity]
  have hcoef : 0 ≤ σ * τ * ‖L‖ ^ 2 := by
    have hτ := h.1
    have hσ := h.2.1
    positivity
  have hstep : σ * τ * ‖L‖ ^ 2 * (1 + θ) ^ 2 * (θ * (2 - θ)) ≤ 4 * (θ * (2 - θ)) := by
    calc σ * τ * ‖L‖ ^ 2 * (1 + θ) ^ 2 * (θ * (2 - θ))
        = σ * τ * ‖L‖ ^ 2 * (θ * (2 - θ) * (1 + θ) ^ 2) := by ring
      _ ≤ σ * τ * ‖L‖ ^ 2 * paramDenominator θ :=
          mul_le_mul_of_nonneg_left hle_den hcoef
      _ ≤ 4 * θ * (2 - θ) := by linarith
      _ = 4 * (θ * (2 - θ)) := by ring
  have h2θ : 0 < 2 - θ := by linarith
  exact le_of_mul_le_mul_right hstep (by positivity)

/-- Square-root bound `√(τ * σ) * (1 + θ) * ‖L‖ ≤ 2` under `ParamCond`. -/
theorem ParamCond.sqrt_mul_le (h : ParamCond L τ σ θ) :
    Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ ≤ 2 := by
  have hτ := h.1
  have hσ := h.2.1
  have hθ0 := h.2.2.1
  have hsq : (Real.sqrt (τ * σ) * (1 + θ) * ‖L‖) ^ 2 ≤ 2 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hle := h.mul_sq_le
    linarith
  nlinarith [show (0 : ℝ) ≤ Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ by positivity]

/-- Strict cleared-denominator polynomial positivity under `StrictParamCond`. -/
theorem StrictParamCond.poly_pos (h : StrictParamCond L τ σ θ) :
    0 < 4 * θ * (2 - θ) - σ * τ * ‖L‖ ^ 2 * paramDenominator θ := by
  have hden := paramDenominator_pos h.2.2.1 h.2.2.2.1
  have hmul := (lt_div_iff₀ hden).mp h.2.2.2.2
  linarith

/-- Strict product bound `σ * τ * ‖L‖ ^ 2 * (1 + θ) ^ 2 < 4` under `StrictParamCond`. -/
theorem StrictParamCond.mul_sq_lt (h : StrictParamCond L τ σ θ) :
    σ * τ * ‖L‖ ^ 2 * (1 + θ) ^ 2 < 4 := by
  have hθ0 := h.2.2.1
  have hθ1 := h.2.2.2.1
  have hpoly := h.poly_pos
  have hid : paramDenominator θ - θ * (2 - θ) * (1 + θ) ^ 2 = (1 - θ) ^ 4 := by
    rw [paramDenominator_def]
    ring
  have hle_den : θ * (2 - θ) * (1 + θ) ^ 2 ≤ paramDenominator θ := by
    linarith [show (0 : ℝ) ≤ (1 - θ) ^ 4 by positivity]
  have hcoef : 0 ≤ σ * τ * ‖L‖ ^ 2 := by
    have hτ := h.1
    have hσ := h.2.1
    positivity
  have hstep : σ * τ * ‖L‖ ^ 2 * (1 + θ) ^ 2 * (θ * (2 - θ)) < 4 * (θ * (2 - θ)) := by
    calc σ * τ * ‖L‖ ^ 2 * (1 + θ) ^ 2 * (θ * (2 - θ))
        = σ * τ * ‖L‖ ^ 2 * (θ * (2 - θ) * (1 + θ) ^ 2) := by ring
      _ ≤ σ * τ * ‖L‖ ^ 2 * paramDenominator θ :=
          mul_le_mul_of_nonneg_left hle_den hcoef
      _ < 4 * θ * (2 - θ) := by linarith
      _ = 4 * (θ * (2 - θ)) := by ring
  have h2θ : 0 < 2 - θ := by linarith
  exact lt_of_mul_lt_mul_right hstep (by positivity)

/-- Strict square-root bound `√(τ * σ) * (1 + θ) * ‖L‖ < 2` under `StrictParamCond`. -/
theorem StrictParamCond.sqrt_mul_lt (h : StrictParamCond L τ σ θ) :
    Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ < 2 := by
  have hτ := h.1
  have hσ := h.2.1
  have hθ0 := h.2.2.1
  have hsq : (Real.sqrt (τ * σ) * (1 + θ) * ‖L‖) ^ 2 < 2 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hlt := h.mul_sq_lt
    linarith
  nlinarith [show (0 : ℝ) ≤ Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ by positivity]

end ParamLemmas

end ParameterConditions

/-! ### Preconditioning Operator `P` and Induced Metric/Hilbert Geometry -/

section PDHGConstants

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Lower spectral constant `(1 - √(τ σ) (1 + θ) ‖L‖ / 2) * min τ⁻¹ σ⁻¹`. -/
def pdhgLowerConst (L : H →L[ℝ] G) (τ σ θ : ℝ) : ℝ :=
  (1 - Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ / 2) * min τ⁻¹ σ⁻¹

/-- Definitional unfolding of `pdhgLowerConst`. -/
theorem pdhgLowerConst_def (L : H →L[ℝ] G) (τ σ θ : ℝ) :
    pdhgLowerConst L τ σ θ = (1 - Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ / 2) * min τ⁻¹ σ⁻¹ :=
  rfl

/-- Upper spectral constant `(1 + √(τ σ) (1 + θ) ‖L‖ / 2) * max τ⁻¹ σ⁻¹`. -/
def pdhgUpperConst (L : H →L[ℝ] G) (τ σ θ : ℝ) : ℝ :=
  (1 + Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ / 2) * max τ⁻¹ σ⁻¹

/-- Definitional unfolding of `pdhgUpperConst`. -/
theorem pdhgUpperConst_def (L : H →L[ℝ] G) (τ σ θ : ℝ) :
    pdhgUpperConst L τ σ θ = (1 + Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ / 2) * max τ⁻¹ σ⁻¹ :=
  rfl

/-- Under `StrictParamCond`, `pdhgLowerConst L τ σ θ > 0`. -/
theorem pdhgLowerConst_pos {L : H →L[ℝ] G} {τ σ θ : ℝ} (h : StrictParamCond L τ σ θ) :
    0 < pdhgLowerConst L τ σ θ := by
  have h1r : 0 < 1 - Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ / 2 := by linarith [h.sqrt_mul_lt]
  exact mul_pos h1r (lt_min (inv_pos.mpr h.1) (inv_pos.mpr h.2.1))

/-- Under `StrictParamCond`, `pdhgUpperConst L τ σ θ > 0`. -/
theorem pdhgUpperConst_pos {L : H →L[ℝ] G} {τ σ θ : ℝ} (h : StrictParamCond L τ σ θ) :
    0 < pdhgUpperConst L τ σ θ := by
  have hτ := h.1
  have hσ := h.2.1
  have hθ0 := h.2.2.1
  have h1r : 0 < 1 + Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ / 2 := by positivity
  exact mul_pos h1r (lt_max_of_lt_left (inv_pos.mpr hτ))

end PDHGConstants

section PDHGMetric

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace H] [CompleteSpace G]

/-- Preconditioning block operator `P(x, y) = (τ⁻¹ x - ((1 + θ)/2) L* y, -((1 + θ)/2) L x + σ⁻¹ y)`
on the Hilbert direct sum `WithLp 2 (H × G)`. -/
def pdhgOperator (L : H →L[ℝ] G) (τ σ θ : ℝ) :
    WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H G
  let hc1 : WithLp 2 (H × G) →L[ℝ] H := (ContinuousLinearMap.fst ℝ H G).comp e.toContinuousLinearMap
  let hc2 : WithLp 2 (H × G) →L[ℝ] G := (ContinuousLinearMap.snd ℝ H G).comp e.toContinuousLinearMap
  e.symm.toContinuousLinearMap.comp <|
    (τ⁻¹ • hc1 - ((1 + θ) / 2) • L.adjoint.comp hc2).prod
      (-((1 + θ) / 2) • L.comp hc1 + σ⁻¹ • hc2)

/-- Evaluation formula for `pdhgOperator`. -/
@[simp, grind =]
theorem pdhgOperator_apply (L : H →L[ℝ] G) (τ σ θ : ℝ) (z : WithLp 2 (H × G)) :
    pdhgOperator L τ σ θ z =
      WithLp.toLp 2
        (τ⁻¹ • z.ofLp.1 - ((1 + θ) / 2) • L.adjoint z.ofLp.2,
         -((1 + θ) / 2) • L z.ofLp.1 + σ⁻¹ • z.ofLp.2) :=
  rfl

/-- Bilinear form `⟪z₁, z₂⟫_P = ⟪z₁, P z₂⟫` induced by `pdhgOperator`. -/
def pdhgInner (L : H →L[ℝ] G) (τ σ θ : ℝ) (z₁ z₂ : WithLp 2 (H × G)) : ℝ :=
  ⟪z₁, pdhgOperator L τ σ θ z₂⟫_ℝ

/-- Definitional unfolding of `pdhgInner`. -/
theorem pdhgInner_def (L : H →L[ℝ] G) (τ σ θ : ℝ) (z₁ z₂ : WithLp 2 (H × G)) :
    pdhgInner L τ σ θ z₁ z₂ = ⟪z₁, pdhgOperator L τ σ θ z₂⟫_ℝ :=
  rfl

/-- Quadratic form `‖z‖_P^2 = ⟪z, P z⟫` induced by `pdhgOperator`. -/
def pdhgNormSq (L : H →L[ℝ] G) (τ σ θ : ℝ) (z : WithLp 2 (H × G)) : ℝ :=
  pdhgInner L τ σ θ z z

/-- Definitional unfolding of `pdhgNormSq`. -/
theorem pdhgNormSq_def (L : H →L[ℝ] G) (τ σ θ : ℝ) (z : WithLp 2 (H × G)) :
    pdhgNormSq L τ σ θ z = pdhgInner L τ σ θ z z :=
  rfl

/-- Seminorm / norm `‖z‖_P = √(⟪z, P z⟫)` induced by `pdhgOperator`. -/
def pdhgNorm (L : H →L[ℝ] G) (τ σ θ : ℝ) (z : WithLp 2 (H × G)) : ℝ :=
  Real.sqrt (pdhgNormSq L τ σ θ z)

/-- Definitional unfolding of `pdhgNorm`. -/
theorem pdhgNorm_def (L : H →L[ℝ] G) (τ σ θ : ℝ) (z : WithLp 2 (H × G)) :
    pdhgNorm L τ σ θ z = Real.sqrt (pdhgNormSq L τ σ θ z) :=
  rfl

/-- Explicit component formula `‖(x, y)‖_P^2 = τ⁻¹ ‖x‖^2 + σ⁻¹ ‖y‖^2 - (1 + θ) ⟪L x, y⟫`. -/
theorem pdhgNormSq_eq (L : H →L[ℝ] G) (τ σ θ : ℝ) (x : H) (y : G) :
    pdhgNormSq L τ σ θ (WithLp.toLp 2 (x, y)) =
      τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2 - (1 + θ) * ⟪L x, y⟫_ℝ := by
  rw [pdhgNormSq_def, pdhgInner_def, pdhgOperator_apply, WithLp.prod_inner_apply]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm y (L x)]
  ring

/-- Symmetry of the `P`-inner product: `⟪z₁, z₂⟫_P = ⟪z₂, z₁⟫_P`. -/
theorem pdhgInner_symm (L : H →L[ℝ] G) (τ σ θ : ℝ) (z₁ z₂ : WithLp 2 (H × G)) :
    pdhgInner L τ σ θ z₁ z₂ = pdhgInner L τ σ θ z₂ z₁ := by
  rw [pdhgInner_def, pdhgInner_def, pdhgOperator_apply, pdhgOperator_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm z₁.ofLp.1 z₂.ofLp.1,
    real_inner_comm z₁.ofLp.2 z₂.ofLp.2, real_inner_comm z₁.ofLp.2 (L z₂.ofLp.1),
    real_inner_comm z₂.ofLp.2 (L z₁.ofLp.1)]
  ring

/-- Symmetry of `pdhgOperator` with respect to the canonical inner product. -/
theorem isSymmetric_pdhgOperator (L : H →L[ℝ] G) (τ σ θ : ℝ) :
    (pdhgOperator L τ σ θ).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪pdhgOperator L τ σ θ u, v⟫_ℝ = ⟪u, pdhgOperator L τ σ θ v⟫_ℝ
  rw [real_inner_comm]
  exact pdhgInner_symm L τ σ θ v u

/-- Two-sided quadratic form estimate for `pdhgNormSq` in terms of the canonical `L^2` norm. -/
theorem pdhgNormSq_sandwich (L : H →L[ℝ] G) {τ σ θ : ℝ}
    (h : ParamCond L τ σ θ) (z : WithLp 2 (H × G)) :
    pdhgLowerConst L τ σ θ * ‖z‖ ^ 2 ≤ pdhgNormSq L τ σ θ z ∧
      pdhgNormSq L τ σ θ z ≤ pdhgUpperConst L τ σ θ * ‖z‖ ^ 2 := by
  have hτ := h.1
  have hσ := h.2.1
  have hθ0 := h.2.2.1
  have h1θ : 0 ≤ 1 + θ := by linarith
  set x : H := z.ofLp.1
  set y : G := z.ofLp.2
  have hz_eq : WithLp.toLp 2 (x, y) = z := WithLp.toLp_ofLp 2 z
  have hnorm_sq : ‖(WithLp.toLp 2 (x, y) : WithLp 2 (H × G))‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  set r := Real.sqrt (τ * σ) * (1 + θ) * ‖L‖
  have hcs_young : |1 + θ| * |⟪L x, y⟫_ℝ| ≤ (r / 2) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) := by
    have hcs : |⟪L x, y⟫_ℝ| ≤ ‖L‖ * ‖x‖ * ‖y‖ := by
      calc |⟪L x, y⟫_ℝ| ≤ ‖L x‖ * ‖y‖ := abs_real_inner_le_norm (L x) y
        _ ≤ (‖L‖ * ‖x‖) * ‖y‖ := mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg y)
        _ = ‖L‖ * ‖x‖ * ‖y‖ := by ring
    have hyoung : 2 * (‖x‖ * ‖y‖) ≤ Real.sqrt (τ * σ) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) := by
      set u : ℝ := Real.sqrt (Real.sqrt (σ * τ⁻¹))
      set v : ℝ := Real.sqrt (Real.sqrt (τ * σ⁻¹))
      have hsq : 0 ≤ (u * ‖x‖ - v * ‖y‖) ^ 2 := sq_nonneg _
      have hs1 : Real.sqrt (σ * τ⁻¹) = Real.sqrt (τ * σ) * τ⁻¹ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (τ * σ) * τ⁻¹)]
        congr 1
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hτ.ne']
      have hs2 : Real.sqrt (τ * σ⁻¹) = Real.sqrt (τ * σ) * σ⁻¹ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (τ * σ) * σ⁻¹)]
        congr 1
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hσ.ne']
      have hu2 : u ^ 2 = Real.sqrt (τ * σ) * τ⁻¹ := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), hs1]
      have hv2 : v ^ 2 = Real.sqrt (τ * σ) * σ⁻¹ := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), hs2]
      have huv : u * v = 1 := by
        rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity),
          show σ * τ⁻¹ * (τ * σ⁻¹) = 1 by field_simp [hτ.ne', hσ.ne'],
          Real.sqrt_one, Real.sqrt_one]
      have hexp : (u * ‖x‖ - v * ‖y‖) ^ 2 =
          Real.sqrt (τ * σ) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) - 2 * (‖x‖ * ‖y‖) := by
        calc (u * ‖x‖ - v * ‖y‖) ^ 2
            = u ^ 2 * ‖x‖ ^ 2 - 2 * (u * v) * (‖x‖ * ‖y‖) + v ^ 2 * ‖y‖ ^ 2 := by ring
          _ = (Real.sqrt (τ * σ) * τ⁻¹) * ‖x‖ ^ 2 - 2 * 1 * (‖x‖ * ‖y‖) +
                (Real.sqrt (τ * σ) * σ⁻¹) * ‖y‖ ^ 2 := by rw [hu2, hv2, huv]
          _ = Real.sqrt (τ * σ) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) - 2 * (‖x‖ * ‖y‖) := by ring
      linarith
    have hcoef : 0 ≤ (1 + θ) * ‖L‖ / 2 := by positivity
    calc |1 + θ| * |⟪L x, y⟫_ℝ|
        = (1 + θ) * |⟪L x, y⟫_ℝ| := by rw [abs_of_nonneg h1θ]
      _ ≤ (1 + θ) * (‖L‖ * ‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs h1θ
      _ = ((1 + θ) * ‖L‖ / 2) * (2 * (‖x‖ * ‖y‖)) := by ring
      _ ≤ ((1 + θ) * ‖L‖ / 2) * (Real.sqrt (τ * σ) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hyoung hcoef
      _ = (r / 2) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) := by dsimp only [r]; ring
  have habs_le : (1 + θ) * ⟪L x, y⟫_ℝ ≤ (r / 2) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) := by
    calc (1 + θ) * ⟪L x, y⟫_ℝ
        ≤ |(1 + θ) * ⟪L x, y⟫_ℝ| := le_abs_self _
      _ = |1 + θ| * |⟪L x, y⟫_ℝ| := abs_mul _ _
      _ ≤ (r / 2) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) := hcs_young
  have hneg_le : -((1 + θ) * ⟪L x, y⟫_ℝ) ≤ (r / 2) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) := by
    calc -((1 + θ) * ⟪L x, y⟫_ℝ)
        ≤ |(1 + θ) * ⟪L x, y⟫_ℝ| := neg_le_abs _
      _ = |1 + θ| * |⟪L x, y⟫_ℝ| := abs_mul _ _
      _ ≤ (r / 2) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) := hcs_young
  have hmin : min τ⁻¹ σ⁻¹ * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2 := by
    nlinarith [min_le_left τ⁻¹ σ⁻¹, min_le_right τ⁻¹ σ⁻¹, sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have hmax : τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2 ≤ max τ⁻¹ σ⁻¹ * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [le_max_left τ⁻¹ σ⁻¹, le_max_right τ⁻¹ σ⁻¹, sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  rw [← hz_eq, pdhgNormSq_eq, hnorm_sq, pdhgLowerConst_def, pdhgUpperConst_def]
  constructor
  · have hquad : (1 - r / 2) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) ≤
        τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2 - (1 + θ) * ⟪L x, y⟫_ℝ := by linarith
    have h1r : 0 ≤ 1 - r / 2 := by dsimp only [r]; linarith [h.sqrt_mul_le]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hmin h1r).trans hquad
  · have hquad : τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2 - (1 + θ) * ⟪L x, y⟫_ℝ ≤
        (1 + r / 2) * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) := by linarith
    have hr_nn : 0 ≤ 1 + r / 2 := by dsimp only [r]; positivity
    rw [mul_assoc]
    exact hquad.trans (mul_le_mul_of_nonneg_left hmax hr_nn)

/-- Under `ParamCond`, `pdhgNormSq L τ σ θ z ≥ 0` everywhere (`P` is positive semidefinite). -/
theorem pdhgNormSq_nonneg {L : H →L[ℝ] G} {τ σ θ : ℝ}
    (h : ParamCond L τ σ θ) (z : WithLp 2 (H × G)) :
    0 ≤ pdhgNormSq L τ σ θ z := by
  have hθ0 := h.2.2.1
  have hs := (pdhgNormSq_sandwich L h z).1
  have h1r : 0 ≤ 1 - Real.sqrt (τ * σ) * (1 + θ) * ‖L‖ / 2 := by linarith [h.sqrt_mul_le]
  have hlow : 0 ≤ pdhgLowerConst L τ σ θ :=
    mul_nonneg h1r (le_min (inv_pos.mpr h.1).le (inv_pos.mpr h.2.1).le)
  exact (mul_nonneg hlow (sq_nonneg ‖z‖)).trans hs

/-- Under `ParamCond`, `pdhgNorm L τ σ θ` satisfies Cauchy--Schwarz. -/
theorem abs_pdhgInner_le {L : H →L[ℝ] G} {τ σ θ : ℝ}
    (h : ParamCond L τ σ θ) (u v : WithLp 2 (H × G)) :
    |pdhgInner L τ σ θ u v| ≤ pdhgNorm L τ σ θ u * pdhgNorm L τ σ θ v := by
  have hu := pdhgNormSq_nonneg h u
  have hv := pdhgNormSq_nonneg h v
  have hdisc : pdhgInner L τ σ θ u v ^ 2 ≤ pdhgNormSq L τ σ θ u * pdhgNormSq L τ σ θ v := by
    by_cases hv0 : pdhgNormSq L τ σ θ v = 0
    · have hall : ∀ t : ℝ, 0 ≤ pdhgNormSq L τ σ θ (u + t • v) := fun t ↦
        pdhgNormSq_nonneg h (u + t • v)
      have hexp : ∀ t : ℝ, pdhgNormSq L τ σ θ (u + t • v) =
          pdhgNormSq L τ σ θ u + 2 * t * pdhgInner L τ σ θ u v := fun t ↦ by
        rw [pdhgNormSq_def, pdhgInner_def, map_add, map_smul, inner_add_left, inner_add_right,
          inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, ← pdhgInner_def, ← pdhgInner_def, ← pdhgInner_def,
          ← pdhgInner_def, ← pdhgNormSq_def, ← pdhgNormSq_def, pdhgInner_symm L τ σ θ v u, hv0]
        ring
      have hb0 : pdhgInner L τ σ θ u v = 0 := by
        by_contra hb
        have hlt := hall (-(pdhgNormSq L τ σ θ u + 1) / (2 * pdhgInner L τ σ θ u v))
        rw [hexp] at hlt
        have hcalc : pdhgNormSq L τ σ θ u +
            2 * (-(pdhgNormSq L τ σ θ u + 1) / (2 * pdhgInner L τ σ θ u v)) *
              pdhgInner L τ σ θ u v = -1 := by
          field_simp [hb]
          ring
        linarith
      rw [hb0, hv0, sq, mul_zero, mul_zero]
    · have hv_pos : 0 < pdhgNormSq L τ σ θ v := lt_of_le_of_ne hv (Ne.symm hv0)
      have hall := pdhgNormSq_nonneg h (u + (-pdhgInner L τ σ θ u v / pdhgNormSq L τ σ θ v) • v)
      rw [pdhgNormSq_def, pdhgInner_def, map_add, map_smul, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, ← pdhgInner_def, ← pdhgInner_def, ← pdhgInner_def,
        ← pdhgInner_def, ← pdhgNormSq_def, ← pdhgNormSq_def, pdhgInner_symm L τ σ θ v u] at hall
      have hmul := mul_nonneg hall hv_pos.le
      have hsimp : (pdhgNormSq L τ σ θ u +
          (-pdhgInner L τ σ θ u v / pdhgNormSq L τ σ θ v) * pdhgInner L τ σ θ u v +
          ((-pdhgInner L τ σ θ u v / pdhgNormSq L τ σ θ v) * pdhgInner L τ σ θ u v +
          (-pdhgInner L τ σ θ u v / pdhgNormSq L τ σ θ v) *
            ((-pdhgInner L τ σ θ u v / pdhgNormSq L τ σ θ v) * pdhgNormSq L τ σ θ v))) *
          pdhgNormSq L τ σ θ v =
          pdhgNormSq L τ σ θ u * pdhgNormSq L τ σ θ v - pdhgInner L τ σ θ u v ^ 2 := by
        field_simp [hv_pos.ne']
        ring
      linarith
  rw [pdhgNorm_def, pdhgNorm_def, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hu]
  exact Real.sqrt_le_sqrt hdisc

/-- Under `ParamCond`, `pdhgNorm L τ σ θ` is a `Seminorm` on `WithLp 2 (H × G)`. -/
def pdhgSeminorm {L : H →L[ℝ] G} {τ σ θ : ℝ} (h : ParamCond L τ σ θ) :
    Seminorm ℝ (WithLp 2 (H × G)) :=
  Seminorm.of (pdhgNorm L τ σ θ)
    (fun u v ↦ by
      have huv := pdhgNormSq_nonneg h (u + v)
      have hu := pdhgNormSq_nonneg h u
      have hv := pdhgNormSq_nonneg h v
      have hcs := (le_abs_self _).trans (abs_pdhgInner_le h u v)
      rw [pdhgNorm_def, pdhgNorm_def] at hcs
      have hsq : pdhgNorm L τ σ θ (u + v) ^ 2 ≤ (pdhgNorm L τ σ θ u + pdhgNorm L τ σ θ v) ^ 2 := by
        rw [pdhgNorm_def, pdhgNorm_def, pdhgNorm_def, Real.sq_sqrt huv]
        have hexp : pdhgNormSq L τ σ θ (u + v) =
            pdhgNormSq L τ σ θ u + 2 * pdhgInner L τ σ θ u v + pdhgNormSq L τ σ θ v := by
          rw [pdhgNormSq_def, pdhgInner_def, map_add, inner_add_left, inner_add_right,
            inner_add_right, ← pdhgInner_def, ← pdhgInner_def, ← pdhgInner_def,
            ← pdhgInner_def, ← pdhgNormSq_def, ← pdhgNormSq_def, pdhgInner_symm L τ σ θ v u]
          ring
        rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
        linarith
      have hnn : 0 ≤ pdhgNorm L τ σ θ u + pdhgNorm L τ σ θ v :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact (abs_le_of_sq_le_sq' hsq hnn).2)
    (fun r u ↦ by
      rw [pdhgNorm_def, pdhgNorm_def, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs,
        ← Real.sqrt_mul (sq_nonneg r)]
      congr 1
      rw [pdhgNormSq_def, pdhgInner_def, map_smul, real_inner_smul_left, real_inner_smul_right,
        ← pdhgInner_def, ← pdhgNormSq_def]
      ring)

/-- Under `StrictParamCond`, `pdhgOperator L τ σ θ` is a `MonotoneOperator.IsMetricOperator`. -/
theorem isMetricOperator_pdhgOperator {L : H →L[ℝ] G} {τ σ θ : ℝ} (h : StrictParamCond L τ σ θ) :
    MonotoneOperator.IsMetricOperator (pdhgOperator L τ σ θ)
      (pdhgLowerConst L τ σ θ) (pdhgUpperConst L τ σ θ) where
  isSymmetric := isSymmetric_pdhgOperator L τ σ θ
  pos_lower := pdhgLowerConst_pos h
  lower_le u := (pdhgNormSq_sandwich L h.paramCond u).1
  le_upper u := (pdhgNormSq_sandwich L h.paramCond u).2

/-- Under `StrictParamCond`, `pdhgOperator L τ σ θ` induces a continuous linear equivalence on
`WithLp 2 (H × G)` via Lax--Milgram. -/
def pdhgOperatorEquiv {L : H →L[ℝ] G} {τ σ θ : ℝ} (h : StrictParamCond L τ σ θ) :
    WithLp 2 (H × G) ≃L[ℝ] WithLp 2 (H × G) :=
  let B : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G) →L[ℝ] ℝ :=
    (innerSL ℝ).comp (pdhgOperator L τ σ θ)
  have hB : IsCoercive B :=
    ⟨pdhgLowerConst L τ σ θ, pdhgLowerConst_pos h, fun u ↦ by
      have hs := (pdhgNormSq_sandwich L h.paramCond u).1
      change pdhgLowerConst L τ σ θ * ‖u‖ * ‖u‖ ≤ ⟪pdhgOperator L τ σ θ u, u⟫_ℝ
      rw [real_inner_comm, ← pdhgInner_def, ← pdhgNormSq_def]
      linarith [show pdhgLowerConst L τ σ θ * ‖u‖ * ‖u‖ = pdhgLowerConst L τ σ θ * ‖u‖ ^ 2 by ring]⟩
  hB.continuousLinearEquivOfBilin

/-- `pdhgOperatorEquiv` acts as `pdhgOperator`. -/
@[simp]
theorem pdhgOperatorEquiv_apply {L : H →L[ℝ] G} {τ σ θ : ℝ} (h : StrictParamCond L τ σ θ)
    (u : WithLp 2 (H × G)) :
    pdhgOperatorEquiv h u = pdhgOperator L τ σ θ u := by
  let B : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G) →L[ℝ] ℝ :=
    (innerSL ℝ).comp (pdhgOperator L τ σ θ)
  have hB : IsCoercive B :=
    ⟨pdhgLowerConst L τ σ θ, pdhgLowerConst_pos h, fun w ↦ by
      have hs := (pdhgNormSq_sandwich L h.paramCond w).1
      change pdhgLowerConst L τ σ θ * ‖w‖ * ‖w‖ ≤ ⟪pdhgOperator L τ σ θ w, w⟫_ℝ
      rw [real_inner_comm, ← pdhgInner_def, ← pdhgNormSq_def]
      linarith [show pdhgLowerConst L τ σ θ * ‖w‖ * ‖w‖ = pdhgLowerConst L τ σ θ * ‖w‖ ^ 2 by ring]⟩
  refine ext_inner_right ℝ fun v ↦ ?_
  exact hB.continuousLinearEquivOfBilin_apply u v

/-- Under `StrictParamCond`, `pdhgOperator L τ σ θ` is bijective on `WithLp 2 (H × G)`. -/
theorem bijective_pdhgOperator {L : H →L[ℝ] G} {τ σ θ : ℝ} (h : StrictParamCond L τ σ θ) :
    Function.Bijective (pdhgOperator L τ σ θ) := by
  have heq : (pdhgOperator L τ σ θ : WithLp 2 (H × G) → WithLp 2 (H × G)) =
      pdhgOperatorEquiv h := by
    ext u
    exact (pdhgOperatorEquiv_apply h u).symm
  rw [heq]
  exact (pdhgOperatorEquiv h).bijective

end PDHGMetric

/-- Type wrapper on `WithLp 2 (H × G)` carrying the `P`-inner product and `P`-norm. -/
@[ext]
structure PDHGVec {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace H] [CompleteSpace G]
    (L : H →L[ℝ] G) (τ σ θ : ℝ) where
  /-- Underlying `L^2` product vector. -/
  toLp : WithLp 2 (H × G)

section PDHGVecGeometry

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace H] [CompleteSpace G]

instance (L : H →L[ℝ] G) (τ σ θ : ℝ) : Zero (PDHGVec L τ σ θ) := ⟨⟨0⟩⟩
instance (L : H →L[ℝ] G) (τ σ θ : ℝ) : Add (PDHGVec L τ σ θ) := ⟨fun u v ↦ ⟨u.toLp + v.toLp⟩⟩
instance (L : H →L[ℝ] G) (τ σ θ : ℝ) : Neg (PDHGVec L τ σ θ) := ⟨fun u ↦ ⟨-u.toLp⟩⟩
instance (L : H →L[ℝ] G) (τ σ θ : ℝ) : Sub (PDHGVec L τ σ θ) := ⟨fun u v ↦ ⟨u.toLp - v.toLp⟩⟩
instance (L : H →L[ℝ] G) (τ σ θ : ℝ) : SMul ℕ (PDHGVec L τ σ θ) := ⟨fun n u ↦ ⟨n • u.toLp⟩⟩
instance (L : H →L[ℝ] G) (τ σ θ : ℝ) : SMul ℤ (PDHGVec L τ σ θ) := ⟨fun z u ↦ ⟨z • u.toLp⟩⟩
instance (L : H →L[ℝ] G) (τ σ θ : ℝ) : SMul ℝ (PDHGVec L τ σ θ) := ⟨fun r u ↦ ⟨r • u.toLp⟩⟩

instance (L : H →L[ℝ] G) (τ σ θ : ℝ) : AddCommGroup (PDHGVec L τ σ θ) :=
  Function.Injective.addCommGroup PDHGVec.toLp (fun _ _ h ↦ PDHGVec.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance (L : H →L[ℝ] G) (τ σ θ : ℝ) : Module ℝ (PDHGVec L τ σ θ) :=
  Function.Injective.module ℝ
    { toFun := PDHGVec.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ PDHGVec.ext h) (fun _ _ ↦ rfl)

/-- `InnerProductSpace.Core` induced on `PDHGVec L τ σ θ` under `StrictParamCond`. -/
@[instance_reducible]
def pdhgInnerCore (L : H →L[ℝ] G) (τ σ θ : ℝ)
    (h : StrictParamCond L τ σ θ) : InnerProductSpace.Core ℝ (PDHGVec L τ σ θ) where
  inner u v := pdhgInner L τ σ θ u.toLp v.toLp
  conj_inner_symm u v := pdhgInner_symm L τ σ θ v.toLp u.toLp
  re_inner_nonneg u := pdhgNormSq_nonneg h.paramCond u.toLp
  add_left u v w := by
    change pdhgInner L τ σ θ (u.toLp + v.toLp) w.toLp =
      pdhgInner L τ σ θ u.toLp w.toLp + pdhgInner L τ σ θ v.toLp w.toLp
    simp only [pdhgInner_def, inner_add_left]
  smul_left u v r := by
    change pdhgInner L τ σ θ (r • u.toLp) v.toLp = r * pdhgInner L τ σ θ u.toLp v.toLp
    simp only [pdhgInner_def, real_inner_smul_left]
  definite u hu := by
    have hs := (pdhgNormSq_sandwich L h.paramCond u.toLp).1
    have hlow := pdhgLowerConst_pos h
    change pdhgInner L τ σ θ u.toLp u.toLp = 0 at hu
    rw [← pdhgNormSq_def] at hu
    have hle0 : ‖u.toLp‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hs.trans hu.le) hlow
    have hnorm0 : ‖u.toLp‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
    exact PDHGVec.ext (norm_eq_zero.mp hnorm0)

noncomputable instance (L : H →L[ℝ] G) (τ σ θ : ℝ) [Fact (StrictParamCond L τ σ θ)] :
    NormedAddCommGroup (PDHGVec L τ σ θ) :=
  (pdhgInnerCore L τ σ θ Fact.out).toNormedAddCommGroup

noncomputable instance (L : H →L[ℝ] G) (τ σ θ : ℝ) [Fact (StrictParamCond L τ σ θ)] :
    InnerProductSpace ℝ (PDHGVec L τ σ θ) :=
  InnerProductSpace.ofCore (pdhgInnerCore L τ σ θ Fact.out).toCore

/-- Norm formula in `PDHGVec`: `‖u‖ = pdhgNorm L τ σ θ u.toLp`. -/
theorem norm_pdhgVec_eq (L : H →L[ℝ] G) (τ σ θ : ℝ) [Fact (StrictParamCond L τ σ θ)]
    (u : PDHGVec L τ σ θ) :
    ‖u‖ = pdhgNorm L τ σ θ u.toLp :=
  rfl

/-- Inner product formula in `PDHGVec`: `⟪u, v⟫ = pdhgInner L τ σ θ u.toLp v.toLp`. -/
theorem inner_pdhgVec_eq (L : H →L[ℝ] G) (τ σ θ : ℝ) [Fact (StrictParamCond L τ σ θ)]
    (u v : PDHGVec L τ σ θ) :
    ⟪u, v⟫_ℝ = pdhgInner L τ σ θ u.toLp v.toLp :=
  rfl

/-- Continuous linear equivalence between `PDHGVec L τ σ θ` and `WithLp 2 (H × G)`. -/
def pdhgVecEquiv (L : H →L[ℝ] G) (τ σ θ : ℝ) [Fact (StrictParamCond L τ σ θ)] :
    PDHGVec L τ σ θ ≃L[ℝ] WithLp 2 (H × G) :=
  let h : StrictParamCond L τ σ θ := Fact.out
  let hlow : 0 < pdhgLowerConst L τ σ θ := pdhgLowerConst_pos h
  let hupp : 0 < pdhgUpperConst L τ σ θ := pdhgUpperConst_pos h
  have hbound1 : ∀ u : PDHGVec L τ σ θ,
      ‖u‖ ≤ Real.sqrt (pdhgUpperConst L τ σ θ) * ‖u.toLp‖ := fun u ↦ by
    have hs := (pdhgNormSq_sandwich L h.paramCond u.toLp).2
    rw [norm_pdhgVec_eq, pdhgNorm_def, ← Real.sqrt_sq (norm_nonneg u.toLp),
      ← Real.sqrt_mul hupp.le]
    exact Real.sqrt_le_sqrt hs
  have hbound2 : ∀ z : WithLp 2 (H × G),
      Real.sqrt (pdhgLowerConst L τ σ θ) * ‖z‖ ≤ ‖(⟨z⟩ : PDHGVec L τ σ θ)‖ := fun z ↦ by
    have hs := (pdhgNormSq_sandwich L h.paramCond z).1
    rw [norm_pdhgVec_eq, pdhgNorm_def, ← Real.sqrt_sq (norm_nonneg z),
      ← Real.sqrt_mul hlow.le]
    exact Real.sqrt_le_sqrt hs
  let eLin : PDHGVec L τ σ θ ≃ₗ[ℝ] WithLp 2 (H × G) :=
    { toFun := PDHGVec.toLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨z⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  eLin.toContinuousLinearEquivOfBounds
    (1 / Real.sqrt (pdhgLowerConst L τ σ θ))
    (Real.sqrt (pdhgUpperConst L τ σ θ))
    (fun u ↦ by
      change ‖u.toLp‖ ≤ (1 / Real.sqrt (pdhgLowerConst L τ σ θ)) * ‖u‖
      rw [one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hlow), mul_comm]
      exact hbound2 u.toLp)
    (fun z ↦ hbound1 ⟨z⟩)

/-- Evaluation of `pdhgVecEquiv`. -/
@[simp]
theorem pdhgVecEquiv_apply (L : H →L[ℝ] G) (τ σ θ : ℝ) [Fact (StrictParamCond L τ σ θ)]
    (u : PDHGVec L τ σ θ) :
    pdhgVecEquiv L τ σ θ u = u.toLp :=
  rfl

/-- Inverse evaluation of `pdhgVecEquiv`. -/
@[simp]
theorem pdhgVecEquiv_symm_apply (L : H →L[ℝ] G) (τ σ θ : ℝ) [Fact (StrictParamCond L τ σ θ)]
    (z : WithLp 2 (H × G)) :
    (pdhgVecEquiv L τ σ θ).symm z = ⟨z⟩ :=
  rfl

noncomputable instance (L : H →L[ℝ] G) (τ σ θ : ℝ) [Fact (StrictParamCond L τ σ θ)] :
    CompleteSpace (PDHGVec L τ σ θ) :=
  let e := pdhgVecEquiv L τ σ θ
  let u : PDHGVec L τ σ θ ≃ᵤ WithLp 2 (H × G) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.lipschitzWith.uniformContinuous
      uniformContinuous_invFun := e.symm.lipschitzWith.uniformContinuous }
  u.completeSpace_iff.mpr inferInstance

/-- Weak convergence in `PDHGVec` is equivalent to weak convergence in `WithLp 2 (H × G)`. -/
theorem tendsto_toWeakSpace_pdhgVec_iff (L : H →L[ℝ] G) (τ σ θ : ℝ)
    [Fact (StrictParamCond L τ σ θ)] {u : ℕ → PDHGVec L τ σ θ} {uStar : PDHGVec L τ σ θ} :
    Tendsto (fun k ↦ toWeakSpace ℝ (PDHGVec L τ σ θ) (u k)) atTop
        (𝓝 (toWeakSpace ℝ (PDHGVec L τ σ θ) uStar)) ↔
      Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (u k).toLp) atTop
        (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) uStar.toLp)) := by
  let e := pdhgVecEquiv L τ σ θ
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro h φ
    have h1 := h (φ.comp e.toContinuousLinearMap)
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, e, pdhgVecEquiv_apply] using h1
  · intro h ψ
    have h1 := h (ψ.comp e.symm.toContinuousLinearMap)
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, e, pdhgVecEquiv_symm_apply] using h1

end PDHGVecGeometry

section WeakEquivalences

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Weak convergence in `WithLp 2 (H × G)` is equivalent to weak convergence in `H × G`. -/
theorem tendsto_toWeakSpace_prodLp_iff_prod {z : ℕ → WithLp 2 (H × G)}
    {zStar : WithLp 2 (H × G)} :
    Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (z k)) atTop
        (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) zStar)) ↔
      Tendsto (fun k ↦ toWeakSpace ℝ (H × G) (z k).ofLp) atTop
        (𝓝 (toWeakSpace ℝ (H × G) zStar.ofLp)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H G
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro h φ
    have h1 := h (φ.comp e.toContinuousLinearMap)
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, e, WithLp.prodContinuousLinearEquiv_apply] using h1
  · intro h ψ
    have h1 := h (ψ.comp e.symm.toContinuousLinearMap)
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, e, WithLp.prodContinuousLinearEquiv_symm_apply] using h1

/-- Weak convergence in `H × G` is equivalent to componentwise weak convergence in `H` and `G`. -/
theorem tendsto_toWeakSpace_prod_iff {x : ℕ → H} {y : ℕ → G} {xStar : H} {yStar : G} :
    Tendsto (fun k ↦ toWeakSpace ℝ (H × G) (x k, y k)) atTop
        (𝓝 (toWeakSpace ℝ (H × G) (xStar, yStar))) ↔
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ G (y k)) atTop (𝓝 (toWeakSpace ℝ G yStar)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro h
    refine ⟨fun φ ↦ ?_, fun ψ ↦ ?_⟩
    · simpa using h (φ.comp (ContinuousLinearMap.fst ℝ H G))
    · simpa using h (ψ.comp (ContinuousLinearMap.snd ℝ H G))
  · rintro ⟨hx, hy⟩ Φ
    have hsplit : ∀ (a : H) (b : G),
        Φ (a, b) = (Φ.comp (ContinuousLinearMap.inl ℝ H G)) a +
          (Φ.comp (ContinuousLinearMap.inr ℝ H G)) b := fun a b ↦ by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add,
        Prod.mk_add_mk, add_zero, zero_add]
    simpa only [hsplit] using (hx (Φ.comp (ContinuousLinearMap.inl ℝ H G))).add
      (hy (Φ.comp (ContinuousLinearMap.inr ℝ H G)))

end WeakEquivalences

end Papers.arxiv_2604_06423

end

end
