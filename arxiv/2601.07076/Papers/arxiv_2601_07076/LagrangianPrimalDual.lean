module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, "Primal-Dual
   algorithms for Abstract convex functions with respect to quadratic functions",
   arXiv:2601.07076, https://arxiv.org/abs/2601.07076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2601_07076.ProximalOperator

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Quadratic Abstract Primal-Dual Algorithms for Convex-Dual Saddle Problems

Lagrangian saddle points, KKT equivalences, literal and operator-form
`\Phi_{lsc}^\mathbb{R}`-Chambolle-Pock algorithms, convergence analysis (Theorem 3.3), literal
counterexample, and moving witness for Bednarczuk–Tran (`arXiv:2601.07076v1`, Section 3,
lines 422–752; ergodic rates are formalized in `Papers.arxiv_2601_07076.ErgodicRate`).

## Main declarations

* `Papers.arxiv_2601_07076.lagrangian`, `Papers.arxiv_2601_07076.IsLagrangianSaddle`,
  `Papers.arxiv_2601_07076.isLagrangianSaddle_iff_mem_subdifferential`,
  `Papers.arxiv_2601_07076.IsLagrangianSaddle.isMinOn_composite`: Lagrangian, KKT equivalence,
  global optimality.
* `Papers.arxiv_2601_07076.IsAlg1Seq`, `Papers.arxiv_2601_07076.IsAlg1OpSeq`,
  `Papers.arxiv_2601_07076.IsAlg1OpSeq.toIsAlg1Seq`,
  `Papers.arxiv_2601_07076.IsAlg1OpSeq.isProper_primal`,
  `Papers.arxiv_2601_07076.isAlg1Seq_dual_mem_subdifferential`: literal and coupled Algorithm 1
  predicates and basic properties.
* `Papers.arxiv_2601_07076.alg1Op_step_lagrangian_le`,
  `Papers.arxiv_2601_07076.alg1Op_lagrangian_sum_with_dissipation_le`,
  `Papers.arxiv_2601_07076.alg1Op_lagrangian_sum_le`,
  `Papers.arxiv_2601_07076.alg1Op_lagrangian_sum_toReal_le`,
  `Papers.arxiv_2601_07076.alg1Op_bounded`,
  `Papers.arxiv_2601_07076.alg1Op_tendsto_saddle`,
  `Papers.arxiv_2601_07076.alg1Op_tendsto_saddle_of_tendsto`: per-step, finite-sum, boundedness,
  and finite-dimensional convergence results.
* `Papers.arxiv_2601_07076.exists_alg1Seq_not_lagrangian_sum_ge_and_not_tendsto_saddle`,
  `Papers.arxiv_2601_07076.exists_alg1OpSeq_nontrivial_witness`: literal counterexample and moving
  witness.

## Source correspondence

`main_v2.tex` (422–752): `\label{prob: Lagrange g convex}` /
`\label{eq: saddle point def}` (`lagrangian`, `IsLagrangianSaddle`),
`\label{eq: kkt condition lsc convex}` (`isLagrangianSaddle_iff_mem_subdifferential`),
`\label{prob:CP}` (`isMinOn_composite`), `\label{alg: lsc Chambolle-Pock}` (`IsAlg1Seq`),
`\label{eq: alg1 primal update subdiff form}` (`IsAlg1OpSeq`, `toIsAlg1Seq`,
`isAlg1Seq_dual_mem_subdifferential`), `\label{thm: pd lsc prox convergence}` (Theorem 3.3).

## Formalization Notes

1. **Uncoupled `argmin` vs. coupled update** (555–608): Literal `argmin` omits coupling
   `\phi_n - \phi_{n+1} \in \partial_{lsc}^\mathbb{R}(f + L^* y_{n+1})(x_{n+1})`, failing Theorem
   3.3(i), (iii) on `f(x)=x^4-6x^3+8x^2`, `g(y)=y^2`, `L=0`, `\sigma=\tau=1/20`.
2. **Initial index `n = 0`** (616–636): `Nat.casesOn n (x 0) x` gives `\bar{x}_0 = x_0` and
   dissipation coefficients `(1 - \sqrt{\sigma\tau}‖L‖)/(2\sigma) + a_n` (`0 \le n \le N`).
3. **Uniform gap & boundedness of `(a_n)`** (588, 598–599, 697–713): `\sqrt{\sigma\tau}‖L‖ + c \le
   1 + 2\sigma a_n` (`c > 0`) bounds `(x_n)`; boundedness + `a_n - a_{n+1} \to 0` gives limit KKT.
4. **Lsc & properness**: `IsAlg1OpSeq` implies proper `f`; Theorem 3.3(iii) uses
   `LowerSemicontinuous f`, and `TauCeti.IsProper g` + saddle implies proper `g^*`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2601_07076

/-! ### Lagrangian saddle points and optimality equivalences -/

section SaddlePoint

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The Lagrangian `L(x, y) = f x + ⟪L x, y⟫_ℝ - g*(y)` for `f : X → EReal`, `g : Y → EReal`,
and `L : X →L[ℝ] Y`. -/
def lagrangian (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (x : X) (y : Y) : EReal :=
  f x + ((⟪L x, y⟫_ℝ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ Y) g y

theorem lagrangian_def (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) : lagrangian f g L =
    fun x y ↦ f x + ((⟪L x, y⟫_ℝ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ Y) g y := rfl

@[simp, grind =]
theorem lagrangian_apply (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (x : X) (y : Y) :
    lagrangian f g L x y =
      f x + ((⟪L x, y⟫_ℝ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ Y) g y := rfl

/-- Saddle-point predicate for `lagrangian f g L`: `f xHat ≠ ⊤`, `g*(yHat) ≠ ⊤`, and
`lagrangian f g L xHat y ≤ lagrangian f g L xHat yHat ≤ lagrangian f g L x yHat`. -/
def IsLagrangianSaddle (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y)
    (xHat : X) (yHat : Y) : Prop :=
  f xHat ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ Y) g yHat ≠ ⊤ ∧
    ∀ x y, lagrangian f g L xHat y ≤ lagrangian f g L xHat yHat ∧
      lagrangian f g L xHat yHat ≤ lagrangian f g L x yHat

theorem isLagrangianSaddle_def (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (xHat : X)
    (yHat : Y) : IsLagrangianSaddle f g L xHat yHat ↔ f xHat ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ Y) g yHat ≠ ⊤ ∧ ∀ x y,
        lagrangian f g L xHat y ≤ lagrangian f g L xHat yHat ∧
          lagrangian f g L xHat yHat ≤ lagrangian f g L x yHat := Iff.rfl

@[simp, grind =]
theorem isLagrangianSaddle_iff {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y}
    {xHat : X} {yHat : Y} : IsLagrangianSaddle f g L xHat yHat ↔ f xHat ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ Y) g yHat ≠ ⊤ ∧ ∀ x y,
        lagrangian f g L xHat y ≤ lagrangian f g L xHat yHat ∧
          lagrangian f g L xHat yHat ≤ lagrangian f g L x yHat := Iff.rfl

private lemma isProper_fenchelConjugate_of_ne_top {g : Y → EReal} (hg : TauCeti.IsProper g)
    {y₀ : Y} (hy₀ : TauCeti.fenchelConjugate (innerₗ Y) g y₀ ≠ ⊤) :
    TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g) :=
  TauCeti.isProper_iff.2
    ⟨fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hg.exists_ne_top.choose_spec y, y₀, hy₀⟩

private lemma lagrangian_eq_coe {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y}
    (hbot_f : ∀ z, f z ≠ ⊥) (hbot_gStar : ∀ w, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥)
    {u : X} {v : Y} (hu : f u ≠ ⊤) (hv : TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤) :
    lagrangian f g L u v = (((f u).toReal + ⟪L u, v⟫_ℝ -
      (TauCeti.fenchelConjugate (innerₗ Y) g v).toReal : ℝ) : EReal) := by
  simp only [lagrangian_apply]
  conv_lhs => rw [← EReal.coe_toReal hu (hbot_f u), ← EReal.coe_toReal hv (hbot_gStar v)]
  rw [← EReal.coe_add, ← EReal.coe_sub]

private lemma isLagrangianSaddle_dual_subdiff_iff {f : X → EReal} {g : Y → EReal}
    {L : X →L[ℝ] Y} (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    {xHat : X} (hxHat : f xHat ≠ ⊤) {yHat : Y} :
    (TauCeti.fenchelConjugate (innerₗ Y) g yHat ≠ ⊤ ∧
        ∀ y : Y, lagrangian f g L xHat y ≤ lagrangian f g L xHat yHat) ↔
      L xHat ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) yHat := by
  have hg_bot : ∀ y : Y, TauCeti.fenchelConjugate (innerₗ Y) g y ≠ ⊥ :=
    fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hg.exists_ne_top.choose_spec y
  constructor
  · rintro ⟨hyHat_top, hy_le⟩
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ Y) hg_bot
      hyHat_top).2 fun y hy_top ↦ ?_
    have hle := hy_le y; rw [lagrangian_eq_coe hf.ne_bot hg_bot hxHat hy_top, lagrangian_eq_coe
      hf.ne_bot hg_bot hxHat hyHat_top, EReal.coe_le_coe_iff] at hle
    rw [innerₗ_apply_apply, real_inner_comm (L xHat) (y - yHat), inner_sub_right]; linarith
  · intro hsub; have hyHat_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hsub
    refine ⟨hyHat_top, fun y ↦ ?_⟩
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hy_top | hy_top
    · simp only [lagrangian_apply]; rw [hy_top, EReal.sub_top]; exact bot_le
    · have hto := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hsub hy_top
      rw [innerₗ_apply_apply, real_inner_comm (L xHat) (y - yHat), inner_sub_right] at hto
      rw [lagrangian_eq_coe hf.ne_bot hg_bot hxHat hy_top, lagrangian_eq_coe hf.ne_bot hg_bot
        hxHat hyHat_top, EReal.coe_le_coe_iff]; linarith

/-- KKT subdifferential characterization of Lagrangian saddle points for proper `f` and `g` on
Hilbert spaces `X` and `Y`. -/
theorem isLagrangianSaddle_iff_mem_subdifferential [CompleteSpace X] [CompleteSpace Y]
    {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} (hf : TauCeti.IsProper f)
    (hg : TauCeti.IsProper g) {xHat : X} {yHat : Y} :
    IsLagrangianSaddle f g L xHat yHat ↔
      L xHat ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) yHat ∧
        WithLp.toLp 2 (0, -(ContinuousLinearMap.adjoint L yHat)) ∈ quadSubdifferential f xHat := by
  have hg_bot : ∀ y : Y, TauCeti.fenchelConjugate (innerₗ Y) g y ≠ ⊥ :=
    fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hg.exists_ne_top.choose_spec y
  constructor
  · intro hsad
    refine ⟨(isLagrangianSaddle_dual_subdiff_iff hf hg hsad.1).1
      ⟨hsad.2.1, fun y ↦ (hsad.2.2 xHat y).1⟩,
      (mem_quadSubdifferential_iff_forall_toReal_add_le hf.ne_bot hsad.1).2 fun x hx_top ↦ ?_⟩
    have hle := (hsad.2.2 x yHat).2
    rw [lagrangian_eq_coe hf.ne_bot hg_bot hsad.1 hsad.2.1, lagrangian_eq_coe hf.ne_bot hg_bot
      hx_top hsad.2.1, EReal.coe_le_coe_iff, real_inner_comm yHat (L x),
      real_inner_comm yHat (L xHat)] at hle
    simp only [quadEval_toLp_zero, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]; linarith
  · rintro ⟨hdual, hprimal⟩
    have ⟨hyHat_top, hleft⟩ := (isLagrangianSaddle_dual_subdiff_iff hf hg hprimal.2.1).2 hdual
    refine ⟨hprimal.2.1, hyHat_top, fun x y ↦ ⟨hleft y, ?_⟩⟩
    rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
    · simp only [lagrangian_apply]; rw [hx_top, EReal.top_add_coe, EReal.top_sub hyHat_top]
      exact le_top
    · have hto := (mem_quadSubdifferential_iff_forall_toReal_add_le hf.ne_bot hprimal.2.1).1
        hprimal x hx_top
      simp only [quadEval_toLp_zero, inner_neg_left, ContinuousLinearMap.adjoint_inner_left] at hto
      rw [lagrangian_eq_coe hf.ne_bot hg_bot hprimal.2.1 hyHat_top, lagrangian_eq_coe hf.ne_bot
        hg_bot hx_top hyHat_top, EReal.coe_le_coe_iff, real_inner_comm yHat (L xHat),
        real_inner_comm yHat (L x)]; linarith

/-- Any Lagrangian saddle point `(xHat, yHat)` globally minimizes the composite objective
`x ↦ f x + g (L x)` when `f` and `g` are proper and `g` is lower semicontinuous with convex real
epigraph on a Hilbert space `Y`. -/
theorem IsLagrangianSaddle.isMinOn_composite [CompleteSpace Y] {f : X → EReal} {g : Y → EReal}
    {L : X →L[ℝ] Y} (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xHat : X} {yHat : Y} (hsad : IsLagrangianSaddle f g L xHat yHat) :
    IsMinOn (fun x ↦ f x + g (L x)) Set.univ xHat := by
  have hg_bot : ∀ w, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ :=
    fun w ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hg.exists_ne_top.choose_spec w
  have hg_sub : yHat ∈ TauCeti.subdifferential (innerₗ Y) g (L xHat) := by
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ Y) (y := yHat) (by
      rw [flip_innerₗ]; exact congrFun
        (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hg_lsc hg.ne_bot)
        (L xHat))
    rw [flip_innerₗ] at hrec; exact hrec.1 ((isLagrangianSaddle_dual_subdiff_iff hf hg hsad.1).1
      ⟨hsad.2.1, fun y ↦ (hsad.2.2 xHat y).1⟩)
  refine isMinOn_univ_iff.2 fun x ↦ ?_
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg.ne_bot (L x))]; exact le_top
  rcases eq_or_ne (g (L x)) ⊤ with hgx | hgx
  · rw [hgx, EReal.add_top_of_ne_bot (hf.ne_bot x)]; exact le_top
  have hlag := (hsad.2.2 x yHat).2
  rw [lagrangian_eq_coe hf.ne_bot hg_bot hsad.1 hsad.2.1,
    lagrangian_eq_coe hf.ne_bot hg_bot hfx hsad.2.1, EReal.coe_le_coe_iff] at hlag
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hg_sub hgx
  rw [innerₗ_apply_apply, inner_sub_left] at hsub
  conv_lhs => rw [← EReal.coe_toReal hsad.1 (hf.ne_bot xHat),
    ← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hg_sub) (hg.ne_bot _)]
  conv_rhs => rw [← EReal.coe_toReal hfx (hf.ne_bot x), ← EReal.coe_toReal hgx (hg.ne_bot (L x))]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

end SaddlePoint

/-! ### Algorithm 1 predicates: literal `argmin` and coupled operator form -/

section Alg1Defs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Uncoupled literal primal-dual sequence predicate: extrapolated primal iterates `xBar`, dual
proximal `argmin` update on `g*`, admissibility `-1 ≤ 2 * σ * a n`, and uncoupled primal `argmin`
update with quadratic penalty `((2 * σ)⁻¹ + a n) * ‖z - x n‖ ^ 2`. -/
def IsAlg1Seq (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (τ σ : ℝ)
    (x : ℕ → X) (y : ℕ → Y) (xBar : ℕ → X) (a : ℕ → ℝ) : Prop :=
  xBar 0 = x 0 ∧ (∀ n : ℕ, xBar (n + 1) = (2 : ℝ) • x (n + 1) - x n) ∧
    (∀ n : ℕ, IsMinOn (fun z : Y ↦ TauCeti.fenchelConjugate (innerₗ Y) g z +
      ((((2 * τ)⁻¹ * ‖z - y n - τ • L (xBar n)‖ ^ 2 : ℝ) : EReal))) Set.univ (y (n + 1))) ∧
    (∀ n : ℕ, -1 ≤ 2 * σ * a n) ∧ (∀ n : ℕ, IsMinOn (fun z : X ↦ f z +
      (⟪ContinuousLinearMap.adjoint L (y (n + 1)), z⟫_ℝ : EReal) +
      ((((2 * σ)⁻¹ + a n) * ‖z - x n‖ ^ 2 : ℝ) : EReal)) Set.univ (x (n + 1)))

theorem isAlg1Seq_def (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (τ σ : ℝ)
    (x : ℕ → X) (y : ℕ → Y) (xBar : ℕ → X) (a : ℕ → ℝ) :
    IsAlg1Seq f g L τ σ x y xBar a ↔ xBar 0 = x 0 ∧
      (∀ n, xBar (n + 1) = (2 : ℝ) • x (n + 1) - x n) ∧
      (∀ n, IsMinOn (fun z ↦ TauCeti.fenchelConjugate (innerₗ Y) g z +
        ((((2 * τ)⁻¹ * ‖z - y n - τ • L (xBar n)‖ ^ 2 : ℝ) : EReal))) Set.univ (y (n + 1))) ∧
      (∀ n, -1 ≤ 2 * σ * a n) ∧ (∀ n, IsMinOn (fun z ↦ f z + (⟪ContinuousLinearMap.adjoint L
        (y (n + 1)), z⟫_ℝ : EReal) + ((((2 * σ)⁻¹ + a n) * ‖z - x n‖ ^ 2 : ℝ) : EReal))
        Set.univ (x (n + 1))) := Iff.rfl

@[simp, grind =]
theorem isAlg1Seq_iff {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ}
    {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ} :
    IsAlg1Seq f g L τ σ x y xBar a ↔ xBar 0 = x 0 ∧
      (∀ n, xBar (n + 1) = (2 : ℝ) • x (n + 1) - x n) ∧
      (∀ n, IsMinOn (fun z ↦ TauCeti.fenchelConjugate (innerₗ Y) g z +
        ((((2 * τ)⁻¹ * ‖z - y n - τ • L (xBar n)‖ ^ 2 : ℝ) : EReal))) Set.univ (y (n + 1))) ∧
      (∀ n, -1 ≤ 2 * σ * a n) ∧ (∀ n, IsMinOn (fun z ↦ f z + (⟪ContinuousLinearMap.adjoint L
        (y (n + 1)), z⟫_ℝ : EReal) + ((((2 * σ)⁻¹ + a n) * ‖z - x n‖ ^ 2 : ℝ) : EReal))
        Set.univ (x (n + 1))) := Iff.rfl

/-- Coupled operator-form primal-dual sequence predicate: replaces the uncoupled primal `argmin`
with `φ_n - φ_{n+1} ∈ quadSubdifferential (f + ⟪L† y_{n+1}, ·⟫) (x_{n+1})` for
`φ_n = (a_n, (σ⁻¹ + 2 * a_n) • x_n) ∈ J_σ(x_n)`. -/
def IsAlg1OpSeq (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (τ σ : ℝ)
    (x : ℕ → X) (y : ℕ → Y) (xBar : ℕ → X) (a : ℕ → ℝ) : Prop :=
  xBar 0 = x 0 ∧ (∀ n : ℕ, xBar (n + 1) = (2 : ℝ) • x (n + 1) - x n) ∧
    (∀ n : ℕ, IsMinOn (fun z : Y ↦ TauCeti.fenchelConjugate (innerₗ Y) g z +
      ((((2 * τ)⁻¹ * ‖z - y n - τ • L (xBar n)‖ ^ 2 : ℝ) : EReal))) Set.univ (y (n + 1))) ∧
    (∀ n : ℕ, -1 ≤ 2 * σ * a n) ∧ (∀ n : ℕ, WithLp.toLp 2 (a n, (σ⁻¹ + 2 * a n) • x n) -
      WithLp.toLp 2 (a (n + 1), (σ⁻¹ + 2 * a (n + 1)) • x (n + 1)) ∈ quadSubdifferential
        (fun z : X ↦ f z + (⟪ContinuousLinearMap.adjoint L (y (n + 1)), z⟫_ℝ : EReal))
        (x (n + 1)))

theorem isAlg1OpSeq_def (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (τ σ : ℝ)
    (x : ℕ → X) (y : ℕ → Y) (xBar : ℕ → X) (a : ℕ → ℝ) :
    IsAlg1OpSeq f g L τ σ x y xBar a ↔ xBar 0 = x 0 ∧
      (∀ n, xBar (n + 1) = (2 : ℝ) • x (n + 1) - x n) ∧
      (∀ n, IsMinOn (fun z ↦ TauCeti.fenchelConjugate (innerₗ Y) g z +
        ((((2 * τ)⁻¹ * ‖z - y n - τ • L (xBar n)‖ ^ 2 : ℝ) : EReal))) Set.univ (y (n + 1))) ∧
      (∀ n, -1 ≤ 2 * σ * a n) ∧ (∀ n, WithLp.toLp 2 (a n, (σ⁻¹ + 2 * a n) • x n) -
        WithLp.toLp 2 (a (n + 1), (σ⁻¹ + 2 * a (n + 1)) • x (n + 1)) ∈ quadSubdifferential
          (fun z ↦ f z + (⟪ContinuousLinearMap.adjoint L (y (n + 1)), z⟫_ℝ : EReal))
          (x (n + 1))) := Iff.rfl

@[simp, grind =]
theorem isAlg1OpSeq_iff {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ}
    {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ} :
    IsAlg1OpSeq f g L τ σ x y xBar a ↔ xBar 0 = x 0 ∧
      (∀ n, xBar (n + 1) = (2 : ℝ) • x (n + 1) - x n) ∧
      (∀ n, IsMinOn (fun z ↦ TauCeti.fenchelConjugate (innerₗ Y) g z +
        ((((2 * τ)⁻¹ * ‖z - y n - τ • L (xBar n)‖ ^ 2 : ℝ) : EReal))) Set.univ (y (n + 1))) ∧
      (∀ n, -1 ≤ 2 * σ * a n) ∧ (∀ n, WithLp.toLp 2 (a n, (σ⁻¹ + 2 * a n) • x n) -
        WithLp.toLp 2 (a (n + 1), (σ⁻¹ + 2 * a (n + 1)) • x (n + 1)) ∈ quadSubdifferential
          (fun z ↦ f z + (⟪ContinuousLinearMap.adjoint L (y (n + 1)), z⟫_ℝ : EReal))
          (x (n + 1))) := Iff.rfl

private lemma inv_two_mul_add_nonneg {σ c : ℝ} (hσ : 0 < σ) (hc : -1 ≤ 2 * σ * c) :
    0 ≤ (2 * σ)⁻¹ + c := by
  rw [show (2 * σ)⁻¹ + c = (1 + 2 * σ * c) / (2 * σ) by field_simp [hσ.ne']]
  exact div_nonneg (by linarith) (by positivity)

/-- Any sequence satisfying the coupled operator-form update `IsAlg1OpSeq` with `0 < σ` also
satisfies the literal `argmin` update `IsAlg1Seq`. -/
theorem IsAlg1OpSeq.toIsAlg1Seq {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ}
    {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ}
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) (hσ : 0 < σ) :
    IsAlg1Seq f g L τ σ x y xBar a := by
  refine ⟨halg.1, halg.2.1, halg.2.2.1, halg.2.2.2.1, fun n ↦ isMinOn_univ_iff.2 fun z ↦ ?_⟩
  let φ : ℕ → WithLp 2 (ℝ × X) := fun k ↦ WithLp.toLp 2 (a k, (σ⁻¹ + 2 * a k) • x k)
  have hsub := (mem_quadSubdifferential_iff.1 (halg.2.2.2.2 n)).2.2 z
  have hle : ((2 * σ)⁻¹ + a n) * (‖x (n + 1) - x n‖ ^ 2 - ‖z - x n‖ ^ 2) ≤
      quadEval (φ n - φ (n + 1)) z - quadEval (φ n - φ (n + 1)) (x (n + 1)) := by
    rw [quadEval_duality_sub_eq (γ := σ) (x₀ := x n) (x := x (n + 1)) (z := z) rfl rfl]
    linarith [mul_nonneg (inv_two_mul_add_nonneg hσ (halg.2.2.2.1 (n + 1)))
      (sq_nonneg ‖z - x (n + 1)‖)]
  have h2 := add_le_add_left ((add_le_add_right (EReal.coe_le_coe_iff.2 hle)
    (f (x (n + 1)) + (⟪ContinuousLinearMap.adjoint L (y (n + 1)), x (n + 1)⟫_ℝ : EReal))).trans
    hsub) ((((2 * σ)⁻¹ + a n) * ‖z - x n‖ ^ 2 : ℝ) : EReal)
  rw [add_assoc, ← EReal.coe_add] at h2
  simpa only [show ((2 * σ)⁻¹ + a n) * (‖x (n + 1) - x n‖ ^ 2 - ‖z - x n‖ ^ 2) +
      ((2 * σ)⁻¹ + a n) * ‖z - x n‖ ^ 2 = ((2 * σ)⁻¹ + a n) * ‖x (n + 1) - x n‖ ^ 2 by ring]
    using h2

/-- Any coupled operator-form primal-dual sequence forces `f` to be proper. -/
theorem IsAlg1OpSeq.isProper_primal {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ}
    {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ}
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) : TauCeti.IsProper f := by
  have hsub := mem_quadSubdifferential_iff.1 (halg.2.2.2.2 0)
  refine TauCeti.isProper_iff.2 ⟨fun z hbot ↦ ?_, x 1, fun htop ↦ hsub.2.1 (by simp [htop])⟩
  have hle := hsub.2.2 z; rw [hbot, EReal.bot_add, le_bot_iff, EReal.add_eq_bot_iff] at hle
  exact hle.elim hsub.1 (EReal.coe_ne_bot _)

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma dual_isMinOn_mem_subdifferential {g : Y → EReal} {L : X →L[ℝ] Y} {τ : ℝ}
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g)) (hτ : 0 < τ)
    {y₀ y₁ : Y} {xBar₀ : X}
    (hmin : IsMinOn (fun z : Y ↦ TauCeti.fenchelConjugate (innerₗ Y) g z +
        ((((2 * τ)⁻¹ * ‖z - y₀ - τ • L xBar₀‖ ^ 2 : ℝ) : EReal))) Set.univ y₁) :
    τ⁻¹ • (y₀ - y₁) + L xBar₀ ∈
      TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) y₁ := by
  let τnn : ℝ≥0 := ⟨τ, hτ.le⟩
  let w : Y := y₀ + τ • L xBar₀
  have hres : y₁ ∈ TauCeti.moreauYosidaResolvent (TauCeti.fenchelConjugate (innerₗ Y) g) τnn w := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
    have hnorm (u : Y) : ((edist w u ^ 2 / (2 * (τnn : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
        ((((2 * τ)⁻¹ * ‖u - y₀ - τ • L xBar₀‖ ^ 2 : ℝ) : EReal)) := by
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (hτ : 0 < τnn), dist_eq_norm, norm_sub_rev]
      congr 1; simp only [w, sub_add_eq_sub_sub, div_eq_inv_mul]; rfl
    rw [hnorm y₁, hnorm z]; exact isMinOn_univ_iff.1 hmin z
  have hsub := (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hgStar
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) g) hτ).1 hres
  rwa [show (τnn : ℝ)⁻¹ • (w - y₁) = τ⁻¹ • (y₀ - y₁) + L xBar₀ by
    simp only [w]; rw [show (τnn : ℝ) = τ from rfl,
      show y₀ + τ • L xBar₀ - y₁ = (y₀ - y₁) + τ • L xBar₀ by abel, smul_add,
      inv_smul_smul₀ hτ.ne']] at hsub

/-- Dual subdifferential inclusion for any sequence satisfying `IsAlg1Seq` when `g*` is proper and
`0 < τ`. -/
theorem isAlg1Seq_dual_mem_subdifferential {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y}
    {τ σ : ℝ} {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ}
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g))
    (hτ : 0 < τ) (halg : IsAlg1Seq f g L τ σ x y xBar a) (n : ℕ) :
    τ⁻¹ • (y n - y (n + 1)) + L (xBar n) ∈
      TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) (y (n + 1)) :=
  dual_isMinOn_mem_subdifferential hgStar hτ (halg.2.2.1 n)

end Alg1Defs

/-! ### Convergence analysis for the coupled primal-dual algorithm -/

section Convergence

private lemma young_adjoint_inner_bound {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L : X →L[ℝ] Y) {σ τ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (u : X) (v : Y) :
    -(Real.sqrt (σ * τ) * ‖L‖ / (2 * τ) * ‖v‖ ^ 2 +
        Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) * ‖u‖ ^ 2) ≤ ⟪L u, v⟫_ℝ := by
  have h1 := (abs_real_inner_le_norm (L u) v).trans
    (mul_le_mul_of_nonneg_right (L.le_opNorm u) (norm_nonneg v))
  have hid : Real.sqrt (σ * τ) * ‖L‖ / 2 * (‖v‖ / Real.sqrt τ - ‖u‖ / Real.sqrt σ) ^ 2 =
      Real.sqrt (σ * τ) * ‖L‖ / (2 * τ) * ‖v‖ ^ 2 +
        Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) * ‖u‖ ^ 2 - ‖L‖ * ‖u‖ * ‖v‖ := by
    rw [Real.sqrt_mul hσ.le τ, sub_sq, div_pow, div_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hσ.le]
    field_simp [hτ.ne', hσ.ne']; ring
  linarith [(abs_le.1 h1).1, show 0 ≤ Real.sqrt (σ * τ) * ‖L‖ / 2 *
    (‖v‖ / Real.sqrt τ - ‖u‖ / Real.sqrt σ) ^ 2 by positivity]

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∑ i ∈ s, (u i : EReal)) = ((∑ i ∈ s, u i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma lagrangian_sub_lagrangian_eq_toReal {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y}
    (hbot_f : ∀ z, f z ≠ ⊥) (hbot_gStar : ∀ w, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥)
    {u w : X} {v z : Y} (hu : f u ≠ ⊤) (hw : f w ≠ ⊤)
    (hv : TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤)
    (hz : TauCeti.fenchelConjugate (innerₗ Y) g z ≠ ⊤) :
    lagrangian f g L u z - lagrangian f g L w v =
      (((lagrangian f g L u z).toReal - (lagrangian f g L w v).toReal : ℝ) : EReal) := by
  rw [lagrangian_eq_coe (L := L) hbot_f hbot_gStar hu hz,
    lagrangian_eq_coe (L := L) hbot_f hbot_gStar hw hv, EReal.toReal_coe, EReal.toReal_coe,
    ← EReal.coe_sub]

private lemma lagrangian_sub_lagrangian_eq_top {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y}
    (hbot_f : ∀ z, f z ≠ ⊥) (hbot_gStar : ∀ w, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥)
    {u w : X} {v z : Y} (hw : f w ≠ ⊤) (hz : TauCeti.fenchelConjugate (innerₗ Y) g z ≠ ⊤)
    (hinf : f u = ⊤ ∨ TauCeti.fenchelConjugate (innerₗ Y) g v = ⊤) :
    lagrangian f g L u z - lagrangian f g L w v = ⊤ := by
  simp only [lagrangian_apply]
  have hz_c : TauCeti.fenchelConjugate (innerₗ Y) g z =
      ((TauCeti.fenchelConjugate (innerₗ Y) g z).toReal : EReal) :=
    (EReal.coe_toReal hz (hbot_gStar z)).symm
  have hw_c : f w = ((f w).toReal : EReal) := (EReal.coe_toReal hw (hbot_f w)).symm
  rcases hinf with hu | hv
  · rw [hu, EReal.top_add_coe, hz_c, EReal.top_sub_coe]
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g v) ⊤ with hv' | hv'
    · rw [hv', EReal.sub_top, EReal.top_sub_bot]
    · conv_lhs => rhs; rhs; rw [← EReal.coe_toReal hv' (hbot_gStar v)]
      rw [hw_c, ← EReal.coe_add, ← EReal.coe_sub, EReal.top_sub_coe]
  · rw [hw_c, hv, ← EReal.coe_add, EReal.sub_top]
    rcases eq_or_ne (f u) ⊤ with hu' | hu'
    · rw [hu', EReal.top_add_coe, hz_c, EReal.top_sub_coe, EReal.top_sub_bot]
    · conv_lhs => lhs; lhs; rw [← EReal.coe_toReal hu' (hbot_f u)]
      rw [hz_c, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_sub_bot]

private lemma sum_Ico_telescoping {m N : ℕ} (hm : m ≤ N) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico m (N + 1), (F (n + 1) - F n) = F (N + 1) - F m := by
  induction N, hm using Nat.le_induction with
  | base => rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
  | succ k hk ih => rw [Finset.sum_Ico_succ_top (Nat.le_succ_of_le hk), ih]; ring

private lemma sum_Ico_succ_split {m N : ℕ} (hm : m ≤ N) (D : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico m (N + 1), D n = D m + ∑ n ∈ Finset.Ico m N, D (n + 1) := by
  induction N, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (Nat.le_succ_of_le hk), ih, Finset.sum_Ico_succ_top hk]; ring

private lemma sqrt_mul_norm_lt_one {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {σ τ : ℝ} {L : X →L[ℝ] Y}
    (hτ : 0 < τ) (hσ : 0 < σ) (hL : τ * σ * ‖L‖ ^ 2 < 1) : Real.sqrt (σ * τ) * ‖L‖ < 1 :=
  lt_of_pow_lt_pow_left₀ 2 zero_le_one
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith)

section StepAndSums

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ}
  {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ}

private lemma alg1Op_primal_succ_ne_top (halg : IsAlg1OpSeq f g L τ σ x y xBar a) (n : ℕ) :
    f (x (n + 1)) ≠ ⊤ := fun htop ↦
  (mem_quadSubdifferential_iff.1 (halg.2.2.2.2 n)).2.1 (by simp [htop])

private lemma alg1Op_dual_succ_ne_top
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g)) (hτ : 0 < τ)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) (n : ℕ) :
    TauCeti.fenchelConjugate (innerₗ Y) g (y (n + 1)) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ Y)
    (dual_isMinOn_mem_subdifferential hgStar hτ (halg.2.2.1 n))

private lemma alg1Op_step_lagrangian_toReal_le
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g)) (hτ : 0 < τ)
    (hσ : 0 < σ) (halg : IsAlg1OpSeq f g L τ σ x y xBar a) {u : X} {v : Y} (hu : f u ≠ ⊤)
    (hv : TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤) (n : ℕ) :
    (2 * τ)⁻¹ * (‖v - y (n + 1)‖ ^ 2 - ‖v - y n‖ ^ 2) +
      (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 +
      ((2 * σ)⁻¹ + a (n + 1)) * ‖u - x (n + 1)‖ ^ 2 - ((2 * σ)⁻¹ + a n) * ‖u - x n‖ ^ 2 +
      (⟪L (x n - x (n + 1)), v - y (n + 1)⟫_ℝ - ⟪L (Nat.casesOn n (x 0) x - x n), v - y n⟫_ℝ) +
      ((2 * σ)⁻¹ + a n) * ‖x n - x (n + 1)‖ ^ 2 -
      Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) * ‖x n - Nat.casesOn n (x 0) x‖ ^ 2 ≤
      (lagrangian f g L u (y (n + 1))).toReal - (lagrangian f g L (x (n + 1)) v).toReal := by
  have hf := halg.isProper_primal
  have hdual_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y)
    (dual_isMinOn_mem_subdifferential hgStar hτ (halg.2.2.1 n)) hv
  have hy1_top := alg1Op_dual_succ_ne_top hgStar hτ halg n
  have hx1_top := alg1Op_primal_succ_ne_top halg n
  have hprimal_ineq := (mem_quadSubdifferential_iff_forall_toReal_add_le (fun z hbot ↦
      (EReal.add_eq_bot_iff.1 hbot).elim (hf.ne_bot z) (EReal.coe_ne_bot _))
    (mem_quadSubdifferential_iff.1 (halg.2.2.2.2 n)).2.1).1 (halg.2.2.2.2 n) u (by
      rw [← EReal.coe_toReal hu (hf.ne_bot u), ← EReal.coe_add]; exact EReal.coe_ne_top _)
  have hadd_toReal {w : X} (hw : f w ≠ ⊤) :
      (f w + (⟪ContinuousLinearMap.adjoint L (y (n + 1)), w⟫_ℝ : EReal)).toReal =
      (f w).toReal + ⟪L w, y (n + 1)⟫_ℝ := by
    conv_lhs => rw [← EReal.coe_toReal hw (hf.ne_bot w)]
    rw [← EReal.coe_add, EReal.toReal_coe, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [hadd_toReal hx1_top, hadd_toReal hu, quadEval_duality_sub_eq (γ := σ) (x₀ := x n)
    (x := x (n + 1)) (z := u) (φ₀ := WithLp.toLp 2 (a n, (σ⁻¹ + 2 * a n) • x n))
    (φ := WithLp.toLp 2 (a (n + 1), (σ⁻¹ + 2 * a (n + 1)) • x (n + 1))) rfl rfl,
    norm_sub_rev (x (n + 1)) (x n)] at hprimal_ineq
  change (f (x (n + 1))).toReal + ⟪L (x (n + 1)), y (n + 1)⟫_ℝ +
      (((2 * σ)⁻¹ + a n) * (‖x n - x (n + 1)‖ ^ 2 - ‖u - x n‖ ^ 2) +
        ((2 * σ)⁻¹ + a (n + 1)) * ‖u - x (n + 1)‖ ^ 2) ≤
    (f u).toReal + ⟪L u, y (n + 1)⟫_ℝ at hprimal_ineq
  rw [innerₗ_apply_apply, inner_add_right, real_inner_smul_right] at hdual_ineq
  have hdual_pol : τ⁻¹ * ⟪v - y (n + 1), y n - y (n + 1)⟫_ℝ =
      (2 * τ)⁻¹ * (‖v - y (n + 1)‖ ^ 2 + ‖y n - y (n + 1)‖ ^ 2 - ‖v - y n‖ ^ 2) := by
    have h := norm_sub_sq_real (v - y (n + 1)) (y n - y (n + 1))
    rw [show v - y (n + 1) - (y n - y (n + 1)) = v - y n by abel] at h
    rw [← (by linarith : 2 * ⟪v - y (n + 1), y n - y (n + 1)⟫_ℝ =
      ‖v - y (n + 1)‖ ^ 2 + ‖y n - y (n + 1)‖ ^ 2 - ‖v - y n‖ ^ 2)]; field_simp [hτ.ne']
  have hL_split : ⟪v - y (n + 1), L (xBar n)⟫_ℝ + ⟪L u, y (n + 1)⟫_ℝ - ⟪L (x (n + 1)), v⟫_ℝ -
      (⟪L u, y (n + 1)⟫_ℝ - ⟪L (x (n + 1)), y (n + 1)⟫_ℝ) =
      ⟪L (x n - x (n + 1)), v - y (n + 1)⟫_ℝ - ⟪L (Nat.casesOn n (x 0) x - x n), v - y n⟫_ℝ +
        ⟪L (x n - Nat.casesOn n (x 0) x), y n - y (n + 1)⟫_ℝ := by
    have hxd : xBar n - x (n + 1) = (x n - x (n + 1)) - (Nat.casesOn n (x 0) x - x n) := by
      cases n with | zero => rw [halg.1]; simp | succ k => rw [halg.2.1 k]; module
    rw [real_inner_comm (L (xBar n)) (v - y (n + 1)), show ⟪L (xBar n), v - y (n + 1)⟫_ℝ +
        ⟪L u, y (n + 1)⟫_ℝ - ⟪L (x (n + 1)), v⟫_ℝ - (⟪L u, y (n + 1)⟫_ℝ -
        ⟪L (x (n + 1)), y (n + 1)⟫_ℝ) = ⟪L (xBar n - x (n + 1)), v - y (n + 1)⟫_ℝ by
          simp only [map_sub, inner_sub_left, inner_sub_right]; ring,
      hxd, map_sub, inner_sub_left, show v - y (n + 1) = (v - y n) + (y n - y (n + 1)) by abel]
    simp only [inner_add_right]
    linarith [show -⟪L (Nat.casesOn n (x 0) x - x n), y n - y (n + 1)⟫_ℝ =
      ⟪L (x n - Nat.casesOn n (x 0) x), y n - y (n + 1)⟫_ℝ by rw [← inner_neg_left, ← map_neg,
        neg_sub]]
  have hyoung := young_adjoint_inner_bound L hτ hσ (x n - Nat.casesOn n (x 0) x) (y n - y (n + 1))
  rw [lagrangian_eq_coe (L := L) hf.ne_bot hgStar.ne_bot hu hy1_top, lagrangian_eq_coe (L := L)
    hf.ne_bot hgStar.ne_bot hx1_top hv, EReal.toReal_coe, EReal.toReal_coe]
  linarith [show (2 * τ)⁻¹ * ‖y n - y (n + 1)‖ ^ 2 -
      Real.sqrt (σ * τ) * ‖L‖ / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 =
      (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 by field_simp [hτ.ne']]

/-- Per-step Lagrangian inequality for `IsAlg1OpSeq` when `g*` is proper and `0 < τ`, `0 < σ`. -/
theorem alg1Op_step_lagrangian_le
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g))
    (hτ : 0 < τ) (hσ : 0 < σ) (halg : IsAlg1OpSeq f g L τ σ x y xBar a) (u : X) (v : Y) (n : ℕ) :
    (((2 * τ)⁻¹ * (‖v - y (n + 1)‖ ^ 2 - ‖v - y n‖ ^ 2) +
        (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 +
        ((2 * σ)⁻¹ + a (n + 1)) * ‖u - x (n + 1)‖ ^ 2 - ((2 * σ)⁻¹ + a n) * ‖u - x n‖ ^ 2 +
        (⟪L (x n - x (n + 1)), v - y (n + 1)⟫_ℝ - ⟪L (Nat.casesOn n (x 0) x - x n), v - y n⟫_ℝ) +
        ((2 * σ)⁻¹ + a n) * ‖x n - x (n + 1)‖ ^ 2 -
        Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) * ‖x n - Nat.casesOn n (x 0) x‖ ^ 2 : ℝ) : EReal) ≤
      lagrangian f g L u (y (n + 1)) - lagrangian f g L (x (n + 1)) v := by
  have hf := halg.isProper_primal
  by_cases hfin : f u ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤
  · rw [lagrangian_sub_lagrangian_eq_toReal (L := L) hf.ne_bot hgStar.ne_bot hfin.1
      (alg1Op_primal_succ_ne_top halg n) hfin.2 (alg1Op_dual_succ_ne_top hgStar hτ halg n),
      EReal.coe_le_coe_iff]
    exact alg1Op_step_lagrangian_toReal_le hgStar hτ hσ halg hfin.1 hfin.2 n
  · rw [not_and_or, not_ne_iff, not_ne_iff] at hfin
    rw [lagrangian_sub_lagrangian_eq_top hf.ne_bot hgStar.ne_bot
      (alg1Op_primal_succ_ne_top halg n) (alg1Op_dual_succ_ne_top hgStar hτ halg n) hfin]
    exact le_top

private lemma alg1Op_Ico_lagrangian_sum_toReal_le
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g))
    (hτ : 0 < τ) (hσ : 0 < σ) (halg : IsAlg1OpSeq f g L τ σ x y xBar a)
    {u : X} {v : Y} (hu : f u ≠ ⊤) (hv : TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤)
    {m N : ℕ} (hm : m ≤ N) :
    (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖v - y (N + 1)‖ ^ 2 - (2 * τ)⁻¹ * ‖v - y m‖ ^ 2 +
      ∑ n ∈ Finset.Ico m (N + 1), (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 +
      ((2 * σ)⁻¹ + a (N + 1)) * ‖u - x (N + 1)‖ ^ 2 - ((2 * σ)⁻¹ + a m) * ‖u - x m‖ ^ 2 +
      ∑ n ∈ Finset.Ico m (N + 1), ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n) *
        ‖x n - x (n + 1)‖ ^ 2 - ⟪L (Nat.casesOn m (x 0) x - x m), v - y m⟫_ℝ -
      Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) * ‖x m - Nat.casesOn m (x 0) x‖ ^ 2 ≤
      ∑ n ∈ Finset.Ico m (N + 1),
        ((lagrangian f g L u (y (n + 1))).toReal - (lagrangian f g L (x (n + 1)) v).toReal) := by
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.Ico m (N + 1)) ↦
    alg1Op_step_lagrangian_toReal_le hgStar hτ hσ halg hu hv n
  let Fy : ℕ → ℝ := fun k ↦ (2 * τ)⁻¹ * ‖v - y k‖ ^ 2
  let Fx : ℕ → ℝ := fun k ↦ ((2 * σ)⁻¹ + a k) * ‖u - x k‖ ^ 2
  let FL : ℕ → ℝ := fun k ↦ ⟪L (Nat.casesOn k (x 0) x - x k), v - y k⟫_ℝ
  let D : ℕ → ℝ := fun k ↦ Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) * ‖x k - Nat.casesOn k (x 0) x‖ ^ 2
  have hP_diff : ∑ n ∈ Finset.Ico m N, ((2 * σ)⁻¹ + a n) * ‖x n - x (n + 1)‖ ^ 2 -
      ∑ n ∈ Finset.Ico m N, D (n + 1) = ∑ n ∈ Finset.Ico m N,
        ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n) * ‖x n - x (n + 1)‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    change ((2 * σ)⁻¹ + a n) * ‖x n - x (n + 1)‖ ^ 2 - Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) *
      ‖x (n + 1) - x n‖ ^ 2 = _; rw [norm_sub_rev (x (n + 1)) (x n)]; field_simp [hσ.ne']; ring
  have hrew : ∑ n ∈ Finset.Ico m (N + 1),
      ((2 * τ)⁻¹ * (‖v - y (n + 1)‖ ^ 2 - ‖v - y n‖ ^ 2) +
        (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 +
        ((2 * σ)⁻¹ + a (n + 1)) * ‖u - x (n + 1)‖ ^ 2 - ((2 * σ)⁻¹ + a n) * ‖u - x n‖ ^ 2 +
        (⟪L (x n - x (n + 1)), v - y (n + 1)⟫_ℝ - ⟪L (Nat.casesOn n (x 0) x - x n), v - y n⟫_ℝ) +
        ((2 * σ)⁻¹ + a n) * ‖x n - x (n + 1)‖ ^ 2 -
        Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) * ‖x n - Nat.casesOn n (x 0) x‖ ^ 2) =
      (Fy (N + 1) - Fy m) + ∑ n ∈ Finset.Ico m (N + 1), (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) *
        ‖y n - y (n + 1)‖ ^ 2 + (Fx (N + 1) - Fx m) + (FL (N + 1) - FL m) +
        (∑ n ∈ Finset.Ico m (N + 1), ((2 * σ)⁻¹ + a n) * ‖x n - x (n + 1)‖ ^ 2 -
          ∑ n ∈ Finset.Ico m (N + 1), D n) := by
    rw [← sum_Ico_telescoping hm Fy, ← sum_Ico_telescoping hm Fx, ← sum_Ico_telescoping hm FL]
    simp only [Fy, Fx, FL, D, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hLnext : ⟪L (Nat.casesOn (n + 1) (x 0) x - x (n + 1)), v - y (n + 1)⟫_ℝ =
        ⟪L (x n - x (n + 1)), v - y (n + 1)⟫_ℝ := rfl
    rw [hLnext]; ring
  have hP_split := Finset.sum_Ico_succ_top (f := fun n ↦
    ((2 * σ)⁻¹ + a n) * ‖x n - x (n + 1)‖ ^ 2) hm
  have hsum_P_split := Finset.sum_Ico_succ_top (f := fun n ↦
    ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n) * ‖x n - x (n + 1)‖ ^ 2) hm
  rw [hrew, sum_Ico_succ_split hm D, hP_split] at hsum
  have hyoung := young_adjoint_inner_bound L hτ hσ (x N - x (N + 1)) (v - y (N + 1))
  change _ ≤ ⟪L (x N - x (N + 1)), v - y (N + 1)⟫_ℝ at hyoung
  have hFL_top : FL (N + 1) = ⟪L (x N - x (N + 1)), v - y (N + 1)⟫_ℝ := rfl
  rw [hFL_top] at hsum
  linarith [show Fy (N + 1) - Real.sqrt (σ * τ) * ‖L‖ / (2 * τ) * ‖v - y (N + 1)‖ ^ 2 =
      (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖v - y (N + 1)‖ ^ 2 by
      simp only [Fy]; field_simp [hτ.ne'],
    show ((2 * σ)⁻¹ + a N) * ‖x N - x (N + 1)‖ ^ 2 - Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) *
      ‖x N - x (N + 1)‖ ^ 2 = ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a N) *
      ‖x N - x (N + 1)‖ ^ 2 by field_simp [hσ.ne']; ring]

private lemma alg1Op_range_lagrangian_sum_toReal_le
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g))
    (hτ : 0 < τ) (hσ : 0 < σ) (halg : IsAlg1OpSeq f g L τ σ x y xBar a)
    {u : X} {v : Y} (hu : f u ≠ ⊤) (hv : TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤) (N : ℕ) :
    (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖v - y (N + 1)‖ ^ 2 - (2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 +
      ∑ n ∈ Finset.range (N + 1), (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 +
      ((2 * σ)⁻¹ + a (N + 1)) * ‖u - x (N + 1)‖ ^ 2 - ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2 +
      ∑ n ∈ Finset.range (N + 1),
        ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n) * ‖x n - x (n + 1)‖ ^ 2 ≤
      ∑ n ∈ Finset.range (N + 1),
        ((lagrangian f g L u (y (n + 1))).toReal - (lagrangian f g L (x (n + 1)) v).toReal) := by
  have hIco := alg1Op_Ico_lagrangian_sum_toReal_le hgStar hτ hσ halg hu hv (Nat.zero_le N)
  rwa [Nat.Ico_zero_eq_range, show ⟪L (Nat.casesOn 0 (x 0) x - x 0), v - y 0⟫_ℝ = 0 by
      change ⟪L (x 0 - x 0), v - y 0⟫_ℝ = 0; simp,
    show Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) * ‖x 0 - Nat.casesOn 0 (x 0) x‖ ^ 2 = 0 by
      change Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) * ‖x 0 - x 0‖ ^ 2 = 0; simp,
    sub_zero, sub_zero] at hIco

private lemma alg1Op_sum_lagrangian_sub_eq_toReal
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g))
    (hτ : 0 < τ) (halg : IsAlg1OpSeq f g L τ σ x y xBar a) {u : X} {v : Y}
    (hu : f u ≠ ⊤) (hv : TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
        (lagrangian f g L u (y (n + 1)) - lagrangian f g L (x (n + 1)) v) =
      ((∑ n ∈ Finset.range (N + 1), ((lagrangian f g L u (y (n + 1))).toReal -
        (lagrangian f g L (x (n + 1)) v).toReal) : ℝ) : EReal) := by
  have hf := halg.isProper_primal; rw [← coe_sum_ereal]
  exact Finset.sum_congr rfl fun n _ ↦ lagrangian_sub_lagrangian_eq_toReal (L := L) hf.ne_bot
    hgStar.ne_bot hu (alg1Op_primal_succ_ne_top halg n) hv
    (alg1Op_dual_succ_ne_top hgStar hτ halg n)

/-- Finite-sum Lagrangian bound retaining the primal and dual dissipation sums. -/
theorem alg1Op_lagrangian_sum_with_dissipation_le
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g))
    (hτ : 0 < τ) (hσ : 0 < σ) (halg : IsAlg1OpSeq f g L τ σ x y xBar a)
    (u : X) (v : Y) (N : ℕ) :
    (((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖v - y (N + 1)‖ ^ 2 -
        (2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 + ∑ n ∈ Finset.range (N + 1),
          (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 +
        ((2 * σ)⁻¹ + a (N + 1)) * ‖u - x (N + 1)‖ ^ 2 - ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2 +
        ∑ n ∈ Finset.range (N + 1),
          ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n) * ‖x n - x (n + 1)‖ ^ 2 : ℝ) : EReal) ≤
      ∑ n ∈ Finset.range (N + 1),
        (lagrangian f g L u (y (n + 1)) - lagrangian f g L (x (n + 1)) v) := by
  have hf := halg.isProper_primal
  by_cases hfin : f u ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤
  · rw [alg1Op_sum_lagrangian_sub_eq_toReal hgStar hτ halg hfin.1 hfin.2 N, EReal.coe_le_coe_iff]
    exact alg1Op_range_lagrangian_sum_toReal_le hgStar hτ hσ halg hfin.1 hfin.2 N
  · rw [not_and_or, not_ne_iff, not_ne_iff] at hfin
    conv_rhs => rw [Finset.sum_congr rfl fun n _ ↦ lagrangian_sub_lagrangian_eq_top hf.ne_bot
      hgStar.ne_bot (alg1Op_primal_succ_ne_top halg n)
      (alg1Op_dual_succ_ne_top hgStar hτ halg n) hfin, Finset.sum_range_succ,
      EReal.add_top_of_ne_bot (by
        have hne : ∀ m : ℕ, ∑ _i ∈ Finset.range m, (⊤ : EReal) ≠ ⊥ := fun m ↦ by
          induction m with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ]; exact EReal.add_ne_bot_iff.2 ⟨ih, by simp⟩
        exact hne N)]
    exact le_top

/-- Finite-sum Lagrangian lower bound (`EReal` form) for arbitrary `(u, v) : X × Y` when `g*` is
proper, `0 < τ`, `0 < σ`, `τ * σ * ‖L‖ ^ 2 < 1`, and `√(σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n`. -/
theorem alg1Op_lagrangian_sum_le
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g))
    (hτ : 0 < τ) (hσ : 0 < σ) (hL : τ * σ * ‖L‖ ^ 2 < 1)
    (ha_step : ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) (u : X) (v : Y) (N : ℕ) :
    (((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖v - y (N + 1)‖ ^ 2 - (2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 +
        ((2 * σ)⁻¹ + a (N + 1)) * ‖u - x (N + 1)‖ ^ 2 -
        ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2 : ℝ) : EReal) ≤
      ∑ n ∈ Finset.range (N + 1),
        (lagrangian f g L u (y (n + 1)) - lagrangian f g L (x (n + 1)) v) := by
  have hdy : 0 ≤ ∑ n ∈ Finset.range (N + 1),
      (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (sub_nonneg.2
      (sqrt_mul_norm_lt_one hτ hσ hL).le) (by positivity)) (sq_nonneg _)
  have hdx : 0 ≤ ∑ n ∈ Finset.range (N + 1),
      ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n) * ‖x n - x (n + 1)‖ ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (by
      rw [show (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n =
          (1 + 2 * σ * a n - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) by field_simp [hσ.ne']; ring]
      exact div_nonneg (sub_nonneg.2 (ha_step n)) (by positivity)) (sq_nonneg _)
  exact le_trans (EReal.coe_le_coe_iff.2 (by linarith))
    (alg1Op_lagrangian_sum_with_dissipation_le hgStar hτ hσ halg u v N)

/-- Finite-sum Lagrangian lower bound (real representative form) at any pair `(u, v)` with
`f u ≠ ⊤` and `g* v ≠ ⊤`, requiring only `TauCeti.IsProper g`. -/
theorem alg1Op_lagrangian_sum_toReal_le
    (hg : TauCeti.IsProper g) (hτ : 0 < τ) (hσ : 0 < σ) (hL : τ * σ * ‖L‖ ^ 2 < 1)
    (ha_step : ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) {u : X} {v : Y}
    (hu : f u ≠ ⊤) (hv : TauCeti.fenchelConjugate (innerₗ Y) g v ≠ ⊤) (N : ℕ) :
    (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖v - y (N + 1)‖ ^ 2 - (2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 +
      ((2 * σ)⁻¹ + a (N + 1)) * ‖u - x (N + 1)‖ ^ 2 - ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2 ≤
      ∑ n ∈ Finset.range (N + 1),
        ((lagrangian f g L u (y (n + 1))).toReal - (lagrangian f g L (x (n + 1)) v).toReal) := by
  have hgStar := isProper_fenchelConjugate_of_ne_top hg hv
  have hE := alg1Op_lagrangian_sum_le hgStar hτ hσ hL ha_step halg u v N
  rwa [alg1Op_sum_lagrangian_sub_eq_toReal hgStar hτ halg hu hv N, EReal.coe_le_coe_iff] at hE

private lemma lagrangian_saddle_gap_toReal_nonpos
    (hg : TauCeti.IsProper g) (hτ : 0 < τ) (halg : IsAlg1OpSeq f g L τ σ x y xBar a)
    {xStar : X} {yStar : Y} (hsad : IsLagrangianSaddle f g L xStar yStar) (n : ℕ) :
    (lagrangian f g L xStar (y (n + 1))).toReal -
      (lagrangian f g L (x (n + 1)) yStar).toReal ≤ 0 := by
  have hf := halg.isProper_primal; have hgStar := isProper_fenchelConjugate_of_ne_top hg hsad.2.1
  have h1 := lagrangian_eq_coe (L := L) hf.ne_bot hgStar.ne_bot hsad.1
    (alg1Op_dual_succ_ne_top hgStar hτ halg n)
  have h2 := lagrangian_eq_coe (L := L) hf.ne_bot hgStar.ne_bot
    (alg1Op_primal_succ_ne_top halg n) hsad.2.1
  have hle : lagrangian f g L xStar (y (n + 1)) ≤ lagrangian f g L (x (n + 1)) yStar :=
    (hsad.2.2 (x (n + 1)) (y (n + 1))).1.trans (hsad.2.2 (x (n + 1)) (y (n + 1))).2
  rw [h1, h2, EReal.coe_le_coe_iff] at hle
  rw [h1, h2, EReal.toReal_coe, EReal.toReal_coe]; linarith

private lemma alg1Op_dissipation_sum_bound
    (hg : TauCeti.IsProper g) {xStar : X} {yStar : Y} (hsad : IsLagrangianSaddle f g L xStar yStar)
    (hτ : 0 < τ) (hσ : 0 < σ) {c : ℝ}
    (hc : ∀ n, Real.sqrt (σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) (N : ℕ) :
    (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖yStar - y (N + 1)‖ ^ 2 +
      c / (2 * σ) * ‖xStar - x (N + 1)‖ ^ 2 + (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) *
        ∑ n ∈ Finset.range (N + 1), ‖y n - y (n + 1)‖ ^ 2 +
      c / (2 * σ) * ∑ n ∈ Finset.range (N + 1), ‖x n - x (n + 1)‖ ^ 2 ≤
      (2 * τ)⁻¹ * ‖yStar - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖xStar - x 0‖ ^ 2 := by
  have hgStar := isProper_fenchelConjugate_of_ne_top hg hsad.2.1
  have hIco := alg1Op_range_lagrangian_sum_toReal_le hgStar hτ hσ halg hsad.1 hsad.2.1 N
  have hgap : ∑ k ∈ Finset.range (N + 1), ((lagrangian f g L xStar (y (k + 1))).toReal -
      (lagrangian f g L (x (k + 1)) yStar).toReal) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ lagrangian_saddle_gap_toReal_nonpos hg hτ halg hsad k
  have hx1_le := mul_le_mul_of_nonneg_right (show c / (2 * σ) ≤ (2 * σ)⁻¹ + a (N + 1) by
    have h0 : 0 ≤ Real.sqrt (σ * τ) * ‖L‖ := by positivity
    rw [show (2 * σ)⁻¹ + a (N + 1) = (1 + 2 * σ * a (N + 1)) / (2 * σ) by field_simp [hσ.ne']]
    exact div_le_div_of_nonneg_right (by linarith [hc (N + 1)]) (by positivity))
    (sq_nonneg ‖xStar - x (N + 1)‖)
  have hx_sum_le : c / (2 * σ) * ∑ n ∈ Finset.range (N + 1), ‖x n - x (n + 1)‖ ^ 2 ≤
      ∑ n ∈ Finset.range (N + 1), ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n) *
        ‖x n - x (n + 1)‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_
      (sq_nonneg _)
    rw [show (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n =
        (1 + 2 * σ * a n - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) by field_simp [hσ.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith [hc n]) (by positivity)
  have hy_sum_eq := Finset.mul_sum (Finset.range (N + 1)) (fun n ↦ ‖y n - y (n + 1)‖ ^ 2)
    ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ))
  linarith

/-- Iterate boundedness under `IsAlg1OpSeq`, existence of a saddle point, `TauCeti.IsProper g`,
`τ * σ * ‖L‖ ^ 2 < 1`, and uniform gap `√(σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a n` (`c > 0`). -/
theorem alg1Op_bounded {xStar : X} {yStar : Y} (hg : TauCeti.IsProper g)
    (hsad : IsLagrangianSaddle f g L xStar yStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hL : τ * σ * ‖L‖ ^ 2 < 1)
    (ha_gap : ∃ c > 0, ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) :
    ∃ R : ℝ, ∀ n : ℕ, ‖x n‖ ≤ R ∧ ‖y n‖ ≤ R := by
  obtain ⟨c, hc_pos, hc⟩ := ha_gap
  have hcy_pos : 0 < (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) :=
    div_pos (sub_pos.2 (sqrt_mul_norm_lt_one hτ hσ hL)) (by positivity)
  have hcx_pos : 0 < c / (2 * σ) := by positivity
  set C₀ : ℝ := (2 * τ)⁻¹ * ‖yStar - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖xStar - x 0‖ ^ 2
  refine ⟨max (max ‖x 0‖ ‖y 0‖) (max (‖xStar‖ + Real.sqrt (C₀ / (c / (2 * σ))))
    (‖yStar‖ + Real.sqrt (C₀ / ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ))))), fun n ↦ ?_⟩
  cases n with
  | zero => exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  | succ N =>
    have hbd := alg1Op_dissipation_sum_bound hg hsad hτ hσ hc halg N
    have hsy : 0 ≤ (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) *
        ∑ k ∈ Finset.range (N + 1), ‖y k - y (k + 1)‖ ^ 2 :=
      mul_nonneg hcy_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsx : 0 ≤ c / (2 * σ) * ∑ k ∈ Finset.range (N + 1), ‖x k - x (k + 1)‖ ^ 2 :=
      mul_nonneg hcx_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hy_sq : ‖yStar - y (N + 1)‖ ^ 2 ≤ C₀ / ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ)) :=
      (le_div_iff₀' hcy_pos).2 (by linarith [mul_nonneg hcx_pos.le (sq_nonneg ‖xStar - x (N + 1)‖)])
    have hx_sq : ‖xStar - x (N + 1)‖ ^ 2 ≤ C₀ / (c / (2 * σ)) :=
      (le_div_iff₀' hcx_pos).2 (by linarith [mul_nonneg hcy_pos.le (sq_nonneg ‖yStar - y (N + 1)‖)])
    have hx_tri : ‖x (N + 1)‖ ≤ ‖xStar‖ + ‖xStar - x (N + 1)‖ := by
      simpa using norm_sub_le xStar (xStar - x (N + 1))
    have hy_tri : ‖y (N + 1)‖ ≤ ‖yStar‖ + ‖yStar - y (N + 1)‖ := by
      simpa using norm_sub_le yStar (yStar - y (N + 1))
    exact ⟨le_trans (by linarith [Real.le_sqrt_of_sq_le hx_sq])
        (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (by linarith [Real.le_sqrt_of_sq_le hy_sq])
        (le_trans (le_max_right _ _) (le_max_right _ _))⟩

end StepAndSums

private lemma add_le_of_lowerSemicontinuous_tendsto {E : Type*} [TopologicalSpace E]
    {h : E → EReal} (hlsc : LowerSemicontinuous h) (hbot : ∀ z, h z ≠ ⊥)
    {u : ℕ → E} {uHat : E} (hu : Tendsto u atTop (𝓝 uHat)) {d : ℕ → ℝ} {dHat : ℝ}
    (hd : Tendsto d atTop (𝓝 dHat)) {w : E} (hbound : ∀ k : ℕ, h (u k) + (d k : EReal) ≤ h w) :
    h uHat + (dHat : EReal) ≤ h w := by
  rcases eq_or_ne (h w) ⊤ with hw | hw
  · rw [hw]; exact le_top
  obtain ⟨r, hr⟩ : ∃ r : ℝ, h w = (r : EReal) := ⟨(h w).toReal, (EReal.coe_toReal hw (hbot w)).symm⟩
  have hle_real (k : ℕ) : h (u k) ≤ ((r - d k : ℝ) : EReal) := by
    have hk := hbound k; rw [hr] at hk
    rcases eq_or_ne (h (u k)) ⊤ with huk | huk
    · rw [huk, EReal.top_add_coe, top_le_iff] at hk; exact absurd hk (EReal.coe_ne_top r)
    · rw [← EReal.coe_toReal huk (hbot (u k)), ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
      rw [← EReal.coe_toReal huk (hbot (u k)), EReal.coe_le_coe_iff]; linarith
  have hle_lim : h uHat ≤ ((r - dHat : ℝ) : EReal) := by
    by_contra! hgt
    obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    obtain ⟨k, hk1, hk2⟩ := ((hu.eventually ((hlsc.isOpen_preimage (t : EReal)).mem_nhds ht2)).and
      ((tendsto_const_nhds.sub hd).eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.1 ht1)))).exists
    exact not_lt_of_ge (hle_real k) (lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hk2.le) hk1)
  have hu_top : h uHat ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_lim
  rw [hr, ← EReal.coe_toReal hu_top (hbot uHat), ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [← EReal.coe_toReal hu_top (hbot uHat), EReal.coe_le_coe_iff] at hle_lim; linarith

private lemma tendsto_sub_zero_of_sum_norm_sq_le {Z : Type*} [NormedAddCommGroup Z]
    {z : ℕ → Z} {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hsum : ∀ N : ℕ, α * ∑ n ∈ Finset.range (N + 1), ‖z n - z (n + 1)‖ ^ 2 ≤ C) :
    Tendsto (fun n ↦ z (n + 1) - z n) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ ‖z n - z (n + 1)‖ ^ 2) atTop (𝓝 0) :=
    (summable_of_sum_range_le (c := C / α) (fun _ ↦ sq_nonneg _) fun N ↦ by
      cases N with
      | zero => simp [div_nonneg hC hα.le]
      | succ M => exact (le_div_iff₀' hα).2 (hsum M)).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

section ClusterHelpers

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ}
  {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ}

private lemma alg1Op_cluster_dual_subdiff {yStar : Y}
    (hgStar : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ Y) g)) (hτ : 0 < τ)
    (hyStar_top : TauCeti.fenchelConjugate (innerₗ Y) g yStar ≠ ⊤)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) {κ : ℕ → ℕ} {xHat : X} {yHat : Y}
    (hy_sub1 : Tendsto (fun k ↦ y (κ k + 1)) atTop (𝓝 yHat))
    (hv_sub : Tendsto (fun k ↦ τ⁻¹ • (y (κ k) - y (κ k + 1)) + L (xBar (κ k))) atTop
      (𝓝 (L xHat))) :
    L xHat ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) yHat := by
  have h_lsc (w : Y) : TauCeti.fenchelConjugate (innerₗ Y) g yHat +
      ((⟪w - yHat, L xHat⟫_ℝ : ℝ) : EReal) ≤ TauCeti.fenchelConjugate (innerₗ Y) g w :=
    add_le_of_lowerSemicontinuous_tendsto (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g)
      hgStar.ne_bot hy_sub1 (((tendsto_const_nhds (x := w)).sub hy_sub1).inner hv_sub) fun k ↦ by
        simpa only [innerₗ_apply_apply] using TauCeti.add_le_of_mem_subdifferential (innerₗ Y)
          (dual_isMinOn_mem_subdifferential hgStar hτ (halg.2.2.1 (κ k))) w
  have hyHat_top : TauCeti.fenchelConjugate (innerₗ Y) g yHat ≠ ⊤ := fun htop ↦ by
    have h := h_lsc yStar; rw [htop, EReal.top_add_coe] at h; exact hyStar_top (top_le_iff.1 h)
  refine (TauCeti.mem_subdifferential_iff (innerₗ Y)).2 ⟨hgStar.ne_bot yHat, hyHat_top, fun w ↦ ?_⟩
  simpa only [innerₗ_apply_apply] using h_lsc w

private lemma alg1Op_cluster_primal_quadSubdiff {xStar : X}
    (hf_lsc : LowerSemicontinuous f) (hxStar_top : f xStar ≠ ⊤) (hσ : 0 < σ)
    {B R : ℝ} (hB : ∀ n, |a n| ≤ B) (hR : ∀ n, ‖x n‖ ≤ R ∧ ‖y n‖ ≤ R)
    (ha_diff : Tendsto (fun n ↦ a n - a (n + 1)) atTop (𝓝 0))
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) {κ : ℕ → ℕ} (hκ_mono : StrictMono κ)
    {xHat : X} {yHat : Y} (hx_diff_zero : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0))
    (hx_sub1 : Tendsto (fun k ↦ x (κ k + 1)) atTop (𝓝 xHat))
    (hy_sub1 : Tendsto (fun k ↦ y (κ k + 1)) atTop (𝓝 yHat)) :
    WithLp.toLp 2 (0, -(ContinuousLinearMap.adjoint L yHat)) ∈ quadSubdifferential f xHat := by
  have hf := halg.isProper_primal
  let φ : ℕ → WithLp 2 (ℝ × X) := fun k ↦ WithLp.toLp 2 (a k, (σ⁻¹ + 2 * a k) • x k)
  have hcoeff : Tendsto (fun k ↦ (σ⁻¹ + 2 * a (κ k)) • x (κ k) -
      (σ⁻¹ + 2 * a (κ k + 1)) • x (κ k + 1)) atTop (𝓝 (0 : X)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
      simpa only [Function.comp_def, mul_zero, zero_mul, abs_zero, add_zero, norm_sub_rev] using
        ((tendsto_norm_zero.comp (hx_diff_zero.comp hκ_mono.tendsto_atTop)).const_mul
          (σ⁻¹ + 2 * B)).add (((continuous_abs.continuousAt.tendsto.comp
          (ha_diff.comp hκ_mono.tendsto_atTop)).const_mul 2).mul_const R))
    rw [show (σ⁻¹ + 2 * a (κ k)) • x (κ k) - (σ⁻¹ + 2 * a (κ k + 1)) • x (κ k + 1) =
        (σ⁻¹ + 2 * a (κ k)) • (x (κ k) - x (κ k + 1)) +
          (2 * (a (κ k) - a (κ k + 1))) • x (κ k + 1) by module]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
        (by rw [abs_of_pos (inv_pos.2 hσ), abs_mul, abs_of_pos zero_lt_two]; linarith [hB (κ k)]))
        (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left (hR (κ k + 1)).1 (by positivity)
  have hq_lim (w : ℕ → X) (wHat : X) (hw : Tendsto w atTop (𝓝 wHat)) :
      Tendsto (fun k ↦ quadEval (φ (κ k) - φ (κ k + 1)) (w k)) atTop (𝓝 0) := by
    rw [show (fun k ↦ quadEval (φ (κ k) - φ (κ k + 1)) (w k)) = fun k ↦
        -(a (κ k) - a (κ k + 1)) * ‖w k‖ ^ 2 + ⟪(σ⁻¹ + 2 * a (κ k)) • x (κ k) -
          (σ⁻¹ + 2 * a (κ k + 1)) • x (κ k + 1), w k⟫_ℝ from funext fun k ↦ by
      dsimp only [φ]; rw [quadEval_sub, quadEval_toLp, quadEval_toLp, inner_sub_left]; ring]
    simpa only [Function.comp_def, neg_zero, zero_mul, inner_zero_left, add_zero] using
      ((ha_diff.comp hκ_mono.tendsto_atTop).neg.mul (hw.norm.pow 2)).add (hcoeff.inner hw)
  have h_lsc (z : X) : f xHat + (⟪ContinuousLinearMap.adjoint L yHat, xHat - z⟫_ℝ : EReal) ≤ f z :=
    add_le_of_lowerSemicontinuous_tendsto hf_lsc hf.ne_bot hx_sub1 (by
      simpa only [Function.comp_def, sub_zero, add_zero] using
        (((ContinuousLinearMap.adjoint L).continuous.continuousAt.tendsto.comp hy_sub1).inner
          (hx_sub1.sub (tendsto_const_nhds (x := z)))).add
          ((hq_lim (fun _ ↦ z) z tendsto_const_nhds).sub (hq_lim _ xHat hx_sub1))) fun k ↦ by
      have hsub := (mem_quadSubdifferential_iff.1 (halg.2.2.2.2 (κ k))).2.2 z
      rcases eq_or_ne (f z) ⊤ with hz | hz
      · rw [hz]; exact le_top
      · have hx1_top := alg1Op_primal_succ_ne_top halg (κ k); change _ ≤ f z + _ at hsub
        rw [← EReal.coe_toReal hx1_top (hf.ne_bot _), ← EReal.coe_toReal hz (hf.ne_bot z),
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
        rw [← EReal.coe_toReal hx1_top (hf.ne_bot _), ← EReal.coe_toReal hz (hf.ne_bot z),
          ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_right]; dsimp only [φ]; linarith
  have hxHat_top : f xHat ≠ ⊤ := fun htop ↦ by
    have h := h_lsc xStar; rw [htop, EReal.top_add_coe] at h; exact hxStar_top (top_le_iff.1 h)
  refine mem_quadSubdifferential_iff.2 ⟨hf.ne_bot xHat, hxHat_top, fun z ↦ ?_⟩
  rw [show quadEval (WithLp.toLp 2 (0, -(ContinuousLinearMap.adjoint L yHat))) z -
      quadEval (WithLp.toLp 2 (0, -(ContinuousLinearMap.adjoint L yHat))) xHat =
      ⟪ContinuousLinearMap.adjoint L yHat, xHat - z⟫_ℝ by
    simp only [quadEval_toLp_zero, inner_neg_left, inner_sub_right]; ring]
  exact h_lsc z

private lemma alg1Op_tendsto_of_cluster_saddle
    (hg : TauCeti.IsProper g) (hτ : 0 < τ) (hσ : 0 < σ) (hL : τ * σ * ‖L‖ ^ 2 < 1)
    {B c : ℝ} (hB : ∀ n, |a n| ≤ B) (hc_pos : 0 < c)
    (hc : ∀ n, Real.sqrt (σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) {xHat : X} {yHat : Y}
    (hsad_hat : IsLagrangianSaddle f g L xHat yHat) {κ : ℕ → ℕ} (hκ_mono : StrictMono κ)
    (hx_sub : Tendsto (fun k ↦ x (κ k)) atTop (𝓝 xHat))
    (hy_sub : Tendsto (fun k ↦ y (κ k)) atTop (𝓝 yHat))
    (hx_prev_zero : Tendsto (fun n ↦ Nat.casesOn n (x 0) x - x n) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 xHat) ∧ Tendsto y atTop (𝓝 yHat) := by
  have hgStar := isProper_fenchelConjugate_of_ne_top hg hsad_hat.2.1
  have hcy_pos : 0 < (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) :=
    div_pos (sub_pos.2 (sqrt_mul_norm_lt_one hτ hσ hL)) (by positivity)
  have hcx_pos : 0 < c / (2 * σ) := by positivity
  have hconv : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ‖x n - xHat‖ < ε ∧ ‖y n - yHat‖ < ε := fun ε hε ↦ by
    have hcm := lt_min hcy_pos hcx_pos
    set T : ℝ := min ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ)) (c / (2 * σ)) * ε ^ 2
    have hp := tendsto_norm_zero.comp (hx_prev_zero.comp hκ_mono.tendsto_atTop)
    have htail : Tendsto (fun k ↦ (2 * τ)⁻¹ * ‖yHat - y (κ k)‖ ^ 2 +
        ((2 * σ)⁻¹ + B) * ‖xHat - x (κ k)‖ ^ 2 + ‖L‖ * ‖Nat.casesOn (κ k) (x 0) x - x (κ k)‖ *
          ‖yHat - y (κ k)‖ + Real.sqrt (σ * τ) * ‖L‖ / (2 * σ) *
          ‖x (κ k) - Nat.casesOn (κ k) (x 0) x‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, norm_sub_rev, norm_zero, zero_pow two_ne_zero,
        mul_zero, add_zero] using ((((((tendsto_const_nhds (x := yHat)).sub hy_sub).norm.pow
        2).const_mul (2 * τ)⁻¹).add ((((tendsto_const_nhds (x := xHat)).sub hx_sub).norm.pow
        2).const_mul ((2 * σ)⁻¹ + B))).add ((hp.const_mul ‖L‖).mul
        ((tendsto_const_nhds (x := yHat)).sub hy_sub).norm)).add ((hp.pow 2).const_mul
        (Real.sqrt (σ * τ) * ‖L‖ / (2 * σ)))
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 htail T (mul_pos hcm (sq_pos_of_pos hε))
    specialize hk k le_rfl; have hB0 : 0 ≤ B := (abs_nonneg (a 0)).trans (hB 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    refine ⟨κ k + 1, fun n hn ↦ ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hIco := alg1Op_Ico_lagrangian_sum_toReal_le hgStar hτ hσ halg hsad_hat.1 hsad_hat.2.1
      (by omega : κ k ≤ N)
    have hgap : ∑ n ∈ Finset.Ico (κ k) (N + 1), ((lagrangian f g L xHat (y (n + 1))).toReal -
        (lagrangian f g L (x (n + 1)) yHat).toReal) ≤ 0 :=
      Finset.sum_nonpos fun n _ ↦ lagrangian_saddle_gap_toReal_nonpos hg hτ halg hsad_hat n
    have hdy_nn : 0 ≤ ∑ n ∈ Finset.Ico (κ k) (N + 1),
        (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖y n - y (n + 1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hcy_pos.le (sq_nonneg _)
    have hdx_nn : 0 ≤ ∑ n ∈ Finset.Ico (κ k) (N + 1),
        ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n) * ‖x n - x (n + 1)‖ ^ 2 :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (by
        rw [show (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) + a n =
            (1 + 2 * σ * a n - Real.sqrt (σ * τ) * ‖L‖) / (2 * σ) by field_simp [hσ.ne']; ring]
        exact div_nonneg (by linarith [hc n]) (by positivity)) (sq_nonneg _)
    have hL_bd : ⟪L (Nat.casesOn (κ k) (x 0) x - x (κ k)), yHat - y (κ k)⟫_ℝ ≤
        ‖L‖ * ‖Nat.casesOn (κ k) (x 0) x - x (κ k)‖ * ‖yHat - y (κ k)‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)))
    have ha_bd1 : ((2 * σ)⁻¹ + a (κ k)) * ‖xHat - x (κ k)‖ ^ 2 ≤
        ((2 * σ)⁻¹ + B) * ‖xHat - x (κ k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hB (κ k))).2]) (sq_nonneg _)
    have ha_bd2 : c / (2 * σ) * ‖xHat - x (N + 1)‖ ^ 2 ≤
        ((2 * σ)⁻¹ + a (N + 1)) * ‖xHat - x (N + 1)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h0 : 0 ≤ Real.sqrt (σ * τ) * ‖L‖ := by positivity
      rw [show (2 * σ)⁻¹ + a (N + 1) = (1 + 2 * σ * a (N + 1)) / (2 * σ) by field_simp [hσ.ne']]
      exact div_le_div_of_nonneg_right (by linarith [hc (N + 1)]) (by positivity)
    have hsum_lt : (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖yHat - y (N + 1)‖ ^ 2 +
        c / (2 * σ) * ‖xHat - x (N + 1)‖ ^ 2 < T := by
      linarith only [hIco, hgap, hdy_nn, hdx_nn, hL_bd, ha_bd1, ha_bd2, hk]
    have hmx := mul_le_mul_of_nonneg_right (min_le_right ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ))
      (c / (2 * σ))) (sq_nonneg ‖xHat - x (N + 1)‖)
    have hmy := mul_le_mul_of_nonneg_right (min_le_left ((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ))
      (c / (2 * σ))) (sq_nonneg ‖yHat - y (N + 1)‖)
    rw [norm_sub_rev (x (N + 1)), norm_sub_rev (y (N + 1))]
    exact ⟨lt_of_pow_lt_pow_left₀ 2 hε.le ((mul_lt_mul_iff_right₀ hcm).1
        (by linarith [mul_nonneg hcy_pos.le (sq_nonneg ‖yHat - y (N + 1)‖)])),
      lt_of_pow_lt_pow_left₀ 2 hε.le ((mul_lt_mul_iff_right₀ hcm).1
        (by linarith [mul_nonneg hcx_pos.le (sq_nonneg ‖xHat - x (N + 1)‖)]))⟩
  refine ⟨?_, ?_⟩ <;> rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop] <;>
    intro ε hε <;> obtain ⟨N₀, hN₀⟩ := hconv ε hε
  · exact ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hN₀ n hn).1⟩
  · exact ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hN₀ n hn).2⟩

end ClusterHelpers

/-- Finite-dimensional convergence of `IsAlg1OpSeq` iterates `(x_n, y_n)` to a Lagrangian saddle
point `(xHat, yHat)` under `LowerSemicontinuous f`, `TauCeti.IsProper g`, existence of a saddle
point, `0 < τ`, `0 < σ`, `τ * σ * ‖L‖ ^ 2 < 1`, boundedness of `(a_n)`, `a_n - a_{n+1} → 0`, and
uniform gap `√(σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a_n` (`c > 0`). -/
theorem alg1Op_tendsto_saddle
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ}
    {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ} {xStar : X} {yStar : Y}
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hsad : IsLagrangianSaddle f g L xStar yStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hL : τ * σ * ‖L‖ ^ 2 < 1) (ha_bdd : ∃ B : ℝ, ∀ n : ℕ, |a n| ≤ B)
    (ha_diff : Tendsto (fun n ↦ a n - a (n + 1)) atTop (𝓝 0))
    (ha_gap : ∃ c > 0, ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) :
    ∃ xHat : X, ∃ yHat : Y,
      IsLagrangianSaddle f g L xHat yHat ∧ Tendsto x atTop (𝓝 xHat) ∧ Tendsto y atTop (𝓝 yHat) := by
  have hf := halg.isProper_primal; have hgStar := isProper_fenchelConjugate_of_ne_top hg hsad.2.1
  obtain ⟨B, hB⟩ := ha_bdd; obtain ⟨c, hc_pos, hc⟩ := ha_gap
  obtain ⟨R, hR⟩ := alg1Op_bounded hg hsad hτ hσ hL ⟨c, hc_pos, hc⟩ halg
  have hcy_pos : 0 < (1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) :=
    div_pos (sub_pos.2 (sqrt_mul_norm_lt_one hτ hσ hL)) (by positivity)
  have hcx_pos : 0 < c / (2 * σ) := by positivity
  set C₀ : ℝ := (2 * τ)⁻¹ * ‖yStar - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a 0) * ‖xStar - x 0‖ ^ 2
  have hC₀ : 0 ≤ C₀ := add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (inv_two_mul_add_nonneg hσ (halg.2.2.2.1 0)) (sq_nonneg _))
  have hdiss := alg1Op_dissipation_sum_bound hg hsad hτ hσ hc halg
  have hy_diff : Tendsto (fun n ↦ y (n + 1) - y n) atTop (𝓝 0) :=
    tendsto_sub_zero_of_sum_norm_sq_le hcy_pos hC₀ fun N ↦ by
      linarith [hdiss N, mul_nonneg hcy_pos.le (sq_nonneg ‖yStar - y (N + 1)‖),
        mul_nonneg hcx_pos.le (sq_nonneg ‖xStar - x (N + 1)‖), mul_nonneg hcx_pos.le
        (Finset.sum_nonneg fun (k : ℕ) (_ : k ∈ Finset.range (N + 1)) ↦
          sq_nonneg ‖x k - x (k + 1)‖)]
  have hx_diff : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) :=
    tendsto_sub_zero_of_sum_norm_sq_le hcx_pos hC₀ fun N ↦ by
      linarith [hdiss N, mul_nonneg hcy_pos.le (sq_nonneg ‖yStar - y (N + 1)‖),
        mul_nonneg hcx_pos.le (sq_nonneg ‖xStar - x (N + 1)‖), mul_nonneg hcy_pos.le
        (Finset.sum_nonneg fun (k : ℕ) (_ : k ∈ Finset.range (N + 1)) ↦
          sq_nonneg ‖y k - y (k + 1)‖)]
  have hx_prev : Tendsto (fun n ↦ Nat.casesOn n (x 0) x - x n) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, show (fun n ↦ Nat.casesOn (n + 1) (x 0) x - x (n + 1)) =
      fun n ↦ -(x (n + 1) - x n) from funext fun n ↦ by change x n - x (n + 1) = _; abel]
    simpa only [neg_zero] using hx_diff.neg
  obtain ⟨pHat, _, κ, hκ_mono, hκ_lim⟩ := (isCompact_closedBall (0 : X × Y) R).tendsto_subseq
    (x := fun n ↦ (x n, y n)) fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]; exact max_le (hR n).1 (hR n).2
  set xHat := pHat.1; set yHat := pHat.2
  have hx_sub := continuous_fst.continuousAt.tendsto.comp hκ_lim
  have hy_sub := continuous_snd.continuousAt.tendsto.comp hκ_lim
  have hxBar_sub : Tendsto (fun k ↦ xBar (κ k)) atTop (𝓝 xHat) := by
    rw [show (fun k ↦ xBar (κ k)) = fun k ↦ x (κ k) - (Nat.casesOn (κ k) (x 0) x - x (κ k)) from
      funext fun k ↦ by cases hkk : κ k with
        | zero => rw [halg.1]; simp | succ m => rw [halg.2.1 m]; module]
    simpa only [Function.comp_def, sub_zero] using hx_sub.sub (hx_prev.comp hκ_mono.tendsto_atTop)
  have hv_sub : Tendsto (fun k ↦ τ⁻¹ • (y (κ k) - y (κ k + 1)) + L (xBar (κ k))) atTop
      (𝓝 (L xHat)) := by
    have h1 : Tendsto (fun k ↦ τ⁻¹ • (y (κ k) - y (κ k + 1))) atTop (𝓝 (0 : Y)) := by
      rw [show (fun k ↦ τ⁻¹ • (y (κ k) - y (κ k + 1))) = fun k ↦ -(τ⁻¹ • (y (κ k + 1) - y (κ k)))
        from funext fun k ↦ by rw [← smul_neg, neg_sub]]
      simpa only [Function.comp_def, smul_zero, neg_zero] using
        ((hy_diff.comp hκ_mono.tendsto_atTop).const_smul τ⁻¹).neg
    simpa only [Function.comp_def, zero_add] using h1.add (L.continuous.continuousAt.tendsto.comp
      hxBar_sub)
  have hsad_hat : IsLagrangianSaddle f g L xHat yHat :=
    (isLagrangianSaddle_iff_mem_subdifferential hf hg).2
      ⟨alg1Op_cluster_dual_subdiff hgStar hτ hsad.2.1 halg (by
        simpa only [Function.comp_def, add_sub_cancel, add_zero] using
          hy_sub.add (hy_diff.comp hκ_mono.tendsto_atTop)) hv_sub,
        alg1Op_cluster_primal_quadSubdiff hf_lsc hsad.1 hσ hB hR ha_diff halg hκ_mono hx_diff
          (by simpa only [Function.comp_def, add_sub_cancel, add_zero] using
            hx_sub.add (hx_diff.comp hκ_mono.tendsto_atTop))
          (by simpa only [Function.comp_def, add_sub_cancel, add_zero] using
            hy_sub.add (hy_diff.comp hκ_mono.tendsto_atTop))⟩
  exact ⟨xHat, yHat, hsad_hat, alg1Op_tendsto_of_cluster_saddle hg hτ hσ hL hB hc_pos hc halg
    hsad_hat hκ_mono hx_sub hy_sub hx_prev⟩

/-- Convergence corollary for `IsAlg1OpSeq` when `a n → aLim` with
`√(σ * τ) * ‖L‖ < 1 + 2 * σ * aLim` and `√(σ * τ) * ‖L‖ < 1 + 2 * σ * a n` for all `n`. -/
theorem alg1Op_tendsto_saddle_of_tendsto
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {τ σ : ℝ}
    {x : ℕ → X} {y : ℕ → Y} {xBar : ℕ → X} {a : ℕ → ℝ} {xStar : X} {yStar : Y} {aLim : ℝ}
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hsad : IsLagrangianSaddle f g L xStar yStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hL : τ * σ * ‖L‖ ^ 2 < 1) (ha_lim : Tendsto a atTop (𝓝 aLim))
    (ha_lim_gt : Real.sqrt (σ * τ) * ‖L‖ < 1 + 2 * σ * aLim)
    (ha_gt : ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ < 1 + 2 * σ * a n)
    (halg : IsAlg1OpSeq f g L τ σ x y xBar a) :
    ∃ xHat : X, ∃ yHat : Y,
      IsLagrangianSaddle f g L xHat yHat ∧ Tendsto x atTop (𝓝 xHat) ∧ Tendsto y atTop (𝓝 yHat) := by
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 ha_lim 1 zero_lt_one
  let δ : ℝ := (1 + 2 * σ * aLim - Real.sqrt (σ * τ) * ‖L‖) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 ha_lim (δ / (2 * σ)) (by positivity)
  let c : ℝ := min δ
    ((Finset.range (N₀ + 1)).inf' (by simp) fun n ↦ 1 + 2 * σ * a n - Real.sqrt (σ * τ) * ‖L‖)
  refine alg1Op_tendsto_saddle hf_lsc hg hsad hτ hσ hL
    ⟨max (|aLim| + 1) ((Finset.range (N₁ + 1)).sup' (by simp) fun n ↦ |a n|), fun n ↦ by
      rcases le_or_gt n N₁ with hn | hn
      · exact (Finset.le_sup' (fun k ↦ |a k|) (Finset.mem_range.2 (by omega))).trans
          (le_max_right _ _)
      · have h1 := hN₁ n hn.le; rw [Real.dist_eq] at h1
        have htri : |a n| ≤ |a n - aLim| + |aLim| := by
          simpa only [sub_add_cancel] using abs_add_le (a n - aLim) aLim
        exact (by linarith : |a n| ≤ |aLim| + 1).trans (le_max_left _ _)⟩
    (by simpa only [Function.comp_def, sub_self] using
      ha_lim.sub (ha_lim.comp (tendsto_add_atTop_nat 1)))
    ⟨c, lt_min hδ ((Finset.lt_inf'_iff _).2 fun n _ ↦ sub_pos.2 (ha_gt n)), fun n ↦ by
      rcases le_or_gt n N₀ with hn | hn
      · have hle : c ≤ 1 + 2 * σ * a n - Real.sqrt (σ * τ) * ‖L‖ :=
          (min_le_right δ _).trans (Finset.inf'_le (fun k ↦ 1 + 2 * σ * a k -
            Real.sqrt (σ * τ) * ‖L‖) (Finset.mem_range.2 (by omega)))
        linarith
      · have h1 := hN₀ n hn.le; rw [Real.dist_eq] at h1
        have h3 : 2 * σ * aLim - δ < 2 * σ * a n := by
          have := mul_lt_mul_of_pos_left (by linarith [(abs_lt.1 h1).1] : aLim - δ / (2 * σ) < a n)
            (by positivity : 0 < 2 * σ)
          rwa [mul_sub, show 2 * σ * (δ / (2 * σ)) = δ by field_simp [hσ.ne']] at this
        have h4 : c ≤ δ := min_le_left _ _; dsimp only [δ] at h3 h4; linarith⟩ halg

end Convergence

/-! ### Literal-algorithm counterexample and nontrivial moving witness -/

section CounterexampleAndWitnesses

private lemma fenchelConjugate_sq_real (w : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) w =
      ((w ^ 2 / 4 : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun y ↦ by
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (y - w / 2)]) ?_
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (w / 2) w
  rwa [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
    show w * (w / 2) - (w / 2) ^ 2 = w ^ 2 / 4 by ring] at h

private lemma convex_epigraph_sq_real :
    Convex ℝ {p : ℝ × ℝ | ((p.1 ^ 2 : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  nlinarith [sq_nonneg (p₁.1 - p₂.1), mul_nonneg ha hb,
    show a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 = a * b * (p₁.1 - p₂.1) ^ 2 by
      rw [show a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 =
        (a + b) * (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) - (a * p₁.1 + b * p₂.1) ^ 2 by rw [hab, one_mul]]
      ring]

private lemma counter_poly_ge (z : ℝ) : -10 ≤ z ^ 4 - 6 * z ^ 3 + 8 * z ^ 2 := by
  nlinarith [sq_nonneg (z ^ 2 - 3 * z - 1), sq_nonneg (z - 3), show z ^ 4 - 6 * z ^ 3 + 8 * z ^ 2
    + 10 = (z ^ 2 - 3 * z - 1) ^ 2 + (z - 3) ^ 2 by ring]

private lemma counter_poly_quadSubdiff (x₀ : ℝ) :
    WithLp.toLp 2 ((6 : ℝ), 4 * x₀ ^ 3 - 18 * x₀ ^ 2 + 28 * x₀) ∈
      quadSubdifferential (fun z : ℝ ↦ ((z ^ 4 - 6 * z ^ 3 + 8 * z ^ 2 : ℝ) : EReal)) x₀ := by
  refine mem_quadSubdifferential_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  simp only [quadEval_toLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith [mul_nonneg (sq_nonneg (z - x₀))
    (by positivity : 0 ≤ (z + x₀ - 3) ^ 2 + 2 * (x₀ - 3 / 2) ^ 2 + 1 / 2),
    show (z ^ 4 - 6 * z ^ 3 + 8 * z ^ 2) - ((x₀ ^ 4 - 6 * x₀ ^ 3 + 8 * x₀ ^ 2) +
      ((-6 * z ^ 2 + z * (4 * x₀ ^ 3 - 18 * x₀ ^ 2 + 28 * x₀)) -
        (-6 * x₀ ^ 2 + x₀ * (4 * x₀ ^ 3 - 18 * x₀ ^ 2 + 28 * x₀)))) =
      (z - x₀) ^ 2 * ((z + x₀ - 3) ^ 2 + 2 * (x₀ - 3 / 2) ^ 2 + 1 / 2) by ring]

private lemma counter_poly_quad_min {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    ∃ z : ℝ, ∀ z' : ℝ, (z ^ 4 - 6 * z ^ 3 + 8 * z ^ 2) + c * (z - x₀) ^ 2 ≤
      (z' ^ 4 - 6 * z' ^ 3 + 8 * z' ^ 2) + c * (z' - x₀) ^ 2 := by
  let h : ℝ → ℝ := fun z' ↦ (z' ^ 4 - 6 * z' ^ 3 + 8 * z' ^ 2) + c * (z' - x₀) ^ 2
  let R : ℝ := Real.sqrt ((|h x₀| + 11) / c) + 1
  obtain ⟨z, _, hz_min⟩ := isCompact_closedBall x₀ R |>.exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩ (by fun_prop : ContinuousOn h _)
  refine ⟨z, fun z' ↦ ?_⟩
  by_cases hz' : z' ∈ Metric.closedBall x₀ R
  · exact hz_min hz'
  · have hzx : h z ≤ h x₀ := hz_min (Metric.mem_closedBall_self (by positivity))
    have hdist : R ≤ |z' - x₀| := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using (not_le.1 hz').le
    have hsq : (|h x₀| + 11) / c ≤ (z' - x₀) ^ 2 := by
      rw [← sq_abs (z' - x₀)]; exact (Real.sq_sqrt (by positivity)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp only [R] at hdist; linarith) 2)
    have hmul := mul_le_mul_of_nonneg_left hsq hc.le; rw [mul_div_cancel₀ _ hc.ne'] at hmul
    dsimp only [h] at hzx ⊢; linarith [counter_poly_ge z', le_abs_self (h x₀)]

private lemma counter_poly_min :
    ∃ xStar : ℝ, ∀ z : ℝ, xStar ^ 4 - 6 * xStar ^ 3 + 8 * xStar ^ 2 ≤
      z ^ 4 - 6 * z ^ 3 + 8 * z ^ 2 := by
  let p : ℝ → ℝ := fun z ↦ z ^ 4 - 6 * z ^ 3 + 8 * z ^ 2
  obtain ⟨xStar, _, hxStar⟩ := isCompact_closedBall (0 : ℝ) 7 |>.exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (by fun_prop : ContinuousOn p _)
  refine ⟨xStar, fun z ↦ ?_⟩
  by_cases hz : |z| ≤ 7
  · exact hxStar (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  · have hz7 : 7 < |z| := not_le.1 hz
    have h3 : (4 : ℝ) ≤ |z - 3| := by
      have := abs_sub_abs_le_abs_sub z 3; rw [show |(3 : ℝ)| = 3 by norm_num] at this; linarith
    have h15 : 15 ≤ z ^ 2 - 6 * z + 8 := by
      have hsq : 16 ≤ (z - 3) ^ 2 := by rw [← sq_abs (z - 3)]; nlinarith
      linarith [show (z - 3) ^ 2 - 1 = z ^ 2 - 6 * z + 8 by ring]
    have hpz : 0 ≤ p z := by
      rw [show p z = z ^ 2 * (z ^ 2 - 6 * z + 8) by dsimp only [p]; ring]
      exact mul_nonneg (sq_nonneg z) (by linarith)
    have hp0 : p xStar ≤ p 0 := hxStar (Metric.mem_closedBall_self (by norm_num))
    linarith [show p 0 = 0 by norm_num [p]]

/-- Counterexample showing that the uncoupled `IsAlg1Seq` predicate does not imply `IsAlg1OpSeq`,
the finite-sum Lagrangian lower bound, or saddle-point convergence: on `X = Y = ℝ` with `L = 0`,
`f(x) = x^4 - 6x^3 + 8x^2`, `g(y) = y^2`, and `σ = τ = 1 / 20`, every properness,
lower-semicontinuity, shifted quadratic convexity, nonempty `quadSubdifferential`, saddle-point,
step-size, and penalized `argmin` existence hypothesis holds, yet the constant zero sequence
satisfies `IsAlg1Seq` while failing `IsAlg1OpSeq`, the Lagrangian sum bound, and convergence to
any saddle point. -/
theorem exists_alg1Seq_not_lagrangian_sum_ge_and_not_tendsto_saddle :
    let f : ℝ → EReal := fun x ↦ ((x ^ 4 - 6 * x ^ 3 + 8 * x ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ ((y ^ 2 : ℝ) : EReal)
    let L : ℝ →L[ℝ] ℝ := 0
    let τ : ℝ := 1 / 20
    let σ : ℝ := 1 / 20
    let x : ℕ → ℝ := fun _ ↦ 0
    let y : ℕ → ℝ := fun _ ↦ 0
    let xBar : ℕ → ℝ := fun _ ↦ 0
    let a : ℕ → ℝ := fun _ ↦ 0
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsShiftedQuadConvex f ∧
      (∀ x₀ : ℝ, (quadSubdifferential f x₀).Nonempty) ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      (∃ xStar yStar : ℝ, IsLagrangianSaddle f g L xStar yStar) ∧
      (∀ a₀ : ℝ, -(2 * σ)⁻¹ < a₀ → ∀ x₀ y' : ℝ, ∃ z : ℝ,
        IsMinOn (fun z' : ℝ ↦ f z' + (⟪ContinuousLinearMap.adjoint L y', z'⟫_ℝ : EReal) +
          ((((2 * σ)⁻¹ + a₀) * ‖z' - x₀‖ ^ 2 : ℝ) : EReal)) Set.univ z) ∧
      0 < τ ∧ 0 < σ ∧ τ * σ * ‖L‖ ^ 2 < 1 ∧ (∃ B : ℝ, ∀ n : ℕ, |a n| ≤ B) ∧
      Tendsto (fun n ↦ a n - a (n + 1)) atTop (𝓝 0) ∧
      (∃ c > 0, ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a n) ∧
      IsAlg1Seq f g L τ σ x y xBar a ∧ ¬ IsAlg1OpSeq f g L τ σ x y xBar a ∧
      (∃ u v : ℝ, ∃ N : ℕ, ∑ n ∈ Finset.range (N + 1),
          (lagrangian f g L u (y (n + 1)) - lagrangian f g L (x (n + 1)) v) <
          (((1 - Real.sqrt (σ * τ) * ‖L‖) / (2 * τ) * ‖v - y (N + 1)‖ ^ 2 -
            (2 * τ)⁻¹ * ‖v - y 0‖ ^ 2 + ((2 * σ)⁻¹ + a (N + 1)) * ‖u - x (N + 1)‖ ^ 2 -
            ((2 * σ)⁻¹ + a 0) * ‖u - x 0‖ ^ 2 : ℝ) : EReal)) ∧
      ¬ ∃ xHat yHat : ℝ, IsLagrangianSaddle f g L xHat yHat ∧
        Tendsto x atTop (𝓝 xHat) ∧ Tendsto y atTop (𝓝 yHat) := by
  intro f g L τ σ x y xBar a
  have hsub_ne : ∀ x₀ : ℝ, (quadSubdifferential f x₀).Nonempty := fun x₀ ↦
    ⟨WithLp.toLp 2 ((6 : ℝ), 4 * x₀ ^ 3 - 18 * x₀ ^ 2 + 28 * x₀), counter_poly_quadSubdiff x₀⟩
  refine ⟨TauCeti.isProper_coe _, (continuous_coe_real_ereal.comp (by fun_prop : Continuous
    fun z : ℝ ↦ z ^ 4 - 6 * z ^ 3 + 8 * z ^ 2)).lowerSemicontinuous,
    (isShiftedQuadConvex_iff_quadBiconjugate_eq f).2 (funext fun z ↦
      eqOn_quadBiconjugate_of_forall_nonempty_quadSubdifferential (fun x₀ _ ↦ hsub_ne x₀)
        (EReal.coe_ne_top _)),
    hsub_ne, TauCeti.isProper_coe _, convex_epigraph_sq_real,
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous, ?_, ?_,
    by norm_num [τ], by norm_num [σ], by norm_num [L], ⟨0, fun _ ↦ by norm_num [a]⟩, by simp [a],
    ⟨1, by norm_num, fun _ ↦ by norm_num [L, σ, a]⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨xStar, hxStar_min⟩ := counter_poly_min
    refine ⟨xStar, 0, EReal.coe_ne_top _,
      by rw [fenchelConjugate_sq_real]; exact EReal.coe_ne_top _, fun u v ↦ ?_⟩
    simp only [lagrangian_apply, f, g, L, zero_apply, inner_zero_left, EReal.coe_zero, add_zero,
      fenchelConjugate_sq_real, zero_pow two_ne_zero, zero_div, sub_zero]
    exact ⟨by rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith [sq_nonneg v],
      EReal.coe_le_coe_iff.2 (hxStar_min u)⟩
  · intro a₀ ha₀ x₀ _
    obtain ⟨z, hz⟩ := counter_poly_quad_min (c := (2 * σ)⁻¹ + a₀) (by linarith [ha₀]) x₀
    exact ⟨z, isMinOn_univ_iff.2 fun z' ↦ by
      simpa only [f, L, map_zero, zero_apply, inner_zero_left, EReal.coe_zero, add_zero,
        Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff] using hz z'⟩
  · refine ⟨rfl, fun _ ↦ by simp [xBar, x], fun _ ↦ isMinOn_univ_iff.2 fun z ↦ ?_,
      fun _ ↦ by norm_num [σ, a], fun _ ↦ isMinOn_univ_iff.2 fun z ↦ ?_⟩
    · simp only [g, y, xBar, L, zero_apply, smul_zero, sub_zero, fenchelConjugate_sq_real,
        zero_pow two_ne_zero, zero_div, Real.norm_eq_abs, sq_abs, mul_zero, EReal.coe_zero,
        add_zero]; positivity
    · simp only [f, x, y, a, L, map_zero, inner_zero_left, EReal.coe_zero, add_zero, sub_zero,
        Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, mul_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff, σ]; norm_num
      rw [show z ^ 4 - 6 * z ^ 3 + 8 * z ^ 2 + 10 * z ^ 2 = z ^ 2 * ((z - 3) ^ 2 + 9) by ring]
      exact mul_nonneg (sq_nonneg z) (by positivity)
  · intro hop; have hsub := hop.2.2.2.2 0
    simp only [x, y, a, L, map_zero, inner_zero_left, EReal.coe_zero, add_zero, smul_zero] at hsub
    rw [show (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) = 0 from
      sub_self _, zero_mem_quadSubdifferential_iff_isMinOn (TauCeti.isProper_coe _)] at hsub
    have hle := isMinOn_univ_iff.1 hsub 3; simp only [EReal.coe_le_coe_iff] at hle; norm_num at hle
  · refine ⟨3, 0, 0, ?_⟩
    simp only [lagrangian_apply, f, g, L, x, y, a, zero_apply, inner_zero_left, EReal.coe_zero,
      add_zero, fenchelConjugate_sq_real, zero_pow two_ne_zero, zero_div, sub_zero, norm_zero,
      mul_zero, sub_self]; norm_num
  · rintro ⟨xHat, yHat, hsad_hat, hx_lim, -⟩
    have hx0 : xHat = 0 := tendsto_nhds_unique hx_lim tendsto_const_nhds
    have hle := (hsad_hat.2.2 3 yHat).2
    simp only [lagrangian_apply, hx0, f, g, L, zero_apply, inner_zero_left, EReal.coe_zero,
      add_zero, fenchelConjugate_sq_real] at hle
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle; norm_num at hle

private def quadWitnessStep (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let yNext := (4 / 5 : ℝ) * p.2.1 + (2 / 5 : ℝ) * p.2.2
  let xNext := (1 / 2 : ℝ) * p.1 - (1 / 4 : ℝ) * yNext
  (xNext, yNext, 2 * xNext - p.1)

private def quadWitnessSeq : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 0, 1)
  | n + 1 => quadWitnessStep (quadWitnessSeq n)

/-- Concrete non-vacuity witness for `IsAlg1OpSeq` and `alg1Op_tendsto_saddle`: on `X = Y = ℝ`
with coupled operator `L = id`, `f(x) = x^2`, `g(y) = y^2`, and `τ = σ = 1 / 2`, the nontrivial
moving trajectory starting at `x 0 = 1`, `y 0 = 0` (`x 1 = 2 / 5 ≠ x 0`, `y 1 = 2 / 5 ≠ y 0`)
satisfies `IsAlg1OpSeq` and converges to the unique saddle point `(0, 0)`. -/
theorem exists_alg1OpSeq_nontrivial_witness :
    let f : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ ((y ^ 2 : ℝ) : EReal)
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let τ : ℝ := 1 / 2
    let σ : ℝ := 1 / 2
    ∃ x : ℕ → ℝ, ∃ y : ℕ → ℝ, ∃ xBar : ℕ → ℝ, ∃ a : ℕ → ℝ,
      x 0 = 1 ∧ y 0 = 0 ∧ x 1 ≠ x 0 ∧ y 1 ≠ y 0 ∧
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      IsLagrangianSaddle f g L 0 0 ∧ 0 < τ ∧ 0 < σ ∧ τ * σ * ‖L‖ ^ 2 < 1 ∧
      (∃ B : ℝ, ∀ n : ℕ, |a n| ≤ B) ∧ Tendsto (fun n ↦ a n - a (n + 1)) atTop (𝓝 0) ∧
      (∃ c > 0, ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a n) ∧
      IsAlg1OpSeq f g L τ σ x y xBar a ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  intro f g L τ σ
  let x : ℕ → ℝ := fun n ↦ (quadWitnessSeq n).1
  let y : ℕ → ℝ := fun n ↦ (quadWitnessSeq n).2.1
  let xBar : ℕ → ℝ := fun n ↦ (quadWitnessSeq n).2.2
  let a : ℕ → ℝ := fun _ ↦ 0
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
  have hsad0 : IsLagrangianSaddle f g L 0 0 := by
    refine ⟨EReal.coe_ne_top _, by rw [fenchelConjugate_sq_real]; exact EReal.coe_ne_top _,
      fun u v ↦ ?_⟩
    simp only [lagrangian_apply, f, g, L, ContinuousLinearMap.id_apply, RCLike.inner_apply,
      conj_trivial, fenchelConjugate_sq_real]
    exact ⟨EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg v]),
      EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg u])⟩
  have hL_norm : ‖L‖ = 1 := ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := ℝ)
  have halg : IsAlg1OpSeq f g L τ σ x y xBar a := by
    refine ⟨rfl, fun _ ↦ rfl, fun n ↦ isMinOn_univ_iff.2 fun z ↦ ?_,
      fun _ ↦ by norm_num [σ, a],
      fun n ↦ mem_quadSubdifferential_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩⟩
    · simp only [g, fenchelConjugate_sq_real, Real.norm_eq_abs, sq_abs, L,
        ContinuousLinearMap.id_apply, smul_eq_mul, τ, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [show y (n + 1) = (4 / 5 : ℝ) * y n + (2 / 5 : ℝ) * xBar n from rfl]
      nlinarith [sq_nonneg (z - ((4 / 5 : ℝ) * y n + (2 / 5 : ℝ) * xBar n))]
    · simp only [f, a, L, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        RCLike.inner_apply, conj_trivial, σ, mul_zero, add_zero, smul_eq_mul, quadEval_sub,
        quadEval_toLp, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [show x (n + 1) = (1 / 2 : ℝ) * x n - (1 / 4 : ℝ) * y (n + 1) from rfl]; norm_num
      nlinarith [sq_nonneg (z - (1 / 2 * x n - 1 / 4 * y (n + 1)))]
  have hsqrt : Real.sqrt (σ * τ) = 1 / 2 := by
    dsimp only [σ, τ]; rw [← sq, Real.sqrt_sq (by norm_num)]
  have hL_bd : τ * σ * ‖L‖ ^ 2 < 1 := by simp only [L, hL_norm]; norm_num [τ, σ]
  have hgap : ∃ c > 0, ∀ n : ℕ, Real.sqrt (σ * τ) * ‖L‖ + c ≤ 1 + 2 * σ * a n :=
    ⟨1 / 2, by norm_num, fun _ ↦ by simp only [L, hL_norm, hsqrt]; norm_num [a, σ]⟩
  obtain ⟨xHat, yHat, hsad_hat, hx_lim, hy_lim⟩ := alg1Op_tendsto_saddle hf_lsc
    (TauCeti.isProper_coe _) hsad0 (by norm_num [τ]) (by norm_num [σ]) hL_bd
    ⟨0, fun _ ↦ by norm_num [a]⟩ (by simp [a]) hgap halg
  have hxy_zero : xHat = 0 ∧ yHat = 0 := by
    have h1 := (hsad_hat.2.2 xHat (2 * xHat)).1; have h2 := (hsad_hat.2.2 (-yHat / 2) yHat).2
    simp only [lagrangian_apply, f, L, ContinuousLinearMap.id_apply, RCLike.inner_apply,
      conj_trivial, fenchelConjugate_sq_real, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at h1 h2
    have hyx : yHat = 2 * xHat := by nlinarith [sq_nonneg (yHat - 2 * xHat)]
    have hxy : xHat = -yHat / 2 := by nlinarith [sq_nonneg (xHat + yHat / 2)]
    exact ⟨by linarith, by linarith⟩
  rw [hxy_zero.1] at hx_lim; rw [hxy_zero.2] at hy_lim
  exact ⟨x, y, xBar, a, rfl, rfl, by simp [x, quadWitnessSeq, quadWitnessStep]; norm_num,
    by simp [y, quadWitnessSeq, quadWitnessStep], TauCeti.isProper_coe _, hf_lsc,
    TauCeti.isProper_coe _, convex_epigraph_sq_real, hf_lsc, hsad0, by norm_num [τ],
    by norm_num [σ], hL_bd, ⟨0, fun _ ↦ by norm_num [a]⟩, by simp [a], hgap, halg, hx_lim, hy_lim⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2601_07076

end
