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

public import Papers.arxiv_2601_07076.ProximalOperator

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Full Quadratic Primal-Dual Algorithm in the `\Phi_{lsc}^\mathbb{R}`-Setting

Full quadratic Lagrangian, KKT optimality equivalences via `primalSubdifferential` and `quadLift`,
literal and coupled operator-form `\Phi_{lsc}^\mathbb{R}`-Chambolle-Pock algorithms (Algorithm 2),
finite-sum Lagrangian lower bounds, and iterate boundedness (Theorem 4.1(i)–(ii)) for
Bednarczuk–Tran (`arXiv:2601.07076v1`, Section 4.1, lines 806–1046).

## Main declarations

* `Papers.arxiv_2601_07076.fullQuadLagrangian`,
  `Papers.arxiv_2601_07076.IsFullQuadSaddle`,
  `Papers.arxiv_2601_07076.isFullQuadSaddle_iff_mem_subdifferential`,
  `Papers.arxiv_2601_07076.isFullQuadSaddle_iff_quadLift_mem_subdifferential`: full quadratic
  Lagrangian and KKT saddle-point characterizations.
* `Papers.arxiv_2601_07076.IsAlg2Seq`, `Papers.arxiv_2601_07076.IsAlg2OpSeq`,
  `Papers.arxiv_2601_07076.IsAlg2OpSeq.toIsAlg2Seq`,
  `Papers.arxiv_2601_07076.IsAlg2OpSeq.isProper_primal`,
  `Papers.arxiv_2601_07076.isAlg2Seq_dual_mem_subdifferential`: literal and coupled Algorithm 2
  predicates and properties.
* `Papers.arxiv_2601_07076.alg2Op_step_lagrangian_le`,
  `Papers.arxiv_2601_07076.alg2Op_lagrangian_sum_le`,
  `Papers.arxiv_2601_07076.alg2Op_lagrangian_sum_toReal_le`,
  `Papers.arxiv_2601_07076.alg2Op_step_dissipation_sum_nonneg`,
  `Papers.arxiv_2601_07076.alg2Op_bounded`: Theorem 4.1 per-step, finite-sum, and boundedness
  theorems (see `FullQuadConvergence` for Theorem 4.1(iii) and the non-vacuity witness).

## Source correspondence

Read against `main_v2.tex` (`\label{sec: full lsc problem}`, lines
806–1046): `\label{prob: DCP L=Id}` (`fullQuadLagrangian`, `IsFullQuadSaddle`),
`\label{eq: kkt full lsc L=Id}` & line 839 (`isFullQuadSaddle_iff_mem_subdifferential`,
`isFullQuadSaddle_iff_quadLift_mem_subdifferential`), `\label{alg: lsc Chambolle-Pock full L=Id}` &
`\eqref{eq: alg2 update g*}`–`\eqref{eq: alg2 update f}` (`IsAlg2Seq`, `IsAlg2OpSeq`,
`IsAlg2OpSeq.toIsAlg2Seq`, `IsAlg2OpSeq.isProper_primal`, `isAlg2Seq_dual_mem_subdifferential`),
and `\label{thm: pd full lsc prox convergence}` (`alg2Op_lagrangian_sum_le`,
`alg2Op_lagrangian_sum_toReal_le`, `alg2Op_bounded`).

## Formalization Notes

1. **Dual step typo and proximal sign** (lines 851, 865): Line 851 prints `g^*_\Phi(y)` inside
   `\arg\min_{\phi \in \Phi_{lsc}^\mathbb{R}}`, and line 865 prints
   `\mathrm{prox}_{\tau g^*_\Phi}(\phi_n - \tau(2\bar{x}_n - \bar{x}_{n-1}))` instead of
   `+\tau(2\bar{x}_n - \bar{x}_{n-1})`, matching `\eqref{eq: alg2 update g*}` and line 908.
2. **Initial index `n = 0`** (lines 845, 885, 933): `Nat.casesOn n (x 0) x` realizes `x_{-1} = x_0`.
3. **Theorem 4.1(iii) boundedness condition** (lines 892, 895): Nonnegativity of
   `1 - \sqrt{\sigma\tau} + 2\sigma\bar{a}_n - \sqrt{\sigma\tau}(\|x_n\| + \|x_{n+1}\|)^2`
   suffices for `alg2Op_bounded`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2601_07076

/-! ### Full quadratic Lagrangian, saddle points, and KKT equivalences -/

section FullQuadSaddlePoint

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The full quadratic Lagrangian `L(x, φ) = f x + quadEval φ x - quadConjugate g φ` for
`f, g : X → EReal`, `x : X`, and `φ : WithLp 2 (ℝ × X)`. -/
@[expose] def fullQuadLagrangian (f g : X → EReal) (x : X) (φ : WithLp 2 (ℝ × X)) : EReal :=
  f x + (quadEval φ x : EReal) - quadConjugate g φ

theorem fullQuadLagrangian_def (f g : X → EReal) :
    fullQuadLagrangian f g =
      fun x φ ↦ f x + (quadEval φ x : EReal) - quadConjugate g φ := rfl

@[simp, grind =]
theorem fullQuadLagrangian_apply (f g : X → EReal) (x : X) (φ : WithLp 2 (ℝ × X)) :
    fullQuadLagrangian f g x φ = f x + (quadEval φ x : EReal) - quadConjugate g φ := rfl

/-- Saddle-point predicate for `fullQuadLagrangian f g`: `f xHat ≠ ⊤`, `quadConjugate g φHat ≠ ⊤`,
and `fullQuadLagrangian f g xHat φ ≤ fullQuadLagrangian f g xHat φHat ≤
fullQuadLagrangian f g x φHat` for all `(x, φ)`. -/
def IsFullQuadSaddle (f g : X → EReal) (xHat : X) (φHat : WithLp 2 (ℝ × X)) : Prop :=
  f xHat ≠ ⊤ ∧ quadConjugate g φHat ≠ ⊤ ∧
    ∀ (x : X) (φ : WithLp 2 (ℝ × X)),
      fullQuadLagrangian f g xHat φ ≤ fullQuadLagrangian f g xHat φHat ∧
        fullQuadLagrangian f g xHat φHat ≤ fullQuadLagrangian f g x φHat

theorem isFullQuadSaddle_def (f g : X → EReal) (xHat : X) (φHat : WithLp 2 (ℝ × X)) :
    IsFullQuadSaddle f g xHat φHat ↔ f xHat ≠ ⊤ ∧ quadConjugate g φHat ≠ ⊤ ∧
      ∀ (x : X) (φ : WithLp 2 (ℝ × X)),
        fullQuadLagrangian f g xHat φ ≤ fullQuadLagrangian f g xHat φHat ∧
          fullQuadLagrangian f g xHat φHat ≤ fullQuadLagrangian f g x φHat := Iff.rfl

@[simp, grind =]
theorem isFullQuadSaddle_iff {f g : X → EReal} {xHat : X} {φHat : WithLp 2 (ℝ × X)} :
    IsFullQuadSaddle f g xHat φHat ↔ f xHat ≠ ⊤ ∧ quadConjugate g φHat ≠ ⊤ ∧
      ∀ (x : X) (φ : WithLp 2 (ℝ × X)),
        fullQuadLagrangian f g xHat φ ≤ fullQuadLagrangian f g xHat φHat ∧
          fullQuadLagrangian f g xHat φHat ≤ fullQuadLagrangian f g x φHat := Iff.rfl

/-- Properness of `quadConjugate g` from properness of `g` and finiteness at a point. -/
theorem isProper_quadConjugate_of_ne_top {g : X → EReal} (hg : TauCeti.IsProper g)
    {φ₀ : WithLp 2 (ℝ × X)} (hφ₀ : quadConjugate g φ₀ ≠ ⊤) :
    TauCeti.IsProper (quadConjugate g) :=
  TauCeti.isProper_iff.2
    ⟨fun φ ↦ quadConjugate_ne_bot hg.exists_ne_top.choose_spec φ, φ₀, hφ₀⟩

private lemma fullQuadLagrangian_eq_coe {f g : X → EReal}
    (hbot_f : ∀ z, f z ≠ ⊥) (hbot_gStar : ∀ ψ, quadConjugate g ψ ≠ ⊥)
    {u : X} {ψ : WithLp 2 (ℝ × X)} (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) :
    fullQuadLagrangian f g u ψ =
      (((f u).toReal + quadEval ψ u - (quadConjugate g ψ).toReal : ℝ) : EReal) := by
  simp only [fullQuadLagrangian_apply]
  conv_lhs => rw [← EReal.coe_toReal hu (hbot_f u), ← EReal.coe_toReal hψ (hbot_gStar ψ)]
  rw [← EReal.coe_add, ← EReal.coe_sub]

private lemma isFullQuadSaddle_dual_subdiff_iff {f g : X → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    {xHat : X} (hxHat : f xHat ≠ ⊤) {φHat : WithLp 2 (ℝ × X)} :
    (quadConjugate g φHat ≠ ⊤ ∧
        ∀ φ : WithLp 2 (ℝ × X),
          fullQuadLagrangian f g xHat φ ≤ fullQuadLagrangian f g xHat φHat) ↔
      xHat ∈ primalSubdifferential (quadConjugate g) φHat := by
  have hg_bot : ∀ φ : WithLp 2 (ℝ × X), quadConjugate g φ ≠ ⊥ :=
    fun φ ↦ quadConjugate_ne_bot hg.exists_ne_top.choose_spec φ
  constructor
  · rintro ⟨hφHat_top, hφ_le⟩
    refine mem_primalSubdifferential_iff.2 ⟨hg_bot φHat, hφHat_top, fun φ ↦ ?_⟩
    rcases eq_or_ne (quadConjugate g φ) ⊤ with hφ_top | hφ_top
    · rw [hφ_top]; exact le_top
    · have hle := hφ_le φ
      rw [fullQuadLagrangian_eq_coe hf.ne_bot hg_bot hxHat hφ_top,
        fullQuadLagrangian_eq_coe hf.ne_bot hg_bot hxHat hφHat_top, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_toReal hφHat_top (hg_bot φHat), ← EReal.coe_toReal hφ_top (hg_bot φ),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · intro hsub
    refine ⟨hsub.2.1, fun φ ↦ ?_⟩
    rcases eq_or_ne (quadConjugate g φ) ⊤ with hφ_top | hφ_top
    · simp only [fullQuadLagrangian_apply]; rw [hφ_top, EReal.sub_top]; exact bot_le
    · have hto := hsub.2.2 φ
      rw [← EReal.coe_toReal hsub.2.1 (hg_bot φHat), ← EReal.coe_toReal hφ_top (hg_bot φ),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hto
      rw [fullQuadLagrangian_eq_coe hf.ne_bot hg_bot hxHat hφ_top,
        fullQuadLagrangian_eq_coe hf.ne_bot hg_bot hxHat hsub.2.1, EReal.coe_le_coe_iff]
      linarith

/-- KKT subdifferential characterization: for proper `f` and `g`,
`(xHat, φHat)` is a saddle point of `fullQuadLagrangian f g` iff
`xHat ∈ primalSubdifferential (quadConjugate g) φHat` and `-φHat ∈ quadSubdifferential f xHat`. -/
theorem isFullQuadSaddle_iff_mem_subdifferential {f g : X → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    {xHat : X} {φHat : WithLp 2 (ℝ × X)} :
    IsFullQuadSaddle f g xHat φHat ↔
      xHat ∈ primalSubdifferential (quadConjugate g) φHat ∧
        -φHat ∈ quadSubdifferential f xHat := by
  have hg_bot : ∀ φ : WithLp 2 (ℝ × X), quadConjugate g φ ≠ ⊥ :=
    fun φ ↦ quadConjugate_ne_bot hg.exists_ne_top.choose_spec φ
  constructor
  · intro hsad
    refine ⟨(isFullQuadSaddle_dual_subdiff_iff hf hg hsad.1).1
        ⟨hsad.2.1, fun φ ↦ (hsad.2.2 xHat φ).1⟩,
      (mem_quadSubdifferential_iff_forall_toReal_add_le hf.ne_bot hsad.1).2 fun x hx_top ↦ ?_⟩
    have hle := (hsad.2.2 x φHat).2
    rw [fullQuadLagrangian_eq_coe hf.ne_bot hg_bot hsad.1 hsad.2.1,
      fullQuadLagrangian_eq_coe hf.ne_bot hg_bot hx_top hsad.2.1, EReal.coe_le_coe_iff] at hle
    rw [quadEval_neg, quadEval_neg]
    linarith
  · rintro ⟨hdual, hprimal⟩
    obtain ⟨hφHat_top, hleft⟩ := (isFullQuadSaddle_dual_subdiff_iff hf hg hprimal.2.1).2 hdual
    refine ⟨hprimal.2.1, hφHat_top, fun x φ ↦ ⟨hleft φ, ?_⟩⟩
    rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
    · simp only [fullQuadLagrangian_apply]
      rw [hx_top, EReal.top_add_coe, EReal.top_sub hφHat_top]
      exact le_top
    · have hto := (mem_quadSubdifferential_iff_forall_toReal_add_le hf.ne_bot hprimal.2.1).1
        hprimal x hx_top
      rw [quadEval_neg, quadEval_neg] at hto
      rw [fullQuadLagrangian_eq_coe hf.ne_bot hg_bot hprimal.2.1 hφHat_top,
        fullQuadLagrangian_eq_coe hf.ne_bot hg_bot hx_top hφHat_top, EReal.coe_le_coe_iff]
      linarith

/-- Hilbert-space KKT characterization (line 839): for proper `f` and `g`, `(xHat, φHat)` is a
saddle point of `fullQuadLagrangian f g` iff `quadLift xHat = (-‖xHat‖ ^ 2, xHat)` lies in the
convex subdifferential of `quadConjugate g` at `φHat` and `-φHat ∈ quadSubdifferential f xHat`. -/
theorem isFullQuadSaddle_iff_quadLift_mem_subdifferential {f g : X → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    {xHat : X} {φHat : WithLp 2 (ℝ × X)} :
    IsFullQuadSaddle f g xHat φHat ↔
      quadLift xHat ∈
        TauCeti.subdifferential (innerₗ (WithLp 2 (ℝ × X))) (quadConjugate g) φHat ∧
        -φHat ∈ quadSubdifferential f xHat :=
  (isFullQuadSaddle_iff_mem_subdifferential hf hg).trans
    (and_congr_left' mem_primalSubdifferential_iff_quadLift_mem_subdifferential)

end FullQuadSaddlePoint

/-! ### Algorithm 2 predicates: literal `argmin` and coupled operator form -/

section Alg2Defs

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Literal Algorithm 2 sequence predicate:
dual proximal `argmin` update on `quadConjugate g` along `2 • quadLift (x n) - quadLift (x_{n-1})`
(with `x_{-1} = x_0` via `Nat.casesOn n (x 0) x`), admissibility `-1 ≤ 2 * σ * aBar n` for
`J_σ(x_n)`, and literal primal `argmin` update with `φ_{n+1}` and quadratic penalty
`((2 * σ)⁻¹ + aBar n) * ‖z - x n‖ ^ 2`. -/
def IsAlg2Seq (f g : X → EReal) (τ σ : ℝ)
    (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X)) (aBar : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
    ((((2 * τ)⁻¹ * ‖z - φ n - τ • ((2 : ℝ) • quadLift (x n) -
      quadLift (Nat.casesOn n (x 0) x))‖ ^ 2 : ℝ) : EReal))) Set.univ (φ (n + 1))) ∧
  (∀ n : ℕ, -1 ≤ 2 * σ * aBar n) ∧
  (∀ n : ℕ, IsMinOn (fun z : X ↦ f z + (quadEval (φ (n + 1)) z : EReal) +
    ((((2 * σ)⁻¹ + aBar n) * ‖z - x n‖ ^ 2 : ℝ) : EReal)) Set.univ (x (n + 1)))

theorem isAlg2Seq_def (f g : X → EReal) (τ σ : ℝ) (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X))
    (aBar : ℕ → ℝ) : IsAlg2Seq f g τ σ x φ aBar ↔
      (∀ n : ℕ, IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
        ((((2 * τ)⁻¹ * ‖z - φ n - τ • ((2 : ℝ) • quadLift (x n) -
          quadLift (Nat.casesOn n (x 0) x))‖ ^ 2 : ℝ) : EReal))) Set.univ (φ (n + 1))) ∧
      (∀ n : ℕ, -1 ≤ 2 * σ * aBar n) ∧
      (∀ n : ℕ, IsMinOn (fun z : X ↦ f z + (quadEval (φ (n + 1)) z : EReal) +
        ((((2 * σ)⁻¹ + aBar n) * ‖z - x n‖ ^ 2 : ℝ) : EReal)) Set.univ (x (n + 1))) := Iff.rfl

@[simp, grind =]
theorem isAlg2Seq_iff {f g : X → EReal} {τ σ : ℝ} {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)}
    {aBar : ℕ → ℝ} : IsAlg2Seq f g τ σ x φ aBar ↔
      (∀ n : ℕ, IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
        ((((2 * τ)⁻¹ * ‖z - φ n - τ • ((2 : ℝ) • quadLift (x n) -
          quadLift (Nat.casesOn n (x 0) x))‖ ^ 2 : ℝ) : EReal))) Set.univ (φ (n + 1))) ∧
      (∀ n : ℕ, -1 ≤ 2 * σ * aBar n) ∧
      (∀ n : ℕ, IsMinOn (fun z : X ↦ f z + (quadEval (φ (n + 1)) z : EReal) +
        ((((2 * σ)⁻¹ + aBar n) * ‖z - x n‖ ^ 2 : ℝ) : EReal)) Set.univ (x (n + 1))) := Iff.rfl

/-- Coupled operator-form Algorithm 2 (`\eqref{eq: alg2 update g*}`–`\eqref{eq: alg2 update f}`)
sequence predicate: replaces the uncoupled primal `argmin` with
`(aBar n, (σ⁻¹ + 2 * aBar n) • x n) - (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1)) -
φ (n + 1) ∈ quadSubdifferential f (x (n + 1))`. -/
def IsAlg2OpSeq (f g : X → EReal) (τ σ : ℝ)
    (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X)) (aBar : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
    ((((2 * τ)⁻¹ * ‖z - φ n - τ • ((2 : ℝ) • quadLift (x n) -
      quadLift (Nat.casesOn n (x 0) x))‖ ^ 2 : ℝ) : EReal))) Set.univ (φ (n + 1))) ∧
  (∀ n : ℕ, -1 ≤ 2 * σ * aBar n) ∧
  (∀ n : ℕ, WithLp.toLp 2 (aBar n, (σ⁻¹ + 2 * aBar n) • x n) -
    WithLp.toLp 2 (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1)) - φ (n + 1) ∈
    quadSubdifferential f (x (n + 1)))

theorem isAlg2OpSeq_def (f g : X → EReal) (τ σ : ℝ) (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X))
    (aBar : ℕ → ℝ) : IsAlg2OpSeq f g τ σ x φ aBar ↔
      (∀ n : ℕ, IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
        ((((2 * τ)⁻¹ * ‖z - φ n - τ • ((2 : ℝ) • quadLift (x n) -
          quadLift (Nat.casesOn n (x 0) x))‖ ^ 2 : ℝ) : EReal))) Set.univ (φ (n + 1))) ∧
      (∀ n : ℕ, -1 ≤ 2 * σ * aBar n) ∧
      (∀ n : ℕ, WithLp.toLp 2 (aBar n, (σ⁻¹ + 2 * aBar n) • x n) -
        WithLp.toLp 2 (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1)) - φ (n + 1) ∈
        quadSubdifferential f (x (n + 1))) := Iff.rfl

@[simp, grind =]
theorem isAlg2OpSeq_iff {f g : X → EReal} {τ σ : ℝ} {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)}
    {aBar : ℕ → ℝ} : IsAlg2OpSeq f g τ σ x φ aBar ↔
      (∀ n : ℕ, IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
        ((((2 * τ)⁻¹ * ‖z - φ n - τ • ((2 : ℝ) • quadLift (x n) -
          quadLift (Nat.casesOn n (x 0) x))‖ ^ 2 : ℝ) : EReal))) Set.univ (φ (n + 1))) ∧
      (∀ n : ℕ, -1 ≤ 2 * σ * aBar n) ∧
      (∀ n : ℕ, WithLp.toLp 2 (aBar n, (σ⁻¹ + 2 * aBar n) • x n) -
        WithLp.toLp 2 (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1)) - φ (n + 1) ∈
        quadSubdifferential f (x (n + 1))) := Iff.rfl

/-- Nonnegativity of `(2 * σ)⁻¹ + c` under the admissibility condition `-1 ≤ 2 * σ * c`. -/
theorem inv_two_mul_add_nonneg {σ c : ℝ} (hσ : 0 < σ) (hc : -1 ≤ 2 * σ * c) :
    0 ≤ (2 * σ)⁻¹ + c := by
  rw [show (2 * σ)⁻¹ + c = (1 + 2 * σ * c) / (2 * σ) by field_simp [hσ.ne']]
  exact div_nonneg (by linarith) (by positivity)

/-- Any sequence satisfying the coupled operator-form update `IsAlg2OpSeq` with `0 < σ` also
satisfies the literal `argmin` update `IsAlg2Seq`. -/
theorem IsAlg2OpSeq.toIsAlg2Seq {f g : X → EReal} {τ σ : ℝ}
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) (hσ : 0 < σ) :
    IsAlg2Seq f g τ σ x φ aBar := by
  refine ⟨halg.1, halg.2.1, fun n ↦ isMinOn_univ_iff.2 fun z ↦ ?_⟩
  let ξ : ℕ → WithLp 2 (ℝ × X) := fun k ↦ WithLp.toLp 2 (aBar k, (σ⁻¹ + 2 * aBar k) • x k)
  have hsub_add : ξ n - ξ (n + 1) ∈
      quadSubdifferential (fun w : X ↦ f w + (quadEval (φ (n + 1)) w : EReal)) (x (n + 1)) :=
    (mem_quadSubdifferential_add_quadEval_iff (φ (n + 1))).2 (halg.2.2 n)
  have hsub := (mem_quadSubdifferential_iff.1 hsub_add).2.2 z
  have hle : ((2 * σ)⁻¹ + aBar n) * (‖x (n + 1) - x n‖ ^ 2 - ‖z - x n‖ ^ 2) ≤
      quadEval (ξ n - ξ (n + 1)) z - quadEval (ξ n - ξ (n + 1)) (x (n + 1)) := by
    rw [quadEval_duality_sub_eq (γ := σ) (x₀ := x n) (x := x (n + 1)) (z := z) rfl rfl]
    linarith [mul_nonneg (inv_two_mul_add_nonneg hσ (halg.2.1 (n + 1)))
      (sq_nonneg ‖z - x (n + 1)‖)]
  have h2 := add_le_add_left ((add_le_add_right (EReal.coe_le_coe_iff.2 hle)
    (f (x (n + 1)) + (quadEval (φ (n + 1)) (x (n + 1)) : EReal))).trans hsub)
    ((((2 * σ)⁻¹ + aBar n) * ‖z - x n‖ ^ 2 : ℝ) : EReal)
  rw [add_assoc, ← EReal.coe_add] at h2
  simpa only [show ((2 * σ)⁻¹ + aBar n) * (‖x (n + 1) - x n‖ ^ 2 - ‖z - x n‖ ^ 2) +
      ((2 * σ)⁻¹ + aBar n) * ‖z - x n‖ ^ 2 = ((2 * σ)⁻¹ + aBar n) * ‖x (n + 1) - x n‖ ^ 2 by ring]
    using h2

/-- Any coupled operator-form Algorithm 2 sequence forces `f` to be proper. -/
theorem IsAlg2OpSeq.isProper_primal {f g : X → EReal} {τ σ : ℝ}
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) : TauCeti.IsProper f :=
  let h0 := mem_quadSubdifferential_iff.1 (halg.2.2 0)
  TauCeti.isProper_iff.2 ⟨fun z hbot ↦ by
    have hle := h0.2.2 z
    rw [hbot, le_bot_iff, EReal.add_eq_bot_iff] at hle
    exact hle.elim h0.1 (EReal.coe_ne_bot _), x 1, h0.2.1⟩

/-- Subdifferential inclusion corresponding to the dual proximal minimization step on
`quadConjugate g`. -/
theorem quadConjugate_isMinOn_mem_subdifferential {g : X → EReal} {τ : ℝ}
    (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ)
    {φ₀ φ₁ w : WithLp 2 (ℝ × X)}
    (hmin : IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
        ((((2 * τ)⁻¹ * ‖z - φ₀ - τ • w‖ ^ 2 : ℝ) : EReal))) Set.univ φ₁) :
    τ⁻¹ • (φ₀ - φ₁) + w ∈
      TauCeti.subdifferential (innerₗ (WithLp 2 (ℝ × X))) (quadConjugate g) φ₁ := by
  let τnn : ℝ≥0 := ⟨τ, hτ.le⟩
  let c : WithLp 2 (ℝ × X) := φ₀ + τ • w
  have hres : φ₁ ∈ TauCeti.moreauYosidaResolvent (quadConjugate g) τnn c := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
    have hnorm (u : WithLp 2 (ℝ × X)) : ((edist c u ^ 2 / (2 * (τnn : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
        ((((2 * τ)⁻¹ * ‖u - φ₀ - τ • w‖ ^ 2 : ℝ) : EReal)) := by
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (hτ : 0 < τnn), dist_eq_norm, norm_sub_rev]
      congr 1; simp only [c, sub_add_eq_sub_sub, div_eq_inv_mul]; rfl
    rw [hnorm φ₁, hnorm z]; exact isMinOn_univ_iff.1 hmin z
  have hsub := (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hgStar
    (convex_epigraph_quadConjugate g) hτ).1 hres
  rwa [show (τnn : ℝ)⁻¹ • (c - φ₁) = τ⁻¹ • (φ₀ - φ₁) + w by
    simp only [c]; rw [show (τnn : ℝ) = τ from rfl,
      show φ₀ + τ • w - φ₁ = (φ₀ - φ₁) + τ • w by abel, smul_add,
      inv_smul_smul₀ hτ.ne']] at hsub

/-- Dual subdifferential inclusion (`\eqref{eq: alg2 update g*}`) for any sequence satisfying
`IsAlg2Seq` when `quadConjugate g` is proper and `0 < τ`. -/
theorem isAlg2Seq_dual_mem_subdifferential {f g : X → EReal} {τ σ : ℝ}
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ)
    (halg : IsAlg2Seq f g τ σ x φ aBar) (n : ℕ) :
    τ⁻¹ • (φ n - φ (n + 1)) +
        ((2 : ℝ) • quadLift (x n) - quadLift (Nat.casesOn n (x 0) x)) ∈
      TauCeti.subdifferential (innerₗ (WithLp 2 (ℝ × X))) (quadConjugate g) (φ (n + 1)) :=
  quadConjugate_isMinOn_mem_subdifferential hgStar hτ (halg.1 n)

end Alg2Defs

/-! ### Convergence analysis for Algorithm 2 (Theorem 4.1) -/

private lemma young_inner_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ τ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (u v : E) :
    -(Real.sqrt (σ * τ) / (2 * τ) * ‖v‖ ^ 2 + Real.sqrt (σ * τ) / (2 * σ) * ‖u‖ ^ 2) ≤
      ⟪u, v⟫_ℝ := by
  have hid : Real.sqrt (σ * τ) / 2 * (‖v‖ / Real.sqrt τ - ‖u‖ / Real.sqrt σ) ^ 2 =
      Real.sqrt (σ * τ) / (2 * τ) * ‖v‖ ^ 2 + Real.sqrt (σ * τ) / (2 * σ) * ‖u‖ ^ 2 -
        ‖u‖ * ‖v‖ := by
    rw [Real.sqrt_mul hσ.le τ, sub_sq, div_pow, div_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hσ.le]
    field_simp [hτ.ne', hσ.ne']; ring
  linarith [(abs_le.1 (abs_real_inner_le_norm u v)).1,
    show 0 ≤ Real.sqrt (σ * τ) / 2 * (‖v‖ / Real.sqrt τ - ‖u‖ / Real.sqrt σ) ^ 2 by positivity]

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∑ i ∈ s, (u i : EReal)) = ((∑ i ∈ s, u i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma fullQuadLagrangian_sub_eq_toReal {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f g : X → EReal}
    (hbot_f : ∀ z, f z ≠ ⊥) (hbot_gStar : ∀ ψ, quadConjugate g ψ ≠ ⊥)
    {u w : X} {ψ η : WithLp 2 (ℝ × X)} (hu : f u ≠ ⊤) (hw : f w ≠ ⊤)
    (hψ : quadConjugate g ψ ≠ ⊤) (hη : quadConjugate g η ≠ ⊤) :
    fullQuadLagrangian f g u η - fullQuadLagrangian f g w ψ =
      (((fullQuadLagrangian f g u η).toReal -
        (fullQuadLagrangian f g w ψ).toReal : ℝ) : EReal) := by
  rw [fullQuadLagrangian_eq_coe hbot_f hbot_gStar hu hη,
    fullQuadLagrangian_eq_coe hbot_f hbot_gStar hw hψ, EReal.toReal_coe, EReal.toReal_coe,
    ← EReal.coe_sub]

private lemma fullQuadLagrangian_sub_eq_top {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f g : X → EReal}
    (hbot_f : ∀ z, f z ≠ ⊥) (hbot_gStar : ∀ ψ, quadConjugate g ψ ≠ ⊥)
    {u w : X} {ψ η : WithLp 2 (ℝ × X)} (hw : f w ≠ ⊤) (hη : quadConjugate g η ≠ ⊤)
    (hinf : f u = ⊤ ∨ quadConjugate g ψ = ⊤) :
    fullQuadLagrangian f g u η - fullQuadLagrangian f g w ψ = ⊤ := by
  simp only [fullQuadLagrangian_apply]
  have hη_c : quadConjugate g η = ((quadConjugate g η).toReal : EReal) :=
    (EReal.coe_toReal hη (hbot_gStar η)).symm
  have hw_c : f w = ((f w).toReal : EReal) := (EReal.coe_toReal hw (hbot_f w)).symm
  rcases hinf with hu | hψ
  · rw [hu, EReal.top_add_coe, hη_c, EReal.top_sub_coe]
    rcases eq_or_ne (quadConjugate g ψ) ⊤ with hψ' | hψ'
    · rw [hψ', EReal.sub_top, EReal.top_sub_bot]
    · conv_lhs => rhs; rhs; rw [← EReal.coe_toReal hψ' (hbot_gStar ψ)]
      rw [hw_c, ← EReal.coe_add, ← EReal.coe_sub, EReal.top_sub_coe]
  · rw [hw_c, hψ, ← EReal.coe_add, EReal.sub_top]
    rcases eq_or_ne (f u) ⊤ with hu' | hu'
    · rw [hu', EReal.top_add_coe, hη_c, EReal.top_sub_coe, EReal.top_sub_bot]
    · conv_lhs => lhs; lhs; rw [← EReal.coe_toReal hu' (hbot_f u)]
      rw [hη_c, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_sub_bot]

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

/-- Under `0 < τ`, `0 < σ`, and `τ * σ < 1`, we have `√(σ * τ) < 1`. -/
theorem sqrt_mul_lt_one {σ τ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1) :
    Real.sqrt (σ * τ) < 1 :=
  lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [Real.sq_sqrt (by positivity)]; linarith)

private lemma quadEval_sub_apply_sub_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (η₁ η₂ : WithLp 2 (ℝ × X)) (y₁ y₂ : X) :
    quadEval (η₂ - η₁) y₂ - quadEval (η₂ - η₁) y₁ =
      ((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) * (‖y₂‖ ^ 2 - ‖y₁‖ ^ 2) +
        ⟪(WithLp.ofLp η₂).2 - (WithLp.ofLp η₁).2, y₂ - y₁⟫_ℝ := by
  simp only [quadEval_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    inner_sub_left, inner_sub_right]; ring

private lemma quadEval_coupling_lower_bound {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {σ τ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (η₁ η₂ : WithLp 2 (ℝ × X)) (y₁ y₂ : X) :
    Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) / Real.sqrt τ +
          (‖y₂‖ ^ 2 - ‖y₁‖ ^ 2) / Real.sqrt σ) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖η₁ - η₂‖ ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * (1 + (‖y₁‖ + ‖y₂‖) ^ 2) * ‖y₁ - y₂‖ ^ 2 ≤
      (2 * τ)⁻¹ * ‖η₁ - η₂‖ ^ 2 +
        (quadEval (η₂ - η₁) y₂ - quadEval (η₂ - η₁) y₁) := by
  have hnorm_L2 : ‖η₁ - η₂‖ ^ 2 =
      ((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) ^ 2 +
        ‖(WithLp.ofLp η₁).2 - (WithLp.ofLp η₂).2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]; rfl
  have hyoung := young_inner_bound hσ hτ ((WithLp.ofLp η₂).2 - (WithLp.ofLp η₁).2) (y₂ - y₁)
  rw [norm_sub_rev ((WithLp.ofLp η₂).2) ((WithLp.ofLp η₁).2), norm_sub_rev y₂ y₁,
    mul_comm τ σ] at hyoung
  have hsq_id : Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) / Real.sqrt τ +
        (‖y₂‖ ^ 2 - ‖y₁‖ ^ 2) / Real.sqrt σ) ^ 2 =
      Real.sqrt (σ * τ) / (2 * τ) * ((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) ^ 2 +
        ((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) * (‖y₂‖ ^ 2 - ‖y₁‖ ^ 2) +
        Real.sqrt (σ * τ) / (2 * σ) * (‖y₂‖ ^ 2 - ‖y₁‖ ^ 2) ^ 2 := by
    have hst : Real.sqrt (σ * τ) = Real.sqrt σ * Real.sqrt τ := Real.sqrt_mul hσ.le τ
    rw [add_sq, div_pow, div_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hσ.le, hst]
    field_simp [hτ.ne', hσ.ne']
  have hnorm_diff : (‖y₂‖ ^ 2 - ‖y₁‖ ^ 2) ^ 2 ≤ (‖y₁‖ + ‖y₂‖) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
    have habs : |‖y₂‖ - ‖y₁‖| ≤ ‖y₁ - y₂‖ := by
      rw [norm_sub_rev]; exact abs_norm_sub_norm_le y₂ y₁
    have hsq : (‖y₂‖ - ‖y₁‖) ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
      rw [← sq_abs (‖y₂‖ - ‖y₁‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (‖y₂‖ ^ 2 - ‖y₁‖ ^ 2) ^ 2 = (‖y₁‖ + ‖y₂‖) ^ 2 * (‖y₂‖ - ‖y₁‖) ^ 2 := by ring
      _ ≤ (‖y₁‖ + ‖y₂‖) ^ 2 * ‖y₁ - y₂‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left hnorm_diff
    (show 0 ≤ Real.sqrt (σ * τ) / (2 * σ) by positivity)
  have h2τ : (2 * τ)⁻¹ * (((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) ^ 2 +
      ‖(WithLp.ofLp η₁).2 - (WithLp.ofLp η₂).2‖ ^ 2) =
      (2 * τ)⁻¹ * ((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) ^ 2 +
        (2 * τ)⁻¹ * ‖(WithLp.ofLp η₁).2 - (WithLp.ofLp η₂).2‖ ^ 2 := by ring
  have h1m : (1 - Real.sqrt (σ * τ)) / (2 * τ) * (((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) ^ 2 +
      ‖(WithLp.ofLp η₁).2 - (WithLp.ofLp η₂).2‖ ^ 2) =
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖(WithLp.ofLp η₁).2 - (WithLp.ofLp η₂).2‖ ^ 2 := by ring
  have h5 : (2 * τ)⁻¹ * (((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) ^ 2 +
      ‖(WithLp.ofLp η₁).2 - (WithLp.ofLp η₂).2‖ ^ 2) -
      Real.sqrt (σ * τ) / (2 * τ) * ‖(WithLp.ofLp η₁).2 - (WithLp.ofLp η₂).2‖ ^ 2 =
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * (((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) ^ 2 +
        ‖(WithLp.ofLp η₁).2 - (WithLp.ofLp η₂).2‖ ^ 2) +
        Real.sqrt (σ * τ) / (2 * τ) * ((WithLp.ofLp η₁).1 - (WithLp.ofLp η₂).1) ^ 2 := by
    field_simp [hτ.ne']; ring
  have h6 : Real.sqrt (σ * τ) / (2 * σ) * (1 + (‖y₁‖ + ‖y₂‖) ^ 2) * ‖y₁ - y₂‖ ^ 2 =
      Real.sqrt (σ * τ) / (2 * σ) * ((‖y₁‖ + ‖y₂‖) ^ 2 * ‖y₁ - y₂‖ ^ 2) +
        Real.sqrt (σ * τ) / (2 * σ) * ‖y₁ - y₂‖ ^ 2 := by ring
  rw [quadEval_sub_apply_sub_eq, hnorm_L2]
  linarith

section StepAndSums

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {f g : X → EReal} {τ σ : ℝ} {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}

/-- Primal finiteness `f (x (n + 1)) ≠ ⊤` along `IsAlg2OpSeq`. -/
theorem alg2Op_primal_succ_ne_top (halg : IsAlg2OpSeq f g τ σ x φ aBar) (n : ℕ) :
    f (x (n + 1)) ≠ ⊤ := (mem_quadSubdifferential_iff.1 (halg.2.2 n)).2.1

/-- Dual finiteness `quadConjugate g (φ (n + 1)) ≠ ⊤` along `IsAlg2OpSeq`. -/
theorem alg2Op_dual_succ_ne_top (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ)
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) (n : ℕ) : quadConjugate g (φ (n + 1)) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ (WithLp 2 (ℝ × X)))
    (quadConjugate_isMinOn_mem_subdifferential hgStar hτ (halg.1 n))

private lemma alg2Op_step_lagrangian_toReal_le (hf : TauCeti.IsProper f)
    (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ) {n : ℕ}
    (hdual_n : IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
      ((((2 * τ)⁻¹ * ‖z - φ n - τ • ((2 : ℝ) • quadLift (x n) -
        quadLift (Nat.casesOn n (x 0) x))‖ ^ 2 : ℝ) : EReal))) Set.univ (φ (n + 1)))
    (hprimal_n : WithLp.toLp 2 (aBar n, (σ⁻¹ + 2 * aBar n) • x n) -
      WithLp.toLp 2 (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1)) - φ (n + 1) ∈
      quadSubdifferential f (x (n + 1)))
    {u : X} {ψ : WithLp 2 (ℝ × X)} (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) :
    ((2 * σ)⁻¹ + aBar (n + 1)) * ‖u - x (n + 1)‖ ^ 2 +
      ((2 * σ)⁻¹ + aBar n) * (‖x n - x (n + 1)‖ ^ 2 - ‖u - x n‖ ^ 2) +
      (2 * τ)⁻¹ * (‖ψ - φ (n + 1)‖ ^ 2 - ‖ψ - φ n‖ ^ 2 + ‖φ n - φ (n + 1)‖ ^ 2) +
      ((quadEval (φ (n + 1) - ψ) (x (n + 1)) - quadEval (φ (n + 1) - ψ) (x n)) -
        (quadEval (φ n - ψ) (x n) - quadEval (φ n - ψ) (Nat.casesOn n (x 0) x))) +
      (quadEval (φ (n + 1) - φ n) (Nat.casesOn n (x 0) x) -
        quadEval (φ (n + 1) - φ n) (x n)) ≤
      (fullQuadLagrangian f g u (φ (n + 1))).toReal -
        (fullQuadLagrangian f g (x (n + 1)) ψ).toReal := by
  have hdual_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (WithLp 2 (ℝ × X))) (quadConjugate_isMinOn_mem_subdifferential hgStar hτ hdual_n) hψ
  have hφ1_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (WithLp 2 (ℝ × X)))
    (quadConjugate_isMinOn_mem_subdifferential hgStar hτ hdual_n)
  have hx1_top := (mem_quadSubdifferential_iff.1 hprimal_n).2.1
  have hprimal_sub := (mem_quadSubdifferential_add_quadEval_iff (φ (n + 1))).2 hprimal_n
  have hprimal_ineq := (mem_quadSubdifferential_iff_forall_toReal_add_le (fun z hbot ↦
      (EReal.add_eq_bot_iff.1 hbot).elim (hf.ne_bot z) (EReal.coe_ne_bot _))
    (mem_quadSubdifferential_iff.1 hprimal_sub).2.1).1 hprimal_sub u (by
      rw [← EReal.coe_toReal hu (hf.ne_bot u), ← EReal.coe_add]; exact EReal.coe_ne_top _)
  have hadd_toReal {w : X} (hw : f w ≠ ⊤) :
      (f w + (quadEval (φ (n + 1)) w : EReal)).toReal = (f w).toReal + quadEval (φ (n + 1)) w := by
    conv_lhs => rw [← EReal.coe_toReal hw (hf.ne_bot w)]
    rw [← EReal.coe_add, EReal.toReal_coe]
  rw [hadd_toReal hx1_top, hadd_toReal hu, quadEval_duality_sub_eq (γ := σ) (x₀ := x n)
    (x := x (n + 1)) (z := u) (φ₀ := WithLp.toLp 2 (aBar n, (σ⁻¹ + 2 * aBar n) • x n))
    (φ := WithLp.toLp 2 (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1))) rfl rfl,
    norm_sub_rev (x (n + 1)) (x n)] at hprimal_ineq
  change (f (x (n + 1))).toReal + quadEval (φ (n + 1)) (x (n + 1)) +
      (((2 * σ)⁻¹ + aBar n) * (‖x n - x (n + 1)‖ ^ 2 - ‖u - x n‖ ^ 2) +
        ((2 * σ)⁻¹ + aBar (n + 1)) * ‖u - x (n + 1)‖ ^ 2) ≤
    (f u).toReal + quadEval (φ (n + 1)) u at hprimal_ineq
  rw [innerₗ_apply_apply, inner_add_right, real_inner_smul_right, inner_sub_right, inner_sub_right,
    real_inner_smul_right, ← inner_sub_right] at hdual_ineq
  simp only [← quadEval_eq_inner] at hdual_ineq
  have hdual_pol : τ⁻¹ * ⟪ψ - φ (n + 1), φ n - φ (n + 1)⟫_ℝ =
      (2 * τ)⁻¹ * (‖ψ - φ (n + 1)‖ ^ 2 + ‖φ n - φ (n + 1)‖ ^ 2 - ‖ψ - φ n‖ ^ 2) := by
    have h := norm_sub_sq_real (ψ - φ (n + 1)) (φ n - φ (n + 1))
    rw [show ψ - φ (n + 1) - (φ n - φ (n + 1)) = ψ - φ n by abel] at h
    rw [← (by linarith : 2 * ⟪ψ - φ (n + 1), φ n - φ (n + 1)⟫_ℝ =
      ‖ψ - φ (n + 1)‖ ^ 2 + ‖φ n - φ (n + 1)‖ ^ 2 - ‖ψ - φ n‖ ^ 2)]; field_simp [hτ.ne']
  have hcoup :
      (quadEval (φ (n + 1) - ψ) (x (n + 1)) - quadEval (φ (n + 1) - ψ) (x n)) -
        (quadEval (φ n - ψ) (x n) - quadEval (φ n - ψ) (Nat.casesOn n (x 0) x)) +
        (quadEval (φ (n + 1) - φ n) (Nat.casesOn n (x 0) x) -
          quadEval (φ (n + 1) - φ n) (x n)) =
      2 * quadEval (ψ - φ (n + 1)) (x n) - quadEval (ψ - φ (n + 1)) (Nat.casesOn n (x 0) x) +
        quadEval (φ (n + 1)) (x (n + 1)) - quadEval ψ (x (n + 1)) := by
    simp only [quadEval_sub]; ring
  rw [fullQuadLagrangian_eq_coe hf.ne_bot hgStar.ne_bot hu hφ1_top,
    fullQuadLagrangian_eq_coe hf.ne_bot hgStar.ne_bot hx1_top hψ,
    EReal.toReal_coe, EReal.toReal_coe]
  linarith [hcoup]

/-- Per-step Lagrangian inequality (`\eqref{eq: PD full lsc lagrange estimate}`) for `IsAlg2OpSeq`
when `quadConjugate g` is proper and `0 < τ`, `0 < σ`. -/
theorem alg2Op_step_lagrangian_le
    (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ) (_hσ : 0 < σ)
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) (u : X) (ψ : WithLp 2 (ℝ × X)) (n : ℕ) :
    ((((2 * σ)⁻¹ + aBar (n + 1)) * ‖u - x (n + 1)‖ ^ 2 +
        ((2 * σ)⁻¹ + aBar n) * (‖x n - x (n + 1)‖ ^ 2 - ‖u - x n‖ ^ 2) +
        (2 * τ)⁻¹ * (‖ψ - φ (n + 1)‖ ^ 2 - ‖ψ - φ n‖ ^ 2 + ‖φ n - φ (n + 1)‖ ^ 2) +
        ((quadEval (φ (n + 1) - ψ) (x (n + 1)) - quadEval (φ (n + 1) - ψ) (x n)) -
          (quadEval (φ n - ψ) (x n) - quadEval (φ n - ψ) (Nat.casesOn n (x 0) x))) +
        (quadEval (φ (n + 1) - φ n) (Nat.casesOn n (x 0) x) -
          quadEval (φ (n + 1) - φ n) (x n)) : ℝ) : EReal) ≤
      fullQuadLagrangian f g u (φ (n + 1)) - fullQuadLagrangian f g (x (n + 1)) ψ := by
  have hf := halg.isProper_primal
  by_cases hfin : f u ≠ ⊤ ∧ quadConjugate g ψ ≠ ⊤
  · rw [fullQuadLagrangian_sub_eq_toReal hf.ne_bot hgStar.ne_bot hfin.1
      (alg2Op_primal_succ_ne_top halg n) hfin.2 (alg2Op_dual_succ_ne_top hgStar hτ halg n),
      EReal.coe_le_coe_iff]
    exact alg2Op_step_lagrangian_toReal_le hf hgStar hτ (halg.1 n) (halg.2.2 n) hfin.1 hfin.2
  · rw [not_and_or, not_ne_iff, not_ne_iff] at hfin
    rw [fullQuadLagrangian_sub_eq_top hf.ne_bot hgStar.ne_bot
      (alg2Op_primal_succ_ne_top halg n) (alg2Op_dual_succ_ne_top hgStar hτ halg n) hfin]
    exact le_top

/-- Finite-interval `Finset.Ico m (N + 1)` real Lagrangian lower bound for Algorithm 2 steps. -/
theorem alg2Op_Ico_lagrangian_sum_toReal_le (hf : TauCeti.IsProper f)
    (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ) (hσ : 0 < σ)
    {m N : ℕ} (hm : m ≤ N)
    (hdual : ∀ i, m ≤ i → i ≤ N → IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
      ((((2 * τ)⁻¹ * ‖z - φ i - τ • ((2 : ℝ) • quadLift (x i) -
        quadLift (Nat.casesOn i (x 0) x))‖ ^ 2 : ℝ) : EReal))) Set.univ (φ (i + 1)))
    (hprimal : ∀ i, m ≤ i → i ≤ N → WithLp.toLp 2 (aBar i, (σ⁻¹ + 2 * aBar i) • x i) -
      WithLp.toLp 2 (aBar (i + 1), (σ⁻¹ + 2 * aBar (i + 1)) • x (i + 1)) - φ (i + 1) ∈
      quadSubdifferential f (x (i + 1)))
    {u : X} {ψ : WithLp 2 (ℝ × X)} (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) :
    ((2 * σ)⁻¹ + aBar (N + 1)) * ‖u - x (N + 1)‖ ^ 2 -
      ((2 * σ)⁻¹ + aBar m) * ‖u - x m‖ ^ 2 - (2 * τ)⁻¹ * ‖ψ - φ m‖ ^ 2 +
      Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
          (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖ψ - φ (N + 1)‖ ^ 2 +
      ∑ i ∈ Finset.Ico m (N + 1),
        (1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
          Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
          (‖x i - x (i + 1)‖ ^ 2 / (2 * σ)) +
      ∑ i ∈ Finset.Ico m N,
        (Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp (φ (i + 1))).1 - (WithLp.ofLp (φ (i + 2))).1) / Real.sqrt τ +
            (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) / Real.sqrt σ) ^ 2 +
          (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ (i + 1) - φ (i + 2)‖ ^ 2) +
      (2 * τ)⁻¹ * ‖φ m - φ (m + 1)‖ ^ 2 -
      (quadEval (φ m - ψ) (x m) - quadEval (φ m - ψ) (Nat.casesOn m (x 0) x)) +
      (quadEval (φ (m + 1) - φ m) (Nat.casesOn m (x 0) x) -
        quadEval (φ (m + 1) - φ m) (x m)) ≤
      ∑ i ∈ Finset.Ico m (N + 1),
        ((fullQuadLagrangian f g u (φ (i + 1))).toReal -
          (fullQuadLagrangian f g (x (i + 1)) ψ).toReal) := by
  have hsum := Finset.sum_le_sum fun n hn ↦
    alg2Op_step_lagrangian_toReal_le hf hgStar hτ
      (hdual n (Finset.mem_Ico.1 hn).1 (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hn).2))
      (hprimal n (Finset.mem_Ico.1 hn).1 (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hn).2)) hu hψ
  let Fx : ℕ → ℝ := fun k ↦ ((2 * σ)⁻¹ + aBar k) * ‖u - x k‖ ^ 2
  let Fφ : ℕ → ℝ := fun k ↦ (2 * τ)⁻¹ * ‖ψ - φ k‖ ^ 2
  let Δ : ℕ → ℝ := fun k ↦ quadEval (φ k - ψ) (x k) - quadEval (φ k - ψ) (Nat.casesOn k (x 0) x)
  let P : ℕ → ℝ := fun k ↦ ((2 * σ)⁻¹ + aBar k) * ‖x k - x (k + 1)‖ ^ 2
  let Q : ℕ → ℝ := fun k ↦ (2 * τ)⁻¹ * ‖φ k - φ (k + 1)‖ ^ 2
  let E : ℕ → ℝ := fun k ↦
    quadEval (φ (k + 1) - φ k) (Nat.casesOn k (x 0) x) - quadEval (φ (k + 1) - φ k) (x k)
  have hrew : ∑ n ∈ Finset.Ico m (N + 1),
      (((2 * σ)⁻¹ + aBar (n + 1)) * ‖u - x (n + 1)‖ ^ 2 +
        ((2 * σ)⁻¹ + aBar n) * (‖x n - x (n + 1)‖ ^ 2 - ‖u - x n‖ ^ 2) +
        (2 * τ)⁻¹ * (‖ψ - φ (n + 1)‖ ^ 2 - ‖ψ - φ n‖ ^ 2 + ‖φ n - φ (n + 1)‖ ^ 2) +
        ((quadEval (φ (n + 1) - ψ) (x (n + 1)) - quadEval (φ (n + 1) - ψ) (x n)) -
          (quadEval (φ n - ψ) (x n) - quadEval (φ n - ψ) (Nat.casesOn n (x 0) x))) +
        (quadEval (φ (n + 1) - φ n) (Nat.casesOn n (x 0) x) -
          quadEval (φ (n + 1) - φ n) (x n))) =
      (Fx (N + 1) - Fx m) + (Fφ (N + 1) - Fφ m) + (Δ (N + 1) - Δ m) +
        (∑ n ∈ Finset.Ico m (N + 1), P n + ∑ n ∈ Finset.Ico m (N + 1), (Q n + E n)) := by
    rw [← sum_Ico_telescoping hm Fx, ← sum_Ico_telescoping hm Fφ, ← sum_Ico_telescoping hm Δ,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [Fx, Fφ, Δ, P, Q, E]
    change _ = _ + ((quadEval (φ (n + 1) - ψ) (x (n + 1)) - quadEval (φ (n + 1) - ψ) (x n)) -
      (quadEval (φ n - ψ) (x n) - quadEval (φ n - ψ) (Nat.casesOn n (x 0) x))) + _
    ring
  rw [hrew, Finset.sum_Ico_succ_top hm (f := P), sum_Ico_succ_split hm (fun n ↦ Q n + E n)] at hsum
  have hcoup_top := quadEval_coupling_lower_bound hτ hσ ψ (φ (N + 1)) (x N) (x (N + 1))
  have hcoup_sum : ∑ i ∈ Finset.Ico m N,
      (Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp (φ (i + 1))).1 - (WithLp.ofLp (φ (i + 2))).1) / Real.sqrt τ +
          (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) / Real.sqrt σ) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ (i + 1) - φ (i + 2)‖ ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * (1 + (‖x (i + 1)‖ + ‖x i‖) ^ 2) *
          ‖x (i + 1) - x i‖ ^ 2) ≤
      ∑ i ∈ Finset.Ico m N, (Q (i + 1) + E (i + 1)) :=
    Finset.sum_le_sum fun i _ ↦ quadEval_coupling_lower_bound hτ hσ
      (φ (i + 1)) (φ (i + 2)) (x (i + 1)) (x i)
  have hP_comb : (∑ i ∈ Finset.Ico m N, P i) -
      ∑ i ∈ Finset.Ico m N, Real.sqrt (σ * τ) / (2 * σ) * (1 + (‖x (i + 1)‖ + ‖x i‖) ^ 2) *
        ‖x (i + 1) - x i‖ ^ 2 =
      ∑ i ∈ Finset.Ico m N,
        (1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
          Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
          (‖x i - x (i + 1)‖ ^ 2 / (2 * σ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [P]; rw [add_comm ‖x (i + 1)‖ ‖x i‖, norm_sub_rev (x (i + 1)) (x i)]
    field_simp [hσ.ne']; ring
  have hP_top : P N - Real.sqrt (σ * τ) / (2 * σ) * (1 + (‖x N‖ + ‖x (N + 1)‖) ^ 2) *
      ‖x N - x (N + 1)‖ ^ 2 =
      (1 - Real.sqrt (σ * τ) + 2 * σ * aBar N -
        Real.sqrt (σ * τ) * (‖x N‖ + ‖x (N + 1)‖) ^ 2) *
        (‖x N - x (N + 1)‖ ^ 2 / (2 * σ)) := by
    dsimp only [P]; field_simp [hσ.ne']; ring
  have hsum_split := Finset.sum_Ico_succ_top hm (f := fun i ↦
    (1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
      Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
      (‖x i - x (i + 1)‖ ^ 2 / (2 * σ)))
  have hsplit_sub : ∑ i ∈ Finset.Ico m N,
      (Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp (φ (i + 1))).1 - (WithLp.ofLp (φ (i + 2))).1) / Real.sqrt τ +
          (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) / Real.sqrt σ) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ (i + 1) - φ (i + 2)‖ ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * (1 + (‖x (i + 1)‖ + ‖x i‖) ^ 2) *
          ‖x (i + 1) - x i‖ ^ 2) =
      (∑ i ∈ Finset.Ico m N,
        (Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp (φ (i + 1))).1 - (WithLp.ofLp (φ (i + 2))).1) / Real.sqrt τ +
            (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) / Real.sqrt σ) ^ 2 +
          (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ (i + 1) - φ (i + 2)‖ ^ 2)) -
      ∑ i ∈ Finset.Ico m N,
        Real.sqrt (σ * τ) / (2 * σ) * (1 + (‖x (i + 1)‖ + ‖x i‖) ^ 2) *
          ‖x (i + 1) - x i‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
  have hΔ_top : Δ (N + 1) = quadEval (φ (N + 1) - ψ) (x (N + 1)) -
      quadEval (φ (N + 1) - ψ) (x N) := rfl
  dsimp only [Fx, Fφ, Δ, Q, E] at hsum hΔ_top ⊢
  linarith

/-- Finite-range `Finset.range (N + 1)` real Lagrangian lower bound for Algorithm 2 steps. -/
theorem alg2Op_range_lagrangian_sum_toReal_le (hf : TauCeti.IsProper f)
    (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ) (hσ : 0 < σ) (N : ℕ)
    (hdual : ∀ i ≤ N, IsMinOn (fun z : WithLp 2 (ℝ × X) ↦ quadConjugate g z +
      ((((2 * τ)⁻¹ * ‖z - φ i - τ • ((2 : ℝ) • quadLift (x i) -
        quadLift (Nat.casesOn i (x 0) x))‖ ^ 2 : ℝ) : EReal))) Set.univ (φ (i + 1)))
    (hprimal : ∀ i ≤ N, WithLp.toLp 2 (aBar i, (σ⁻¹ + 2 * aBar i) • x i) -
      WithLp.toLp 2 (aBar (i + 1), (σ⁻¹ + 2 * aBar (i + 1)) • x (i + 1)) - φ (i + 1) ∈
      quadSubdifferential f (x (i + 1)))
    {u : X} {ψ : WithLp 2 (ℝ × X)} (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) :
    ((2 * σ)⁻¹ + aBar (N + 1)) * ‖u - x (N + 1)‖ ^ 2 -
      ((2 * σ)⁻¹ + aBar 0) * ‖u - x 0‖ ^ 2 - (2 * τ)⁻¹ * ‖ψ - φ 0‖ ^ 2 +
      Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
          (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖ψ - φ (N + 1)‖ ^ 2 +
      ∑ i ∈ Finset.range (N + 1),
        ((1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
            Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
            (‖x i - x (i + 1)‖ ^ 2 / (2 * σ)) +
          Real.sqrt (σ * τ) / 2 *
            (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
              (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
          (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ i - φ (i + 1)‖ ^ 2) ≤
      ∑ i ∈ Finset.range (N + 1),
        ((fullQuadLagrangian f g u (φ (i + 1))).toReal -
          (fullQuadLagrangian f g (x (i + 1)) ψ).toReal) := by
  have hIco := alg2Op_Ico_lagrangian_sum_toReal_le hf hgStar hτ hσ (Nat.zero_le N)
    (fun i _ hi ↦ hdual i hi) (fun i _ hi ↦ hprimal i hi) hu hψ
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hIco
  simp only [Nat.zero_add, Nat.rec_zero] at hIco
  let Dφ : ℕ → ℝ := fun i ↦
    Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
        (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ i - φ (i + 1)‖ ^ 2
  have hDφ_split := Finset.sum_range_succ' Dφ N
  dsimp only [Dφ] at hDφ_split
  simp only [Nat.zero_add, Nat.rec_zero, sub_self, zero_div, add_zero,
    show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun _ ↦ rfl] at hDφ_split
  have hcoup0 :
      Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp (φ 0)).1 - (WithLp.ofLp (φ 1)).1) / Real.sqrt τ) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ 0 - φ 1‖ ^ 2 ≤
      (2 * τ)⁻¹ * ‖φ 0 - φ 1‖ ^ 2 +
        (quadEval (φ 1 - φ 0) (x 0) - quadEval (φ 1 - φ 0) (x 0)) := by
    have hb := quadEval_coupling_lower_bound hτ hσ (φ 0) (φ 1) (x 0) (x 0)
    simpa [sub_self, zero_div, add_zero, zero_pow two_ne_zero, mul_zero, sub_zero] using hb
  have hΔ0 : quadEval (φ 0 - ψ) (x 0) - quadEval (φ 0 - ψ) (x 0) = 0 := sub_self _
  have hE0 : quadEval (φ 1 - φ 0) (x 0) - quadEval (φ 1 - φ 0) (x 0) = 0 := sub_self _
  have hsum_eq : ∑ i ∈ Finset.range (N + 1),
      ((1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
          Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
          (‖x i - x (i + 1)‖ ^ 2 / (2 * σ)) +
        Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
            (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ i - φ (i + 1)‖ ^ 2) =
      (∑ i ∈ Finset.range (N + 1),
        (1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
          Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
          (‖x i - x (i + 1)‖ ^ 2 / (2 * σ))) +
        ∑ i ∈ Finset.range (N + 1), Dφ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Dφ]; ring
  rw [hsum_eq, hDφ_split]
  linarith

private lemma alg2Op_sum_lagrangian_sub_eq_toReal
    (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ)
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) {u : X} {ψ : WithLp 2 (ℝ × X)}
    (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1),
        (fullQuadLagrangian f g u (φ (i + 1)) - fullQuadLagrangian f g (x (i + 1)) ψ) =
      ((∑ i ∈ Finset.range (N + 1),
        ((fullQuadLagrangian f g u (φ (i + 1))).toReal -
          (fullQuadLagrangian f g (x (i + 1)) ψ).toReal) : ℝ) : EReal) := by
  have hf := halg.isProper_primal; rw [← coe_sum_ereal]
  exact Finset.sum_congr rfl fun i _ ↦ fullQuadLagrangian_sub_eq_toReal hf.ne_bot hgStar.ne_bot
    hu (alg2Op_primal_succ_ne_top halg i) hψ (alg2Op_dual_succ_ne_top hgStar hτ halg i)

/-- **Theorem 4.1(i)** (`\eqref{eq: full lsc lagrange summable final form}`, `EReal` form):
finite-sum Lagrangian lower bound for arbitrary `(u, ψ) : X × WithLp 2 (ℝ × X)` when
`quadConjugate g` is proper and `0 < τ`, `0 < σ` (with `x_{-1} = x_0` realized by
`Nat.casesOn i (x 0) x`). -/
theorem alg2Op_lagrangian_sum_le
    (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ) (hσ : 0 < σ)
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) (u : X) (ψ : WithLp 2 (ℝ × X)) (N : ℕ) :
    ((((2 * σ)⁻¹ + aBar (N + 1)) * ‖u - x (N + 1)‖ ^ 2 -
        ((2 * σ)⁻¹ + aBar 0) * ‖u - x 0‖ ^ 2 - (2 * τ)⁻¹ * ‖ψ - φ 0‖ ^ 2 +
        Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
            (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖ψ - φ (N + 1)‖ ^ 2 +
        ∑ i ∈ Finset.range (N + 1),
          ((1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
              Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
              (‖x i - x (i + 1)‖ ^ 2 / (2 * σ)) +
            Real.sqrt (σ * τ) / 2 *
              (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
                (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) /
                  Real.sqrt σ) ^ 2 +
            (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ i - φ (i + 1)‖ ^ 2) : ℝ) : EReal) ≤
      ∑ i ∈ Finset.range (N + 1),
        (fullQuadLagrangian f g u (φ (i + 1)) - fullQuadLagrangian f g (x (i + 1)) ψ) := by
  have hf := halg.isProper_primal
  by_cases hfin : f u ≠ ⊤ ∧ quadConjugate g ψ ≠ ⊤
  · rw [alg2Op_sum_lagrangian_sub_eq_toReal hgStar hτ halg hfin.1 hfin.2 N, EReal.coe_le_coe_iff]
    exact alg2Op_range_lagrangian_sum_toReal_le hf hgStar hτ hσ N
      (fun i _ ↦ halg.1 i) (fun i _ ↦ halg.2.2 i) hfin.1 hfin.2
  · rw [not_and_or, not_ne_iff, not_ne_iff] at hfin
    conv_rhs => rw [Finset.sum_congr rfl fun i _ ↦ fullQuadLagrangian_sub_eq_top hf.ne_bot
      hgStar.ne_bot (alg2Op_primal_succ_ne_top halg i)
      (alg2Op_dual_succ_ne_top hgStar hτ halg i) hfin, Finset.sum_range_succ,
      EReal.add_top_of_ne_bot (by
        have hne : ∀ m : ℕ, ∑ _i ∈ Finset.range m, (⊤ : EReal) ≠ ⊥ := fun m ↦ by
          induction m with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ]; exact EReal.add_ne_bot_iff.2 ⟨ih, by simp⟩
        exact hne N)]
    exact le_top

/-- **Theorem 4.1(i)** (real representative form): finite-sum Lagrangian lower bound at any
`(u, ψ)` with `f u ≠ ⊤` and `quadConjugate g ψ ≠ ⊤`, requiring only `TauCeti.IsProper g`. -/
theorem alg2Op_lagrangian_sum_toReal_le
    (hg : TauCeti.IsProper g) (hτ : 0 < τ) (hσ : 0 < σ)
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) {u : X} {ψ : WithLp 2 (ℝ × X)}
    (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) (N : ℕ) :
    ((2 * σ)⁻¹ + aBar (N + 1)) * ‖u - x (N + 1)‖ ^ 2 -
      ((2 * σ)⁻¹ + aBar 0) * ‖u - x 0‖ ^ 2 - (2 * τ)⁻¹ * ‖ψ - φ 0‖ ^ 2 +
      Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
          (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖ψ - φ (N + 1)‖ ^ 2 +
      ∑ i ∈ Finset.range (N + 1),
        ((1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
            Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
            (‖x i - x (i + 1)‖ ^ 2 / (2 * σ)) +
          Real.sqrt (σ * τ) / 2 *
            (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
              (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) /
                Real.sqrt σ) ^ 2 +
          (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ i - φ (i + 1)‖ ^ 2) ≤
      ∑ i ∈ Finset.range (N + 1),
        ((fullQuadLagrangian f g u (φ (i + 1))).toReal -
          (fullQuadLagrangian f g (x (i + 1)) ψ).toReal) := by
  have hgStar := isProper_quadConjugate_of_ne_top hg hψ
  have hE := alg2Op_lagrangian_sum_le hgStar hτ hσ halg u ψ N
  rwa [alg2Op_sum_lagrangian_sub_eq_toReal hgStar hτ halg hu hψ N, EReal.coe_le_coe_iff] at hE

/-- Nonpositivity of the real saddle-point Lagrangian gap at step `n + 1`. -/
theorem fullQuadLagrangian_saddle_gap_toReal_nonpos
    (hg : TauCeti.IsProper g) (hτ : 0 < τ) (halg : IsAlg2OpSeq f g τ σ x φ aBar)
    {xStar : X} {φStar : WithLp 2 (ℝ × X)} (hsad : IsFullQuadSaddle f g xStar φStar) (n : ℕ) :
    (fullQuadLagrangian f g xStar (φ (n + 1))).toReal -
      (fullQuadLagrangian f g (x (n + 1)) φStar).toReal ≤ 0 := by
  have hf := halg.isProper_primal; have hgStar := isProper_quadConjugate_of_ne_top hg hsad.2.1
  have h1 := fullQuadLagrangian_eq_coe hf.ne_bot hgStar.ne_bot hsad.1
    (alg2Op_dual_succ_ne_top hgStar hτ halg n)
  have h2 := fullQuadLagrangian_eq_coe hf.ne_bot hgStar.ne_bot
    (alg2Op_primal_succ_ne_top halg n) hsad.2.1
  have hle : fullQuadLagrangian f g xStar (φ (n + 1)) ≤
      fullQuadLagrangian f g (x (n + 1)) φStar :=
    (hsad.2.2 (x (n + 1)) (φ (n + 1))).1.trans (hsad.2.2 (x (n + 1)) (φ (n + 1))).2
  rw [h1, h2, EReal.coe_le_coe_iff] at hle
  rw [h1, h2, EReal.toReal_coe, EReal.toReal_coe]; linarith

omit [InnerProductSpace ℝ X] in
/-- Nonnegativity of the primal step dissipation coefficient under `ha`. -/
theorem step_coeff_nonneg_of_cond {σ τ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {u v : X} {a : ℝ}
    (ha : 1 + (‖u‖ + ‖v‖) ^ 2 ≤ (1 + 2 * σ * a) / Real.sqrt (σ * τ)) :
    0 ≤ 1 - Real.sqrt (σ * τ) + 2 * σ * a - Real.sqrt (σ * τ) * (‖u‖ + ‖v‖) ^ 2 := by
  have hmul := (le_div_iff₀ (show 0 < Real.sqrt (σ * τ) by positivity)).1 ha
  linarith [show (1 + (‖u‖ + ‖v‖) ^ 2) * Real.sqrt (σ * τ) =
    Real.sqrt (σ * τ) + Real.sqrt (σ * τ) * (‖u‖ + ‖v‖) ^ 2 by ring]

omit [InnerProductSpace ℝ X] in
/-- Nonnegativity of a `Finset` sum of primal step-dissipation terms under `ha_cond`. -/
theorem alg2Op_step_dissipation_sum_nonneg (hτ : 0 < τ) (hσ : 0 < σ)
    (ha_cond : ∀ n : ℕ, 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤
      (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ)) (s : Finset ℕ) :
    0 ≤ ∑ i ∈ s,
      (1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
        Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
        (‖x i - x (i + 1)‖ ^ 2 / (2 * σ)) :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (step_coeff_nonneg_of_cond hτ hσ (ha_cond i)) (by positivity)

omit [InnerProductSpace ℝ X] in
/-- Lower bound `√(σ * τ) / (2 * σ) ≤ (2 * σ)⁻¹ + a` from `\eqref{eq: alg2 ass boundedness}`. -/
theorem inv_two_mul_add_ge_sqrt_div {σ τ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {u v : X} {a : ℝ}
    (ha : 1 + (‖u‖ + ‖v‖) ^ 2 ≤ (1 + 2 * σ * a) / Real.sqrt (σ * τ)) :
    Real.sqrt (σ * τ) / (2 * σ) ≤ (2 * σ)⁻¹ + a := by
  have h0 := step_coeff_nonneg_of_cond hτ hσ ha
  have hsq_nn : 0 ≤ Real.sqrt (σ * τ) * (‖u‖ + ‖v‖) ^ 2 := by positivity
  rw [show (2 * σ)⁻¹ + a = (1 + 2 * σ * a) / (2 * σ) by field_simp [hσ.ne']]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Dissipation sum bound for `IsAlg2OpSeq` at a saddle point `(xStar, φStar)` under
`\eqref{eq: alg2 ass boundedness}`. -/
theorem alg2Op_dissipation_sum_bound
    (hg : TauCeti.IsProper g) {xStar : X} {φStar : WithLp 2 (ℝ × X)}
    (hsad : IsFullQuadSaddle f g xStar φStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (ha_cond : ∀ n : ℕ, 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤
      (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ))
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) (N : ℕ) :
    Real.sqrt (σ * τ) / (2 * σ) * ‖xStar - x (N + 1)‖ ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φStar - φ (N + 1)‖ ^ 2 +
      ∑ i ∈ Finset.range (N + 1),
        (1 - Real.sqrt (σ * τ) + 2 * σ * aBar i -
          Real.sqrt (σ * τ) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
          (‖x i - x (i + 1)‖ ^ 2 / (2 * σ)) +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ∑ i ∈ Finset.range (N + 1), ‖φ i - φ (i + 1)‖ ^ 2 ≤
      ((2 * σ)⁻¹ + aBar 0) * ‖xStar - x 0‖ ^ 2 + (2 * τ)⁻¹ * ‖φStar - φ 0‖ ^ 2 := by
  have hgStar := isProper_quadConjugate_of_ne_top hg hsad.2.1
  have hsum := alg2Op_range_lagrangian_sum_toReal_le halg.isProper_primal hgStar hτ hσ N
    (fun i _ ↦ halg.1 i) (fun i _ ↦ halg.2.2 i) hsad.1 hsad.2.1
  have hgap : ∑ i ∈ Finset.range (N + 1),
      ((fullQuadLagrangian f g xStar (φ (i + 1))).toReal -
        (fullQuadLagrangian f g (x (i + 1)) φStar).toReal) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ fullQuadLagrangian_saddle_gap_toReal_nonpos hg hτ halg hsad i
  have hx1_le := mul_le_mul_of_nonneg_right
    (inv_two_mul_add_ge_sqrt_div hτ hσ (ha_cond (N + 1))) (sq_nonneg ‖xStar - x (N + 1)‖)
  have hsq_top : 0 ≤ Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
        (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 := by positivity
  have hsq_sum : 0 ≤ Real.sqrt (σ * τ) / 2 * ∑ i ∈ Finset.range (N + 1),
      (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
        (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- **Theorem 4.1(ii)**: iterate boundedness of
`(x_n, φ_n)` under `IsAlg2OpSeq`, existence of a saddle point `(xStar, φStar)`,
`TauCeti.IsProper g`, `0 < τ`, `0 < σ`, `τ * σ < 1`, and
`(1 + 2 * σ * aBar n) / √(σ * τ) ≥ 1 + (‖x n‖ + ‖x (n + 1)‖)^2` for all `n`. -/
theorem alg2Op_bounded {xStar : X} {φStar : WithLp 2 (ℝ × X)} (hg : TauCeti.IsProper g)
    (hsad : IsFullQuadSaddle f g xStar φStar) (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1)
    (ha_cond : ∀ n : ℕ, 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤
      (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ))
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) :
    ∃ R : ℝ, ∀ n : ℕ, ‖x n‖ ≤ R ∧ ‖φ n‖ ≤ R := by
  have hcx_pos : 0 < Real.sqrt (σ * τ) / (2 * σ) := by positivity
  have hcφ_pos : 0 < (1 - Real.sqrt (σ * τ)) / (2 * τ) :=
    div_pos (sub_pos.2 (sqrt_mul_lt_one hτ hσ hτσ)) (by positivity)
  set C₀ : ℝ := ((2 * σ)⁻¹ + aBar 0) * ‖xStar - x 0‖ ^ 2 + (2 * τ)⁻¹ * ‖φStar - φ 0‖ ^ 2
  refine ⟨max (max ‖x 0‖ ‖φ 0‖) (max (‖xStar‖ + Real.sqrt (C₀ / (Real.sqrt (σ * τ) / (2 * σ))))
    (‖φStar‖ + Real.sqrt (C₀ / ((1 - Real.sqrt (σ * τ)) / (2 * τ))))), fun n ↦ ?_⟩
  cases n with
  | zero => exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  | succ N =>
    have hbd := alg2Op_dissipation_sum_bound hg hsad hτ hσ ha_cond halg N
    have hsx := alg2Op_step_dissipation_sum_nonneg hτ hσ ha_cond (Finset.range (N + 1))
    have hsφ : 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) *
        ∑ i ∈ Finset.range (N + 1), ‖φ i - φ (i + 1)‖ ^ 2 :=
      mul_nonneg hcφ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hx_sq : ‖xStar - x (N + 1)‖ ^ 2 ≤ C₀ / (Real.sqrt (σ * τ) / (2 * σ)) :=
      (le_div_iff₀' hcx_pos).2 (by linarith [mul_nonneg hcφ_pos.le (sq_nonneg ‖φStar - φ (N + 1)‖)])
    have hφ_sq : ‖φStar - φ (N + 1)‖ ^ 2 ≤ C₀ / ((1 - Real.sqrt (σ * τ)) / (2 * τ)) :=
      (le_div_iff₀' hcφ_pos).2 (by linarith [mul_nonneg hcx_pos.le (sq_nonneg ‖xStar - x (N + 1)‖)])
    have hx_tri : ‖x (N + 1)‖ ≤ ‖xStar‖ + ‖xStar - x (N + 1)‖ := by
      simpa using norm_sub_le xStar (xStar - x (N + 1))
    have hφ_tri : ‖φ (N + 1)‖ ≤ ‖φStar‖ + ‖φStar - φ (N + 1)‖ := by
      simpa using norm_sub_le φStar (φStar - φ (N + 1))
    exact ⟨le_trans (by linarith [Real.le_sqrt_of_sq_le hx_sq])
        (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (by linarith [Real.le_sqrt_of_sq_le hφ_sq])
        (le_trans (le_max_right _ _) (le_max_right _ _))⟩

end StepAndSums

end Papers.arxiv_2601_07076

end
