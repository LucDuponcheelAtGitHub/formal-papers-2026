module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Teplinsky, "Linear-fractional
   rotational interval exchange transformations", arXiv:2609.40261,
   https://arxiv.org/abs/2609.40261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Rearrangement.PhaseSpace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Elementary Rauzy--Veech--Teplinsky Induction Steps and Scheme Duality

This module develops elementary induction steps of Rauzy--Veech type on interval rearrangement
schemes (`Dynamics.IRScheme`), their domains (`Dynamics.IsDefinedIRStep`), target ranges
(`Dynamics.IsTargetIRStep`), endpoint applicability (`Dynamics.IsApplicableIRStep`), forward and
inverse step operations (`Dynamics.applyIRStep` and `Dynamics.invApplyIRStep`), the domain-to-range
scheme bijection (`Dynamics.irStepEquiv`), and the time-reversing scheme duality identity
conjugating each inverse step by `Dynamics.dualIRScheme`.

## Main declarations

- `Dynamics.IRStepKind`, `Dynamics.IRStepKind.dual`, `Dynamics.instFintypeIRStepKind`,
  `Dynamics.card_irStepKind`, `Dynamics.IRElemStep`, `Dynamics.IRElemStep.dual`,
  `Dynamics.instFintypeIRElemStep`: the four elementary induction step kinds (`rb`, `re`, `lb`,
  `le`), elementary steps on distinct letters $\alpha \neq \beta$, and their duality involutions.
- `Dynamics.IsDefinedIRStep`, `Dynamics.IsTargetIRStep`, `Dynamics.IsApplicableIRStep`,
  `Dynamics.isDefinedIRStep_dual_dualIRScheme_iff`,
  `Dynamics.isApplicableIRStep_iff_ireLength_lt`: combinatorial domain and target predicates,
  endpoint applicability inequalities, and length-comparison characterization on allowed endpoints.
- `Dynamics.applyIRStep`, `Dynamics.invApplyIRStep`, `Dynamics.irStepEquiv`,
  `Dynamics.isTargetIRStep_applyIRStep`, `Dynamics.isDefinedIRStep_invApplyIRStep`,
  `Dynamics.invApplyIRStep_applyIRStep`, `Dynamics.applyIRStep_invApplyIRStep`,
  `Dynamics.applyIRStep_rb_ne`, `Dynamics.applyIRStep_re_ne`, `Dynamics.applyIRStep_lb_ne`,
  `Dynamics.applyIRStep_le_ne`: forward and inverse scheme actions, piecewise evaluation formulas,
  and the domain-to-target equivalence.
- `Dynamics.isDefinedIRStep_dual_iff`, `Dynamics.applyIRStep_dual_dualIRScheme_applyIRStep`,
  `Dynamics.invApplyIRStep_eq_dual_applyIRStep_dual`, `Dynamics.irStepEquiv_symm_eq_dual`,
  `Dynamics.invApplyIRStep_rb_eq_dual`, `Dynamics.invApplyIRStep_re_eq_dual`,
  `Dynamics.invApplyIRStep_lb_eq_dual`, `Dynamics.invApplyIRStep_le_eq_dual`: time-reversing
  duality between inverse steps and dual steps.
- `Dynamics.fin3ExchangeScheme`, `Dynamics.fin3ExchangeEndpoints`,
  `Dynamics.isPositiveIRE_fin3ExchangeScheme`, `Dynamics.isApplicableIRStep_fin3ExchangeScheme`,
  `Dynamics.applyIRStep_fin3ExchangeScheme_ne`,
  `Dynamics.isPositiveIRScheme_applyIRStep_fin3ExchangeScheme`: concrete two- and three-interval
  witnesses realizing both degenerate and nontrivial positivity-preserving induction steps.

Classical Rauzy--Veech induction and interval rearrangement theory following G. Rauzy, *Acta Arith.*
34 (1979), 315--328; W. A. Veech, *Ann. of Math.* 115 (1982), 201--242; and A. Teplinsky,
*Interval Rearrangement Ensembles*, *Ukrainian Math. J.* 75 (2023), 282--304 (Section 7,
Proposition 3, Theorem 1). Matches
(`\label{sec:dyn-ire-induction}`, `\label{def:dyn-ire-step-kinds}`,
`\label{def:dyn-ire-step-domain-applicability}`, `\label{prop:dyn-ire-applicability-lengths}`,
`\label{def:dyn-ire-step-action}`, `\label{thm:dyn-ire-step-bijection}`,
`\label{thm:dyn-ire-step-time-reversal}`, `\label{prop:dyn-ire-step-witnesses}`).
-/

public section

namespace Dynamics

/-! ### 1. Elementary induction step kinds, step structure, and step duality -/

/-- The four kinds of elementary Rauzy--Veech--Teplinsky induction steps on interval rearrangement
ensembles: cropping a beginning interval on the right (`rb`), cropping an ending interval on the
right (`re`), cropping a beginning interval on the left (`lb`), and cropping an ending interval on
the left (`le`). -/
inductive IRStepKind : Type
  | rb | re | lb | le
  deriving DecidableEq, Repr

namespace IRStepKind
/-- Duality involution on `IRStepKind`, fixing `rb` and `le` while exchanging `re` and `lb`. -/
@[expose] def dual : IRStepKind → IRStepKind
  | rb => rb | re => lb | lb => re | le => le

theorem dual_def (k : IRStepKind) :
    k.dual = match k with | rb => rb | re => lb | lb => re | le => le := rfl

@[simp] theorem dual_rb : dual rb = rb := rfl

@[simp] theorem dual_re : dual re = lb := rfl

@[simp] theorem dual_lb : dual lb = re := rfl

@[simp] theorem dual_le : dual le = le := rfl

/-- Applying `IRStepKind.dual` twice returns the original step kind. -/
@[simp] theorem dual_dual (k : IRStepKind) : k.dual.dual = k := by cases k <;> rfl

/-- `IRStepKind.dual` is an involution. -/
theorem dual_involutive : Function.Involutive dual := dual_dual

/-- `IRStepKind.dual` is injective. -/
theorem dual_injective : Function.Injective dual := dual_involutive.injective

/-- `IRStepKind.dual` is bijective. -/
theorem dual_bijective : Function.Bijective dual := dual_involutive.bijective
end IRStepKind

/-- `Fintype` instance on `IRStepKind`. -/
instance instFintypeIRStepKind : Fintype IRStepKind where
  elems := {.rb, .re, .lb, .le}
  complete k := by cases k <;> simp

/-- `IRStepKind` has exactly four elements. -/
@[simp] theorem card_irStepKind : Fintype.card IRStepKind = 4 := rfl

/-- An elementary induction step $\Pi_{\alpha\beta}^{k}$ on alphabet `𝒜`, consisting of a step kind
`kind : IRStepKind` and two distinct engaged letters `α ≠ β`. -/
@[ext] structure IRElemStep (𝒜 : Type*) : Type _ where
  /-- Kind of the elementary induction step (`rb`, `re`, `lb`, or `le`). -/
  kind : IRStepKind
  /-- Engaged beginning-interval letter. -/
  α : 𝒜
  /-- Engaged ending-interval letter. -/
  β : 𝒜
  /-- Distinctness of the two engaged letters. -/
  ne : α ≠ β
  deriving DecidableEq

/-- `Fintype` instance on `IRElemStep 𝒜` over a finite alphabet with decidable equality. -/
instance instFintypeIRElemStep {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] :
    Fintype (IRElemStep 𝒜) :=
  Fintype.ofEquiv (IRStepKind × { p : 𝒜 × 𝒜 // p.1 ≠ p.2 })
    { toFun := fun ⟨k, ⟨⟨a, b⟩, h⟩⟩ ↦ ⟨k, a, b, h⟩
      invFun := fun s ↦ ⟨s.kind, ⟨⟨s.α, s.β⟩, s.ne⟩⟩
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

namespace IRElemStep
variable {𝒜 : Type*}
/-- Dual elementary induction step $\Pi^*$: $(\Pi_{\alpha\beta}^{\mathrm{rb}})^* =
\Pi_{\beta\alpha}^{\mathrm{rb}}$, $(\Pi_{\alpha\beta}^{\mathrm{re}})^* =
\Pi_{\alpha\beta}^{\mathrm{lb}}$, $(\Pi_{\alpha\beta}^{\mathrm{lb}})^* =
\Pi_{\alpha\beta}^{\mathrm{re}}$, and $(\Pi_{\alpha\beta}^{\mathrm{le}})^* =
\Pi_{\beta\alpha}^{\mathrm{le}}$. -/
@[expose] def dual (s : IRElemStep 𝒜) : IRElemStep 𝒜 :=
  match s.kind with
  | .rb => ⟨.rb, s.β, s.α, s.ne.symm⟩ | .re => ⟨.lb, s.α, s.β, s.ne⟩
  | .lb => ⟨.re, s.α, s.β, s.ne⟩ | .le => ⟨.le, s.β, s.α, s.ne.symm⟩

theorem dual_def (s : IRElemStep 𝒜) :
    s.dual = match s.kind with
      | .rb => ⟨.rb, s.β, s.α, s.ne.symm⟩ | .re => ⟨.lb, s.α, s.β, s.ne⟩
      | .lb => ⟨.re, s.α, s.β, s.ne⟩ | .le => ⟨.le, s.β, s.α, s.ne.symm⟩ := rfl

@[simp] theorem dual_kind (s : IRElemStep 𝒜) : s.dual.kind = s.kind.dual := by
  rcases s with ⟨k, α, β, h⟩; cases k <;> rfl

@[simp] theorem dual_rb {α β : 𝒜} (h : α ≠ β) :
    (⟨.rb, α, β, h⟩ : IRElemStep 𝒜).dual = ⟨.rb, β, α, h.symm⟩ := rfl

@[simp] theorem dual_re {α β : 𝒜} (h : α ≠ β) :
    (⟨.re, α, β, h⟩ : IRElemStep 𝒜).dual = ⟨.lb, α, β, h⟩ := rfl

@[simp] theorem dual_lb {α β : 𝒜} (h : α ≠ β) :
    (⟨.lb, α, β, h⟩ : IRElemStep 𝒜).dual = ⟨.re, α, β, h⟩ := rfl

@[simp] theorem dual_le {α β : 𝒜} (h : α ≠ β) :
    (⟨.le, α, β, h⟩ : IRElemStep 𝒜).dual = ⟨.le, β, α, h.symm⟩ := rfl

/-- Duality on elementary induction steps is involutive: `s.dual.dual = s`. -/
@[simp] theorem dual_dual (s : IRElemStep 𝒜) : s.dual.dual = s := by
  rcases s with ⟨k, α, β, h⟩; cases k <;> rfl

/-- `IRElemStep.dual` is an involution on `IRElemStep 𝒜`. -/
theorem dual_involutive : Function.Involutive (dual (𝒜 := 𝒜)) := dual_dual

/-- `IRElemStep.dual` is injective on `IRElemStep 𝒜`. -/
theorem dual_injective : Function.Injective (dual (𝒜 := 𝒜)) := dual_involutive.injective

/-- `IRElemStep.dual` is bijective on `IRElemStep 𝒜`. -/
theorem dual_bijective : Function.Bijective (dual (𝒜 := 𝒜)) := dual_involutive.bijective
end IRElemStep

/-! ### 2. Domain, target, and endpoint applicability of elementary steps -/

section DomainTarget
variable {𝒜 : Type*}

/-- An elementary step `s` is *defined* on `σ` if `σ (s.α, .b) = (s.β, .e)` (`rb`, `re`) or
`σ (s.β, .e) = (s.α, .b)` (`lb`, `le`). -/
@[expose] def IsDefinedIRStep (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) : Prop :=
  match s.kind with
  | .rb | .re => σ (s.α, .b) = (s.β, .e) | .lb | .le => σ (s.β, .e) = (s.α, .b)

theorem isDefinedIRStep_def (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    IsDefinedIRStep s σ = match s.kind with
      | .rb | .re => σ (s.α, .b) = (s.β, .e) | .lb | .le => σ (s.β, .e) = (s.α, .b) := rfl

@[simp] theorem isDefinedIRStep_rb {α β : 𝒜} (h : α ≠ β) (σ : IRScheme 𝒜) :
    IsDefinedIRStep ⟨.rb, α, β, h⟩ σ ↔ σ (α, .b) = (β, .e) := Iff.rfl

@[simp] theorem isDefinedIRStep_re {α β : 𝒜} (h : α ≠ β) (σ : IRScheme 𝒜) :
    IsDefinedIRStep ⟨.re, α, β, h⟩ σ ↔ σ (α, .b) = (β, .e) := Iff.rfl

@[simp] theorem isDefinedIRStep_lb {α β : 𝒜} (h : α ≠ β) (σ : IRScheme 𝒜) :
    IsDefinedIRStep ⟨.lb, α, β, h⟩ σ ↔ σ (β, .e) = (α, .b) := Iff.rfl

@[simp] theorem isDefinedIRStep_le {α β : 𝒜} (h : α ≠ β) (σ : IRScheme 𝒜) :
    IsDefinedIRStep ⟨.le, α, β, h⟩ σ ↔ σ (β, .e) = (α, .b) := Iff.rfl

/-- Decidability of `IsDefinedIRStep s σ` when `𝒜` has decidable equality. -/
instance instDecidableIsDefinedIRStep [DecidableEq 𝒜] (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    Decidable (IsDefinedIRStep s σ) := by
  cases hk : s.kind <;> simp only [IsDefinedIRStep, hk] <;> exact inferInstance

/-- Target range condition `IsTargetIRStep s σ'`: `σ' (s.β, .e) = (s.α, .e)` (`rb`),
`σ' (s.β, .b) = (s.α, .b)` (`re`), `σ' (s.α, .e) = (s.β, .e)` (`lb`), and
`σ' (s.α, .b) = (s.β, .b)` (`le`). -/
@[expose] def IsTargetIRStep (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) : Prop :=
  match s.kind with
  | .rb => σ' (s.β, .e) = (s.α, .e) | .re => σ' (s.β, .b) = (s.α, .b)
  | .lb => σ' (s.α, .e) = (s.β, .e) | .le => σ' (s.α, .b) = (s.β, .b)

theorem isTargetIRStep_def (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) :
    IsTargetIRStep s σ' = match s.kind with
      | .rb => σ' (s.β, .e) = (s.α, .e) | .re => σ' (s.β, .b) = (s.α, .b)
      | .lb => σ' (s.α, .e) = (s.β, .e) | .le => σ' (s.α, .b) = (s.β, .b) := rfl

@[simp] theorem isTargetIRStep_rb {α β : 𝒜} (h : α ≠ β) (σ' : IRScheme 𝒜) :
    IsTargetIRStep ⟨.rb, α, β, h⟩ σ' ↔ σ' (β, .e) = (α, .e) := Iff.rfl

@[simp] theorem isTargetIRStep_re {α β : 𝒜} (h : α ≠ β) (σ' : IRScheme 𝒜) :
    IsTargetIRStep ⟨.re, α, β, h⟩ σ' ↔ σ' (β, .b) = (α, .b) := Iff.rfl

@[simp] theorem isTargetIRStep_lb {α β : 𝒜} (h : α ≠ β) (σ' : IRScheme 𝒜) :
    IsTargetIRStep ⟨.lb, α, β, h⟩ σ' ↔ σ' (α, .e) = (β, .e) := Iff.rfl

@[simp] theorem isTargetIRStep_le {α β : 𝒜} (h : α ≠ β) (σ' : IRScheme 𝒜) :
    IsTargetIRStep ⟨.le, α, β, h⟩ σ' ↔ σ' (α, .b) = (β, .b) := Iff.rfl

/-- Decidability of `IsTargetIRStep s σ'` when `𝒜` has decidable equality. -/
instance instDecidableIsTargetIRStep [DecidableEq 𝒜] (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) :
    Decidable (IsTargetIRStep s σ') := by
  cases hk : s.kind <;> simp only [IsTargetIRStep, hk] <;> exact inferInstance

/-- `s.dual` is defined on `dualIRScheme σ'` if and only if `IsTargetIRStep s σ'` holds. -/
@[simp] theorem isDefinedIRStep_dual_dualIRScheme_iff (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) :
    IsDefinedIRStep s.dual (dualIRScheme σ') ↔ IsTargetIRStep s σ' := by
  rcases s with ⟨k, α, β, h⟩; cases k <;> simp

/-- `IsTargetIRStep s.dual (dualIRScheme σ)` holds if and only if `s` is defined on `σ`. -/
@[simp] theorem isTargetIRStep_dual_dualIRScheme_iff (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    IsTargetIRStep s.dual (dualIRScheme σ) ↔ IsDefinedIRStep s σ := by
  rcases s with ⟨k, α, β, h⟩; cases k <;> simp

/-- An elementary step `s` is *applicable* to `(σ, x)` if `s` is defined on `σ` and satisfies the
strict endpoint inequality `x (s.α, .b) < x (σ (s.β, .e))` (`rb`),
`x (σ (s.β, .e)) < x (s.α, .b)` (`re`), `x (s.β, .e) < x (σ (s.α, .b))` (`lb`), or
`x (σ (s.α, .b)) < x (s.β, .e)` (`le`). -/
@[expose] def IsApplicableIRStep (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) : Prop :=
  IsDefinedIRStep s σ ∧
    match s.kind with
    | .rb => x (s.α, .b) < x (σ (s.β, .e)) | .re => x (σ (s.β, .e)) < x (s.α, .b)
    | .lb => x (s.β, .e) < x (σ (s.α, .b)) | .le => x (σ (s.α, .b)) < x (s.β, .e)

theorem isApplicableIRStep_def (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) :
    IsApplicableIRStep s σ x = (IsDefinedIRStep s σ ∧ match s.kind with
      | .rb => x (s.α, .b) < x (σ (s.β, .e)) | .re => x (σ (s.β, .e)) < x (s.α, .b)
      | .lb => x (s.β, .e) < x (σ (s.α, .b)) | .le => x (σ (s.α, .b)) < x (s.β, .e)) := rfl

/-- Every applicable elementary step is defined on the underlying scheme. -/
theorem IsApplicableIRStep.defined {s : IRElemStep 𝒜} {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (h : IsApplicableIRStep s σ x) : IsDefinedIRStep s σ := h.1

@[simp] theorem isApplicableIRStep_rb_iff {α β : 𝒜} (h : α ≠ β) (σ : IRScheme 𝒜)
    (x : IRLabel 𝒜 → ℝ) : IsApplicableIRStep ⟨.rb, α, β, h⟩ σ x ↔
      σ (α, .b) = (β, .e) ∧ x (α, .b) < x (σ (β, .e)) := Iff.rfl

@[simp] theorem isApplicableIRStep_re_iff {α β : 𝒜} (h : α ≠ β) (σ : IRScheme 𝒜)
    (x : IRLabel 𝒜 → ℝ) : IsApplicableIRStep ⟨.re, α, β, h⟩ σ x ↔
      σ (α, .b) = (β, .e) ∧ x (σ (β, .e)) < x (α, .b) := Iff.rfl

@[simp] theorem isApplicableIRStep_lb_iff {α β : 𝒜} (h : α ≠ β) (σ : IRScheme 𝒜)
    (x : IRLabel 𝒜 → ℝ) : IsApplicableIRStep ⟨.lb, α, β, h⟩ σ x ↔
      σ (β, .e) = (α, .b) ∧ x (β, .e) < x (σ (α, .b)) := Iff.rfl

@[simp] theorem isApplicableIRStep_le_iff {α β : 𝒜} (h : α ≠ β) (σ : IRScheme 𝒜)
    (x : IRLabel 𝒜 → ℝ) : IsApplicableIRStep ⟨.le, α, β, h⟩ σ x ↔
      σ (β, .e) = (α, .b) ∧ x (σ (α, .b)) < x (β, .e) := Iff.rfl

/-- For an allowed endpoint vector `x`, applicability of `s` is equivalent to `IsDefinedIRStep s σ`
and strict comparison of `ireLength σ x`: `ireLength σ x s.β < ireLength σ x s.α` (`rb`, `lb`) and
`ireLength σ x s.α < ireLength σ x s.β` (`re`, `le`). -/
theorem isApplicableIRStep_iff_ireLength_lt {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    (hx : IsAllowedIREndpoints σ x) (s : IRElemStep 𝒜) :
    IsApplicableIRStep s σ x ↔ IsDefinedIRStep s σ ∧ match s.kind with
      | .rb | .lb => ireLength σ x s.β < ireLength σ x s.α
      | .re | .le => ireLength σ x s.α < ireLength σ x s.β := by
  rcases s with ⟨k, α, β, hne⟩; have hα := hx α; have hβ := hx β
  cases k <;> simp only [isApplicableIRStep_rb_iff, isApplicableIRStep_re_iff,
    isApplicableIRStep_lb_iff, isApplicableIRStep_le_iff, isDefinedIRStep_rb, isDefinedIRStep_re,
    isDefinedIRStep_lb, isDefinedIRStep_le, ireLength_def]
  all_goals refine and_congr_right fun hdef ↦ ?_; simp only [hdef] at hα hβ ⊢
  all_goals exact ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩
end DomainTarget

/-! ### 3. Forward and inverse step operations, piecewise formulas, and domain-target bijection -/

section StepAction
variable {𝒜 : Type*}

/-- Forward action of an elementary induction step `s` on an IRE scheme `σ`, splicing `(s.β, .e)`
before `(s.α, .e)` (`rb`), `(s.α, .b)` after `(s.β, .b)` (`re`), `(s.β, .e)` after `(s.α, .e)`
(`lb`), or `(s.α, .b)` before `(s.β, .b)` (`le`). -/
noncomputable def applyIRStep (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) : IRScheme 𝒜 :=
  let inst := Classical.typeDecidableEq (IRLabel 𝒜)
  match s.kind with
  | .rb => @Equiv.swap _ inst (s.β, .e) (s.α, .e) * σ * @Equiv.swap _ inst (s.α, .b) (s.β, .e)
  | .re => @Equiv.swap _ inst (s.β, .e) (s.α, .b) * σ * @Equiv.swap _ inst (s.α, .b) (s.β, .b)
  | .lb => @Equiv.swap _ inst (s.α, .b) (s.β, .e) * σ * @Equiv.swap _ inst (s.β, .e) (s.α, .e)
  | .le => @Equiv.swap _ inst (s.α, .b) (s.β, .b) * σ * @Equiv.swap _ inst (s.β, .e) (s.α, .b)

/-- Inverse action of an elementary induction step `s` on an IRE scheme `σ'`, mapping
`IsTargetIRStep s` bijectively back onto `IsDefinedIRStep s`. -/
@[expose] noncomputable def invApplyIRStep (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) : IRScheme 𝒜 :=
  applyIRStep s σ'

private noncomputable abbrev cswap (a b : IRLabel 𝒜) : IRScheme 𝒜 :=
  @Equiv.swap (IRLabel 𝒜) (Classical.typeDecidableEq (IRLabel 𝒜)) a b

private def srcLabel (s : IRElemStep 𝒜) : IRLabel 𝒜 :=
  match s.kind with | .rb | .re => (s.α, .b) | .lb | .le => (s.β, .e)

private def srcImgLabel (s : IRElemStep 𝒜) : IRLabel 𝒜 :=
  match s.kind with | .rb | .re => (s.β, .e) | .lb | .le => (s.α, .b)

private def tgtLabel (s : IRElemStep 𝒜) : IRLabel 𝒜 :=
  match s.kind with | .rb => (s.β, .e) | .re => (s.β, .b) | .lb => (s.α, .e) | .le => (s.α, .b)

private def tgtImgLabel (s : IRElemStep 𝒜) : IRLabel 𝒜 :=
  match s.kind with | .rb => (s.α, .e) | .re => (s.α, .b) | .lb => (s.β, .e) | .le => (s.β, .b)

private theorem isDefinedIRStep_eq_src (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    IsDefinedIRStep s σ ↔ σ (srcLabel s) = srcImgLabel s := by
  rcases s with ⟨k, _, _, _⟩; cases k <;> rfl

private theorem isTargetIRStep_eq_tgt (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) :
    IsTargetIRStep s σ' ↔ σ' (tgtLabel s) = tgtImgLabel s := by
  rcases s with ⟨k, _, _, _⟩; cases k <;> rfl

private theorem srcLabel_ne_tgtLabel (s : IRElemStep 𝒜) : srcLabel s ≠ tgtLabel s := by
  rcases s with ⟨k, α, β, hne⟩; cases k <;> simp [srcLabel, tgtLabel, hne, hne.symm]

private theorem srcImgLabel_ne_tgtImgLabel (s : IRElemStep 𝒜) :
    srcImgLabel s ≠ tgtImgLabel s := by
  rcases s with ⟨k, α, β, hne⟩; cases k <;> simp [srcImgLabel, tgtImgLabel, hne, hne.symm]

private theorem applyIRStep_eq_cswap (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    applyIRStep s σ = cswap (srcImgLabel s) (tgtImgLabel s) * σ *
      cswap (srcLabel s) (tgtLabel s) := by rcases s with ⟨k, _, _, _⟩; cases k <;> rfl

private theorem swap_eq_classical_swap [DecidableEq 𝒜] (a b : IRLabel 𝒜) :
    cswap a b = Equiv.swap a b :=
  Equiv.Perm.ext fun ξ ↦ by simp only [cswap, Equiv.swap_apply_def]; split_ifs <;> rfl

/-- On schemes, the inverse elementary step action `invApplyIRStep s` coincides with the
involutive forward action `applyIRStep s`. -/
theorem invApplyIRStep_eq_applyIRStep (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) :
    invApplyIRStep s σ' = applyIRStep s σ' := rfl

/-- Two-transposition factorization of `applyIRStep` for `rb` under `[DecidableEq 𝒜]`. -/
theorem applyIRStep_rb_eq_swap_mul_swap [DecidableEq 𝒜] {α β : 𝒜} (hne : α ≠ β) (σ : IRScheme 𝒜) :
    applyIRStep ⟨.rb, α, β, hne⟩ σ =
      Equiv.swap (β, .e) (α, .e) * σ * Equiv.swap (α, .b) (β, .e) := by
  simp only [applyIRStep, swap_eq_classical_swap]

/-- Two-transposition factorization of `applyIRStep` for `re` under `[DecidableEq 𝒜]`. -/
theorem applyIRStep_re_eq_swap_mul_swap [DecidableEq 𝒜] {α β : 𝒜} (hne : α ≠ β) (σ : IRScheme 𝒜) :
    applyIRStep ⟨.re, α, β, hne⟩ σ =
      Equiv.swap (β, .e) (α, .b) * σ * Equiv.swap (α, .b) (β, .b) := by
  simp only [applyIRStep, swap_eq_classical_swap]

/-- Two-transposition factorization of `applyIRStep` for `lb` under `[DecidableEq 𝒜]`. -/
theorem applyIRStep_lb_eq_swap_mul_swap [DecidableEq 𝒜] {α β : 𝒜} (hne : α ≠ β) (σ : IRScheme 𝒜) :
    applyIRStep ⟨.lb, α, β, hne⟩ σ =
      Equiv.swap (α, .b) (β, .e) * σ * Equiv.swap (β, .e) (α, .e) := by
  simp only [applyIRStep, swap_eq_classical_swap]

/-- Two-transposition factorization of `applyIRStep` for `le` under `[DecidableEq 𝒜]`. -/
theorem applyIRStep_le_eq_swap_mul_swap [DecidableEq 𝒜] {α β : 𝒜} (hne : α ≠ β) (σ : IRScheme 𝒜) :
    applyIRStep ⟨.le, α, β, hne⟩ σ =
      Equiv.swap (α, .b) (β, .b) * σ * Equiv.swap (β, .e) (α, .b) := by
  simp only [applyIRStep, swap_eq_classical_swap]

/-- `applyIRStep s` is an involution on `IRScheme 𝒜`. -/
@[simp] theorem applyIRStep_applyIRStep (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    applyIRStep s (applyIRStep s σ) = σ := by
  classical
  rw [applyIRStep_eq_cswap, applyIRStep_eq_cswap, swap_eq_classical_swap, swap_eq_classical_swap]
  exact Equiv.Perm.ext fun ξ ↦ by simp

/-- `invApplyIRStep s` is a left inverse to `applyIRStep s`. -/
@[simp] theorem invApplyIRStep_applyIRStep (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    invApplyIRStep s (applyIRStep s σ) = σ := applyIRStep_applyIRStep s σ

/-- `invApplyIRStep s` is a right inverse to `applyIRStep s`. -/
@[simp] theorem applyIRStep_invApplyIRStep (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) :
    applyIRStep s (invApplyIRStep s σ') = σ' := applyIRStep_applyIRStep s σ'

/-- `applyIRStep s` is involutive on `IRScheme 𝒜`. -/
theorem applyIRStep_involutive (s : IRElemStep 𝒜) : Function.Involutive (applyIRStep s) :=
  applyIRStep_applyIRStep s

/-- `applyIRStep s` is bijective on `IRScheme 𝒜`. -/
theorem applyIRStep_bijective (s : IRElemStep 𝒜) : Function.Bijective (applyIRStep s) :=
  (applyIRStep_involutive s).bijective

/-- `applyIRStep s σ` satisfies `IsTargetIRStep s` if and only if `IsDefinedIRStep s σ`. -/
@[simp] theorem isTargetIRStep_applyIRStep_iff (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    IsTargetIRStep s (applyIRStep s σ) ↔ IsDefinedIRStep s σ := by
  classical
  rw [isTargetIRStep_eq_tgt, isDefinedIRStep_eq_src, applyIRStep_eq_cswap,
    swap_eq_classical_swap, swap_eq_classical_swap]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  exact ⟨fun h ↦ by simpa using congrArg (Equiv.swap (srcImgLabel s) (tgtImgLabel s)) h,
    fun h ↦ by rw [h, Equiv.swap_apply_left]⟩

/-- Forward range theorem: `IsDefinedIRStep s σ → IsTargetIRStep s (applyIRStep s σ)`. -/
theorem isTargetIRStep_applyIRStep {s : IRElemStep 𝒜} {σ : IRScheme 𝒜}
    (h : IsDefinedIRStep s σ) : IsTargetIRStep s (applyIRStep s σ) :=
  (isTargetIRStep_applyIRStep_iff s σ).mpr h

/-- `invApplyIRStep s σ'` satisfies `IsDefinedIRStep s` if and only if `IsTargetIRStep s σ'`. -/
@[simp] theorem isDefinedIRStep_invApplyIRStep_iff (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) :
    IsDefinedIRStep s (invApplyIRStep s σ') ↔ IsTargetIRStep s σ' := by
  rw [← isTargetIRStep_applyIRStep_iff s (invApplyIRStep s σ'), applyIRStep_invApplyIRStep]

/-- Inverse domain theorem: `IsTargetIRStep s σ' → IsDefinedIRStep s (invApplyIRStep s σ')`. -/
theorem isDefinedIRStep_invApplyIRStep {s : IRElemStep 𝒜} {σ' : IRScheme 𝒜}
    (h : IsTargetIRStep s σ') : IsDefinedIRStep s (invApplyIRStep s σ') :=
  (isDefinedIRStep_invApplyIRStep_iff s σ').mpr h

/-- Bundled equivalence between `{σ : IRScheme 𝒜 // IsDefinedIRStep s σ}` and
`{σ' : IRScheme 𝒜 // IsTargetIRStep s σ'}` induced by `applyIRStep s` and `invApplyIRStep s`. -/
@[expose] noncomputable def irStepEquiv (s : IRElemStep 𝒜) :
    { σ : IRScheme 𝒜 // IsDefinedIRStep s σ } ≃ { σ' : IRScheme 𝒜 // IsTargetIRStep s σ' } where
  toFun σ := ⟨applyIRStep s σ.1, isTargetIRStep_applyIRStep σ.2⟩
  invFun σ' := ⟨invApplyIRStep s σ'.1, isDefinedIRStep_invApplyIRStep σ'.2⟩
  left_inv σ := Subtype.ext (invApplyIRStep_applyIRStep s σ.1)
  right_inv σ' := Subtype.ext (applyIRStep_invApplyIRStep s σ'.1)

@[simp] theorem coe_irStepEquiv_apply (s : IRElemStep 𝒜)
    (σ : { σ : IRScheme 𝒜 // IsDefinedIRStep s σ }) :
    (irStepEquiv s σ : IRScheme 𝒜) = applyIRStep s σ.1 := rfl

@[simp] theorem coe_irStepEquiv_symm_apply (s : IRElemStep 𝒜)
    (σ' : { σ' : IRScheme 𝒜 // IsTargetIRStep s σ' }) :
    ((irStepEquiv s).symm σ' : IRScheme 𝒜) = invApplyIRStep s σ'.1 := rfl

/-- On `IsDefinedIRStep s σ`, `applyIRStep s σ = σ` if and only if `IsTargetIRStep s σ` holds. -/
theorem applyIRStep_eq_self_iff {s : IRElemStep 𝒜} {σ : IRScheme 𝒜} (h : IsDefinedIRStep s σ) :
    applyIRStep s σ = σ ↔ IsTargetIRStep s σ := by
  refine ⟨fun heq ↦ heq ▸ isTargetIRStep_applyIRStep h, fun htgt ↦ ?_⟩
  classical
  rw [isDefinedIRStep_eq_src] at h; rw [isTargetIRStep_eq_tgt] at htgt
  rw [applyIRStep_eq_cswap, swap_eq_classical_swap, swap_eq_classical_swap]
  refine Equiv.Perm.ext fun ξ ↦ ?_; simp only [Equiv.Perm.mul_apply]
  by_cases hξu : ξ = srcLabel s
  · rw [hξu, Equiv.swap_apply_left, htgt, Equiv.swap_apply_right, h]
  · by_cases hξb : ξ = tgtLabel s
    · rw [hξb, Equiv.swap_apply_right, h, Equiv.swap_apply_left, htgt]
    · rw [Equiv.swap_apply_of_ne_of_ne hξu hξb]
      have h1 : σ ξ ≠ srcImgLabel s := fun hc ↦ hξu (σ.injective (hc.trans h.symm))
      have h2 : σ ξ ≠ tgtImgLabel s := fun hc ↦ hξb (σ.injective (hc.trans htgt.symm))
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem applyIRStep_nontrivial_spec {s : IRElemStep 𝒜} {σ : IRScheme 𝒜}
    (hdef : IsDefinedIRStep s σ) (hnt : ¬ IsTargetIRStep s σ) :
    applyIRStep s σ (srcLabel s) = σ (tgtLabel s) ∧
      applyIRStep s σ (tgtLabel s) = tgtImgLabel s ∧
      applyIRStep s σ (σ⁻¹ (tgtImgLabel s)) = srcImgLabel s ∧
      ∀ ξ : IRLabel 𝒜, ξ ≠ srcLabel s → ξ ≠ tgtLabel s → ξ ≠ σ⁻¹ (tgtImgLabel s) →
        applyIRStep s σ ξ = σ ξ := by
  classical
  have htgt : applyIRStep s σ (tgtLabel s) = tgtImgLabel s :=
    (isTargetIRStep_eq_tgt s _).mp (isTargetIRStep_applyIRStep hdef)
  rw [isDefinedIRStep_eq_src] at hdef; rw [isTargetIRStep_eq_tgt] at hnt
  have hv_ne_d := srcImgLabel_ne_tgtImgLabel s
  have hc_ne_u : σ⁻¹ (tgtImgLabel s) ≠ srcLabel s := fun hc ↦ hv_ne_d (by rw [← hdef, ← hc]; simp)
  have hc_ne_b : σ⁻¹ (tgtImgLabel s) ≠ tgtLabel s := fun hc ↦ hnt (by rw [← hc]; simp)
  have hσb_ne_v : σ (tgtLabel s) ≠ srcImgLabel s := fun hc ↦
    (srcLabel_ne_tgtLabel s).symm (σ.injective (hc.trans hdef.symm))
  have hinv_d : σ (σ⁻¹ (tgtImgLabel s)) = tgtImgLabel s := by simp
  refine ⟨?_, htgt, ?_, fun ξ h1 h2 h3 ↦ ?_⟩
  · rw [applyIRStep_eq_cswap, swap_eq_classical_swap, swap_eq_classical_swap,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hσb_ne_v hnt]
  · rw [applyIRStep_eq_cswap, swap_eq_classical_swap, swap_eq_classical_swap,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hc_ne_u hc_ne_b, hinv_d, Equiv.swap_apply_right]
  · have hσξ_ne_v : σ ξ ≠ srcImgLabel s := fun hc ↦ h1 (σ.injective (hc.trans hdef.symm))
    have hσξ_ne_d : σ ξ ≠ tgtImgLabel s := fun hc ↦ h3 (by rw [← hc]; simp)
    rw [applyIRStep_eq_cswap, swap_eq_classical_swap, swap_eq_classical_swap,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne hσξ_ne_v hσξ_ne_d]

/-- Degenerate `rb` evaluation: `applyIRStep ⟨.rb, α, β, hne⟩ σ = σ` when `σ (β, .e) = (α, .e)`. -/
theorem applyIRStep_rb_eq_self {α β : 𝒜} {hne : α ≠ β} {σ : IRScheme 𝒜}
    (hdef : σ (α, .b) = (β, .e)) (htgt : σ (β, .e) = (α, .e)) :
    applyIRStep ⟨.rb, α, β, hne⟩ σ = σ :=
  (applyIRStep_eq_self_iff (s := ⟨.rb, α, β, hne⟩) hdef).mpr htgt

/-- Nontrivial `rb` piecewise evaluation when `σ (α, .b) = (β, .e)` and `σ (β, .e) ≠ (α, .e)`. -/
theorem applyIRStep_rb_ne {α β : 𝒜} {hne : α ≠ β} {σ : IRScheme 𝒜}
    (hdef : σ (α, .b) = (β, .e)) (hnt : σ (β, .e) ≠ (α, .e)) :
    let σ' := applyIRStep ⟨.rb, α, β, hne⟩ σ
    σ' (α, .b) = σ (β, .e) ∧ σ' (β, .e) = (α, .e) ∧ σ' (σ⁻¹ (α, .e)) = (β, .e) ∧
      ∀ ξ : IRLabel 𝒜, ξ ≠ (α, .b) → ξ ≠ (β, .e) → ξ ≠ σ⁻¹ (α, .e) → σ' ξ = σ ξ :=
  applyIRStep_nontrivial_spec (s := ⟨.rb, α, β, hne⟩) hdef hnt

/-- Degenerate `re` evaluation: `applyIRStep ⟨.re, α, β, hne⟩ σ = σ` when `σ (β, .b) = (α, .b)`. -/
theorem applyIRStep_re_eq_self {α β : 𝒜} {hne : α ≠ β} {σ : IRScheme 𝒜}
    (hdef : σ (α, .b) = (β, .e)) (htgt : σ (β, .b) = (α, .b)) :
    applyIRStep ⟨.re, α, β, hne⟩ σ = σ :=
  (applyIRStep_eq_self_iff (s := ⟨.re, α, β, hne⟩) hdef).mpr htgt

/-- Nontrivial `re` piecewise evaluation when `σ (α, .b) = (β, .e)` and `σ (β, .b) ≠ (α, .b)`. -/
theorem applyIRStep_re_ne {α β : 𝒜} {hne : α ≠ β} {σ : IRScheme 𝒜}
    (hdef : σ (α, .b) = (β, .e)) (hnt : σ (β, .b) ≠ (α, .b)) :
    let σ' := applyIRStep ⟨.re, α, β, hne⟩ σ
    σ' (σ⁻¹ (α, .b)) = (β, .e) ∧ σ' (β, .b) = (α, .b) ∧ σ' (α, .b) = σ (β, .b) ∧
      ∀ ξ : IRLabel 𝒜, ξ ≠ σ⁻¹ (α, .b) → ξ ≠ (β, .b) → ξ ≠ (α, .b) → σ' ξ = σ ξ := by
  obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_nontrivial_spec (s := ⟨.re, α, β, hne⟩) hdef hnt
  exact ⟨h3, h2, h1, fun ξ ha hb hc ↦ h4 ξ hc hb ha⟩

/-- Degenerate `lb` evaluation: `applyIRStep ⟨.lb, α, β, hne⟩ σ = σ` when `σ (α, .e) = (β, .e)`. -/
theorem applyIRStep_lb_eq_self {α β : 𝒜} {hne : α ≠ β} {σ : IRScheme 𝒜}
    (hdef : σ (β, .e) = (α, .b)) (htgt : σ (α, .e) = (β, .e)) :
    applyIRStep ⟨.lb, α, β, hne⟩ σ = σ :=
  (applyIRStep_eq_self_iff (s := ⟨.lb, α, β, hne⟩) hdef).mpr htgt

/-- Nontrivial `lb` piecewise evaluation when `σ (β, .e) = (α, .b)` and `σ (α, .e) ≠ (β, .e)`. -/
theorem applyIRStep_lb_ne {α β : 𝒜} {hne : α ≠ β} {σ : IRScheme 𝒜}
    (hdef : σ (β, .e) = (α, .b)) (hnt : σ (α, .e) ≠ (β, .e)) :
    let σ' := applyIRStep ⟨.lb, α, β, hne⟩ σ
    σ' (σ⁻¹ (β, .e)) = (α, .b) ∧ σ' (α, .e) = (β, .e) ∧ σ' (β, .e) = σ (α, .e) ∧
      ∀ ξ : IRLabel 𝒜, ξ ≠ σ⁻¹ (β, .e) → ξ ≠ (α, .e) → ξ ≠ (β, .e) → σ' ξ = σ ξ := by
  obtain ⟨h1, h2, h3, h4⟩ := applyIRStep_nontrivial_spec (s := ⟨.lb, α, β, hne⟩) hdef hnt
  exact ⟨h3, h2, h1, fun ξ ha hb hc ↦ h4 ξ hc hb ha⟩

/-- Degenerate `le` evaluation: `applyIRStep ⟨.le, α, β, hne⟩ σ = σ` when `σ (α, .b) = (β, .b)`. -/
theorem applyIRStep_le_eq_self {α β : 𝒜} {hne : α ≠ β} {σ : IRScheme 𝒜}
    (hdef : σ (β, .e) = (α, .b)) (htgt : σ (α, .b) = (β, .b)) :
    applyIRStep ⟨.le, α, β, hne⟩ σ = σ :=
  (applyIRStep_eq_self_iff (s := ⟨.le, α, β, hne⟩) hdef).mpr htgt

/-- Nontrivial `le` piecewise evaluation when `σ (β, .e) = (α, .b)` and `σ (α, .b) ≠ (β, .b)`. -/
theorem applyIRStep_le_ne {α β : 𝒜} {hne : α ≠ β} {σ : IRScheme 𝒜}
    (hdef : σ (β, .e) = (α, .b)) (hnt : σ (α, .b) ≠ (β, .b)) :
    let σ' := applyIRStep ⟨.le, α, β, hne⟩ σ
    σ' (β, .e) = σ (α, .b) ∧ σ' (α, .b) = (β, .b) ∧ σ' (σ⁻¹ (β, .b)) = (α, .b) ∧
      ∀ ξ : IRLabel 𝒜, ξ ≠ (β, .e) → ξ ≠ (α, .b) → ξ ≠ σ⁻¹ (β, .b) → σ' ξ = σ ξ :=
  applyIRStep_nontrivial_spec (s := ⟨.le, α, β, hne⟩) hdef hnt

private theorem left_swap_dual (s : IRElemStep 𝒜) :
    cswap (srcImgLabel s.dual) (tgtImgLabel s.dual) = cswap (srcImgLabel s) (tgtImgLabel s) := by
  classical
  rw [swap_eq_classical_swap, swap_eq_classical_swap]
  rcases s with ⟨k, _, _, _⟩; cases k <;> simp [srcImgLabel, tgtImgLabel, Equiv.swap_comm]

private theorem right_swap_dual_conj_flip (s : IRElemStep 𝒜) :
    flipLabelPerm * cswap (srcLabel s.dual) (tgtLabel s.dual) * flipLabelPerm =
      cswap (srcLabel s) (tgtLabel s) := by
  classical
  rw [swap_eq_classical_swap, swap_eq_classical_swap]
  have hconj (a b : IRLabel 𝒜) :
      flipLabelPerm * Equiv.swap a b * flipLabelPerm =
        Equiv.swap (flipLabelPerm a) (flipLabelPerm b) := Equiv.Perm.ext fun ξ ↦ by
    by_cases hξa : flipLabelPerm ξ = a
    · have hξ : ξ = flipLabelPerm a := by rw [← hξa, flipLabelPerm_involutive ξ]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hξa, Equiv.swap_apply_left, hξ,
        Equiv.swap_apply_left]
    · by_cases hξb : flipLabelPerm ξ = b
      · have hξ : ξ = flipLabelPerm b := by rw [← hξb, flipLabelPerm_involutive ξ]
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hξb, Equiv.swap_apply_right, hξ,
          Equiv.swap_apply_right]
      · have h1 : ξ ≠ flipLabelPerm a := fun h ↦ hξa (by rw [h, flipLabelPerm_involutive a])
        have h2 : ξ ≠ flipLabelPerm b := fun h ↦ hξb (by rw [h, flipLabelPerm_involutive b])
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hξa hξb,
          Equiv.swap_apply_of_ne_of_ne h1 h2, flipLabelPerm_involutive ξ]
  rw [hconj]; rcases s with ⟨k, _, _, _⟩; cases k <;> simp [srcLabel, tgtLabel, Equiv.swap_comm]

/-! ### 4. Time-reversing scheme duality for elementary induction steps -/

/-- `s` is defined on `σ` if and only if `s.dual` is defined on `dualIRScheme (applyIRStep s σ)`. -/
theorem isDefinedIRStep_dual_iff {s : IRElemStep 𝒜} {σ : IRScheme 𝒜} :
    IsDefinedIRStep s σ ↔ IsDefinedIRStep s.dual (dualIRScheme (applyIRStep s σ)) := by
  rw [isDefinedIRStep_dual_dualIRScheme_iff, isTargetIRStep_applyIRStep_iff]

/-- **Time-reversing scheme duality (forward form):** applying `s`, taking the dual scheme, and
applying `s.dual` recovers `dualIRScheme σ`. -/
@[simp] theorem applyIRStep_dual_dualIRScheme_applyIRStep (s : IRElemStep 𝒜) (σ : IRScheme 𝒜) :
    applyIRStep s.dual (dualIRScheme (applyIRStep s σ)) = dualIRScheme σ := by
  classical
  have hinv (a b : IRLabel 𝒜) : cswap a b * cswap a b = 1 := by
    rw [swap_eq_classical_swap]; exact Equiv.Perm.ext fun ξ ↦ by simp
  calc applyIRStep s.dual (dualIRScheme (applyIRStep s σ))
      = cswap (srcImgLabel s) (tgtImgLabel s) * (applyIRStep s σ * flipLabelPerm) *
          cswap (srcLabel s.dual) (tgtLabel s.dual) := by
          rw [applyIRStep_eq_cswap, left_swap_dual, dualIRScheme_def]
    _ = (cswap (srcImgLabel s) (tgtImgLabel s) * cswap (srcImgLabel s) (tgtImgLabel s)) * σ *
          (cswap (srcLabel s) (tgtLabel s) *
            (flipLabelPerm * cswap (srcLabel s.dual) (tgtLabel s.dual) * flipLabelPerm)) *
          flipLabelPerm := by
          rw [applyIRStep_eq_cswap]; simp only [mul_assoc, flipLabelPerm_mul_self, mul_one]
    _ = dualIRScheme σ := by
          rw [hinv, one_mul, right_swap_dual_conj_flip, hinv, mul_one, dualIRScheme_def]

/-- **Time-reversing scheme duality (inverse form):** `invApplyIRStep s` equals
`dualIRScheme ∘ applyIRStep s.dual ∘ dualIRScheme`. -/
theorem invApplyIRStep_eq_dual_applyIRStep_dual (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜) :
    invApplyIRStep s σ' = dualIRScheme (applyIRStep s.dual (dualIRScheme σ')) := by
  have h := applyIRStep_dual_dualIRScheme_applyIRStep s.dual (dualIRScheme σ')
  rw [IRElemStep.dual_dual, dualIRScheme_dualIRScheme] at h
  nth_rw 1 [← h]; rw [invApplyIRStep_applyIRStep]

/-- Domain-restricted time-reversing scheme duality on `irStepEquiv`. -/
theorem irStepEquiv_symm_eq_dual (s : IRElemStep 𝒜)
    (σ' : { σ' : IRScheme 𝒜 // IsTargetIRStep s σ' }) :
    ((irStepEquiv s).symm σ' : IRScheme 𝒜) =
      dualIRScheme (irStepEquiv s.dual
        ⟨dualIRScheme σ'.1, (isDefinedIRStep_dual_dualIRScheme_iff s σ'.1).mpr σ'.2⟩ :
          IRScheme 𝒜) :=
  invApplyIRStep_eq_dual_applyIRStep_dual s σ'.1

/-- Explicit `rb` time-reversing identity on IRE schemes. -/
theorem invApplyIRStep_rb_eq_dual {α β : 𝒜} (hne : α ≠ β) (σ' : IRScheme 𝒜) :
    invApplyIRStep ⟨.rb, α, β, hne⟩ σ' =
      dualIRScheme (applyIRStep ⟨.rb, β, α, hne.symm⟩ (dualIRScheme σ')) :=
  invApplyIRStep_eq_dual_applyIRStep_dual ⟨.rb, α, β, hne⟩ σ'

/-- Explicit `re` time-reversing identity on IRE schemes. -/
theorem invApplyIRStep_re_eq_dual {α β : 𝒜} (hne : α ≠ β) (σ' : IRScheme 𝒜) :
    invApplyIRStep ⟨.re, α, β, hne⟩ σ' =
      dualIRScheme (applyIRStep ⟨.lb, α, β, hne⟩ (dualIRScheme σ')) :=
  invApplyIRStep_eq_dual_applyIRStep_dual ⟨.re, α, β, hne⟩ σ'

/-- Explicit `lb` time-reversing identity on IRE schemes. -/
theorem invApplyIRStep_lb_eq_dual {α β : 𝒜} (hne : α ≠ β) (σ' : IRScheme 𝒜) :
    invApplyIRStep ⟨.lb, α, β, hne⟩ σ' =
      dualIRScheme (applyIRStep ⟨.re, α, β, hne⟩ (dualIRScheme σ')) :=
  invApplyIRStep_eq_dual_applyIRStep_dual ⟨.lb, α, β, hne⟩ σ'

/-- Explicit `le` time-reversing identity on IRE schemes. -/
theorem invApplyIRStep_le_eq_dual {α β : 𝒜} (hne : α ≠ β) (σ' : IRScheme 𝒜) :
    invApplyIRStep ⟨.le, α, β, hne⟩ σ' =
      dualIRScheme (applyIRStep ⟨.le, β, α, hne.symm⟩ (dualIRScheme σ')) :=
  invApplyIRStep_eq_dual_applyIRStep_dual ⟨.le, α, β, hne⟩ σ'

end StepAction

/-! ### 5. Concrete witnesses on two- and three-interval exchange schemes -/

section Witnesses
/-- Right-beginning cropping step $\Pi_{1, 0}^{\mathrm{rb}}$ on `Fin 2`. -/
@[expose] def fin2ExchangeRBStep : IRElemStep (Fin 2) := ⟨.rb, 1, 0, by decide⟩

/-- `fin2ExchangeRBStep` is applicable to `(fin2ExchangeScheme, fin2ExchangeEndpoints)`. -/
theorem isApplicableIRStep_fin2ExchangeScheme :
    IsApplicableIRStep fin2ExchangeRBStep fin2ExchangeScheme fin2ExchangeEndpoints :=
  ⟨rfl, by change (1 : ℝ) < 2; norm_num⟩

/-- On `fin2ExchangeScheme`, `fin2ExchangeRBStep` realizes the degenerate fixed-scheme case. -/
theorem applyIRStep_fin2ExchangeScheme :
    applyIRStep fin2ExchangeRBStep fin2ExchangeScheme = fin2ExchangeScheme :=
  applyIRStep_rb_eq_self rfl rfl

/-- Standard three-interval exchange scheme `[(0, 1, 2); (2, 1, 0)]` on `Fin 3`. -/
@[expose] def fin3ExchangeScheme : IRScheme (Fin 3) where
  toFun | (0, .b) => (1, .b) | (1, .b) => (2, .b) | (2, .b) => (0, .e)
        | (0, .e) => (1, .e) | (1, .e) => (2, .e) | (2, .e) => (0, .b)
  invFun | (1, .b) => (0, .b) | (2, .b) => (1, .b) | (0, .e) => (2, .b)
         | (1, .e) => (0, .e) | (2, .e) => (1, .e) | (0, .b) => (2, .e)
  left_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl
  right_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

/-- Positive endpoint vector on `[0, 6)` for `fin3ExchangeScheme` (`v₀ = 3`, `v₁ = 2`, `v₂ = 1`). -/
@[expose] def fin3ExchangeEndpoints : IRLabel (Fin 3) → ℝ
  | (0, .b) => 0 | (1, .b) => 3 | (2, .b) => 5 | (0, .e) => 6 | (1, .e) => 3 | (2, .e) => 1

/-- Right-ending cropping step $\Pi_{2, 0}^{\mathrm{re}}$ on `Fin 3`. -/
@[expose] def fin3ExchangeREStep : IRElemStep (Fin 3) := ⟨.re, 2, 0, by decide⟩

/-- `(fin3ExchangeScheme, fin3ExchangeEndpoints)` is a positive three-interval IRE. -/
theorem isPositiveIRE_fin3ExchangeScheme :
    IsPositiveIRE fin3ExchangeScheme fin3ExchangeEndpoints := by
  refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩ <;>
    fin_cases α <;> norm_num [ireLength_def, fin3ExchangeScheme, fin3ExchangeEndpoints]

/-- `fin3ExchangeREStep` is applicable to `(fin3ExchangeScheme, fin3ExchangeEndpoints)`. -/
theorem isApplicableIRStep_fin3ExchangeScheme :
    IsApplicableIRStep fin3ExchangeREStep fin3ExchangeScheme fin3ExchangeEndpoints :=
  ⟨rfl, by norm_num [fin3ExchangeREStep, fin3ExchangeScheme, fin3ExchangeEndpoints]⟩

/-- `fin3ExchangeREStep` moves `fin3ExchangeScheme` nontrivially (`applyIRStep s σ ≠ σ`). -/
theorem applyIRStep_fin3ExchangeScheme_ne :
    applyIRStep fin3ExchangeREStep fin3ExchangeScheme ≠ fin3ExchangeScheme := by
  intro heq; have h0b := Equiv.Perm.ext_iff.mp heq (0, .b)
  rw [fin3ExchangeREStep, applyIRStep_re_eq_swap_mul_swap] at h0b; revert h0b; decide

/-- Updated positive endpoint vector on `[0, 5)` for the stepped scheme (`v' = (2, 2, 1)`). -/
@[expose] def fin3SteppedEndpoints : IRLabel (Fin 3) → ℝ
  | (0, .b) => 0 | (2, .b) => 2 | (1, .b) => 3 | (0, .e) => 5 | (1, .e) => 3 | (2, .e) => 1

/-- Applying `fin3ExchangeREStep` to `fin3ExchangeScheme` produces a positive IRE scheme. -/
theorem isPositiveIRScheme_applyIRStep_fin3ExchangeScheme :
    IsPositiveIRScheme (applyIRStep fin3ExchangeREStep fin3ExchangeScheme) := by
  refine ⟨fin3SteppedEndpoints, fun α ↦ ?_, fun α ↦ ?_⟩ <;> fin_cases α <;>
    simp only [fin3ExchangeREStep, applyIRStep_re_eq_swap_mul_swap, ireLength_def] <;>
    norm_num [Equiv.Perm.mul_apply, Equiv.swap_apply_def, fin3ExchangeScheme, fin3SteppedEndpoints]
end Witnesses

end Dynamics
