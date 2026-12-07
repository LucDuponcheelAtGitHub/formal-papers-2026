module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Piotrovskaya, "From Phase
   Semantics to Base-extension Semantics (and back)", arXiv:2606.13855 (v2),
   https://arxiv.org/abs/2606.13855v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Multiset
public import Papers.arxiv_2606_13855.BaseExtension
import Papers.arxiv_2606_13855.Soundness

/-!
# From Base-Extension Semantics to Phase Semantics

This module formalizes Section 3.2 and the second part of Appendix B of Ekaterina Piotrovskaya,
*From Phase Semantics to Base-extension Semantics (and back)* (`arXiv:2606.13855v2`), proved under
standard Lean axioms:

- The base-to-phase construction `(-)_{\mathbb{P}}` (`Base.toPhaseSpace`, `Base.toPhaseModel`)
  over the commutative monoid `BasePhaseCarrier Atom` of formula multisets with exponential
  submonoid `bangSubmonoid Atom = {!Γ}` and pole `⊥ = {Γ | Γ ⊩_B^∅ ⊥}`.
- Proof that `J ⊆ 1` (`Base.toPhaseSpace_J_subset_one`) and hence `I = J ∩ 1 = J`
  (`Base.toPhaseSpace_I_eq_J`).
- Proof that every support set `Base.supportSet B φ = {Γ | Γ ⊩_B^∅ φ}` is a fact in
  `B.toPhaseSpace` (`Base.isFact_supportSet`, `Base.supportFact`), together with the inclusion and
  intersupport characterizations (`Base.supportFact_le_iff`,
  `Base.supportFact_eq_iff_intersupported`).
- The star interpretation `(-)^* : Form_B → Fact_{B_P}` (`Base.starInterp`), its compatibility
  with the induced phase-model interpretation `A^v = (A^\flat)^*`
  (`Base.toPhaseModel_interp_eq_starInterp`), the full 12-case structural induction proving
  `φ^* = {Γ | Γ ⊩_B^∅ φ}` (`Base.starInterp_eq_supportFact`), and the resulting definable-fact
  corollary `A^v = {Γ | Γ ⊩_B^∅ A^\flat}` (`Base.toPhaseModel_interp_eq_supportFact`).
- The concrete Section 3.2 base example over `{p, q, ⊥}` (`BaseToPhaseAtom`,
  `baseToPhaseExampleBase`) with verified definable-fact memberships and non-triviality
  (`∅ ∉ {Γ | Γ ⊩ q}`).
- The Section 3.2 remark on choosing `J = {∅}` (`Base.toPhaseSpaceTrivialJ`), proving that
  `!{Γ | Γ ⊩ φ} = 0` whenever `¬ (∅ ⊩_B^∅ φ)` (`Base.toPhaseSpaceTrivialJ_bang_eq_zero`) and
  exhibiting a concrete failure of `φ^* = {Γ | Γ ⊩ φ}` on `baseToPhaseExampleBase` at `φ = q`.

## Main declarations

- `Papers.arxiv_2606_13855.BasePhaseCarrier`,
  `Papers.arxiv_2606_13855.bangSubmonoid`
- `Papers.arxiv_2606_13855.Base.toPhaseSpace`,
  `Papers.arxiv_2606_13855.Base.toPhaseSpace_J_subset_one`,
  `Papers.arxiv_2606_13855.Base.toPhaseSpace_I_eq_J`,
  `Papers.arxiv_2606_13855.Base.supportSet`,
  `Papers.arxiv_2606_13855.Base.isFact_supportSet`,
  `Papers.arxiv_2606_13855.Base.supportFact`,
  `Papers.arxiv_2606_13855.Base.supportFact_le_iff`,
  `Papers.arxiv_2606_13855.Base.supportFact_eq_iff_intersupported`,
  `Papers.arxiv_2606_13855.Base.toPhaseModel`
- `Papers.arxiv_2606_13855.Base.starInterp`,
  `Papers.arxiv_2606_13855.Base.toPhaseModel_interp_eq_starInterp`,
  `Papers.arxiv_2606_13855.Base.starInterp_eq_supportFact`,
  `Papers.arxiv_2606_13855.Base.toPhaseModel_interp_eq_supportFact`,
  `Papers.arxiv_2606_13855.Base.toPhaseModel_isValid_iff`
- `Papers.arxiv_2606_13855.BaseToPhaseAtom`,
  `Papers.arxiv_2606_13855.baseToPhaseExampleBase`,
  `Papers.arxiv_2606_13855.zero_notMem_baseToPhaseExample_q`
- `Papers.arxiv_2606_13855.Base.toPhaseSpaceTrivialJ`,
  `Papers.arxiv_2606_13855.Base.toPhaseSpaceTrivialJ_bang_eq_zero`,
  `Papers.arxiv_2606_13855.baseToPhaseExample_supportSet_bang_q_ne_zero`,
  `Papers.arxiv_2606_13855.baseToPhaseExample_toPhaseSpaceTrivialJ_bang_ne_supportFact`

## Source correspondence

- `arxiv_main.tex`:
  - Definition 3.9 (Base to Phase, lines 708–716): `BasePhaseCarrier`, `bangSubmonoid`,
    `Base.toPhaseSpace`, `Base.toPhaseModel`
  - Remark on `I = J` and facts of the form `{Γ | Γ ⊩ φ}` (lines 718–720):
    `Base.toPhaseSpace_J_subset_one`, `Base.toPhaseSpace_I_eq_J`, `Base.isFact_supportSet`,
    `Base.supportFact`
  - Example 3.10 (over `{p, q, ⊥}`, lines 722–736): `BaseToPhaseAtom`, `baseToPhaseExampleBase`,
    `zero_mem_baseToPhaseExample_p`–`zero_notMem_baseToPhaseExample_q`
  - Lemma 3.11 (star interpretation and valuation compatibility, lines 738–762):
    `Base.starInterp`, `Base.toPhaseModel_interp_eq_starInterp`
  - Lemma 3.12 (lines 766–782 and Appendix B, lines 1286–1331):
    `Base.starInterp_eq_supportFact`
  - Corollary 3.13 (lines 786–788): `Base.toPhaseModel_interp_eq_supportFact`
  - Remark 3.14 (on `J = {∅}`, lines 790–792): `Base.toPhaseSpaceTrivialJ`,
    `Base.toPhaseSpaceTrivialJ_bang_eq_zero`,
    `baseToPhaseExample_supportSet_bang_q_ne_zero`,
    `baseToPhaseExample_toPhaseSpaceTrivialJ_bang_ne_supportFact`

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2606_13855

universe u v

/-! ### Base-to-Phase Carrier Monoid and Exponential Submonoid -/

/-- The commutative monoid `(Multiset (Formula Atom), +, 0)` viewed multiplicatively as the
carrier of the phase space induced by an atomic base over `Atom`. -/
abbrev BasePhaseCarrier (Atom : Type v) :=
  Multiplicative (Multiset (Formula Atom))

/-- The exponential submonoid `J = {!Γ | Γ is a multiset of formulas}` of `BasePhaseCarrier Atom`,
consisting of all formula multisets every member of which is a `!`-formula. -/
@[expose]
def bangSubmonoid (Atom : Type v) : Submonoid (BasePhaseCarrier Atom) where
  carrier := {Γ | ∀ φ ∈ Multiplicative.toAdd Γ, ∃ ψ, φ = Formula.bang ψ}
  one_mem' := by
    intro φ hφ
    rw [toAdd_one] at hφ
    exact False.elim (Multiset.notMem_zero φ hφ)
  mul_mem' := by
    intro Γ Δ hΓ hΔ φ hφ
    rw [toAdd_mul, Multiset.mem_add] at hφ
    exact hφ.elim (hΓ φ) (hΔ φ)

/-- Membership in `bangSubmonoid Atom` holds iff every formula in the multiset is a `!`-formula. -/
@[simp, grind =]
theorem mem_bangSubmonoid_iff {Atom : Type v} {Γ : BasePhaseCarrier Atom} :
    Γ ∈ bangSubmonoid Atom ↔ ∀ φ ∈ Multiplicative.toAdd Γ, ∃ ψ, φ = Formula.bang ψ :=
  Iff.rfl

/-- Every singleton multiset `{!φ}` belongs to `bangSubmonoid Atom`. -/
theorem ofAdd_singleton_bang_mem_bangSubmonoid {Atom : Type v} (φ : Formula Atom) :
    Multiplicative.ofAdd ({φ.bang} : Multiset (Formula Atom)) ∈ bangSubmonoid Atom := by
  rw [mem_bangSubmonoid_iff]
  intro χ hχ
  rw [toAdd_ofAdd, Multiset.mem_singleton] at hχ
  exact ⟨φ, hχ⟩

namespace Base

variable {At : Type u} {Atom : Type v}

/-! ### Base-to-Phase Construction -/

/-- The classical phase space `B_P` induced by an atomic base `B`: carrier
`BasePhaseCarrier Atom`, pole `⊥ = {Γ | Γ ⊩_B^∅ ⊥}`, and exponential submonoid
`J = bangSubmonoid Atom`. -/
@[expose]
def toPhaseSpace (B : Base At Atom) : PhaseSpace (BasePhaseCarrier Atom) where
  botSet := {Γ | B.ContextSupports (Multiplicative.toAdd Γ) 0 .bot}
  J := bangSubmonoid Atom
  weak_idempotent := by
    intro j hj Γ hΓ Δ hΔ
    apply hΓ Δ
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hjj : Δ * (j * j) ∈ {Θ | B.ContextSupports (Multiplicative.toAdd Θ) 0 .bot} :=
      hΔ (j * j) (Set.mem_singleton (j * j))
    change B.ContextSupports (Multiplicative.toAdd (Δ * j)) 0 .bot
    rw [toAdd_mul]
    have hjj' :
        B.ContextSupports
          (Multiplicative.toAdd Δ + Multiplicative.toAdd j + Multiplicative.toAdd j) 0 .bot := by
      simpa only [Set.mem_ofPred_eq, toAdd_mul, add_assoc] using hjj
    exact Base.ContextSupports.ctr_bang_multiset hj hjj'

/-- Definitional unfolding of the pole of `B.toPhaseSpace`. -/
theorem toPhaseSpace_botSet (B : Base At Atom) :
    B.toPhaseSpace.botSet = {Γ | B.ContextSupports (Multiplicative.toAdd Γ) 0 .bot} :=
  rfl

/-- Membership in the pole of `B.toPhaseSpace` is equivalent to `Γ ⊩_B^∅ ⊥`. -/
@[simp, grind =]
theorem mem_toPhaseSpace_botSet_iff (B : Base At Atom) (Γ : BasePhaseCarrier Atom) :
    Γ ∈ B.toPhaseSpace.botSet ↔ B.ContextSupports (Multiplicative.toAdd Γ) 0 .bot
    := by rfl

/-- The exponential submonoid of `B.toPhaseSpace` is `bangSubmonoid Atom`. -/
@[simp, grind =]
theorem toPhaseSpace_J (B : Base At Atom) :
    B.toPhaseSpace.J = bangSubmonoid Atom :=
  rfl

/-- Every multiset of `!`-formulas lies in the multiplicative unit fact `1` of `B.toPhaseSpace`. -/
theorem toPhaseSpace_J_subset_one (B : Base At Atom) :
    (bangSubmonoid Atom : Set (BasePhaseCarrier Atom)) ⊆
      (PhaseSpace.Fact.one B.toPhaseSpace : Set (BasePhaseCarrier Atom)) := by
  intro Γ hΓ Δ hΔ
  rw [mem_toPhaseSpace_botSet_iff] at hΔ ⊢
  rw [toAdd_mul]
  have h1 : B.ContextSupports (Multiplicative.toAdd Γ) 0 .one :=
    ContextSupports.wk_bang_multiset B hΓ
  simpa only [add_zero] using h1.oneElim hΔ

/-- In `B.toPhaseSpace`, `I = 1 ∩ J` coincides with `J = bangSubmonoid Atom`. -/
theorem toPhaseSpace_I_eq_J (B : Base At Atom) :
    B.toPhaseSpace.I = (bangSubmonoid Atom : Set (BasePhaseCarrier Atom)) :=
  Set.inter_eq_right.mpr B.toPhaseSpace_J_subset_one

/-- Membership in `B.toPhaseSpace.I` holds iff every formula in the multiset is a `!`-formula. -/
@[simp, grind =]
theorem mem_toPhaseSpace_I_iff (B : Base At Atom) (Γ : BasePhaseCarrier Atom) :
    Γ ∈ B.toPhaseSpace.I ↔ ∀ φ ∈ Multiplicative.toAdd Γ, ∃ ψ, φ = Formula.bang ψ := by
  rw [B.toPhaseSpace_I_eq_J]
  exact Iff.rfl

/-- The support subset `{Γ | Γ ⊩_B^∅ φ}` of `BasePhaseCarrier Atom` determined by `φ`. -/
@[expose]
def supportSet (B : Base At Atom) (φ : Formula Atom) : Set (BasePhaseCarrier Atom) :=
  {Γ | B.ContextSupports (Multiplicative.toAdd Γ) 0 φ}

/-- Definitional unfolding of `Base.supportSet`. -/
theorem supportSet_def (B : Base At Atom) (φ : Formula Atom) :
    B.supportSet φ = {Γ | B.ContextSupports (Multiplicative.toAdd Γ) 0 φ} :=
  rfl

/-- Membership in `B.supportSet φ` is equivalent to `Γ ⊩_B^∅ φ`. -/
@[simp, grind =]
theorem mem_supportSet_iff (B : Base At Atom) (φ : Formula Atom) (Γ : BasePhaseCarrier Atom) :
    Γ ∈ B.supportSet φ ↔ B.ContextSupports (Multiplicative.toAdd Γ) 0 φ := by rfl

private theorem contextSupports_cons_of_mul_singleton {B : Base At Atom}
    {Γ : BasePhaseCarrier Atom} {φ : Formula Atom}
    (h : Γ * Multiplicative.ofAdd ({φ} : Multiset (Formula Atom)) ∈ B.toPhaseSpace.botSet) :
    B.ContextSupports (φ ::ₘ Multiplicative.toAdd Γ) 0 .bot := by
  rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_ofAdd] at h
  have heq : φ ::ₘ Multiplicative.toAdd Γ = Multiplicative.toAdd Γ + {φ} := by
    rw [← Multiset.singleton_add, add_comm]
  rwa [heq]

/-- Every support subset `{Γ | Γ ⊩_B^∅ φ}` is a fact in `B.toPhaseSpace`. -/
theorem isFact_supportSet (B : Base At Atom) (φ : Formula Atom) :
    B.toPhaseSpace.IsFact (B.supportSet φ) := by
  rw [PhaseSpace.isFact_iff]
  apply Set.Subset.antisymm _ (B.toPhaseSpace.subset_biorth (B.supportSet φ))
  intro S hS
  rw [mem_supportSet_iff]
  have hΔ : Multiplicative.ofAdd ({φ.perp} : Multiset (Formula Atom)) ∈
      B.toPhaseSpace.orth (B.supportSet φ) := by
    intro Γ hΓ
    rw [mem_supportSet_iff] at hΓ
    rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_ofAdd]
    simpa only [add_zero, add_comm] using hΓ.cut (B.contextSupports_pair_perp_bot φ)
  exact ContextSupports.raa (contextSupports_cons_of_mul_singleton (hS _ hΔ))

/-- The support subset `{Γ | Γ ⊩_B^∅ φ}` packaged as a fact in `B.toPhaseSpace`. -/
@[expose]
def supportFact (B : Base At Atom) (φ : Formula Atom) : B.toPhaseSpace.Fact :=
  ⟨B.supportSet φ, B.isFact_supportSet φ⟩

/-- Underlying carrier of `B.supportFact φ`. -/
@[simp, grind =]
theorem coe_supportFact (B : Base At Atom) (φ : Formula Atom) :
    (B.supportFact φ : Set (BasePhaseCarrier Atom)) = B.supportSet φ :=
  rfl

/-- Membership in `B.supportFact φ` is equivalent to `Γ ⊩_B^∅ φ`. -/
@[simp, grind =]
theorem mem_supportFact_iff (B : Base At Atom) (φ : Formula Atom) (Γ : BasePhaseCarrier Atom) :
    Γ ∈ B.supportFact φ ↔ B.ContextSupports (Multiplicative.toAdd Γ) 0 φ := by rfl

private theorem ofAdd_singleton_mem_supportFact (B : Base At Atom) (φ : Formula Atom) :
    Multiplicative.ofAdd ({φ} : Multiset (Formula Atom)) ∈
      (B.supportFact φ : Set (BasePhaseCarrier Atom)) := by
  rw [SetLike.mem_coe, mem_supportFact_iff, toAdd_ofAdd]
  exact B.contextSupports_self φ

/-- Inclusion of support facts characterizes single-premise semantic entailment:
`{Γ | Γ ⊩_B^∅ φ} ⊆ {Γ | Γ ⊩_B^∅ ψ}` if and only if `φ ⊩_B^∅ ψ`. -/
theorem supportFact_le_iff (B : Base At Atom) (φ ψ : Formula Atom) :
    (B.supportFact φ : Set (BasePhaseCarrier Atom)) ⊆ B.supportFact ψ ↔
      B.ContextSupports {φ} 0 ψ := by
  constructor
  · intro hsub
    have hmem := hsub (B.ofAdd_singleton_mem_supportFact φ)
    simpa only [SetLike.mem_coe, mem_supportFact_iff, toAdd_ofAdd] using hmem
  · intro hφψ Γ hΓ
    rw [SetLike.mem_coe, mem_supportFact_iff] at hΓ ⊢
    have hcut := hΓ.cut (by rw [Multiset.cons_zero]; exact hφψ)
    simpa using hcut

/-- Equality of support facts coincides with intersupport in `B`:
`{Γ | Γ ⊩_B^∅ φ} = {Γ | Γ ⊩_B^∅ ψ}` if and only if `φ ⊣⊢_B ψ`. -/
theorem supportFact_eq_iff_intersupported (B : Base At Atom) (φ ψ : Formula Atom) :
    B.supportFact φ = B.supportFact ψ ↔ B.Intersupported φ ψ := by
  constructor
  · intro heq
    refine ⟨(B.supportFact_le_iff φ ψ).mp ?_, (B.supportFact_le_iff ψ φ).mp ?_⟩
    · rw [heq]
    · rw [heq]
  · rintro ⟨h1, h2⟩
    apply SetLike.ext'
    exact Set.Subset.antisymm ((B.supportFact_le_iff φ ψ).mpr h1)
      ((B.supportFact_le_iff ψ φ).mpr h2)

/-- Orthogonal complement of a support fact equals the support fact of the negated formula:
`{Γ | Γ ⊩_B^∅ α}^\bot = {Γ | Γ ⊩_B^∅ α^\bot}`. -/
theorem supportFact_perp (B : Base At Atom) (α : Formula Atom) :
    (B.supportFact α).perp = B.supportFact α.perp := by
  apply PhaseSpace.Fact.ext
  intro Γ
  rw [mem_supportFact_iff]
  change Γ ∈ B.toPhaseSpace.orth (B.supportFact α) ↔ _
  rw [PhaseSpace.mem_orth]
  constructor
  · intro h
    exact ContextSupports.perpIntro
      (contextSupports_cons_of_mul_singleton (h _ (B.ofAdd_singleton_mem_supportFact α)))
  · intro hΓ Δ hΔ
    rw [SetLike.mem_coe, mem_supportFact_iff] at hΔ
    rw [mem_toPhaseSpace_botSet_iff, toAdd_mul]
    simpa only [add_zero, add_comm] using hΔ.perpElim hΓ

/-- The phase model `B_P` induced by an atomic base `B`, with valuation
`v(a) = {Γ | Γ ⊩_B^∅ ♭(a)}`. -/
@[expose]
def toPhaseModel (B : Base At Atom) : PhaseModel At (BasePhaseCarrier Atom) where
  toPhaseSpace := B.toPhaseSpace
  val a := B.supportFact (.atom (B.val a))

/-- The underlying phase space of `B.toPhaseModel` is `B.toPhaseSpace`. -/
@[simp, grind =]
theorem toPhaseModel_toPhaseSpace (B : Base At Atom) :
    B.toPhaseModel.toPhaseSpace = B.toPhaseSpace :=
  rfl

/-- The valuation of `B.toPhaseModel` sends `a` to `B.supportFact (.atom (B.val a))`. -/
@[simp, grind =]
theorem toPhaseModel_val (B : Base At Atom) (a : At) :
    B.toPhaseModel.val a = B.supportFact (.atom (B.val a)) :=
  rfl

/-! ### Star Interpretation `(-)^*` and Support-Fact Identification -/

/-- The recursive star interpretation `(-)^* : Form_B → Fact_{B_P}` interpreting formulas over `B`
inside the induced phase space `B.toPhaseSpace`. -/
@[expose]
def starInterp (B : Base At Atom) : Formula Atom → B.toPhaseSpace.Fact
  | .atom p => B.supportFact (.atom p)
  | .perp φ => (B.starInterp φ).perp
  | .tensor φ ψ => (B.starInterp φ).tensor (B.starInterp ψ)
  | .one => PhaseSpace.Fact.one B.toPhaseSpace
  | .parr φ ψ => (B.starInterp φ).parr (B.starInterp ψ)
  | .bot => PhaseSpace.Fact.bot B.toPhaseSpace
  | .oplus φ ψ => (B.starInterp φ).oplus (B.starInterp ψ)
  | .zero => PhaseSpace.Fact.zero B.toPhaseSpace
  | .withOp φ ψ => (B.starInterp φ).withOp (B.starInterp ψ)
  | .top => PhaseSpace.Fact.top B.toPhaseSpace
  | .bang φ => (B.starInterp φ).bang
  | .quest φ => (B.starInterp φ).quest

@[simp, grind =]
theorem starInterp_atom (B : Base At Atom) (p : Atom) :
    B.starInterp (.atom p) = B.supportFact (.atom p) := rfl

@[simp, grind =]
theorem starInterp_perp (B : Base At Atom) (φ : Formula Atom) :
    B.starInterp φ.perp = (B.starInterp φ).perp := rfl

@[simp, grind =]
theorem starInterp_tensor (B : Base At Atom) (φ ψ : Formula Atom) :
    B.starInterp (φ.tensor ψ) = (B.starInterp φ).tensor (B.starInterp ψ) := rfl

@[simp, grind =]
theorem starInterp_one (B : Base At Atom) :
    B.starInterp .one = PhaseSpace.Fact.one B.toPhaseSpace := rfl

@[simp, grind =]
theorem starInterp_parr (B : Base At Atom) (φ ψ : Formula Atom) :
    B.starInterp (φ.parr ψ) = (B.starInterp φ).parr (B.starInterp ψ) := rfl

@[simp, grind =]
theorem starInterp_bot (B : Base At Atom) :
    B.starInterp .bot = PhaseSpace.Fact.bot B.toPhaseSpace := rfl

@[simp, grind =]
theorem starInterp_oplus (B : Base At Atom) (φ ψ : Formula Atom) :
    B.starInterp (φ.oplus ψ) = (B.starInterp φ).oplus (B.starInterp ψ) := rfl

@[simp, grind =]
theorem starInterp_zero (B : Base At Atom) :
    B.starInterp .zero = PhaseSpace.Fact.zero B.toPhaseSpace := rfl

@[simp, grind =]
theorem starInterp_withOp (B : Base At Atom) (φ ψ : Formula Atom) :
    B.starInterp (φ.withOp ψ) = (B.starInterp φ).withOp (B.starInterp ψ) := rfl

@[simp, grind =]
theorem starInterp_top (B : Base At Atom) :
    B.starInterp .top = PhaseSpace.Fact.top B.toPhaseSpace := rfl

@[simp, grind =]
theorem starInterp_bang (B : Base At Atom) (φ : Formula Atom) :
    B.starInterp φ.bang = (B.starInterp φ).bang := rfl

@[simp, grind =]
theorem starInterp_quest (B : Base At Atom) (φ : Formula Atom) :
    B.starInterp φ.quest = (B.starInterp φ).quest := rfl

/-- Valuation-extension compatibility: for every formula `A : Formula At`, its interpretation
`A^v` in `B.toPhaseModel` equals `(A^\flat)^*`. -/
theorem toPhaseModel_interp_eq_starInterp (B : Base At Atom) (A : Formula At) :
    B.toPhaseModel.interp A = B.starInterp (B.interpFormula A) := by
  induction A with
  | atom a => rfl
  | perp α ih => simp [ih]
  | tensor α β ihα ihβ => simp [ihα, ihβ]
  | one => rfl
  | parr α β ihα ihβ => simp [ihα, ihβ]
  | bot => rfl
  | oplus α β ihα ihβ => simp [ihα, ihβ]
  | zero => rfl
  | withOp α β ihα ihβ => simp [ihα, ihβ]
  | top => rfl
  | bang α ih => simp [ih]
  | quest α ih => simp [ih]

/-- For every base `B` and every formula `φ : Formula Atom`, the phase-space interpretation
`φ^*` coincides with the support fact `{Γ | Γ ⊩_B^∅ φ}`. -/
theorem starInterp_eq_supportFact (B : Base At Atom) (φ : Formula Atom) :
    B.starInterp φ = B.supportFact φ := by
  induction φ with
  | atom p => rfl
  | bot =>
    apply PhaseSpace.Fact.ext
    intro Γ
    rfl
  | perp α ih =>
    rw [starInterp_perp, ih, B.supportFact_perp α]
  | tensor α β ihα ihβ =>
    rw [starInterp_tensor, ihα, ihβ]
    apply PhaseSpace.Fact.ext
    intro Γ
    rw [mem_supportFact_iff]
    change Γ ∈ B.toPhaseSpace.biorth
      ((B.supportFact α : Set (BasePhaseCarrier Atom)) * B.supportFact β) ↔ _
    rw [PhaseSpace.biorth_def, PhaseSpace.mem_orth]
    constructor
    · intro hΓ
      have hΔ : Multiplicative.ofAdd ({(α.tensor β).perp} : Multiset (Formula Atom)) ∈
          B.toPhaseSpace.orth
            ((B.supportFact α : Set (BasePhaseCarrier Atom)) * B.supportFact β) := by
        rintro _ ⟨S, hS, Θ, hΘ, rfl⟩
        rw [SetLike.mem_coe, mem_supportFact_iff] at hS hΘ
        rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_mul, toAdd_ofAdd]
        have hten : B.ContextSupports (Multiplicative.toAdd S + Multiplicative.toAdd Θ) 0
            (α.tensor β) := by
          simpa only [add_zero] using hS.tensorIntro hΘ
        have hbot := hten.perpElim (B.contextSupports_self (α.tensor β).perp)
        have heq : {(α.tensor β).perp} + (Multiplicative.toAdd S + Multiplicative.toAdd Θ) =
            Multiplicative.toAdd S + Multiplicative.toAdd Θ + {(α.tensor β).perp} := by
          ac_rfl
        simpa only [add_zero, heq] using hbot
      exact ContextSupports.raa (contextSupports_cons_of_mul_singleton (hΓ _ hΔ))
    · intro hΓ Δ hΔ
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul]
      have hΔαβ := hΔ _ (Set.mul_mem_mul (B.ofAdd_singleton_mem_supportFact α)
        (B.ofAdd_singleton_mem_supportFact β))
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd] at hΔαβ
      have hΔ' : B.ContextSupports (α ::ₘ β ::ₘ Multiplicative.toAdd Δ) 0 .bot := by
        have heq : α ::ₘ β ::ₘ Multiplicative.toAdd Δ =
            Multiplicative.toAdd Δ + ({α} + {β}) := by
          simp only [← Multiset.singleton_add]
          ac_rfl
        rwa [heq]
      simpa only [add_zero] using hΓ.tensorElim hΔ'
  | one =>
    apply PhaseSpace.Fact.ext
    intro Γ
    rw [mem_supportFact_iff]
    change Γ ∈ B.toPhaseSpace.orth B.toPhaseSpace.botSet ↔ _
    rw [PhaseSpace.mem_orth]
    constructor
    · intro hΓ
      have hbot_self : Multiplicative.ofAdd ({Formula.bot} : Multiset (Formula Atom)) ∈
          B.toPhaseSpace.botSet := by
        rw [mem_toPhaseSpace_botSet_iff, toAdd_ofAdd]
        exact B.contextSupports_self .bot
      have hΓbot := hΓ (Multiplicative.ofAdd {.bot}) hbot_self
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_ofAdd] at hΓbot
      rw [contextSupports_def] at hΓbot ⊢
      intro C hBC L hL
      rw [zero_add, supports_one_iff]
      intro D hCD K hK
      have hLK : D.SupportsMultiset (L + K) (Multiplicative.toAdd Γ + {.bot}) :=
        (hL.mono hCD).add ((D.supportsMultiset_singleton_iff K .bot).mpr hK)
      simpa only [zero_add] using hΓbot D (hBC.trans hCD) (L + K) hLK
    · intro hΓ Δ hΔ
      rw [mem_toPhaseSpace_botSet_iff] at hΔ ⊢
      rw [toAdd_mul]
      simpa only [add_zero] using hΓ.oneElim hΔ
  | parr α β ihα ihβ =>
    rw [starInterp_parr, ihα, ihβ]
    apply PhaseSpace.Fact.ext
    intro Γ
    rw [mem_supportFact_iff]
    change Γ ∈ B.toPhaseSpace.orth
      (B.toPhaseSpace.orth (B.supportFact α) * B.toPhaseSpace.orth (B.supportFact β)) ↔ _
    have hαp : B.toPhaseSpace.orth (B.supportFact α) =
        (B.supportFact α.perp : Set (BasePhaseCarrier Atom)) := by
      rw [← PhaseSpace.Fact.coe_perp, B.supportFact_perp α]
    have hβp : B.toPhaseSpace.orth (B.supportFact β) =
        (B.supportFact β.perp : Set (BasePhaseCarrier Atom)) := by
      rw [← PhaseSpace.Fact.coe_perp, B.supportFact_perp β]
    rw [hαp, hβp, PhaseSpace.mem_orth]
    constructor
    · intro hΓ
      have hbot := hΓ _ (Set.mul_mem_mul (B.ofAdd_singleton_mem_supportFact α.perp)
        (B.ofAdd_singleton_mem_supportFact β.perp))
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd] at hbot
      apply ContextSupports.parrIntro
      have heq : α.perp ::ₘ β.perp ::ₘ Multiplicative.toAdd Γ =
          Multiplicative.toAdd Γ + ({α.perp} + {β.perp}) := by
        simp only [← Multiset.singleton_add]
        ac_rfl
      rwa [heq]
    · rintro hΓ _ ⟨Δ, hΔ, S, hS, rfl⟩
      rw [SetLike.mem_coe, mem_supportFact_iff] at hΔ hS
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_mul]
      rw [contextSupports_def] at hΓ hΔ hS ⊢
      intro C hBC K hK
      rw [zero_add]
      rw [supportsMultiset_add_iff] at hK
      rcases hK with ⟨L, KM, rfl, hL, hKM⟩
      rw [supportsMultiset_add_iff] at hKM
      rcases hKM with ⟨K₁, M, rfl, hK₁, hM⟩
      have hparr : C.Supports L (α.parr β) := by
        simpa only [zero_add] using hΓ C hBC L hL
      have hαbot : C.ContextSupports {α} K₁ .bot :=
        (C.supports_perp_iff K₁ α).mp (by simpa only [zero_add] using hΔ C hBC K₁ hK₁)
      have hβbot : C.ContextSupports {β} M .bot :=
        (C.supports_perp_iff M β).mp (by simpa only [zero_add] using hS C hBC M hM)
      rw [supports_parr_iff] at hparr
      have hres := hparr C C.isExtension_refl K₁ M hαbot hβbot
      rwa [add_assoc] at hres
  | oplus α β ihα ihβ =>
    rw [starInterp_oplus, ihα, ihβ]
    apply PhaseSpace.Fact.ext
    intro Γ
    rw [mem_supportFact_iff]
    change Γ ∈ B.toPhaseSpace.biorth
      ((B.supportFact α : Set (BasePhaseCarrier Atom)) ∪ B.supportFact β) ↔ _
    rw [PhaseSpace.biorth_def, PhaseSpace.mem_orth]
    constructor
    · intro hΓ
      have hΔ : Multiplicative.ofAdd ({(α.oplus β).perp} : Multiset (Formula Atom)) ∈
          B.toPhaseSpace.orth
            ((B.supportFact α : Set (BasePhaseCarrier Atom)) ∪ B.supportFact β) := by
        intro S hS
        rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_ofAdd]
        have hSop : B.ContextSupports (Multiplicative.toAdd S) 0 (α.oplus β) := by
          rcases hS with hSα | hSβ
          · exact ((B.mem_supportFact_iff α S).mp hSα).oplusIntroLeft
          · exact ((B.mem_supportFact_iff β S).mp hSβ).oplusIntroRight
        simpa only [add_zero, add_comm] using
          hSop.perpElim (B.contextSupports_self (α.oplus β).perp)
      exact ContextSupports.raa (contextSupports_cons_of_mul_singleton (hΓ _ hΔ))
    · intro hΓ Δ hΔ
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul]
      have hΔα' := contextSupports_cons_of_mul_singleton
        (hΔ _ (Or.inl (B.ofAdd_singleton_mem_supportFact α)))
      have hΔβ' := contextSupports_cons_of_mul_singleton
        (hΔ _ (Or.inr (B.ofAdd_singleton_mem_supportFact β)))
      simpa only [add_zero] using hΓ.oplusElim hΔα' hΔβ'
  | zero =>
    apply PhaseSpace.Fact.ext
    intro Γ
    rw [mem_supportFact_iff]
    change Γ ∈ B.toPhaseSpace.orth Set.univ ↔ _
    rw [PhaseSpace.mem_orth]
    constructor
    · intro hΓ
      have hΓtop := hΓ (Multiplicative.ofAdd {.top}) (Set.mem_univ _)
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_ofAdd] at hΓtop
      rw [contextSupports_def] at hΓtop ⊢
      intro C hBC L hL
      rw [zero_add, supports_zero_iff]
      intro K
      have hLK : C.SupportsMultiset (L + K) (Multiplicative.toAdd Γ + {.top}) :=
        hL.add ((C.supportsMultiset_singleton_iff K .top).mpr (C.supports_top K))
      simpa only [zero_add] using hΓtop C hBC (L + K) hLK
    · intro hΓ Δ _
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul]
      simpa only [add_zero] using
        hΓ.zeroElim (Δ := Multiplicative.toAdd Δ) (M := 0) (χ := .bot)
  | withOp α β ihα ihβ =>
    rw [starInterp_withOp, ihα, ihβ]
    apply PhaseSpace.Fact.ext
    intro Γ
    rw [mem_supportFact_iff]
    change Γ ∈ (B.supportFact α : Set (BasePhaseCarrier Atom)) ∩ B.supportFact β ↔ _
    rw [Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, mem_supportFact_iff,
      mem_supportFact_iff]
    exact ⟨fun ⟨hα, hβ⟩ ↦ hα.withIntro hβ, fun h ↦ ⟨h.withElimLeft, h.withElimRight⟩⟩
  | top =>
    apply PhaseSpace.Fact.ext
    intro Γ
    rw [mem_supportFact_iff]
    change Γ ∈ (Set.univ : Set (BasePhaseCarrier Atom)) ↔ _
    exact ⟨fun _ ↦ ContextSupports.topIntro B (Multiplicative.toAdd Γ) 0,
      fun _ ↦ Set.mem_univ Γ⟩
  | bang α ih =>
    rw [starInterp_bang, ih]
    apply PhaseSpace.Fact.ext
    intro Γ
    rw [mem_supportFact_iff]
    change Γ ∈ B.toPhaseSpace.biorth
      ((B.supportFact α : Set (BasePhaseCarrier Atom)) ∩ B.toPhaseSpace.I) ↔ _
    rw [PhaseSpace.biorth_def, PhaseSpace.mem_orth]
    constructor
    · intro hΓ
      have hΔ : Multiplicative.ofAdd ({α.bang.perp} : Multiset (Formula Atom)) ∈
          B.toPhaseSpace.orth
            ((B.supportFact α : Set (BasePhaseCarrier Atom)) ∩ B.toPhaseSpace.I) := by
        rintro S ⟨hSα, hSI⟩
        rw [SetLike.mem_coe, mem_supportFact_iff] at hSα
        rw [mem_toPhaseSpace_I_iff] at hSI
        rw [mem_toPhaseSpace_botSet_iff, toAdd_mul, toAdd_ofAdd]
        simpa only [add_zero, add_comm] using
          (hSα.bangIntro_multiset hSI).perpElim (B.contextSupports_self α.bang.perp)
      exact ContextSupports.raa (contextSupports_cons_of_mul_singleton (hΓ _ hΔ))
    · intro hΓ Δ hΔ
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul]
      have hS : Multiplicative.ofAdd ({α.bang} : Multiset (Formula Atom)) ∈
          (B.supportFact α : Set (BasePhaseCarrier Atom)) ∩ B.toPhaseSpace.I := by
        refine ⟨?_, ?_⟩
        · rw [SetLike.mem_coe, mem_supportFact_iff, toAdd_ofAdd]
          exact (B.contextSupports_self α.bang).bangElim
        · rw [B.toPhaseSpace_I_eq_J]
          exact ofAdd_singleton_bang_mem_bangSubmonoid α
      have hΔ' := contextSupports_cons_of_mul_singleton (hΔ _ hS)
      simpa only [add_zero] using hΓ.cut hΔ'
  | quest α ih =>
    rw [starInterp_quest, ih]
    apply PhaseSpace.Fact.ext
    intro Γ
    rw [mem_supportFact_iff]
    change Γ ∈ B.toPhaseSpace.orth
      (B.toPhaseSpace.orth (B.supportFact α) ∩ B.toPhaseSpace.I) ↔ _
    have hαp : B.toPhaseSpace.orth (B.supportFact α) =
        (B.supportFact α.perp : Set (BasePhaseCarrier Atom)) := by
      rw [← PhaseSpace.Fact.coe_perp, B.supportFact_perp α]
    rw [hαp, PhaseSpace.mem_orth]
    constructor
    · intro hΓ
      have hΔ : Multiplicative.ofAdd ({α.perp.bang} : Multiset (Formula Atom)) ∈
          (B.supportFact α.perp : Set (BasePhaseCarrier Atom)) ∩ B.toPhaseSpace.I := by
        refine ⟨?_, ?_⟩
        · rw [SetLike.mem_coe, mem_supportFact_iff, toAdd_ofAdd]
          exact (B.contextSupports_self α.perp.bang).bangElim
        · rw [B.toPhaseSpace_I_eq_J]
          exact ofAdd_singleton_bang_mem_bangSubmonoid α.perp
      exact ContextSupports.contextSupports_quest_of_bang_perp_bot
        (contextSupports_cons_of_mul_singleton (hΓ _ hΔ))
    · rintro hΓ Δ ⟨hΔαp, hΔI⟩
      rw [SetLike.mem_coe, mem_supportFact_iff] at hΔαp
      rw [mem_toPhaseSpace_I_iff] at hΔI
      rw [mem_toPhaseSpace_botSet_iff, toAdd_mul]
      have hΔbang : B.ContextSupports (Multiplicative.toAdd Δ) 0 α.perp.bang :=
        hΔαp.bangIntro_multiset hΔI
      have hdual : B.ContextSupports {α.perp.bang} 0 α.quest.perp :=
        (B.intersupported_perp_quest_bang_perp α).2
      have hΔqp : B.ContextSupports (Multiplicative.toAdd Δ) 0 α.quest.perp := by
        have hcut := hΔbang.cut (by rw [Multiset.cons_zero]; exact hdual)
        simpa using hcut
      simpa only [add_zero] using hΓ.perpElim hΔqp

/-- Every definable fact `A^v` in `B.toPhaseModel` equals the support fact
`{Γ | Γ ⊩_B^∅ A^\flat}`. -/
theorem toPhaseModel_interp_eq_supportFact (B : Base At Atom) (A : Formula At) :
    B.toPhaseModel.interp A = B.supportFact (B.interpFormula A) := by
  rw [B.toPhaseModel_interp_eq_starInterp A, B.starInterp_eq_supportFact (B.interpFormula A)]

/-- Every definable fact of `B.toPhaseModel` has the form `B.supportFact φ` for some formula
`φ : Formula Atom`. -/
theorem definableFacts_toPhaseModel_subset (B : Base At Atom) {X : B.toPhaseSpace.Fact}
    (hX : X ∈ B.toPhaseModel.definableFacts) :
    ∃ φ : Formula Atom, X = B.supportFact φ := by
  rcases hX with ⟨A, rfl⟩
  exact ⟨B.interpFormula A, B.toPhaseModel_interp_eq_supportFact A⟩

/-- A formula `A : Formula At` is valid in `B.toPhaseModel` if and only if `A^\flat` is valid in
`B` from the empty context. -/
theorem toPhaseModel_isValid_iff (B : Base At Atom) (A : Formula At) :
    B.toPhaseModel.IsValid A ↔ B.IsValidInBase 0 (B.interpFormula A) := by
  rw [PhaseModel.isValid_def, B.toPhaseModel_interp_eq_supportFact]
  change (1 : BasePhaseCarrier Atom) ∈ B.supportFact (B.interpFormula A) ↔ _
  rw [mem_supportFact_iff, toAdd_one, isValidInBase_def]

end Base

/-! ### Concrete Base-to-Phase Example -/

/-- Atomic propositions `{p, q, ⊥}` for the concrete base-to-phase example. -/
inductive BaseToPhaseAtom : Type
  /-- Atom `p`. -/
  | p : BaseToPhaseAtom
  /-- Atom `q`. -/
  | q : BaseToPhaseAtom
  /-- Designated falsity atom `⊥`. -/
  | bot : BaseToPhaseAtom
  deriving DecidableEq

/-- The custom rules `{ ⊢ p } ∪ { (L ⊢ q) / (L ⊢ p) }_L` of the base-to-phase example. -/
@[expose]
def baseToPhaseExampleCustomRules : Set (Rule BaseToPhaseAtom) :=
  {r | r = ⟨[], 0, BaseToPhaseAtom.p⟩ ∨
    ∃ L : Multiset BaseToPhaseAtom,
      r = ⟨[Sequent.ofCtx L BaseToPhaseAtom.q], L, BaseToPhaseAtom.p⟩}

/-- The concrete atomic base over `{p, q, ⊥}` with identity valuation and custom rules
`⊢ p` and `(L ⊢ q) / (L ⊢ p)` for all atomic multisets `L`. -/
@[expose]
def baseToPhaseExampleBase : Base BaseToPhaseAtom BaseToPhaseAtom where
  rules :=
    baseToPhaseExampleCustomRules ∪
      {r | ∃ a, r = Rule.ax a} ∪
      {r | ∃ K L a b, r = Rule.subs K L a b}
  bot := BaseToPhaseAtom.bot
  val := id
  ax_mem a := Or.inl (Or.inr ⟨a, rfl⟩)
  subs_mem K L a b := Or.inr ⟨K, L, a, b, rfl⟩

/-- `⊢ p` is derivable in `baseToPhaseExampleBase`. -/
theorem derives_baseToPhaseExample_zero_p :
    baseToPhaseExampleBase.Derives 0 BaseToPhaseAtom.p := by
  refine .rule ⟨[], 0, BaseToPhaseAtom.p⟩ (Or.inl (Or.inl (Or.inl rfl))) ?_
  intro s hs
  cases hs

/-- `q ⊢ p` is derivable in `baseToPhaseExampleBase`. -/
theorem derives_baseToPhaseExample_q_p :
    baseToPhaseExampleBase.Derives {BaseToPhaseAtom.q} BaseToPhaseAtom.p := by
  refine .rule
    ⟨[Sequent.ofCtx {BaseToPhaseAtom.q} BaseToPhaseAtom.q],
      {BaseToPhaseAtom.q}, BaseToPhaseAtom.p⟩
    (Or.inl (Or.inl (Or.inr ⟨{BaseToPhaseAtom.q}, rfl⟩))) ?_
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  simpa using Base.Derives.ax (B := baseToPhaseExampleBase) BaseToPhaseAtom.q

/-- `∅ ∈ {Γ | Γ ⊩ p}` in `baseToPhaseExampleBase`. -/
theorem zero_mem_baseToPhaseExample_p :
    Multiplicative.ofAdd (0 : Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportFact (.atom .p) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd, Base.contextSupports_zero_iff]
  exact derives_baseToPhaseExample_zero_p.supports

/-- `{p} ∈ {Γ | Γ ⊩ p}` in `baseToPhaseExampleBase`. -/
theorem atom_p_mem_baseToPhaseExample_p :
    Multiplicative.ofAdd ({Formula.atom BaseToPhaseAtom.p} : Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportFact (.atom .p) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd]
  exact baseToPhaseExampleBase.contextSupports_self (.atom .p)

/-- `{q} ∈ {Γ | Γ ⊩ p}` in `baseToPhaseExampleBase`. -/
theorem atom_q_mem_baseToPhaseExample_p :
    Multiplicative.ofAdd ({Formula.atom BaseToPhaseAtom.q} : Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportFact (.atom .p) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd]
  have h := (baseToPhaseExampleBase.supports_iff_contextSupports_atoms_empty
    {BaseToPhaseAtom.q} (Formula.atom BaseToPhaseAtom.p)).mp derives_baseToPhaseExample_q_p.supports
  simpa using h

/-- `{p & ⊥} ∈ {Γ | Γ ⊩ p}` in `baseToPhaseExampleBase`. -/
theorem withOp_p_bot_mem_baseToPhaseExample_p :
    Multiplicative.ofAdd ({(Formula.atom BaseToPhaseAtom.p).withOp .bot} :
      Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportFact (.atom .p) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd]
  exact (baseToPhaseExampleBase.contextSupports_self
    ((Formula.atom BaseToPhaseAtom.p).withOp .bot)).withElimLeft

/-- `{q} ∈ {Γ | Γ ⊩ q}` in `baseToPhaseExampleBase`. -/
theorem atom_q_mem_baseToPhaseExample_q :
    Multiplicative.ofAdd ({Formula.atom BaseToPhaseAtom.q} : Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportFact (.atom .q) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd]
  exact baseToPhaseExampleBase.contextSupports_self (.atom .q)

/-- `{p, p^\bot ⅋ q} ∈ {Γ | Γ ⊩ q}` in `baseToPhaseExampleBase`. -/
theorem p_lolli_q_mem_baseToPhaseExample_q :
    Multiplicative.ofAdd
      ({Formula.atom BaseToPhaseAtom.p,
        (Formula.atom BaseToPhaseAtom.p).perp.parr (.atom .q)} :
        Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportFact (.atom .q) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd, Base.contextSupports_def]
  intro C _ K hK
  rw [zero_add]
  change C.SupportsMultiset K
    (Formula.atom BaseToPhaseAtom.p ::ₘ
      {(Formula.atom BaseToPhaseAtom.p).perp.parr (.atom .q)}) at hK
  rw [Base.supportsMultiset_pair_iff] at hK
  rcases hK with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
  have hres := C.supports_of_supports_lolli hK₂ hK₁ (C.contextSupports_self (.atom .q))
  have heq : K₁ + K₂ = K₂ + K₁ + 0 := by ac_rfl
  rwa [heq]

/-- `{q} ∈ {Γ | Γ ⊩ p ⊗ q}` in `baseToPhaseExampleBase`. -/
theorem atom_q_mem_baseToPhaseExample_p_tensor_q :
    Multiplicative.ofAdd ({Formula.atom BaseToPhaseAtom.q} : Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportFact
        ((Formula.atom BaseToPhaseAtom.p).tensor (.atom .q)) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd]
  have hp : baseToPhaseExampleBase.ContextSupports 0 0 (Formula.atom BaseToPhaseAtom.p) :=
    (baseToPhaseExampleBase.contextSupports_zero_iff 0 (.atom .p)).mpr
      derives_baseToPhaseExample_zero_p.supports
  have hq : baseToPhaseExampleBase.ContextSupports {Formula.atom BaseToPhaseAtom.q} 0
      (Formula.atom BaseToPhaseAtom.q) :=
    baseToPhaseExampleBase.contextSupports_self (.atom .q)
  simpa only [zero_add] using hp.tensorIntro hq

/-- `{p, q} ∈ {Γ | Γ ⊩ p ⊗ q}` in `baseToPhaseExampleBase`. -/
theorem p_q_mem_baseToPhaseExample_p_tensor_q :
    Multiplicative.ofAdd
      ({Formula.atom BaseToPhaseAtom.p, Formula.atom BaseToPhaseAtom.q} :
        Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportFact
        ((Formula.atom BaseToPhaseAtom.p).tensor (.atom .q)) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd]
  have h :=
    (baseToPhaseExampleBase.contextSupports_self (Formula.atom BaseToPhaseAtom.p)).tensorIntro
      (baseToPhaseExampleBase.contextSupports_self (Formula.atom BaseToPhaseAtom.q))
  change baseToPhaseExampleBase.ContextSupports
    (Formula.atom BaseToPhaseAtom.p ::ₘ {Formula.atom BaseToPhaseAtom.q}) 0
    ((Formula.atom BaseToPhaseAtom.p).tensor (.atom .q))
  simpa only [add_zero, Multiset.singleton_add] using h

/-- `{p ⊗ q} ∈ {Γ | Γ ⊩ p ⊗ q}` in `baseToPhaseExampleBase`. -/
theorem p_tensor_q_mem_baseToPhaseExample_p_tensor_q :
    Multiplicative.ofAdd
      ({(Formula.atom BaseToPhaseAtom.p).tensor (.atom .q)} :
        Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportFact
        ((Formula.atom BaseToPhaseAtom.p).tensor (.atom .q)) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd]
  exact baseToPhaseExampleBase.contextSupports_self
    ((Formula.atom BaseToPhaseAtom.p).tensor (Formula.atom BaseToPhaseAtom.q))

private theorem wk_notMem_baseToPhaseExampleBase (a : BaseToPhaseAtom) :
    Rule.wk 0 0 a BaseToPhaseAtom.bot ∉ baseToPhaseExampleBase.rules := by
  rintro (((hcustom | ⟨b, hax⟩) | ⟨K, L, x, y, hsubs⟩))
  · rcases hcustom with hp | ⟨L, hqp⟩
    · have hlen := congrArg (fun r : Rule BaseToPhaseAtom ↦ r.premises.length) hp
      simp at hlen
    · have hlen := congrArg (fun r : Rule BaseToPhaseAtom ↦ r.premises.length) hqp
      simp at hlen
  · have hlen := congrArg (fun r : Rule BaseToPhaseAtom ↦ r.premises.length) hax
    simp at hlen
  · have hprem := congrArg Rule.premises hsubs
    simp only [Rule.premises_wk, Rule.premises_subs, List.cons.injEq, and_true] at hprem
    have hdis := congrArg Sequent.discharged hprem.2
    simp only [Sequent.discharged_ofCtx] at hdis
    exact Multiset.singleton_ne_zero x hdis.symm

private theorem not_isStructural_baseToPhaseExampleBase (a : BaseToPhaseAtom) :
    ¬ baseToPhaseExampleBase.IsStructural a := by
  intro ha
  exact wk_notMem_baseToPhaseExampleBase a (ha 0 0).1

/-- Auxiliary extension of `baseToPhaseExampleBase` adding the zero-premise rule `q ⊢ ⊥`. -/
private def baseToPhaseExampleExtQBot : Base BaseToPhaseAtom BaseToPhaseAtom where
  rules := insert ⟨[], {BaseToPhaseAtom.q}, BaseToPhaseAtom.bot⟩ baseToPhaseExampleBase.rules
  bot := BaseToPhaseAtom.bot
  val := id
  ax_mem a := Set.mem_insert_of_mem _ (baseToPhaseExampleBase.ax_mem a)
  subs_mem K L a b := Set.mem_insert_of_mem _ (baseToPhaseExampleBase.subs_mem K L a b)

private theorem not_isStructural_baseToPhaseExampleExtQBot (a : BaseToPhaseAtom) :
    ¬ baseToPhaseExampleExtQBot.IsStructural a := by
  intro ha
  rcases (ha 0 0).1 with hqbot | hbase
  · have hlen := congrArg (fun r : Rule BaseToPhaseAtom ↦ r.premises.length) hqbot
    simp at hlen
  · exact wk_notMem_baseToPhaseExampleBase a hbase

private theorem baseToPhaseExampleBase_isExtension_extQBot :
    baseToPhaseExampleBase.IsExtension baseToPhaseExampleExtQBot :=
  ⟨Set.subset_insert _ _, rfl, rfl, fun a ↦
    iff_of_false (not_isStructural_baseToPhaseExampleExtQBot a)
      (not_isStructural_baseToPhaseExampleBase a)⟩

private theorem derives_baseToPhaseExampleExtQBot_cases {L : Multiset BaseToPhaseAtom}
    {a : BaseToPhaseAtom} (hd : baseToPhaseExampleExtQBot.Derives L a) :
    a = .p ∨ a ∈ L ∨ (a = .bot ∧ BaseToPhaseAtom.q ∈ L) := by
  induction hd with
  | ax x => exact Or.inr (Or.inl (Multiset.mem_singleton_self x))
  | rule r hr hprem ih =>
    rcases hr with rfl | (((hcustom | ⟨b, rfl⟩) | ⟨K, M, x, y, rfl⟩))
    · exact Or.inr (Or.inr ⟨rfl, Multiset.mem_singleton_self BaseToPhaseAtom.q⟩)
    · rcases hcustom with rfl | ⟨N, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inr (Or.inl (Multiset.mem_singleton_self b))
    · have ih1 : x = .p ∨ x ∈ K ∨ (x = .bot ∧ BaseToPhaseAtom.q ∈ K) := by
        simpa using ih (Sequent.ofCtx K x) (by simp)
      have ih2 : y = .p ∨ y ∈ M + {x} ∨ (y = .bot ∧ BaseToPhaseAtom.q ∈ M + {x}) := by
        simpa using ih ⟨M, {x}, y⟩ (by simp)
      rcases ih2 with rfl | hy | ⟨rfl, hq⟩
      · exact Or.inl rfl
      · rw [Multiset.mem_add, Multiset.mem_singleton] at hy
        rcases hy with hyM | rfl
        · exact Or.inr (Or.inl (Multiset.mem_add.mpr (Or.inr hyM)))
        · rcases ih1 with rfl | hxK | ⟨rfl, hqK⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Multiset.mem_add.mpr (Or.inl hxK)))
          · exact Or.inr (Or.inr ⟨rfl, Multiset.mem_add.mpr (Or.inl hqK)⟩)
      · rw [Multiset.mem_add, Multiset.mem_singleton] at hq
        rcases hq with hqM | hqx
        · exact Or.inr (Or.inr ⟨rfl, Multiset.mem_add.mpr (Or.inr hqM)⟩)
        · subst hqx
          rcases ih1 with hqp | hqK | ⟨hqbot, _⟩
          · cases hqp
          · exact Or.inr (Or.inr ⟨rfl, Multiset.mem_add.mpr (Or.inl hqK)⟩)
          · cases hqbot

/-- Non-triviality of the example base: the empty context does not support `q`. -/
theorem not_supports_baseToPhaseExample_zero_q :
    ¬ baseToPhaseExampleBase.Supports 0 (.atom .q) := by
  intro hq
  rw [Base.supports_atom_iff] at hq
  have hqbot : baseToPhaseExampleExtQBot.Derives ({BaseToPhaseAtom.q} : Multiset BaseToPhaseAtom)
      baseToPhaseExampleExtQBot.bot := by
    refine .rule ⟨[], {BaseToPhaseAtom.q}, BaseToPhaseAtom.bot⟩ (Set.mem_insert _ _) ?_
    intro s hs
    cases hs
  have hbot : baseToPhaseExampleExtQBot.Derives 0 BaseToPhaseAtom.bot := by
    have h0 := hq baseToPhaseExampleExtQBot baseToPhaseExampleBase_isExtension_extQBot 0
      (by simpa using hqbot)
    change baseToPhaseExampleExtQBot.Derives 0 baseToPhaseExampleExtQBot.bot
    simpa only [add_zero] using h0
  rcases derives_baseToPhaseExampleExtQBot_cases hbot with h1 | h2 | ⟨_, h3⟩
  · cases h1
  · exact Multiset.notMem_zero _ h2
  · exact Multiset.notMem_zero _ h3

/-- `∅ ∉ {Γ | Γ ⊩ q}` in `baseToPhaseExampleBase`. -/
theorem zero_notMem_baseToPhaseExample_q :
    Multiplicative.ofAdd (0 : Multiset (Formula BaseToPhaseAtom)) ∉
      baseToPhaseExampleBase.supportFact (.atom .q) := by
  rw [Base.mem_supportFact_iff, toAdd_ofAdd, Base.contextSupports_zero_iff]
  exact not_supports_baseToPhaseExample_zero_q

/-- Consistency of `baseToPhaseExampleBase`: `∅` does not support `⊥`. -/
theorem not_supports_baseToPhaseExample_zero_bot :
    ¬ baseToPhaseExampleBase.Supports 0 .bot := by
  intro hbot
  rw [Base.supports_bot_iff] at hbot
  have hbot' : baseToPhaseExampleExtQBot.Derives 0 BaseToPhaseAtom.bot :=
    hbot.mono baseToPhaseExampleBase_isExtension_extQBot
  rcases derives_baseToPhaseExampleExtQBot_cases hbot' with h1 | h2 | ⟨_, h3⟩
  · cases h1
  · exact Multiset.notMem_zero _ h2
  · exact Multiset.notMem_zero _ h3

/-! ### Dependence on the Exponential Submonoid `J = {∅}` -/

namespace Base

variable {At : Type u} {Atom : Type v}

/-- Variant of `B.toPhaseSpace` with the same pole `⊥ = {Γ | Γ ⊩_B^∅ ⊥}` but trivial
exponential submonoid `J = {∅}` (`⊥ : Submonoid (BasePhaseCarrier Atom)`). -/
@[expose]
def toPhaseSpaceTrivialJ (B : Base At Atom) : PhaseSpace (BasePhaseCarrier Atom) where
  botSet := B.toPhaseSpace.botSet
  J := ⊥
  weak_idempotent := by
    intro j hj
    rw [Submonoid.mem_bot] at hj
    subst hj
    simp

/-- The pole of `B.toPhaseSpaceTrivialJ` coincides with that of `B.toPhaseSpace`. -/
@[simp, grind =]
theorem toPhaseSpaceTrivialJ_botSet (B : Base At Atom) :
    B.toPhaseSpaceTrivialJ.botSet = B.toPhaseSpace.botSet :=
  rfl

/-- The exponential submonoid of `B.toPhaseSpaceTrivialJ` is trivial (`⊥`). -/
@[simp, grind =]
theorem toPhaseSpaceTrivialJ_J (B : Base At Atom) :
    B.toPhaseSpaceTrivialJ.J = ⊥ :=
  rfl

/-- In `B.toPhaseSpaceTrivialJ`, `I = 1 ∩ {∅} = {∅}`. -/
theorem toPhaseSpaceTrivialJ_I (B : Base At Atom) :
    B.toPhaseSpaceTrivialJ.I = ({1} : Set (BasePhaseCarrier Atom)) := by
  ext Γ
  simp only [PhaseSpace.I_def, toPhaseSpaceTrivialJ_J, Set.mem_inter_iff, SetLike.mem_coe,
    Submonoid.mem_bot, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ B.toPhaseSpaceTrivialJ.one_mem_orth_botSet, h⟩⟩

/-- Every support set `B.supportSet φ` remains a fact in `B.toPhaseSpaceTrivialJ`. -/
theorem isFact_toPhaseSpaceTrivialJ_supportSet (B : Base At Atom) (φ : Formula Atom) :
    B.toPhaseSpaceTrivialJ.IsFact (B.supportSet φ) :=
  B.isFact_supportSet φ

/-- With `J = {∅}`, the phase-space bang of `{Γ | Γ ⊩_B^∅ φ}` collapses to the zero fact `0`
whenever `φ` is not valid in `B` (i.e. `¬ (∅ ⊩_B^∅ φ)`). -/
theorem toPhaseSpaceTrivialJ_bang_eq_zero (B : Base At Atom) (φ : Formula Atom)
    (hnot : ¬ B.ContextSupports 0 0 φ) :
    (⟨B.supportSet φ, B.isFact_toPhaseSpaceTrivialJ_supportSet φ⟩ :
      B.toPhaseSpaceTrivialJ.Fact).bang = PhaseSpace.Fact.zero B.toPhaseSpaceTrivialJ := by
  apply SetLike.ext'
  rw [PhaseSpace.Fact.coe_bang, PhaseSpace.Fact.coe_zero_eq_biorth_empty]
  have hempty : B.supportSet φ ∩ B.toPhaseSpaceTrivialJ.I = ∅ := by
    ext Γ
    simp only [B.toPhaseSpaceTrivialJ_I, Set.mem_inter_iff, mem_supportSet_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hΓ rfl
    rw [toAdd_one] at hΓ
    exact hnot hΓ
  rw [PhaseSpace.Fact.coe_mk, hempty]

/-- Underlying carrier form of `toPhaseSpaceTrivialJ_bang_eq_zero`: when `¬ (∅ ⊩_B^∅ φ)`,
`!{Γ | Γ ⊩_B^∅ φ}` in `B.toPhaseSpaceTrivialJ` has carrier `{Γ | Γ ⊩_B^∅ 0}`. -/
theorem coe_toPhaseSpaceTrivialJ_bang_eq_supportSet_zero (B : Base At Atom) (φ : Formula Atom)
    (hnot : ¬ B.ContextSupports 0 0 φ) :
    ((⟨B.supportSet φ, B.isFact_toPhaseSpaceTrivialJ_supportSet φ⟩ :
      B.toPhaseSpaceTrivialJ.Fact).bang : Set (BasePhaseCarrier Atom)) = B.supportSet .zero := by
  rw [B.toPhaseSpaceTrivialJ_bang_eq_zero φ hnot, PhaseSpace.Fact.coe_zero]
  change B.toPhaseSpace.orth Set.univ = B.supportSet .zero
  have hzero := congrArg (fun X : B.toPhaseSpace.Fact ↦ (X : Set (BasePhaseCarrier Atom)))
    (B.starInterp_eq_supportFact .zero)
  simpa only [starInterp_zero, PhaseSpace.Fact.coe_zero, coe_supportFact] using hzero

end Base

/-- Auxiliary extension of `baseToPhaseExampleBase` adding the zero-premise rule `⊢ q`. -/
private def baseToPhaseExampleExtQ : Base BaseToPhaseAtom BaseToPhaseAtom where
  rules := insert ⟨[], 0, BaseToPhaseAtom.q⟩ baseToPhaseExampleBase.rules
  bot := BaseToPhaseAtom.bot
  val := id
  ax_mem a := Set.mem_insert_of_mem _ (baseToPhaseExampleBase.ax_mem a)
  subs_mem K L a b := Set.mem_insert_of_mem _ (baseToPhaseExampleBase.subs_mem K L a b)

private theorem not_isStructural_baseToPhaseExampleExtQ (a : BaseToPhaseAtom) :
    ¬ baseToPhaseExampleExtQ.IsStructural a := by
  intro ha
  rcases (ha 0 0).1 with hq | hbase
  · have hlen := congrArg (fun r : Rule BaseToPhaseAtom ↦ r.premises.length) hq
    simp at hlen
  · exact wk_notMem_baseToPhaseExampleBase a hbase

private theorem baseToPhaseExampleBase_isExtension_extQ :
    baseToPhaseExampleBase.IsExtension baseToPhaseExampleExtQ :=
  ⟨Set.subset_insert _ _, rfl, rfl, fun a ↦
    iff_of_false (not_isStructural_baseToPhaseExampleExtQ a)
      (not_isStructural_baseToPhaseExampleBase a)⟩

private theorem derives_baseToPhaseExampleExtQ_cases {L : Multiset BaseToPhaseAtom}
    {a : BaseToPhaseAtom} (hd : baseToPhaseExampleExtQ.Derives L a) :
    a = .p ∨ a = .q ∨ a ∈ L := by
  induction hd with
  | ax x => exact Or.inr (Or.inr (Multiset.mem_singleton_self x))
  | rule r hr hprem ih =>
    rcases hr with rfl | (((hcustom | ⟨b, rfl⟩) | ⟨K, M, x, y, rfl⟩))
    · exact Or.inr (Or.inl rfl)
    · rcases hcustom with rfl | ⟨N, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inr (Or.inr (Multiset.mem_singleton_self b))
    · have ih1 : x = .p ∨ x = .q ∨ x ∈ K := by
        simpa using ih (Sequent.ofCtx K x) (by simp)
      have ih2 : y = .p ∨ y = .q ∨ y ∈ M + {x} := by
        simpa using ih ⟨M, {x}, y⟩ (by simp)
      rcases ih2 with rfl | rfl | hy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [Multiset.mem_add, Multiset.mem_singleton] at hy
        rcases hy with hyM | rfl
        · exact Or.inr (Or.inr (Multiset.mem_add.mpr (Or.inr hyM)))
        · rcases ih1 with rfl | rfl | hxK
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Multiset.mem_add.mpr (Or.inl hxK)))

/-- In `baseToPhaseExampleBase`, `{Γ | Γ ⊩ !q} ≠ {Γ | Γ ⊩ 0}`, witnessed by `{!q}`. -/
theorem baseToPhaseExample_supportSet_bang_q_ne_zero :
    baseToPhaseExampleBase.supportSet (Formula.atom BaseToPhaseAtom.q).bang ≠
      baseToPhaseExampleBase.supportSet .zero := by
  intro heq
  have hmem_bang : Multiplicative.ofAdd ({(Formula.atom BaseToPhaseAtom.q).bang} :
      Multiset (Formula BaseToPhaseAtom)) ∈
      baseToPhaseExampleBase.supportSet (Formula.atom BaseToPhaseAtom.q).bang := by
    rw [Base.mem_supportSet_iff, toAdd_ofAdd]
    exact baseToPhaseExampleBase.contextSupports_self (Formula.atom BaseToPhaseAtom.q).bang
  have hmem_zero : baseToPhaseExampleBase.ContextSupports
      {(Formula.atom BaseToPhaseAtom.q).bang} 0 .zero := by
    have h := heq ▸ hmem_bang
    simpa only [Base.mem_supportSet_iff, toAdd_ofAdd] using h
  have hq : baseToPhaseExampleExtQ.Derives 0 BaseToPhaseAtom.q := by
    refine .rule ⟨[], 0, BaseToPhaseAtom.q⟩ (Set.mem_insert _ _) ?_
    intro s hs
    cases hs
  have hbang : baseToPhaseExampleExtQ.Supports 0 (Formula.atom BaseToPhaseAtom.q).bang :=
    baseToPhaseExampleExtQ.supports_bang_of_isStructuralMultiset
      baseToPhaseExampleExtQ.isStructuralMultiset_zero hq.supports
  have hzero : baseToPhaseExampleExtQ.Supports 0 .zero := by
    rw [Base.contextSupports_singleton_iff] at hmem_zero
    simpa using hmem_zero baseToPhaseExampleExtQ baseToPhaseExampleBase_isExtension_extQ 0 hbang
  rw [Base.supports_zero_iff] at hzero
  have hbot : baseToPhaseExampleExtQ.Derives 0 BaseToPhaseAtom.bot := by
    have h0 : baseToPhaseExampleExtQ.Supports 0 .bot := by simpa using hzero 0
    exact (baseToPhaseExampleExtQ.supports_bot_iff 0).mp h0
  rcases derives_baseToPhaseExampleExtQ_cases hbot with h1 | h2 | h3
  · cases h1
  · cases h2
  · exact Multiset.notMem_zero _ h3

/-- Concrete witness that choosing `J = {∅}` breaks the support-fact identification for `!`:
in `baseToPhaseExampleBase.toPhaseSpaceTrivialJ`, `!{Γ | Γ ⊩ q} ≠ {Γ | Γ ⊩ !q}`. -/
theorem baseToPhaseExample_toPhaseSpaceTrivialJ_bang_ne_supportFact :
    (⟨baseToPhaseExampleBase.supportSet (Formula.atom BaseToPhaseAtom.q),
      baseToPhaseExampleBase.isFact_toPhaseSpaceTrivialJ_supportSet
        (Formula.atom BaseToPhaseAtom.q)⟩ :
      baseToPhaseExampleBase.toPhaseSpaceTrivialJ.Fact).bang ≠
      ⟨baseToPhaseExampleBase.supportSet (Formula.atom BaseToPhaseAtom.q).bang,
        baseToPhaseExampleBase.isFact_toPhaseSpaceTrivialJ_supportSet
          (Formula.atom BaseToPhaseAtom.q).bang⟩ := by
  intro heq
  have hnot : ¬ baseToPhaseExampleBase.ContextSupports 0 0 (Formula.atom BaseToPhaseAtom.q) := by
    rw [Base.contextSupports_zero_iff]
    exact not_supports_baseToPhaseExample_zero_q
  have hcoe := congrArg (fun X : baseToPhaseExampleBase.toPhaseSpaceTrivialJ.Fact ↦
    (X : Set (BasePhaseCarrier BaseToPhaseAtom))) heq
  rw [baseToPhaseExampleBase.coe_toPhaseSpaceTrivialJ_bang_eq_supportSet_zero
    (Formula.atom BaseToPhaseAtom.q) hnot, PhaseSpace.Fact.coe_mk] at hcoe
  exact baseToPhaseExample_supportSet_bang_q_ne_zero hcoe.symm

end Papers.arxiv_2606_13855
