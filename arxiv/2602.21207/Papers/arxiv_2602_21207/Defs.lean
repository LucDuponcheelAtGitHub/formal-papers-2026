module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaehwan Kim, "Three-sign cancellation hypernumber systems and associator curvature",
arXiv:2602.21207 (v1), https://arxiv.org/abs/2602.21207. Original paper copyright (c) 2026
Jaehwan Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Algebra.Hyperstructure.Multiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs

/-!
# Shared Definitions for Three-Sign Cancellation Hypernumber Systems (`arXiv:2602.21207v1`)

Core data types, algebraic classes, predicates, and canonical operations for
Jaehwan Kim, *Three-sign cancellation hypernumber systems and associator curvature*
(`arXiv:2602.21207v1`).

## Main declarations

- **Sign alphabets (`def:basic-signs`)**: `NonzeroSign`, `Sign4`, `NonzeroSign.toSign4`.
- **Real cancellation mass (`def:basic-C`, `def:cancellation-mass`)**: `cancellationMass`.
- **Hyperstructure predicates & classes (`def:assoc-hyper`, `def:hyperfield`,
  `def:Rge0-hypersemimodule`, `def:lax-morphism`, `def:sign-envelope-general`)**:
  `IsAssocAt`, `IsHyperring`, `IsHyperfield`, `LeftHypersemimodule`, `IsLaxHypermagmaHom`,
  `IsSignEnvelope`.
- **Three-sign hypernumbers & operations (`def:H-universe`–`def:scalar-mult`,
  `def:sign-image`, `def:reachable-sign-set`, `def:defect-function`)**:
  `Hypernumber`, `Hypernumber.sgn`, `Hypernumber.mag`, `posSector`, `negSector`, `lambdaSector`,
  `iemb`, `Rc`, `Hypernumber.toReal`, `Hypernumber.invVal`, `leftMag`, `rightMag`, `assocCurv`,
  `signImage`, `reachableSigns`.
- **Ambient cancellation structure (`def:ambient-monoid`, `def:real-shadow-embedding`,
  `def:Lambda-projection-ambient`, `def:ambient-representation`)**:
  `CancellationMonoid`, `Hypernumber.realShadow`, `Hypernumber.cancelCoord`, `ambientEmb`,
  `IsAmbientRep`.
-/

@[expose] public section

namespace Papers.arxiv_2602_21207

/-! ### 1. Sign Alphabets and Real Cancellation Mass -/

/-- The three distinguished nonzero signs `+`, `-`, and `Λ`. -/
inductive NonzeroSign : Type
  | pos
  | neg
  | lambda
  deriving DecidableEq

/-- `Fintype` instance on `NonzeroSign`. -/
instance NonzeroSign.instFintype : Fintype NonzeroSign where
  elems := ⟨↑[NonzeroSign.pos, .neg, .lambda], Multiset.coe_nodup.mpr (by decide)⟩
  complete x := by cases x <;> simp

/-- The four-element sign set `{0, +, -, Λ}` adjoining `0` for the absence of sign. -/
inductive Sign4 : Type
  | zero
  | pos
  | neg
  | lambda
  deriving DecidableEq

namespace Sign4

/-- `Fintype` instance on `Sign4`. -/
instance instFintype : Fintype Sign4 where
  elems := ⟨↑[Sign4.zero, .pos, .neg, .lambda], Multiset.coe_nodup.mpr (by decide)⟩
  complete x := by cases x <;> simp

/-- Additive neutral element `0` in `Sign4`. -/
instance instZero : Zero Sign4 := ⟨.zero⟩

/-- Inhabited instance on `Sign4`, defaulted to `0`. -/
instance instInhabited : Inhabited Sign4 := ⟨0⟩

/-- Normalization of `Sign4.zero` to `0`. -/
@[grind =] lemma zero_eq : Sign4.zero = 0 := rfl

end Sign4

namespace NonzeroSign

/-- Canonical embedding of a nonzero sign into `Sign4`. -/
@[coe] def toSign4 : NonzeroSign → Sign4
  | .pos => .pos
  | .neg => .neg
  | .lambda => .lambda

/-- Coercion from `NonzeroSign` to `Sign4`. -/
instance instCoeSign4 : Coe NonzeroSign Sign4 := ⟨toSign4⟩

end NonzeroSign

/-- Cancellation mass `C(r₁, r₂) = |r₁| + |r₂| - |r₁ + r₂|` measuring the absolute value lost
when adding two real numbers `r₁` and `r₂`. -/
def cancellationMass (r₁ r₂ : ℝ) : ℝ := |r₁| + |r₂| - |r₁ + r₂|

/-- Cancellation mass is always nonnegative. -/
theorem cancellationMass_nonneg (r₁ r₂ : ℝ) : 0 ≤ cancellationMass r₁ r₂ :=
  sub_nonneg.mpr (abs_add_le r₁ r₂)

/-! ### 2. Hyperstructure Predicates and Typeclasses -/

/-- Associativity of a hyperaddition at a specific triple `(x, y, z)`:
`(x + y) + z = x + (y + z)`. -/
def IsAssocAt {H : Type*} [HyperAdd H] (x y z : H) : Prop :=
  haddRight (HyperAdd.hadd x y) z = haddLeft x (HyperAdd.hadd y z)

/-- A hyperring in the sense of Krasner with weak (inclusion) distributivity: an additive canonical
hypergroup equipped with a `GroupWithZero` multiplication distributing weakly over hyperaddition on
both sides. -/
class IsHyperring (R : Type*) extends AddCanonicalHypergroup R, GroupWithZero R where
  /-- Left weak distributivity `a * (b + c) ⊆ a * b + a * c`. -/
  mul_hadd_subset : ∀ a b c : R, (a * ·) '' HyperAdd.hadd b c ⊆ HyperAdd.hadd (a * b) (a * c)
  /-- Right weak distributivity `(b + c) * a ⊆ b * a + c * a`. -/
  hadd_mul_subset : ∀ a b c : R, (· * a) '' HyperAdd.hadd b c ⊆ HyperAdd.hadd (b * a) (c * a)

/-- A hyperfield with weak (inclusion) distributivity: a hyperring whose nonzero elements form an
abelian multiplicative group (`CommGroupWithZero`). -/
class IsHyperfield (K : Type*) extends AddCanonicalHypergroup K, CommGroupWithZero K where
  /-- Left weak distributivity `a * (b + c) ⊆ a * b + a * c`. -/
  mul_hadd_subset : ∀ a b c : K, (a * ·) '' HyperAdd.hadd b c ⊆ HyperAdd.hadd (a * b) (a * c)
  /-- Right weak distributivity `(b + c) * a ⊆ b * a + c * a`. -/
  hadd_mul_subset : ∀ a b c : K, (· * a) '' HyperAdd.hadd b c ⊆ HyperAdd.hadd (b * a) (c * a)

/-- A left `S`-hypersemimodule over a commutative semiring `S`: a nonempty commutative
hyperaddition `⊞` with neutral element `0` and an `S`-action satisfying scalar zero/one laws,
multiplicative associativity, exact distributivity over hyperaddition, and additive
sub-distributivity `(s₁ + s₂) • x ∈ (s₁ • x) ⊞ (s₂ • x)`. -/
class LeftHypersemimodule (S M : Type*) [CommSemiring S] [HyperAdd M] [Zero M] [SMul S M] :
    Prop where
  /-- Nonemptiness of hyperaddition (hyperoperation axiom). -/
  hadd_nonempty : ∀ x y : M, (HyperAdd.hadd x y).Nonempty
  /-- Commutativity of hyperaddition. -/
  hadd_comm : ∀ x y : M, HyperAdd.hadd x y = HyperAdd.hadd y x
  /-- Left neutral element law `0 ⊞ x = {x}`. -/
  zero_hadd : ∀ x : M, HyperAdd.hadd (0 : M) x = {x}
  /-- Right neutral element law `x ⊞ 0 = {x}`. -/
  hadd_zero : ∀ x : M, HyperAdd.hadd x (0 : M) = {x}
  /-- Zero scalar law `0_S • x = 0_M`. -/
  zero_smul : ∀ x : M, (0 : S) • x = 0
  /-- Unit scalar law `1_S • x = x`. -/
  one_smul : ∀ x : M, (1 : S) • x = x
  /-- Compatibility of scalar multiplication `(s * t) • x = s • (t • x)`. -/
  mul_smul : ∀ (s t : S) (x : M), (s * t) • x = s • (t • x)
  /-- Exact distributivity of scalar multiplication over hyperaddition. -/
  smul_hadd : ∀ (s : S) (x y : M), (s • ·) '' HyperAdd.hadd x y = HyperAdd.hadd (s • x) (s • y)
  /-- Sub-distributivity in the scalar argument `(s₁ + s₂) • x ∈ (s₁ • x) ⊞ (s₂ • x)`. -/
  add_smul_mem : ∀ (s₁ s₂ : S) (x : M), (s₁ + s₂) • x ∈ HyperAdd.hadd (s₁ • x) (s₂ • x)

/-- A map `f : M → N` between commutative hypermagmas is a lax hypermagma morphism if both
hyperadditions are nonempty and commutative and `f '' (x ⊞ y) ⊆ f x ⊞ f y` for all `x, y : M`. -/
def IsLaxHypermagmaHom {M N : Type*} [HyperAdd M] [HyperAdd N] (f : M → N) : Prop :=
  (∀ x y : M, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
    (∀ x y : N, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
    Hyperop.IsInclusionHom HyperAdd.hadd HyperAdd.hadd f ∧
    (∀ x y : M, (HyperAdd.hadd x y).Nonempty) ∧
    (∀ x y : N, (HyperAdd.hadd x y).Nonempty)

/-- A triple `(S, ⊞_S, π)` is a sign envelope for a commutative hypermagma `(H, ⊞)` if `π`
satisfies the lax morphism inclusion `π '' (x ⊞ y) ⊆ π x ⊞_S π y` and every `ρ ∈ σ ⊞_S τ` is
realized as `π z` for some `z ∈ x ⊞ y` with `π x = σ` and `π y = τ`. -/
def IsSignEnvelope (H S : Type*) [HyperAdd H] [AddCanonicalHypergroup S] (π : H → S) : Prop :=
  (∀ x y : H, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
    Hyperop.IsInclusionHom HyperAdd.hadd HyperAdd.hadd π ∧
    (∀ σ τ : S, ∀ ρ ∈ HyperAdd.hadd σ τ,
      ∃ x y z : H, π x = σ ∧ π y = τ ∧ z ∈ HyperAdd.hadd x y ∧ π z = ρ) ∧
    (∀ x y : H, (HyperAdd.hadd x y).Nonempty)

/-! ### 3. Three-Sign Cancellation Hypernumber Universe and Ambient Structures -/

/-- The three-sign cancellation hypernumber universe `H = {0} ∪ {+, -, Λ} × ℝ_{>0}`. -/
inductive Hypernumber : Type
  | zero
  | of (sign : NonzeroSign) (mag : ℝ) (hmag : 0 < mag)

namespace Hypernumber

/-- Additive zero element `0` of `Hypernumber`. -/
instance instZero : Zero Hypernumber := ⟨.zero⟩

/-- Inhabited instance on `Hypernumber`. -/
instance instInhabited : Inhabited Hypernumber := ⟨0⟩

@[grind =] lemma zero_eq : Hypernumber.zero = 0 := rfl

/-- Constructor for positive hypernumbers `(+, a)` with `a > 0`. -/
def ofPos (a : ℝ) (ha : 0 < a) : Hypernumber := .of .pos a ha

/-- Constructor for negative hypernumbers `(-, a)` with `a > 0`. -/
def ofNeg (a : ℝ) (ha : 0 < a) : Hypernumber := .of .neg a ha

/-- Constructor for cancellation-layer hypernumbers `(Λ, a)` with `a > 0`. -/
def ofLambda (a : ℝ) (ha : 0 < a) : Hypernumber := .of .lambda a ha

/-- Sign map `sgn : Hypernumber → Sign4`. -/
def sgn : Hypernumber → Sign4
  | .zero => .zero
  | .of σ _ _ => σ.toSign4

/-- Magnitude map `|·| : Hypernumber → ℝ`. -/
def mag : Hypernumber → ℝ
  | .zero => 0
  | .of _ a _ => a

end Hypernumber

/-- The positive sign sector `H₊ = {x ∈ H | sgn x = +}`. -/
def posSector : Set Hypernumber := {x : Hypernumber | x.sgn = .pos}

/-- The negative sign sector `H₋ = {x ∈ H | sgn x = -}`. -/
def negSector : Set Hypernumber := {x : Hypernumber | x.sgn = .neg}

/-- The cancellation sign sector `H_Λ = {x ∈ H | sgn x = Λ}`. -/
def lambdaSector : Set Hypernumber := {x : Hypernumber | x.sgn = .lambda}

/-- Canonical real embedding `i : ℝ → Hypernumber` sending `0 ↦ 0`, `r > 0 ↦ (+, r)`, and
`r < 0 ↦ (-, -r)`. -/
noncomputable def iemb (r : ℝ) : Hypernumber :=
  if hr : 0 < r then Hypernumber.ofPos r hr
  else if hr' : r < 0 then Hypernumber.ofNeg (-r) (neg_pos.mpr hr')
  else 0

/-- The classical real line `Rc = Set.range iemb ⊂ Hypernumber`. -/
noncomputable def Rc : Set Hypernumber := Set.range iemb

/-- Ambient cancellation monoid `K = ℝ × ℝ≥0` whose elements `(x, c)` record a real sum `x`
together with an accumulated nonnegative cancellation mass `c ≥ 0`. -/
@[ext] structure CancellationMonoid : Type where
  /-- First coordinate: the underlying real sum. -/
  val : ℝ
  /-- Second coordinate: the accumulated nonnegative cancellation mass. -/
  mass : ℝ
  /-- Nonnegativity of the accumulated cancellation mass. -/
  mass_nonneg : 0 ≤ mass

/-- Ambient representation of a commutative hypermagma `(H, ⊞)` inside an associative commutative
monoid `(K, +, 0)` with bracket-independent decoding: an injective encoding `ι : H → K` and a
decoding `D : K → H` satisfying (AR1) `D ∘ ι = id`, (AR2) `D (ι x + ι y) ∈ x ⊞ y`, and (AR3)
`D (ι x + ι y + ι z) ∈ (x ⊞ y) ⊞ z ∩ x ⊞ (y ⊞ z)`. -/
structure IsAmbientRep {H K : Type*} [HyperAdd H] [AddCommMonoid K]
    (ι : H → K) (D : K → H) : Prop where
  /-- Hyperaddition on `H` is commutative. -/
  comm : ∀ x y : H, HyperAdd.hadd x y = HyperAdd.hadd y x
  /-- The encoding `ι : H → K` is injective. -/
  inj : Function.Injective ι
  /-- Condition (AR1): `D` is a left inverse to `ι`. -/
  left_inv : Function.LeftInverse D ι
  /-- Condition (AR2): decoding the ambient binary sum lands in the hyper-sum `x ⊞ y`. -/
  sum_mem : ∀ x y : H, D (ι x + ι y) ∈ HyperAdd.hadd x y
  /-- Condition (AR3): decoding the ambient triple sum lands in both bracketings
  `(x ⊞ y) ⊞ z` and `x ⊞ (y ⊞ z)`. -/
  triple_mem_inter : ∀ x y z : H,
    D (ι x + ι y + ι z) ∈
      haddRight (HyperAdd.hadd x y) z ∩ haddLeft x (HyperAdd.hadd y z)

end Papers.arxiv_2602_21207

end
