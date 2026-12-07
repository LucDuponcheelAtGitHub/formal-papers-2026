module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaehwan Kim, "Three-sign cancellation hypernumber systems and associator curvature",
arXiv:2602.21207 (v1), https://arxiv.org/abs/2602.21207. Original paper copyright (c) 2026
Jaehwan Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2602_21207.ThreeSignAdd

/-!
# Sign Layer and Sign Envelope

This module formalizes Section 5 (`\label{sec:sign-envelope}`) of Jaehwan Kim, *Three-sign
cancellation hypernumber systems and associator curvature* (`arXiv:2602.21207v1`), constructing the
canonical commutative hypergroup structure on `Sign4 = {0, +, -, Λ}` and establishing that
`(Sign4, HyperAdd.hadd, Hypernumber.sgn)` is the sign envelope of `(Hypernumber, HyperAdd.hadd)`.

## Main declarations

- **Canonical hypergroup on `Sign4` (`def:S-hyperoperation`–`prop:S-sign-subhypergroup`)**:
  - `Papers.«arxiv-2602.21207».Sign4.instNeg`,
    `Papers.«arxiv-2602.21207».Sign4.instInvolutiveNeg`,
    `Papers.«arxiv-2602.21207».Sign4.instHyperAdd`: negation and sign hyperoperation on `Sign4`.
  - `Papers.«arxiv-2602.21207».Sign4.hadd_nonempty`, `Papers.«arxiv-2602.21207».Sign4.hadd_comm`,
    `Papers.«arxiv-2602.21207».Sign4.existsUnique_add_inv`: basic properties of sign hyperaddition.
  - `Papers.«arxiv-2602.21207».Sign4.instAddCanonicalHypergroup`,
    `Papers.«arxiv-2602.21207».sign4_isCanonicalHypergroup`: canonical commutative hypergroup
    structure on `Sign4`.
  - `Papers.«arxiv-2602.21207».SignHyperfield.toSign4Hom`,
    `Papers.«arxiv-2602.21207».SignHyperfield.toSign4Hom_injective`,
    `Papers.«arxiv-2602.21207».SignHyperfield.toSign4_image_hadd`,
    `Papers.«arxiv-2602.21207».SignHyperfield.range_toSign4Hom`: good injective embedding of the
    three-element sign hyperfield into `Sign4`.
- **Sign images and realization (`def:sign-image`–`cor:sign-envelope`)**:
  - `Papers.«arxiv-2602.21207».signImage`, `Papers.«arxiv-2602.21207».signImage_def`,
    `Papers.«arxiv-2602.21207».mem_signImage_iff`: sign image `sgn '' (x ⊞ y)`.
  - `Papers.«arxiv-2602.21207».signImage_nonempty`, `Papers.«arxiv-2602.21207».signImage_finite`,
    `Papers.«arxiv-2602.21207».signImage_comm`, `Papers.«arxiv-2602.21207».signImage_iemb`: basic
    properties of sign images.
  - `Papers.«arxiv-2602.21207».signImage_subset_hadd_sgn`: pointwise inclusion
    `signImage x y ⊆ x.sgn ⊞ y.sgn`.
  - `Papers.«arxiv-2602.21207».reachableSigns`, `Papers.«arxiv-2602.21207».reachableSigns_def`,
    `Papers.«arxiv-2602.21207».mem_reachableSigns_iff`,
    `Papers.«arxiv-2602.21207».reachableSigns_eq_hadd`,
    `Papers.«arxiv-2602.21207».iUnion_signImage_eq_hadd`: reachable sign sets and full realization.
- **Lax morphisms and sign envelope (`def:lax-morphism`–`prop:envelope-R`)**:
  - `Papers.«arxiv-2602.21207».isLaxHypermagmaHom_def`,
    `Papers.«arxiv-2602.21207».isLaxHypermagmaHom_iff`,
    `Papers.«arxiv-2602.21207».IsLaxHypermagmaHom.isInclusionHom`: API for `IsLaxHypermagmaHom`.
  - `Papers.«arxiv-2602.21207».isSignEnvelope_def`,
    `Papers.«arxiv-2602.21207».isSignEnvelope_iff`,
    `Papers.«arxiv-2602.21207».IsSignEnvelope.isLaxHypermagmaHom`: API for `IsSignEnvelope`.
  - `Papers.«arxiv-2602.21207».sgn_isLaxHypermagmaHom`,
    `Papers.«arxiv-2602.21207».reachableSigns_eq_hadd_again`,
    `Papers.«arxiv-2602.21207».sgn_isSignEnvelope`,
    `Papers.«arxiv-2602.21207».signImage_subset_reachableSigns`,
    `Papers.«arxiv-2602.21207».reachableSigns_eq`: sign envelope theorem for `Hypernumber`.

## Source correspondence

Mapping against `main_submission_v2.tex`:

- `\label{sec:sign-envelope}`: entire module.
- `\label{subsec:sign-hypergroup}`: Section 1 (`Sign4` hypergroup and `SignHyperfield` embedding).
- `\label{def:S-hyperoperation}`, `\label{tab:sign-hyperop}`: `Sign4.instNeg`,
  `Sign4.instInvolutiveNeg`, `Sign4.hadd`, `Sign4.instHyperAdd`.
- `\label{lem:S-basic}`: `Sign4.hadd_nonempty`, `Sign4.hadd_comm`, `Sign4.existsUnique_add_inv`.
- `\label{thm:S-canonical-hypergroup}`: `Sign4.instAddCanonicalHypergroup`,
  `sign4_isCanonicalHypergroup`.
- `\label{prop:S-sign-subhypergroup}`: `SignHyperfield.toSign4Hom`,
  `SignHyperfield.toSign4Hom_injective`, `SignHyperfield.toSign4_image_hadd`,
  `SignHyperfield.range_toSign4Hom`.
- `\label{rem:S-enveloping}`: sign-envelope characterization formalized in Sections 2 and 3.
- `\label{subsec:sign-images}`: Section 2 (sign images and realization).
- `\label{def:sign-image}`: `signImage`, `signImage_def`, `mem_signImage_iff`.
- `\label{lem:sign-image-basic}`: `signImage_nonempty`, `signImage_finite`, `signImage_comm`,
  `signImage_iemb`.
- `\label{thm:sign-envelope-inclusion}`: `signImage_subset_hadd_sgn`.
- `\label{def:reachable-sign-set}`: `reachableSigns`, `reachableSigns_def`,
  `mem_reachableSigns_iff`.
- `\label{thm:sign-realization}`: `reachableSigns_eq_hadd`.
- `\label{cor:sign-envelope}`: `iUnion_signImage_eq_hadd`.
- `\label{rem:sign-images-summary}`: summary via `signImage_subset_hadd_sgn`,
  `reachableSigns_eq_hadd`, and `iUnion_signImage_eq_hadd`.
- `\label{subsec:envelope-property}`: Section 3 (lax morphisms and sign envelope).
- `\label{def:lax-morphism}`: `isLaxHypermagmaHom_def`, `isLaxHypermagmaHom_iff`,
  `IsLaxHypermagmaHom.isInclusionHom` (for `Defs.lean`'s `IsLaxHypermagmaHom`).
- `\label{def:sign-envelope-general}`: `isSignEnvelope_def`, `isSignEnvelope_iff`,
  `IsSignEnvelope.isLaxHypermagmaHom` (for `Defs.lean`'s `IsSignEnvelope`).
- `\label{lem:sgn-lax-morphism}`: `sgn_isLaxHypermagmaHom`.
- `\label{lem:sign-realization-again}`: `reachableSigns_eq_hadd_again`.
- `\label{thm:envelope-property}`: `sgn_isSignEnvelope`.
- `\label{prop:envelope-R}`: `signImage_subset_reachableSigns`, `reachableSigns_eq_hadd`,
  `reachableSigns_eq`.
- `\label{rem:envelope-summary}`: conceptual summary via `sgn_isSignEnvelope` and
  `signImage_subset_reachableSigns`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_21207

/-! ### 1. Hypergroup Structure on `Sign4` -/

namespace Sign4

/-- Additive negation on `Sign4`: `-0 = 0`, `-(+) = -`, `-(-) = +`, and `-Λ = Λ`. -/
instance instNeg : Neg Sign4 where
  neg
    | .zero => .zero
    | .pos => .neg
    | .neg => .pos
    | .lambda => .lambda

/-- Definitional characterization of negation on `Sign4`. -/
lemma neg_def (σ : Sign4) : -σ = Sign4.casesOn σ 0 .neg .pos .lambda := by
  cases σ <;> rfl

/-- Negation on `Sign4` is an involution. -/
instance instInvolutiveNeg : InvolutiveNeg Sign4 where
  neg_neg σ := by cases σ <;> rfl

@[simp, grind =] lemma neg_pos_ctor : -Sign4.pos = .neg := rfl
@[simp, grind =] lemma neg_neg_ctor : -Sign4.neg = .pos := rfl
@[simp, grind =] lemma neg_lambda_ctor : -Sign4.lambda = .lambda := rfl

/-- Sign-layer hyperoperation on `Sign4 = {0, +, -, Λ}` extending `SignHyperfield` with
cancellation-absorbing `Λ` (`σ ⊞ Λ = {Λ}` for `σ ∈ {0, +, -}` and `Λ ⊞ Λ = Set.univ`). -/
protected def hadd : Sign4 → Sign4 → Set Sign4
  | .zero, τ => {τ}
  | σ, .zero => {σ}
  | .pos, .pos => {.pos}
  | .neg, .neg => {.neg}
  | .pos, .neg => {.pos, 0, .neg}
  | .neg, .pos => {.pos, 0, .neg}
  | .pos, .lambda => {.lambda}
  | .lambda, .pos => {.lambda}
  | .neg, .lambda => {.lambda}
  | .lambda, .neg => {.lambda}
  | .lambda, .lambda => Set.univ

/-- `HyperAdd` instance on `Sign4`. -/
instance instHyperAdd : HyperAdd Sign4 := ⟨Sign4.hadd⟩

/-- Definitional unfolding of `HyperAdd.hadd` on `Sign4`. -/
lemma hadd_def (σ τ : Sign4) : HyperAdd.hadd σ τ = Sign4.hadd σ τ := rfl

@[simp, grind =] lemma hadd_pos_pos : HyperAdd.hadd Sign4.pos .pos = {.pos} := rfl
@[simp, grind =] lemma hadd_neg_neg : HyperAdd.hadd Sign4.neg .neg = {.neg} := rfl
@[simp, grind =] lemma hadd_pos_neg : HyperAdd.hadd Sign4.pos .neg = {.pos, 0, .neg} := rfl
@[simp, grind =] lemma hadd_neg_pos : HyperAdd.hadd Sign4.neg .pos = {.pos, 0, .neg} := rfl
@[simp, grind =] lemma hadd_pos_lambda : HyperAdd.hadd Sign4.pos .lambda = {.lambda} := rfl
@[simp, grind =] lemma hadd_lambda_pos : HyperAdd.hadd Sign4.lambda .pos = {.lambda} := rfl
@[simp, grind =] lemma hadd_neg_lambda : HyperAdd.hadd Sign4.neg .lambda = {.lambda} := rfl
@[simp, grind =] lemma hadd_lambda_neg : HyperAdd.hadd Sign4.lambda .neg = {.lambda} := rfl
@[simp, grind =] lemma hadd_lambda_lambda : HyperAdd.hadd Sign4.lambda .lambda = Set.univ := rfl

/-- Explicit set form `Λ ⊞ Λ = {0, +, -, Λ}` in `Sign4`. -/
lemma hadd_lambda_lambda_eq :
    HyperAdd.hadd Sign4.lambda .lambda = {0, .pos, .neg, .lambda} := by
  ext σ
  cases σ <;> simp [Sign4.zero_eq]

/-- Every hyper-sum in `Sign4` is nonempty. -/
theorem hadd_nonempty (σ τ : Sign4) : (HyperAdd.hadd σ τ).Nonempty := by
  cases σ <;> cases τ
  all_goals first
    | exact ⟨_, Set.mem_singleton _⟩
    | exact ⟨.pos, by simp⟩

/-- Hyperaddition in `Sign4` is commutative. -/
theorem hadd_comm (σ τ : Sign4) : HyperAdd.hadd σ τ = HyperAdd.hadd τ σ := by
  cases σ <;> cases τ <;> rfl

/-- Left neutral element law `0 ⊞ σ = {σ}` in `Sign4`. -/
lemma zero_hadd_eq (σ : Sign4) : HyperAdd.hadd (0 : Sign4) σ = {σ} := rfl

/-- Right neutral element law `σ ⊞ 0 = {σ}` in `Sign4`. -/
lemma hadd_zero_eq (σ : Sign4) : HyperAdd.hadd σ (0 : Sign4) = {σ} := by
  cases σ <;> rfl

private lemma exists_sign4_iff {P : Sign4 → Prop} :
    (∃ σ : Sign4, P σ) ↔ P 0 ∨ P .pos ∨ P .neg ∨ P .lambda := by
  constructor
  · rintro ⟨σ, hσ⟩
    cases σ
    · exact .inl hσ
    · exact .inr (.inl hσ)
    · exact .inr (.inr (.inl hσ))
    · exact .inr (.inr (.inr hσ))
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨.pos, h⟩
    · exact ⟨.neg, h⟩
    · exact ⟨.lambda, h⟩

/-- `Sign4` forms an additive canonical commutative hypergroup. -/
instance instAddCanonicalHypergroup : AddCanonicalHypergroup Sign4 where
  hadd_nonempty := Sign4.hadd_nonempty
  hadd_assoc σ₁ σ₂ σ₃ := by
    ext ρ
    cases σ₁ <;> cases σ₂ <;> cases σ₃ <;> cases ρ <;>
      simp [haddRight_def, haddLeft_def, hadd_def, Sign4.hadd, exists_sign4_iff, Sign4.zero_eq]
  zero_hadd := zero_hadd_eq
  hadd_zero := hadd_zero_eq
  mem_hadd_rev {σ₁ σ₂ ρ} hρ := by
    cases σ₁ <;> cases σ₂ <;> cases ρ <;>
      simp_all [hadd_def, Sign4.hadd, Neg.neg, Sign4.zero_eq]
  hadd_comm := Sign4.hadd_comm

/-- Every element `σ : Sign4` has a unique additive inverse `τ` with `0 ∈ σ ⊞ τ`. -/
theorem existsUnique_add_inv (σ : Sign4) :
    ∃! τ : Sign4, (0 : Sign4) ∈ HyperAdd.hadd σ τ :=
  canonicalHypergroup_existsUnique_neg σ

end Sign4

/-- `(Sign4, HyperAdd.hadd)` is a canonical commutative hypergroup satisfying commutativity,
nonemptiness, neutral element `0` with unique inverses, associativity, and reversibility. -/
theorem sign4_isCanonicalHypergroup :
    (∀ σ τ : Sign4, (HyperAdd.hadd σ τ).Nonempty ∧ HyperAdd.hadd σ τ = HyperAdd.hadd τ σ) ∧
    ((∀ σ : Sign4, HyperAdd.hadd (0 : Sign4) σ = {σ} ∧ HyperAdd.hadd σ 0 = {σ}) ∧
      ∀ σ : Sign4, ∃! τ : Sign4, (0 : Sign4) ∈ HyperAdd.hadd σ τ) ∧
    (∀ σ₁ σ₂ σ₃ : Sign4,
      haddRight (HyperAdd.hadd σ₁ σ₂) σ₃ = haddLeft σ₁ (HyperAdd.hadd σ₂ σ₃)) ∧
    ∀ ρ σ₁ σ₂ : Sign4, ρ ∈ HyperAdd.hadd σ₁ σ₂ ↔ σ₂ ∈ HyperAdd.hadd ρ (-σ₁) :=
  ⟨fun σ τ ↦ ⟨Sign4.hadd_nonempty σ τ, Sign4.hadd_comm σ τ⟩,
    ⟨fun σ ↦ ⟨Polygroup.zero_hadd σ, Polygroup.hadd_zero σ⟩, Sign4.existsUnique_add_inv⟩,
    Polygroup.hadd_assoc, fun _ _ _ ↦ canonicalHypergroup_mem_hadd_iff_rev⟩

namespace SignHyperfield

private lemma range_toSign4 : Set.range toSign4 = {.pos, 0, .neg} := by
  ext σ
  cases σ
  · exact ⟨fun _ ↦ by simp [Sign4.zero_eq], fun _ ↦ ⟨0, by simp [Sign4.zero_eq]⟩⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨1, by simp⟩⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨.negOne, by simp⟩⟩
  · simp [Set.mem_range]

/-- The canonical embedding `SignHyperfield.toSign4` is a good hyperaddition homomorphism into
`Sign4`. -/
theorem toSign4_image_hadd (x y : SignHyperfield) :
    toSign4 '' HyperAdd.hadd x y = HyperAdd.hadd (toSign4 x) (toSign4 y) := by
  cases x <;> cases y
  · rw [SignHyperfield.negOne_eq, SignHyperfield.hadd_negOne_negOne]
    simp
  · simp [SignHyperfield.zero_eq]
  · simp [SignHyperfield.one_eq, range_toSign4]
  · simp [SignHyperfield.zero_eq]
  · simp [SignHyperfield.zero_eq]
  · simp [SignHyperfield.zero_eq, SignHyperfield.one_eq]
  · simp [SignHyperfield.one_eq, range_toSign4]
  · simp [SignHyperfield.zero_eq, SignHyperfield.one_eq]
  · simp [SignHyperfield.one_eq, SignHyperfield.hadd_one_one]

/-- Bundled injective good hypergroup homomorphism embedding `SignHyperfield` into `Sign4`. -/
def toSign4Hom : HypergroupHom SignHyperfield Sign4 where
  toFun := toSign4
  map_zero' := toSign4_zero
  image_hadd' := toSign4_image_hadd

/-- Definitional unfolding of `SignHyperfield.toSign4Hom` as a function. -/
lemma toSign4Hom_def : (toSign4Hom : SignHyperfield → Sign4) = toSign4 := rfl

/-- Evaluation of `SignHyperfield.toSign4Hom`. -/
@[simp, grind =] theorem toSign4Hom_apply (x : SignHyperfield) :
    toSign4Hom x = toSign4 x := rfl

/-- `SignHyperfield.toSign4Hom` is injective. -/
theorem toSign4Hom_injective : Function.Injective toSign4Hom :=
  toSign4_injective

/-- The image of `SignHyperfield.toSign4Hom` in `Sign4` is `{0, +, -}`. -/
theorem range_toSign4Hom : Set.range toSign4Hom = {0, .pos, .neg} := by
  ext σ
  cases σ
  · exact ⟨fun _ ↦ by simp [Sign4.zero_eq], fun _ ↦ ⟨0, by simp [Sign4.zero_eq]⟩⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨1, by simp⟩⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨.negOne, by simp⟩⟩
  · simp [Set.mem_range]

end SignHyperfield

/-! ### 2. Sign Images and Realization -/

private lemma cases_sign {P : Hypernumber → Prop} (zero : P 0)
    (pos : ∀ a (ha : 0 < a), P (Hypernumber.ofPos a ha))
    (neg : ∀ a (ha : 0 < a), P (Hypernumber.ofNeg a ha))
    (lambda : ∀ a (ha : 0 < a), P (Hypernumber.ofLambda a ha)) : ∀ x, P x
  | .zero => zero
  | .of .pos a ha => pos a ha
  | .of .neg a ha => neg a ha
  | .of .lambda a ha => lambda a ha

/-- The sign image `E_sign(x, y) = sgn '' (x ⊞ y)` of a hyper-sum in `Hypernumber`. -/
noncomputable def signImage (x y : Hypernumber) : Set Sign4 :=
  Hypernumber.sgn '' HyperAdd.hadd x y

/-- Definitional unfolding of `signImage`. -/
lemma signImage_def (x y : Hypernumber) :
    signImage x y = Hypernumber.sgn '' HyperAdd.hadd x y := rfl

/-- Membership characterization for `signImage`. -/
@[simp, grind =] theorem mem_signImage_iff {x y : Hypernumber} {σ : Sign4} :
    σ ∈ signImage x y ↔ ∃ z ∈ HyperAdd.hadd x y, z.sgn = σ :=
  Iff.rfl

/-- Every sign image `signImage x y` is nonempty. -/
theorem signImage_nonempty (x y : Hypernumber) : (signImage x y).Nonempty :=
  (Hypernumber.hadd_nonempty x y).image Hypernumber.sgn

/-- Every sign image `signImage x y` is finite. -/
theorem signImage_finite (x y : Hypernumber) : (signImage x y).Finite :=
  (Hypernumber.hadd_finite x y).image Hypernumber.sgn

/-- Sign images are symmetric in their two arguments. -/
theorem signImage_comm (x y : Hypernumber) : signImage x y = signImage y x := by
  simp only [signImage_def, Hypernumber.hadd_comm x y]

/-- On the embedded real line `Rc`, the sign image is the singleton `{realSign4 (r + s)}`. -/
@[simp, grind =] theorem signImage_iemb (r s : ℝ) :
    signImage (iemb r) (iemb s) = {realSign4 (r + s)} := by
  rw [signImage_def, hadd_iemb, Set.image_singleton, sgn_iemb]

/-- Pointwise sign-envelope inclusion: every sign occurring in `x ⊞ y` belongs to the
sign-layer hyper-sum `x.sgn ⊞ y.sgn`. -/
theorem signImage_subset_hadd_sgn (x y : Hypernumber) :
    signImage x y ⊆ HyperAdd.hadd x.sgn y.sgn := by
  cases x using cases_sign with
  | zero => simp [signImage_def]
  | pos a ha =>
    cases y using cases_sign with
    | zero => simp [signImage_def]
    | pos b hb => simp [signImage_def]
    | neg b hb =>
      rcases lt_trichotomy a b with h | rfl | h
      · rw [signImage_def, Hypernumber.hadd_ofPos_ofNeg_lt ha hb h]
        simp
      · simp [signImage_def]
      · rw [signImage_def, Hypernumber.hadd_ofPos_ofNeg_gt ha hb h]
        simp
    | lambda b hb => simp [signImage_def]
  | neg a ha =>
    cases y using cases_sign with
    | zero => simp [signImage_def]
    | pos b hb =>
      rcases lt_trichotomy a b with h | rfl | h
      · rw [signImage_def, Hypernumber.hadd_ofNeg_ofPos_lt ha hb h]
        simp
      · simp [signImage_def]
      · rw [signImage_def, Hypernumber.hadd_ofNeg_ofPos_gt ha hb h]
        simp
    | neg b hb => simp [signImage_def]
    | lambda b hb => simp [signImage_def]
  | lambda a ha =>
    cases y using cases_sign with
    | zero => simp [signImage_def]
    | pos b hb => simp [signImage_def]
    | neg b hb => simp [signImage_def]
    | lambda b hb => simp [signImage_def]

/-- The reachable sign set `R(σ, τ)` consisting of all signs that occur in `x ⊞ y` for
hypernumbers `x, y` with `x.sgn = σ` and `y.sgn = τ`. -/
def reachableSigns (σ τ : Sign4) : Set Sign4 :=
  {ρ | ∃ x y z : Hypernumber, x.sgn = σ ∧ y.sgn = τ ∧ z ∈ HyperAdd.hadd x y ∧ z.sgn = ρ}

/-- Definitional unfolding of `reachableSigns`. -/
lemma reachableSigns_def (σ τ : Sign4) :
    reachableSigns σ τ =
      {ρ | ∃ x y z : Hypernumber, x.sgn = σ ∧ y.sgn = τ ∧ z ∈ HyperAdd.hadd x y ∧ z.sgn = ρ} :=
  rfl

/-- Membership characterization for `reachableSigns`. -/
@[simp, grind =] theorem mem_reachableSigns_iff {σ τ ρ : Sign4} :
    ρ ∈ reachableSigns σ τ ↔
      ∃ x y z : Hypernumber, x.sgn = σ ∧ y.sgn = τ ∧ z ∈ HyperAdd.hadd x y ∧ z.sgn = ρ :=
  Iff.of_eq Set.mem_ofPred_eq

private lemma exists_sgn_eq (σ : Sign4) : ∃ x : Hypernumber, x.sgn = σ := by
  cases σ with
  | zero => exact ⟨0, rfl⟩
  | pos => exact ⟨Hypernumber.ofPos 1 one_pos, rfl⟩
  | neg => exact ⟨Hypernumber.ofNeg 1 one_pos, rfl⟩
  | lambda => exact ⟨Hypernumber.ofLambda 1 one_pos, rfl⟩

/-- Realization theorem: the reachable sign set `R(σ, τ)` equals the sign-layer hyper-sum
`σ ⊞ τ` for all `σ, τ : Sign4`. -/
theorem reachableSigns_eq_hadd (σ τ : Sign4) :
    reachableSigns σ τ = HyperAdd.hadd σ τ := by
  refine Set.Subset.antisymm ?_ ?_
  · intro ρ hρ
    rcases mem_reachableSigns_iff.mp hρ with ⟨x, y, z, rfl, rfl, hz, rfl⟩
    exact signImage_subset_hadd_sgn x y ⟨z, hz, rfl⟩
  · intro ρ hρ
    rw [mem_reachableSigns_iff]
    cases σ with
    | zero =>
      simp only [Sign4.zero_eq, Polygroup.zero_hadd, Set.mem_singleton_iff] at hρ
      subst hρ
      obtain ⟨y, hy⟩ := exists_sgn_eq ρ
      exact ⟨0, y, y, rfl, hy, by simp, hy⟩
    | pos =>
      cases τ with
      | zero =>
        simp only [Sign4.zero_eq, Polygroup.hadd_zero, Set.mem_singleton_iff] at hρ
        subst hρ
        exact ⟨Hypernumber.ofPos 1 one_pos, 0, Hypernumber.ofPos 1 one_pos, rfl, rfl, by simp, rfl⟩
      | pos =>
        rw [Sign4.hadd_pos_pos, Set.mem_singleton_iff] at hρ
        subst hρ
        exact ⟨Hypernumber.ofPos 1 one_pos, Hypernumber.ofPos 1 one_pos,
          Hypernumber.ofPos (1 + 1) (add_pos one_pos one_pos), rfl, rfl,
          Hypernumber.hadd_ofPos_ofPos 1 1 one_pos one_pos ▸ Set.mem_singleton _, rfl⟩
      | neg =>
        rw [Sign4.hadd_pos_neg, Set.mem_insert_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hρ
        rcases hρ with rfl | rfl | rfl
        · exact ⟨Hypernumber.ofPos 2 two_pos, Hypernumber.ofNeg 1 one_pos,
            Hypernumber.ofPos (2 - 1) (sub_pos.mpr one_lt_two), rfl, rfl,
            Hypernumber.hadd_ofPos_ofNeg_gt two_pos one_pos one_lt_two ▸ Set.mem_singleton _, rfl⟩
        · exact ⟨Hypernumber.ofPos 1 one_pos, Hypernumber.ofNeg 1 one_pos, 0, rfl, rfl,
            Hypernumber.hadd_ofPos_ofNeg_eq 1 one_pos ▸ Set.mem_singleton _, rfl⟩
        · exact ⟨Hypernumber.ofPos 1 one_pos, Hypernumber.ofNeg 2 two_pos,
            Hypernumber.ofNeg (2 - 1) (sub_pos.mpr one_lt_two), rfl, rfl,
            Hypernumber.hadd_ofPos_ofNeg_lt one_pos two_pos one_lt_two ▸ Set.mem_singleton _, rfl⟩
      | lambda =>
        rw [Sign4.hadd_pos_lambda, Set.mem_singleton_iff] at hρ
        subst hρ
        exact ⟨Hypernumber.ofPos 1 one_pos, Hypernumber.ofLambda 1 one_pos,
          Hypernumber.ofLambda (1 + 1) (add_pos one_pos one_pos), rfl, rfl,
          Hypernumber.hadd_ofPos_ofLambda 1 1 one_pos one_pos ▸ Set.mem_singleton _, rfl⟩
    | neg =>
      cases τ with
      | zero =>
        simp only [Sign4.zero_eq, Polygroup.hadd_zero, Set.mem_singleton_iff] at hρ
        subst hρ
        exact ⟨Hypernumber.ofNeg 1 one_pos, 0, Hypernumber.ofNeg 1 one_pos, rfl, rfl, by simp, rfl⟩
      | pos =>
        rw [Sign4.hadd_neg_pos, Set.mem_insert_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hρ
        rcases hρ with rfl | rfl | rfl
        · exact ⟨Hypernumber.ofNeg 1 one_pos, Hypernumber.ofPos 2 two_pos,
            Hypernumber.ofPos (2 - 1) (sub_pos.mpr one_lt_two), rfl, rfl,
            Hypernumber.hadd_ofNeg_ofPos_lt one_pos two_pos one_lt_two ▸ Set.mem_singleton _, rfl⟩
        · exact ⟨Hypernumber.ofNeg 1 one_pos, Hypernumber.ofPos 1 one_pos, 0, rfl, rfl,
            Hypernumber.hadd_ofNeg_ofPos_eq 1 one_pos ▸ Set.mem_singleton _, rfl⟩
        · exact ⟨Hypernumber.ofNeg 2 two_pos, Hypernumber.ofPos 1 one_pos,
            Hypernumber.ofNeg (2 - 1) (sub_pos.mpr one_lt_two), rfl, rfl,
            Hypernumber.hadd_ofNeg_ofPos_gt two_pos one_pos one_lt_two ▸ Set.mem_singleton _, rfl⟩
      | neg =>
        rw [Sign4.hadd_neg_neg, Set.mem_singleton_iff] at hρ
        subst hρ
        exact ⟨Hypernumber.ofNeg 1 one_pos, Hypernumber.ofNeg 1 one_pos,
          Hypernumber.ofNeg (1 + 1) (add_pos one_pos one_pos), rfl, rfl,
          Hypernumber.hadd_ofNeg_ofNeg 1 1 one_pos one_pos ▸ Set.mem_singleton _, rfl⟩
      | lambda =>
        rw [Sign4.hadd_neg_lambda, Set.mem_singleton_iff] at hρ
        subst hρ
        exact ⟨Hypernumber.ofNeg 1 one_pos, Hypernumber.ofLambda 1 one_pos,
          Hypernumber.ofLambda (1 + 1) (add_pos one_pos one_pos), rfl, rfl,
          Hypernumber.hadd_ofNeg_ofLambda 1 1 one_pos one_pos ▸ Set.mem_singleton _, rfl⟩
    | lambda =>
      cases τ with
      | zero =>
        simp only [Sign4.zero_eq, Polygroup.hadd_zero, Set.mem_singleton_iff] at hρ
        subst hρ
        exact ⟨Hypernumber.ofLambda 1 one_pos, 0, Hypernumber.ofLambda 1 one_pos,
          rfl, rfl, by simp, rfl⟩
      | pos =>
        rw [Sign4.hadd_lambda_pos, Set.mem_singleton_iff] at hρ
        subst hρ
        exact ⟨Hypernumber.ofLambda 1 one_pos, Hypernumber.ofPos 1 one_pos,
          Hypernumber.ofLambda (1 + 1) (add_pos one_pos one_pos), rfl, rfl,
          Hypernumber.hadd_ofLambda_ofPos 1 1 one_pos one_pos ▸ Set.mem_singleton _, rfl⟩
      | neg =>
        rw [Sign4.hadd_lambda_neg, Set.mem_singleton_iff] at hρ
        subst hρ
        exact ⟨Hypernumber.ofLambda 1 one_pos, Hypernumber.ofNeg 1 one_pos,
          Hypernumber.ofLambda (1 + 1) (add_pos one_pos one_pos), rfl, rfl,
          Hypernumber.hadd_ofLambda_ofNeg 1 1 one_pos one_pos ▸ Set.mem_singleton _, rfl⟩
      | lambda =>
        have h21 : (2 : ℝ) ≠ 1 := by norm_num
        cases ρ with
        | zero =>
          exact ⟨Hypernumber.ofLambda 1 one_pos, Hypernumber.ofLambda 1 one_pos, 0,
            rfl, rfl, Hypernumber.hadd_ofLambda_ofLambda_eq 1 one_pos ▸ by simp, rfl⟩
        | pos =>
          refine ⟨Hypernumber.ofLambda 2 two_pos, Hypernumber.ofLambda 1 one_pos,
            Hypernumber.ofPos |(2 : ℝ) - 1| (abs_sub_pos.mpr h21), rfl, rfl, ?_, rfl⟩
          rw [Hypernumber.hadd_ofLambda_ofLambda_ne two_pos one_pos h21]
          simp
        | neg =>
          refine ⟨Hypernumber.ofLambda 2 two_pos, Hypernumber.ofLambda 1 one_pos,
            Hypernumber.ofNeg |(2 : ℝ) - 1| (abs_sub_pos.mpr h21), rfl, rfl, ?_, rfl⟩
          rw [Hypernumber.hadd_ofLambda_ofLambda_ne two_pos one_pos h21]
          simp
        | lambda =>
          exact ⟨Hypernumber.ofLambda 1 one_pos, Hypernumber.ofLambda 1 one_pos,
            Hypernumber.ofLambda (2 * 1) (mul_pos two_pos one_pos), rfl, rfl,
            Hypernumber.hadd_ofLambda_ofLambda_eq 1 one_pos ▸ Set.mem_insert _ _, rfl⟩

/-- The union of `signImage x y` over all `x, y : Hypernumber` with fixed signs `σ, τ` equals
`HyperAdd.hadd σ τ`. -/
theorem iUnion_signImage_eq_hadd (σ τ : Sign4) :
    (⋃ (x : Hypernumber) (_ : x.sgn = σ) (y : Hypernumber) (_ : y.sgn = τ), signImage x y) =
      HyperAdd.hadd σ τ := by
  rw [← reachableSigns_eq_hadd σ τ]
  ext ρ
  simp [mem_reachableSigns_iff, mem_signImage_iff]

/-! ### 3. Lax Morphisms and Sign Envelope -/

/-- Definitional unfolding of `IsLaxHypermagmaHom`. -/
lemma isLaxHypermagmaHom_def {M N : Type*} [HyperAdd M] [HyperAdd N] (f : M → N) :
    IsLaxHypermagmaHom f =
      ((∀ x y : M, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
        (∀ x y : N, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
        Hyperop.IsInclusionHom HyperAdd.hadd HyperAdd.hadd f ∧
        (∀ x y : M, (HyperAdd.hadd x y).Nonempty) ∧
        (∀ x y : N, (HyperAdd.hadd x y).Nonempty)) := rfl

/-- Characterization of `IsLaxHypermagmaHom`. -/
@[simp, grind =] theorem isLaxHypermagmaHom_iff {M N : Type*} [HyperAdd M] [HyperAdd N]
    {f : M → N} :
    IsLaxHypermagmaHom f ↔
      (∀ x y : M, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
        (∀ x y : N, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
        Hyperop.IsInclusionHom HyperAdd.hadd HyperAdd.hadd f ∧
        (∀ x y : M, (HyperAdd.hadd x y).Nonempty) ∧
        (∀ x y : N, (HyperAdd.hadd x y).Nonempty) :=
  Iff.rfl

/-- Inclusion homomorphism property extracted from a lax hypermagma morphism. -/
theorem IsLaxHypermagmaHom.isInclusionHom {M N : Type*} [HyperAdd M] [HyperAdd N] {f : M → N}
    (hf : IsLaxHypermagmaHom f) : Hyperop.IsInclusionHom HyperAdd.hadd HyperAdd.hadd f :=
  hf.2.2.1

/-- Definitional unfolding of `IsSignEnvelope`. -/
lemma isSignEnvelope_def (H S : Type*) [HyperAdd H] [AddCanonicalHypergroup S] (π : H → S) :
    IsSignEnvelope H S π =
      ((∀ x y : H, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
        Hyperop.IsInclusionHom HyperAdd.hadd HyperAdd.hadd π ∧
        (∀ σ τ : S, ∀ ρ ∈ HyperAdd.hadd σ τ,
          ∃ x y z : H, π x = σ ∧ π y = τ ∧ z ∈ HyperAdd.hadd x y ∧ π z = ρ) ∧
        (∀ x y : H, (HyperAdd.hadd x y).Nonempty)) := rfl

/-- Characterization of `IsSignEnvelope`. -/
@[simp, grind =] theorem isSignEnvelope_iff {H S : Type*} [HyperAdd H] [AddCanonicalHypergroup S]
    {π : H → S} :
    IsSignEnvelope H S π ↔
      (∀ x y : H, HyperAdd.hadd x y = HyperAdd.hadd y x) ∧
        Hyperop.IsInclusionHom HyperAdd.hadd HyperAdd.hadd π ∧
        (∀ σ τ : S, ∀ ρ ∈ HyperAdd.hadd σ τ,
          ∃ x y z : H, π x = σ ∧ π y = τ ∧ z ∈ HyperAdd.hadd x y ∧ π z = ρ) ∧
        (∀ x y : H, (HyperAdd.hadd x y).Nonempty) :=
  Iff.rfl

/-- Every sign envelope map `π : H → S` is a lax hypermagma morphism. -/
theorem IsSignEnvelope.isLaxHypermagmaHom {H S : Type*} [HyperAdd H] [AddCanonicalHypergroup S]
    {π : H → S} (hπ : IsSignEnvelope H S π) : IsLaxHypermagmaHom π :=
  ⟨hπ.1, AddCanonicalHypergroup.hadd_comm, hπ.2.1, hπ.2.2.2,
    fun x y ↦ Polygroup.hadd_nonempty x y⟩

/-- The sign map `Hypernumber.sgn : Hypernumber → Sign4` is a lax hypermagma morphism. -/
theorem sgn_isLaxHypermagmaHom : IsLaxHypermagmaHom Hypernumber.sgn :=
  ⟨Hypernumber.hadd_comm, Sign4.hadd_comm,
    Hyperop.isInclusionHom_iff.mpr signImage_subset_hadd_sgn,
    Hypernumber.hadd_nonempty, Sign4.hadd_nonempty⟩

/-- Restated realization property for reachable sign sets: `reachableSigns σ τ = σ ⊞ τ`, and
every `ρ ∈ σ ⊞ τ` occurs as the sign of an element of `x ⊞ y` with `x.sgn = σ` and
`y.sgn = τ`. -/
theorem reachableSigns_eq_hadd_again (σ τ : Sign4) :
    reachableSigns σ τ = HyperAdd.hadd σ τ ∧
      ∀ ρ ∈ HyperAdd.hadd σ τ,
        ∃ x y z : Hypernumber, x.sgn = σ ∧ y.sgn = τ ∧ z ∈ HyperAdd.hadd x y ∧ z.sgn = ρ := by
  have heq : reachableSigns σ τ = HyperAdd.hadd σ τ := reachableSigns_eq_hadd σ τ
  refine ⟨heq, fun ρ hρ ↦ ?_⟩
  rw [← heq, mem_reachableSigns_iff] at hρ
  exact hρ

/-- `(Sign4, HyperAdd.hadd, Hypernumber.sgn)` is a sign envelope for `(Hypernumber,
HyperAdd.hadd)`. -/
theorem sgn_isSignEnvelope : IsSignEnvelope Hypernumber Sign4 Hypernumber.sgn :=
  ⟨Hypernumber.hadd_comm, sgn_isLaxHypermagmaHom.isInclusionHom,
    fun σ τ ρ hρ ↦ (reachableSigns_eq_hadd_again σ τ).2 ρ hρ,
    Hypernumber.hadd_nonempty⟩

/-- Every sign image `signImage x y` is contained in the reachable sign set
`reachableSigns x.sgn y.sgn`. -/
theorem signImage_subset_reachableSigns (x y : Hypernumber) :
    signImage x y ⊆ reachableSigns x.sgn y.sgn := by
  rw [reachableSigns_eq_hadd]
  exact signImage_subset_hadd_sgn x y

/-- The map `(σ, τ) ↦ reachableSigns σ τ` coincides as a binary operation with `HyperAdd.hadd`
on `Sign4`. -/
theorem reachableSigns_eq : reachableSigns = HyperAdd.hadd :=
  funext fun σ ↦ funext fun τ ↦ reachableSigns_eq_hadd σ τ

end Papers.arxiv_2602_21207

end
