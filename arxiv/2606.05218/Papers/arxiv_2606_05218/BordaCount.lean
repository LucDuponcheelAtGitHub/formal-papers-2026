module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Michael Johnson, Richard
   Buckland, "Counting Votes with Multisets", arXiv:2606.05218 (v1),
   https://arxiv.org/abs/2606.05218v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Finsupp.Monad
public import Papers.arxiv_2606_05218.MultisetBasics

/-!
# Multiset Monad and De Borda Vote Counting (Section 5)

This module formalizes Section 5 of Bart Jacobs, Michael Johnson, and Richard Buckland, "Counting
Votes with Multisets" (`arXiv:2606.05218v1`), under standard Lean axioms. It instantiates the
monad structure `(mltUnit, mltFlatten)` and `mltMonad` on natural-number multisets `NatMlt X`,
proves the monad unit, associativity, naturality, and total-size identities, verifies the
numerical flattening illustration, defines general weighted ballots `weightedBallot` and De Borda
vote counting `bordaCount` (including its monadic flatten-map factorization and total-size
formula), and computes the De Borda tally and winner on the 100-voter four-candidate preference
table.

## Main declarations

- `Papers.arxiv_2606_05218.mltUnit`, `Papers.arxiv_2606_05218.mltUnit_def`,
  `Papers.arxiv_2606_05218.mltUnit_eq_ket`, `Papers.arxiv_2606_05218.mltUnit_apply`,
  `Papers.arxiv_2606_05218.mltFlatten`, `Papers.arxiv_2606_05218.mltFlatten_def`,
  `Papers.arxiv_2606_05218.mltFlatten_apply`, `Papers.arxiv_2606_05218.mltFlatten_zero`,
  `Papers.arxiv_2606_05218.mltFlatten_add`, `Papers.arxiv_2606_05218.mltFlatten_ket`,
  `Papers.arxiv_2606_05218.mltFlatten_smul`, `Papers.arxiv_2606_05218.mltFlatten_mltUnit`,
  `Papers.arxiv_2606_05218.mltFlatten_mapDomain_mltUnit`,
  `Papers.arxiv_2606_05218.mltFlatten_mltFlatten`,
  `Papers.arxiv_2606_05218.mapDomain_mltFlatten`,
  `Papers.arxiv_2606_05218.mltSize_mltUnit`, `Papers.arxiv_2606_05218.mltSize_mltFlatten`,
  `Papers.arxiv_2606_05218.mltMonad`, `Papers.arxiv_2606_05218.mltMonad_obj`,
  `Papers.arxiv_2606_05218.mltMonad_map`, `Papers.arxiv_2606_05218.mltMonad_η_app`,
  `Papers.arxiv_2606_05218.mltMonad_μ_app`: multiset monad unit, flattening, algebraic and
  monad laws, total-size laws, and `CategoryTheory.Monad (Type u)` instance.
- `Papers.arxiv_2606_05218.bordaFlattenExample`: numerical flattening identity
  `mltFlatten (2|3|a⟩ + 4|b⟩⟩ + 3|5|a⟩ + 6|b⟩⟩) = 21|a⟩ + 26|b⟩`.
- `Papers.arxiv_2606_05218.weightedBallot`, `Papers.arxiv_2606_05218.weightedBallot_def`,
  `Papers.arxiv_2606_05218.weightedBallot_nil`,
  `Papers.arxiv_2606_05218.weightedBallot_nil_right`,
  `Papers.arxiv_2606_05218.weightedBallot_cons`,
  `Papers.arxiv_2606_05218.mltSize_weightedBallot_of_le`,
  `Papers.arxiv_2606_05218.bordaCount`, `Papers.arxiv_2606_05218.bordaCount_def`,
  `Papers.arxiv_2606_05218.bordaCount_apply`, `Papers.arxiv_2606_05218.bordaCount_zero`,
  `Papers.arxiv_2606_05218.bordaCount_add`, `Papers.arxiv_2606_05218.bordaCount_smul`,
  `Papers.arxiv_2606_05218.bordaCount_ket`,
  `Papers.arxiv_2606_05218.bordaCount_eq_flatten_map`,
  `Papers.arxiv_2606_05218.bordaCount_size`: general weighted ballots and De Borda count
  homomorphism with its monadic factorization and size theorem.
- `Papers.arxiv_2606_05218.bordaPrefTable`,
  `Papers.arxiv_2606_05218.mltSize_bordaPrefTable`,
  `Papers.arxiv_2606_05218.bordaPrefTable_count_apply`,
  `Papers.arxiv_2606_05218.bordaPrefTable_eq`,
  `Papers.arxiv_2606_05218.bordaPrefTable_size`,
  `Papers.arxiv_2606_05218.bordaPrefTable_winner`: 100-voter preference table and its De Borda
  count `240|a⟩ + 240|b⟩ + 226|c⟩ + 294|d⟩` of size `1000` with unique winner `d`.

## Source correspondence

- `multiset-counting.tex` (`arXiv:2606.05218v1`), Section 5 (`multiset-counting.tex:1042-1138`):
  - Definition 5.1 (`multiset-counting.tex:1054-1071`): `mltUnit`, `mltFlatten`, `mltMonad`, and
    their algebraic, monad, and size identities.
  - `multiset-counting.tex:1077-1087`: `bordaFlattenExample`.
  - `multiset-counting.tex:1089-1127` and Equation (6) (`multiset-counting.tex:811-830`):
    `weightedBallot`, `bordaCount`, `bordaPrefTable`, `bordaPrefTable_eq`, `bordaPrefTable_size`,
    `bordaPrefTable_winner`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05218

universe u

/-! ### Multiset monad unit, flattening, and monad laws -/

/-- The monadic unit `mltUnit x = 1|x⟩` embedding `x : X` into `NatMlt X` as a singleton
multiset. -/
@[expose, nolint defsWithUnderscore] noncomputable def mltUnit {X : Type*} (x : X) : NatMlt X :=
  Finsupp.unit x

/-- Definitional unfolding of `mltUnit`. -/
theorem mltUnit_def {X : Type*} (x : X) : mltUnit x = Finsupp.unit x :=
  rfl

/-- Expressing `mltUnit x` in ket notation as `ket 1 x`. -/
theorem mltUnit_eq_ket {X : Type*} (x : X) : mltUnit x = ket 1 x :=
  rfl

/-- Pointwise multiplicity of `mltUnit x` at `y : X`. -/
@[simp]
theorem mltUnit_apply {X : Type*} [DecidableEq X] (x y : X) :
    mltUnit x y = if x = y then 1 else 0 :=
  Finsupp.unit_apply x y

/-- The monadic flattening homomorphism `mltFlatten : NatMlt (NatMlt X) →+ NatMlt X` sending
`∑ i, nᵢ |φᵢ⟩` to `∑ i, nᵢ • φᵢ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def mltFlatten {X : Type*} :
    NatMlt (NatMlt X) →+ NatMlt X :=
  Finsupp.flatten

/-- Definitional unfolding of `mltFlatten`. -/
theorem mltFlatten_def {X : Type*} :
    (mltFlatten : NatMlt (NatMlt X) →+ NatMlt X) = Finsupp.flatten :=
  rfl

/-- Evaluation of `mltFlatten Φ` as `Φ.sum fun φ n ↦ n • φ`. -/
theorem mltFlatten_apply {X : Type*} (Φ : NatMlt (NatMlt X)) :
    mltFlatten Φ = Φ.sum fun φ n ↦ n • φ :=
  rfl

/-- Flattening the empty multiset of multisets yields `0`. -/
@[simp]
theorem mltFlatten_zero {X : Type*} :
    mltFlatten (0 : NatMlt (NatMlt X)) = 0 :=
  mltFlatten.map_zero

/-- Flattening commutes with multiset addition. -/
@[simp]
theorem mltFlatten_add {X : Type*} (Φ Ψ : NatMlt (NatMlt X)) :
    mltFlatten (Φ + Ψ) = mltFlatten Φ + mltFlatten Ψ :=
  mltFlatten.map_add Φ Ψ

/-- Flattening a singleton ket `ket n φ` yields `n • φ`. -/
@[simp]
theorem mltFlatten_ket {X : Type*} (n : ℕ) (φ : NatMlt X) :
    mltFlatten (ket n φ) = n • φ := by
  rw [mltFlatten_def, ket_def, Finsupp.flatten_single]

/-- Flattening commutes with scalar multiplication by `n : ℕ`. -/
theorem mltFlatten_smul {X : Type*} (n : ℕ) (Φ : NatMlt (NatMlt X)) :
    mltFlatten (n • Φ) = n • mltFlatten Φ := by
  rw [mltFlatten_def, Finsupp.flatten_smul]

/-- Left monad unit law: flattening `mltUnit φ` recovers `φ`. -/
@[simp]
theorem mltFlatten_mltUnit {X : Type*} (φ : NatMlt X) :
    mltFlatten (mltUnit φ) = φ := by
  rw [mltFlatten_def, mltUnit_def, Finsupp.flatten_unit]

/-- Right monad unit law: pushing `φ` forward along `mltUnit` and flattening recovers `φ`. -/
@[simp]
theorem mltFlatten_mapDomain_mltUnit {X : Type*} (φ : NatMlt X) :
    mltFlatten (φ.mapDomain mltUnit) = φ := by
  have hunit : (mltUnit : X → NatMlt X) = Finsupp.unit := funext mltUnit_def
  rw [mltFlatten_def, hunit, Finsupp.flatten_mapDomain_unit]

/-- Monad associativity law: flattening twice agrees with pushing forward along `mltFlatten` and
flattening. -/
theorem mltFlatten_mltFlatten {X : Type*} (Ψ : NatMlt (NatMlt (NatMlt X))) :
    mltFlatten (mltFlatten Ψ) = mltFlatten (Ψ.mapDomain mltFlatten) := by
  rw [mltFlatten_def]
  exact Finsupp.flatten_flatten Ψ

/-- Naturality of `mltFlatten` with respect to `Finsupp.mapDomain`. -/
theorem mapDomain_mltFlatten {X Y : Type*} (Φ : NatMlt (NatMlt X)) (f : X → Y) :
    (mltFlatten Φ).mapDomain f = mltFlatten (Φ.mapDomain (Finsupp.mapDomain f)) := by
  rw [mltFlatten_def]
  exact Finsupp.mapDomain_flatten Φ f

/-- Any unit multiset `mltUnit x` has total size `1`. -/
@[simp]
theorem mltSize_mltUnit {X : Type*} (x : X) :
    mltSize (mltUnit x) = 1 := by
  rw [mltSize_def, mltUnit_def, Finsupp.totalMass_unit]

/-- The total size of a flattened multiset `mltFlatten Φ` equals
`Φ.sum fun φ n ↦ n * mltSize φ`. -/
theorem mltSize_mltFlatten {X : Type*} (Φ : NatMlt (NatMlt X)) :
    mltSize (mltFlatten Φ) = Φ.sum fun φ n ↦ n * mltSize φ := by
  rw [mltSize_def, mltFlatten_def, Finsupp.totalMass_flatten]
  rfl

/-- The multiset monad `NatMlt` on `Type u`, with unit `mltUnit` and multiplication
`mltFlatten`. -/
@[expose, nolint defsWithUnderscore] noncomputable def mltMonad : CategoryTheory.Monad (Type u) :=
  CategoryTheory.Monad.finsuppMonad ℕ

/-- Object action of `mltMonad`. -/
@[simp]
theorem mltMonad_obj (X : Type u) :
    mltMonad.obj X = NatMlt X :=
  rfl

/-- Morphism action of `mltMonad`. -/
@[simp]
theorem mltMonad_map {X Y : Type u} (f : X ⟶ Y) :
    mltMonad.map f = TypeCat.ofHom (Finsupp.mapDomain f) :=
  rfl

/-- Unit component of `mltMonad`. -/
@[simp]
theorem mltMonad_η_app (X : Type u) :
    mltMonad.η.app X = TypeCat.ofHom (mltUnit : X → NatMlt X) :=
  rfl

/-- Multiplication component of `mltMonad`. -/
@[simp]
theorem mltMonad_μ_app (X : Type u) :
    mltMonad.μ.app X = TypeCat.ofHom (mltFlatten : NatMlt (NatMlt X) → NatMlt X) :=
  rfl

/-- Numerical flattening illustration:
`mltFlatten (2|3|a⟩ + 4|b⟩⟩ + 3|5|a⟩ + 6|b⟩⟩) = 21|a⟩ + 26|b⟩`. -/
theorem bordaFlattenExample :
    mltFlatten (ket 2 (ket 3 Cand4.a + ket 4 .b) + ket 3 (ket 5 Cand4.a + ket 6 .b)) =
      ket 21 Cand4.a + ket 26 .b := by
  ext x
  cases x <;> simp

/-! ### General De Borda vote counting -/

/-- Weighted ballot `weightedBallot weights ballot` assigning weight `wᵢ` from `weights` to the
corresponding candidate `xᵢ` in `ballot` and summing the resulting kets. -/
@[expose, nolint defsWithUnderscore] noncomputable def weightedBallot {X : Type*}
    (weights : List ℕ) (ballot : Lst X) : NatMlt X :=
  (List.zipWith (fun w x ↦ ket w x) weights ballot).sum

/-- Definitional unfolding of `weightedBallot`. -/
theorem weightedBallot_def {X : Type*} (weights : List ℕ) (ballot : Lst X) :
    weightedBallot weights ballot = (List.zipWith (fun w x ↦ ket w x) weights ballot).sum :=
  rfl

/-- A weighted ballot with an empty weight list `[]` evaluates to `0`. -/
@[simp]
theorem weightedBallot_nil {X : Type*} (ballot : Lst X) :
    weightedBallot [] ballot = 0 := by
  simp [weightedBallot]

/-- Evaluating a weighted ballot on an empty preference list `[]` yields `0`. -/
@[simp]
theorem weightedBallot_nil_right {X : Type*} (weights : List ℕ) :
    weightedBallot weights ([] : Lst X) = 0 := by
  simp [weightedBallot]

/-- Prepending weight `w` and candidate `x` to `weights` and `ballot` adds `ket w x` to
`weightedBallot weights ballot`. -/
@[simp]
theorem weightedBallot_cons {X : Type*} (w : ℕ) (weights : List ℕ) (x : X) (ballot : Lst X) :
    weightedBallot (w :: weights) (x :: ballot) = ket w x + weightedBallot weights ballot := by
  simp [weightedBallot]

/-- When `weights.length ≤ ballot.length`, the total size of `weightedBallot weights ballot` equals
`weights.sum`. -/
theorem mltSize_weightedBallot_of_le {X : Type*} (weights : List ℕ) (ballot : Lst X)
    (h : weights.length ≤ ballot.length) :
    mltSize (weightedBallot weights ballot) = weights.sum := by
  induction weights generalizing ballot with
  | nil => simp
  | cons w weights ih =>
    cases ballot with
    | nil => exact absurd h (Nat.not_succ_le_zero _)
    | cons x xs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      rw [weightedBallot_cons, mltSize_add, mltSize_ket, ih xs h, List.sum_cons]

/-- General De Borda count homomorphism `bordaCount weights : NatMlt (Lst X) →+ NatMlt X`
summing `n • weightedBallot weights ballot` over all preference lists `ballot` with multiplicity
`n`. -/
@[expose, nolint defsWithUnderscore] noncomputable def bordaCount {X : Type*} (weights : List ℕ) :
    NatMlt (Lst X) →+ NatMlt X :=
  Finsupp.liftAddHom fun ballot ↦ (smulAddHom ℕ (NatMlt X)).flip (weightedBallot weights ballot)

/-- Definitional unfolding of `bordaCount`. -/
theorem bordaCount_def {X : Type*} (weights : List ℕ) :
    (bordaCount weights : NatMlt (Lst X) →+ NatMlt X) =
      Finsupp.liftAddHom fun ballot ↦
        (smulAddHom ℕ (NatMlt X)).flip (weightedBallot weights ballot) :=
  rfl

/-- Evaluation of `bordaCount weights Φ` as
`Φ.sum fun ballot n ↦ n • weightedBallot weights ballot`. -/
theorem bordaCount_apply {X : Type*} (weights : List ℕ) (Φ : NatMlt (Lst X)) :
    bordaCount weights Φ = Φ.sum fun ballot n ↦ n • weightedBallot weights ballot :=
  rfl

/-- Evaluating `bordaCount weights` on the empty ballot multiset `0` yields `0`. -/
@[simp]
theorem bordaCount_zero {X : Type*} (weights : List ℕ) :
    bordaCount weights (0 : NatMlt (Lst X)) = 0 :=
  (bordaCount weights).map_zero

/-- De Borda vote counting is additive across ballot multisets. -/
@[simp]
theorem bordaCount_add {X : Type*} (weights : List ℕ) (Φ Ψ : NatMlt (Lst X)) :
    bordaCount weights (Φ + Ψ) = bordaCount weights Φ + bordaCount weights Ψ :=
  (bordaCount weights).map_add Φ Ψ

/-- De Borda vote counting commutes with scalar multiplication by `n : ℕ`. -/
theorem bordaCount_smul {X : Type*} (weights : List ℕ) (n : ℕ) (Φ : NatMlt (Lst X)) :
    bordaCount weights (n • Φ) = n • bordaCount weights Φ :=
  map_nsmul (bordaCount weights) n Φ

/-- De Borda count of a singleton ket `ket n ballot` scales `weightedBallot weights ballot` by
`n`. -/
@[simp]
theorem bordaCount_ket {X : Type*} (weights : List ℕ) (n : ℕ) (ballot : Lst X) :
    bordaCount weights (ket n ballot) = n • weightedBallot weights ballot := by
  rw [bordaCount_def, ket_def, Finsupp.liftAddHom_apply_single]
  rfl

/-- Monadic factorization of De Borda counting: `bordaCount weights Φ` equals mapping
`weightedBallot weights` over `Φ` and flattening with `mltFlatten`. -/
theorem bordaCount_eq_flatten_map {X : Type*} (weights : List ℕ) (Φ : NatMlt (Lst X)) :
    bordaCount weights Φ = mltFlatten (Φ.mapDomain (weightedBallot weights)) := by
  rw [bordaCount_apply, mltFlatten_def, Finsupp.flatten_apply,
    Finsupp.sum_mapDomain_index (fun ψ ↦ zero_smul ℕ ψ) (fun ψ r s ↦ add_smul r s ψ)]

/-- When every ballot in `Φ.support` has length at least `weights.length`, the total size of
`bordaCount weights Φ` equals `mltSize Φ * weights.sum`. -/
theorem bordaCount_size {X : Type*} (weights : List ℕ) (Φ : NatMlt (Lst X))
    (h : ∀ l ∈ Φ.support, weights.length ≤ l.length) :
    mltSize (bordaCount weights Φ) = mltSize Φ * weights.sum := by
  rw [bordaCount_eq_flatten_map, mltSize_mltFlatten,
    Finsupp.sum_mapDomain_index (fun ψ ↦ zero_mul (mltSize ψ))
      (fun ψ r s ↦ add_mul r s (mltSize ψ))]
  have hcongr :
      (Φ.sum fun l n ↦ n * mltSize (weightedBallot weights l)) =
        Φ.sum fun _ n ↦ n * weights.sum := by
    refine Finsupp.sum_congr fun l hl ↦ ?_
    rw [mltSize_weightedBallot_of_le weights l (h l hl)]
  rw [hcongr, ← Finsupp.sum_mul, ← Finsupp.totalMass_apply, ← mltSize_def]

/-! ### Four-candidate preference table De Borda calculation -/

/-- The 100-voter preference multiset `bordaPrefTable : NatMlt (Lst Cand4)` from the 11-column
four-candidate preference table. -/
@[expose, nolint defsWithUnderscore] noncomputable def bordaPrefTable : NatMlt (Lst Cand4) :=
  ket 7 [.a, .b, .d, .c] + ket 2 [.a, .c, .d, .b] + ket 7 [.a, .d, .c, .b] +
    ket 8 [.b, .a, .c, .d] + ket 7 [.b, .c, .d, .a] + ket 19 [.b, .d, .c, .a] +
    ket 12 [.c, .a, .d, .b] + ket 12 [.d, .a, .b, .c] + ket 8 [.d, .a, .c, .b] +
    ket 6 [.d, .b, .c, .a] + ket 12 [.d, .c, .a, .b]

/-- Total number of ballots in `bordaPrefTable` is `100`. -/
@[simp]
theorem mltSize_bordaPrefTable : mltSize bordaPrefTable = 100 := by
  simp [bordaPrefTable]

/-- Pointwise De Borda score of candidate `x : Cand4` in
`bordaCount [4, 3, 2, 1] bordaPrefTable`. -/
@[simp]
theorem bordaPrefTable_count_apply (x : Cand4) :
    bordaCount [4, 3, 2, 1] bordaPrefTable x =
      match x with | .a => 240 | .b => 240 | .c => 226 | .d => 294 := by
  cases x <;> simp [bordaPrefTable]

/-- De Borda tally of `bordaPrefTable` with weights `[4, 3, 2, 1]` evaluates to
`240|a⟩ + 240|b⟩ + 226|c⟩ + 294|d⟩`. -/
theorem bordaPrefTable_eq :
    bordaCount [4, 3, 2, 1] bordaPrefTable =
      ket 240 .a + ket 240 .b + ket 226 .c + ket 294 .d := by
  ext x
  cases x <;> simp

/-- Total score across all candidates in `bordaCount [4, 3, 2, 1] bordaPrefTable` is `1000`. -/
theorem bordaPrefTable_size :
    mltSize (bordaCount [4, 3, 2, 1] bordaPrefTable) = 1000 := by
  rw [bordaPrefTable_eq]
  simp

/-- Candidate `d` strictly outperforms every other candidate under the De Borda count on
`bordaPrefTable`. -/
theorem bordaPrefTable_winner :
    ∀ x : Cand4, x ≠ .d →
      bordaCount [4, 3, 2, 1] bordaPrefTable x < bordaCount [4, 3, 2, 1] bordaPrefTable .d := by
  intro x hx
  cases x
  · simp
  · simp
  · simp
  · exact absurd rfl hx

end Papers.arxiv_2606_05218
