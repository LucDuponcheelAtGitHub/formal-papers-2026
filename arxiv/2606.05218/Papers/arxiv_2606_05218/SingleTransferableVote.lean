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

public import Papers.arxiv_2606_05218.BordaCount
public import Papers.arxiv_2606_05218.InstantRunoff
public import Mathlib.Data.NNRat.Floor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Single Transferable Vote Counting and Permutation Invariance (Sections 6 and 7)

This module formalizes Sections 6 and 7 of Bart Jacobs, Michael Johnson, and Richard Buckland,
"Counting Votes with Multisets" (`arXiv:2606.05218v1`), under standard Lean axioms. It develops
non-negative rational multisets `RatMlt X` (Notation 6.1), their monad structure `ratMltMonad` and
natural-number embedding `natToRatMlt`, the Droop quota `droopQuota` and Droop quota winner
uniqueness theorem, weighted Gregory surplus transfer (`stvElectStep`, `stvElectManyStep`),
candidate elimination (`stvElimStep`), multi-round STV execution (`stvRun`) with length,
no-duplicate, and active-subset invariants, vote-permutation invariance for accumulation, De Borda
counting, instant-runoff voting, and STV, and the 250-voter five-candidate STV worked example
together with the Lean counterexample and repair for Round 3.

## Main declarations

- `Papers.arxiv_2606_05218.RatMlt`, `Papers.arxiv_2606_05218.ratKet`,
  `Papers.arxiv_2606_05218.ratSize`, `Papers.arxiv_2606_05218.ratMltMap`,
  `Papers.arxiv_2606_05218.ratUnit`, `Papers.arxiv_2606_05218.ratFlatten`,
  `Papers.arxiv_2606_05218.ratMltMonad`, `Papers.arxiv_2606_05218.natToRatMlt`:
  non-negative rational multisets, ket generators, total size, functorial pushforward, monad
  operations and `CategoryTheory.Monad (Type u)` instance, and canonical embedding of `NatMlt X`.
- `Papers.arxiv_2606_05218.droopQuota`, `Papers.arxiv_2606_05218.droopQuotaNat`,
  `Papers.arxiv_2606_05218.droopQuota_natCast`, `Papers.arxiv_2606_05218.droopQuota_pos`,
  `Papers.arxiv_2606_05218.lt_mul_droopQuota`,
  `Papers.arxiv_2606_05218.droopQuota_winner_uniqueness`: Droop quota definition, natural-number
  division correspondence, strict total-vote bound, and uniqueness of `S` quota-achieving winners.
- `Papers.arxiv_2606_05218.headSlice`, `Papers.arxiv_2606_05218.ratSize_headSlice`,
  `Papers.arxiv_2606_05218.stvElectStep`, `Papers.arxiv_2606_05218.stvElectStep_eq_transfer`,
  `Papers.arxiv_2606_05218.ratSize_stvElectStep`, `Papers.arxiv_2606_05218.deleteCands`,
  `Papers.arxiv_2606_05218.stvElectManyStep`,
  `Papers.arxiv_2606_05218.ratSize_stvElectManyStep`, `Papers.arxiv_2606_05218.stvElimStep`,
  `Papers.arxiv_2606_05218.ratSize_stvElimStep`, `Papers.arxiv_2606_05218.stvRun`,
  `Papers.arxiv_2606_05218.stvRun_length_le`, `Papers.arxiv_2606_05218.stvRun_nodup`,
  `Papers.arxiv_2606_05218.stvRun_subset`: weighted Gregory surplus transfer, candidate
  elimination, and multi-round STV execution.
- `Papers.arxiv_2606_05218.bordaPrefTable_eq_irvPrefTable`,
  `Papers.arxiv_2606_05218.acc_perm_invariant`,
  `Papers.arxiv_2606_05218.bordaCount_perm_invariant`,
  `Papers.arxiv_2606_05218.irvRun_perm_invariant`,
  `Papers.arxiv_2606_05218.stvRun_perm_invariant`: preference-table identity between De Borda
  and instant-runoff examples and vote-permutation invariance across counting algorithms.
- `Papers.arxiv_2606_05218.Cand5`, `Papers.arxiv_2606_05218.stvPrefTable`,
  `Papers.arxiv_2606_05218.stvPhi0`, `Papers.arxiv_2606_05218.stvPhi1`,
  `Papers.arxiv_2606_05218.stvPhi2`, `Papers.arxiv_2606_05218.stvStep3_erratum_d_lt_b`,
  `Papers.arxiv_2606_05218.stvStep3_erratum_d_lt_c`,
  `Papers.arxiv_2606_05218.stvPhi3_hypothetical_elim_b`,
  `Papers.arxiv_2606_05218.stvPhi3Repaired`, `Papers.arxiv_2606_05218.stvPrefTable_run`:
  250-voter five-candidate STV worked example, Round 3 lowest-vote counterexample, and repaired
  four-round STV trace electing `[.a, .e, .c]`.

## Source correspondence

- `multiset-counting.tex` (`arXiv:2606.05218v1`):
  - Section 6 (`multiset-counting.tex:1141-1517`): Notation 6.1
    (`multiset-counting.tex:1254-1263`; `RatMlt`, `ratKet`, `ratSize`, `ratMltMap`, `ratUnit`,
    `ratFlatten`, `ratMltMonad`, `natToRatMlt`), `multiset-counting.tex:1349-1360` (`droopQuota`,
    `droopQuotaNat`, `droopQuota_natCast`, `droopQuota_pos`, `lt_mul_droopQuota`,
    `droopQuota_winner_uniqueness`), `multiset-counting.tex:1226-1234,1378-1506` (`headSlice`,
    `stvElectStep`, `stvElectStep_eq_transfer`, `ratSize_stvElectStep`, `deleteCands`,
    `stvElectManyStep`, `ratSize_stvElectManyStep`, `stvElimStep`, `ratSize_stvElimStep`,
    `stvRun`, `stvRun_length_le`, `stvRun_nodup`, `stvRun_subset`), and Equation (8)
    (`multiset-counting.tex:1274-1314`) / `multiset-counting.tex:1319-1517` (`Cand5`,
    `stvPrefTable`, `stvPhi0`, `stvPhi1`, `stvPhi2`, `stvPhi3Repaired`, `stvPrefTable_run`).
  - Section 7 (`multiset-counting.tex:1534-1538`): `bordaPrefTable_eq_irvPrefTable`,
    `acc_perm_invariant`, `bordaCount_perm_invariant`, `irvRun_perm_invariant`,
    `stvRun_perm_invariant`.

## Formalization Notes

- In `multiset-counting.tex` (`arXiv:2606.05218v1`), Section 6, Step 3
  (`multiset-counting.tex:1485-1517`): in `stvPhi2` (`φ₂`), the exact first-preference
  counts are `470901 / 12958` (`≈ 36.34`) for `b`, `678331 / 12958` (`≈ 52.35`) for `c`, and
  `7380 / 209 = 457560 / 12958` (`≈ 35.31`) for `d`. Thus `d` (not `b`) has the strictly lowest
  first-preference total (`stvStep3_erratum_d_lt_b`, `stvStep3_erratum_d_lt_c`). The source text
  eliminates `b` (`stvPhi3_hypothetical_elim_b`), which would give `d` `412909 / 6479 ≥ 63` votes
  and award `d` the third seat. Eliminating the true minimum `d` instead (`stvPhi3Repaired`) gives
  `656343 / 12958` (`≈ 50.65`) for `b` and `950449 / 12958` (`≈ 73.35 ≥ 63`) for `c`, so
  candidate `c` wins the third seat and the complete three-seat STV outcome is `[.a, .e, .c]`
  (`stvPrefTable_run`).
- In `multiset-counting.tex` (`arXiv:2606.05218v1`), Section 6, Steps 1–4
  (`multiset-counting.tex:1401-1512`), the displayed equations print two-decimal rounded display
  values after `=` while propagating exact rationals internally (`stvPhi1_eq`, `stvPhi2_eq`);
  `stvStep1_erratum_rounding_ne`, `stvStep2_erratum_transfer_ratio_ne`, and
  `stvStep2_erratum_rounding_ne` record the exact rational inequalities against the printed
  decimals.
-/

public section

namespace Papers.arxiv_2606_05218

universe u

/-! ### Non-negative rational multisets and monad structure -/

/-- The type `RatMlt X` of finite multisets over `X` with multiplicities in `ℚ≥0`. -/
@[nolint defsWithUnderscore] abbrev RatMlt (X : Type*) := X →₀ ℚ≥0

/-- The rational ket multiset `ratKet q x` assigning multiplicity `q : ℚ≥0` to `x : X`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ratKet {X : Type*}
    (q : ℚ≥0) (x : X) : RatMlt X :=
  Finsupp.single x q

/-- Definitional unfolding of `ratKet`. -/
theorem ratKet_def {X : Type*} (q : ℚ≥0) (x : X) : ratKet q x = Finsupp.single x q := rfl

/-- Pointwise multiplicity of `ratKet q x` at `y : X`. -/
@[simp] theorem ratKet_apply {X : Type*} [DecidableEq X] (q : ℚ≥0) (x y : X) :
    ratKet q x y = if x = y then q else 0 := Finsupp.single_apply

/-- A rational ket with zero multiplicity equals `0`. -/
@[simp] theorem ratKet_zero {X : Type*} (x : X) : ratKet 0 x = 0 := Finsupp.single_zero x

/-- Adding two rational kets with the same element adds their multiplicities. -/
@[simp] theorem ratKet_add_ratKet {X : Type*} (p q : ℚ≥0) (x : X) :
    ratKet p x + ratKet q x = ratKet (p + q) x := (Finsupp.single_add x p q).symm

/-- Scaling a rational ket `ratKet q x` by `p : ℚ≥0` multiplies its multiplicity by `p`. -/
theorem ratKet_smul {X : Type*} (p q : ℚ≥0) (x : X) :
    p • ratKet q x = ratKet (p * q) x := Finsupp.smul_single p x q

/-- The total size `ratSize φ` of a rational multiset `φ : RatMlt X`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ratSize {X : Type*}
    (φ : RatMlt X) : ℚ≥0 :=
  Finsupp.totalMass φ

/-- Definitional unfolding of `ratSize`. -/
theorem ratSize_def {X : Type*} (φ : RatMlt X) : ratSize φ = Finsupp.totalMass φ := rfl

/-- The empty rational multiset has total size `0`. -/
@[simp] theorem ratSize_zero {X : Type*} : ratSize (0 : RatMlt X) = 0 := Finsupp.totalMass_zero

/-- Total size of rational multisets is additive. -/
@[simp] theorem ratSize_add {X : Type*} (φ ψ : RatMlt X) :
    ratSize (φ + ψ) = ratSize φ + ratSize ψ := Finsupp.totalMass_add φ ψ

/-- The total size of a rational ket `ratKet q x` is `q`. -/
@[simp] theorem ratSize_ratKet {X : Type*} (q : ℚ≥0) (x : X) :
    ratSize (ratKet q x) = q := Finsupp.totalMass_single x q

/-- Scaling a rational multiset by `q : ℚ≥0` multiplies its total size by `q`. -/
theorem ratSize_smul {X : Type*} (q : ℚ≥0) (φ : RatMlt X) :
    ratSize (q • φ) = q * ratSize φ := Finsupp.totalMass_smul q φ

/-- Functorial action `ratMltMap f` of `RatMlt` on a function `f : X → Y`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ratMltMap {X Y : Type*}
    (f : X → Y) (φ : RatMlt X) : RatMlt Y :=
  φ.mapDomain f

/-- Definitional unfolding of `ratMltMap`. -/
theorem ratMltMap_def {X Y : Type*} (f : X → Y) (φ : RatMlt X) :
    ratMltMap f φ = φ.mapDomain f := rfl

/-- Pushing the empty rational multiset `0` forward along `f` yields `0`. -/
@[simp] theorem ratMltMap_zero {X Y : Type*} (f : X → Y) :
    ratMltMap f (0 : RatMlt X) = 0 := Finsupp.mapDomain_zero

/-- Pushing a sum of rational multisets forward along `f` distributes over addition. -/
@[simp] theorem ratMltMap_add {X Y : Type*} (f : X → Y) (φ ψ : RatMlt X) :
    ratMltMap f (φ + ψ) = ratMltMap f φ + ratMltMap f ψ := Finsupp.mapDomain_add

/-- Pushing a rational ket `ratKet q x` forward along `f` yields `ratKet q (f x)`. -/
@[simp] theorem ratMltMap_ratKet {X Y : Type*} (f : X → Y) (q : ℚ≥0) (x : X) :
    ratMltMap f (ratKet q x) = ratKet q (f x) := Finsupp.mapDomain_single

/-- Pushing a scaled rational multiset `q • φ` forward along `f` commutes with scaling. -/
theorem ratMltMap_smul {X Y : Type*} (f : X → Y) (q : ℚ≥0) (φ : RatMlt X) :
    ratMltMap f (q • φ) = q • ratMltMap f φ := Finsupp.mapDomain_smul q φ

/-- Pushing a rational multiset forward along `f : X → Y` preserves its total size `ratSize`. -/
@[simp] theorem ratSize_ratMltMap {X Y : Type*} (f : X → Y) (φ : RatMlt X) :
    ratSize (ratMltMap f φ) = ratSize φ :=
  Finsupp.totalMass_mapDomain φ f

/-- Functoriality of `ratMltMap` with respect to function composition. -/
theorem ratMltMap_comp {X Y Z : Type*} (g : Y → Z) (f : X → Y) :
    ratMltMap (g ∘ f) = ratMltMap g ∘ ratMltMap f := funext fun _ ↦ Finsupp.mapDomain_comp

/-- Pointwise composition law for `ratMltMap`. -/
@[simp] theorem ratMltMap_comp_apply {X Y Z : Type*} (g : Y → Z) (f : X → Y) (φ : RatMlt X) :
    ratMltMap g (ratMltMap f φ) = ratMltMap (g ∘ f) φ := (congrFun (ratMltMap_comp g f) φ).symm

/-- Functoriality of `ratMltMap` with respect to the identity function. -/
theorem ratMltMap_id {X : Type*} :
    ratMltMap (id : X → X) = id := funext fun _ ↦ Finsupp.mapDomain_id

/-- Pointwise identity law for `ratMltMap`. -/
@[simp] theorem ratMltMap_id_apply {X : Type*} (φ : RatMlt X) :
    ratMltMap id φ = φ := congrFun ratMltMap_id φ

/-- The monadic unit `ratUnit x = 1|x⟩` embedding `x : X` into `RatMlt X`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ratUnit {X : Type*} (x : X) : RatMlt X :=
  Finsupp.unit x

/-- Definitional unfolding of `ratUnit`. -/
theorem ratUnit_def {X : Type*} (x : X) : ratUnit x = Finsupp.unit x := rfl

/-- Expressing `ratUnit x` in rational ket notation as `ratKet 1 x`. -/
theorem ratUnit_eq_ratKet {X : Type*} (x : X) : ratUnit x = ratKet 1 x := rfl

/-- Pointwise multiplicity of `ratUnit x` at `y : X`. -/
@[simp] theorem ratUnit_apply {X : Type*} [DecidableEq X] (x y : X) :
    ratUnit x y = if x = y then 1 else 0 := Finsupp.unit_apply x y

/-- Any unit rational multiset `ratUnit x` has total size `1`. -/
@[simp] theorem ratSize_ratUnit {X : Type*} (x : X) : ratSize (ratUnit x) = 1 :=
  Finsupp.totalMass_unit x

/-- The monadic flattening homomorphism `ratFlatten : RatMlt (RatMlt X) →+ RatMlt X`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ratFlatten {X : Type*} :
    RatMlt (RatMlt X) →+ RatMlt X :=
  Finsupp.flatten

/-- Definitional unfolding of `ratFlatten`. -/
theorem ratFlatten_def {X : Type*} :
    (ratFlatten : RatMlt (RatMlt X) →+ RatMlt X) = Finsupp.flatten := rfl

/-- Flattening the empty rational multiset of rational multisets yields `0`. -/
@[simp] theorem ratFlatten_zero {X : Type*} : ratFlatten (0 : RatMlt (RatMlt X)) = 0 :=
  ratFlatten.map_zero

/-- Flattening commutes with addition of rational multisets of rational multisets. -/
@[simp] theorem ratFlatten_add {X : Type*} (Φ Ψ : RatMlt (RatMlt X)) :
    ratFlatten (Φ + Ψ) = ratFlatten Φ + ratFlatten Ψ := ratFlatten.map_add Φ Ψ

/-- Flattening a singleton rational ket `ratKet q φ` yields `q • φ`. -/
@[simp] theorem ratFlatten_ratKet {X : Type*} (q : ℚ≥0) (φ : RatMlt X) :
    ratFlatten (ratKet q φ) = q • φ := Finsupp.flatten_single φ q

/-- Left monad unit law for `RatMlt`: flattening `ratUnit φ` recovers `φ`. -/
@[simp] theorem ratFlatten_ratUnit {X : Type*} (φ : RatMlt X) : ratFlatten (ratUnit φ) = φ :=
  Finsupp.flatten_unit φ

/-- Right monad unit law for `RatMlt`: pushing `φ` along `ratUnit` and flattening gives `φ`. -/
@[simp] theorem ratFlatten_ratMltMap_ratUnit {X : Type*} (φ : RatMlt X) :
    ratFlatten (ratMltMap ratUnit φ) = φ := Finsupp.flatten_mapDomain_unit φ

/-- Monad associativity law for `RatMlt`. -/
theorem ratFlatten_ratFlatten {X : Type*} (Ψ : RatMlt (RatMlt (RatMlt X))) :
    ratFlatten (ratFlatten Ψ) = ratFlatten (ratMltMap ratFlatten Ψ) := Finsupp.flatten_flatten Ψ

/-- Naturality of `ratFlatten` with respect to `ratMltMap`. -/
theorem ratMltMap_ratFlatten {X Y : Type*} (Φ : RatMlt (RatMlt X)) (f : X → Y) :
    ratMltMap f (ratFlatten Φ) = ratFlatten (ratMltMap (ratMltMap f) Φ) :=
  Finsupp.mapDomain_flatten Φ f

/-- The non-negative rational multiset monad `RatMlt` on `Type u`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ratMltMonad :
    CategoryTheory.Monad (Type u) :=
  CategoryTheory.Monad.finsuppMonad ℚ≥0

/-- Object action of `ratMltMonad`. -/
@[simp] theorem ratMltMonad_obj (X : Type u) : ratMltMonad.obj X = RatMlt X := rfl

/-- Morphism action of `ratMltMonad`. -/
@[simp] theorem ratMltMonad_map {X Y : Type u} (f : X ⟶ Y) :
    ratMltMonad.map f = TypeCat.ofHom (ratMltMap f) := rfl

/-- Unit component of `ratMltMonad`. -/
@[simp] theorem ratMltMonad_η_app (X : Type u) :
    ratMltMonad.η.app X = TypeCat.ofHom (ratUnit : X → RatMlt X) := rfl

/-- Multiplication component of `ratMltMonad`. -/
@[simp] theorem ratMltMonad_μ_app (X : Type u) :
    ratMltMonad.μ.app X = TypeCat.ofHom (ratFlatten : RatMlt (RatMlt X) → RatMlt X) := rfl

/-- Canonical additive embedding `natToRatMlt : NatMlt X →+ RatMlt X`. -/
@[expose, nolint defsWithUnderscore] noncomputable def natToRatMlt {X : Type*} :
    NatMlt X →+ RatMlt X :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℚ≥0)

/-- Definitional unfolding of `natToRatMlt`. -/
theorem natToRatMlt_def {X : Type*} :
    (natToRatMlt : NatMlt X →+ RatMlt X) =
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℚ≥0) := rfl

/-- Pointwise evaluation of `natToRatMlt φ` at `x : X`. -/
@[simp] theorem natToRatMlt_apply {X : Type*} (φ : NatMlt X) (x : X) :
    natToRatMlt φ x = (φ x : ℚ≥0) := rfl

/-- Embedding the empty natural-number multiset `0` yields `0`. -/
@[simp] theorem natToRatMlt_zero {X : Type*} :
    natToRatMlt (0 : NatMlt X) = 0 := natToRatMlt.map_zero

/-- Embedding natural-number multisets into `RatMlt` commutes with addition. -/
@[simp] theorem natToRatMlt_add {X : Type*} (φ ψ : NatMlt X) :
    natToRatMlt (φ + ψ) = natToRatMlt φ + natToRatMlt ψ := natToRatMlt.map_add φ ψ

/-- Embedding `ket n x` into `RatMlt X` yields `ratKet n x`. -/
@[simp] theorem natToRatMlt_ket {X : Type*} (n : ℕ) (x : X) :
    natToRatMlt (ket n x) = ratKet n x := Finsupp.mapRange_single (hf := Nat.cast_zero)

/-- Embedding `φ : NatMlt X` into `RatMlt X` casts its total size `mltSize φ` to `ℚ≥0`. -/
@[simp] theorem ratSize_natToRatMlt {X : Type*} (φ : NatMlt X) :
    ratSize (natToRatMlt φ) = (mltSize φ : ℚ≥0) := Finsupp.totalMass_mapRange_natCast φ

/-- Evaluating `firstPrefs` on `ratKet q []` yields `0`. -/
@[simp] theorem firstPrefs_ratKet_nil {X : Type*} (q : ℚ≥0) :
    firstPrefs (ratKet q ([] : Lst X)) = 0 := firstPrefs_single_nil q

/-- Evaluating `firstPrefs` on `ratKet q (x :: l)` yields `ratKet q x`. -/
@[simp] theorem firstPrefs_ratKet_cons {X : Type*} (q : ℚ≥0) (x : X) (l : Lst X) :
    firstPrefs (ratKet q (x :: l)) = ratKet q x := firstPrefs_single_cons x l q

/-- Taking first preferences commutes with the canonical embedding `natToRatMlt`. -/
@[simp] theorem firstPrefs_natToRatMlt {X : Type*} (φ : NatMlt (Lst X)) :
    firstPrefs (natToRatMlt φ) = natToRatMlt (firstPrefs φ) := by
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add l n ψ _ _ ih =>
    rw [← ket_def, map_add, map_add, map_add, natToRatMlt_ket, ih]
    rcases l with _ | ⟨x, xs⟩ <;> simp

/-! ### Droop quota and Droop quota winner uniqueness -/

/-- The Droop quota `droopQuota totalVotes seats = ⌊totalVotes / (seats + 1)⌋ + 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def droopQuota
    (totalVotes : ℚ≥0) (seats : ℕ) : ℕ :=
  Nat.floor (totalVotes / (seats + 1 : ℚ≥0)) + 1

/-- Definitional unfolding of `droopQuota`. -/
theorem droopQuota_def (totalVotes : ℚ≥0) (seats : ℕ) :
    droopQuota totalVotes seats = Nat.floor (totalVotes / (seats + 1 : ℚ≥0)) + 1 := rfl

/-- Natural-number Droop quota `droopQuotaNat N S = N / (S + 1) + 1` via Euclidean division. -/
@[expose, nolint defsWithUnderscore] def droopQuotaNat (N S : ℕ) : ℕ := N / (S + 1) + 1

/-- Definitional unfolding of `droopQuotaNat`. -/
theorem droopQuotaNat_def (N S : ℕ) : droopQuotaNat N S = N / (S + 1) + 1 := rfl

/-- For natural-number vote counts `N`, `droopQuota (N : ℚ≥0) S` agrees with
`droopQuotaNat N S`. -/
theorem droopQuota_natCast (N S : ℕ) : droopQuota (N : ℚ≥0) S = droopQuotaNat N S := by
  rw [droopQuota_def, droopQuotaNat_def]
  have hcast : (N : ℚ≥0) / (S + 1 : ℚ≥0) = ((N : ℚ≥0) / ((S + 1 : ℕ) : ℚ≥0)) := by
    push_cast; rfl
  rw [hcast, NNRat.floor_natCast_div_natCast]

/-- The Droop quota is always strictly positive (`0 < droopQuota totalVotes seats`). -/
theorem droopQuota_pos (totalVotes : ℚ≥0) (seats : ℕ) :
    0 < droopQuota totalVotes seats := Nat.succ_pos _

/-- Fundamental Droop quota inequality: `totalVotes < (seats + 1) * droopQuota totalVotes seats`. -/
theorem lt_mul_droopQuota (totalVotes : ℚ≥0) (seats : ℕ) :
    totalVotes < (seats + 1 : ℚ≥0) * (droopQuota totalVotes seats : ℚ≥0) := by
  rw [droopQuota_def]
  push_cast
  have hlt : totalVotes / (seats + 1 : ℚ≥0) <
      (Nat.floor (totalVotes / (seats + 1 : ℚ≥0)) : ℚ≥0) + 1 := Nat.lt_floor_add_one _
  have hpos : (0 : ℚ≥0) < seats + 1 := by positivity
  calc
    totalVotes = (seats + 1 : ℚ≥0) * (totalVotes / (seats + 1 : ℚ≥0)) :=
      (mul_div_cancel₀ totalVotes hpos.ne').symm
    _ < (seats + 1 : ℚ≥0) * ((Nat.floor (totalVotes / (seats + 1 : ℚ≥0)) : ℚ≥0) + 1) :=
      mul_lt_mul_of_pos_left hlt hpos

private theorem finset_sum_le_ratSize {X : Type*} (φ : RatMlt X) (s : Finset X) :
    ∑ x ∈ s, φ x ≤ ratSize φ := by
  classical
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add a q ψ _ _ ih =>
    rw [← ratKet_def, ratSize_add, ratSize_ratKet]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, ratKet_apply]
    have hsingle : (∑ x ∈ s, if a = x then q else 0) ≤ q := by
      by_cases ha : a ∈ s <;> simp [ha]
    exact add_le_add hsingle ih

private theorem finset_sum_firstPrefs_le_ratSize {X : Type*}
    (φ : RatMlt (Lst X)) (s : Finset X) :
    ∑ x ∈ s, firstPrefs φ x ≤ ratSize φ := by
  classical
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add l q ψ _ _ ih =>
    rw [← ratKet_def, map_add, ratSize_add, ratSize_ratKet]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    rcases l with _ | ⟨y, ys⟩
    · simp only [firstPrefs_ratKet_nil, Finsupp.coe_zero, Pi.zero_apply,
        Finset.sum_const_zero, zero_add]
      exact le_add_of_nonneg_of_le zero_le ih
    · simp only [firstPrefs_ratKet_cons, ratKet_apply]
      have hsingle : (∑ x ∈ s, if y = x then q else 0) ≤ q := by
        by_cases hy : y ∈ s <;> simp [hy]
      exact add_le_add hsingle ih

/-- Droop quota winner uniqueness theorem: if `elected` has `seats` candidates each reaching at
least `droopQuota totalVotes seats` in `tally` with `ratSize tally ≤ totalVotes`, then every
`y ∉ elected` receives strictly fewer votes than the Droop quota and than every `x ∈ elected`. -/
theorem droopQuota_winner_uniqueness {X : Type*}
    (tally : X →₀ ℚ≥0) (totalVotes : ℚ≥0) (seats : ℕ) (elected : Finset X)
    (hcard : elected.card = seats) (hle : ratSize tally ≤ totalVotes)
    (helected : ∀ x ∈ elected, (droopQuota totalVotes seats : ℚ≥0) ≤ tally x) :
    ∀ y ∉ elected,
      tally y < (droopQuota totalVotes seats : ℚ≥0) ∧ ∀ x ∈ elected, tally y < tally x := by
  classical
  intro y hy
  set Q : ℚ≥0 := (droopQuota totalVotes seats : ℚ≥0)
  have hy_lt : tally y < Q := by
    by_contra! hy_ge
    have hall : ∀ z ∈ insert y elected, Q ≤ tally z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz_el
      · exact hy_ge
      · exact helected z hz_el
    have hsum_ge : (seats + 1 : ℚ≥0) * Q ≤ ∑ z ∈ insert y elected, tally z := by
      calc
        (seats + 1 : ℚ≥0) * Q = ((insert y elected).card : ℚ≥0) * Q := by
          rw [Finset.card_insert_of_notMem hy, hcard]; push_cast; rfl
        _ = ∑ _ ∈ insert y elected, Q := ((Finset.sum_const Q).trans (nsmul_eq_mul _ _)).symm
        _ ≤ ∑ z ∈ insert y elected, tally z := Finset.sum_le_sum hall
    have hlt := lt_mul_droopQuota totalVotes seats
    have htotal : ∑ z ∈ insert y elected, tally z ≤ totalVotes :=
      (finset_sum_le_ratSize tally (insert y elected)).trans hle
    exact absurd (hsum_ge.trans htotal) (not_le_of_gt hlt)
  exact ⟨hy_lt, fun x hx ↦ lt_of_lt_of_le hy_lt (helected x hx)⟩

/-! ### Weighted Gregory surplus transfer, elimination, and multi-round STV -/

/-- The sub-multiset `headSlice x φ` of preference lists in `φ : RatMlt (Lst X)` with first
preference `x : X`. -/
@[expose, nolint defsWithUnderscore] noncomputable def headSlice {X : Type*} [DecidableEq X]
    (x : X) (φ : RatMlt (Lst X)) : RatMlt (Lst X) :=
  φ.filter fun l ↦ headOpt l = some x

/-- Definitional unfolding of `headSlice`. -/
theorem headSlice_def {X : Type*} [DecidableEq X] (x : X) (φ : RatMlt (Lst X)) :
    headSlice x φ = φ.filter fun l ↦ headOpt l = some x := rfl

/-- Filtering the empty ballot multiset `0` by first preference yields `0`. -/
@[simp] theorem headSlice_zero {X : Type*} [DecidableEq X] (x : X) :
    headSlice x (0 : RatMlt (Lst X)) = 0 := Finsupp.filter_zero _

/-- First-preference slicing `headSlice x` distributes over ballot addition. -/
@[simp] theorem headSlice_add {X : Type*} [DecidableEq X] (x : X) (φ ψ : RatMlt (Lst X)) :
    headSlice x (φ + ψ) = headSlice x φ + headSlice x ψ := Finsupp.filter_add

/-- First-preference slicing `headSlice x` commutes with scalar multiplication. -/
theorem headSlice_smul {X : Type*} [DecidableEq X] (x : X) (q : ℚ≥0) (φ : RatMlt (Lst X)) :
    headSlice x (q • φ) = q • headSlice x φ := Finsupp.filter_smul

/-- First-preference slicing of `ratKet q []` is `0`. -/
@[simp] theorem headSlice_ratKet_nil {X : Type*} [DecidableEq X] (x : X) (q : ℚ≥0) :
    headSlice x (ratKet q ([] : Lst X)) = 0 := by
  rw [headSlice_def, ratKet_def]
  exact Finsupp.filter_single_of_neg _ (by simp [headOpt_def])

/-- First-preference slicing of `ratKet q (y :: l)` keeps `ratKet q (y :: l)` if `y = x` and
returns `0` otherwise. -/
@[simp] theorem headSlice_ratKet_cons {X : Type*} [DecidableEq X]
    (x y : X) (q : ℚ≥0) (l : Lst X) :
    headSlice x (ratKet q (y :: l)) = if y = x then ratKet q (y :: l) else 0 := by
  rw [headSlice_def, ratKet_def]
  split_ifs with hyx
  · subst hyx; exact Finsupp.filter_single_of_pos _ rfl
  · exact Finsupp.filter_single_of_neg _ (by simp [hyx])

/-- The total rational mass of `headSlice x φ` equals `firstPrefs φ x`. -/
theorem ratSize_headSlice {X : Type*} [DecidableEq X] (x : X) (φ : RatMlt (Lst X)) :
    ratSize (headSlice x φ) = firstPrefs φ x := by
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add l q ψ _ _ ih =>
    rw [← ratKet_def, headSlice_add, ratSize_add, ih, map_add, Finsupp.add_apply]
    rcases l with _ | ⟨y, ys⟩
    · simp
    · rw [headSlice_ratKet_cons, firstPrefs_ratKet_cons]
      by_cases hyx : y = x <;> simp [hyx]

/-- Weighted Gregory surplus transfer step electing candidate `x : X` at quota `Q : ℚ≥0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stvElectStep {X : Type*} [DecidableEq X]
    (Q : ℚ≥0) (x : X) (φ : RatMlt (Lst X)) : RatMlt (Lst X) :=
  ratMltMap (deleteCand x) (φ - (Q / firstPrefs φ x) • headSlice x φ)

/-- Definitional unfolding of `stvElectStep`. -/
theorem stvElectStep_def {X : Type*} [DecidableEq X] (Q : ℚ≥0) (x : X) (φ : RatMlt (Lst X)) :
    stvElectStep Q x φ = ratMltMap (deleteCand x) (φ - (Q / firstPrefs φ x) • headSlice x φ) := rfl

/-- Transfer-value form of `stvElectStep`: when `Q ≤ firstPrefs φ x` and `0 < firstPrefs φ x`,
`stvElectStep Q x φ` pushes forward the non-`x`-headed ballots plus the surplus fraction
`(firstPrefs φ x - Q) / firstPrefs φ x` of `headSlice x φ` along `deleteCand x`. -/
theorem stvElectStep_eq_transfer {X : Type*} [DecidableEq X]
    {Q : ℚ≥0} {x : X} {φ : RatMlt (Lst X)}
    (hQ : Q ≤ firstPrefs φ x) (hpos : 0 < firstPrefs φ x) :
    stvElectStep Q x φ =
      ratMltMap (deleteCand x)
        ((φ.filter fun l ↦ headOpt l ≠ some x) +
          ((firstPrefs φ x - Q) / firstPrefs φ x) • headSlice x φ) := by
  rw [stvElectStep_def, headSlice_def]
  exact congrArg (ratMltMap (deleteCand x))
    (Finsupp.sub_smul_filter_eq_add φ (fun l ↦ headOpt l = some x) hQ hpos)

/-- When `Q ≤ firstPrefs φ x` and `0 < firstPrefs φ x`, electing `x` at quota `Q` reduces
`ratSize` by `Q`. -/
theorem ratSize_stvElectStep {X : Type*} [DecidableEq X]
    {Q : ℚ≥0} {x : X} {φ : RatMlt (Lst X)}
    (hQ : Q ≤ firstPrefs φ x) (hpos : 0 < firstPrefs φ x) :
    ratSize (stvElectStep Q x φ) = ratSize φ - Q := by
  rw [stvElectStep_def, ratSize_ratMltMap, ratSize_def, ratSize_def]
  exact Finsupp.totalMass_sub_smul_filter φ (fun l ↦ headOpt l = some x)
    (ratSize_headSlice x φ) hQ hpos

/-- Delete all occurrences of a finite set of candidates `W : Finset X` from `l : Lst X`. -/
@[expose, nolint defsWithUnderscore] def deleteCands {X : Type*} [DecidableEq X]
    (W : Finset X) (l : Lst X) : Lst X :=
  l.filter fun x ↦ x ∉ W

/-- Definitional unfolding of `deleteCands`. -/
theorem deleteCands_def {X : Type*} [DecidableEq X] (W : Finset X) (l : Lst X) :
    deleteCands W l = l.filter fun x ↦ x ∉ W := rfl

/-- Deleting a finite set of candidates from `[]` yields `[]`. -/
@[simp] theorem deleteCands_nil {X : Type*} [DecidableEq X] (W : Finset X) :
    deleteCands W [] = [] := rfl

/-- Deleting `W` from `x :: l` drops `x` if `x ∈ W` and keeps `x` otherwise. -/
@[simp] theorem deleteCands_cons {X : Type*} [DecidableEq X] (W : Finset X) (x : X) (l : Lst X) :
    deleteCands W (x :: l) = if x ∈ W then deleteCands W l else x :: deleteCands W l := by
  rw [deleteCands_def, List.filter_cons, deleteCands_def]
  by_cases hx : x ∈ W <;> simp [hx]

/-- Deleting a singleton candidate set `{x}` agrees with `deleteCand x`. -/
theorem deleteCands_singleton {X : Type*} [DecidableEq X] (x : X) (l : Lst X) :
    deleteCands {x} l = deleteCand x l := by
  rw [deleteCands_def, deleteCand_def]
  refine List.filter_congr fun y _ ↦ ?_
  by_cases hyx : y = x <;> simp [hyx]

/-- Membership characterization for `deleteCands W l`: `x ∈ deleteCands W l ↔ x ∈ l ∧ x ∉ W`. -/
theorem mem_deleteCands_iff {X : Type*} [DecidableEq X] (W : Finset X) (x : X) (l : Lst X) :
    x ∈ deleteCands W l ↔ x ∈ l ∧ x ∉ W := by
  rw [deleteCands_def, List.mem_filter, decide_eq_true_eq]

/-- Simultaneous weighted Gregory surplus transfer step electing `W : Finset X` at quota `Q`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stvElectManyStep {X : Type*} [DecidableEq X]
    (Q : ℚ≥0) (W : Finset X) (φ : RatMlt (Lst X)) : RatMlt (Lst X) :=
  ratMltMap (deleteCands W) (φ - ∑ x ∈ W, (Q / firstPrefs φ x) • headSlice x φ)

/-- Definitional unfolding of `stvElectManyStep`. -/
theorem stvElectManyStep_def {X : Type*} [DecidableEq X]
    (Q : ℚ≥0) (W : Finset X) (φ : RatMlt (Lst X)) :
    stvElectManyStep Q W φ =
      ratMltMap (deleteCands W) (φ - ∑ x ∈ W, (Q / firstPrefs φ x) • headSlice x φ) := rfl

/-- Simultaneous surplus transfer for `{x}` reduces to `stvElectStep Q x φ`. -/
theorem stvElectManyStep_singleton {X : Type*} [DecidableEq X]
    (Q : ℚ≥0) (x : X) (φ : RatMlt (Lst X)) :
    stvElectManyStep Q {x} φ = stvElectStep Q x φ := by
  rw [stvElectManyStep_def, stvElectStep_def, Finset.sum_singleton]
  have hdel : deleteCands {x} = deleteCand x := funext (deleteCands_singleton x)
  rw [hdel]

/-- When `0 < Q` and every `x ∈ W` satisfies `Q ≤ firstPrefs φ x`, simultaneous surplus transfer
reduces `ratSize` by `(W.card : ℚ≥0) * Q`. -/
theorem ratSize_stvElectManyStep {X : Type*} [DecidableEq X]
    {Q : ℚ≥0} {W : Finset X} {φ : RatMlt (Lst X)}
    (hQ : ∀ x ∈ W, Q ≤ firstPrefs φ x) (hQpos : 0 < Q) :
    ratSize (stvElectManyStep Q W φ) = ratSize φ - (W.card : ℚ≥0) * Q := by
  rw [stvElectManyStep_def, ratSize_ratMltMap]
  simp only [headSlice_def]
  have hdisj : (W : Set X).PairwiseDisjoint fun x ↦ {l ∈ φ.support | headOpt l = some x} := by
    intro x _ y _ hxy
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro l hlx hly
    have hx : headOpt l = some x := (Finset.mem_filter.mp hlx).2
    have hy : headOpt l = some y := (Finset.mem_filter.mp hly).2
    exact hxy (Option.some.inj (hx.symm.trans hy))
  have hb : ∀ x ∈ W,
      Finsupp.totalMass (φ.filter fun l ↦ headOpt l = some x) = firstPrefs φ x ∧
        Q ≤ firstPrefs φ x ∧ 0 < firstPrefs φ x :=
    fun x hx ↦ ⟨ratSize_headSlice x φ, hQ x hx, lt_of_lt_of_le hQpos (hQ x hx)⟩
  rw [ratSize_def, ratSize_def,
    Finsupp.totalMass_sub_sum_smul_filter φ W (fun x l ↦ headOpt l = some x) hdisj hb]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Single Transferable Vote candidate elimination step removing `x : X` from every ballot list
in `φ : RatMlt (Lst X)` via `ratMltMap (deleteCand x)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stvElimStep {X : Type*} [DecidableEq X]
    (x : X) (φ : RatMlt (Lst X)) : RatMlt (Lst X) :=
  ratMltMap (deleteCand x) φ

/-- Definitional unfolding of `stvElimStep`. -/
theorem stvElimStep_def {X : Type*} [DecidableEq X] (x : X) (φ : RatMlt (Lst X)) :
    stvElimStep x φ = ratMltMap (deleteCand x) φ := rfl

/-- Eliminating a candidate from `0` yields `0`. -/
@[simp] theorem stvElimStep_zero {X : Type*} [DecidableEq X] (x : X) :
    stvElimStep x (0 : RatMlt (Lst X)) = 0 := ratMltMap_zero _

/-- Eliminating candidate `x` distributes over rational ballot addition. -/
@[simp] theorem stvElimStep_add {X : Type*} [DecidableEq X] (x : X) (φ ψ : RatMlt (Lst X)) :
    stvElimStep x (φ + ψ) = stvElimStep x φ + stvElimStep x ψ := ratMltMap_add _ φ ψ

/-- Eliminating candidate `x` from `ratKet q l` yields `ratKet q (deleteCand x l)`. -/
@[simp] theorem stvElimStep_ratKet {X : Type*} [DecidableEq X] (x : X) (q : ℚ≥0) (l : Lst X) :
    stvElimStep x (ratKet q l) = ratKet q (deleteCand x l) := ratMltMap_ratKet _ q l

/-- Eliminating candidate `x` commutes with scalar multiplication by `q : ℚ≥0`. -/
theorem stvElimStep_smul {X : Type*} [DecidableEq X] (x : X) (q : ℚ≥0) (φ : RatMlt (Lst X)) :
    stvElimStep x (q • φ) = q • stvElimStep x φ := ratMltMap_smul _ q φ

/-- Eliminating candidate `x` preserves total rational vote mass `ratSize`. -/
@[simp] theorem ratSize_stvElimStep {X : Type*} [DecidableEq X] (x : X) (φ : RatMlt (Lst X)) :
    ratSize (stvElimStep x φ) = ratSize φ := ratSize_ratMltMap (deleteCand x) φ

/-- Deterministic multi-round Single Transferable Vote execution returning the list of elected
candidates for `seats` remaining seats, active candidate set `active : Finset X`, and rational
ballot multiset `φ : RatMlt (Lst X)`. -/
@[nolint defsWithUnderscore] noncomputable def stvRun {X : Type*} [DecidableEq X]
    (seats : ℕ) (active : Finset X) (φ : RatMlt (Lst X)) : List X :=
  if seats = 0 then []
  else
    let Q : ℚ≥0 := (droopQuota (ratSize φ) seats : ℚ≥0)
    let winners := active.filter fun x ↦ Q ≤ firstPrefs φ x
    if hw1 : winners.card = 1 then
      let w := Classical.choose (Finset.card_eq_one.mp hw1)
      w :: stvRun (seats - 1) (active.erase w) (stvElectStep Q w φ)
    else if 0 < winners.card then
      let ws := winners.toList
      ws ++ stvRun (seats - winners.card) (active \ winners) (stvElectManyStep Q winners φ)
    else
      let minCands := active.filter fun m ↦ ∀ y ∈ active, firstPrefs φ m ≤ firstPrefs φ y
      if hm : minCands.card = 1 then
        let m := Classical.choose (Finset.card_eq_one.mp hm)
        stvRun seats (active.erase m) (stvElimStep m φ)
      else []
termination_by (seats, active.card)
decreasing_by
  · left; omega
  · left; exact Nat.sub_lt (Nat.pos_of_ne_zero ‹seats ≠ 0›) ‹_›
  · right
    have hm_mem : m ∈ minCands := by
      rw [Classical.choose_spec (Finset.card_eq_one.mp hm)]
      exact Finset.mem_singleton_self m
    exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hm_mem).1

/-- With `0` remaining seats, `stvRun` terminates immediately with `[]`. -/
@[simp] theorem stvRun_zero {X : Type*} [DecidableEq X] (active : Finset X) (φ : RatMlt (Lst X)) :
    stvRun 0 active φ = [] := by rw [stvRun]; rfl

/-- When `0 < seats` and `w ∈ active` is the unique active candidate achieving at least
`droopQuota (ratSize φ) seats` first-preference votes, `stvRun` elects `w` and continues with
`seats - 1` seats, `active.erase w`, and `stvElectStep Q w φ`. -/
theorem stvRun_elect_one {X : Type*} [DecidableEq X]
    {seats : ℕ} {active : Finset X} {φ : RatMlt (Lst X)} {w : X}
    (hseats : 0 < seats) (hw_mem : w ∈ active)
    (hw_quota : (droopQuota (ratSize φ) seats : ℚ≥0) ≤ firstPrefs φ w)
    (hw_uniq : ∀ w' ∈ active,
      (droopQuota (ratSize φ) seats : ℚ≥0) ≤ firstPrefs φ w' → w' = w) :
    stvRun seats active φ =
      w :: stvRun (seats - 1) (active.erase w)
        (stvElectStep (droopQuota (ratSize φ) seats) w φ) := by
  set Q : ℚ≥0 := (droopQuota (ratSize φ) seats : ℚ≥0)
  have hfilt : (active.filter fun x ↦ Q ≤ firstPrefs φ x) = {w} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨Finset.mem_filter.mpr ⟨hw_mem, hw_quota⟩, fun w' hw' ↦
      hw_uniq w' (Finset.mem_filter.mp hw').1 (Finset.mem_filter.mp hw').2⟩
  have hcard : (active.filter fun x ↦ Q ≤ firstPrefs φ x).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  rw [stvRun]; dsimp only
  rw [ite_eq_right hseats.ne', dite_eq_left hcard]
  have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcard)
  have hw_eq : Classical.choose (Finset.card_eq_one.mp hcard) = w :=
    Finset.singleton_injective (hspec.symm.trans hfilt)
  rw [hw_eq]

/-- When `0 < seats`, no active candidate reaches `droopQuota (ratSize φ) seats`, and `m ∈ active`
is the unique active candidate with minimum first-preference votes, `stvRun` eliminates `m` and
continues with `seats` seats, `active.erase m`, and `stvElimStep m φ`. -/
theorem stvRun_elim {X : Type*} [DecidableEq X]
    {seats : ℕ} {active : Finset X} {φ : RatMlt (Lst X)} {m : X}
    (hseats : 0 < seats)
    (hno : ¬ ∃ w ∈ active, (droopQuota (ratSize φ) seats : ℚ≥0) ≤ firstPrefs φ w)
    (hm_mem : m ∈ active) (hmin : ∀ y ∈ active, firstPrefs φ m ≤ firstPrefs φ y)
    (huniq : ∀ m' ∈ active, (∀ y ∈ active, firstPrefs φ m' ≤ firstPrefs φ y) → m' = m) :
    stvRun seats active φ = stvRun seats (active.erase m) (stvElimStep m φ) := by
  set Q : ℚ≥0 := (droopQuota (ratSize φ) seats : ℚ≥0)
  have hwin_empty : (active.filter fun x ↦ Q ≤ firstPrefs φ x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun w hw hQ ↦ hno ⟨w, hw, hQ⟩
  have hwin_card0 : (active.filter fun x ↦ Q ≤ firstPrefs φ x).card = 0 := by
    rw [hwin_empty, Finset.card_empty]
  have hwin_ne1 : (active.filter fun x ↦ Q ≤ firstPrefs φ x).card ≠ 1 := by omega
  have hwin_not_pos : ¬ 0 < (active.filter fun x ↦ Q ≤ firstPrefs φ x).card := by omega
  have hmin_filt :
      (active.filter fun m₀ ↦ ∀ y ∈ active, firstPrefs φ m₀ ≤ firstPrefs φ y) = {m} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨Finset.mem_filter.mpr ⟨hm_mem, hmin⟩, fun m' hm' ↦
      huniq m' (Finset.mem_filter.mp hm').1 (Finset.mem_filter.mp hm').2⟩
  have hmin_card :
      (active.filter fun m₀ ↦ ∀ y ∈ active, firstPrefs φ m₀ ≤ firstPrefs φ y).card = 1 := by
    rw [hmin_filt, Finset.card_singleton]
  rw [stvRun]; dsimp only
  rw [ite_eq_right hseats.ne', dite_eq_right hwin_ne1, ite_eq_right hwin_not_pos,
    dite_eq_left hmin_card]
  have hspec := Classical.choose_spec (Finset.card_eq_one.mp hmin_card)
  have hm_eq : Classical.choose (Finset.card_eq_one.mp hmin_card) = m :=
    Finset.singleton_injective (hspec.symm.trans hmin_filt)
  rw [hm_eq]

private theorem card_quota_winners_le {X : Type*}
    (seats : ℕ) (active : Finset X) (φ : RatMlt (Lst X)) :
    (active.filter fun x ↦ (droopQuota (ratSize φ) seats : ℚ≥0) ≤ firstPrefs φ x).card ≤
      seats := by
  classical
  set Q : ℚ≥0 := (droopQuota (ratSize φ) seats : ℚ≥0)
  set winners := active.filter fun x ↦ Q ≤ firstPrefs φ x
  have hmul : (winners.card : ℚ≥0) * Q < (seats + 1 : ℚ≥0) * Q := by
    calc
      (winners.card : ℚ≥0) * Q
        = ∑ _ ∈ winners, Q := ((Finset.sum_const Q).trans (nsmul_eq_mul _ _)).symm
      _ ≤ ∑ x ∈ winners, firstPrefs φ x :=
          Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
      _ ≤ ratSize φ := finset_sum_firstPrefs_le_ratSize φ winners
      _ < (seats + 1 : ℚ≥0) * Q := lt_mul_droopQuota (ratSize φ) seats
  have hcard_lt : (winners.card : ℚ≥0) < seats + 1 := lt_of_mul_lt_mul_right hmul zero_le
  have hnat : winners.card < seats + 1 := by exact_mod_cast hcard_lt
  exact Nat.lt_succ_iff.mp hnat

private theorem stvRun_spec {X : Type*} [DecidableEq X] :
    ∀ (seats n : ℕ) (active : Finset X) (φ : RatMlt (Lst X)),
      active.card = n →
      (stvRun seats active φ).length ≤ seats ∧
        (stvRun seats active φ).Nodup ∧
        ∀ x ∈ stvRun seats active φ, x ∈ active := by
  intro seats
  induction seats using Nat.strong_induction_on with
  | ind seats ih_seats =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih_card =>
      intro active φ hcard
      by_cases hseats : seats = 0
      · subst hseats; simp
      · rw [stvRun]; dsimp only; rw [ite_eq_right hseats]
        let winners :=
          active.filter fun x ↦ (droopQuota (ratSize φ) seats : ℚ≥0) ≤ firstPrefs φ x
        by_cases hw1 : winners.card = 1
        · rw [dite_eq_left hw1]
          set w := Classical.choose (Finset.card_eq_one.mp hw1)
          have hw_filt : w ∈ winners := by
            rw [Classical.choose_spec (Finset.card_eq_one.mp hw1)]
            exact Finset.mem_singleton_self w
          have hw_act : w ∈ active := (Finset.mem_filter.mp hw_filt).1
          obtain ⟨hlen, hnodup, hsub⟩ := ih_seats (seats - 1)
            (Nat.sub_lt (Nat.pos_of_ne_zero hseats) Nat.one_pos) (active.erase w).card
            (active.erase w) (stvElectStep (droopQuota (ratSize φ) seats) w φ) rfl
          refine ⟨by simp only [List.length_cons]; omega, List.nodup_cons.mpr
            ⟨fun hw_tl ↦ (Finset.mem_erase.mp (hsub w hw_tl)).1 rfl, hnodup⟩, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx_tl
          · exact hw_act
          · exact Finset.erase_subset w active (hsub x hx_tl)
        · rw [dite_eq_right hw1]
          by_cases hwpos : 0 < winners.card
          · rw [ite_eq_left hwpos]
            have hle_seats : winners.card ≤ seats := card_quota_winners_le seats active φ
            obtain ⟨hlen, hnodup, hsub⟩ := ih_seats (seats - winners.card)
              (Nat.sub_lt (Nat.pos_of_ne_zero hseats) hwpos) (active \ winners).card
              (active \ winners) (stvElectManyStep (droopQuota (ratSize φ) seats) winners φ) rfl
            have hlen_tot : (winners.toList ++ stvRun (seats - winners.card) (active \ winners)
                (stvElectManyStep (droopQuota (ratSize φ) seats) winners φ)).length ≤ seats := by
              rw [List.length_append, Finset.length_toList]; omega
            refine ⟨hlen_tot, List.nodup_append.mpr ⟨Finset.nodup_toList winners, hnodup,
              fun a ha b hb hab ↦ (Finset.mem_sdiff.mp (hsub b hb)).2
                (hab ▸ Finset.mem_toList.mp ha)⟩, fun x hx ↦ ?_⟩
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact (Finset.mem_filter.mp (Finset.mem_toList.mp hx1)).1
            · exact (Finset.mem_sdiff.mp (hsub x hx2)).1
          · rw [ite_eq_right hwpos]
            set minCands := active.filter fun m ↦ ∀ y ∈ active, firstPrefs φ m ≤ firstPrefs φ y
            by_cases hm : minCands.card = 1
            · rw [dite_eq_left hm]
              set m := Classical.choose (Finset.card_eq_one.mp hm)
              have hm_filt : m ∈ minCands := by
                rw [Classical.choose_spec (Finset.card_eq_one.mp hm)]
                exact Finset.mem_singleton_self m
              have hm_act : m ∈ active := (Finset.mem_filter.mp hm_filt).1
              have hlt_card : (active.erase m).card < n := by
                rw [← hcard]; exact Finset.card_erase_lt_of_mem hm_act
              obtain ⟨hlen, hnodup, hsub⟩ :=
                ih_card (active.erase m).card hlt_card (active.erase m) (stvElimStep m φ) rfl
              exact ⟨hlen, hnodup, fun x hx ↦ Finset.erase_subset m active (hsub x hx)⟩
            · rw [dite_eq_right hm]; simp

/-- The number of candidates elected by `stvRun seats active φ` never exceeds `seats`. -/
theorem stvRun_length_le {X : Type*} [DecidableEq X]
    (seats : ℕ) (active : Finset X) (φ : RatMlt (Lst X)) :
    (stvRun seats active φ).length ≤ seats := (stvRun_spec seats active.card active φ rfl).1

/-- The list of candidates elected by `stvRun seats active φ` contains no duplicates. -/
theorem stvRun_nodup {X : Type*} [DecidableEq X]
    (seats : ℕ) (active : Finset X) (φ : RatMlt (Lst X)) :
    (stvRun seats active φ).Nodup := (stvRun_spec seats active.card active φ rfl).2.1

/-- Every candidate elected by `stvRun seats active φ` belongs to `active`. -/
theorem stvRun_subset {X : Type*} [DecidableEq X]
    (seats : ℕ) (active : Finset X) (φ : RatMlt (Lst X)) :
    ∀ x ∈ stvRun seats active φ, x ∈ active := (stvRun_spec seats active.card active φ rfl).2.2

/-! ### Preference-table identity and permutation invariance -/

/-- The 100-voter four-candidate preference table used in the De Borda count example agrees
definitionally with the preference table used in the instant-runoff election example. -/
theorem bordaPrefTable_eq_irvPrefTable : bordaPrefTable = irvPrefTable := rfl

/-- List accumulation `acc` is invariant under arbitrary list permutations `List.Perm l₁ l₂`. -/
theorem acc_perm_invariant {X : Type*} {l₁ l₂ : Lst X} (h : List.Perm l₁ l₂) :
    acc l₁ = acc l₂ := h.toFinsuppCount_eq

/-- De Borda vote counting is invariant under arbitrary permutations of the voter ballot list. -/
theorem bordaCount_perm_invariant {X : Type*} (weights : List ℕ)
    {ballots₁ ballots₂ : List (Lst X)} (h : List.Perm ballots₁ ballots₂) :
    bordaCount weights (acc ballots₁) = bordaCount weights (acc ballots₂) := by
  rw [acc_perm_invariant h]

/-- Instant-runoff vote counting is invariant under arbitrary permutations of the voter ballot
list. -/
theorem irvRun_perm_invariant {X : Type*} [DecidableEq X] (active : Finset X)
    {ballots₁ ballots₂ : List (Lst X)} (h : List.Perm ballots₁ ballots₂) :
    irvRun active (acc ballots₁) = irvRun active (acc ballots₂) := by rw [acc_perm_invariant h]

/-- Single Transferable Vote execution is invariant under arbitrary permutations of the voter
ballot list. -/
theorem stvRun_perm_invariant {X : Type*} [DecidableEq X] (seats : ℕ) (active : Finset X)
    {ballots₁ ballots₂ : List (Lst X)} (h : List.Perm ballots₁ ballots₂) :
    stvRun seats active (natToRatMlt (acc ballots₁)) =
      stvRun seats active (natToRatMlt (acc ballots₂)) := by rw [acc_perm_invariant h]

/-! ### Worked 250-voter five-candidate STV example and Round 3 discrepancy repair -/

/-- Five election candidates `a`, `b`, `c`, `d`, and `e`. -/
inductive Cand5
  /-- Candidate `a`. -/
  | a
  /-- Candidate `b`. -/
  | b
  /-- Candidate `c`. -/
  | c
  /-- Candidate `d`. -/
  | d
  /-- Candidate `e`. -/
  | e
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqCand5

/-- `Fintype` instance for `Cand5`. -/
@[nolint defsWithUnderscore] instance : Fintype Cand5 :=
  ⟨{.a, .b, .c, .d, .e}, fun x ↦ by cases x <;> simp⟩

/-- The 250-voter five-candidate preference multiset `stvPrefTable : NatMlt (Lst Cand5)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stvPrefTable : NatMlt (Lst Cand5) :=
  ket 20 [.a, .b, .c, .e, .d] + ket 23 [.a, .b, .d, .e, .c] + ket 27 [.a, .c, .e, .d, .b] +
    ket 23 [.a, .e, .b, .c, .d] + ket 7 [.b, .a, .d, .e, .c] + ket 14 [.b, .e, .a, .d, .c] +
    ket 13 [.c, .a, .d, .e, .b] + ket 17 [.c, .d, .b, .a, .e] + ket 12 [.c, .e, .a, .d, .b] +
    ket 13 [.d, .b, .c, .e, .a] + ket 7 [.d, .c, .b, .e, .a] + ket 14 [.d, .e, .a, .c, .b] +
    ket 9 [.e, .a, .c, .b, .d] + ket 15 [.e, .b, .c, .d, .a] + ket 16 [.e, .c, .b, .a, .d] +
    ket 20 [.e, .d, .b, .a, .c]

/-- Definitional unfolding of `stvPrefTable`. -/
theorem stvPrefTable_def :
    stvPrefTable =
      ket 20 [Cand5.a, .b, .c, .e, .d] + ket 23 [.a, .b, .d, .e, .c] +
        ket 27 [.a, .c, .e, .d, .b] + ket 23 [.a, .e, .b, .c, .d] +
        ket 7 [.b, .a, .d, .e, .c] + ket 14 [.b, .e, .a, .d, .c] +
        ket 13 [.c, .a, .d, .e, .b] + ket 17 [.c, .d, .b, .a, .e] +
        ket 12 [.c, .e, .a, .d, .b] + ket 13 [.d, .b, .c, .e, .a] +
        ket 7 [.d, .c, .b, .e, .a] + ket 14 [.d, .e, .a, .c, .b] +
        ket 9 [.e, .a, .c, .b, .d] + ket 15 [.e, .b, .c, .d, .a] +
        ket 16 [.e, .c, .b, .a, .d] + ket 20 [.e, .d, .b, .a, .c] := rfl

/-- Initial rational ballot multiset `stvPhi0 := natToRatMlt stvPrefTable`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stvPhi0 : RatMlt (Lst Cand5) :=
  natToRatMlt stvPrefTable

/-- Definitional unfolding of `stvPhi0`. -/
theorem stvPhi0_def : stvPhi0 = natToRatMlt stvPrefTable := rfl

/-- Rational ket expansion of `stvPhi0`. -/
theorem stvPhi0_eq :
    stvPhi0 =
      ratKet 20 [Cand5.a, .b, .c, .e, .d] + ratKet 23 [.a, .b, .d, .e, .c] +
        ratKet 27 [.a, .c, .e, .d, .b] + ratKet 23 [.a, .e, .b, .c, .d] +
        ratKet 7 [.b, .a, .d, .e, .c] + ratKet 14 [.b, .e, .a, .d, .c] +
        ratKet 13 [.c, .a, .d, .e, .b] + ratKet 17 [.c, .d, .b, .a, .e] +
        ratKet 12 [.c, .e, .a, .d, .b] + ratKet 13 [.d, .b, .c, .e, .a] +
        ratKet 7 [.d, .c, .b, .e, .a] + ratKet 14 [.d, .e, .a, .c, .b] +
        ratKet 9 [.e, .a, .c, .b, .d] + ratKet 15 [.e, .b, .c, .d, .a] +
        ratKet 16 [.e, .c, .b, .a, .d] + ratKet 20 [.e, .d, .b, .a, .c] := by
  rw [stvPhi0_def, stvPrefTable_def]; simp only [natToRatMlt_add, natToRatMlt_ket]; norm_num

/-- Total initial vote mass `ratSize stvPhi0` is `250`. -/
@[simp] theorem stvPhi0_size : ratSize stvPhi0 = 250 := by
  rw [stvPhi0_def, ratSize_natToRatMlt, stvPrefTable_def]; simp

private theorem droopQuota_eq_of_nat {q : ℚ≥0} {N S : ℕ} (hq : q = N) :
    droopQuota q S = droopQuotaNat N S := by rw [hq, droopQuota_natCast]

/-- Round 1 Droop quota for `250` votes and `3` seats is `63`. -/
theorem stvRound1_quota : droopQuota (ratSize stvPhi0) 3 = 63 := by
  rw [droopQuota_eq_of_nat stvPhi0_size]; norm_num [droopQuotaNat_def]

/-- Round 1 first-preference tally of `stvPhi0`:
`93|a⟩ + 21|b⟩ + 42|c⟩ + 34|d⟩ + 60|e⟩`. -/
theorem stvRound1_heads :
    firstPrefs stvPhi0 =
      ratKet 93 .a + ratKet 21 .b + ratKet 42 .c + ratKet 34 .d + ratKet 60 .e := by
  rw [stvPhi0_eq]; simp only [map_add, firstPrefs_ratKet_cons]
  ext x; cases x <;> simp <;> norm_num

/-- Pointwise Round 1 first-preference counts for each candidate `x : Cand5`. -/
@[simp] theorem stvRound1_heads_apply (x : Cand5) :
    firstPrefs stvPhi0 x =
      match x with | .a => 93 | .b => 21 | .c => 42 | .d => 34 | .e => 60 := by
  rw [stvRound1_heads]; cases x <;> simp

private theorem filter_ratKet_cons {X : Type*} (p : Lst X → Prop) [DecidablePred p]
    (q : ℚ≥0) (x : X) (l : Lst X) :
    (ratKet q (x :: l)).filter p = if p (x :: l) then ratKet q (x :: l) else 0 := by
  rw [ratKet_def]
  split_ifs with hp
  · exact Finsupp.filter_single_of_pos _ hp
  · exact Finsupp.filter_single_of_neg _ hp

/-- Round 2 rational ballot multiset `stvPhi1 := stvElectStep 63 .a stvPhi0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stvPhi1 : RatMlt (Lst Cand5) :=
  stvElectStep 63 .a stvPhi0

/-- Definitional unfolding of `stvPhi1`. -/
theorem stvPhi1_def : stvPhi1 = stvElectStep 63 .a stvPhi0 := rfl

/-- Exact 12-term rational ket expansion of `stvPhi1`. -/
theorem stvPhi1_eq :
    stvPhi1 =
      ratKet (200 / 31) [Cand5.b, .c, .e, .d] + ratKet (447 / 31) [.b, .d, .e, .c] +
        ratKet 14 [.b, .e, .d, .c] + ratKet 17 [.c, .d, .b, .e] +
        ratKet 13 [.c, .d, .e, .b] + ratKet (642 / 31) [.c, .e, .d, .b] +
        ratKet 13 [.d, .b, .c, .e] + ratKet 7 [.d, .c, .b, .e] +
        ratKet 14 [.d, .e, .c, .b] + ratKet (695 / 31) [.e, .b, .c, .d] +
        ratKet 25 [.e, .c, .b, .d] + ratKet 20 [.e, .d, .b, .c] := by
  have hhead : firstPrefs stvPhi0 .a = 93 := by simp
  have hsub : (93 - 63 : ℚ≥0) = 30 := tsub_eq_of_eq_add (by norm_num)
  have hratio : ((firstPrefs stvPhi0 .a - 63) / firstPrefs stvPhi0 .a : ℚ≥0) = 10 / 31 := by
    rw [hhead, hsub]; norm_num
  rw [stvPhi1_def,
    stvElectStep_eq_transfer (le_of_lt (by rw [hhead]; norm_num)) (by rw [hhead]; norm_num),
    hratio, stvPhi0_eq]
  simp only [Finsupp.filter_add, filter_ratKet_cons, headOpt_cons, headSlice_add,
    headSlice_ratKet_cons, Option.some.injEq, ne_eq, reduceCtorEq, eq_self, not_false_eq_true,
    not_true_eq_false, ite_true, ite_false, add_zero, zero_add, smul_add, ratMltMap_add,
    ratMltMap_ratKet, deleteCand_cons, deleteCand_nil, ratKet_smul]
  calc
    ratKet 7 [Cand5.b, .d, .e, .c] + ratKet 14 [.b, .e, .d, .c] + ratKet 13 [.c, .d, .e, .b] +
        ratKet 17 [.c, .d, .b, .e] + ratKet 12 [.c, .e, .d, .b] + ratKet 13 [.d, .b, .c, .e] +
        ratKet 7 [.d, .c, .b, .e] + ratKet 14 [.d, .e, .c, .b] + ratKet 9 [.e, .c, .b, .d] +
        ratKet 15 [.e, .b, .c, .d] + ratKet 16 [.e, .c, .b, .d] + ratKet 20 [.e, .d, .b, .c] +
        (ratKet (10 / 31 * 20) [.b, .c, .e, .d] + ratKet (10 / 31 * 23) [.b, .d, .e, .c] +
          ratKet (10 / 31 * 27) [.c, .e, .d, .b] + ratKet (10 / 31 * 23) [.e, .b, .c, .d])
      = ratKet (10 / 31 * 20) [Cand5.b, .c, .e, .d] + (ratKet 7 [.b, .d, .e, .c] +
          ratKet (10 / 31 * 23) [.b, .d, .e, .c]) + ratKet 14 [.b, .e, .d, .c] +
          ratKet 17 [.c, .d, .b, .e] + ratKet 13 [.c, .d, .e, .b] + (ratKet 12 [.c, .e, .d, .b] +
          ratKet (10 / 31 * 27) [.c, .e, .d, .b]) + ratKet 13 [.d, .b, .c, .e] +
          ratKet 7 [.d, .c, .b, .e] + ratKet 14 [.d, .e, .c, .b] + (ratKet 15 [.e, .b, .c, .d] +
          ratKet (10 / 31 * 23) [.e, .b, .c, .d]) + (ratKet 9 [.e, .c, .b, .d] +
          ratKet 16 [.e, .c, .b, .d]) + ratKet 20 [.e, .d, .b, .c] := by ac_rfl
    _ = ratKet (200 / 31) [Cand5.b, .c, .e, .d] + ratKet (447 / 31) [.b, .d, .e, .c] +
          ratKet 14 [.b, .e, .d, .c] + ratKet 17 [.c, .d, .b, .e] + ratKet 13 [.c, .d, .e, .b] +
          ratKet (642 / 31) [.c, .e, .d, .b] + ratKet 13 [.d, .b, .c, .e] +
          ratKet 7 [.d, .c, .b, .e] + ratKet 14 [.d, .e, .c, .b] +
          ratKet (695 / 31) [.e, .b, .c, .d] + ratKet 25 [.e, .c, .b, .d] +
          ratKet 20 [.e, .d, .b, .c] := by simp only [ratKet_add_ratKet]; norm_num

/-- Total remaining vote mass `ratSize stvPhi1` after Round 1 is `187`. -/
@[simp] theorem stvPhi1_size : ratSize stvPhi1 = 187 := by
  have hhead : firstPrefs stvPhi0 .a = 93 := by simp
  rw [stvPhi1_def,
    ratSize_stvElectStep (le_of_lt (by rw [hhead]; norm_num)) (by rw [hhead]; norm_num),
    stvPhi0_size]
  exact tsub_eq_of_eq_add (by norm_num)

/-- Round 2 first-preference tally of `stvPhi1`:
`(1081 / 31)|b⟩ + (1572 / 31)|c⟩ + 34|d⟩ + (2090 / 31)|e⟩`. -/
theorem stvRound2_heads :
    firstPrefs stvPhi1 =
      ratKet (1081 / 31) .b + ratKet (1572 / 31) .c + ratKet 34 .d + ratKet (2090 / 31) .e := by
  rw [stvPhi1_eq]; simp only [map_add, firstPrefs_ratKet_cons]
  ext x; cases x <;> simp <;> norm_num

/-- Pointwise Round 2 first-preference counts for each candidate `x : Cand5`. -/
@[simp] theorem stvRound2_heads_apply (x : Cand5) :
    firstPrefs stvPhi1 x =
      match x with
      | .a => 0 | .b => 1081 / 31 | .c => 1572 / 31 | .d => 34 | .e => 2090 / 31 := by
  rw [stvRound2_heads]; cases x <;> simp

/-- Round 2 Droop quota for `187` votes and `2` remaining seats is `63`. -/
theorem stvRound2_quota : droopQuota (ratSize stvPhi1) 2 = 63 := by
  rw [droopQuota_eq_of_nat stvPhi1_size]; norm_num [droopQuotaNat_def]

/-- Round 3 rational ballot multiset `stvPhi2 := stvElectStep 63 .e stvPhi1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stvPhi2 : RatMlt (Lst Cand5) :=
  stvElectStep 63 .e stvPhi1

/-- Definitional unfolding of `stvPhi2`. -/
theorem stvPhi2_def : stvPhi2 = stvElectStep 63 .e stvPhi1 := rfl

/-- Exact 6-term rational ket expansion of `stvPhi2`. -/
theorem stvPhi2_eq :
    stvPhi2 =
      ratKet (102643 / 12958) [Cand5.b, .c, .d] + ratKet (881 / 31) [.b, .d, .c] +
        ratKet (685 / 418) [.c, .b, .d] + ratKet (1572 / 31) [.c, .d, .b] +
        ratKet (2991 / 209) [.d, .b, .c] + ratKet 21 [.d, .c, .b] := by
  have hhead : firstPrefs stvPhi1 .e = 2090 / 31 := by simp
  have hsub : (2090 / 31 - 63 : ℚ≥0) = 137 / 31 := tsub_eq_of_eq_add (by norm_num)
  have hratio : ((firstPrefs stvPhi1 .e - 63) / firstPrefs stvPhi1 .e : ℚ≥0) = 137 / 2090 := by
    rw [hhead, hsub]; norm_num
  rw [stvPhi2_def,
    stvElectStep_eq_transfer (le_of_lt (by rw [hhead]; norm_num)) (by rw [hhead]; norm_num),
    hratio, stvPhi1_eq]
  simp only [Finsupp.filter_add, filter_ratKet_cons, headOpt_cons, headSlice_add,
    headSlice_ratKet_cons, Option.some.injEq, ne_eq, reduceCtorEq, eq_self, not_false_eq_true,
    not_true_eq_false, ite_true, ite_false, add_zero, zero_add, smul_add, ratMltMap_add,
    ratMltMap_ratKet, deleteCand_cons, deleteCand_nil, ratKet_smul]
  calc
    ratKet (200 / 31) [Cand5.b, .c, .d] + ratKet (447 / 31) [.b, .d, .c] +
        ratKet 14 [.b, .d, .c] + ratKet 17 [.c, .d, .b] + ratKet 13 [.c, .d, .b] +
        ratKet (642 / 31) [.c, .d, .b] + ratKet 13 [.d, .b, .c] + ratKet 7 [.d, .c, .b] +
        ratKet 14 [.d, .c, .b] + (ratKet (137 / 2090 * (695 / 31)) [.b, .c, .d] +
          ratKet (137 / 2090 * 25) [.c, .b, .d] + ratKet (137 / 2090 * 20) [.d, .b, .c])
      = (ratKet (200 / 31) [Cand5.b, .c, .d] + ratKet (137 / 2090 * (695 / 31)) [.b, .c, .d]) +
          (ratKet (447 / 31) [.b, .d, .c] + ratKet 14 [.b, .d, .c]) +
          ratKet (137 / 2090 * 25) [.c, .b, .d] + (ratKet 17 [.c, .d, .b] +
          ratKet 13 [.c, .d, .b] + ratKet (642 / 31) [.c, .d, .b]) + (ratKet 13 [.d, .b, .c] +
          ratKet (137 / 2090 * 20) [.d, .b, .c]) + (ratKet 7 [.d, .c, .b] +
          ratKet 14 [.d, .c, .b]) := by ac_rfl
    _ = ratKet (102643 / 12958) [Cand5.b, .c, .d] + ratKet (881 / 31) [.b, .d, .c] +
          ratKet (685 / 418) [.c, .b, .d] + ratKet (1572 / 31) [.c, .d, .b] +
          ratKet (2991 / 209) [.d, .b, .c] + ratKet 21 [.d, .c, .b] := by
        simp only [ratKet_add_ratKet]; norm_num

/-- Total remaining vote mass `ratSize stvPhi2` after Round 2 is `124`. -/
@[simp] theorem stvPhi2_size : ratSize stvPhi2 = 124 := by
  have hhead : firstPrefs stvPhi1 .e = 2090 / 31 := by simp
  rw [stvPhi2_def,
    ratSize_stvElectStep (le_of_lt (by rw [hhead]; norm_num)) (by rw [hhead]; norm_num),
    stvPhi1_size]
  exact tsub_eq_of_eq_add (by norm_num)

/-- Round 3 first-preference tally of `stvPhi2`:
`(470901 / 12958)|b⟩ + (678331 / 12958)|c⟩ + (7380 / 209)|d⟩`. -/
theorem stvRound3_heads :
    firstPrefs stvPhi2 =
      ratKet (470901 / 12958) .b + ratKet (678331 / 12958) .c + ratKet (7380 / 209) .d := by
  rw [stvPhi2_eq]; simp only [map_add, firstPrefs_ratKet_cons]
  ext x; cases x <;> simp <;> norm_num

/-- Pointwise Round 3 first-preference counts for each candidate `x : Cand5`. -/
@[simp] theorem stvRound3_heads_apply (x : Cand5) :
    firstPrefs stvPhi2 x =
      match x with
      | .a => 0 | .b => 470901 / 12958 | .c => 678331 / 12958 | .d => 7380 / 209 | .e => 0 := by
  rw [stvRound3_heads]; cases x <;> simp

/-- Round 3 Droop quota for `124` votes and `1` remaining seat is `63`. -/
theorem stvRound3_quota :
    droopQuota (ratSize stvPhi2) 1 = 63 := by
  rw [droopQuota_eq_of_nat stvPhi2_size]; norm_num [droopQuotaNat_def]

/-- No candidate reaches the quota of `63` in Round 3 (`stvPhi2`). -/
theorem stvRound3_no_quota :
    ∀ x : Cand5, firstPrefs stvPhi2 x < 63 := by intro x; cases x <;> simp <;> norm_num

/-- Round 3 elimination check part 1: candidate `d` (`7380 / 209 = 457560 / 12958`) has strictly
fewer first-preference votes than candidate `b` (`470901 / 12958`). -/
theorem stvStep3_erratum_d_lt_b :
    firstPrefs stvPhi2 .d < firstPrefs stvPhi2 .b := by simp; norm_num

/-- Round 3 elimination check part 2: candidate `d` (`7380 / 209 = 457560 / 12958`) has strictly
fewer first-preference votes than candidate `c` (`678331 / 12958`). -/
theorem stvStep3_erratum_d_lt_c :
    firstPrefs stvPhi2 .d < firstPrefs stvPhi2 .c := by simp; norm_num

/-- Hypothetical Round 4 ballot multiset obtained by eliminating `b` instead of `d`
from `stvPhi2`: `(390487 / 6479)|c, d⟩ + (412909 / 6479)|d, c⟩`. -/
theorem stvPhi3_hypothetical_elim_b :
    stvElimStep .b stvPhi2 =
      ratKet (390487 / 6479) [.c, .d] + ratKet (412909 / 6479) [.d, .c] := by
  rw [stvPhi2_eq]
  simp only [stvElimStep_add, stvElimStep_ratKet, deleteCand_cons, deleteCand_nil,
    reduceCtorEq, eq_self, ite_true, ite_false]
  calc
    ratKet (102643 / 12958) [Cand5.c, .d] + ratKet (881 / 31) [.d, .c] +
        ratKet (685 / 418) [.c, .d] + ratKet (1572 / 31) [.c, .d] +
        ratKet (2991 / 209) [.d, .c] + ratKet 21 [.d, .c]
      = (ratKet (102643 / 12958) [Cand5.c, .d] + ratKet (685 / 418) [.c, .d] +
          ratKet (1572 / 31) [.c, .d]) + (ratKet (881 / 31) [.d, .c] +
          ratKet (2991 / 209) [.d, .c] + ratKet 21 [.d, .c]) := by ac_rfl
    _ = ratKet (390487 / 6479) [.c, .d] + ratKet (412909 / 6479) [.d, .c] := by
        simp only [ratKet_add_ratKet]; norm_num

/-- Repaired Round 4 rational ballot multiset `stvPhi3Repaired := stvElimStep .d stvPhi2`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stvPhi3Repaired : RatMlt (Lst Cand5) :=
  stvElimStep .d stvPhi2

/-- Definitional unfolding of `stvPhi3Repaired`. -/
theorem stvPhi3Repaired_def : stvPhi3Repaired = stvElimStep .d stvPhi2 := rfl

/-- Exact rational ket expansion of `stvPhi3Repaired`:
`(656343 / 12958)|b, c⟩ + (950449 / 12958)|c, b⟩`. -/
theorem stvPhi3Repaired_eq :
    stvPhi3Repaired =
      ratKet (656343 / 12958) [.b, .c] + ratKet (950449 / 12958) [.c, .b] := by
  rw [stvPhi3Repaired_def, stvPhi2_eq]
  simp only [stvElimStep_add, stvElimStep_ratKet, deleteCand_cons, deleteCand_nil,
    reduceCtorEq, eq_self, ite_true, ite_false]
  calc
    ratKet (102643 / 12958) [Cand5.b, .c] + ratKet (881 / 31) [.b, .c] +
        ratKet (685 / 418) [.c, .b] + ratKet (1572 / 31) [.c, .b] +
        ratKet (2991 / 209) [.b, .c] + ratKet 21 [.c, .b]
      = (ratKet (102643 / 12958) [Cand5.b, .c] + ratKet (881 / 31) [.b, .c] +
          ratKet (2991 / 209) [.b, .c]) + (ratKet (685 / 418) [.c, .b] +
          ratKet (1572 / 31) [.c, .b] + ratKet 21 [.c, .b]) := by ac_rfl
    _ = ratKet (656343 / 12958) [.b, .c] + ratKet (950449 / 12958) [.c, .b] := by
        simp only [ratKet_add_ratKet]; norm_num

/-- Total vote mass `ratSize stvPhi3Repaired` in Round 4 remains `124`. -/
@[simp] theorem stvPhi3Repaired_size :
    ratSize stvPhi3Repaired = 124 := by rw [stvPhi3Repaired_def, ratSize_stvElimStep, stvPhi2_size]

/-- Repaired Round 4 first-preference tally of `stvPhi3Repaired`:
`(656343 / 12958)|b⟩ + (950449 / 12958)|c⟩`. -/
theorem stvRound4_repaired_heads :
    firstPrefs stvPhi3Repaired =
      ratKet (656343 / 12958) .b + ratKet (950449 / 12958) .c := by
  rw [stvPhi3Repaired_eq]; simp only [map_add, firstPrefs_ratKet_cons]

/-- Pointwise repaired Round 4 first-preference counts for each candidate `x : Cand5`. -/
@[simp] theorem stvRound4_repaired_heads_apply (x : Cand5) :
    firstPrefs stvPhi3Repaired x =
      match x with
      | .a => 0 | .b => 656343 / 12958 | .c => 950449 / 12958 | .d => 0 | .e => 0 := by
  rw [stvRound4_repaired_heads]; cases x <;> simp

/-- In `stvPhi3Repaired`, candidate `c` reaches the Droop quota of `63` (`950449 / 12958 ≥ 63`). -/
theorem stvRound4_repaired_winner : (63 : ℚ≥0) ≤ firstPrefs stvPhi3Repaired .c := by
  simp only [stvRound4_repaired_heads_apply]; exact le_of_lt (by norm_num)

/-- Complete multi-round STV execution on `stvPhi0` for `3` seats across all five candidates
elects `[.a, .e, .c]`. -/
theorem stvPrefTable_run :
    stvRun 3 Finset.univ stvPhi0 = [.a, .e, .c] := by
  have hq1 : (droopQuota (ratSize stvPhi0) 3 : ℚ≥0) = 63 := by rw [stvRound1_quota]; norm_num
  have hstep1 : stvRun 3 (Finset.univ : Finset Cand5) stvPhi0 =
      .a :: stvRun 2 ((Finset.univ : Finset Cand5).erase .a) stvPhi1 := by
    rw [stvPhi1_def, ← hq1]
    refine stvRun_elect_one (by decide) (Finset.mem_univ Cand5.a)
      (by rw [hq1]; simp only [stvRound1_heads_apply]; exact le_of_lt (by norm_num)) ?_
    intro w' _ hw'; rw [hq1] at hw'
    cases w' <;> simp only [stvRound1_heads_apply] at hw' <;>
      (first | rfl | exact absurd hw' (not_le_of_gt (by norm_num)))
  have hq2 : (droopQuota (ratSize stvPhi1) 2 : ℚ≥0) = 63 := by rw [stvRound2_quota]; norm_num
  have hstep2 : stvRun 2 ((Finset.univ : Finset Cand5).erase .a) stvPhi1 =
      .e :: stvRun 1 (((Finset.univ : Finset Cand5).erase .a).erase .e) stvPhi2 := by
    rw [stvPhi2_def, ← hq2]
    refine stvRun_elect_one (by decide) (by simp)
      (by rw [hq2]; simp only [stvRound2_heads_apply]; exact le_of_lt (by norm_num)) ?_
    intro w' hw' hle
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw'; rw [hq2] at hle
    cases w' <;> simp only [stvRound2_heads_apply] at hle <;>
      (first | rfl | exact absurd rfl hw' | exact absurd hle (not_le_of_gt (by norm_num)))
  have hq3 : (droopQuota (ratSize stvPhi2) 1 : ℚ≥0) = 63 := by rw [stvRound3_quota]; norm_num
  have hstep3 : stvRun 1 (((Finset.univ : Finset Cand5).erase .a).erase .e) stvPhi2 =
      stvRun 1 ((((Finset.univ : Finset Cand5).erase .a).erase .e).erase .d) stvPhi3Repaired := by
    rw [stvPhi3Repaired_def]
    refine stvRun_elim (by decide) ?_ (by simp) ?_ ?_
    · rintro ⟨w, _, hw⟩; rw [hq3] at hw; exact absurd hw (not_le_of_gt (stvRound3_no_quota w))
    · intro y hy; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
      cases y <;> (first | exact absurd rfl hy.1 | exact absurd rfl hy.2 |
        exact le_of_lt stvStep3_erratum_d_lt_b | exact le_of_lt stvStep3_erratum_d_lt_c |
        exact le_rfl)
    · intro m' hm' hmin; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm'
      cases m' <;> (first | exact absurd rfl hm'.1 | exact absurd rfl hm'.2 |
        exact absurd (hmin .d (by simp)) (not_le_of_gt stvStep3_erratum_d_lt_b) |
        exact absurd (hmin .d (by simp)) (not_le_of_gt stvStep3_erratum_d_lt_c) | rfl)
  have hq4 : (droopQuota (ratSize stvPhi3Repaired) 1 : ℚ≥0) = 63 := by
    rw [droopQuota_eq_of_nat stvPhi3Repaired_size]; norm_num [droopQuotaNat_def]
  have hstep4 : stvRun 1 ((((Finset.univ : Finset Cand5).erase .a).erase .e).erase .d)
      stvPhi3Repaired = [.c] := by
    have hrun4 := stvRun_elect_one (seats := 1)
      (active := (((Finset.univ : Finset Cand5).erase .a).erase .e).erase .d)
      (φ := stvPhi3Repaired) (w := .c) (by decide) (by simp)
      (by rw [hq4]; exact stvRound4_repaired_winner) ?_
    · rw [hrun4, stvRun_zero]
    · intro w' hw' hle
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw'; rw [hq4] at hle
      cases w' <;> simp only [stvRound4_repaired_heads_apply] at hle <;>
        (first | rfl | exact absurd rfl hw'.1 | exact absurd rfl hw'.2.1 |
          exact absurd rfl hw'.2.2 | exact absurd hle (not_le_of_gt (by norm_num)))
  rw [hstep1, hstep2, hstep3, hstep4]

/-- Display-rounding verification showing that the exact rational multiplicity `200 / 31` of
`[b, c, e, d]` in `stvPhi1` differs from the two-decimal rounded display value `6.45`
(`645 / 100`) printed in Section 6, Step 1 (`multiset-counting.tex:1401`). -/
theorem stvStep1_erratum_rounding_ne :
    stvPhi1 [Cand5.b, .c, .e, .d] ≠ (645 / 100 : ℚ≥0) := by
  simp only [stvPhi1_eq]
  norm_num

/-- Display-rounding verification showing that the exact rational Step 2 quota-to-tally ratio
`63 / (2090 / 31)` differs from the rounded display expression `63 / 67.42` (`63 / (6742 / 100)`)
printed in Section 6, Step 2 (`multiset-counting.tex:1461`). -/
theorem stvStep2_erratum_transfer_ratio_ne :
    ((63 : ℚ≥0) / (2090 / 31)) ≠ (63 / (6742 / 100) : ℚ≥0) := by
  norm_num

/-- Display-rounding verification showing that the exact rational multiplicity `102643 / 12958` of
`[b, c, d]` in `stvPhi2` differs from the two-decimal rounded display value `7.92` (`792 / 100`)
printed in Section 6, Step 2 (`multiset-counting.tex:1466`). -/
theorem stvStep2_erratum_rounding_ne :
    stvPhi2 [Cand5.b, .c, .d] ≠ (792 / 100 : ℚ≥0) := by
  simp only [stvPhi2_eq]
  norm_num

end Papers.arxiv_2606_05218
