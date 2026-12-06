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

public import Papers.arxiv_2606_05218.MultisetBasics

/-!
# Functoriality of Multisets and Instant-Runoff Voting (Section 4)

This module formalizes Section 4 of Bart Jacobs, Michael Johnson, and Richard Buckland,
"Counting Votes with Multisets" (`arXiv:2606.05218v1`), under standard Lean axioms. It develops
functoriality for lists (`lstMap`) and natural-number multisets (`natMltMap`), the urn-repainting
example, functoriality and naturality laws for list accumulation (`acc`), head selection (`headNE`,
`headOpt`, `firstPrefs`) and candidate deletion (`deleteCand`), general instant-runoff voting
(`hasAbsoluteMajority`, `irvElimStep`, `irvRun`) with termination and winner/size-preservation
theorems, and the full three-round four-candidate worked example.

## Main declarations

- `Papers.arxiv_2606_05218.lstMap`, `Papers.arxiv_2606_05218.natMltMap`: functorial action of
  lists and natural-number multisets on functions, together with algebraic, composition, identity,
  size-preservation, and accumulation-naturality laws (`lstMap_comp`, `lstMap_id`,
  `natMltMap_comp`, `natMltMap_id`, `lstMap_length`, `mltSize_natMltMap`, `acc_lstMap`,
  `acc_comp_lstMap`).
- `Papers.arxiv_2606_05218.RepaintColour`, `Papers.arxiv_2606_05218.repaintFn`,
  `Papers.arxiv_2606_05218.repaintUrn_eq`: urn-repainting example mapping `{R, B, G}` to
  `{Y, P}`.
- `Papers.arxiv_2606_05218.headNE`, `Papers.arxiv_2606_05218.headOpt`,
  `Papers.arxiv_2606_05218.firstPrefs`, `Papers.arxiv_2606_05218.deleteCand`: head extraction on
  non-empty lists and multisets of preference lists, candidate deletion, and concrete examples
  (`headNE_example`, `deleteCand_example`).
- `Papers.arxiv_2606_05218.hasAbsoluteMajority`, `Papers.arxiv_2606_05218.irvElimStep`,
  `Papers.arxiv_2606_05218.irvRun`, `Papers.arxiv_2606_05218.irvRun_mem_active`,
  `Papers.arxiv_2606_05218.irvRun_winner_spec`,
  `Papers.arxiv_2606_05218.irvRun_preserves_size`: general instant-runoff voting execution and
  correctness properties.
- `Papers.arxiv_2606_05218.irvPrefTable`, `Papers.arxiv_2606_05218.irvPhi1`,
  `Papers.arxiv_2606_05218.irvPhi2`, `Papers.arxiv_2606_05218.irvPrefTable_run`: 100-voter
  four-candidate instant-runoff election trace across all three rounds.

## Source correspondence

- `multiset-counting.tex` (`arXiv:2606.05218v1`):
  - Section 4 (`multiset-counting.tex:682-1019`), Definition 4.1
    (`multiset-counting.tex:704-734`), Equation (4) (`multiset-counting.tex:713-720`), and
    Equation (5) (`multiset-counting.tex:725-732`): `lstMap`, `natMltMap`, and their algebraic
    rules.
  - Urn repainting illustration (`multiset-counting.tex:745-763`): `RepaintColour`, `repaintFn`,
    `repaintUrn_eq`.
  - Lemma 4.2 (`multiset-counting.tex:770-787`): `lstMap_comp`, `lstMap_id`, `natMltMap_comp`,
    `natMltMap_id`, `lstMap_length`, `mltSize_natMltMap`, `acc_lstMap`, `acc_comp_lstMap`.
  - Head and delete operations (`\mathrm{hd}`, `\mathrm{del}_a`, `multiset-counting.tex:790-804`):
    `headNE`, `headOpt`, `firstPrefs`, `firstPrefs_eq_mapDomain_headNE`,
    `totalMass_firstPrefs_of_ne_nil`, `deleteCand`, `headNE_example`, `deleteCand_example`.
  - Equation (6) (`multiset-counting.tex:811-830`), Equation (7)
    (`multiset-counting.tex:870-881`), and round-by-round trace
    (`multiset-counting.tex:885-1019`): `irvPrefTable`, `irvPrefTable_size`, `irvRound1_heads`,
    `irvRound1_no_majority`, `irvPhi1`, `irvPhi1_eq`, `irvPhi1_size`, `irvRound2_heads`,
    `irvRound2_no_majority`, `irvPhi2`, `irvPhi2_eq`, `irvPhi2_size`, `irvRound3_heads`,
    `irvRound3_winner`, `irvPrefTable_run`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05218

/-! ### Functoriality of lists and multisets -/

/-- Functorial action `lstMap f` of `Lst` on a function `f : X → Y`, applying `f` entrywise to a
list. -/
@[expose, nolint defsWithUnderscore] def lstMap {X Y : Type*} (f : X → Y) (l : Lst X) : Lst Y :=
  l.map f

/-- Definitional unfolding of `lstMap`. -/
theorem lstMap_def {X Y : Type*} (f : X → Y) (l : Lst X) :
    lstMap f l = l.map f :=
  rfl

/-- Mapping a function over the empty list `[]` yields `[]`. -/
@[simp]
theorem lstMap_nil {X Y : Type*} (f : X → Y) :
    lstMap f [] = [] :=
  rfl

/-- Mapping a function `f` over `x :: l` yields `f x :: lstMap f l`. -/
@[simp]
theorem lstMap_cons {X Y : Type*} (f : X → Y) (x : X) (l : Lst X) :
    lstMap f (x :: l) = f x :: lstMap f l :=
  rfl

/-- Mapping a function `f` distributes over list concatenation `l₁ ++ l₂`. -/
@[simp]
theorem lstMap_append {X Y : Type*} (f : X → Y) (l₁ l₂ : Lst X) :
    lstMap f (l₁ ++ l₂) = lstMap f l₁ ++ lstMap f l₂ :=
  List.map_append

/-- Functorial action `natMltMap f` of `NatMlt` on a function `f : X → Y`, pushing multiplicities
forward along `f`. -/
@[expose, nolint defsWithUnderscore] noncomputable def natMltMap {X Y : Type*}
    (f : X → Y) (φ : NatMlt X) : NatMlt Y :=
  φ.mapDomain f

/-- Definitional unfolding of `natMltMap`. -/
theorem natMltMap_def {X Y : Type*} (f : X → Y) (φ : NatMlt X) :
    natMltMap f φ = φ.mapDomain f :=
  rfl

/-- Pushing the empty multiset `0` forward along `f` yields `0`. -/
@[simp]
theorem natMltMap_zero {X Y : Type*} (f : X → Y) :
    natMltMap f (0 : NatMlt X) = 0 :=
  Finsupp.mapDomain_zero

/-- Pushing a sum of multisets forward along `f` distributes over addition. -/
@[simp]
theorem natMltMap_add {X Y : Type*} (f : X → Y) (φ ψ : NatMlt X) :
    natMltMap f (φ + ψ) = natMltMap f φ + natMltMap f ψ :=
  Finsupp.mapDomain_add

/-- Pushing a ket `ket n x` forward along `f` yields `ket n (f x)`. -/
@[simp]
theorem natMltMap_ket {X Y : Type*} (f : X → Y) (n : ℕ) (x : X) :
    natMltMap f (ket n x) = ket n (f x) :=
  Finsupp.mapDomain_single

/-- Two repainted ball colours `Y` (yellow) and `P` (purple). -/
inductive RepaintColour
  /-- Yellow. -/
  | Y
  /-- Purple. -/
  | P
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqRepaintColour

/-- `Fintype` instance for `RepaintColour`. -/
@[nolint defsWithUnderscore] instance : Fintype RepaintColour :=
  ⟨{.Y, .P}, fun c ↦ by cases c <;> simp⟩

/-- Repainting map sending `R` and `G` to `Y`, and `B` to `P`. -/
@[expose, nolint defsWithUnderscore] def repaintFn : Colour → RepaintColour
  | .R => .Y
  | .B => .P
  | .G => .Y

/-- Repainting `R` gives `Y`. -/
@[simp]
theorem repaintFn_R : repaintFn .R = .Y :=
  rfl

/-- Repainting `B` gives `P`. -/
@[simp]
theorem repaintFn_B : repaintFn .B = .P :=
  rfl

/-- Repainting `G` gives `Y`. -/
@[simp]
theorem repaintFn_G : repaintFn .G = .Y :=
  rfl

/-- Repainting `urnChartExample` (`4|R⟩ + 3|B⟩ + 2|G⟩`) along `repaintFn` produces
`6|Y⟩ + 3|P⟩`. -/
theorem repaintUrn_eq :
    natMltMap repaintFn urnChartExample = ket 6 .Y + ket 3 .P := by
  have hurn : urnChartExample = ket 4 Colour.R + ket 3 .B + ket 2 .G := by
    ext c
    cases c <;> simp
  rw [hurn, natMltMap_add, natMltMap_add, natMltMap_ket, natMltMap_ket, natMltMap_ket]
  ext y
  cases y <;> simp

/-- Functoriality of `lstMap` with respect to function composition. -/
theorem lstMap_comp {X Y Z : Type*} (g : Y → Z) (f : X → Y) :
    lstMap (g ∘ f) = lstMap g ∘ lstMap f := by
  funext l
  simp [lstMap_def]

/-- Pointwise composition law for `lstMap`. -/
@[simp]
theorem lstMap_comp_apply {X Y Z : Type*} (g : Y → Z) (f : X → Y) (l : Lst X) :
    lstMap g (lstMap f l) = lstMap (g ∘ f) l :=
  (congrFun (lstMap_comp g f) l).symm

/-- Functoriality of `lstMap` with respect to the identity function. -/
theorem lstMap_id {X : Type*} :
    lstMap (id : X → X) = id := by
  funext l
  simp [lstMap_def]

/-- Pointwise identity law for `lstMap`. -/
@[simp]
theorem lstMap_id_apply {X : Type*} (l : Lst X) :
    lstMap id l = l :=
  congrFun lstMap_id l

/-- Functoriality of `natMltMap` with respect to function composition. -/
theorem natMltMap_comp {X Y Z : Type*} (g : Y → Z) (f : X → Y) :
    natMltMap (g ∘ f) = natMltMap g ∘ natMltMap f := by
  funext φ
  exact Finsupp.mapDomain_comp

/-- Pointwise composition law for `natMltMap`. -/
@[simp]
theorem natMltMap_comp_apply {X Y Z : Type*} (g : Y → Z) (f : X → Y) (φ : NatMlt X) :
    natMltMap g (natMltMap f φ) = natMltMap (g ∘ f) φ :=
  (congrFun (natMltMap_comp g f) φ).symm

/-- Functoriality of `natMltMap` with respect to the identity function. -/
theorem natMltMap_id {X : Type*} :
    natMltMap (id : X → X) = id := by
  funext φ
  exact Finsupp.mapDomain_id

/-- Pointwise identity law for `natMltMap`. -/
@[simp]
theorem natMltMap_id_apply {X : Type*} (φ : NatMlt X) :
    natMltMap id φ = φ :=
  congrFun natMltMap_id φ

/-- Mapping a function `f : X → Y` over a list preserves its length. -/
@[simp]
theorem lstMap_length {X Y : Type*} (f : X → Y) (l : Lst X) :
    (lstMap f l).length = l.length :=
  List.length_map f

/-- Pushing a multiset forward along `f : X → Y` preserves its total size `mltSize`. -/
@[simp]
theorem mltSize_natMltMap {X Y : Type*} (f : X → Y) (φ : NatMlt X) :
    mltSize (natMltMap f φ) = mltSize φ := by
  rw [mltSize_def, mltSize_def, natMltMap_def, Finsupp.totalMass_mapDomain]

/-- Accumulation is natural with respect to `lstMap` and `natMltMap`:
`acc (lstMap f l) = natMltMap f (acc l)`. -/
@[simp]
theorem acc_lstMap {X Y : Type*} (f : X → Y) (l : Lst X) :
    acc (lstMap f l) = natMltMap f (acc l) := by
  rw [acc_def, acc_def, lstMap_def, natMltMap_def, List.toFinsuppCount_map]

/-- Function-level naturality of accumulation: `acc ∘ lstMap f = natMltMap f ∘ acc`. -/
theorem acc_comp_lstMap {X Y : Type*} (f : X → Y) :
    acc ∘ lstMap f = natMltMap f ∘ acc :=
  funext (acc_lstMap f)

/-! ### Head extraction and candidate deletion -/

/-- The head element of a non-empty list `l : {l : Lst X // l ≠ []}`. -/
@[expose, nolint defsWithUnderscore] def headNE {X : Type*} (l : {l : Lst X // l ≠ []}) : X :=
  l.1.head l.2

/-- Definitional unfolding of `headNE`. -/
theorem headNE_def {X : Type*} (l : {l : Lst X // l ≠ []}) :
    headNE l = l.1.head l.2 :=
  rfl

/-- Evaluating `headNE` on a cons cell `⟨x :: xs, h⟩` returns `x`. -/
@[simp]
theorem headNE_mk {X : Type*} (x : X) (xs : Lst X)
    (h : x :: xs ≠ [] := List.cons_ne_nil x xs) :
    headNE ⟨x :: xs, h⟩ = x :=
  rfl

/-- Totalized head function `headOpt : Lst X → Option X` returning `none` on `[]` and `some x` on
`x :: l`. -/
@[expose, nolint defsWithUnderscore] def headOpt {X : Type*} (l : Lst X) : Option X :=
  l.head?

/-- Definitional unfolding of `headOpt`. -/
theorem headOpt_def {X : Type*} (l : Lst X) :
    headOpt l = l.head? :=
  rfl

/-- `headOpt` sends the empty list `[]` to `none`. -/
@[simp]
theorem headOpt_nil {X : Type*} :
    headOpt (List.nil : Lst X) = none :=
  rfl

/-- `headOpt` sends `x :: l` to `some x`. -/
@[simp]
theorem headOpt_cons {X : Type*} (x : X) (l : Lst X) :
    headOpt (x :: l) = some x :=
  rfl

/-- On any non-empty list `l`, `headOpt l.1 = some (headNE l)`. -/
theorem headOpt_eq_some_headNE {X : Type*} (l : {l : Lst X // l ≠ []}) :
    headOpt l.1 = some (headNE l) := by
  rcases l with ⟨_ | ⟨x, xs⟩, h⟩
  · exact absurd rfl h
  · rfl

/-- First-preference tally homomorphism `(Lst X →₀ R) →+ (X →₀ R)`, mapping `[]` to `0` and
`x :: _` to `Finsupp.single x r`. -/
@[expose, nolint defsWithUnderscore] noncomputable def firstPrefs {X R : Type*} [AddCommMonoid R] :
    (Lst X →₀ R) →+ (X →₀ R) :=
  Finsupp.liftAddHom fun
    | [] => 0
    | x :: _ => Finsupp.singleAddHom x

/-- Definitional unfolding of `firstPrefs`. -/
theorem firstPrefs_def {X R : Type*} [AddCommMonoid R] :
    (firstPrefs : (Lst X →₀ R) →+ (X →₀ R)) =
      Finsupp.liftAddHom fun
        | [] => 0
        | x :: _ => Finsupp.singleAddHom x :=
  rfl

/-- Evaluating `firstPrefs` on a singleton supported at the empty list `[]` yields `0`. -/
@[simp]
theorem firstPrefs_single_nil {X R : Type*} [AddCommMonoid R] (r : R) :
    firstPrefs (Finsupp.single ([] : Lst X) r) = 0 :=
  Finsupp.liftAddHom_apply_single _ [] r

/-- Evaluating `firstPrefs` on a singleton supported at `x :: l` yields `Finsupp.single x r`. -/
@[simp]
theorem firstPrefs_single_cons {X R : Type*} [AddCommMonoid R] (x : X) (l : Lst X) (r : R) :
    firstPrefs (Finsupp.single (x :: l) r) = Finsupp.single x r :=
  Finsupp.liftAddHom_apply_single _ (x :: l) r

/-- Evaluating `firstPrefs` on `ket n ([] : Lst X)` yields `0`. -/
@[simp]
theorem firstPrefs_ket_nil {X : Type*} (n : ℕ) :
    firstPrefs (ket n ([] : Lst X)) = 0 :=
  firstPrefs_single_nil n

/-- Evaluating `firstPrefs` on `ket n (x :: l)` yields `ket n x`. -/
@[simp]
theorem firstPrefs_ket_cons {X : Type*} (n : ℕ) (x : X) (l : Lst X) :
    firstPrefs (ket n (x :: l)) = ket n x :=
  firstPrefs_single_cons x l n

/-- Expansion of `firstPrefs φ` as a `Finsupp.sum` over lists in the support of `φ`. -/
theorem firstPrefs_apply {X R : Type*} [AddCommMonoid R] (φ : Lst X →₀ R) :
    firstPrefs φ = φ.sum fun l r ↦ match l with | [] => 0 | x :: _ => Finsupp.single x r := by
  rw [firstPrefs_def, Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun l _ ↦ ?_
  cases l <;> rfl

private theorem firstPrefs_mapDomain_subtype {X R : Type*} [AddCommMonoid R]
    (ψ : {l : Lst X // l ≠ []} →₀ R) :
    firstPrefs (ψ.mapDomain Subtype.val) = ψ.mapDomain headNE := by
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add l r ψ _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, map_add, ih,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rcases l with ⟨_ | ⟨x, xs⟩, hl⟩
    · exact absurd rfl hl
    · simp

private theorem mapDomain_subtype_subtypeDomain {X R : Type*} [AddCommMonoid R]
    (φ : Lst X →₀ R) (hφ : ∀ l ∈ φ.support, l ≠ []) :
    (φ.subtypeDomain fun l ↦ l ≠ []).mapDomain Subtype.val = φ := by
  ext l
  by_cases hl : l ≠ []
  · change ((φ.subtypeDomain fun l ↦ l ≠ []).mapDomain Subtype.val)
      (Subtype.val (⟨l, hl⟩ : {l : Lst X // l ≠ []})) = φ l
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    rfl
  · have hnot : l ∉ Set.range (Subtype.val : {l : Lst X // l ≠ []} → Lst X) := by
      rintro ⟨⟨_, hne⟩, rfl⟩
      exact hl hne
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
    exact (Finsupp.notMem_support_iff.mp fun hmem ↦ hl (hφ l hmem)).symm

/-- When `φ : Lst X →₀ R` is supported on non-empty lists, `firstPrefs φ` agrees with pushing its
subtype restriction forward along `headNE`. -/
theorem firstPrefs_eq_mapDomain_headNE {X R : Type*} [AddCommMonoid R]
    (φ : Lst X →₀ R) (hφ : ∀ l ∈ φ.support, l ≠ []) :
    firstPrefs φ = (φ.subtypeDomain fun l ↦ l ≠ []).mapDomain headNE := by
  conv_lhs => rw [← mapDomain_subtype_subtypeDomain φ hφ]
  exact firstPrefs_mapDomain_subtype _

/-- When `φ : Lst X →₀ R` is supported on non-empty lists, `firstPrefs` preserves
`Finsupp.totalMass`. -/
theorem totalMass_firstPrefs_of_ne_nil {X R : Type*} [AddCommMonoid R]
    (φ : Lst X →₀ R) (hφ : ∀ l ∈ φ.support, l ≠ []) :
    Finsupp.totalMass (firstPrefs φ) = Finsupp.totalMass φ := by
  rw [firstPrefs_eq_mapDomain_headNE φ hφ, Finsupp.totalMass_mapDomain]
  conv_rhs => rw [← mapDomain_subtype_subtypeDomain φ hφ]
  rw [Finsupp.totalMass_mapDomain]

/-- When `φ : NatMlt (Lst X)` is supported on non-empty lists, `firstPrefs` preserves `mltSize`. -/
theorem mltSize_firstPrefs_of_ne_nil {X : Type*}
    (φ : NatMlt (Lst X)) (hφ : ∀ l ∈ φ.support, l ≠ []) :
    mltSize (firstPrefs φ) = mltSize φ :=
  totalMass_firstPrefs_of_ne_nil φ hφ

/-- Delete all occurrences of candidate `a : X` from a preference list `l : Lst X`. -/
@[expose, nolint defsWithUnderscore] def deleteCand {X : Type*} [DecidableEq X]
    (a : X) (l : Lst X) : Lst X :=
  l.filter (· != a)

/-- Definitional unfolding of `deleteCand`. -/
theorem deleteCand_def {X : Type*} [DecidableEq X] (a : X) (l : Lst X) :
    deleteCand a l = l.filter (· != a) :=
  rfl

/-- Deleting `a` from the empty list `[]` yields `[]`. -/
@[simp]
theorem deleteCand_nil {X : Type*} [DecidableEq X] (a : X) :
    deleteCand a [] = [] :=
  rfl

/-- Deleting `a` from `x :: l` drops `x` if `x = a` and keeps `x` otherwise. -/
@[simp]
theorem deleteCand_cons {X : Type*} [DecidableEq X] (a x : X) (l : Lst X) :
    deleteCand a (x :: l) = if x = a then deleteCand a l else x :: deleteCand a l := by
  rw [deleteCand_def, List.filter_cons, deleteCand_def]
  by_cases hxa : x = a <;> simp [hxa]

/-- Membership characterization for `deleteCand a l`: `x ∈ deleteCand a l ↔ x ∈ l ∧ x ≠ a`. -/
theorem mem_deleteCand_iff {X : Type*} [DecidableEq X] (a x : X) (l : Lst X) :
    x ∈ deleteCand a l ↔ x ∈ l ∧ x ≠ a := by
  rw [deleteCand_def, List.mem_filter, bne_iff_ne]

/-- Non-emptiness characterization for `deleteCand a l`: `deleteCand a l ≠ []` iff `l` contains
some element distinct from `a`. -/
theorem deleteCand_ne_nil_iff {X : Type*} [DecidableEq X] (a : X) (l : Lst X) :
    deleteCand a l ≠ [] ↔ ∃ x ∈ l, x ≠ a := by
  rw [deleteCand_def, ne_eq, List.filter_eq_nil_iff]
  simp [bne_iff_ne]

/-- Concrete head example: `headNE ⟨[c, d, a, b], _⟩ = c`. -/
theorem headNE_example :
    headNE ⟨[Cand4.c, .d, .a, .b], by simp⟩ = .c :=
  rfl

/-- Concrete delete example: `deleteCand a [c, d, a, b] = [c, d, b]`. -/
theorem deleteCand_example :
    deleteCand Cand4.a [.c, .d, .a, .b] = [.c, .d, .b] :=
  rfl

/-! ### General instant-runoff voting -/

/-- Candidate `x : X` has an absolute majority in ballot multiset `φ : NatMlt (Lst X)` when
strictly more than half of the total ballots have `x` as their first preference:
`mltSize φ < 2 * firstPrefs φ x`. -/
@[expose, nolint defsWithUnderscore] def hasAbsoluteMajority {X : Type*}
    (φ : NatMlt (Lst X)) (x : X) : Prop :=
  mltSize φ < 2 * firstPrefs φ x

/-- Definitional unfolding of `hasAbsoluteMajority`. -/
theorem hasAbsoluteMajority_def {X : Type*} (φ : NatMlt (Lst X)) (x : X) :
    hasAbsoluteMajority φ x ↔ mltSize φ < 2 * firstPrefs φ x :=
  Iff.rfl

/-- Decidability of `hasAbsoluteMajority φ`. -/
@[nolint defsWithUnderscore] noncomputable scoped instance decidableHasAbsoluteMajority
    {X : Type*} (φ : NatMlt (Lst X)) :
    DecidablePred (hasAbsoluteMajority φ) :=
  fun x ↦ decidable_of_iff (mltSize φ < 2 * firstPrefs φ x) (hasAbsoluteMajority_def φ x).symm

private theorem firstPrefs_add_le_mltSize {X : Type*} (φ : NatMlt (Lst X))
    {x y : X} (hxy : x ≠ y) :
    firstPrefs φ x + firstPrefs φ y ≤ mltSize φ := by
  classical
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add l n φ _ _ ih =>
    rw [← ket_def, map_add, mltSize_add, mltSize_ket, Finsupp.add_apply, Finsupp.add_apply]
    rcases l with _ | ⟨z, zs⟩
    · simp only [firstPrefs_ket_nil, Finsupp.coe_zero, Pi.zero_apply, zero_add]
      omega
    · simp only [firstPrefs_ket_cons, ket_apply]
      rcases eq_or_ne z x with rfl | hzx <;> rcases eq_or_ne z y with rfl | hzy
      · exact absurd rfl hxy
      · simp only [↓reduceIte, hzy]
        omega
      · simp only [hzx, ↓reduceIte]
        omega
      · simp only [hzx, hzy, ↓reduceIte]
        omega

/-- At most one candidate can hold an absolute majority in any ballot multiset `φ`. -/
theorem hasAbsoluteMajority_unique {X : Type*} {φ : NatMlt (Lst X)} {x y : X}
    (hx : hasAbsoluteMajority φ x) (hy : hasAbsoluteMajority φ y) :
    x = y := by
  by_contra hxy
  rw [hasAbsoluteMajority_def] at hx hy
  have hle : firstPrefs φ x + firstPrefs φ y ≤ mltSize φ := firstPrefs_add_le_mltSize φ hxy
  omega

/-- One instant-runoff elimination step removing candidate `a : X` from every ballot list in
`φ : NatMlt (Lst X)` via `natMltMap (deleteCand a)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def irvElimStep {X : Type*} [DecidableEq X]
    (a : X) (φ : NatMlt (Lst X)) : NatMlt (Lst X) :=
  natMltMap (deleteCand a) φ

/-- Definitional unfolding of `irvElimStep`. -/
theorem irvElimStep_def {X : Type*} [DecidableEq X]
    (a : X) (φ : NatMlt (Lst X)) :
    irvElimStep a φ = natMltMap (deleteCand a) φ :=
  rfl

/-- Eliminating a candidate from the empty ballot multiset `0` yields `0`. -/
@[simp]
theorem irvElimStep_zero {X : Type*} [DecidableEq X] (a : X) :
    irvElimStep a (0 : NatMlt (Lst X)) = 0 :=
  natMltMap_zero _

/-- Eliminating candidate `a` distributes over multiset addition of ballots. -/
@[simp]
theorem irvElimStep_add {X : Type*} [DecidableEq X]
    (a : X) (φ ψ : NatMlt (Lst X)) :
    irvElimStep a (φ + ψ) = irvElimStep a φ + irvElimStep a ψ :=
  natMltMap_add _ φ ψ

/-- Eliminating candidate `a` from `ket n l` yields `ket n (deleteCand a l)`. -/
@[simp]
theorem irvElimStep_ket {X : Type*} [DecidableEq X]
    (a : X) (n : ℕ) (l : Lst X) :
    irvElimStep a (ket n l) = ket n (deleteCand a l) :=
  natMltMap_ket _ n l

/-- Eliminating candidate `a` preserves the total number of ballots `mltSize`. -/
@[simp]
theorem mltSize_irvElimStep {X : Type*} [DecidableEq X]
    (a : X) (φ : NatMlt (Lst X)) :
    mltSize (irvElimStep a φ) = mltSize φ :=
  mltSize_natMltMap (deleteCand a) φ

/-- If every ballot list in `φ.support` contains at least one candidate other than `a`, then every
ballot list in `(irvElimStep a φ).support` remains non-empty. -/
theorem irvElimStep_ne_nil {X : Type*} [DecidableEq X]
    (a : X) (φ : NatMlt (Lst X))
    (hφ : ∀ l ∈ φ.support, ∃ x ∈ l, x ≠ a) :
    ∀ l ∈ (irvElimStep a φ).support, l ≠ [] := by
  intro l' hl'
  rw [irvElimStep_def, natMltMap_def, Finsupp.mapDomain_support_of_subsingletonAddUnits] at hl'
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
  exact (deleteCand_ne_nil_iff a l).mpr (hφ l hl)

/-- Deterministic instant-runoff election execution on a finite active candidate set
`active : Finset X` and ballot multiset `φ : NatMlt (Lst X)`. If a unique `w ∈ active` has an
absolute majority, it returns `some w`; otherwise if a unique `m ∈ active` minimizes
first-preference votes among `active`, it eliminates `m` and recurses on `active.erase m` and
`irvElimStep m φ`; otherwise it returns `none`. -/
@[nolint defsWithUnderscore] noncomputable def irvRun {X : Type*} [DecidableEq X]
    (active : Finset X) (φ : NatMlt (Lst X)) : Option X :=
  let maj := active.filter (hasAbsoluteMajority φ)
  if hw : maj.card = 1 then
    some (Classical.choose (Finset.card_eq_one.mp hw))
  else
    let minCands := active.filter fun m ↦ ∀ y ∈ active, firstPrefs φ m ≤ firstPrefs φ y
    if hm : minCands.card = 1 then
      let m := Classical.choose (Finset.card_eq_one.mp hm)
      irvRun (active.erase m) (irvElimStep m φ)
    else
      none
termination_by active.card
decreasing_by
  have hm_mem : m ∈ minCands := by
    rw [Classical.choose_spec (Finset.card_eq_one.mp hm)]
    exact Finset.mem_singleton_self m
  exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hm_mem).1

/-- When an active candidate `w ∈ active` holds an absolute majority in `φ`, `irvRun active φ`
terminates immediately with `some w`. -/
theorem irvRun_of_majority {X : Type*} [DecidableEq X]
    {active : Finset X} {φ : NatMlt (Lst X)} {w : X}
    (hw_mem : w ∈ active) (hw : hasAbsoluteMajority φ w) :
    irvRun active φ = some w := by
  have hfilt : active.filter (hasAbsoluteMajority φ) = {w} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.mpr ⟨hw_mem, hw⟩, fun w' hw' ↦ ?_⟩
    exact hasAbsoluteMajority_unique (Finset.mem_filter.mp hw').2 hw
  have hcard : (active.filter (hasAbsoluteMajority φ)).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  rw [irvRun]
  dsimp only
  rw [dite_eq_left hcard]
  congr 1
  have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcard)
  exact Finset.singleton_injective (hspec.symm.trans hfilt)

/-- When no active candidate holds an absolute majority in `φ` and `m ∈ active` is the unique
first-preference minimum among `active`, `irvRun active φ` steps to
`irvRun (active.erase m) (irvElimStep m φ)`. -/
theorem irvRun_step {X : Type*} [DecidableEq X]
    {active : Finset X} {φ : NatMlt (Lst X)} {m : X}
    (hno : ¬ ∃ w ∈ active, hasAbsoluteMajority φ w)
    (hm_mem : m ∈ active)
    (hmin : ∀ y ∈ active, firstPrefs φ m ≤ firstPrefs φ y)
    (huniq : ∀ m' ∈ active, (∀ y ∈ active, firstPrefs φ m' ≤ firstPrefs φ y) → m' = m) :
    irvRun active φ = irvRun (active.erase m) (irvElimStep m φ) := by
  have hmaj_ne : (active.filter (hasAbsoluteMajority φ)).card ≠ 1 := by
    intro hcard
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hw_mem : w ∈ active.filter (hasAbsoluteMajority φ) := by
      rw [hw]
      exact Finset.mem_singleton_self w
    obtain ⟨hw_act, hw_maj⟩ := Finset.mem_filter.mp hw_mem
    exact hno ⟨w, hw_act, hw_maj⟩
  have hfilt :
      (active.filter fun m₀ ↦ ∀ y ∈ active, firstPrefs φ m₀ ≤ firstPrefs φ y) = {m} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.mpr ⟨hm_mem, hmin⟩, fun m' hm' ↦ ?_⟩
    exact huniq m' (Finset.mem_filter.mp hm').1 (Finset.mem_filter.mp hm').2
  have hcard :
      (active.filter fun m₀ ↦ ∀ y ∈ active, firstPrefs φ m₀ ≤ firstPrefs φ y).card = 1 := by
    rw [hfilt, Finset.card_singleton]
  rw [irvRun]
  dsimp only
  rw [dite_eq_right hmaj_ne, dite_eq_left hcard]
  have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcard)
  have hm_eq : Classical.choose (Finset.card_eq_one.mp hcard) = m :=
    Finset.singleton_injective (hspec.symm.trans hfilt)
  rw [hm_eq]

/-- Whenever `irvRun active φ = some w`, there exist a terminal active subset `active' ⊆ active` and
terminal ballot multiset `φ'` with the same total vote count `mltSize φ' = mltSize φ` in which `w`
is the unique active absolute-majority winner. -/
theorem irvRun_winner_spec {X : Type*} [DecidableEq X]
    {active : Finset X} {φ : NatMlt (Lst X)} {w : X}
    (h : irvRun active φ = some w) :
    ∃ active' ⊆ active, ∃ φ' : NatMlt (Lst X),
      w ∈ active' ∧ hasAbsoluteMajority φ' w ∧
        (∀ w' ∈ active', hasAbsoluteMajority φ' w' → w' = w) ∧
        mltSize φ' = mltSize φ := by
  suffices hmain : ∀ n (active : Finset X) (φ : NatMlt (Lst X)),
      active.card = n → irvRun active φ = some w →
      ∃ active' ⊆ active, ∃ φ' : NatMlt (Lst X),
        w ∈ active' ∧ hasAbsoluteMajority φ' w ∧
          (∀ w' ∈ active', hasAbsoluteMajority φ' w' → w' = w) ∧
          mltSize φ' = mltSize φ from
    hmain active.card active φ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro active φ hcard hrun
    rw [irvRun] at hrun
    dsimp only at hrun
    by_cases hw : (active.filter (hasAbsoluteMajority φ)).card = 1
    · rw [dite_eq_left hw] at hrun
      set w₀ := Classical.choose (Finset.card_eq_one.mp hw)
      have hw_eq : w₀ = w := Option.some.inj hrun
      have hspec : active.filter (hasAbsoluteMajority φ) = {w} := by
        rw [← hw_eq]
        exact Classical.choose_spec (Finset.card_eq_one.mp hw)
      have hw_mem : w ∈ active.filter (hasAbsoluteMajority φ) := by
        rw [hspec]
        exact Finset.mem_singleton_self w
      obtain ⟨hw_act, hw_maj⟩ := Finset.mem_filter.mp hw_mem
      refine ⟨active, Finset.Subset.refl _, φ, hw_act, hw_maj, ?_, rfl⟩
      intro w' _ hw'
      exact hasAbsoluteMajority_unique hw' hw_maj
    · rw [dite_eq_right hw] at hrun
      by_cases hm :
          (active.filter fun m ↦ ∀ y ∈ active, firstPrefs φ m ≤ firstPrefs φ y).card = 1
      · rw [dite_eq_left hm] at hrun
        set m := Classical.choose (Finset.card_eq_one.mp hm)
        have hspec :
            (active.filter fun m₀ ↦ ∀ y ∈ active, firstPrefs φ m₀ ≤ firstPrefs φ y) = {m} :=
          Classical.choose_spec (Finset.card_eq_one.mp hm)
        have hm_filt :
            m ∈ active.filter fun m₀ ↦ ∀ y ∈ active, firstPrefs φ m₀ ≤ firstPrefs φ y := by
          rw [hspec]
          exact Finset.mem_singleton_self m
        have hm_mem : m ∈ active := (Finset.mem_filter.mp hm_filt).1
        have hlt : (active.erase m).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hm_mem
        obtain ⟨active', hsub, φ', hw_mem, hmaj, huniq, hsize⟩ :=
          ih (active.erase m).card hlt (active.erase m) (irvElimStep m φ) rfl hrun
        refine ⟨active', hsub.trans (Finset.erase_subset m active), φ', hw_mem, hmaj, huniq, ?_⟩
        exact hsize.trans (mltSize_irvElimStep m φ)
      · rw [dite_eq_right hm] at hrun
        cases hrun

/-- Any winner `w` returned by `irvRun active φ = some w` belongs to the initial active candidate
set `active`. -/
theorem irvRun_mem_active {X : Type*} [DecidableEq X]
    {active : Finset X} {φ : NatMlt (Lst X)} {w : X}
    (h : irvRun active φ = some w) :
    w ∈ active := by
  obtain ⟨_, hsub, _, hw, _⟩ := irvRun_winner_spec h
  exact hsub hw

/-- Whenever `irvRun active φ = some w`, there exists a terminal ballot multiset `φ'` with
`mltSize φ' = mltSize φ` in which `w` achieves an absolute majority. -/
theorem irvRun_preserves_size {X : Type*} [DecidableEq X]
    {active : Finset X} {φ : NatMlt (Lst X)} {w : X}
    (h : irvRun active φ = some w) :
    ∃ φ' : NatMlt (Lst X), hasAbsoluteMajority φ' w ∧ mltSize φ' = mltSize φ := by
  obtain ⟨_, _, φ', _, hmaj, _, hsize⟩ := irvRun_winner_spec h
  exact ⟨φ', hmaj, hsize⟩

/-! ### Worked 100-voter four-candidate instant-runoff election -/

/-- The 100-voter four-candidate preference multiset `φ₀ : NatMlt (Lst Cand4)` from the worked
instant-runoff election table. -/
@[expose, nolint defsWithUnderscore] noncomputable def irvPrefTable : NatMlt (Lst Cand4) :=
  ket 7 [.a, .b, .d, .c] + ket 2 [.a, .c, .d, .b] + ket 7 [.a, .d, .c, .b] +
    ket 8 [.b, .a, .c, .d] + ket 7 [.b, .c, .d, .a] + ket 19 [.b, .d, .c, .a] +
    ket 12 [.c, .a, .d, .b] + ket 12 [.d, .a, .b, .c] + ket 8 [.d, .a, .c, .b] +
    ket 6 [.d, .b, .c, .a] + ket 12 [.d, .c, .a, .b]

/-- Definitional unfolding of `irvPrefTable`. -/
theorem irvPrefTable_def :
    irvPrefTable =
      ket 7 [Cand4.a, .b, .d, .c] + ket 2 [.a, .c, .d, .b] + ket 7 [.a, .d, .c, .b] +
        ket 8 [.b, .a, .c, .d] + ket 7 [.b, .c, .d, .a] + ket 19 [.b, .d, .c, .a] +
        ket 12 [.c, .a, .d, .b] + ket 12 [.d, .a, .b, .c] + ket 8 [.d, .a, .c, .b] +
        ket 6 [.d, .b, .c, .a] + ket 12 [.d, .c, .a, .b] :=
  rfl

/-- Total number of ballots in `irvPrefTable` is `100`. -/
theorem irvPrefTable_size : mltSize irvPrefTable = 100 := by
  rw [irvPrefTable_def]
  simp

/-- Round 1 first-preference tally of `irvPrefTable`: `16|a⟩ + 34|b⟩ + 12|c⟩ + 38|d⟩`. -/
theorem irvRound1_heads :
    firstPrefs irvPrefTable = ket 16 .a + ket 34 .b + ket 12 .c + ket 38 .d := by
  rw [irvPrefTable_def]
  simp only [map_add, firstPrefs_ket_cons]
  ext x
  cases x <;> simp

/-- Pointwise Round 1 first-preference counts for each candidate `x : Cand4`. -/
@[simp]
theorem irvRound1_heads_apply (x : Cand4) :
    firstPrefs irvPrefTable x = match x with | .a => 16 | .b => 34 | .c => 12 | .d => 38 := by
  rw [irvRound1_heads]
  cases x <;> simp

/-- No candidate achieves an absolute majority in Round 1 (`irvPrefTable`). -/
theorem irvRound1_no_majority : ¬ ∃ x, hasAbsoluteMajority irvPrefTable x := by
  rintro ⟨x, hx⟩
  rw [hasAbsoluteMajority_def, irvPrefTable_size] at hx
  cases x <;> simp at hx

/-- Round 2 ballot multiset `φ₁ := irvElimStep .c irvPrefTable` obtained after eliminating `c`. -/
@[expose, nolint defsWithUnderscore] noncomputable def irvPhi1 : NatMlt (Lst Cand4) :=
  irvElimStep .c irvPrefTable

/-- Definitional unfolding of `irvPhi1`. -/
theorem irvPhi1_def :
    irvPhi1 = irvElimStep .c irvPrefTable :=
  rfl

/-- Simplified ket expansion of `irvPhi1` after eliminating candidate `c`. -/
theorem irvPhi1_eq :
    irvPhi1 =
      ket 7 [Cand4.a, .b, .d] + ket 21 [.a, .d, .b] + ket 8 [.b, .a, .d] +
        ket 26 [.b, .d, .a] + ket 32 [.d, .a, .b] + ket 6 [.d, .b, .a] := by
  rw [irvPhi1_def, irvPrefTable_def]
  simp only [irvElimStep_add, irvElimStep_ket, deleteCand_cons, deleteCand_nil]
  calc
    ket 7 [Cand4.a, .b, .d] + ket 2 [.a, .d, .b] + ket 7 [.a, .d, .b] +
        ket 8 [.b, .a, .d] + ket 7 [.b, .d, .a] + ket 19 [.b, .d, .a] +
        ket 12 [.a, .d, .b] + ket 12 [.d, .a, .b] + ket 8 [.d, .a, .b] +
        ket 6 [.d, .b, .a] + ket 12 [.d, .a, .b]
      = ket 7 [Cand4.a, .b, .d] +
          (ket 2 [.a, .d, .b] + ket 7 [.a, .d, .b] + ket 12 [.a, .d, .b]) +
          ket 8 [.b, .a, .d] +
          (ket 7 [.b, .d, .a] + ket 19 [.b, .d, .a]) +
          (ket 12 [.d, .a, .b] + ket 8 [.d, .a, .b] + ket 12 [.d, .a, .b]) +
          ket 6 [.d, .b, .a] := by ac_rfl
    _ = ket 7 [Cand4.a, .b, .d] + ket 21 [.a, .d, .b] + ket 8 [.b, .a, .d] +
          ket 26 [.b, .d, .a] + ket 32 [.d, .a, .b] + ket 6 [.d, .b, .a] := by
        simp only [ket_add_ket]

/-- Total number of ballots in `irvPhi1` remains `100`. -/
theorem irvPhi1_size : mltSize irvPhi1 = 100 := by
  rw [irvPhi1_def, mltSize_irvElimStep, irvPrefTable_size]

/-- Round 2 first-preference tally of `irvPhi1`: `28|a⟩ + 34|b⟩ + 38|d⟩`. -/
theorem irvRound2_heads :
    firstPrefs irvPhi1 = ket 28 .a + ket 34 .b + ket 38 .d := by
  rw [irvPhi1_eq]
  simp only [map_add, firstPrefs_ket_cons]
  ext x
  cases x <;> simp

/-- Pointwise Round 2 first-preference counts for each candidate `x : Cand4`. -/
@[simp]
theorem irvRound2_heads_apply (x : Cand4) :
    firstPrefs irvPhi1 x = match x with | .a => 28 | .b => 34 | .c => 0 | .d => 38 := by
  rw [irvRound2_heads]
  cases x <;> simp

/-- No candidate achieves an absolute majority in Round 2 (`irvPhi1`). -/
theorem irvRound2_no_majority : ¬ ∃ x, hasAbsoluteMajority irvPhi1 x := by
  rintro ⟨x, hx⟩
  rw [hasAbsoluteMajority_def, irvPhi1_size] at hx
  cases x <;> simp at hx

/-- Round 3 ballot multiset `φ₂ := irvElimStep .a irvPhi1` obtained after eliminating `a`. -/
@[expose, nolint defsWithUnderscore] noncomputable def irvPhi2 : NatMlt (Lst Cand4) :=
  irvElimStep .a irvPhi1

/-- Definitional unfolding of `irvPhi2`. -/
theorem irvPhi2_def :
    irvPhi2 = irvElimStep .a irvPhi1 :=
  rfl

/-- Simplified ket expansion of `irvPhi2` after eliminating candidate `a`:
`41|b, d⟩ + 59|d, b⟩`. -/
theorem irvPhi2_eq :
    irvPhi2 = ket 41 [.b, .d] + ket 59 [.d, .b] := by
  rw [irvPhi2_def, irvPhi1_eq]
  simp only [irvElimStep_add, irvElimStep_ket, deleteCand_cons, deleteCand_nil]
  calc
    ket 7 [Cand4.b, .d] + ket 21 [.d, .b] + ket 8 [.b, .d] +
        ket 26 [.b, .d] + ket 32 [.d, .b] + ket 6 [.d, .b]
      = (ket 7 [Cand4.b, .d] + ket 8 [.b, .d] + ket 26 [.b, .d]) +
          (ket 21 [.d, .b] + ket 32 [.d, .b] + ket 6 [.d, .b]) := by ac_rfl
    _ = ket 41 [.b, .d] + ket 59 [.d, .b] := by
        simp only [ket_add_ket]

/-- Total number of ballots in `irvPhi2` remains `100`. -/
theorem irvPhi2_size : mltSize irvPhi2 = 100 := by
  rw [irvPhi2_def, mltSize_irvElimStep, irvPhi1_size]

/-- Round 3 first-preference tally of `irvPhi2`: `41|b⟩ + 59|d⟩`. -/
theorem irvRound3_heads :
    firstPrefs irvPhi2 = ket 41 .b + ket 59 .d := by
  rw [irvPhi2_eq]
  simp only [map_add, firstPrefs_ket_cons]

/-- Pointwise Round 3 first-preference counts for each candidate `x : Cand4`. -/
@[simp]
theorem irvRound3_heads_apply (x : Cand4) :
    firstPrefs irvPhi2 x = match x with | .a => 0 | .b => 41 | .c => 0 | .d => 59 := by
  rw [irvRound3_heads]
  cases x <;> simp

/-- Candidate `d` achieves an absolute majority (`59 > 50`) in Round 3 (`irvPhi2`). -/
theorem irvRound3_winner : hasAbsoluteMajority irvPhi2 .d := by
  rw [hasAbsoluteMajority_def, irvPhi2_size]
  simp

/-- Full instant-runoff execution on `irvPrefTable` across all four candidates returns `some .d`. -/
theorem irvPrefTable_run :
    irvRun Finset.univ irvPrefTable = some .d := by
  have hstep1 :
      irvRun (Finset.univ : Finset Cand4) irvPrefTable =
        irvRun ((Finset.univ : Finset Cand4).erase .c) irvPhi1 := by
    refine irvRun_step ?_ (Finset.mem_univ Cand4.c) ?_ ?_
    · rintro ⟨w, _, hw⟩
      exact irvRound1_no_majority ⟨w, hw⟩
    · intro y _
      cases y <;> simp
    · intro m' _ hm'
      have hle := hm' .c (Finset.mem_univ Cand4.c)
      cases m' <;> simp at hle ⊢
  have hstep2 :
      irvRun ((Finset.univ : Finset Cand4).erase .c) irvPhi1 =
        irvRun (((Finset.univ : Finset Cand4).erase .c).erase .a) irvPhi2 := by
    refine irvRun_step ?_ ?_ ?_ ?_
    · rintro ⟨w, _, hw⟩
      exact irvRound2_no_majority ⟨w, hw⟩
    · simp
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
      cases y
      · simp
      · simp
      · exact absurd rfl hy
      · simp
    · intro m' hm' hmin
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm'
      have hle := hmin .a (by simp)
      cases m'
      · rfl
      · simp at hle
      · exact absurd rfl hm'
      · simp at hle
  rw [hstep1, hstep2]
  exact irvRun_of_majority (by simp) irvRound3_winner

end Papers.arxiv_2606_05218
