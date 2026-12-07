module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henson, Fabrizio Montesi,
   "Computer Science as Infrastructure: the Spine of the Lean Computer Science Library (CSLib)",
   arXiv:2602.15078, https://arxiv.org/abs/2602.15078, DOI: https://doi.org/10.4204/EPTCS.449.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.RelClasses
import Cslib.Foundations.Relation.Attr

/-!
# Shared Abstractions and Automata Subset Construction (`arXiv:2602.15078v2`, Sections 2–3)

This module formalizes the foundational abstractions and automata subset-construction example from
Sections 2 and 3 of Christopher Henson and Fabrizio Montesi, *"Computer Science as Infrastructure:
the Spine of the Lean Computer Science Library (CSLib)"* (`arXiv:2602.15078v2`), in Lean with
standard axioms:

1. **Operational Semantics (Section 2.1)**:
   - `ReductionSystem`: abstract reduction systems bundling a binary relation
     `Red : Term → Term → Prop`, together with derived multistep reduction `MRed`, `Trans`
     instances supporting `calc` chains, one-step `image`, `reachable` terms, `IsNormalForm`,
     `Joinable`, `IsDeterministic`, `HasDiamond`, `IsSemiConfluent`, `IsConfluent` (with
     confluence from the diamond property and from determinism), `IsLocallyConfluent`,
     `IsImageFinite`, `IsTerminating`, and the natural-number predecessor reduction relation
     `predRed` annotated with `@[reduction_sys "ₙ"]` (from `Cslib.Foundations.Relation.Attr`)
     generating scoped notations `⭢ₙ` / `↠ₙ` alongside `predRS` and its `calc` derivation
     `4 ↠ₙ 1`.
   - `LTS`: labelled transition systems bundling a ternary transition relation
     `Tr : State → Label → State → Prop`, together with multistep word transitions `MTr`,
     label-indexed `image`, `reachable` states, `IsImageFinite`, `IsDeterministic`, and the core
     bisimulation relation `IsBisimulation` and `Bisimilarity` equivalence.
2. **Computable Definitions (Section 2.2)**:
   - `HasFresh`: typeclass equipping a type `α` with a computable fresh-element generator
     `fresh : Finset α → α` satisfying `fresh s ∉ s`, together with transparent theory bridging
     to and from Mathlib's `Infinite α`, and computable instances for `ℕ` and `String`.
3. **Contexts and Congruences (Section 2.3)**:
   - `HasContext`: typeclass equipping a term type (`Term : Sort*`) with a canonical type of
     single-hole contexts (`Context : Sort*`) and hole-filling operation `c[t]`.
   - `Congruence`: typeclass characterizing an equivalence relation (`IsEquiv α r`) that is
     covariant with context filling (`CovariantClass (HasContext.Context α) α HasContext.fill r`).
4. **Proof Automation and Automata Subset Construction (Section 3)**:
   - `LTS.setImage`: image of a set of states under a transition label.
   - `NA` and `DAFinAcc`: nondeterministic and deterministic automata accepting finite strings,
     the powerset construction `NA.toDAFinAcc`, the multistep transition characterization
     `NA.mem_toDAFinAcc_mtr_iff`, the language equivalence theorem `toDAFinAcc_language_eq`, and a
     concrete non-vacuous NFA witness.

## Main declarations

- `Papers.arxiv_2602_15078.ReductionSystem`: abstract reduction system structure.
- `Papers.arxiv_2602_15078.ReductionSystem.MRed`: reflexive-transitive multistep reduction.
- `Papers.arxiv_2602_15078.ReductionSystem.HasDiamond.isConfluent`: the diamond property implies
  confluence.
- `Papers.arxiv_2602_15078.predRS_four_mred_one`: `calc`-based multistep reduction `4 ↠ₙ 1` in
  the predecessor reduction system.
- `Papers.arxiv_2602_15078.LTS`: labelled transition system structure.
- `Papers.arxiv_2602_15078.LTS.MTr`: multistep word transition relation.
- `Papers.arxiv_2602_15078.LTS.IsBisimulation`: strong bisimulation predicate on an `LTS`.
- `Papers.arxiv_2602_15078.LTS.Bisimilarity`: bisimilarity relation on an `LTS`.
- `Papers.arxiv_2602_15078.HasFresh`: computable fresh-element generator typeclass.
- `Papers.arxiv_2602_15078.HasContext`: canonical single-hole context typeclass with `c[t]`
  notation.
- `Papers.arxiv_2602_15078.Congruence`: congruence relation typeclass extending `IsEquiv` and
  `CovariantClass`.
- `Papers.arxiv_2602_15078.LTS.setImage`: set-level transition image `⋃ s ∈ S, lts.image s μ`.
- `Papers.arxiv_2602_15078.NA` / `Papers.arxiv_2602_15078.DAFinAcc`: nondeterministic and
  deterministic finite-word automata.
- `Papers.arxiv_2602_15078.NA.toDAFinAcc`: powerset (subset) construction from `NA` to
  `DAFinAcc`.
- `Papers.arxiv_2602_15078.toDAFinAcc_language_eq`: language preservation of the subset
  construction (`na.toDAFinAcc.language = na.language`).

## Source correspondence

- Section 2.1 (`example.tex:84–115`): `ReductionSystem` (`example.tex:92–94`), `LTS`
  (`example.tex:97–99`), derived operational predicates, and predecessor reduction system
  `predRS` / `predRS_four_mred_one` (`example.tex:108–115`).
- Section 2.2 (`example.tex:117–129`): `HasFresh` (`example.tex:124–127`), `HasFresh.infinite`,
  `HasFresh.ofInfinite`, `instHasFreshNat`, `instHasFreshString`.
- Section 2.3 (`example.tex:131–147`): `HasContext` and `c[t]` (`example.tex:137–141`),
  `Congruence` (`example.tex:145–147`).
- Section 3 (`example.tex:149–166`): `LTS.setImage` (`example.tex:160–161`), `NA`, `DAFinAcc`,
  `NA.toDAFinAcc`, `toDAFinAcc_language_eq` (`example.tex:164–165`).
-/

public section

namespace Papers.arxiv_2602_15078

universe u v

/-! ## Section 2.1: Abstract Reduction Systems -/

/-- An abstract reduction system over a type of terms, storing a binary single-step reduction
relation `redSet : Set (Term × Term)` exposed as `Red : Term → Term → Prop`. -/
@[ext]
structure ReductionSystem (Term : Type u) where
  /-- The single-step reduction relation as a set of ordered pairs `(t₁, t₂)`. -/
  redSet : Set (Term × Term)

namespace ReductionSystem

variable {Term : Type u}

/-- The single-step reduction relation between terms (`(t₁, t₂) ∈ rs.redSet`). -/
@[expose] def Red (rs : ReductionSystem Term) (t₁ t₂ : Term) : Prop :=
  (t₁, t₂) ∈ rs.redSet

@[grind =]
theorem red_iff_mem_redSet (rs : ReductionSystem Term) (t₁ t₂ : Term) :
    rs.Red t₁ t₂ ↔ (t₁, t₂) ∈ rs.redSet :=
  Iff.rfl

/-- Reflexive-transitive multistep reduction relation derived from `rs.Red`. -/
@[expose] def MRed (rs : ReductionSystem Term) : Term → Term → Prop :=
  Relation.ReflTransGen rs.Red

theorem mred_def (rs : ReductionSystem Term) :
    rs.MRed = Relation.ReflTransGen rs.Red :=
  rfl

@[simp, grind =]
theorem mred_iff (rs : ReductionSystem Term) (t₁ t₂ : Term) :
    rs.MRed t₁ t₂ ↔ Relation.ReflTransGen rs.Red t₁ t₂ :=
  Iff.rfl

@[refl]
theorem MRed.refl (rs : ReductionSystem Term) (t : Term) : rs.MRed t t :=
  Relation.ReflTransGen.refl

theorem MRed.single {rs : ReductionSystem Term} {t₁ t₂ : Term} (h : rs.Red t₁ t₂) :
    rs.MRed t₁ t₂ :=
  Relation.ReflTransGen.single h

theorem MRed.head {rs : ReductionSystem Term} {t₁ t₂ t₃ : Term}
    (h₁ : rs.Red t₁ t₂) (h₂ : rs.MRed t₂ t₃) : rs.MRed t₁ t₃ :=
  Relation.ReflTransGen.head h₁ h₂

theorem MRed.tail {rs : ReductionSystem Term} {t₁ t₂ t₃ : Term}
    (h₁ : rs.MRed t₁ t₂) (h₂ : rs.Red t₂ t₃) : rs.MRed t₁ t₃ :=
  Relation.ReflTransGen.tail h₁ h₂

theorem MRed.trans {rs : ReductionSystem Term} {t₁ t₂ t₃ : Term}
    (h₁ : rs.MRed t₁ t₂) (h₂ : rs.MRed t₂ t₃) : rs.MRed t₁ t₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Composing two single-step reductions in a `calc` block yields a multistep reduction. -/
scoped instance instTransRedRedMRed (rs : ReductionSystem Term) :
    Trans rs.Red rs.Red rs.MRed where
  trans h₁ h₂ := (MRed.single h₁).tail h₂

/-- Composing a single-step reduction with a multistep reduction yields a multistep reduction. -/
scoped instance instTransRedMRedMRed (rs : ReductionSystem Term) :
    Trans rs.Red rs.MRed rs.MRed where
  trans h₁ h₂ := MRed.head h₁ h₂

/-- Composing a multistep reduction with a single-step reduction yields a multistep reduction. -/
scoped instance instTransMRedRedMRed (rs : ReductionSystem Term) :
    Trans rs.MRed rs.Red rs.MRed where
  trans h₁ h₂ := MRed.tail h₁ h₂

/-- Composing two multistep reductions yields a multistep reduction. -/
scoped instance instTransMRedMRedMRed (rs : ReductionSystem Term) :
    Trans rs.MRed rs.MRed rs.MRed where
  trans h₁ h₂ := MRed.trans h₁ h₂

/-- The one-step reduction image of a term `t`. -/
@[expose] def image (rs : ReductionSystem Term) (t : Term) : Set Term :=
  {t' | rs.Red t t'}

theorem image_def (rs : ReductionSystem Term) (t : Term) :
    rs.image t = {t' | rs.Red t t'} :=
  rfl

@[simp, grind =]
theorem mem_image_iff (rs : ReductionSystem Term) (t t' : Term) :
    t' ∈ rs.image t ↔ rs.Red t t' :=
  Iff.rfl

/-- The set of terms reachable from `t` via zero or more reduction steps. -/
@[expose] def reachable (rs : ReductionSystem Term) (t : Term) : Set Term :=
  {t' | rs.MRed t t'}

theorem reachable_def (rs : ReductionSystem Term) (t : Term) :
    rs.reachable t = {t' | rs.MRed t t'} :=
  rfl

@[simp, grind =]
theorem mem_reachable_iff (rs : ReductionSystem Term) (t t' : Term) :
    t' ∈ rs.reachable t ↔ rs.MRed t t' :=
  Iff.rfl

theorem self_mem_reachable (rs : ReductionSystem Term) (t : Term) :
    t ∈ rs.reachable t :=
  MRed.refl rs t

/-- A term `t` is in normal form if it has no outgoing single-step reductions. -/
@[expose] def IsNormalForm (rs : ReductionSystem Term) (t : Term) : Prop :=
  ∀ t', ¬ rs.Red t t'

theorem isNormalForm_def (rs : ReductionSystem Term) (t : Term) :
    rs.IsNormalForm t = ∀ t', ¬ rs.Red t t' :=
  rfl

@[grind =]
theorem isNormalForm_iff (rs : ReductionSystem Term) (t : Term) :
    rs.IsNormalForm t ↔ ∀ t', ¬ rs.Red t t' :=
  Iff.rfl

/-- A term in normal form only reduces (in zero or more steps) to itself. -/
theorem eq_of_isNormalForm_of_mred {rs : ReductionSystem Term} {t₁ t₂ : Term}
    (hnf : rs.IsNormalForm t₁) (h : rs.MRed t₁ t₂) : t₁ = t₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hred _ _ => exact False.elim (hnf _ hred)

/-- Two terms are joinable if they have a common multistep reduct. -/
@[expose] def Joinable (rs : ReductionSystem Term) (t₁ t₂ : Term) : Prop :=
  ∃ t', rs.MRed t₁ t' ∧ rs.MRed t₂ t'

theorem joinable_def (rs : ReductionSystem Term) (t₁ t₂ : Term) :
    rs.Joinable t₁ t₂ = ∃ t', rs.MRed t₁ t' ∧ rs.MRed t₂ t' :=
  rfl

@[grind =]
theorem joinable_iff (rs : ReductionSystem Term) (t₁ t₂ : Term) :
    rs.Joinable t₁ t₂ ↔ ∃ t', rs.MRed t₁ t' ∧ rs.MRed t₂ t' :=
  Iff.rfl

@[refl]
theorem Joinable.refl (rs : ReductionSystem Term) (t : Term) : rs.Joinable t t :=
  ⟨t, MRed.refl rs t, MRed.refl rs t⟩

@[symm]
theorem Joinable.symm {rs : ReductionSystem Term} {t₁ t₂ : Term}
    (h : rs.Joinable t₁ t₂) : rs.Joinable t₂ t₁ := by
  rcases h with ⟨t', h₁, h₂⟩
  exact ⟨t', h₂, h₁⟩

/-- A reduction system is deterministic if each term has at most one single-step reduct. -/
@[expose] def IsDeterministic (rs : ReductionSystem Term) : Prop :=
  ∀ t t₁ t₂, rs.Red t t₁ → rs.Red t t₂ → t₁ = t₂

theorem isDeterministic_def (rs : ReductionSystem Term) :
    rs.IsDeterministic = ∀ t t₁ t₂, rs.Red t t₁ → rs.Red t t₂ → t₁ = t₂ :=
  rfl

theorem isDeterministic_iff (rs : ReductionSystem Term) :
    rs.IsDeterministic ↔ ∀ t t₁ t₂, rs.Red t t₁ → rs.Red t t₂ → t₁ = t₂ :=
  Iff.rfl

/-- A reduction system has the diamond property if any two single-step reductions from a common
source can be joined in a single step from each branch. -/
@[expose] def HasDiamond (rs : ReductionSystem Term) : Prop :=
  ∀ t t₁ t₂, rs.Red t t₁ → rs.Red t t₂ → ∃ t', rs.Red t₁ t' ∧ rs.Red t₂ t'

theorem hasDiamond_def (rs : ReductionSystem Term) :
    rs.HasDiamond =
      ∀ t t₁ t₂, rs.Red t t₁ → rs.Red t t₂ → ∃ t', rs.Red t₁ t' ∧ rs.Red t₂ t' :=
  rfl

theorem hasDiamond_iff (rs : ReductionSystem Term) :
    rs.HasDiamond ↔
      ∀ t t₁ t₂, rs.Red t t₁ → rs.Red t t₂ → ∃ t', rs.Red t₁ t' ∧ rs.Red t₂ t' :=
  Iff.rfl

/-- A reduction system is semi-confluent if a single step and a multistep reduction from a common
source are always joinable. -/
@[expose] def IsSemiConfluent (rs : ReductionSystem Term) : Prop :=
  ∀ t t₁ t₂, rs.Red t t₁ → rs.MRed t t₂ → rs.Joinable t₁ t₂

theorem isSemiConfluent_def (rs : ReductionSystem Term) :
    rs.IsSemiConfluent = ∀ t t₁ t₂, rs.Red t t₁ → rs.MRed t t₂ → rs.Joinable t₁ t₂ :=
  rfl

theorem isSemiConfluent_iff (rs : ReductionSystem Term) :
    rs.IsSemiConfluent ↔ ∀ t t₁ t₂, rs.Red t t₁ → rs.MRed t t₂ → rs.Joinable t₁ t₂ :=
  Iff.rfl

/-- A reduction system is confluent (Church-Rosser) if any two multistep reductions from a common
source are joinable. -/
@[expose] def IsConfluent (rs : ReductionSystem Term) : Prop :=
  ∀ t t₁ t₂, rs.MRed t t₁ → rs.MRed t t₂ → rs.Joinable t₁ t₂

theorem isConfluent_def (rs : ReductionSystem Term) :
    rs.IsConfluent = ∀ t t₁ t₂, rs.MRed t t₁ → rs.MRed t t₂ → rs.Joinable t₁ t₂ :=
  rfl

theorem isConfluent_iff (rs : ReductionSystem Term) :
    rs.IsConfluent ↔ ∀ t t₁ t₂, rs.MRed t t₁ → rs.MRed t t₂ → rs.Joinable t₁ t₂ :=
  Iff.rfl

/-- Semi-confluence is equivalent to full confluence. -/
theorem isSemiConfluent_iff_isConfluent (rs : ReductionSystem Term) :
    rs.IsSemiConfluent ↔ rs.IsConfluent := by
  constructor
  · intro hsemi t t₁ t₂ h₁ h₂
    induction h₁ using Relation.ReflTransGen.head_induction_on generalizing t₂ with
    | refl => exact ⟨t₂, h₂, MRed.refl rs t₂⟩
    | head hab hbt₁ ih =>
      rcases hsemi _ _ _ hab h₂ with ⟨u, hbu, ht₂u⟩
      rcases ih _ hbu with ⟨v, ht₁v, huv⟩
      exact ⟨v, ht₁v, MRed.trans ht₂u huv⟩
  · intro hconf t t₁ t₂ h₁ h₂
    exact hconf t t₁ t₂ (MRed.single h₁) h₂

/-- Strip lemma: under the diamond property, a single-step reduction and a multistep reduction from
a common source can be closed by a multistep reduction and a single-step reduction. -/
theorem HasDiamond.strip {rs : ReductionSystem Term} (hd : rs.HasDiamond)
    {t t₁ t₂ : Term} (h₁ : rs.Red t t₁) (h₂ : rs.MRed t t₂) :
    ∃ t', rs.MRed t₁ t' ∧ rs.Red t₂ t' := by
  induction h₂ using Relation.ReflTransGen.head_induction_on generalizing t₁ with
  | refl => exact ⟨t₁, MRed.refl rs t₁, h₁⟩
  | head hab hbt₂ ih =>
    rcases hd _ _ _ h₁ hab with ⟨u, ht₁u, hbu⟩
    rcases ih hbu with ⟨t', hut', ht₂t'⟩
    exact ⟨t', MRed.head ht₁u hut', ht₂t'⟩

/-- Every reduction system satisfying the diamond property is confluent. -/
theorem HasDiamond.isConfluent {rs : ReductionSystem Term} (hd : rs.HasDiamond) :
    rs.IsConfluent := by
  rw [← isSemiConfluent_iff_isConfluent]
  intro t t₁ t₂ h₁ h₂
  rcases hd.strip h₁ h₂ with ⟨t', ht₁, ht₂⟩
  exact ⟨t', ht₁, MRed.single ht₂⟩

/-- Every deterministic reduction system is confluent. -/
theorem IsDeterministic.isConfluent {rs : ReductionSystem Term} (hd : rs.IsDeterministic) :
    rs.IsConfluent := by
  rw [← isSemiConfluent_iff_isConfluent]
  intro t t₁ t₂ h₁ h₂
  cases h₂ using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨t₁, MRed.refl rs t₁, MRed.single h₁⟩
  | head hab hbt₂ =>
    obtain rfl := hd _ _ _ h₁ hab
    exact ⟨t₂, hbt₂, MRed.refl rs t₂⟩

/-- A reduction system is locally confluent (weakly Church-Rosser) if any two single-step
reductions from a common source are joinable. -/
@[expose] def IsLocallyConfluent (rs : ReductionSystem Term) : Prop :=
  ∀ t t₁ t₂, rs.Red t t₁ → rs.Red t t₂ → rs.Joinable t₁ t₂

theorem isLocallyConfluent_def (rs : ReductionSystem Term) :
    rs.IsLocallyConfluent = ∀ t t₁ t₂, rs.Red t t₁ → rs.Red t t₂ → rs.Joinable t₁ t₂ :=
  rfl

theorem isLocallyConfluent_iff (rs : ReductionSystem Term) :
    rs.IsLocallyConfluent ↔ ∀ t t₁ t₂, rs.Red t t₁ → rs.Red t t₂ → rs.Joinable t₁ t₂ :=
  Iff.rfl

/-- Every confluent reduction system is locally confluent. -/
theorem IsConfluent.isLocallyConfluent {rs : ReductionSystem Term} (hc : rs.IsConfluent) :
    rs.IsLocallyConfluent :=
  fun t t₁ t₂ h₁ h₂ ↦ hc t t₁ t₂ (MRed.single h₁) (MRed.single h₂)

/-- A reduction system is image-finite (finitely branching) if every term has finitely many
single-step reducts. -/
@[expose] def IsImageFinite (rs : ReductionSystem Term) : Prop :=
  ∀ t, (rs.image t).Finite

theorem isImageFinite_def (rs : ReductionSystem Term) :
    rs.IsImageFinite = ∀ t, (rs.image t).Finite :=
  rfl

theorem isImageFinite_iff (rs : ReductionSystem Term) :
    rs.IsImageFinite ↔ ∀ t, (rs.image t).Finite :=
  Iff.rfl

/-- Every reduction system over a finite term type is image-finite. -/
theorem IsImageFinite.of_finite (rs : ReductionSystem Term) [Finite Term] :
    rs.IsImageFinite :=
  fun t ↦ Set.toFinite (rs.image t)

/-- A reduction system is terminating (strongly normalizing) if the converse of its reduction
relation is well-founded. -/
@[expose] def IsTerminating (rs : ReductionSystem Term) : Prop :=
  WellFounded (fun b a ↦ rs.Red a b)

theorem isTerminating_def (rs : ReductionSystem Term) :
    rs.IsTerminating = WellFounded (fun b a ↦ rs.Red a b) :=
  rfl

theorem isTerminating_iff (rs : ReductionSystem Term) :
    rs.IsTerminating ↔ WellFounded (fun b a ↦ rs.Red a b) :=
  Iff.rfl

end ReductionSystem

open scoped ReductionSystem

/-! ### Predecessor Reduction System Example (Section 2.1) -/

/-- Single-step predecessor reduction on natural numbers: `a` reduces to `b` when `a = b + 1`.
Annotated with `@[reduction_sys "ₙ"]` to generate scoped single-step (`⭢ₙ`) and multistep (`↠ₙ`)
reduction notations. -/
@[reduction_sys "ₙ", expose] def predRed (a b : ℕ) : Prop :=
  a = b + 1

/-- The abstract reduction system on `ℕ` induced by `predRed`. -/
@[expose] def predRS : ReductionSystem ℕ :=
  ⟨{p | predRed p.1 p.2}⟩

@[simp, grind =]
theorem predRS_red_iff (a b : ℕ) : predRS.Red a b ↔ a = b + 1 :=
  Iff.rfl

/-- Composing a single-step `predRed` reduction with a multistep `predRed` reduction yields a
multistep reduction. -/
scoped instance instTransPredRedMRed :
    Trans predRed (Relation.ReflTransGen predRed) (Relation.ReflTransGen predRed) where
  trans h₁ h₂ := Relation.ReflTransGen.head h₁ h₂

@[grind .]
private theorem predRed_mred_succ {b c : ℕ} (h : b ↠ₙ c) : (b + 1) ↠ₙ c :=
  Relation.ReflTransGen.head rfl h

/-- Example multistep reduction from `4` to `1` via a `calc` chain using the `@[reduction_sys "ₙ"]`
notations (`⭢ₙ`, `↠ₙ`) and `grind`. -/
theorem predRS_four_mred_one : predRS.MRed 4 1 := by
  calc
    4 ⭢ₙ 3 := rfl
    _ ↠ₙ 1 := by grind

/-- Zero is a normal form in `predRS`. -/
theorem predRS_isNormalForm_zero : predRS.IsNormalForm 0 := by
  intro t' h
  change 0 = t' + 1 at h
  omega

/-- The predecessor reduction system `predRS` is deterministic. -/
theorem predRS_isDeterministic : predRS.IsDeterministic := by
  intro t t₁ t₂ h₁ h₂
  change t = t₁ + 1 at h₁
  change t = t₂ + 1 at h₂
  omega

/-- The predecessor reduction system `predRS` is confluent. -/
theorem predRS_isConfluent : predRS.IsConfluent :=
  predRS_isDeterministic.isConfluent

/-- The predecessor reduction system `predRS` is image-finite. -/
theorem predRS_isImageFinite : predRS.IsImageFinite := by
  intro t
  rcases t with _ | n
  · convert Set.finite_empty
    ext x
    simp
  · convert Set.finite_singleton n
    ext x
    simp
    omega

/-- The predecessor reduction system `predRS` is terminating. -/
theorem predRS_isTerminating : predRS.IsTerminating := by
  refine Subrelation.wf (r := (· < ·)) (fun {b a} h ↦ ?_) wellFounded_lt
  change a = b + 1 at h
  omega

/-- Because `1` reduces to the normal form `0`, `predRS` does not satisfy the strict one-step
diamond property `HasDiamond` (illustrating that `IsConfluent` is strictly weaker than
`HasDiamond`). -/
theorem predRS_not_hasDiamond : ¬ predRS.HasDiamond := by
  intro hd
  rcases hd 1 0 0 rfl rfl with ⟨t', h0, _⟩
  exact predRS_isNormalForm_zero t' h0

/-- The successor reduction system on `ℕ` (`a` reduces to `a + 1`), used to witness `HasDiamond`. -/
@[expose] def succRS : ReductionSystem ℕ where
  redSet := {p | p.2 = p.1 + 1}

/-- The successor reduction system `succRS` satisfies the strict one-step diamond property. -/
theorem succRS_hasDiamond : succRS.HasDiamond := by
  intro t t₁ t₂ h₁ h₂
  change t₁ = t + 1 at h₁
  change t₂ = t + 1 at h₂
  subst h₁ h₂
  exact ⟨t + 2, rfl, rfl⟩

/-- Confluence of `succRS` deduced directly from `HasDiamond.isConfluent`. -/
theorem succRS_isConfluent : succRS.IsConfluent :=
  succRS_hasDiamond.isConfluent

/-! ## Section 2.1: Labelled Transition Systems and Bisimilarity -/

/-- A labelled transition system over states of type `State` and transition labels of type `Label`,
storing a ternary transition relation `trSet : Set (State × Label × State)` exposed as
`Tr : State → Label → State → Prop`. -/
@[ext]
structure LTS (State : Type u) (Label : Type v) where
  /-- The labelled transition relation as a set of triples `(s, μ, s')`. -/
  trSet : Set (State × Label × State)

namespace LTS

variable {State : Type u} {Label : Type v}

/-- The labelled transition relation `s -μ→ s'` (`(s, μ, s') ∈ lts.trSet`). -/
@[expose] def Tr (lts : LTS State Label) (s : State) (μ : Label) (s' : State) : Prop :=
  (s, μ, s') ∈ lts.trSet

@[grind =]
theorem tr_iff_mem_trSet (lts : LTS State Label) (s : State) (μ : Label) (s' : State) :
    lts.Tr s μ s' ↔ (s, μ, s') ∈ lts.trSet :=
  Iff.rfl

/-- Multistep word transitions `s -w↠ s'` in a labelled transition system `lts`. -/
inductive MTr (lts : LTS State Label) : State → List Label → State → Prop where
  | refl (s : State) : lts.MTr s [] s
  | step {s s' s'' : State} {μ : Label} {w : List Label} :
      lts.Tr s μ s' → lts.MTr s' w s'' → lts.MTr s (μ :: w) s''

@[simp, grind =]
theorem mtr_nil_iff (lts : LTS State Label) (s s' : State) :
    lts.MTr s [] s' ↔ s' = s := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact MTr.refl s'

@[grind =]
theorem mtr_cons_iff (lts : LTS State Label) (s s'' : State) (μ : Label) (w : List Label) :
    lts.MTr s (μ :: w) s'' ↔ ∃ s', lts.Tr s μ s' ∧ lts.MTr s' w s'' := by
  constructor
  · intro h
    cases h with
    | step htr hmtr => exact ⟨_, htr, hmtr⟩
  · rintro ⟨s', htr, hmtr⟩
    exact MTr.step htr hmtr

/-- A single transition `s -μ→ s'` induces a singleton word transition `s -[μ]↠ s'`. -/
theorem MTr.single {lts : LTS State Label} {s s' : State} {μ : Label}
    (h : lts.Tr s μ s') : lts.MTr s [μ] s' :=
  MTr.step h (MTr.refl s')

@[grind =]
theorem mtr_singleton_iff (lts : LTS State Label) (s s' : State) (μ : Label) :
    lts.MTr s [μ] s' ↔ lts.Tr s μ s' := by
  simp [mtr_cons_iff]

/-- Concatenation of multistep word transitions. -/
theorem MTr.append {lts : LTS State Label} {s₁ s₂ s₃ : State} {w₁ w₂ : List Label}
    (h₁ : lts.MTr s₁ w₁ s₂) (h₂ : lts.MTr s₂ w₂ s₃) :
    lts.MTr s₁ (w₁ ++ w₂) s₃ := by
  induction h₁ with
  | refl => exact h₂
  | step htr _ ih => exact MTr.step htr (ih h₂)

@[grind =]
theorem mtr_append_iff (lts : LTS State Label) (s₁ s₃ : State) (w₁ w₂ : List Label) :
    lts.MTr s₁ (w₁ ++ w₂) s₃ ↔ ∃ s₂, lts.MTr s₁ w₁ s₂ ∧ lts.MTr s₂ w₂ s₃ := by
  induction w₁ generalizing s₁ with
  | nil => simp
  | cons μ w₁ ih =>
    simp only [List.cons_append, mtr_cons_iff, ih]
    constructor
    · rintro ⟨s', htr, s₂, h₁, h₂⟩
      exact ⟨s₂, ⟨s', htr, h₁⟩, h₂⟩
    · rintro ⟨s₂, ⟨s', htr, h₁⟩, h₂⟩
      exact ⟨s', htr, s₂, h₁, h₂⟩

/-- The image of a state `s` under transition label `μ`. -/
@[expose] def image (lts : LTS State Label) (s : State) (μ : Label) : Set State :=
  {s' | lts.Tr s μ s'}

theorem image_def (lts : LTS State Label) (s : State) (μ : Label) :
    lts.image s μ = {s' | lts.Tr s μ s'} :=
  rfl

@[simp, grind =]
theorem mem_image_iff (lts : LTS State Label) (s : State) (μ : Label) (s' : State) :
    s' ∈ lts.image s μ ↔ lts.Tr s μ s' :=
  Iff.rfl

/-- The set of states reachable from `s` along any finite sequence of transition labels. -/
@[expose] def reachable (lts : LTS State Label) (s : State) : Set State :=
  {s' | ∃ w, lts.MTr s w s'}

theorem reachable_def (lts : LTS State Label) (s : State) :
    lts.reachable s = {s' | ∃ w, lts.MTr s w s'} :=
  rfl

@[grind =]
theorem mem_reachable_iff (lts : LTS State Label) (s s' : State) :
    s' ∈ lts.reachable s ↔ ∃ w, lts.MTr s w s' :=
  Iff.rfl

theorem self_mem_reachable (lts : LTS State Label) (s : State) :
    s ∈ lts.reachable s :=
  ⟨[], MTr.refl s⟩

/-- A labelled transition system is image-finite if every state and label have finitely many
target states. -/
@[expose] def IsImageFinite (lts : LTS State Label) : Prop :=
  ∀ s μ, (lts.image s μ).Finite

theorem isImageFinite_def (lts : LTS State Label) :
    lts.IsImageFinite = ∀ s μ, (lts.image s μ).Finite :=
  rfl

theorem isImageFinite_iff (lts : LTS State Label) :
    lts.IsImageFinite ↔ ∀ s μ, (lts.image s μ).Finite :=
  Iff.rfl

/-- Every labelled transition system over a finite state space is image-finite. -/
theorem IsImageFinite.of_finite (lts : LTS State Label) [Finite State] :
    lts.IsImageFinite :=
  fun s μ ↦ Set.toFinite (lts.image s μ)

/-- A labelled transition system is deterministic if each state and label have at most one
target state. -/
@[expose] def IsDeterministic (lts : LTS State Label) : Prop :=
  ∀ s μ s₁ s₂, lts.Tr s μ s₁ → lts.Tr s μ s₂ → s₁ = s₂

theorem isDeterministic_def (lts : LTS State Label) :
    lts.IsDeterministic = ∀ s μ s₁ s₂, lts.Tr s μ s₁ → lts.Tr s μ s₂ → s₁ = s₂ :=
  rfl

theorem isDeterministic_iff (lts : LTS State Label) :
    lts.IsDeterministic ↔ ∀ s μ s₁ s₂, lts.Tr s μ s₁ → lts.Tr s μ s₂ → s₁ = s₂ :=
  Iff.rfl

/-- In a deterministic LTS, multistep transitions over a given word have unique target states. -/
theorem IsDeterministic.mtr_unique {lts : LTS State Label} (hd : lts.IsDeterministic)
    {s s₁ s₂ : State} {w : List Label}
    (h₁ : lts.MTr s w s₁) (h₂ : lts.MTr s w s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | refl =>
    rw [mtr_nil_iff] at h₂
    exact h₂.symm
  | step htr₁ _ ih =>
    rw [mtr_cons_iff] at h₂
    rcases h₂ with ⟨s', htr₂, hmtr₂⟩
    obtain rfl := hd _ _ _ _ htr₁ htr₂
    exact ih hmtr₂

/-- A binary relation `r` on states is a strong bisimulation if related states can match each
other's transitions into related target states in both directions. -/
@[expose] def IsBisimulation (lts : LTS State Label) (r : State → State → Prop) : Prop :=
  ∀ s₁ s₂, r s₁ s₂ →
    (∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.Tr s₂ μ s₂' ∧ r s₁' s₂') ∧
    (∀ μ s₂', lts.Tr s₂ μ s₂' → ∃ s₁', lts.Tr s₁ μ s₁' ∧ r s₁' s₂')

theorem isBisimulation_def (lts : LTS State Label) (r : State → State → Prop) :
    lts.IsBisimulation r =
      ∀ s₁ s₂, r s₁ s₂ →
        (∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.Tr s₂ μ s₂' ∧ r s₁' s₂') ∧
        (∀ μ s₂', lts.Tr s₂ μ s₂' → ∃ s₁', lts.Tr s₁ μ s₁' ∧ r s₁' s₂') :=
  rfl

@[grind =]
theorem isBisimulation_iff (lts : LTS State Label) (r : State → State → Prop) :
    lts.IsBisimulation r ↔
      ∀ s₁ s₂, r s₁ s₂ →
        (∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.Tr s₂ μ s₂' ∧ r s₁' s₂') ∧
        (∀ μ s₂', lts.Tr s₂ μ s₂' → ∃ s₁', lts.Tr s₁ μ s₁' ∧ r s₁' s₂') :=
  Iff.rfl

theorem IsBisimulation.step_left {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) {s₁ s₂ s₁' : State} {μ : Label}
    (hr : r s₁ s₂) (htr : lts.Tr s₁ μ s₁') :
    ∃ s₂', lts.Tr s₂ μ s₂' ∧ r s₁' s₂' :=
  (hb s₁ s₂ hr).1 μ s₁' htr

theorem IsBisimulation.step_right {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) {s₁ s₂ s₂' : State} {μ : Label}
    (hr : r s₁ s₂) (htr : lts.Tr s₂ μ s₂') :
    ∃ s₁', lts.Tr s₁ μ s₁' ∧ r s₁' s₂' :=
  (hb s₁ s₂ hr).2 μ s₂' htr

/-- The equality relation on states is a bisimulation. -/
theorem isBisimulation_eq (lts : LTS State Label) :
    lts.IsBisimulation (· = ·) := by
  intro s₁ s₂ h
  subst h
  exact ⟨fun μ s₁' htr ↦ ⟨s₁', htr, rfl⟩, fun μ s₂' htr ↦ ⟨s₂', htr, rfl⟩⟩

/-- The converse of a bisimulation is a bisimulation. -/
theorem IsBisimulation.inv {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) :
    lts.IsBisimulation (fun s₁ s₂ ↦ r s₂ s₁) := by
  intro s₁ s₂ hr
  exact ⟨(hb s₂ s₁ hr).2, (hb s₂ s₁ hr).1⟩

/-- The relational composition of two bisimulations is a bisimulation. -/
theorem IsBisimulation.comp {lts : LTS State Label} {r₁ r₂ : State → State → Prop}
    (hb₁ : lts.IsBisimulation r₁) (hb₂ : lts.IsBisimulation r₂) :
    lts.IsBisimulation (fun s₁ s₃ ↦ ∃ s₂, r₁ s₁ s₂ ∧ r₂ s₂ s₃) := by
  rintro s₁ s₃ ⟨s₂, hr₁, hr₂⟩
  constructor
  · intro μ s₁' htr₁
    rcases hb₁.step_left hr₁ htr₁ with ⟨s₂', htr₂, hr₁'⟩
    rcases hb₂.step_left hr₂ htr₂ with ⟨s₃', htr₃, hr₂'⟩
    exact ⟨s₃', htr₃, s₂', hr₁', hr₂'⟩
  · intro μ s₃' htr₃
    rcases hb₂.step_right hr₂ htr₃ with ⟨s₂', htr₂, hr₂'⟩
    rcases hb₁.step_right hr₁ htr₂ with ⟨s₁', htr₁, hr₁'⟩
    exact ⟨s₁', htr₁, s₂', hr₁', hr₂'⟩

/-- Strong bisimilarity on an `LTS`: two states are bisimilar if they are related by some strong
bisimulation. -/
@[expose] def Bisimilarity (lts : LTS State Label) (s₁ s₂ : State) : Prop :=
  ∃ r, lts.IsBisimulation r ∧ r s₁ s₂

theorem bisimilarity_def (lts : LTS State Label) (s₁ s₂ : State) :
    lts.Bisimilarity s₁ s₂ = ∃ r, lts.IsBisimulation r ∧ r s₁ s₂ :=
  rfl

@[grind =]
theorem bisimilarity_iff (lts : LTS State Label) (s₁ s₂ : State) :
    lts.Bisimilarity s₁ s₂ ↔ ∃ r, lts.IsBisimulation r ∧ r s₁ s₂ :=
  Iff.rfl

@[refl]
theorem Bisimilarity.refl (lts : LTS State Label) (s : State) :
    lts.Bisimilarity s s :=
  ⟨(· = ·), lts.isBisimulation_eq, rfl⟩

@[symm]
theorem Bisimilarity.symm {lts : LTS State Label} {s₁ s₂ : State}
    (h : lts.Bisimilarity s₁ s₂) : lts.Bisimilarity s₂ s₁ := by
  rcases h with ⟨r, hb, hr⟩
  exact ⟨fun a b ↦ r b a, hb.inv, hr⟩

theorem Bisimilarity.trans {lts : LTS State Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.Bisimilarity s₁ s₂) (h₂ : lts.Bisimilarity s₂ s₃) :
    lts.Bisimilarity s₁ s₃ := by
  rcases h₁ with ⟨r₁, hb₁, hr₁⟩
  rcases h₂ with ⟨r₂, hb₂, hr₂⟩
  exact ⟨fun a c ↦ ∃ b, r₁ a b ∧ r₂ b c, hb₁.comp hb₂, s₂, hr₁, hr₂⟩

/-- Bisimilarity is an equivalence relation on states. -/
theorem equivalence_bisimilarity (lts : LTS State Label) :
    Equivalence lts.Bisimilarity :=
  ⟨Bisimilarity.refl lts, Bisimilarity.symm, Bisimilarity.trans⟩

scoped instance instIsEquivBisimilarity (lts : LTS State Label) :
    IsEquiv State lts.Bisimilarity where
  refl := Bisimilarity.refl lts
  trans _ _ _ := Bisimilarity.trans
  symm _ _ := Bisimilarity.symm

/-- Bisimilarity is itself a strong bisimulation (the largest bisimulation on `lts`). -/
theorem isBisimulation_bisimilarity (lts : LTS State Label) :
    lts.IsBisimulation lts.Bisimilarity := by
  rintro s₁ s₂ ⟨r, hb, hr⟩
  constructor
  · intro μ s₁' htr
    rcases hb.step_left hr htr with ⟨s₂', htr', hr'⟩
    exact ⟨s₂', htr', r, hb, hr'⟩
  · intro μ s₂' htr
    rcases hb.step_right hr htr with ⟨s₁', htr', hr'⟩
    exact ⟨s₁', htr', r, hb, hr'⟩

theorem Bisimilarity.step_left {lts : LTS State Label} {s₁ s₂ s₁' : State} {μ : Label}
    (h : lts.Bisimilarity s₁ s₂) (htr : lts.Tr s₁ μ s₁') :
    ∃ s₂', lts.Tr s₂ μ s₂' ∧ lts.Bisimilarity s₁' s₂' :=
  lts.isBisimulation_bisimilarity.step_left h htr

theorem Bisimilarity.step_right {lts : LTS State Label} {s₁ s₂ s₂' : State} {μ : Label}
    (h : lts.Bisimilarity s₁ s₂) (htr : lts.Tr s₂ μ s₂') :
    ∃ s₁', lts.Tr s₁ μ s₁' ∧ lts.Bisimilarity s₁' s₂' :=
  lts.isBisimulation_bisimilarity.step_right h htr

end LTS

/-! ## Section 2.2: Computable Definitions (`HasFresh`) -/

/-- A computable counterpart to `Infinite α`: equips `α` with a function `fresh : Finset α → α`
producing an element outside any given finite set `s`. -/
class HasFresh (α : Type u) : Type (u + 1) where
  /-- Returns an element of `α` that is fresh with respect to `s`. -/
  fresh : Finset α → α
  /-- The element returned by `fresh s` is not a member of `s`. -/
  fresh_notMem (s : Finset α) : fresh s ∉ s

@[simp, grind .]
theorem HasFresh.fresh_notMem' {α : Type u} [HasFresh α] (s : Finset α) :
    HasFresh.fresh s ∉ s :=
  HasFresh.fresh_notMem s

/-- Any type equipped with `HasFresh` is infinite. -/
theorem HasFresh.infinite (α : Type u) [HasFresh α] : Infinite α :=
  Infinite.of_not_fintype fun h ↦
    @HasFresh.fresh_notMem α _ (@Finset.univ α h) (@Finset.mem_univ α h _)

/-- Transparent theory bridging: `HasFresh α` provides an `Infinite α` instance. -/
scoped instance instInfiniteOfHasFresh {α : Type u} [HasFresh α] : Infinite α :=
  HasFresh.infinite α

/-- Classical converse bridging: any `[Infinite α]` type admits a noncomputable `HasFresh α`
structure via `Infinite.exists_notMem_finset`. -/
@[expose, instance_reducible]
noncomputable def HasFresh.ofInfinite (α : Type u) [Infinite α] : HasFresh α where
  fresh s := (Infinite.exists_notMem_finset s).choose
  fresh_notMem s := (Infinite.exists_notMem_finset s).choose_spec

/-- Computable `HasFresh` instance for natural numbers, taking one more than the supremum of `s`. -/
scoped instance instHasFreshNat : HasFresh ℕ where
  fresh s := s.sup id + 1
  fresh_notMem s h := by
    have hle : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) h
    omega

/-- Computable `HasFresh` instance for strings, constructing a string strictly longer than all
elements of `s`. -/
scoped instance instHasFreshString : HasFresh String where
  fresh s := String.ofList (List.replicate (s.sup String.length + 1) 'x')
  fresh_notMem s h := by
    have hle := Finset.le_sup (f := String.length) h
    rw [String.length_ofList, List.length_replicate] at hle
    omega

/-! ## Section 2.3: Contexts and Congruences (`HasContext` and `Congruence`) -/

/-- Typeclass equipping a type of terms (`Term : Sort*`) with a canonical type of single-hole
contexts (`Context : Sort*`) and a hole-filling operation `fill`. -/
class HasContext (Term : Sort*) where
  /-- The canonical type of single-hole contexts for `Term`. -/
  Context : Sort*
  /-- Fills the hole of context `c` with term `t`. -/
  fill (c : Context) (t : Term) : Term

/-- Standard notation `c[t]` for filling context `c` with term `t`. -/
scoped notation:100 c:100 "[" t "]" => HasContext.fill c t

/-- A binary relation `r` on a type `α` with canonical contexts `[HasContext α]` is a congruence if
it is an equivalence relation (`IsEquiv α r`) that is preserved by context filling
(`CovariantClass (HasContext.Context α) α HasContext.fill r`). -/
class Congruence (α : Type*) [HasContext α] (r : α → α → Prop) : Prop extends
    IsEquiv α r, CovariantClass (HasContext.Context α) α HasContext.fill r

namespace Congruence

variable {α : Type*} [HasContext α] {r : α → α → Prop} [inst : Congruence α r]

/-- A congruence relation is preserved under filling any context `c`. -/
theorem fill (c : HasContext.Context α) {t₁ t₂ : α} (h : r t₁ t₂) :
    r (c[t₁]) (c[t₂]) :=
  CovariantClass.elim c h

/-- The underlying `Equivalence` structure of a `Congruence`. -/
theorem equivalence : Equivalence r :=
  ⟨inst.refl, fun h ↦ inst.symm _ _ h, fun h₁ h₂ ↦ inst.trans _ _ _ h₁ h₂⟩

end Congruence

/-- `HasContext` accommodates `Prop` terms (`Sort 0`) with `Prop` contexts (`Sort 0`). -/
example : HasContext.{0, 0} True :=
  ⟨True, fun _ t ↦ t⟩

/-- `HasContext` accommodates independent `Term` and `Context` universe levels (`Term : Type 0`,
`Context : Type 1`). -/
example : HasContext.{1, 2} ℕ :=
  ⟨Type, fun _ n ↦ n⟩

/-! ## Section 3: Proof Automation and Automata Subset Construction -/

namespace LTS

variable {State : Type u} {Label : Type v}

/-- The set of all states reachable in one `μ`-transition from any state in `S`. -/
@[expose] def setImage (lts : LTS State Label) (S : Set State) (μ : Label) : Set State :=
  ⋃ s ∈ S, lts.image s μ

theorem setImage_def (lts : LTS State Label) (S : Set State) (μ : Label) :
    lts.setImage S μ = ⋃ s ∈ S, lts.image s μ :=
  rfl

@[grind =]
theorem mem_setImage_iff (lts : LTS State Label) (S : Set State) (μ : Label) (s' : State) :
    s' ∈ lts.setImage S μ ↔ ∃ s ∈ S, lts.Tr s μ s' := by
  simp [setImage]

end LTS

/-- A nondeterministic automaton accepting finite words, extending `LTS State Symbol` with sets of
initial and accepting states. -/
@[ext]
structure NA (State : Type u) (Symbol : Type v) extends LTS State Symbol where
  /-- The set of initial states. -/
  init : Set State
  /-- The set of accepting states. -/
  accept : Set State

namespace NA

variable {State : Type u} {Symbol : Type v}

/-- The language of finite words accepted by a nondeterministic automaton `na`. -/
@[expose] def language (na : NA State Symbol) : Set (List Symbol) :=
  {xs | ∃ s₀ ∈ na.init, ∃ s ∈ na.accept, na.MTr s₀ xs s}

theorem language_def (na : NA State Symbol) :
    na.language = {xs | ∃ s₀ ∈ na.init, ∃ s ∈ na.accept, na.MTr s₀ xs s} :=
  rfl

@[grind =]
theorem mem_language_iff (na : NA State Symbol) (xs : List Symbol) :
    xs ∈ na.language ↔ ∃ s₀ ∈ na.init, ∃ s ∈ na.accept, na.MTr s₀ xs s :=
  by rfl

end NA

/-- A deterministic automaton accepting finite words, equipped with a total transition function
`tr : State → Symbol → State`, an initial state `init`, and a set of accepting states `accept`. -/
@[ext]
structure DAFinAcc (State : Type u) (Symbol : Type v) where
  /-- The deterministic transition function. -/
  tr : State → Symbol → State
  /-- The initial state. -/
  init : State
  /-- The set of accepting states. -/
  accept : Set State

namespace DAFinAcc

variable {State : Type u} {Symbol : Type v}

/-- Multistep deterministic transition function obtained by folding `da.tr` over an input word. -/
@[expose] def mtr (da : DAFinAcc State Symbol) (s : State) (xs : List Symbol) : State :=
  xs.foldl da.tr s

theorem mtr_def (da : DAFinAcc State Symbol) (s : State) (xs : List Symbol) :
    da.mtr s xs = xs.foldl da.tr s :=
  rfl

@[simp, grind =]
theorem mtr_nil (da : DAFinAcc State Symbol) (s : State) :
    da.mtr s [] = s :=
  rfl

@[simp, grind =]
theorem mtr_cons (da : DAFinAcc State Symbol) (s : State) (x : Symbol) (xs : List Symbol) :
    da.mtr s (x :: xs) = da.mtr (da.tr s x) xs :=
  rfl

theorem mtr_append (da : DAFinAcc State Symbol) (s : State) (xs ys : List Symbol) :
    da.mtr s (xs ++ ys) = da.mtr (da.mtr s xs) ys :=
  List.foldl_append (f := da.tr)

/-- The language of finite words accepted by a deterministic automaton `da`. -/
@[expose] def language (da : DAFinAcc State Symbol) : Set (List Symbol) :=
  {xs | da.mtr da.init xs ∈ da.accept}

theorem language_def (da : DAFinAcc State Symbol) :
    da.language = {xs | da.mtr da.init xs ∈ da.accept} :=
  rfl

@[simp, grind =]
theorem mem_language_iff (da : DAFinAcc State Symbol) (xs : List Symbol) :
    xs ∈ da.language ↔ da.mtr da.init xs ∈ da.accept :=
  by rfl

end DAFinAcc

namespace NA

variable {State : Type u} {Symbol : Type v}

/-- Powerset (subset) construction translating a nondeterministic automaton `na` into a
deterministic automaton over `Set State` with transition function `na.setImage`. -/
@[expose] def toDAFinAcc (na : NA State Symbol) : DAFinAcc (Set State) Symbol where
  tr := na.setImage
  init := na.init
  accept := {S | ∃ s ∈ S, s ∈ na.accept}

@[simp, grind =]
theorem toDAFinAcc_tr (na : NA State Symbol) (S : Set State) (x : Symbol) :
    na.toDAFinAcc.tr S x = na.setImage S x :=
  rfl

@[simp, grind =]
theorem toDAFinAcc_init (na : NA State Symbol) :
    na.toDAFinAcc.init = na.init :=
  rfl

@[grind =]
theorem mem_toDAFinAcc_accept_iff (na : NA State Symbol) (S : Set State) :
    S ∈ na.toDAFinAcc.accept ↔ ∃ s ∈ S, s ∈ na.accept :=
  by rfl

/-- A state `s'` belongs to the subset reached by `na.toDAFinAcc` from `S` along `xs` if and only if
`s'` is reachable in `na` along `xs` from some state `s ∈ S`. -/
@[grind =]
theorem mem_toDAFinAcc_mtr_iff {na : NA State Symbol} {S : Set State}
    {xs : List Symbol} {s' : State} :
    s' ∈ na.toDAFinAcc.mtr S xs ↔ ∃ s ∈ S, na.MTr s xs s' := by
  induction xs generalizing S with
  | nil => simp
  | cons x xs ih =>
    simp only [DAFinAcc.mtr_cons, toDAFinAcc_tr, ih, LTS.mem_setImage_iff, LTS.mtr_cons_iff]
    constructor
    · rintro ⟨s₁, ⟨s, hs, htr⟩, hmtr⟩
      exact ⟨s, hs, s₁, htr, hmtr⟩
    · rintro ⟨s, hs, s₁, htr, hmtr⟩
      exact ⟨s₁, ⟨s, hs, htr⟩, hmtr⟩

end NA

/-- Language equivalence of the subset construction: the deterministic powerset automaton
`na.toDAFinAcc` accepts the exact same language as the nondeterministic automaton `na`. -/
theorem toDAFinAcc_language_eq {State : Type u} {Symbol : Type v} {na : NA State Symbol} :
    na.toDAFinAcc.language = na.language := by
  ext xs
  grind

/-! ### Non-Vacuity Witness for `toDAFinAcc_language_eq` -/

/-- A concrete two-state nondeterministic automaton over `Bool` accepting words that end in `true`:
from state `false`, any symbol `b` loops at `false`, while `true` also transitions
nondeterministically to accepting state `true`. -/
@[expose] def endsWithTrueNA : NA Bool Bool where
  trSet := {p | (p.1 = false ∧ p.2.2 = false) ∨ (p.1 = false ∧ p.2.1 = true ∧ p.2.2 = true)}
  init := {false}
  accept := {true}

/-- The word `[false, true]` is accepted by both `endsWithTrueNA` and its subset-constructed DFA. -/
theorem endsWithTrueNA_accepts_false_true :
    [false, true] ∈ endsWithTrueNA.toDAFinAcc.language ∧
      [false, true] ∈ endsWithTrueNA.language := by
  have hmem : [false, true] ∈ endsWithTrueNA.language := by
    refine ⟨false, rfl, true, rfl, ?_⟩
    exact LTS.MTr.step (s' := false) (Or.inl ⟨rfl, rfl⟩)
      (LTS.MTr.step (s' := true) (Or.inr ⟨rfl, rfl, rfl⟩) (LTS.MTr.refl true))
  exact ⟨by rwa [toDAFinAcc_language_eq], hmem⟩

/-- The empty word `[]` is rejected by `endsWithTrueNA`, witnessing that `endsWithTrueNA.language`
is a proper, nonempty subset of `Set.univ`. -/
theorem endsWithTrueNA_rejects_nil :
    [] ∉ endsWithTrueNA.language := by
  rintro ⟨s₀, hs₀, s, hs, hmtr⟩
  change s₀ = false at hs₀
  change s = true at hs
  rw [LTS.mtr_nil_iff] at hmtr
  subst hs₀ hs
  exact Bool.false_ne_true hmtr.symm

end Papers.arxiv_2602_15078
