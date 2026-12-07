module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Hasan Haddadzadeh, "A
   Parametric Theory of Vector Spaces with Applications to Fuzzy Vector Spaces",
   arXiv:2607.20563 (v1), https://arxiv.org/abs/2607.20563. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UnitInterval
public import PaperLib.Logic.ManyValued.FuzzyNumber
public import PaperLib.Logic.ManyValued.FuzzySet

/-!
# Core Definitions for Parametric Fuzzy Vector Spaces (`arXiv:2607.20563`)

This module introduces the foundational definitions from Sections 2--4 of Daraby and Haddadzadeh
(`arXiv:2607.20563v1`) on canonical `Mathlib` and `PaperLib` carriers:

1. **Level parameters and classical fuzzy concepts (Section 2)**:
   - `posUnitOne` and `posUnitToUnit` embedding the half-open parameter interval `(0, 1]`
     (`Set.Ioc (0 : ℝ) 1`) into `unitInterval = [0, 1]`.
   - `zadehAlphaCut`: $\alpha$-level cuts $[u]_\alpha = \{x : \alpha \le u(x)\}$ for
     $\alpha \in (0, 1]$ on `FuzzySet.LFuzzySet unitInterval X`.
   - `IsFuzzyNumber`, `fuzzyNumberLower`, and `fuzzyNumberUpper`: fuzzy numbers on $\mathbb{R}$
     and their $\alpha$-cut interval endpoints built on `FuzzySet.IsNormalizedMembership`,
     `FuzzySet.IsConvexFuzzySet`, `UpperSemicontinuous`, and `FuzzySet.fuzzySupport`.
   - `IsLubczonokFuzzySubspace` and `LubczonokFuzzyVectorSpace`: Lubczonok's membership-based
     fuzzy vector spaces $(V, \nu)$ over a field $\mathbb{k}$.
   - `IsSubspaceFiltration` and `IsExhaustiveSubspaceFiltration`: decreasing subspace filtrations
     $\{V_\alpha\}_{\alpha \in (0,1]}$ and exhaustive filtrations.
2. **Parametric fuzzy vectors and fuzzy labelings (Section 3)**:
   - `FuzzyVector`: parameterized family $\widetilde{x} = \{x_\alpha\}_{\alpha \in (0,1]}$ in $V$
     normalized at $\alpha = 1$ by its underlying crisp vector $x = x_1$.
   - `FuzzyLabeling`: mapping $\mu : (0, 1] \times X \to V$ on a subspace $X \le V$ satisfying
     $\mu(1, x) = x$, together with level subspaces $X_\alpha$, tail subspaces
     $\widetilde{X}_\alpha$, and monotone reparameterizations.
   - `FuzzyVector.inducedMembership`: the Zadeh membership function $\mu_{\widetilde{x}} : V \to
     [0, 1]$ induced by a fuzzy vector $\widetilde{x}$.
3. **Structural invariants and induced Lubczonok membership (Section 4)**:
   - `FuzzyLabeling.dimensionProfile`: the dimension profile
     $\delta(\alpha) = \dim(\widetilde{X}_\alpha)$ on finite-dimensional ambient vector spaces.
   - `FuzzyLabeling.inducedLubczonok`: the persistence membership function
     $\nu(v) = \sup\{\alpha \in (0, 1] : v \in \widetilde{X}_\alpha\}$ induced by the tail-space
     filtration.

## Main declarations

- `posUnitOne`, `posUnitToUnit`, `sSupPosUnit`.
- `zadehAlphaCut`, `IsFuzzyNumber`, `fuzzyNumberLower`, `fuzzyNumberUpper`.
- `IsLubczonokFuzzySubspace`, `LubczonokFuzzyVectorSpace`,
  `LubczonokFuzzyVectorSpace.levelSubspace`, `LubczonokFuzzyVectorSpace.posLevelSubspace`.
- `IsSubspaceFiltration`, `IsExhaustiveSubspaceFiltration`.
- `FuzzyVector`, `FuzzyVector.tailFamily`, `FuzzyVector.tailSet`, `FuzzyVector.supportSet`,
  `FuzzyVector.vectorTailSubspace`, `FuzzyVector.inducedMembership`.
- `FuzzyLabeling`, `FuzzyLabeling.fuzzyVectorOf`, `FuzzyLabeling.levelSubspace`,
  `FuzzyLabeling.tailSubspace`, `FuzzyLabeling.reparam`.
- `FuzzyLabeling.dimensionProfile`, `FuzzyLabeling.inducedLubczonok`.

## Source correspondence

Corresponds to `FUZZY_VECTOR.tex`:
- Section 2 (`Definition 2.1`, `Definition 2.2`, `Definition 2.3`, `Definition 2.4`, lines 79--139).
- Section 3 (`Definition 3.1`, `Remark 3.2`, lines 143--237).
- Section 4 (`Proposition 4.1` setup, `Definition 4.1`, lines 719--735, 1004--1024).
-/

public section

namespace Papers.arxiv_2607_20563

open unitInterval

section LevelParameters

/-- The distinguished right endpoint `1` in the half-open parameter interval `(0, 1]`. -/
@[expose] def posUnitOne : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩

/-- The real value of `posUnitOne` is `1`. -/
@[simp, grind =] lemma val_posUnitOne : (posUnitOne : ℝ) = 1 := rfl

/-- Every level parameter `α ∈ (0, 1]` satisfies `α ≤ posUnitOne`. -/
lemma le_posUnitOne (α : Set.Ioc (0 : ℝ) 1) : α ≤ posUnitOne := α.2.2

/-- Strict positivity of the real coercion of any `α ∈ (0, 1]`. -/
lemma pos_val_posUnit (α : Set.Ioc (0 : ℝ) 1) : (0 : ℝ) < α := α.2.1

/-- Upper bound `≤ 1` on the real coercion of any `α ∈ (0, 1]`. -/
lemma val_posUnit_le_one (α : Set.Ioc (0 : ℝ) 1) : (α : ℝ) ≤ 1 := α.2.2

/-- Canonical order embedding of `(0, 1]` (`Set.Ioc (0 : ℝ) 1`) into `unitInterval = [0, 1]`. -/
@[expose] def posUnitToUnit (α : Set.Ioc (0 : ℝ) 1) : unitInterval :=
  ⟨α.1, le_of_lt α.2.1, α.2.2⟩

/-- Real coercion of `posUnitToUnit α`. -/
@[simp, grind =] lemma val_posUnitToUnit (α : Set.Ioc (0 : ℝ) 1) :
    (posUnitToUnit α : ℝ) = α := rfl

/-- `posUnitToUnit` maps `posUnitOne` to `1 : unitInterval`. -/
@[simp, grind =] lemma posUnitToUnit_posUnitOne : posUnitToUnit posUnitOne = 1 := rfl

/-- `posUnitToUnit` is strictly monotone. -/
lemma posUnitToUnit_strictMono : StrictMono posUnitToUnit := fun _ _ h ↦ h

/-- `posUnitToUnit` is injective. -/
lemma posUnitToUnit_injective : Function.Injective posUnitToUnit :=
  posUnitToUnit_strictMono.injective

/-- Order comparison for `posUnitToUnit`. -/
@[simp, grind =] lemma posUnitToUnit_le_iff {α β : Set.Ioc (0 : ℝ) 1} :
    posUnitToUnit α ≤ posUnitToUnit β ↔ α ≤ β := Iff.rfl

/-- Strict order comparison for `posUnitToUnit`. -/
@[simp, grind =] lemma posUnitToUnit_lt_iff {α β : Set.Ioc (0 : ℝ) 1} :
    posUnitToUnit α < posUnitToUnit β ↔ α < β := Iff.rfl

/-- The image of any subset `S ⊆ (0, 1]` in `ℝ` is bounded above by `1`. -/
lemma bddAbove_val_image_posUnit (S : Set (Set.Ioc (0 : ℝ) 1)) :
    BddAbove ((Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) '' S) :=
  ⟨1, by rintro _ ⟨α, _, rfl⟩; exact α.2.2⟩

/-- Supremum of a subset `S ⊆ (0, 1]` as an element of `unitInterval = [0, 1]`, defaulting to `0`
when `S` is empty. -/
@[expose] noncomputable def sSupPosUnit (S : Set (Set.Ioc (0 : ℝ) 1)) : unitInterval :=
  ⟨sSup ((Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) '' S),
    by
      rcases S.eq_empty_or_nonempty with rfl | ⟨α, hα⟩
      · simp
      · exact le_trans (le_of_lt α.2.1)
          (le_csSup (bddAbove_val_image_posUnit S) ⟨α, hα, rfl⟩),
    by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      · exact csSup_le (hne.image _) (by rintro _ ⟨α, _, rfl⟩; exact α.2.2)⟩

/-- Real coercion of `sSupPosUnit S`. -/
@[simp, grind =] lemma val_sSupPosUnit (S : Set (Set.Ioc (0 : ℝ) 1)) :
    (sSupPosUnit S : ℝ) = sSup ((Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) '' S) := rfl

/-- When `S` is empty, `sSupPosUnit S = 0`. -/
@[simp, grind =] lemma sSupPosUnit_empty : sSupPosUnit (∅ : Set (Set.Ioc (0 : ℝ) 1)) = 0 := by
  ext; simp

/-- Every `α ∈ S` satisfies `posUnitToUnit α ≤ sSupPosUnit S`. -/
lemma posUnitToUnit_le_sSupPosUnit {S : Set (Set.Ioc (0 : ℝ) 1)} {α : Set.Ioc (0 : ℝ) 1}
    (hα : α ∈ S) : posUnitToUnit α ≤ sSupPosUnit S :=
  le_csSup (bddAbove_val_image_posUnit S) ⟨α, hα, rfl⟩

/-- If `S` is nonempty and every `α ∈ S` has `(α : ℝ) ≤ c`, then `(sSupPosUnit S : ℝ) ≤ c`. -/
lemma val_sSupPosUnit_le {S : Set (Set.Ioc (0 : ℝ) 1)} (hne : S.Nonempty) {c : ℝ}
    (hc : ∀ α ∈ S, (α : ℝ) ≤ c) : (sSupPosUnit S : ℝ) ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨α, hα, rfl⟩; exact hc α hα)

/-- Monotonicity of `sSupPosUnit`. -/
lemma sSupPosUnit_mono {S T : Set (Set.Ioc (0 : ℝ) 1)} (hST : S ⊆ T) :
    sSupPosUnit S ≤ sSupPosUnit T := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact val_sSupPosUnit_le hne fun α hα ↦ posUnitToUnit_le_sSupPosUnit (hST hα)

/-- If `posUnitOne ∈ S`, then `sSupPosUnit S = 1`. -/
lemma sSupPosUnit_eq_one_of_posUnitOne_mem {S : Set (Set.Ioc (0 : ℝ) 1)}
    (h : posUnitOne ∈ S) : sSupPosUnit S = 1 :=
  le_antisymm unitInterval.le_one' (posUnitToUnit_le_sSupPosUnit h)

end LevelParameters

section Preliminaries

/-- The Zadeh $\alpha$-cut `[u]_α = {x : X | α ≤ u x}` of a `[0, 1]`-valued fuzzy set
`u : FuzzySet.LFuzzySet unitInterval X` at level `α ∈ (0, 1]`. -/
@[expose] def zadehAlphaCut {X : Type*} (u : FuzzySet.LFuzzySet unitInterval X)
    (α : Set.Ioc (0 : ℝ) 1) : Set X :=
  u.weakCut (posUnitToUnit α)

/-- Definitional unfolding of `zadehAlphaCut`. -/
lemma zadehAlphaCut_def {X : Type*} (u : FuzzySet.LFuzzySet unitInterval X)
    (α : Set.Ioc (0 : ℝ) 1) :
    zadehAlphaCut u α = {x : X | posUnitToUnit α ≤ u x} := rfl

/-- Membership characterization for `zadehAlphaCut`. -/
@[simp, grind =] lemma mem_zadehAlphaCut_iff {X : Type*} {u : FuzzySet.LFuzzySet unitInterval X}
    {α : Set.Ioc (0 : ℝ) 1} {x : X} :
    x ∈ zadehAlphaCut u α ↔ posUnitToUnit α ≤ u x := Iff.rfl

/-- Real-valued membership characterization for `zadehAlphaCut`. -/
lemma mem_zadehAlphaCut_real_iff {X : Type*} {u : FuzzySet.LFuzzySet unitInterval X}
    {α : Set.Ioc (0 : ℝ) 1} {x : X} :
    x ∈ zadehAlphaCut u α ↔ (α : ℝ) ≤ (u x : ℝ) := Iff.rfl

/-- Zadeh $\alpha$-cuts are antitone in `α ∈ (0, 1]`. -/
theorem zadehAlphaCut_antitone {X : Type*} (u : FuzzySet.LFuzzySet unitInterval X) :
    Antitone (zadehAlphaCut u) :=
  fun _ _ hle _ hx ↦ u.weakCut_antitone (posUnitToUnit_strictMono.monotone hle) hx

/-- A `[0, 1]`-valued fuzzy set `u : FuzzySet.LFuzzySet unitInterval ℝ` is a *fuzzy number* if it
is normalized, fuzzy convex, upper semicontinuous, and has compact support closure. -/
@[expose] def IsFuzzyNumber (u : FuzzySet.LFuzzySet unitInterval ℝ) : Prop :=
  FuzzySet.IsNormalizedMembership (fun x ↦ (u x : ℝ)) Set.univ ∧
    FuzzySet.IsConvexFuzzySet (fun x ↦ (u x : ℝ)) Set.univ ∧
    UpperSemicontinuous (fun x ↦ (u x : ℝ)) ∧
    IsCompact (closure (FuzzySet.fuzzySupport (fun x ↦ (u x : ℝ)) Set.univ))

/-- Definitional unfolding of `IsFuzzyNumber`. -/
lemma isFuzzyNumber_def (u : FuzzySet.LFuzzySet unitInterval ℝ) :
    IsFuzzyNumber u ↔
      FuzzySet.IsNormalizedMembership (fun x ↦ (u x : ℝ)) Set.univ ∧
        FuzzySet.IsConvexFuzzySet (fun x ↦ (u x : ℝ)) Set.univ ∧
        UpperSemicontinuous (fun x ↦ (u x : ℝ)) ∧
        IsCompact (closure (FuzzySet.fuzzySupport (fun x ↦ (u x : ℝ)) Set.univ)) := Iff.rfl

/-- Lower $\alpha$-cut endpoint `u̲(α) = inf [u]_α` of a fuzzy set `u` on `ℝ`. -/
@[expose] noncomputable def fuzzyNumberLower (u : FuzzySet.LFuzzySet unitInterval ℝ)
    (α : Set.Ioc (0 : ℝ) 1) : ℝ :=
  FuzzySet.lowerBound id (zadehAlphaCut u α)

/-- Evaluation formula for `fuzzyNumberLower`. -/
@[simp, grind =] lemma fuzzyNumberLower_apply (u : FuzzySet.LFuzzySet unitInterval ℝ)
    (α : Set.Ioc (0 : ℝ) 1) :
    fuzzyNumberLower u α = sInf (id '' zadehAlphaCut u α) := rfl

/-- Upper $\alpha$-cut endpoint `ū(α) = sup [u]_α` of a fuzzy set `u` on `ℝ`. -/
@[expose] noncomputable def fuzzyNumberUpper (u : FuzzySet.LFuzzySet unitInterval ℝ)
    (α : Set.Ioc (0 : ℝ) 1) : ℝ :=
  FuzzySet.upperBound id (zadehAlphaCut u α)

/-- Evaluation formula for `fuzzyNumberUpper`. -/
@[simp, grind =] lemma fuzzyNumberUpper_apply (u : FuzzySet.LFuzzySet unitInterval ℝ)
    (α : Set.Ioc (0 : ℝ) 1) :
    fuzzyNumberUpper u α = sSup (id '' zadehAlphaCut u α) := rfl

/-- A `[0, 1]`-valued fuzzy subset `ν : FuzzySet.LFuzzySet unitInterval V` on a vector space `V`
over a field `𝕜` is a *Lubczonok fuzzy subspace* if `min (ν x) (ν y) ≤ ν (a • x + b • y)` for all
`a, b : 𝕜` and `x, y : V`. -/
@[expose] def IsLubczonokFuzzySubspace (𝕜 : Type*) [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] (ν : FuzzySet.LFuzzySet unitInterval V) : Prop :=
  ∀ (a b : 𝕜) (x y : V), min (ν x) (ν y) ≤ ν (a • x + b • y)

/-- Definitional unfolding of `IsLubczonokFuzzySubspace`. -/
@[simp, grind =] lemma isLubczonokFuzzySubspace_iff {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] {ν : FuzzySet.LFuzzySet unitInterval V} :
    IsLubczonokFuzzySubspace 𝕜 ν ↔
      ∀ (a b : 𝕜) (x y : V), min (ν x) (ν y) ≤ ν (a • x + b • y) := Iff.rfl

/-- A bundled Lubczonok fuzzy vector space `(V, ν)` over a field `𝕜`, consisting of a membership
function `toLFuzzySet : FuzzySet.LFuzzySet unitInterval V` closed under linear combinations. -/
@[ext]
structure LubczonokFuzzyVectorSpace (𝕜 : Type*) [Field 𝕜] (V : Type*) [AddCommGroup V]
    [Module 𝕜 V] where
  /-- The underlying `[0, 1]`-valued membership function on `V`. -/
  toLFuzzySet : FuzzySet.LFuzzySet unitInterval V
  /-- Closure under `𝕜`-linear combinations: `min (ν x) (ν y) ≤ ν (a • x + b • y)`. -/
  min_le_linearComb' : ∀ (a b : 𝕜) (x y : V),
    min (toLFuzzySet x) (toLFuzzySet y) ≤ toLFuzzySet (a • x + b • y)

namespace LubczonokFuzzyVectorSpace

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Coercion of a `LubczonokFuzzyVectorSpace 𝕜 V` to its membership function `V → unitInterval`. -/
instance instCoeFun : CoeFun (LubczonokFuzzyVectorSpace 𝕜 V) (fun _ ↦ V → unitInterval) where
  coe E := E.toLFuzzySet

/-- Pointwise evaluation of a constructed `LubczonokFuzzyVectorSpace.mk`. -/
@[simp] lemma coe_mk (ν : FuzzySet.LFuzzySet unitInterval V)
    (h : ∀ (a b : 𝕜) (x y : V), min (ν x) (ν y) ≤ ν (a • x + b • y)) (v : V) :
    (LubczonokFuzzyVectorSpace.mk ν h : LubczonokFuzzyVectorSpace 𝕜 V) v = ν v := rfl

/-- The underlying `LFuzzySet` of `E` satisfies `IsLubczonokFuzzySubspace 𝕜`. -/
lemma isLubczonokFuzzySubspace (E : LubczonokFuzzyVectorSpace 𝕜 V) :
    IsLubczonokFuzzySubspace 𝕜 E.toLFuzzySet :=
  E.min_le_linearComb'

/-- Linear combination inequality for `LubczonokFuzzyVectorSpace`. -/
lemma min_le_linearComb (E : LubczonokFuzzyVectorSpace 𝕜 V) (a b : 𝕜) (x y : V) :
    min (E x) (E y) ≤ E (a • x + b • y) :=
  E.min_le_linearComb' a b x y

/-- The `α`-level subspace `{v : V | α ≤ E v}` of a Lubczonok fuzzy vector space `E` for any
threshold `α ≤ E 0`. -/
@[expose] def levelSubspace (E : LubczonokFuzzyVectorSpace 𝕜 V) (α : unitInterval)
    (hα : α ≤ E 0) : Submodule 𝕜 V where
  carrier := {v : V | α ≤ E v}
  zero_mem' := hα
  add_mem' {x y} hx hy := by
    change α ≤ E (x + y)
    simpa only [one_smul] using (le_min hx hy).trans (E.min_le_linearComb 1 1 x y)
  smul_mem' c {x} hx := by
    change α ≤ E (c • x)
    simpa only [zero_smul, add_zero] using (le_min hx hα).trans (E.min_le_linearComb c 0 x 0)

/-- Membership characterization for `LubczonokFuzzyVectorSpace.levelSubspace`. -/
@[simp, grind =] lemma mem_levelSubspace {E : LubczonokFuzzyVectorSpace 𝕜 V}
    {α : unitInterval} {hα : α ≤ E 0} {v : V} :
    v ∈ E.levelSubspace α hα ↔ α ≤ E v := Iff.rfl

/-- The `(0, 1]`-indexed level subspace `V_α = {v : V | α ≤ E v}` for `α : Set.Ioc (0 : ℝ) 1`
with `posUnitToUnit α ≤ E 0`. -/
@[expose] def posLevelSubspace (E : LubczonokFuzzyVectorSpace 𝕜 V) (α : Set.Ioc (0 : ℝ) 1)
    (hα : posUnitToUnit α ≤ E 0) : Submodule 𝕜 V :=
  E.levelSubspace (posUnitToUnit α) hα

/-- Membership characterization for `LubczonokFuzzyVectorSpace.posLevelSubspace`. -/
@[simp, grind =] lemma mem_posLevelSubspace {E : LubczonokFuzzyVectorSpace 𝕜 V}
    {α : Set.Ioc (0 : ℝ) 1} {hα : posUnitToUnit α ≤ E 0} {v : V} :
    v ∈ E.posLevelSubspace α hα ↔ posUnitToUnit α ≤ E v := Iff.rfl

end LubczonokFuzzyVectorSpace

/-- A family of submodules `{V_α}_{α ∈ (0, 1]}` is a *filtration* of `V` if `α₁ < α₂` implies
`V_{α₂} ≤ V_{α₁}` (equivalently `Antitone F`). -/
@[expose] def IsSubspaceFiltration {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (F : Set.Ioc (0 : ℝ) 1 → Submodule 𝕜 V) : Prop :=
  Antitone F

/-- Definitional unfolding of `IsSubspaceFiltration`. -/
@[simp, grind =] lemma isSubspaceFiltration_iff {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V]
    [Module 𝕜 V] {F : Set.Ioc (0 : ℝ) 1 → Submodule 𝕜 V} :
    IsSubspaceFiltration F ↔ Antitone F := Iff.rfl

/-- A subspace filtration `{V_α}_{α ∈ (0, 1]}` is *exhaustive* if its union spans `V`
(`⨆ α, F α = ⊤`). -/
@[expose] def IsExhaustiveSubspaceFiltration {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (F : Set.Ioc (0 : ℝ) 1 → Submodule 𝕜 V) : Prop :=
  IsSubspaceFiltration F ∧ (⨆ α : Set.Ioc (0 : ℝ) 1, F α) = ⊤

/-- Definitional unfolding of `IsExhaustiveSubspaceFiltration`. -/
@[simp, grind =] lemma isExhaustiveSubspaceFiltration_iff {𝕜 V : Type*} [Ring 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {F : Set.Ioc (0 : ℝ) 1 → Submodule 𝕜 V} :
    IsExhaustiveSubspaceFiltration F ↔
      IsSubspaceFiltration F ∧ (⨆ α : Set.Ioc (0 : ℝ) 1, F α) = ⊤ := Iff.rfl

end Preliminaries

section ParametricVectors

/-- A *fuzzy vector* `fv = {x_α}_{α ∈ (0, 1]}` in `V` with underlying crisp vector
`crisp = x_1`. -/
@[ext]
structure FuzzyVector (V : Type*) where
  /-- The `α`-level representative `x_α ∈ V` for `α ∈ (0, 1]`. -/
  rep : Set.Ioc (0 : ℝ) 1 → V
  /-- The underlying crisp vector `x = x_1 ∈ V`. -/
  crisp : V
  /-- Normalization condition at `α = 1`: `x_1 = x`. -/
  rep_one : rep posUnitOne = crisp

namespace FuzzyVector

variable {V : Type*}

/-- Coercion of a `FuzzyVector V` to its representative map `(0, 1] → V`. -/
instance instCoeFun : CoeFun (FuzzyVector V) (fun _ ↦ Set.Ioc (0 : ℝ) 1 → V) where
  coe fv := fv.rep

/-- Pointwise evaluation of a constructed `FuzzyVector.mk`. -/
@[simp] lemma coe_mk (f : Set.Ioc (0 : ℝ) 1 → V) (x : V) (h : f posUnitOne = x)
    (α : Set.Ioc (0 : ℝ) 1) :
    (FuzzyVector.mk f x h : FuzzyVector V) α = f α := rfl

/-- Evaluation at `posUnitOne` recovers `crisp`. -/
@[simp, grind =] lemma apply_posUnitOne (fv : FuzzyVector V) : fv posUnitOne = fv.crisp :=
  fv.rep_one

/-- The `α`-level tail fuzzy vector `{x_β}_{β ∈ [α, 1]}` associated with `fv`. -/
@[expose] def tailFamily (fv : FuzzyVector V) (α : Set.Ioc (0 : ℝ) 1) :
    Set.Icc (α : ℝ) 1 → V :=
  fun β ↦ fv ⟨β.1, lt_of_lt_of_le α.2.1 β.2.1, β.2.2⟩

/-- The set of `α`-tail representatives `{x_β : β ∈ [α, 1]}` of a fuzzy vector `fv`. -/
@[expose] def tailSet (fv : FuzzyVector V) (α : Set.Ioc (0 : ℝ) 1) : Set V :=
  {v : V | ∃ β : Set.Ioc (0 : ℝ) 1, α ≤ β ∧ fv β = v}

/-- Membership characterization for `FuzzyVector.tailSet`. -/
@[simp, grind =] lemma mem_tailSet_iff {fv : FuzzyVector V} {α : Set.Ioc (0 : ℝ) 1} {v : V} :
    v ∈ fv.tailSet α ↔ ∃ β : Set.Ioc (0 : ℝ) 1, α ≤ β ∧ fv β = v := Iff.rfl

/-- The range `{x_β : β ∈ (0, 1]}` of a fuzzy vector `fv`. -/
@[expose] def supportSet (fv : FuzzyVector V) : Set V :=
  Set.range fv.rep

/-- Membership characterization for `FuzzyVector.supportSet`. -/
@[simp, grind =] lemma mem_supportSet_iff {fv : FuzzyVector V} {v : V} :
    v ∈ fv.supportSet ↔ ∃ α : Set.Ioc (0 : ℝ) 1, fv α = v := Iff.rfl

/-- `FuzzyVector.tailSet` equals the range of `FuzzyVector.tailFamily`. -/
lemma tailSet_eq_range_tailFamily (fv : FuzzyVector V) (α : Set.Ioc (0 : ℝ) 1) :
    fv.tailSet α = Set.range (fv.tailFamily α) := by
  ext v
  simp only [mem_tailSet_iff, Set.mem_range, tailFamily]
  refine ⟨fun ⟨β, hαβ, hβv⟩ ↦ ⟨⟨β.1, hαβ, β.2.2⟩, hβv⟩, ?_⟩
  rintro ⟨⟨b, hαb, hb1⟩, hbv⟩
  exact ⟨⟨b, lt_of_lt_of_le α.2.1 hαb, hb1⟩, hαb, hbv⟩

/-- The subspace spanned by the `α`-tail representatives `{x_β : β ∈ [α, 1]}` of `fv`. -/
@[expose] def vectorTailSubspace (𝕜 : Type*) [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (fv : FuzzyVector V) (α : Set.Ioc (0 : ℝ) 1) : Submodule 𝕜 V :=
  Submodule.span 𝕜 (fv.tailSet α)

/-- The Zadeh membership function `μ_{fv} : V → [0, 1]` induced by a fuzzy vector `fv`, defined
by `μ_{fv}(y) = sup {β ∈ (0, 1] : x_β = y}` (with `sup ∅ = 0`). -/
@[expose] noncomputable def inducedMembership (fv : FuzzyVector V) :
    FuzzySet.LFuzzySet unitInterval V where
  memGrade y := sSupPosUnit {β : Set.Ioc (0 : ℝ) 1 | fv β = y}

/-- Evaluation formula for `FuzzyVector.inducedMembership`. -/
@[simp, grind =] lemma inducedMembership_apply (fv : FuzzyVector V) (y : V) :
    fv.inducedMembership y = sSupPosUnit {β : Set.Ioc (0 : ℝ) 1 | fv β = y} := rfl

end FuzzyVector

/-- A *fuzzy labeling* on a vector subspace `X` of `V` over a field `𝕜` is a mapping
`μ : (0, 1] × X → V` satisfying `μ(1, x) = x` for all `x ∈ X`. -/
@[ext]
structure FuzzyLabeling {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (X : Submodule 𝕜 V) where
  /-- The labeling map `(α, x) ↦ x_α` from `(0, 1] × X` into `V`. -/
  label : Set.Ioc (0 : ℝ) 1 → X → V
  /-- Normalization at `α = 1`: `μ(1, x) = x` for every `x ∈ X`. -/
  label_one : ∀ x : X, label posUnitOne x = x

namespace FuzzyLabeling

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] {X : Submodule 𝕜 V}

/-- Coercion of a `FuzzyLabeling X` to its underlying map `Set.Ioc (0 : ℝ) 1 → X → V`. -/
instance instCoeFun : CoeFun (FuzzyLabeling X) (fun _ ↦ Set.Ioc (0 : ℝ) 1 → X → V) where
  coe μ := μ.label

/-- Pointwise evaluation of a constructed `FuzzyLabeling.mk`. -/
@[simp] lemma coe_mk (f : Set.Ioc (0 : ℝ) 1 → X → V) (h : ∀ x : X, f posUnitOne x = x)
    (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    (FuzzyLabeling.mk f h : FuzzyLabeling X) α x = f α x := rfl

/-- Normalization at `posUnitOne`: `μ posUnitOne x = x`. -/
@[simp, grind =] lemma apply_posUnitOne (μ : FuzzyLabeling X) (x : X) :
    μ posUnitOne x = x := μ.label_one x

/-- The fuzzy vector `x̃ = {x_α}_{α ∈ (0, 1]}` associated with a crisp vector `x : X` under `μ`. -/
@[expose] def fuzzyVectorOf (μ : FuzzyLabeling X) (x : X) : FuzzyVector V where
  rep α := μ α x
  crisp := x
  rep_one := μ.label_one x

/-- Evaluation of `fuzzyVectorOf` at `α`. -/
@[simp, grind =] lemma fuzzyVectorOf_apply (μ : FuzzyLabeling X) (x : X)
    (α : Set.Ioc (0 : ℝ) 1) :
    μ.fuzzyVectorOf x α = μ α x := rfl

/-- The `α`-level subspace `X_α = span {x_α : x ∈ X}` generated by all `α`-level
representatives. -/
@[expose] def levelSubspace (μ : FuzzyLabeling X) (α : Set.Ioc (0 : ℝ) 1) : Submodule 𝕜 V :=
  Submodule.span 𝕜 (Set.range (μ α))

/-- Definitional unfolding of `FuzzyLabeling.levelSubspace`. -/
lemma levelSubspace_def (μ : FuzzyLabeling X) (α : Set.Ioc (0 : ℝ) 1) :
    μ.levelSubspace α = Submodule.span 𝕜 (Set.range (μ α)) := rfl

/-- The `α`-tail subspace `X̃_α = span {x_β : x ∈ X, β ∈ [α, 1]}` generated by all tail
representatives at levels `β ≥ α`. -/
@[expose] def tailSubspace (μ : FuzzyLabeling X) (α : Set.Ioc (0 : ℝ) 1) : Submodule 𝕜 V :=
  Submodule.span 𝕜 {v : V | ∃ (β : Set.Ioc (0 : ℝ) 1) (x : X), α ≤ β ∧ μ β x = v}

/-- Definitional unfolding of `FuzzyLabeling.tailSubspace`. -/
lemma tailSubspace_def (μ : FuzzyLabeling X) (α : Set.Ioc (0 : ℝ) 1) :
    μ.tailSubspace α =
      Submodule.span 𝕜 {v : V | ∃ (β : Set.Ioc (0 : ℝ) 1) (x : X), α ≤ β ∧ μ β x = v} := rfl

/-- Reparameterization of a fuzzy labeling `μ` along a bijection `g : (0, 1] → (0, 1]` fixing `1`
(`g posUnitOne = posUnitOne`). -/
@[expose] def reparam (μ : FuzzyLabeling X) (g : Set.Ioc (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1)
    (hg : g posUnitOne = posUnitOne) : FuzzyLabeling X where
  label t x := μ (g t) x
  label_one x := by rw [hg, μ.label_one]

/-- Pointwise evaluation of `FuzzyLabeling.reparam`. -/
@[simp, grind =] lemma reparam_apply (μ : FuzzyLabeling X)
    (g : Set.Ioc (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1) (hg : g posUnitOne = posUnitOne)
    (t : Set.Ioc (0 : ℝ) 1) (x : X) :
    μ.reparam g hg t x = μ (g t) x := rfl

/-- The dimension profile `δ(α) = dim(X̃_α)` of a fuzzy labeling `μ`. -/
@[expose] noncomputable def dimensionProfile (μ : FuzzyLabeling X)
    (α : Set.Ioc (0 : ℝ) 1) : ℕ :=
  Module.finrank 𝕜 (μ.tailSubspace α)

/-- Definitional unfolding of `FuzzyLabeling.dimensionProfile`. -/
lemma dimensionProfile_def (μ : FuzzyLabeling X)
    (α : Set.Ioc (0 : ℝ) 1) :
    μ.dimensionProfile α = Module.finrank 𝕜 (μ.tailSubspace α) := rfl

/-- The induced Lubczonok membership function `ν(v) = sup {α ∈ (0, 1] : v ∈ X̃_α}` associated with
the tail-space filtration of `μ`. -/
@[expose] noncomputable def inducedLubczonok (μ : FuzzyLabeling X) :
    FuzzySet.LFuzzySet unitInterval V where
  memGrade v := sSupPosUnit {α : Set.Ioc (0 : ℝ) 1 | v ∈ μ.tailSubspace α}

/-- Evaluation formula for `FuzzyLabeling.inducedLubczonok`. -/
@[simp, grind =] lemma inducedLubczonok_apply (μ : FuzzyLabeling X) (v : V) :
    μ.inducedLubczonok v = sSupPosUnit {α : Set.Ioc (0 : ℝ) 1 | v ∈ μ.tailSubspace α} := rfl

end FuzzyLabeling

end ParametricVectors

end Papers.arxiv_2607_20563
