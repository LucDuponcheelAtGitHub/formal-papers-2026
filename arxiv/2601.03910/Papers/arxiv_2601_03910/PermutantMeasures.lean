module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Conti, Patrizio Frosini, Nicola
   Quercioli, "An Algebraic Representation Theorem for Linear GENEOs in Machine Learning",
   arXiv:2601.03910 (v1), https://arxiv.org/abs/2601.03910. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03910.Preliminaries
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Generalized $T$-Permutant Measures and Associated Linear GEOs

Formalization of generalized $T$-permutant signed measures, the associated operator $F_\mu$,
Proposition `\ref{prop:GEOperm}`, and Examples `\ref{newexample1}` and `\ref{newexample2}` from
Section 3 of Francesco Conti, Patrizio Frosini, and Nicola Quercioli, *An Algebraic Representation
Theorem for Linear GENEOs in Machine Learning* (`arXiv:2601.03910v3`):

1. **Finite signed measures on discrete finite sets**: genuine finite signed measures
   `MeasureTheory.SignedMeasure α` on the power-set $\sigma$-algebra `⊤` constructed from point
   masses via `signedMeasureOfMass`, singleton extensionality `signedMeasure_ext_singleton`, and the
   linear equivalence `signedMeasureLinearEquivMass`.
2. **Generalized $T$-permutant measures and $F_\mu$**: `IsTPermutantMeasure T μ`
   (`μ (permutantAction T g '' H) = μ H`), equivalence with singleton invariance
   `isTPermutantMeasure_iff_singleton`, orbit constancy
   `IsTPermutantMeasure.eq_of_mem_permutantOrbit`, the operator `geneoOfMeasure μ`,
   Proposition `\ref{prop:GEOperm}` (`geneoOfMeasure_isLinearGEO`), and the operator norm bound
   `geneoOfMeasure_isLinearGENEO`.
3. **Section 3 examples**: `matrixRowPermGroup m n`, projection `matrixRowProjHom m n`,
   `imageCardMeasure` (`\ref{newexample1}`), and `sameRowMeasure` (`\ref{newexample2}`).

## Main declarations

- `Papers.arxiv_2601_03910.signedMeasureOfMass`,
  `Papers.arxiv_2601_03910.signedMeasureOfMass_apply`,
  `Papers.arxiv_2601_03910.signedMeasureOfMass_singleton`,
  `Papers.arxiv_2601_03910.signedMeasure_eq_sum_singleton`,
  `Papers.arxiv_2601_03910.signedMeasure_ext_singleton`,
  `Papers.arxiv_2601_03910.signedMeasureLinearEquivMass`
- `Papers.arxiv_2601_03910.IsTPermutantMeasure`,
  `Papers.arxiv_2601_03910.isTPermutantMeasure_iff_singleton`,
  `Papers.arxiv_2601_03910.geneoOfMeasure`,
  `Papers.arxiv_2601_03910.geneoOfMeasure_isLinearGEO`,
  `Papers.arxiv_2601_03910.norm_geneoOfMeasure_le`,
  `Papers.arxiv_2601_03910.geneoOfMeasure_isLinearGENEO`
- `Papers.arxiv_2601_03910.matrixRowPermGroup`,
  `Papers.arxiv_2601_03910.matrixRowProjHom`,
  `Papers.arxiv_2601_03910.imageCardMeasure`,
  `Papers.arxiv_2601_03910.sameRowMeasure`,
  `Papers.arxiv_2601_03910.isTPermutantMeasure_imageCardMeasure`,
  `Papers.arxiv_2601_03910.isTPermutantMeasure_sameRowMeasure`

## Source correspondence

- `main.tex` (`arXiv:2601.03910v3`), Section 3:
  - Section 3 definition: `Papers.arxiv_2601_03910.IsTPermutantMeasure`,
    `Papers.arxiv_2601_03910.isTPermutantMeasure_iff_singleton`.
  - `\label{newexample1}`: `Papers.arxiv_2601_03910.isTPermutantMeasure_imageCardMeasure`.
  - `\label{newexample2}`: `Papers.arxiv_2601_03910.isTPermutantMeasure_sameRowMeasure`.
  - `\label{prop:GEOperm}`: `Papers.arxiv_2601_03910.geneoOfMeasure`,
    `Papers.arxiv_2601_03910.geneoOfMeasure_isLinearGEO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_03910

open Finset Function MeasureTheory

/-! ### 1. Finite signed measures on the power set of a finite type -/

section DiscreteSignedMeasure

/-- Construct a genuine `MeasureTheory.SignedMeasure α` on the power-set $\sigma$-algebra `⊤` of a
finite type `α` from its point-mass function `w : α → ℝ`. -/
noncomputable def signedMeasureOfMass {α : Type*} [Fintype α] (w : α → ℝ) :
    @SignedMeasure α ⊤ :=
  let _ : MeasurableSpace α := ⊤
  ∑ a : α, w a • (@Measure.toSignedMeasure α ⊤ (Measure.dirac a)
    ⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ]⟩)

/-- Evaluation of `signedMeasureOfMass w` on any subset `s : Set α` is the finite sum of `w a`
over `a ∈ s`. -/
theorem signedMeasureOfMass_apply {α : Type*} [Fintype α] (w : α → ℝ) (s : Set α)
    [DecidablePred (· ∈ s)] :
    signedMeasureOfMass w s = ∑ a ∈ Finset.univ.filter (fun a ↦ a ∈ s), w a := by
  let _ : MeasurableSpace α := ⊤
  have hsum : ∀ (t : Finset α) (f : α → @SignedMeasure α ⊤),
      (∑ a ∈ t, f a) s = ∑ a ∈ t, f a s := by
    intro t f
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, _root_.add_apply, ih, Finset.sum_insert ha]
  change (∑ a : α, w a • (@Measure.toSignedMeasure α ⊤ (Measure.dirac a) _)) s = _
  rw [hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.of_discrete,
    Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
  split_ifs <;> simp

@[simp]
theorem signedMeasureOfMass_singleton {α : Type*} [Fintype α] (w : α → ℝ) (a : α) :
    signedMeasureOfMass w {a} = w a := by
  classical
  rw [signedMeasureOfMass_apply]
  have hfilt : Finset.univ.filter (fun b : α ↦ b ∈ ({a} : Set α)) = {a} := by
    ext b
    simp
  rw [hfilt, Finset.sum_singleton]

/-- Every finite signed measure on the power-set $\sigma$-algebra of a finite type `α` is the sum
of its singleton masses. -/
theorem signedMeasure_eq_sum_singleton {α : Type*} [Fintype α]
    (μ : @SignedMeasure α ⊤) (s : Set α) [DecidablePred (· ∈ s)] :
    μ s = ∑ a ∈ Finset.univ.filter (fun a ↦ a ∈ s), μ {a} := by
  let _ : MeasurableSpace α := ⊤
  have hs : s = ⋃ a ∈ Finset.univ.filter (fun a : α ↦ a ∈ s), ({a} : Set α) := by
    ext x
    simp
  conv_lhs => rw [hs]
  exact VectorMeasure.of_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ MeasurableSet.of_discrete)

/-- Extensionality for signed measures on the power-set $\sigma$-algebra of a finite type: two
signed measures are equal iff they agree on all singletons. -/
theorem signedMeasure_ext_singleton {α : Type*} [Finite α]
    {μ ν : @SignedMeasure α ⊤} (h : ∀ a : α, μ {a} = ν {a}) : μ = ν := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  let _ : MeasurableSpace α := ⊤
  ext s _
  rw [signedMeasure_eq_sum_singleton μ s, signedMeasure_eq_sum_singleton ν s]
  exact Finset.sum_congr rfl fun a _ ↦ h a

/-- `signedMeasureOfMass` is the inverse to singleton evaluation `μ ↦ (fun a ↦ μ {a})`, yielding
an `ℝ`-linear equivalence between `@SignedMeasure α ⊤` and `α → ℝ`. -/
noncomputable def signedMeasureLinearEquivMass (α : Type*) [Fintype α] :
    @SignedMeasure α ⊤ ≃ₗ[ℝ] (α → ℝ) :=
  let _ : MeasurableSpace α := ⊤
  { toFun := fun μ a ↦ μ {a}
    map_add' := fun _ _ ↦ by ext a; rfl
    map_smul' := fun _ _ ↦ by ext a; rfl
    invFun := signedMeasureOfMass
    left_inv := fun _ ↦ signedMeasure_ext_singleton fun a ↦ signedMeasureOfMass_singleton _ a
    right_inv := fun w ↦ by ext a; exact signedMeasureOfMass_singleton w a }

@[simp]
theorem signedMeasureLinearEquivMass_apply {α : Type*} [Fintype α]
    (μ : @SignedMeasure α ⊤) (a : α) :
    signedMeasureLinearEquivMass α μ a = μ {a} :=
  rfl

@[simp]
theorem signedMeasureLinearEquivMass_symm_apply {α : Type*} [Fintype α] (w : α → ℝ) :
    (signedMeasureLinearEquivMass α).symm w = signedMeasureOfMass w :=
  rfl

end DiscreteSignedMeasure

/-! ### 2. Generalized $T$-permutant measures and $F_\mu$ -/

section PermutantMeasureDefs

variable {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}

/-- A finite signed measure `μ` on the power set of `Y → X` is a *generalized $T$-permutant
measure* if `μ (permutantAction T g '' H) = μ H` for every `g : G` and every subset
`H : Set (Y → X)`. -/
def IsTPermutantMeasure (T : G →* K) (μ : @SignedMeasure (Y → X) ⊤) : Prop :=
  ∀ (g : G) (H : Set (Y → X)), μ (permutantAction T g '' H) = μ H

@[simp, grind =]
theorem isTPermutantMeasure_iff (T : G →* K) (μ : @SignedMeasure (Y → X) ⊤) :
    IsTPermutantMeasure T μ ↔
      ∀ (g : G) (H : Set (Y → X)), μ (permutantAction T g '' H) = μ H :=
  Iff.rfl

/-- On finite types `X` and `Y`, a finite signed measure `μ` on the power set of `Y → X` is a
generalized $T$-permutant measure if and only if it is invariant on singletons,
`μ {permutantAction T g h} = μ {h}` for all `g : G` and `h : Y → X`. -/
theorem isTPermutantMeasure_iff_singleton [Finite X] [Finite Y]
    (T : G →* K) (μ : @SignedMeasure (Y → X) ⊤) :
    IsTPermutantMeasure T μ ↔
      ∀ (g : G) (h : Y → X), μ {permutantAction T g h} = μ {h} := by
  classical
  obtain ⟨_⟩ := nonempty_fintype X
  obtain ⟨_⟩ := nonempty_fintype Y
  constructor
  · intro hμ g h
    simpa [Set.image_singleton] using hμ g {h}
  · intro hsing g H
    rw [signedMeasure_eq_sum_singleton μ (permutantAction T g '' H),
      signedMeasure_eq_sum_singleton μ H]
    refine Finset.sum_bij (fun f _ ↦ permutantAction T g⁻¹ f) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image] at hf ⊢
      rcases hf with ⟨h, hh, rfl⟩
      rwa [← permutantAction_mul, inv_mul_cancel, permutantAction_one]
    · intro f₁ _ f₂ _ hEq
      have := congrArg (permutantAction T g) hEq
      simpa [← permutantAction_mul, mul_inv_cancel] using this
    · intro h hh
      refine ⟨permutantAction T g h, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        exact ⟨h, hh, rfl⟩
      · rw [← permutantAction_mul, inv_mul_cancel, permutantAction_one]
    · intro f _
      have := hsing g (permutantAction T g⁻¹ f)
      rw [← permutantAction_mul, mul_inv_cancel, permutantAction_one] at this
      exact this

/-- A generalized $T$-permutant measure is constant on every orbit of `permutantAction T`. -/
theorem IsTPermutantMeasure.eq_of_mem_permutantOrbit [Finite X] [Finite Y]
    {T : G →* K} {μ : @SignedMeasure (Y → X) ⊤} (hμ : IsTPermutantMeasure T μ)
    {h f : Y → X} (hf : f ∈ permutantOrbit T h) :
    μ {f} = μ {h} := by
  rcases hf with ⟨g, rfl⟩
  exact (isTPermutantMeasure_iff_singleton T μ).mp hμ g h

/-- The linear operator $F_\mu \colon \mathbb{R}^X \to \mathbb{R}^Y$ associated with a signed
measure $\mu$ on $X^Y$: $F_\mu(\varphi) = \sum_{h \in X^Y} \mu(\{h\}) (\varphi \circ h)$. -/
def geneoOfMeasure [Fintype X] [Fintype Y] [DecidableEq Y] (μ : @SignedMeasure (Y → X) ⊤)
    (φ : X → ℝ) : Y → ℝ :=
  fun y ↦ ∑ h : Y → X, φ (h y) * μ {h}

theorem geneoOfMeasure_def [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : @SignedMeasure (Y → X) ⊤) (φ : X → ℝ) :
    geneoOfMeasure μ φ = fun y ↦ ∑ h : Y → X, φ (h y) * μ {h} :=
  rfl

@[simp, grind =]
theorem geneoOfMeasure_apply [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : @SignedMeasure (Y → X) ⊤) (φ : X → ℝ) (y : Y) :
    geneoOfMeasure μ φ y = ∑ h : Y → X, φ (h y) * μ {h} :=
  rfl

/-- `geneoOfMeasure μ` equals the vector sum `∑ h : Y → X, μ {h} • (φ ∘ h)`. -/
theorem geneoOfMeasure_eq_sum_smul [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : @SignedMeasure (Y → X) ⊤) (φ : X → ℝ) :
    geneoOfMeasure μ φ = ∑ h : Y → X, μ {h} • (φ ∘ h) := by
  ext y
  simp [geneoOfMeasure_apply, Finset.sum_apply, mul_comm]

/-- `geneoOfMeasure μ` is always `ℝ`-linear in `φ`. -/
theorem geneoOfMeasure_isLinearMap [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : @SignedMeasure (Y → X) ⊤) :
    IsLinearMap ℝ (geneoOfMeasure μ) :=
  { map_add := fun φ₁ φ₂ ↦ by
      ext y
      simp only [geneoOfMeasure_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul := fun c φ ↦ by
      ext y
      simp only [geneoOfMeasure_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] }

/-- If `μ` is a generalized $T$-permutant measure, then `(geneoOfMeasure μ, T)` is a linear GEO
from `(ℝ^X, G)` to `(ℝ^Y, K)`. -/
theorem geneoOfMeasure_isLinearGEO [Fintype X] [Fintype Y] [DecidableEq Y]
    {T : G →* K} {μ : @SignedMeasure (Y → X) ⊤} (hμ : IsTPermutantMeasure T μ) :
    IsLinearGEO T (geneoOfMeasure μ) := by
  refine ⟨geneoOfMeasure_isLinearMap μ, fun φ g ↦ ?_⟩
  ext y
  simp only [geneoOfMeasure_apply, Function.comp_apply]
  have hsing := (isTPermutantMeasure_iff_singleton T μ).mp hμ g
  calc
    ∑ h : Y → X, φ ((g : Equiv.Perm X) (h y)) * μ {h}
      = ∑ h : Y → X, φ (permutantAction T g h ((T g : Equiv.Perm Y) y)) *
          μ {permutantAction T g h} := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [hsing h]
        simp [permutantAction_apply]
    _ = ∑ f : Y → X, φ (f ((T g : Equiv.Perm Y) y)) * μ {f} := by
        exact Fintype.sum_equiv (permutantActionEquiv T g) _ _ (fun _ ↦ rfl)

/-- Operator norm bound for `geneoOfMeasure μ`: `‖geneoOfMeasure μ φ‖ ≤ (∑ h, |μ {h}|) * ‖φ‖`. -/
theorem norm_geneoOfMeasure_le [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : @SignedMeasure (Y → X) ⊤) (φ : X → ℝ) :
    ‖geneoOfMeasure μ φ‖ ≤ (∑ h : Y → X, |μ {h}|) * ‖φ‖ := by
  rw [geneoOfMeasure_eq_sum_smul]
  calc
    ‖∑ h : Y → X, μ {h} • (φ ∘ h)‖
      ≤ ∑ h : Y → X, ‖μ {h} • (φ ∘ h)‖ := norm_sum_le _ _
    _ = ∑ h : Y → X, |μ {h}| * ‖φ ∘ h‖ := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ h : Y → X, |μ {h}| * ‖φ‖ :=
        Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (norm_comp_le φ h) (abs_nonneg _)
    _ = (∑ h : Y → X, |μ {h}|) * ‖φ‖ := (Finset.sum_mul _ _ _).symm

/-- If `μ` is a generalized $T$-permutant measure with `∑ h, |μ {h}| ≤ 1`, then
`(geneoOfMeasure μ, T)` is a linear GENEO. -/
theorem geneoOfMeasure_isLinearGENEO [Fintype X] [Fintype Y] [DecidableEq Y]
    {T : G →* K} {μ : @SignedMeasure (Y → X) ⊤} (hμ : IsTPermutantMeasure T μ)
    (hnorm : ∑ h : Y → X, |μ {h}| ≤ 1) :
    IsLinearGENEO T (geneoOfMeasure μ) := by
  refine ⟨geneoOfMeasure_isLinearGEO hμ, ?_⟩
  rw [isNonExpansive_iff_norm_le_of_isLinearMap (geneoOfMeasure_isLinearMap μ)]
  intro φ
  calc
    ‖geneoOfMeasure μ φ‖ ≤ (∑ h : Y → X, |μ {h}|) * ‖φ‖ := norm_geneoOfMeasure_le μ φ
    _ ≤ 1 * ‖φ‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg φ)
    _ = ‖φ‖ := one_mul _

end PermutantMeasureDefs

/-! ### 3. Examples of generalized $T$-permutant measures -/

section Examples

variable (m n : ℕ)

/-- The subgroup of permutations of `Fin m × Fin n` acting separately on rows and columns:
`g (i, j) = (k i, k' j)` for `k ∈ Equiv.Perm (Fin m)` and `k' ∈ Equiv.Perm (Fin n)`. -/
def matrixRowPermGroup : Subgroup (Equiv.Perm (Fin m × Fin n)) where
  carrier := {g | ∃ (k : Equiv.Perm (Fin m)) (k' : Equiv.Perm (Fin n)), g = Equiv.prodCongr k k'}
  mul_mem' := by
    rintro _ _ ⟨k₁, k₁', rfl⟩ ⟨k₂, k₂', rfl⟩
    refine ⟨k₁ * k₂, k₁' * k₂', ?_⟩
    ext ⟨i, j⟩ <;> rfl
  one_mem' := ⟨1, 1, by ext ⟨i, j⟩ <;> rfl⟩
  inv_mem' := by
    rintro _ ⟨k, k', rfl⟩
    refine ⟨k⁻¹, k'⁻¹, ?_⟩
    ext ⟨i, j⟩ <;> rfl

/-- The projection homomorphism `T : matrixRowPermGroup m n →* ⊤` sending `(k, k')` to `k`. -/
noncomputable def matrixRowProjHom [NeZero n] :
    matrixRowPermGroup m n →* (⊤ : Subgroup (Equiv.Perm (Fin m))) where
  toFun g := ⟨g.2.choose, Subgroup.mem_top _⟩
  map_one' := by
    apply Subtype.ext
    rcases (1 : matrixRowPermGroup m n).2.choose_spec with ⟨k', hk'⟩
    ext i
    have h0 := congrArg (fun p : Equiv.Perm (Fin m × Fin n) ↦ (p (i, (0 : Fin n))).1) hk'
    simpa using congrArg Fin.val h0.symm
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    rcases g₁.2.choose_spec with ⟨k₁', hk₁'⟩
    rcases g₂.2.choose_spec with ⟨k₂', hk₂'⟩
    rcases (g₁ * g₂).2.choose_spec with ⟨k₁₂', hk₁₂'⟩
    ext i
    set k₁ := g₁.2.choose
    set k₂ := g₂.2.choose
    set k₁₂ := (g₁ * g₂).2.choose
    have hmul : ((g₁ * g₂ : matrixRowPermGroup m n) : Equiv.Perm (Fin m × Fin n)) =
        Equiv.prodCongr (k₁ * k₂) (k₁' * k₂') := by
      apply Equiv.ext
      rintro ⟨a, b⟩
      change g₁.1 (g₂.1 (a, b)) = (k₁ (k₂ a), k₁' (k₂' b))
      have h2 : g₂.1 (a, b) = (k₂ a, k₂' b) := congrArg (fun p ↦ p (a, b)) hk₂'
      have h1 : g₁.1 (k₂ a, k₂' b) = (k₁ (k₂ a), k₁' (k₂' b)) :=
        congrArg (fun p ↦ p (k₂ a, k₂' b)) hk₁'
      rw [h2, h1]
    have heq := hk₁₂'.symm.trans hmul
    have h0 := congrArg (fun p : Equiv.Perm (Fin m × Fin n) ↦ (p (i, (0 : Fin n))).1) heq
    simpa [k₁, k₂, k₁₂] using congrArg Fin.val h0

/-- The first coordinate of `g ∈ matrixRowPermGroup m n` acting on `(i, j)` equals the action of
`matrixRowProjHom m n g` on `i`. -/
theorem matrixRowProjHom_apply_fst [NeZero n] (g : matrixRowPermGroup m n) (i : Fin m)
    (j : Fin n) :
    ((g : Equiv.Perm (Fin m × Fin n)) (i, j)).1 =
      (matrixRowProjHom m n g : Equiv.Perm (Fin m)) i := by
  rcases g.2.choose_spec with ⟨k', hk'⟩
  have h0 := congrArg (fun p : Equiv.Perm (Fin m × Fin n) ↦ (p (i, j)).1) hk'
  simpa [matrixRowProjHom] using h0

/-- The signed measure on `(Fin m × Fin n)^(Fin m)` assigning mass `|(Finset.univ.image h)|`
to each map `h : Fin m → Fin m × Fin n`. -/
noncomputable def imageCardMeasure :
    @SignedMeasure (Fin m → Fin m × Fin n) ⊤ :=
  signedMeasureOfMass (fun h : Fin m → Fin m × Fin n ↦ ((Finset.univ.image h).card : ℝ))

/-- `imageCardMeasure m n` is a generalized `(matrixRowProjHom m n)`-permutant measure. -/
theorem isTPermutantMeasure_imageCardMeasure [NeZero n] :
    IsTPermutantMeasure (matrixRowProjHom m n) (imageCardMeasure m n) := by
  rw [isTPermutantMeasure_iff_singleton]
  intro g h
  simp only [imageCardMeasure, signedMeasureOfMass_singleton]
  congr 1
  have himg :
      Finset.univ.image (permutantAction (matrixRowProjHom m n) g h) =
        (Finset.univ.image h).image (g : Equiv.Perm (Fin m × Fin n)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, permutantAction_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨h (((matrixRowProjHom m n g)⁻¹ : Equiv.Perm (Fin m)) i), ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨(matrixRowProjHom m n g : Equiv.Perm (Fin m)) i, ?_⟩
      simp
  rw [himg, Finset.card_image_of_injective _ (g : Equiv.Perm (Fin m × Fin n)).injective]

/-- The signed measure on `Fin m → Fin m × Fin n` assigning mass `1` to maps `h` sending every
row `i : Fin m` into a cell of row `i`, and `0` otherwise. -/
noncomputable def sameRowMeasure :
    @SignedMeasure (Fin m → Fin m × Fin n) ⊤ :=
  signedMeasureOfMass (fun h : Fin m → Fin m × Fin n ↦ if ∀ i : Fin m, (h i).1 = i then 1 else 0)

/-- `sameRowMeasure m n` is a generalized `(matrixRowProjHom m n)`-permutant measure. -/
theorem isTPermutantMeasure_sameRowMeasure [NeZero n] :
    IsTPermutantMeasure (matrixRowProjHom m n) (sameRowMeasure m n) := by
  rw [isTPermutantMeasure_iff_singleton]
  intro g h
  simp only [sameRowMeasure, signedMeasureOfMass_singleton]
  have hiff :
      (∀ i : Fin m, (permutantAction (matrixRowProjHom m n) g h i).1 = i) ↔
        (∀ i : Fin m, (h i).1 = i) := by
    constructor
    · intro hact i
      have hi := hact ((matrixRowProjHom m n g : Equiv.Perm (Fin m)) i)
      simp only [permutantAction_apply] at hi
      have hfst := matrixRowProjHom_apply_fst m n g (h i).1 (h i).2
      have hsimp : (((matrixRowProjHom m n g)⁻¹ : Equiv.Perm (Fin m))
          ((matrixRowProjHom m n g : Equiv.Perm (Fin m)) i)) = i := by simp
      rw [hsimp] at hi
      rw [hfst] at hi
      exact (matrixRowProjHom m n g : Equiv.Perm (Fin m)).injective hi
    · intro hh i
      simp only [permutantAction_apply]
      set j := (((matrixRowProjHom m n g)⁻¹ : Equiv.Perm (Fin m)) i)
      rw [matrixRowProjHom_apply_fst m n g (h j).1 (h j).2, hh j]
      simp [j]
  change (if ∀ i : Fin m, (permutantAction (matrixRowProjHom m n) g h i).1 = i
    then (1 : ℝ) else 0) = if ∀ i : Fin m, (h i).1 = i then 1 else 0
  simp only [hiff]

end Examples

end Papers.arxiv_2601_03910
