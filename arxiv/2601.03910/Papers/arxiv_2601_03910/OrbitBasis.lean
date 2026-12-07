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

public import Papers.arxiv_2601_03910.Representation

import Mathlib.Data.Fintype.BigOperators

/-!
# Permutant Measure Subspace, Orbit Basis, and Linear Combinations

Formalization of Proposition `\ref{prop:convexity}` and Corollary `\ref{cor:convexity}` from
Section 6 of Francesco Conti, Patrizio Frosini, and Nicola Quercioli, *An Algebraic Representation
Theorem for Linear GENEOs in Machine Learning* (`arXiv:2601.03910v3`):

1. **Permutant measure subspace $\Gamma$ and orbit quotient**:
   the `ℝ`-submodule `permutantMeasureSubmodule T` of generalized $T$-permutant signed measures
   on `Y → X`, the orbit quotient `PermutantOrbit T` of `Y → X` under `permutantMulAction T`,
   orbit finsets `orbitFinset T o`, orbit cardinalities `orbitCard T o`, and orbit indicator
   measures `orbitIndicatorMeasure T o`.
2. **Orbit basis (`\ref{prop:convexity}`)**: linear independence
   `orbitIndicatorMeasure_linearIndependent`, spanning representation
   `permutantMeasure_eq_sum_orbitIndicator`, the bundled basis `permutantMeasureBasis T`, and the
   $\ell^1$ total-variation identity `sum_abs_sum_smul_orbitIndicatorMeasure`.
3. **Orbit-basis characterization (`\ref{cor:convexity}`)**:
   `isLinearGEO_iff_exists_orbitIndicator_sum` and `isLinearGENEO_iff_exists_orbitIndicator_sum`
   (requiring target transitivity `IsTransitiveOnTarget T`).

## Main declarations

- `Papers.arxiv_2601_03910.permutantMeasureSubmodule`,
  `Papers.arxiv_2601_03910.mem_permutantMeasureSubmodule_iff`
- `Papers.arxiv_2601_03910.permutantOrbitSetoid`,
  `Papers.arxiv_2601_03910.PermutantOrbit`, `Papers.arxiv_2601_03910.PermutantOrbit.mk`,
  `Papers.arxiv_2601_03910.orbitFinset`, `Papers.arxiv_2601_03910.orbitCard`,
  `Papers.arxiv_2601_03910.orbitCard_pos`,
  `Papers.arxiv_2601_03910.orbitIndicatorMeasure`,
  `Papers.arxiv_2601_03910.isTPermutantMeasure_orbitIndicatorMeasure`,
  `Papers.arxiv_2601_03910.norm_geneoOfMeasure_orbitIndicator_le`,
  `Papers.arxiv_2601_03910.geneoOfMeasure_orbitIndicator_eq_sum`
- `Papers.arxiv_2601_03910.orbitIndicatorMeasure_linearIndependent`,
  `Papers.arxiv_2601_03910.permutantMeasure_eq_sum_orbitIndicator`,
  `Papers.arxiv_2601_03910.permutantMeasureBasis`,
  `Papers.arxiv_2601_03910.sum_abs_sum_smul_orbitIndicatorMeasure`
- `Papers.arxiv_2601_03910.isLinearGEO_iff_exists_orbitIndicator_sum`,
  `Papers.arxiv_2601_03910.isLinearGENEO_iff_exists_orbitIndicator_sum`

## Source correspondence

- `main.tex` (`arXiv:2601.03910v3`), Section 6:
  - `\label{prop:convexity}`: `Papers.arxiv_2601_03910.permutantMeasureSubmodule`,
    `Papers.arxiv_2601_03910.orbitIndicatorMeasure_linearIndependent`,
    `Papers.arxiv_2601_03910.permutantMeasure_eq_sum_orbitIndicator`,
    `Papers.arxiv_2601_03910.permutantMeasureBasis`.
  - `\label{cor:convexity}`:
    `Papers.arxiv_2601_03910.isLinearGEO_iff_exists_orbitIndicator_sum`,
    `Papers.arxiv_2601_03910.isLinearGENEO_iff_exists_orbitIndicator_sum`.

## Formalization Notes

1. Missing `IsTransitiveOnTarget T` hypothesis in Corollary `\ref{cor:convexity}`: Section 6
   invokes Theorems `\ref{maint}` and `\ref{teo:linear}` without repeating the standing Section 5
   assumption that $T(G) \subseteq K$ acts transitively on `Y`. See
   `README.md#formalization-notes` and `ExtremePoints.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2601_03910

open Finset Function MeasureTheory

/-! ### 1. Permutant measure subspace $\Gamma$ and orbit basis (`\ref{prop:convexity}`) -/

section OrbitSubspace

variable {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}

/-- The real vector subspace $\Gamma$ of all generalized $T$-permutant finite signed measures on
the power set of `Y → X`. -/
def permutantMeasureSubmodule (T : G →* K) : Submodule ℝ (@SignedMeasure (Y → X) ⊤) where
  carrier := {μ | IsTPermutantMeasure T μ}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {μ₁ μ₂} h₁ h₂ := fun g H ↦ by
    let _ : MeasurableSpace (Y → X) := ⊤
    change μ₁ (permutantAction T g '' H) + μ₂ (permutantAction T g '' H) = μ₁ H + μ₂ H
    rw [h₁ g H, h₂ g H]
  smul_mem' c {μ} h := fun g H ↦ by
    let _ : MeasurableSpace (Y → X) := ⊤
    change c • μ (permutantAction T g '' H) = c • μ H
    rw [h g H]

@[simp]
theorem mem_permutantMeasureSubmodule_iff (T : G →* K) (μ : @SignedMeasure (Y → X) ⊤) :
    μ ∈ permutantMeasureSubmodule T ↔ IsTPermutantMeasure T μ :=
  Iff.rfl

/-- Orbit equivalence relation on `Y → X` under `permutantMulAction T`. -/
def permutantOrbitSetoid (T : G →* K) : Setoid (Y → X) :=
  let _ : MulAction G (Y → X) := permutantMulAction T
  MulAction.orbitRel G (Y → X)

/-- The type of orbits of `Y → X` under the conjugation action `permutantAction T`. -/
def PermutantOrbit (T : G →* K) : Type _ :=
  Quotient (permutantOrbitSetoid T)

/-- Quotient projection sending `h : Y → X` to its `permutantAction T`-orbit. -/
def PermutantOrbit.mk (T : G →* K) (h : Y → X) : PermutantOrbit T :=
  Quotient.mk (permutantOrbitSetoid T) h

/-- Two functions have the same `PermutantOrbit.mk` iff they lie in the same `permutantOrbit`. -/
theorem PermutantOrbit.mk_eq_iff (T : G →* K) {f h : Y → X} :
    PermutantOrbit.mk T f = PermutantOrbit.mk T h ↔ f ∈ permutantOrbit T h := by
  change Quotient.mk (permutantOrbitSetoid T) f = Quotient.mk (permutantOrbitSetoid T) h ↔ _
  rw [Quotient.eq]
  exact Iff.rfl

@[simp]
theorem PermutantOrbit.mk_permutantAction (T : G →* K) (g : G) (h : Y → X) :
    PermutantOrbit.mk T (permutantAction T g h) = PermutantOrbit.mk T h :=
  (PermutantOrbit.mk_eq_iff T).mpr ⟨g, rfl⟩

/-- Every orbit has a representative function `h : Y → X`. -/
theorem PermutantOrbit.exists_rep {T : G →* K} (o : PermutantOrbit T) :
    ∃ h : Y → X, PermutantOrbit.mk T h = o :=
  Quotient.exists_rep o

/-- Induction principle on `PermutantOrbit T`. -/
theorem PermutantOrbit.inductionOn {T : G →* K} {p : PermutantOrbit T → Prop}
    (o : PermutantOrbit T) (hp : ∀ h : Y → X, p (PermutantOrbit.mk T h)) : p o :=
  Quotient.inductionOn o hp

/-- Finiteness of the set of orbits when `X` and `Y` are finite. -/
noncomputable instance instFintypePermutantOrbit [Finite X] [Finite Y] {T : G →* K} :
    Fintype (PermutantOrbit T) :=
  let _ : Finite (PermutantOrbit T) :=
    Finite.of_surjective (PermutantOrbit.mk T) (fun o ↦ PermutantOrbit.exists_rep o)
  Fintype.ofFinite (PermutantOrbit T)

/-- Nonemptiness of `PermutantOrbit T` when `Y → X` is nonempty. -/
instance instNonemptyPermutantOrbit [Nonempty (Y → X)] {T : G →* K} :
    Nonempty (PermutantOrbit T) :=
  ⟨PermutantOrbit.mk T (Classical.arbitrary (Y → X))⟩

end OrbitSubspace

section OrbitMeasures

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}

private lemma add_signedMeasure_apply {α : Type*} (μ₁ μ₂ : @SignedMeasure α ⊤) (s : Set α) :
    (μ₁ + μ₂) s = μ₁ s + μ₂ s :=
  rfl

private lemma smul_signedMeasure_apply {α : Type*} (c : ℝ) (μ : @SignedMeasure α ⊤) (s : Set α) :
    (c • μ) s = c * μ s :=
  rfl

private lemma sum_signedMeasure_apply {α ι : Type*} (t : Finset ι)
    (f : ι → @SignedMeasure α ⊤) (s : Set α) :
    (∑ i ∈ t, f i) s = ∑ i ∈ t, f i s := by
  classical
  let _ : MeasurableSpace α := ⊤
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, add_signedMeasure_apply, ih, Finset.sum_insert hi]

/-- The finite subset of `Y → X` consisting of all functions lying in orbit `o`. -/
noncomputable def orbitFinset (T : G →* K) (o : PermutantOrbit T) : Finset (Y → X) :=
  let _ : DecidableEq Y := Classical.decEq Y
  let _ : DecidableEq (PermutantOrbit T) := Classical.decEq _
  Finset.univ.filter (fun h ↦ PermutantOrbit.mk T h = o)

@[simp]
theorem mem_orbitFinset_iff (T : G →* K) {o : PermutantOrbit T} {h : Y → X} :
    h ∈ orbitFinset T o ↔ PermutantOrbit.mk T h = o := by
  classical
  simp [orbitFinset]

/-- Membership in `orbitFinset T (PermutantOrbit.mk T h)` coincides with `permutantOrbit T h`. -/
theorem mem_orbitFinset_mk_iff (T : G →* K) (f h : Y → X) :
    f ∈ orbitFinset T (PermutantOrbit.mk T h) ↔ f ∈ permutantOrbit T h := by
  rw [mem_orbitFinset_iff, PermutantOrbit.mk_eq_iff]

/-- The cardinality $|\mathcal{O}|$ of an orbit `o : PermutantOrbit T`. -/
noncomputable def orbitCard (T : G →* K) (o : PermutantOrbit T) : ℕ :=
  (orbitFinset T o).card

theorem orbitCard_def (T : G →* K) (o : PermutantOrbit T) :
    orbitCard T o = (orbitFinset T o).card :=
  rfl

/-- Every orbit of `permutantAction T` is nonempty, so `0 < orbitCard T o`. -/
theorem orbitCard_pos (T : G →* K) (o : PermutantOrbit T) : 0 < orbitCard T o := by
  obtain ⟨h, rfl⟩ := PermutantOrbit.exists_rep o
  exact Finset.card_pos.mpr ⟨h, (mem_orbitFinset_iff T).mpr rfl⟩

/-- The indicator signed measure $\nu_o$ assigning mass `1` to each element of orbit `o` and `0`
elsewhere. -/
noncomputable def orbitIndicatorMeasure (T : G →* K) (o : PermutantOrbit T) :
    @SignedMeasure (Y → X) ⊤ :=
  let _ : DecidableEq Y := Classical.decEq Y
  let _ : DecidableEq (PermutantOrbit T) := Classical.decEq _
  signedMeasureOfMass (fun h ↦ if PermutantOrbit.mk T h = o then (1 : ℝ) else 0)

@[simp]
theorem orbitIndicatorMeasure_singleton_of_eq (T : G →* K) {o : PermutantOrbit T} {h : Y → X}
    (ho : PermutantOrbit.mk T h = o) :
    orbitIndicatorMeasure T o {h} = 1 := by
  let _ : DecidableEq Y := Classical.decEq Y
  let _ : DecidableEq (PermutantOrbit T) := Classical.decEq _
  dsimp [orbitIndicatorMeasure]
  simp [ho]

@[simp]
theorem orbitIndicatorMeasure_singleton_of_ne (T : G →* K) {o : PermutantOrbit T} {h : Y → X}
    (ho : PermutantOrbit.mk T h ≠ o) :
    orbitIndicatorMeasure T o {h} = 0 := by
  let _ : DecidableEq Y := Classical.decEq Y
  let _ : DecidableEq (PermutantOrbit T) := Classical.decEq _
  dsimp [orbitIndicatorMeasure]
  simp [ho]

/-- Singleton mass of `orbitIndicatorMeasure T o` at `h`. -/
theorem orbitIndicatorMeasure_singleton (T : G →* K) (o : PermutantOrbit T) (h : Y → X)
    [Decidable (PermutantOrbit.mk T h = o)] :
    orbitIndicatorMeasure T o {h} = if PermutantOrbit.mk T h = o then 1 else 0 := by
  by_cases ho : PermutantOrbit.mk T h = o
  · simp [ho]
  · simp [ho]

/-- Every orbit indicator measure `orbitIndicatorMeasure T o` is a generalized $T$-permutant
measure. -/
theorem isTPermutantMeasure_orbitIndicatorMeasure (T : G →* K) (o : PermutantOrbit T) :
    IsTPermutantMeasure T (orbitIndicatorMeasure T o) := by
  rw [isTPermutantMeasure_iff_singleton]
  intro g h
  by_cases ho : PermutantOrbit.mk T h = o
  · have hg : PermutantOrbit.mk T (permutantAction T g h) = o := by
      rw [PermutantOrbit.mk_permutantAction, ho]
    rw [orbitIndicatorMeasure_singleton_of_eq T hg, orbitIndicatorMeasure_singleton_of_eq T ho]
  · have hg : PermutantOrbit.mk T (permutantAction T g h) ≠ o := by
      rw [PermutantOrbit.mk_permutantAction]
      exact ho
    rw [orbitIndicatorMeasure_singleton_of_ne T hg, orbitIndicatorMeasure_singleton_of_ne T ho]

/-- The total variation sum of `orbitIndicatorMeasure T o` equals `orbitCard T o`. -/
theorem sum_abs_orbitIndicatorMeasure [DecidableEq Y] (T : G →* K) (o : PermutantOrbit T) :
    ∑ h : Y → X, |orbitIndicatorMeasure T o {h}| = (orbitCard T o : ℝ) := by
  classical
  calc
    ∑ h : Y → X, |orbitIndicatorMeasure T o {h}|
      = ∑ h : Y → X, if PermutantOrbit.mk T h = o then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [orbitIndicatorMeasure_singleton]
        split_ifs <;> norm_num
    _ = ∑ _h ∈ Finset.univ.filter (fun h : Y → X ↦ PermutantOrbit.mk T h = o), (1 : ℝ) := by
        rw [Finset.sum_filter]
    _ = (orbitCard T o : ℝ) := by
        have hfilt : Finset.univ.filter (fun h : Y → X ↦ PermutantOrbit.mk T h = o) =
            orbitFinset T o := by
          ext h; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl

/-- Norm bound `‖geneoOfMeasure (orbitIndicatorMeasure T o) φ‖ ≤ |o| * ‖φ‖`. -/
theorem norm_geneoOfMeasure_orbitIndicator_le [DecidableEq Y] (T : G →* K)
    (o : PermutantOrbit T) (φ : X → ℝ) :
    ‖geneoOfMeasure (orbitIndicatorMeasure T o) φ‖ ≤ (orbitCard T o : ℝ) * ‖φ‖ := by
  rw [← sum_abs_orbitIndicatorMeasure T o]
  exact norm_geneoOfMeasure_le (orbitIndicatorMeasure T o) φ

/-- Evaluation of `geneoOfMeasure (orbitIndicatorMeasure T o)` as the sum over `orbitFinset T o`.
-/
theorem geneoOfMeasure_orbitIndicator_eq_sum [DecidableEq Y] (T : G →* K)
    (o : PermutantOrbit T) (φ : X → ℝ) :
    geneoOfMeasure (orbitIndicatorMeasure T o) φ = ∑ h ∈ orbitFinset T o, φ ∘ h := by
  classical
  rw [geneoOfMeasure_eq_sum_smul]
  calc
    ∑ h : Y → X, orbitIndicatorMeasure T o {h} • (φ ∘ h)
      = ∑ h : Y → X, if PermutantOrbit.mk T h = o then φ ∘ h else 0 := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [orbitIndicatorMeasure_singleton]
        split_ifs <;> simp
    _ = ∑ h ∈ Finset.univ.filter (fun h : Y → X ↦ PermutantOrbit.mk T h = o), φ ∘ h := by
        rw [Finset.sum_filter]
    _ = ∑ h ∈ orbitFinset T o, φ ∘ h := by
        have hfilt : Finset.univ.filter (fun h : Y → X ↦ PermutantOrbit.mk T h = o) =
            orbitFinset T o := by
          ext h; simp
        rw [hfilt]

/-- Linear independence of the orbit indicator measures `{orbitIndicatorMeasure T o}`. -/
theorem orbitIndicatorMeasure_linearIndependent (T : G →* K) :
    LinearIndependent ℝ (orbitIndicatorMeasure T) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha o
  obtain ⟨h, rfl⟩ := PermutantOrbit.exists_rep o
  have hval := congrArg (fun μ : @SignedMeasure (Y → X) ⊤ ↦ μ {h}) ha
  rw [sum_signedMeasure_apply] at hval
  have hzero : (0 : @SignedMeasure (Y → X) ⊤) {h} = 0 := rfl
  rw [hzero] at hval
  have hsum : (∑ o' : PermutantOrbit T, (a o' • orbitIndicatorMeasure T o') {h}) =
      a (PermutantOrbit.mk T h) := by
    calc
      ∑ o' : PermutantOrbit T, (a o' • orbitIndicatorMeasure T o') {h}
        = ∑ o' : PermutantOrbit T, a o' * orbitIndicatorMeasure T o' {h} :=
          Finset.sum_congr rfl fun o' _ ↦ smul_signedMeasure_apply _ _ _
      _ = ∑ o' : PermutantOrbit T, if o' = PermutantOrbit.mk T h then a o' else 0 := by
          refine Finset.sum_congr rfl fun o' _ ↦ ?_
          by_cases ho' : PermutantOrbit.mk T h = o'
          · rw [orbitIndicatorMeasure_singleton_of_eq T ho', mul_one,
              ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne ho'.symm))]
          · rw [orbitIndicatorMeasure_singleton_of_ne T ho', mul_zero,
              ite_eq_right_iff.mpr (fun hne ↦ False.elim (ho' hne.symm))]
      _ = a (PermutantOrbit.mk T h) := by simp
  linarith

/-- Every generalized $T$-permutant measure is a linear combination of orbit indicator measures. -/
theorem permutantMeasure_eq_sum_orbitIndicator {T : G →* K} {μ : @SignedMeasure (Y → X) ⊤}
    (hμ : IsTPermutantMeasure T μ) :
    ∃ a : PermutantOrbit T → ℝ, μ = ∑ o : PermutantOrbit T, a o • orbitIndicatorMeasure T o := by
  classical
  let a : PermutantOrbit T → ℝ := fun o ↦
    μ (orbitFinset T o : Set (Y → X)) / (orbitCard T o : ℝ)
  have ha_eq : ∀ h : Y → X, a (PermutantOrbit.mk T h) = μ {h} := by
    intro h
    let _ : MeasurableSpace (Y → X) := ⊤
    have hconst : ∀ f ∈ orbitFinset T (PermutantOrbit.mk T h), μ {f} = μ {h} := by
      intro f hf
      rw [mem_orbitFinset_mk_iff] at hf
      exact hμ.eq_of_mem_permutantOrbit hf
    have hmeas : μ (orbitFinset T (PermutantOrbit.mk T h) : Set (Y → X)) =
        (orbitCard T (PermutantOrbit.mk T h) : ℝ) * μ {h} := by
      rw [signedMeasure_eq_sum_singleton μ]
      have hfilt : Finset.univ.filter (fun f : Y → X ↦ f ∈ (orbitFinset T
          (PermutantOrbit.mk T h) : Set (Y → X))) = orbitFinset T (PermutantOrbit.mk T h) := by
        ext f; simp
      rw [hfilt]
      calc
        ∑ f ∈ orbitFinset T (PermutantOrbit.mk T h), μ {f}
          = ∑ _f ∈ orbitFinset T (PermutantOrbit.mk T h), μ {h} :=
            Finset.sum_congr rfl fun f hf ↦ hconst f hf
        _ = (orbitCard T (PermutantOrbit.mk T h) : ℝ) * μ {h} := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
    have hpos : (orbitCard T (PermutantOrbit.mk T h) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (orbitCard_pos T (PermutantOrbit.mk T h)).ne'
    simp only [a]
    rw [hmeas, mul_div_cancel_left₀ _ hpos]
  refine ⟨a, signedMeasure_ext_singleton fun h ↦ ?_⟩
  rw [sum_signedMeasure_apply]
  calc
    μ {h} = a (PermutantOrbit.mk T h) := (ha_eq h).symm
    _ = ∑ o : PermutantOrbit T, if o = PermutantOrbit.mk T h then a o else 0 := by simp
    _ = ∑ o : PermutantOrbit T, a o * orbitIndicatorMeasure T o {h} := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        by_cases ho : PermutantOrbit.mk T h = o
        · rw [orbitIndicatorMeasure_singleton_of_eq T ho, mul_one,
            ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne ho.symm))]
        · rw [orbitIndicatorMeasure_singleton_of_ne T ho, mul_zero,
            ite_eq_right_iff.mpr (fun hne ↦ False.elim (ho hne.symm))]
    _ = ∑ o : PermutantOrbit T, (a o • orbitIndicatorMeasure T o) {h} :=
        Finset.sum_congr rfl fun o _ ↦ (smul_signedMeasure_apply _ _ _).symm

/-- The orbit indicator measures form a basis of the subspace `permutantMeasureSubmodule T` of
generalized $T$-permutant measures. -/
noncomputable def permutantMeasureBasis (T : G →* K) :
    Module.Basis (PermutantOrbit T) ℝ (permutantMeasureSubmodule T) :=
  let v : PermutantOrbit T → permutantMeasureSubmodule T :=
    fun o ↦ ⟨orbitIndicatorMeasure T o, isTPermutantMeasure_orbitIndicatorMeasure T o⟩
  have hli : LinearIndependent ℝ v := by
    refine LinearIndependent.of_comp (permutantMeasureSubmodule T).subtype ?_
    exact orbitIndicatorMeasure_linearIndependent T
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨μ, hμ⟩ _
    obtain ⟨a, ha⟩ := permutantMeasure_eq_sum_orbitIndicator hμ
    have heq : (⟨μ, hμ⟩ : permutantMeasureSubmodule T) = ∑ o : PermutantOrbit T, a o • v o := by
      refine Subtype.ext ?_
      change μ = ((∑ o : PermutantOrbit T, a o • v o : permutantMeasureSubmodule T) :
        @SignedMeasure (Y → X) ⊤)
      rw [ha, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun o _ ↦ rfl
    rw [heq]
    exact Submodule.sum_mem _ fun o _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  Module.Basis.mk hli hsp

@[simp]
theorem permutantMeasureBasis_apply (T : G →* K) (o : PermutantOrbit T) :
    ((permutantMeasureBasis T o : permutantMeasureSubmodule T) : @SignedMeasure (Y → X) ⊤) =
      orbitIndicatorMeasure T o := by
  dsimp [permutantMeasureBasis]
  rw [Module.Basis.mk_apply]

/-- Total variation / $\ell^1$ sum identity on the orbit basis:
`∑ h, |(∑ o, a o • orbitIndicatorMeasure T o) {h}| = ∑ o, |a o| * |o|`. -/
theorem sum_abs_sum_smul_orbitIndicatorMeasure [DecidableEq Y] (T : G →* K)
    (a : PermutantOrbit T → ℝ) :
    ∑ h : Y → X, |(∑ o : PermutantOrbit T, a o • orbitIndicatorMeasure T o) {h}| =
      ∑ o : PermutantOrbit T, |a o| * (orbitCard T o : ℝ) := by
  classical
  have hpt : ∀ h : Y → X,
      (∑ o : PermutantOrbit T, a o • orbitIndicatorMeasure T o) {h} =
        a (PermutantOrbit.mk T h) := by
    intro h
    rw [sum_signedMeasure_apply]
    calc
      ∑ o : PermutantOrbit T, (a o • orbitIndicatorMeasure T o) {h}
        = ∑ o : PermutantOrbit T, a o * orbitIndicatorMeasure T o {h} :=
          Finset.sum_congr rfl fun o _ ↦ smul_signedMeasure_apply _ _ _
      _ = ∑ o : PermutantOrbit T, if o = PermutantOrbit.mk T h then a o else 0 := by
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          by_cases ho : PermutantOrbit.mk T h = o
          · rw [orbitIndicatorMeasure_singleton_of_eq T ho, mul_one,
              ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne ho.symm))]
          · rw [orbitIndicatorMeasure_singleton_of_ne T ho, mul_zero,
              ite_eq_right_iff.mpr (fun hne ↦ False.elim (ho hne.symm))]
      _ = a (PermutantOrbit.mk T h) := by simp
  calc
    ∑ h : Y → X, |(∑ o : PermutantOrbit T, a o • orbitIndicatorMeasure T o) {h}|
      = ∑ h : Y → X, |a (PermutantOrbit.mk T h)| :=
        Finset.sum_congr rfl fun h _ ↦ by rw [hpt h]
    _ = ∑ o : PermutantOrbit T,
          ∑ _h ∈ Finset.univ.filter (fun h : Y → X ↦ PermutantOrbit.mk T h = o),
            |a (PermutantOrbit.mk T _h)| := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Y → X)))
          (t := (Finset.univ : Finset (PermutantOrbit T))) (g := PermutantOrbit.mk T)
          (fun _ _ ↦ Finset.mem_univ _)]
    _ = ∑ o : PermutantOrbit T, |a o| * (orbitCard T o : ℝ) := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        have hfilt : Finset.univ.filter (fun h : Y → X ↦ PermutantOrbit.mk T h = o) =
            orbitFinset T o := by
          ext h; simp
        rw [hfilt]
        calc
          ∑ h ∈ orbitFinset T o, |a (PermutantOrbit.mk T h)|
            = ∑ _h ∈ orbitFinset T o, |a o| :=
              Finset.sum_congr rfl fun h hh ↦ by rw [(mem_orbitFinset_iff T).mp hh]
          _ = (orbitCard T o : ℝ) * |a o| := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
          _ = |a o| * (orbitCard T o : ℝ) := mul_comm _ _

end OrbitMeasures

/-! ### 2. Corollary `\ref{cor:convexity}` -/

section CorollaryConvexity

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}

/-- Linearity of `geneoOfMeasure` over finite linear combinations of signed measures. -/
theorem geneoOfMeasure_sum_smul {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (ν : ι → @SignedMeasure (Y → X) ⊤) (φ : X → ℝ) :
    geneoOfMeasure (∑ i ∈ t, a i • ν i) φ = ∑ i ∈ t, a i • geneoOfMeasure (ν i) φ := by
  ext y
  rw [geneoOfMeasure_apply, Finset.sum_apply]
  calc
    ∑ h : Y → X, φ (h y) * (∑ i ∈ t, a i • ν i) {h}
      = ∑ h : Y → X, ∑ i ∈ t, (a i * (φ (h y) * ν i {h})) := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [sum_signedMeasure_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_signedMeasure_apply]
        ring
    _ = ∑ i ∈ t, a i * ∑ h : Y → X, φ (h y) * ν i {h} := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = ∑ i ∈ t, (a i • geneoOfMeasure (ν i) φ) y := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, geneoOfMeasure_apply]

/-- Assuming `T(G)` acts transitively on `Y`, linear GEOs `(F, T)` are precisely linear
combinations of `geneoOfMeasure (orbitIndicatorMeasure T o)` over `o : PermutantOrbit T`. -/
theorem isLinearGEO_iff_exists_orbitIndicator_sum {T : G →* K}
    (htrans : IsTransitiveOnTarget T) (F : (X → ℝ) → (Y → ℝ)) :
    IsLinearGEO T F ↔
      ∃ a : PermutantOrbit T → ℝ,
        ∀ φ : X → ℝ,
          F φ = ∑ o : PermutantOrbit T, a o • geneoOfMeasure (orbitIndicatorMeasure T o) φ := by
  constructor
  · intro hF
    obtain ⟨μ, hμ, hEq⟩ := (isLinearGEO_iff_exists_permutantMeasure htrans F).mp hF
    obtain ⟨a, rfl⟩ := permutantMeasure_eq_sum_orbitIndicator hμ
    refine ⟨a, fun φ ↦ ?_⟩
    rw [hEq φ, geneoOfMeasure_sum_smul]
  · rintro ⟨a, ha⟩
    let μ := ∑ o : PermutantOrbit T, a o • orbitIndicatorMeasure T o
    have hμ : IsTPermutantMeasure T μ :=
      (permutantMeasureSubmodule T).sum_mem fun o _ ↦
        (permutantMeasureSubmodule T).smul_mem (a o) (isTPermutantMeasure_orbitIndicatorMeasure T o)
    refine (isLinearGEO_iff_exists_permutantMeasure htrans F).mpr ⟨μ, hμ, fun φ ↦ ?_⟩
    rw [ha φ, geneoOfMeasure_sum_smul]

/-- Assuming `T(G)` acts transitively on `Y`, linear GENEOs `(F, T)` are precisely linear
combinations `∑ o, a o • geneoOfMeasure (orbitIndicatorMeasure T o)` satisfying
`∑ o, |a o| * |o| ≤ 1`. -/
theorem isLinearGENEO_iff_exists_orbitIndicator_sum {T : G →* K}
    (htrans : IsTransitiveOnTarget T) (F : (X → ℝ) → (Y → ℝ)) :
    IsLinearGENEO T F ↔
      ∃ a : PermutantOrbit T → ℝ,
        (∀ φ : X → ℝ,
          F φ = ∑ o : PermutantOrbit T, a o • geneoOfMeasure (orbitIndicatorMeasure T o) φ) ∧
        ∑ o : PermutantOrbit T, |a o| * (orbitCard T o : ℝ) ≤ 1 := by
  constructor
  · intro hF
    obtain ⟨μ, hμ, hEq, hnorm⟩ := (isLinearGENEO_iff_exists_permutantMeasure htrans F).mp hF
    obtain ⟨a, rfl⟩ := permutantMeasure_eq_sum_orbitIndicator hμ
    refine ⟨a, fun φ ↦ ?_, ?_⟩
    · rw [hEq φ, geneoOfMeasure_sum_smul]
    · rw [← sum_abs_sum_smul_orbitIndicatorMeasure T a]
      exact hnorm
  · rintro ⟨a, ha, hnorm⟩
    let μ := ∑ o : PermutantOrbit T, a o • orbitIndicatorMeasure T o
    have hμ : IsTPermutantMeasure T μ :=
      (permutantMeasureSubmodule T).sum_mem fun o _ ↦
        (permutantMeasureSubmodule T).smul_mem (a o) (isTPermutantMeasure_orbitIndicatorMeasure T o)
    refine (isLinearGENEO_iff_exists_permutantMeasure htrans F).mpr ⟨μ, hμ, fun φ ↦ ?_, ?_⟩
    · rw [ha φ, geneoOfMeasure_sum_smul]
    · rw [sum_abs_sum_smul_orbitIndicatorMeasure T a]
      exact hnorm

end CorollaryConvexity

end Papers.arxiv_2601_03910
