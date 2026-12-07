module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.CoupledHalfStep
public import Papers.arxiv_2609_16955.CouplingTime

/-!
# Coupled State Space, Coupling Invariant, and Active Transition Probabilities

This module defines the coupled state space `CoupledState n` (`(X_t, Y_t, u_t, v_t)`), the
component-agreement invariant `IsCoupledInvariant`, coalescence at $3$ active colors
(`eq_of_isCoupledInvariant_of_numColors_eq_three`), the initial state `initCoupledState`, and the
active-phase joint colored transition probabilities `coupledActiveProb` together with their left
and right `coloredMatrix n` marginals and invariant preservation.

## Main declarations

- `CoupledState`, `CoupledState.instFinite`, `CoupledState.instFintype`,
  `CoupledState.instDecidableEq`, `instMeasurableSpaceCoupledState`,
  `instDiscreteMeasurableSpaceCoupledState`: finite discrete state space for the multicolor
  coupling.
- `IsCoupledInvariant`, `isCoupledInvariant_iff`, `IsCoupledInvariant.sameColoredComponents`,
  `eq_of_isCoupledInvariant_of_numColors_eq_three`: coupling invariant and $3$-color coalescence.
- `initCoupledState`, `isCoupledInvariant_initCoupledState`: initial coupled configuration
  $(\mathrm{AddColors}(x), \mathrm{AddColors}(y), x, y)$.
- `coupledActiveProb`, `coupledActiveProb_nonneg`, `sum_coupledActiveProb_right`,
  `sum_coupledActiveProb_left`, `sameColoredComponents_of_coupledActiveProb_pos`: active-phase
  coupled transition weights, exact `coloredMatrix n` marginals, and invariant preservation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`),
Section 2.3 (`\label{s: definition of the two-step coupling}`, lines 1455–1466 and 2193–2216).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset Matrix Nat
open Finset MeasureTheory PhylogeneticTree ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Coupled State Space, Coupling Invariant, and Initial Configuration -/

/-- State space `(X, Y, u, v)` of the multicolor coupling on size-`n` colored and uncolored
cladograms: `X` and `Y` run the colored chain (absorbed at $3$ colors) while `u` and `v` run the
uncolored Aldous chain on $\mathcal{C}_n$. -/
@[ext]
structure CoupledState (n : ℕ) where
  /-- First colored cladogram coordinate $X_t \in \widetilde{\mathcal{C}}_n$. -/
  X : ColoredCladogram n
  /-- Second colored cladogram coordinate $Y_t \in \widetilde{\mathcal{C}}_n$. -/
  Y : ColoredCladogram n
  /-- First uncolored cladogram coordinate $u_t \in \mathcal{C}_n$. -/
  u : CladogramN n
  /-- Second uncolored cladogram coordinate $v_t \in \mathcal{C}_n$. -/
  v : CladogramN n

namespace CoupledState

private def toProd {n : ℕ} (s : CoupledState n) :
    ColoredCladogram n × ColoredCladogram n × CladogramN n × CladogramN n :=
  (s.X, s.Y, s.u, s.v)

/-- `CoupledState n` is finite for every `n`. -/
instance instFinite (n : ℕ) : Finite (CoupledState n) := by
  refine Finite.of_injective toProd fun s t h ↦ ?_
  have hx : s.X = t.X := congrArg Prod.fst h
  have hy : s.Y = t.Y := congrArg (fun p ↦ p.2.1) h
  have hu : s.u = t.u := congrArg (fun p ↦ p.2.2.1) h
  have hv : s.v = t.v := congrArg (fun p ↦ p.2.2.2) h
  cases s; cases t
  dsimp only at hx hy hu hv
  subst hx hy hu hv
  rfl

/-- Classical `Fintype` instance on `CoupledState n`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (CoupledState n) :=
  Fintype.ofFinite (CoupledState n)

/-- Classical `DecidableEq` instance on `CoupledState n`. -/
noncomputable instance instDecidableEq (n : ℕ) : DecidableEq (CoupledState n) :=
  Classical.decEq (CoupledState n)

end CoupledState

/-- Discrete measurable space structure on `CoupledState n`. -/
instance instMeasurableSpaceCoupledState (n : ℕ) : MeasurableSpace (CoupledState n) := ⊤

/-- Every subset of `CoupledState n` is measurable. -/
instance instDiscreteMeasurableSpaceCoupledState (n : ℕ) :
    DiscreteMeasurableSpace (CoupledState n) := ⟨fun _ ↦ trivial⟩

/-- Coupling invariant for `CoupledState n`: either the coupling is in the active colored phase
(`SameColoredComponents s.X s.Y`, $4 \le C(s.X)$, $s.u = s.X.\mathrm{forgetColors}$, and
$s.v = s.Y.\mathrm{forgetColors}$), or it has coalesced into the post-$T$ phase ($C(s.X) = 3$,
$s.X = s.Y$, and $s.u = s.v$). -/
def IsCoupledInvariant {n : ℕ} (s : CoupledState n) : Prop :=
  (SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
    s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors) ∨
  (¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v)

/-- Characterization of `IsCoupledInvariant`. -/
@[simp]
theorem isCoupledInvariant_iff {n : ℕ} (s : CoupledState n) :
    IsCoupledInvariant s ↔
      (SameColoredComponents s.X s.Y ∧ 4 ≤ s.X.numColors ∧
        s.u = s.X.forgetColors ∧ s.v = s.Y.forgetColors) ∨
      (¬ 4 ≤ s.X.numColors ∧ s.X = s.Y ∧ s.u = s.v) := by
  rw [IsCoupledInvariant]

/-- `IsCoupledInvariant s` implies `SameColoredComponents s.X s.Y`. -/
theorem IsCoupledInvariant.sameColoredComponents {n : ℕ} {s : CoupledState n}
    (h : IsCoupledInvariant s) : SameColoredComponents s.X s.Y := by
  rw [isCoupledInvariant_iff] at h
  rcases h with ⟨hXY, _⟩ | ⟨_, hXY, _⟩
  · exact hXY
  · exact hXY ▸ SameColoredComponents.refl s.X

/-- Coalescence at $3$ colors: whenever `IsCoupledInvariant s` and `s.X.numColors = 3`, both
colored and uncolored coordinates coincide (`s.X = s.Y` and `s.u = s.v`). -/
theorem eq_of_isCoupledInvariant_of_numColors_eq_three {n : ℕ} {s : CoupledState n}
    (hinv : IsCoupledInvariant s) (h3 : s.X.numColors = 3) : s.X = s.Y ∧ s.u = s.v := by
  rw [isCoupledInvariant_iff] at hinv
  rcases hinv with ⟨_, h4, _⟩ | ⟨_, hXY, huv⟩
  · omega
  · exact ⟨hXY, huv⟩

/-- Initial coupled state $(\mathrm{AddColors}(x), \mathrm{AddColors}(y), x, y)$. -/
noncomputable def initCoupledState {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) : CoupledState n where
  X := addColors hn x
  Y := addColors hn y
  u := x
  v := y

/-- First colored coordinate of `initCoupledState`. -/
@[simp]
theorem initCoupledState_X {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    (initCoupledState hn x y).X = addColors hn x := by rfl

/-- Second colored coordinate of `initCoupledState`. -/
@[simp]
theorem initCoupledState_Y {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    (initCoupledState hn x y).Y = addColors hn y := by rfl

/-- First uncolored coordinate of `initCoupledState`. -/
@[simp]
theorem initCoupledState_u {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    (initCoupledState hn x y).u = x := by rfl

/-- Second uncolored coordinate of `initCoupledState`. -/
@[simp]
theorem initCoupledState_v {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    (initCoupledState hn x y).v = y := by rfl

/-- `initCoupledState hn x y` satisfies `IsCoupledInvariant`. -/
theorem isCoupledInvariant_initCoupledState {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    IsCoupledInvariant (initCoupledState hn x y) := by
  rw [isCoupledInvariant_iff]
  refine Or.inl ⟨sameColoredComponents_addColors hn x y, ?_, ?_, ?_⟩
  · simp [hn]
  · simp
  · simp

/-! ### 2. Active-Phase Coupled Transition Weights and Marginals -/

/-- Joint colored transition probability $P_{\mathrm{coup}}((X, Y), (X', Y'))$ in the active phase
$C(X) = C(Y) \ge 4$. -/
noncomputable def coupledActiveProb {n : ℕ} (X Y : ColoredCladogram n)
    (h4X : 4 ≤ X.numColors) (hXY : SameColoredComponents X Y)
    (X' Y' : ColoredCladogram n) : ℝ :=
  have h4Y : 4 ≤ Y.numColors := hXY.numColors_eq ▸ h4X
  (1 / ((n * (2 * n - 5) : ℕ) : ℝ)) * ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
    let Xh := X.halfStep h4X ℓ
    let Yh := Y.halfStep h4Y ℓ
    let hXhYh := HalfStepColoredState.sameColoredComponents_halfStep hXY h4X h4Y ℓ
    (∑ p : Σ i : Xh.activeColors, (Xh.coloredTree i).Edge,
      if Xh.insertColorLeaf (.inl p) = X' ∧
          Yh.insertColorLeaf (.inl (HalfStepColoredState.coupledColorEdgeEquiv hXhYh p)) = Y'
        then 1 else 0) +
    if (#Xh.activeColors - 3 = 0) then 0 else
      (1 / ((#Xh.activeColors - 3 : ℕ) : ℝ)) *
        ∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
          ∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
            if Xh.insertColorLeaf (.inr e0) = X' ∧ Yh.insertColorLeaf (.inr f0) = Y'
              then 1 else 0

/-- Active-phase coupled transition probabilities are nonnegative. -/
theorem coupledActiveProb_nonneg {n : ℕ} {X Y : ColoredCladogram n}
    (h4X : 4 ≤ X.numColors) (hXY : SameColoredComponents X Y) (X' Y' : ColoredCladogram n) :
    0 ≤ coupledActiveProb X Y h4X hXY X' Y' := by
  unfold coupledActiveProb
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ add_nonneg ?_ ?_)
  · refine Finset.sum_nonneg fun _ _ ↦ ?_
    split_ifs <;> norm_num
  · split_ifs
    · norm_num
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

private lemma card_internalSkeleton_eq_sub_three {n : ℕ} {X' Y' : HalfStepColoredState n}
    (h : X'.SameColoredComponents Y') :
    Fintype.card (InternalSkeletonEdge Y'.skeleton Y'.three_le_card_activeColors) =
      #X'.activeColors - 3 := by
  rw [card_internalSkeletonEdge, ← h.activeColors_eq]

private lemma sum_edge_eq_sum_inl_add_inr {n : ℕ} (Xh : HalfStepColoredState n)
    (f : Xh.Edge → ℝ) :
    (∑ e : Xh.Edge, f e) =
      (∑ p : Σ i : Xh.activeColors, (Xh.coloredTree i).Edge, f (.inl p)) +
        ∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
          f (.inr e0) := by
  rw [← Fintype.sum_equiv Xh.edgeEquivSum.symm
    (fun e ↦ f (Xh.edgeEquivSum.symm e)) f (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun p _ ↦ congrArg f (Xh.edgeEquivSum_symm_inl p)
  · exact Finset.sum_congr rfl fun e0 _ ↦ congrArg f (Xh.edgeEquivSum_symm_inr e0)

/-- Summing `coupledActiveProb X Y` over `Y'` recovers the `X`-marginal `coloredMatrix n X X'`. -/
theorem sum_coupledActiveProb_right {n : ℕ} (_hn : 4 ≤ n) {X Y : ColoredCladogram n}
    (h4X : 4 ≤ X.numColors) (hXY : SameColoredComponents X Y) (X' : ColoredCladogram n) :
    (∑ Y' : ColoredCladogram n, coupledActiveProb X Y h4X hXY X' Y') =
      coloredMatrix n X X' := by
  classical
  rw [coloredMatrix_apply, coloredStepProb_of_four_le h4X]
  simp_rw [coupledActiveProb, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let h4Y : 4 ≤ Y.numColors := hXY.numColors_eq ▸ h4X
  let Xh := X.halfStep h4X ℓ
  let Yh := Y.halfStep h4Y ℓ
  let hXhYh := HalfStepColoredState.sameColoredComponents_halfStep hXY h4X h4Y ℓ
  rw [Finset.sum_add_distrib]
  have hinl :
      (∑ Y' : ColoredCladogram n, ∑ p : Σ i : Xh.activeColors, (Xh.coloredTree i).Edge,
        if Xh.insertColorLeaf (.inl p) = X' ∧
            Yh.insertColorLeaf (.inl (HalfStepColoredState.coupledColorEdgeEquiv hXhYh p)) = Y'
          then (1 : ℝ) else 0) =
      ∑ p : Σ i : Xh.activeColors, (Xh.coloredTree i).Edge,
        if Xh.insertColorLeaf (.inl p) = X' then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : Xh.insertColorLeaf (.inl p) = X' <;> simp [hp]
  have hinr :
      (∑ Y' : ColoredCladogram n,
        if (#Xh.activeColors - 3 = 0) then (0 : ℝ) else
          (1 / ((#Xh.activeColors - 3 : ℕ) : ℝ)) *
            ∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
              ∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
                if Xh.insertColorLeaf (.inr e0) = X' ∧ Yh.insertColorLeaf (.inr f0) = Y'
                  then 1 else 0) =
      ∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
        if Xh.insertColorLeaf (.inr e0) = X' then (1 : ℝ) else 0 := by
    by_cases hc3 : #Xh.activeColors - 3 = 0
    · simp only [hc3, ↓reduceIte, Finset.sum_const_zero]
      have hcard0 : Fintype.card
          (InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors) = 0 := by
        rw [card_internalSkeletonEdge, hc3]
      have _ : IsEmpty (InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors) :=
        Fintype.card_eq_zero_iff.mp hcard0
      simp
    · simp only [hc3, ↓reduceIte, ← Finset.mul_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e0 _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner : ∀ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
          (∑ Y' : ColoredCladogram n,
            if Xh.insertColorLeaf (.inr e0) = X' ∧ Yh.insertColorLeaf (.inr f0) = Y'
              then (1 : ℝ) else 0) =
          if Xh.insertColorLeaf (.inr e0) = X' then (1 : ℝ) else 0 := fun f0 ↦ by
        by_cases he : Xh.insertColorLeaf (.inr e0) = X' <;> simp [he]
      have hsum_f0 :
          (∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
            ∑ Y' : ColoredCladogram n,
              if Xh.insertColorLeaf (.inr e0) = X' ∧ Yh.insertColorLeaf (.inr f0) = Y'
                then (1 : ℝ) else 0) =
          ((#Xh.activeColors - 3 : ℕ) : ℝ) *
            if Xh.insertColorLeaf (.inr e0) = X' then (1 : ℝ) else 0 := by
        rw [Finset.sum_congr rfl fun f0 _ ↦ hinner f0, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, card_internalSkeleton_eq_sub_three hXhYh]
      rw [hsum_f0]
      have hc3_ne : ((#Xh.activeColors - 3 : ℕ) : ℝ) ≠ 0 := by positivity
      by_cases he : Xh.insertColorLeaf (.inr e0) = X'
      · simp only [he, ↓reduceIte]
        field_simp [hc3_ne]
      · simp [he]
  rw [hinl, hinr]
  have hsum_card :
      ((Finset.univ.filter fun e : Xh.Edge ↦ Xh.insertColorLeaf e = X').card : ℝ) =
        ∑ e : Xh.Edge, if Xh.insertColorLeaf e = X' then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hsum_card, sum_edge_eq_sum_inl_add_inr Xh
    (fun e ↦ if Xh.insertColorLeaf e = X' then (1 : ℝ) else 0)]

/-- Summing `coupledActiveProb X Y` over `X'` recovers the `Y`-marginal `coloredMatrix n Y Y'`. -/
theorem sum_coupledActiveProb_left {n : ℕ} (_hn : 4 ≤ n) {X Y : ColoredCladogram n}
    (h4X : 4 ≤ X.numColors) (hXY : SameColoredComponents X Y) (Y' : ColoredCladogram n) :
    (∑ X' : ColoredCladogram n, coupledActiveProb X Y h4X hXY X' Y') =
      coloredMatrix n Y Y' := by
  classical
  have h4Y : 4 ≤ Y.numColors := hXY.numColors_eq ▸ h4X
  rw [coloredMatrix_apply, coloredStepProb_of_four_le h4Y]
  simp_rw [coupledActiveProb, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let Xh := X.halfStep h4X ℓ
  let Yh := Y.halfStep h4Y ℓ
  let hXhYh := HalfStepColoredState.sameColoredComponents_halfStep hXY h4X h4Y ℓ
  let eqv := HalfStepColoredState.coupledColorEdgeEquiv hXhYh
  rw [Finset.sum_add_distrib]
  have hinl :
      (∑ X' : ColoredCladogram n, ∑ p : Σ i : Xh.activeColors, (Xh.coloredTree i).Edge,
        if Xh.insertColorLeaf (.inl p) = X' ∧ Yh.insertColorLeaf (.inl (eqv p)) = Y'
          then (1 : ℝ) else 0) =
      ∑ q : Σ j : Yh.activeColors, (Yh.coloredTree j).Edge,
        if Yh.insertColorLeaf (.inl q) = Y' then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv eqv
      (fun p ↦ ∑ X' : ColoredCladogram n,
        if Xh.insertColorLeaf (.inl p) = X' ∧ Yh.insertColorLeaf (.inl (eqv p)) = Y'
          then (1 : ℝ) else 0)
      (fun q ↦ if Yh.insertColorLeaf (.inl q) = Y' then (1 : ℝ) else 0) fun p ↦ ?_
    by_cases hq : Yh.insertColorLeaf (.inl (eqv p)) = Y' <;> simp [hq]
  have hinr :
      (∑ X' : ColoredCladogram n,
        if (#Xh.activeColors - 3 = 0) then (0 : ℝ) else
          (1 / ((#Xh.activeColors - 3 : ℕ) : ℝ)) *
            ∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
              ∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
                if Xh.insertColorLeaf (.inr e0) = X' ∧ Yh.insertColorLeaf (.inr f0) = Y'
                  then 1 else 0) =
      ∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
        if Yh.insertColorLeaf (.inr f0) = Y' then (1 : ℝ) else 0 := by
    by_cases hc3 : #Xh.activeColors - 3 = 0
    · simp only [hc3, ↓reduceIte, Finset.sum_const_zero]
      have hcard0 : Fintype.card
          (InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors) = 0 := by
        rw [card_internalSkeleton_eq_sub_three hXhYh, hc3]
      have _ : IsEmpty (InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors) :=
        Fintype.card_eq_zero_iff.mp hcard0
      simp
    · simp only [hc3, ↓reduceIte, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap :
          (∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
            ∑ X' : ColoredCladogram n,
              ∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
                if Xh.insertColorLeaf (.inr e0) = X' ∧ Yh.insertColorLeaf (.inr f0) = Y'
                  then (1 : ℝ) else 0) =
          ∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
            ∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
              if Yh.insertColorLeaf (.inr f0) = Y' then (1 : ℝ) else 0 := by
        calc (∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
              ∑ X' : ColoredCladogram n,
                ∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
                  if Xh.insertColorLeaf (.inr e0) = X' ∧ Yh.insertColorLeaf (.inr f0) = Y'
                    then (1 : ℝ) else 0)
            = ∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
                ∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
                  ∑ X' : ColoredCladogram n,
                    if Xh.insertColorLeaf (.inr e0) = X' ∧ Yh.insertColorLeaf (.inr f0) = Y'
                      then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun e0 _ ↦ Finset.sum_comm
          _ = ∑ f0 : InternalSkeletonEdge Yh.skeleton Yh.three_le_card_activeColors,
                ∑ e0 : InternalSkeletonEdge Xh.skeleton Xh.three_le_card_activeColors,
                  if Yh.insertColorLeaf (.inr f0) = Y' then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun f0 _ ↦ Finset.sum_congr rfl fun e0 _ ↦ ?_
              by_cases hf : Yh.insertColorLeaf (.inr f0) = Y' <;> simp [hf]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f0 _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_internalSkeletonEdge]
      have hc3_ne : ((#Xh.activeColors - 3 : ℕ) : ℝ) ≠ 0 := by positivity
      by_cases hf : Yh.insertColorLeaf (.inr f0) = Y'
      · simp only [hf, ↓reduceIte]
        field_simp [hc3_ne]
      · simp [hf]
  rw [hinl, hinr]
  have hsum_card :
      ((Finset.univ.filter fun e : Yh.Edge ↦ Yh.insertColorLeaf e = Y').card : ℝ) =
        ∑ e : Yh.Edge, if Yh.insertColorLeaf e = Y' then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hsum_card, sum_edge_eq_sum_inl_add_inr Yh
    (fun e ↦ if Yh.insertColorLeaf e = Y' then (1 : ℝ) else 0)]

/-- Positive `coupledActiveProb` transitions preserve `SameColoredComponents`. -/
theorem sameColoredComponents_of_coupledActiveProb_pos {n : ℕ}
    {X Y X' Y' : ColoredCladogram n} (h4X : 4 ≤ X.numColors) (hXY : SameColoredComponents X Y)
    (hpos : 0 < coupledActiveProb X Y h4X hXY X' Y') :
    SameColoredComponents X' Y' := by
  have h4Y : 4 ≤ Y.numColors := hXY.numColors_eq ▸ h4X
  have hnot : ¬ ∀ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
      (∀ p : Σ i : (X.halfStep h4X ℓ).activeColors, ((X.halfStep h4X ℓ).coloredTree i).Edge,
        ¬ ((X.halfStep h4X ℓ).insertColorLeaf (.inl p) = X' ∧
            (Y.halfStep h4Y ℓ).insertColorLeaf
              (.inl (HalfStepColoredState.coupledColorEdgeEquiv
                (HalfStepColoredState.sameColoredComponents_halfStep hXY h4X h4Y ℓ) p)) = Y')) ∧
      (∀ e0 : InternalSkeletonEdge (X.halfStep h4X ℓ).skeleton
          (X.halfStep h4X ℓ).three_le_card_activeColors,
        ∀ f0 : InternalSkeletonEdge (Y.halfStep h4Y ℓ).skeleton
            (Y.halfStep h4Y ℓ).three_le_card_activeColors,
          ¬ ((X.halfStep h4X ℓ).insertColorLeaf (.inr e0) = X' ∧
              (Y.halfStep h4Y ℓ).insertColorLeaf (.inr f0) = Y')) := by
    intro hall
    have hzero : coupledActiveProb X Y h4X hXY X' Y' = 0 := by
      unfold coupledActiveProb
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ℓ _ ↦ ?_)
      obtain ⟨h1, h2⟩ := hall ℓ
      have hs1 :
          (∑ p : Σ i : (X.halfStep h4X ℓ).activeColors,
              ((X.halfStep h4X ℓ).coloredTree i).Edge,
            if (X.halfStep h4X ℓ).insertColorLeaf (.inl p) = X' ∧
                (Y.halfStep h4Y ℓ).insertColorLeaf
                  (.inl (HalfStepColoredState.coupledColorEdgeEquiv
                    (HalfStepColoredState.sameColoredComponents_halfStep hXY h4X h4Y ℓ) p)) = Y'
              then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [h1 p]
      have hs2 :
          (if (#(X.halfStep h4X ℓ).activeColors - 3 = 0) then (0 : ℝ) else
            (1 / ((#(X.halfStep h4X ℓ).activeColors - 3 : ℕ) : ℝ)) *
              ∑ e0, ∑ f0, if (X.halfStep h4X ℓ).insertColorLeaf (.inr e0) = X' ∧
                  (Y.halfStep h4Y ℓ).insertColorLeaf (.inr f0) = Y'
                then 1 else 0) = 0 := by
        split_ifs
        · rfl
        · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e0 _ ↦
            Finset.sum_eq_zero fun f0 _ ↦ by simp [h2 e0 f0])
      change (∑ p : Σ i : (X.halfStep h4X ℓ).activeColors,
          ((X.halfStep h4X ℓ).coloredTree i).Edge, _) +
        (if (#(X.halfStep h4X ℓ).activeColors - 3 = 0) then (0 : ℝ) else _) = 0
      rw [hs1, hs2, add_zero]
    linarith
  push Not at hnot
  obtain ⟨ℓ, hℓ⟩ := hnot
  let Xh := X.halfStep h4X ℓ
  let Yh := Y.halfStep h4Y ℓ
  let hXhYh := HalfStepColoredState.sameColoredComponents_halfStep hXY h4X h4Y ℓ
  by_cases hp : ∃ p : Σ i : Xh.activeColors, (Xh.coloredTree i).Edge,
      Xh.insertColorLeaf (.inl p) = X' ∧
        Yh.insertColorLeaf (.inl (HalfStepColoredState.coupledColorEdgeEquiv hXhYh p)) = Y'
  · obtain ⟨p, rfl, rfl⟩ := hp
    exact HalfStepColoredState.sameColoredComponents_insertColorLeaf_inl hXhYh p
  · obtain ⟨e0, f0, rfl, rfl⟩ := hℓ (fun p hpa hpb ↦ hp ⟨p, hpa, hpb⟩)
    exact HalfStepColoredState.sameColoredComponents_insertColorLeaf_inr hXhYh e0 f0

end Papers.arxiv_2609_16955
