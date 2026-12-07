module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitendra Prajapati, "A counterexample to
   the Etzion-Silberstein conjecture", arXiv:2608.08478 (v2), https://arxiv.org/abs/2608.08478v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08478.Defs
public import Papers.arxiv_2608_08478.LowerBound
public import Papers.arxiv_2608_08478.RowCone
public import Papers.arxiv_2608_08478.Reduction
public import Papers.arxiv_2608_08478.SpreadClassification
public import Papers.arxiv_2608_08478.KernelFilterNonField
public import Papers.arxiv_2608_08478.KernelFilterField
import Mathlib.Logic.Relation

/-!
# Main Theorems: Counterexample to the Etzion--Silberstein Conjecture

This module assembles the full proof of the main results of Jitendra Prajapati's paper
*A counterexample to the Etzion--Silberstein conjecture* (`arXiv:2608.08478v2`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero
external SAT-oracle trust assumptions.

## Main declarations

* `Papers.arxiv_2608_08478.no_hasKernelLift`: no binary `[4 × 4, 12, 2]` MRD code admits a
  kernel lift.
* `Papers.arxiv_2608_08478.finrank_le_eleven_of_diagramE`: upper bound of Theorem 1
  (`thm:main`) — every binary rank-distance-`3` code supported on `diagramE` has dimension `≤ 11`.
* `Papers.arxiv_2608_08478.theorem_main`: full statement of Theorem 1 (`thm:main`).
* `Papers.arxiv_2608_08478.kappa_diagramE_eq_eleven` and
  `Papers.arxiv_2608_08478.not_etzionSilbersteinConjecture`: Corollary 6 — the maximum dimension
  on `diagramE` is `11 < 12 = diagramE.nuMin 3`, disproving
  `RankMetric.EtzionSilbersteinConjecture`.
* `Papers.arxiv_2608_08478.nuMin_diagramF6_eq_twelve` and
  `Papers.arxiv_2608_08478.kappa_diagramF6_eq_eleven`: Remark 7 (`rem:transpose`) for
  `diagramF6 = diagramE.transpose`.
* `Papers.arxiv_2608_08478.corollary_infinite_family`: Corollary 10 (`cor:infinite-family`) for
  the row-cone family `diagramEt t` and its transposes.
* `Papers.arxiv_2608_08478.exists_counterexample_every_distance`,
  `Papers.arxiv_2608_08478.exists_square_counterexample_every_distance`,
  `Papers.arxiv_2608_08478.exists_minimal_counterexample_every_distance`, and
  `Papers.arxiv_2608_08478.exists_irreducible_counterexample_of_mfdTransport`:
  Corollary 11 (`cor:every-distance`).

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`):
  - Theorem 1 (`thm:main`, lines 76--84; upper bound lines 349--357; lower bound lines 359--386)
  - Corollary 6 (lines 388--392)
  - Remark 7 (`rem:transpose`, lines 398--405)
  - Corollary 10 (`cor:infinite-family`, lines 496--523)
  - Corollary 11 (`cor:every-distance`, lines 538--553)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08478

/-! ### 1. Nonexistence of Any Kernel Lift and Theorem 1 (`thm:main`) -/

/-- No binary `[4 × 4, 12, 2]` MRD code admits a kernel-lift pair `(K, R)`. -/
theorem no_hasKernelLift
    (U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) :
    ¬ HasKernelLift U := by
  intro hU
  have hMRD : IsBinaryMRD12 U := by
    rw [hasKernelLift_iff] at hU
    rcases hU with ⟨K, R, hTriple⟩
    exact ((isKernelLiftTriple_iff U K R).mp hTriple).1
  let S := RankMetric.delsarteDual U
  have hS : IsSpreadCode4 S := isSpreadCode4_delsarteDual hMRD
  have hDualU : RankMetric.delsarteDual S = U := RankMetric.delsarteDual_delsarteDual U
  have hLiftS : HasKernelLift (RankMetric.delsarteDual S) := by rwa [hDualU]
  rcases exists_lrEquiv_three_spreads hS with hF | hII | hIII
  · exact not_hasKernelLift_mrdField
      (by rw [mrdField_def]; exact hasKernelLift_delsarteDual_of_lrEquiv hF hLiftS)
  · exact not_hasKernelLift_mrdII
      (by rw [mrdII_def]; exact hasKernelLift_delsarteDual_of_lrEquiv hII hLiftS)
  · exact not_hasKernelLift_mrdIII
      (by rw [mrdIII_def]; exact hasKernelLift_delsarteDual_of_lrEquiv hIII hLiftS)

/-- There is no binary `[\mathcal{E}, 12, 3]` Ferrers-diagram code. -/
theorem no_code_diagramE_12_3 :
    ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      IsRectFerrersCode (ZMod 2) diagramE 12 3 C := by
  rw [exists_code_diagramE_12_3_iff_kernelLift]
  rintro ⟨U, hU⟩
  exact no_hasKernelLift U hU

/-- **Theorem 1 (`thm:main`), upper bound**: Every binary linear code supported on `diagramE`
with minimum nonzero rank at least `3` has dimension at most `11`. -/
theorem finrank_le_eleven_of_diagramE
    {C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2))}
    (hsub : C ≤ diagramE.matrixSpace (ZMod 2))
    (hrank : ∀ A ∈ C, A ≠ 0 → 3 ≤ A.rank) :
    Module.finrank (ZMod 2) C ≤ 11 := by
  have hle12 : Module.finrank (ZMod 2) C ≤ 12 := by
    calc Module.finrank (ZMod 2) C
        ≤ diagramE.nuMin 3 := finrank_le_nuMin_rect diagramE (by omega) hsub hrank
      _ = 12 := nuMin_diagramE
  by_contra hgt
  have heq12 : Module.finrank (ZMod 2) C = 12 := by omega
  exact no_code_diagramE_12_3 ⟨C, isRectFerrersCode_iff.mpr ⟨hsub, heq12, hrank⟩⟩

/-- **Theorem 1 (`thm:main`), lower bound**: There exists an `11`-dimensional binary code
supported on `diagramE` with minimum nonzero rank `3`. -/
theorem exists_code_diagramE_eleven :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      IsRectFerrersCode (ZMod 2) diagramE 11 3 C :=
  ⟨codeE11, isRectFerrersCode_codeE11⟩

/-- **Theorem 1 (`thm:main`)**: Every binary linear code supported on `diagramE` with minimum
nonzero rank at least `3` has dimension at most `11`, and an `11`-dimensional such code exists. -/
theorem theorem_main :
    (∀ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      C ≤ diagramE.matrixSpace (ZMod 2) →
      (∀ A ∈ C, A ≠ 0 → 3 ≤ A.rank) →
      Module.finrank (ZMod 2) C ≤ 11) ∧
    (∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      IsRectFerrersCode (ZMod 2) diagramE 11 3 C) :=
  ⟨fun _ hsub hrank ↦ finrank_le_eleven_of_diagramE hsub hrank, exists_code_diagramE_eleven⟩

/-! ### 2. Corollary 6 and Disproof of `RankMetric.EtzionSilbersteinConjecture` -/

/-- **Corollary 6, part 1**: The maximum dimension of a binary rank-distance-`3` code supported on
`diagramE` is `11` (strictly below the Etzion--Silberstein bound `diagramE.nuMin 3 = 12`). -/
theorem kappa_diagramE_eq_eleven : kappa (ZMod 2) diagramE 3 = 11 := by
  apply le_antisymm
  · exact kappa_le_of_forall fun C hsub hrank ↦ finrank_le_eleven_of_diagramE hsub hrank
  · exact eleven_le_kappa_diagramE

/-- **Corollary 6, part 2**: No MFD code exists over `ZMod 2` for `(diagramE, 3)`. -/
theorem not_hasMFDCode_diagramE :
    ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      IsRectMFDCode (ZMod 2) diagramE 3 C := by
  rintro ⟨C, hC⟩
  rw [isRectMFDCode_iff, nuMin_diagramE] at hC
  exact no_code_diagramE_12_3 ⟨C, hC⟩

/-- The square embedding `diagramE.toSquare` fails the Etzion--Silberstein conjecture at distance
`3` over `ZMod 2`. -/
theorem not_etzionSilbersteinConjectureFor_diagramE :
    ¬ RankMetric.EtzionSilbersteinConjectureFor (ZMod 2) diagramE.toSquare 3 := by
  rw [etzionSilbersteinConjectureFor_toSquare_iff diagramE (by omega)]
  exact not_hasMFDCode_diagramE

/-- **Corollary 6, main disproof**: The Etzion--Silberstein conjecture is false. -/
theorem not_etzionSilbersteinConjecture : ¬ RankMetric.EtzionSilbersteinConjecture := by
  intro hES
  have h := (RankMetric.etzionSilbersteinConjecture_def.mp hES)
    (ZMod 2) (max 5 6) diagramE.toSquare 3 (by omega) (by decide)
  exact not_etzionSilbersteinConjectureFor_diagramE h

/-! ### 3. Remark 7 (`rem:transpose`): The Transposed Diagram `F_6 = Eᵀ` -/

/-- **Remark 7 (`rem:transpose`), bound**: The Etzion--Silberstein bound for `diagramF6` at
minimum rank distance `3` is `12`. -/
theorem nuMin_diagramF6_eq_twelve : diagramF6.nuMin 3 = 12 := by
  rw [diagramF6_def, RectFerrersDiagram.nuMin_transpose, nuMin_diagramE]

/-- **Remark 7 (`rem:transpose`), optimum**: The maximum dimension of a binary rank-distance-`3`
code supported on `diagramF6 = diagramE.transpose` is `11`. -/
theorem kappa_diagramF6_eq_eleven : kappa (ZMod 2) diagramF6 3 = 11 := by
  rw [diagramF6_def, kappa_transpose, kappa_diagramE_eq_eleven]

/-- **Remark 7 (`rem:transpose`), failure**: No MFD code exists over `ZMod 2` for `(diagramF6, 3)`.
-/
theorem not_hasMFDCode_diagramF6 :
    ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin 6) (Fin 5) (ZMod 2)),
      IsRectMFDCode (ZMod 2) diagramF6 3 C := by
  rintro ⟨C, hC⟩
  rw [isRectMFDCode_iff, nuMin_diagramF6_eq_twelve] at hC
  have hle : 12 ≤ kappa (ZMod 2) diagramF6 3 := le_kappa_of_isRectFerrersCode hC
  rw [kappa_diagramF6_eq_eleven] at hle
  omega

/-- The square embedding `diagramF6.toSquare` also fails the Etzion--Silberstein conjecture at
distance `3` over `ZMod 2`. -/
theorem not_etzionSilbersteinConjectureFor_diagramF6 :
    ¬ RankMetric.EtzionSilbersteinConjectureFor (ZMod 2) diagramF6.toSquare 3 := by
  rw [etzionSilbersteinConjectureFor_toSquare_iff diagramF6 (by omega)]
  exact not_hasMFDCode_diagramF6

/-! ### 4. Corollary 10 (`cor:infinite-family`): Row-Cone Counterexample Family -/

/-- **Corollary 10 (`cor:infinite-family`), optimum**: For every `t : ℕ`, the maximum dimension of
a binary rank-distance-`(t + 3)` code supported on `diagramEt t` is `11`. -/
theorem kappa_diagramEt_eq_eleven (t : ℕ) :
    kappa (ZMod 2) (diagramEt t) (t + 3) = 11 := by
  rw [kappa_diagramEt_eq_kappa_diagramE, kappa_diagramE_eq_eleven]

/-- **Corollary 10 (`cor:infinite-family`), transpose optimum**: For every `t : ℕ`, the maximum
dimension of a binary rank-distance-`(t + 3)` code supported on `(diagramEt t).transpose` is `11`.
-/
theorem kappa_diagramEt_transpose_eq_eleven (t : ℕ) :
    kappa (ZMod 2) (diagramEt t).transpose (t + 3) = 11 := by
  rw [kappa_diagramEt_transpose_eq, kappa_diagramE_eq_eleven]

/-- **Corollary 10 (`cor:infinite-family`)**: For every `t : ℕ`, both `diagramEt t` and its
transpose `(diagramEt t).transpose` have Etzion--Silberstein bound `12` and optimal binary
dimension `11` at minimum rank distance `t + 3`. -/
theorem corollary_infinite_family (t : ℕ) :
    (diagramEt t).nuMin (t + 3) = 12 ∧
    kappa (ZMod 2) (diagramEt t) (t + 3) = 11 ∧
    (diagramEt t).transpose.nuMin (t + 3) = 12 ∧
    kappa (ZMod 2) (diagramEt t).transpose (t + 3) = 11 :=
  ⟨nuMin_diagramEt t, kappa_diagramEt_eq_eleven t,
   nuMin_diagramEt_transpose t, kappa_diagramEt_transpose_eq_eleven t⟩

/-- For every `t : ℕ`, no MFD code exists over `ZMod 2` for `(diagramEt t, t + 3)`. -/
theorem not_hasMFDCode_diagramEt (t : ℕ) :
    ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin (5 + t)) (Fin (6 + 12 * t)) (ZMod 2)),
      IsRectMFDCode (ZMod 2) (diagramEt t) (t + 3) C := by
  rintro ⟨C, hC⟩
  rw [isRectMFDCode_iff, nuMin_diagramEt t] at hC
  have hle : 12 ≤ kappa (ZMod 2) (diagramEt t) (t + 3) := le_kappa_of_isRectFerrersCode hC
  rw [kappa_diagramEt_eq_eleven t] at hle
  omega

/-- For every `t : ℕ`, no MFD code exists over `ZMod 2` for `((diagramEt t).transpose, t + 3)`. -/
theorem not_hasMFDCode_diagramEt_transpose (t : ℕ) :
    ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin (6 + 12 * t)) (Fin (5 + t)) (ZMod 2)),
      IsRectMFDCode (ZMod 2) (diagramEt t).transpose (t + 3) C := by
  rintro ⟨C, hC⟩
  rw [isRectMFDCode_iff, nuMin_diagramEt_transpose t] at hC
  have hle : 12 ≤ kappa (ZMod 2) (diagramEt t).transpose (t + 3) :=
    le_kappa_of_isRectFerrersCode hC
  rw [kappa_diagramEt_transpose_eq_eleven t] at hle
  omega

/-! ### 5. Corollary 11 (`cor:every-distance`): Counterexamples at Every Distance `d ≥ 3` -/

/-- **Corollary 11 (`cor:every-distance`), rectangular form**: For every minimum rank distance
`d ≥ 3`, there exists a rectangular Ferrers diagram failing the Etzion--Silberstein bound over
`ZMod 2`. -/
theorem exists_counterexample_every_distance (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (D : RectFerrersDiagram m n),
      kappa (ZMod 2) D d < D.nuMin d ∧
      ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin m) (Fin n) (ZMod 2)),
        IsRectMFDCode (ZMod 2) D d C := by
  let t := d - 3
  have htd : t + 3 = d := by omega
  refine ⟨5 + t, 6 + 12 * t, diagramEt t, ?_, ?_⟩
  · rw [← htd, kappa_diagramEt_eq_eleven t, nuMin_diagramEt t]; omega
  · rw [← htd]; exact not_hasMFDCode_diagramEt t

/-- **Corollary 11 (`cor:every-distance`), canonical square `RankMetric.FerrersDiagram` form**:
For every minimum rank distance `d ≥ 3`, there exists a square Ferrers diagram `D` of order `N ≥ d`
failing `RankMetric.EtzionSilbersteinConjectureFor (ZMod 2) D d`. -/
theorem exists_square_counterexample_every_distance (d : ℕ) (hd : 3 ≤ d) :
    ∃ (N : ℕ) (D : RankMetric.FerrersDiagram N),
      1 ≤ d ∧ d ≤ N ∧ ¬ RankMetric.EtzionSilbersteinConjectureFor (ZMod 2) D d := by
  let t := d - 3
  have htd : t + 3 = d := by omega
  refine ⟨max (5 + t) (6 + 12 * t), (diagramEt t).toSquare, by omega, by omega, ?_⟩
  rw [etzionSilbersteinConjectureFor_toSquare_iff (diagramEt t) (by omega), ← htd]
  exact not_hasMFDCode_diagramEt t

/-- **Corollary 11 (`cor:every-distance`), cell-count-minimal form**: For every minimum rank
distance `d ≥ 3`, there exists a Ferrers diagram failing the Etzion--Silberstein bound over
`ZMod 2` that minimizes total cell count among all failing diagrams at distance `d`. -/
theorem exists_minimal_counterexample_every_distance (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (D : RectFerrersDiagram m n),
      (¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin m) (Fin n) (ZMod 2)),
        IsRectMFDCode (ZMod 2) D d C) ∧
      ∀ (m' n' : ℕ) (D' : RectFerrersDiagram m' n'),
        D'.cells.card < D.cells.card →
        ∃ C : Submodule (ZMod 2) (Matrix (Fin m') (Fin n') (ZMod 2)),
          IsRectMFDCode (ZMod 2) D' d C := by
  let P : ℕ → Prop := fun k ↦
    ∃ (m n : ℕ) (D : RectFerrersDiagram m n),
      D.cells.card = k ∧
      ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin m) (Fin n) (ZMod 2)),
        IsRectMFDCode (ZMod 2) D d C
  have hEx : ∃ k, P k := by
    obtain ⟨m, n, D, _, hfail⟩ := exists_counterexample_every_distance d hd
    exact ⟨D.cells.card, m, n, D, rfl, hfail⟩
  classical
  let k₀ := Nat.find hEx
  obtain ⟨m, n, D, hcard, hfail⟩ := Nat.find_spec hEx
  refine ⟨m, n, D, hfail, fun m' n' D' hlt ↦ ?_⟩
  by_contra hfail'
  have hlt' : D'.cells.card < k₀ := by omega
  exact Nat.find_min hEx hlt' ⟨m', n', D', rfl, hfail'⟩

/-- A packaged rectangular Ferrers diagram of unspecified dimensions `(m, n)`. -/
abbrev AnyRectFerrersDiagram : Type :=
  Σ m n : ℕ, RectFerrersDiagram m n

/-- **Corollary 11 (`cor:every-distance`), MFD-transport reduction**: For any reduction relation
`step` on rectangular Ferrers diagrams at fixed distance `d ≥ 3` that (1) transports MFD codes
forward along every directed edge and (2) reaches every diagram from a `step`-irreducible diagram,
there exists a `step`-irreducible Ferrers diagram failing the Etzion--Silberstein bound over
`ZMod 2`. This captures the exact reduction argument in the proof of Corollary 11 (citing
`[CN26, Proposition 3.1 and Corollary 3.13]`). -/
theorem exists_irreducible_counterexample_of_mfdTransport (d : ℕ) (hd : 3 ≤ d)
    (step : AnyRectFerrersDiagram → AnyRectFerrersDiagram → Prop)
    (hreach : ∀ Q : AnyRectFerrersDiagram,
      ∃ I : AnyRectFerrersDiagram,
        (¬ ∃ P : AnyRectFerrersDiagram, step P I) ∧
        Relation.ReflTransGen step I Q)
    (htransport : ∀ P Q : AnyRectFerrersDiagram, step P Q →
      (∃ C : Submodule (ZMod 2) (Matrix (Fin P.1) (Fin P.2.1) (ZMod 2)),
        IsRectMFDCode (ZMod 2) P.2.2 d C) →
      (∃ C : Submodule (ZMod 2) (Matrix (Fin Q.1) (Fin Q.2.1) (ZMod 2)),
        IsRectMFDCode (ZMod 2) Q.2.2 d C)) :
    ∃ I : AnyRectFerrersDiagram,
      (¬ ∃ P : AnyRectFerrersDiagram, step P I) ∧
      ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin I.1) (Fin I.2.1) (ZMod 2)),
        IsRectMFDCode (ZMod 2) I.2.2 d C := by
  obtain ⟨m, n, D, _, hfail⟩ := exists_counterexample_every_distance d hd
  obtain ⟨I, hIrr, hpath⟩ := hreach ⟨m, n, D⟩
  refine ⟨I, hIrr, fun hMFD ↦ hfail ?_⟩
  have hpush : ∀ {X Y : AnyRectFerrersDiagram},
      Relation.ReflTransGen step X Y →
      (∃ C : Submodule (ZMod 2) (Matrix (Fin X.1) (Fin X.2.1) (ZMod 2)),
        IsRectMFDCode (ZMod 2) X.2.2 d C) →
      (∃ C : Submodule (ZMod 2) (Matrix (Fin Y.1) (Fin Y.2.1) (ZMod 2)),
        IsRectMFDCode (ZMod 2) Y.2.2 d C) := by
    intro X Y hp
    induction hp with
    | refl => exact id
    | tail _ hstep ih => exact fun hX ↦ htransport _ _ hstep (ih hX)
  exact hpush hpath hMFD

/-- Concrete MFD-transporting reduction step at fixed distance `d`: strictly enlarging a Ferrers
diagram within the same bounding box `(m, n)` while preserving its Etzion--Silberstein bound
`nuMin d`. -/
def EqualBoundStrictSubdiagramStep (d : ℕ) (P Q : AnyRectFerrersDiagram) : Prop :=
  ∃ (hm : P.1 = Q.1) (hn : P.2.1 = Q.2.1),
    (∀ i j, (i, j) ∈ P.2.2.cells → (i.cast hm, j.cast hn) ∈ Q.2.2.cells) ∧
    P.2.2.cells.card < Q.2.2.cells.card ∧
    P.2.2.nuMin d = Q.2.2.nuMin d

/-- Unfolding lemma for `EqualBoundStrictSubdiagramStep`. -/
lemma equalBoundStrictSubdiagramStep_iff (d : ℕ) (P Q : AnyRectFerrersDiagram) :
    EqualBoundStrictSubdiagramStep d P Q ↔
      ∃ (hm : P.1 = Q.1) (hn : P.2.1 = Q.2.1),
        (∀ i j, (i, j) ∈ P.2.2.cells → (i.cast hm, j.cast hn) ∈ Q.2.2.cells) ∧
        P.2.2.cells.card < Q.2.2.cells.card ∧
        P.2.2.nuMin d = Q.2.2.nuMin d := by
  rfl

/-- Concrete instantiation of `exists_irreducible_counterexample_of_mfdTransport` on
`EqualBoundStrictSubdiagramStep d`, certifying non-vacuity of the abstract reduction theorem. -/
theorem exists_subdiagram_irreducible_counterexample_every_distance (d : ℕ) (hd : 3 ≤ d) :
    ∃ I : AnyRectFerrersDiagram,
      (¬ ∃ P : AnyRectFerrersDiagram, EqualBoundStrictSubdiagramStep d P I) ∧
      ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin I.1) (Fin I.2.1) (ZMod 2)),
        IsRectMFDCode (ZMod 2) I.2.2 d C := by
  refine exists_irreducible_counterexample_of_mfdTransport d hd
    (EqualBoundStrictSubdiagramStep d) ?_ ?_
  · intro Q
    have hwf : ∀ k (X : AnyRectFerrersDiagram), X.2.2.cells.card ≤ k →
        ∃ I : AnyRectFerrersDiagram,
          (¬ ∃ P : AnyRectFerrersDiagram, EqualBoundStrictSubdiagramStep d P I) ∧
          Relation.ReflTransGen (EqualBoundStrictSubdiagramStep d) I X := by
      intro k
      induction k with
      | zero =>
        intro X hX
        refine ⟨X, ?_, Relation.ReflTransGen.refl⟩
        rintro ⟨P, _, _, _, hlt, _⟩
        omega
      | succ k ih =>
        intro X hX
        by_cases hred : ∃ P : AnyRectFerrersDiagram, EqualBoundStrictSubdiagramStep d P X
        · rcases hred with ⟨P, hstep⟩
          rcases hstep with ⟨hm, hn, hsub, hlt, hnu⟩
          obtain ⟨I, hIrr, hpath⟩ := ih P (by omega)
          exact ⟨I, hIrr, Relation.ReflTransGen.tail hpath ⟨hm, hn, hsub, hlt, hnu⟩⟩
        · exact ⟨X, hred, Relation.ReflTransGen.refl⟩
    exact hwf Q.2.2.cells.card Q le_rfl
  · rintro ⟨m1, n1, D1⟩ ⟨m2, n2, D2⟩ hstep ⟨C, hC⟩
    dsimp only [EqualBoundStrictSubdiagramStep] at hstep
    rcases hstep with ⟨rfl, rfl, hsub, _, hnu⟩
    rw [isRectMFDCode_iff, isRectFerrersCode_iff] at hC
    refine ⟨C, isRectMFDCode_iff.mpr (isRectFerrersCode_iff.mpr ⟨?_, ?_, hC.2.2⟩)⟩
    · intro A hA
      have hA1 : A ∈ D1.matrixSpace (ZMod 2) := hC.1 hA
      rw [RectFerrersDiagram.mem_matrixSpace_iff] at hA1 ⊢
      intro i j hij
      exact hA1 i j fun hmem ↦ hij (hsub i j hmem)
    · rw [← hnu]; exact hC.2.1

end Papers.arxiv_2608_08478
