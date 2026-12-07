module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James L. Borg, Irene Sciriha, Zoia Sherman,
   "A Note on the Laplacian Eigenvectors of Threshold Graphs", arXiv:2605.03645,
   https://arxiv.org/abs/2605.03645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition
public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.RowLens

public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Ferrers–Young Diagrams, Durfee Squares, and Threshold Forbidden-Subgraph Exclusion

Formalization of degree sequences, Ferrers–Young diagrams, conjugate degree sequences,
Durfee square conditions, $P$-$Q$-$R^t$ shape decompositions, and the deduction of
`IsThresholdGraph` and `{P₄, C₄, 2K₂}`-freeness from the Durfee condition from Borg, Sciriha,
and Sherman (`arXiv:2605.03645v2`).

## Main declarations

* `Papers.arxiv_2605_03645.degOrderEquiv`, `Papers.arxiv_2605_03645.degSeq`,
  `Papers.arxiv_2605_03645.degreeDiagram`, `Papers.arxiv_2605_03645.degreeDiagram_unique`,
  `Papers.arxiv_2605_03645.iso_degreeDiagram_eq`, `Papers.arxiv_2605_03645.conjDegSeq`,
  `Papers.arxiv_2605_03645.conjDegSeq_eq_colLen_degreeDiagram`,
  `Papers.arxiv_2605_03645.durfee_le_rowLen_zero`,
  `Papers.arxiv_2605_03645.mem_durfeeSquare_of_lt`
* `Papers.arxiv_2605_03645.HasThresholdDurfeeCond`,
  `Papers.arxiv_2605_03645.HasThresholdFYDShape`,
  `Papers.arxiv_2605_03645.mem_degreeDiagram_iff_of_hasThresholdFYDShape`,
  `Papers.arxiv_2605_03645.colLen_lt_durfee_iff_durfeeBottomLeg_eq_consRow`,
  `Papers.arxiv_2605_03645.hasThresholdDurfeeCond_iff_hasThresholdFYDShape`
* `Papers.arxiv_2605_03645.isThresholdGraph_of_hasThresholdDurfeeCond`,
  `Papers.arxiv_2605_03645.forbidden_of_hasThresholdDurfeeCond`

## Source correspondence

* Section 2.1, Ferrers–Young diagrams, conjugate degree sequence, Durfee square, and Figure 3(a)
  (`SpectralTechnqsNSGVertxLab.tex`, lines 278–300): `degreeDiagram`, `conjDegSeq`,
  `HasThresholdDurfeeCond`, `HasThresholdFYDShape`, `mem_degreeDiagram_iff_of_hasThresholdFYDShape`
* Section 2.1, Theorem 2.6 parts (i)–(iii) (`SpectralTechnqsNSGVertxLab.tex`, lines 301–311):
  `hasThresholdDurfeeCond_iff_hasThresholdFYDShape`, `isThresholdGraph_of_hasThresholdDurfeeCond`,
  `forbidden_of_hasThresholdDurfeeCond`

## Formalization Notes

* None.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2605_03645

/-! ### 1. Degree Sequence, Ferrers–Young Diagram, and Conjugate Degree Sequence -/

section DegreeDiagram

variable {V : Type*} [Fintype V]

/-- A bijection `Fin (Fintype.card V) ≃ V` ordering vertices of `G` by non-increasing degree. -/
@[expose, nolint defsWithUnderscore]
noncomputable def degOrderEquiv (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) ≃ V :=
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  (Tuple.sort (fun i ↦ OrderDual.toDual (G.degree (e i)))).trans e

/-- Definitional expansion of `degOrderEquiv`. -/
theorem degOrderEquiv_def (G : SimpleGraph V) [DecidableRel G.Adj] : degOrderEquiv G =
      let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      (Tuple.sort (fun i ↦ OrderDual.toDual (G.degree (e i)))).trans e := rfl

/-- The non-increasing degree sequence `degSeq G : Fin (Fintype.card V) → ℕ` of `G`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def degSeq (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : ℕ :=
  G.degree (degOrderEquiv G i)

/-- Definitional expansion of `degSeq`. -/
theorem degSeq_def (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    degSeq G i = G.degree (degOrderEquiv G i) := rfl

/-- Evaluation of `degSeq`. -/
@[simp, grind =]
theorem degSeq_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    degSeq G i = G.degree (degOrderEquiv G i) := rfl

/-- The degree sequence `degSeq G` is antitone (non-increasing). -/
theorem antitone_degSeq (G : SimpleGraph V) [DecidableRel G.Adj] : Antitone (degSeq G) := by
  intro i j hij
  exact Tuple.monotone_sort
    (fun k ↦ OrderDual.toDual (G.degree ((Fintype.equivFin V).symm k))) hij

/-- The Ferrers–Young diagram of `G`, whose `i`-th row length is the `i`-th largest vertex
degree of `G`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def degreeDiagram (G : SimpleGraph V) [DecidableRel G.Adj] : YoungDiagram :=
  YoungDiagram.ofRowLensFin (degSeq G) (antitone_degSeq G)

/-- Definitional expansion of `degreeDiagram`. -/
theorem degreeDiagram_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeDiagram G = YoungDiagram.ofRowLensFin (degSeq G) (antitone_degSeq G) := rfl

/-- For `i : Fin (Fintype.card V)`, the `i`-th row length of `degreeDiagram G` is `degSeq G i`. -/
@[simp, grind =]
theorem rowLen_degreeDiagram (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : (degreeDiagram G).rowLen i = degSeq G i :=
  YoungDiagram.rowLen_ofRowLensFin (degSeq G) (antitone_degSeq G) i

/-- Rows of `degreeDiagram G` at index `i ≥ Fintype.card V` are empty. -/
theorem rowLen_degreeDiagram_eq_zero_of_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {i : ℕ} (hi : Fintype.card V ≤ i) : (degreeDiagram G).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (degSeq G) (antitone_degSeq G) hi

/-- Every row of `degreeDiagram G` has length at most `Fintype.card V - 1`. -/
theorem rowLen_degreeDiagram_le_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    (degreeDiagram G).rowLen i ≤ Fintype.card V - 1 := by
  by_cases hi : i < Fintype.card V
  · have hrow := rowLen_degreeDiagram G ⟨i, hi⟩; rw [Fin.val_mk] at hrow; rw [hrow, degSeq_apply]
    have := G.degree_lt_card_verts (degOrderEquiv G ⟨i, hi⟩); omega
  · rw [rowLen_degreeDiagram_eq_zero_of_le G (not_lt.mp hi)]; exact Nat.zero_le _

/-- The number of nonempty rows of `degreeDiagram G` is at most `Fintype.card V`. -/
theorem colLen_zero_degreeDiagram_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeDiagram G).colLen 0 ≤ Fintype.card V :=
  YoungDiagram.colLen_zero_ofRowLensFin_le (degSeq G) (antitone_degSeq G)

/-- The Durfee square side length of any Young diagram `μ` is at most `μ.colLen 0`. -/
theorem durfee_le_colLen_zero (μ : YoungDiagram) : μ.durfee ≤ μ.colLen 0 := by
  rcases Nat.eq_zero_or_pos μ.durfee with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have := YoungDiagram.lt_colLen_zero_of_mem
      (YoungDiagram.lt_durfee_iff.mp (Nat.sub_lt hpos Nat.one_pos)); omega

/-- The Durfee square side length of any Young diagram `μ` is at most `μ.rowLen 0`. -/
theorem durfee_le_rowLen_zero (μ : YoungDiagram) : μ.durfee ≤ μ.rowLen 0 := by
  simpa [YoungDiagram.colLen_transpose] using durfee_le_colLen_zero μ.transpose

/-- The Durfee square side length of `degreeDiagram G` is at most `Fintype.card V`. -/
theorem durfee_degreeDiagram_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeDiagram G).durfee ≤ Fintype.card V :=
  (durfee_le_colLen_zero (degreeDiagram G)).trans (colLen_zero_degreeDiagram_le G)

/-- Two antitone `Fin n → ℕ` tuples that differ by a permutation produce the same Young diagram. -/
theorem ofRowLensFin_eq_of_perm {n : ℕ} (f₁ f₂ : Fin n → ℕ) (hf₁ : Antitone f₁)
    (hf₂ : Antitone f₂) (π : Equiv.Perm (Fin n)) (hπ : ∀ i, f₁ i = f₂ (π i)) :
    YoungDiagram.ofRowLensFin f₁ hf₁ = YoungDiagram.ofRowLensFin f₂ hf₂ := by
  rw [← (YoungDiagram.ofRowLensFin f₁ hf₁).transpose_transpose,
    ← (YoungDiagram.ofRowLensFin f₂ hf₂).transpose_transpose]
  congr 1; refine YoungDiagram.rowLen_injective (funext fun j ↦ ?_)
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_ofRowLensFin, YoungDiagram.colLen_ofRowLensFin]
  exact Finset.card_equiv π fun i ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ]

/-- `degreeDiagram G` is independent of the choice of non-increasing vertex ordering `σ`. -/
theorem degreeDiagram_unique (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) (hσ : Antitone (fun i ↦ G.degree (σ i))) :
    YoungDiagram.ofRowLensFin (fun i ↦ G.degree (σ i)) hσ = degreeDiagram G :=
  ofRowLensFin_eq_of_perm (fun i ↦ G.degree (σ i)) (degSeq G) hσ (antitone_degSeq G)
    (σ.trans (degOrderEquiv G).symm) fun i ↦ by dsimp [degSeq]; rw [Equiv.apply_symm_apply]

/-- Graph isomorphisms preserve `degreeDiagram`. -/
theorem iso_degreeDiagram_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    degreeDiagram G = degreeDiagram H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  let σ : Fin (Fintype.card V) ≃ V := (finCongr hcard).trans ((degOrderEquiv H).trans e.symm)
  have hσ : Antitone (fun i ↦ G.degree (σ i)) := fun i j hij ↦ by
    change G.degree (e.symm (degOrderEquiv H (finCongr hcard i))) ≥
      G.degree (e.symm (degOrderEquiv H (finCongr hcard j)))
    rw [e.symm.degree_eq, e.symm.degree_eq]; exact antitone_degSeq H (Fin.val_le_of_le hij)
  rw [← degreeDiagram_unique G σ hσ]; refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
  by_cases hk : k < Fintype.card V
  · have h1 := YoungDiagram.rowLen_ofRowLensFin (fun i ↦ G.degree (σ i)) hσ ⟨k, hk⟩
    have h2 := rowLen_degreeDiagram H ⟨k, hcard ▸ hk⟩
    rw [Fin.val_mk] at h1 h2; rw [h1, h2]; exact e.symm.degree_eq _
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hk),
      rowLen_degreeDiagram_eq_zero_of_le H (hcard ▸ not_lt.mp hk)]

/-- The `k`-th conjugate degree `conjDegSeq G k` (in `0`-based indexing, corresponding to
`ρ*_{k+1}`), defined as the number of vertices of `G` of degree at least `k + 1`. -/
@[expose, nolint defsWithUnderscore]
def conjDegSeq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : V ↦ k + 1 ≤ G.degree v).card

/-- Definitional expansion of `conjDegSeq`. -/
theorem conjDegSeq_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    conjDegSeq G k = (Finset.univ.filter fun v : V ↦ k + 1 ≤ G.degree v).card := rfl

/-- Evaluation of `conjDegSeq`. -/
@[simp, grind =]
theorem conjDegSeq_apply (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    conjDegSeq G k = (Finset.univ.filter fun v : V ↦ k + 1 ≤ G.degree v).card := rfl

/-- The `k`-th conjugate degree `conjDegSeq G k` equals the `k`-th column length of
`degreeDiagram G`. -/
theorem conjDegSeq_eq_colLen_degreeDiagram (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    conjDegSeq G k = (degreeDiagram G).colLen k := by
  rw [conjDegSeq_def, degreeDiagram_def, YoungDiagram.colLen_ofRowLensFin]
  refine Finset.card_equiv (degOrderEquiv G).symm fun v ↦ ?_
  rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  rw [degSeq_apply, Equiv.apply_symm_apply]; exact Nat.succ_le_iff

/-- Every column of `degreeDiagram G` has length at most `Fintype.card V`. -/
theorem colLen_degreeDiagram_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (degreeDiagram G).colLen k ≤ Fintype.card V :=
  YoungDiagram.colLen_ofRowLensFin_le (degSeq G) (antitone_degSeq G) k

end DegreeDiagram

/-! ### 2. Durfee Condition and $P$-$Q$-$R^t$ Decomposition -/

section DurfeeAndShape

variable {V : Type*} [Fintype V]

/-- Characterization (i) of threshold graphs via conjugate degrees over the Durfee square:
for every `0`-indexed column `i < (degreeDiagram G).durfee`, `conjDegSeq G i = rowLen i + 1`. -/
@[expose, nolint defsWithUnderscore]
def HasThresholdDurfeeCond (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ i : ℕ, i < (degreeDiagram G).durfee → conjDegSeq G i = (degreeDiagram G).rowLen i + 1

/-- Definitional expansion of `HasThresholdDurfeeCond`. -/
theorem hasThresholdDurfeeCond_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasThresholdDurfeeCond G = (∀ i : ℕ, i < (degreeDiagram G).durfee →
        conjDegSeq G i = (degreeDiagram G).rowLen i + 1) := rfl

/-- Logical characterization of `HasThresholdDurfeeCond`. -/
@[simp, grind =]
theorem hasThresholdDurfeeCond_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasThresholdDurfeeCond G ↔ ∀ i : ℕ, i < (degreeDiagram G).durfee →
        conjDegSeq G i = (degreeDiagram G).rowLen i + 1 := Iff.rfl

/-- Characterization (ii) of threshold graphs via the $P$-$Q$-$R^t$ Ferrers–Young diagram shape:
the bottom leg below the $s \times s$ Durfee square $P$ is obtained by prepending a row $Q$ of
length $s$ to the transposed right arm $R^t$. -/
@[expose, nolint defsWithUnderscore]
def HasThresholdFYDShape (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (degreeDiagram G).durfeeBottomLeg =
    YoungDiagram.consRow (degreeDiagram G).durfee (degreeDiagram G).durfeeRightArm
      (degreeDiagram G).durfeeRightArm_rowLen_zero_le

/-- Definitional expansion of `HasThresholdFYDShape`. -/
theorem hasThresholdFYDShape_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasThresholdFYDShape G = ((degreeDiagram G).durfeeBottomLeg =
        YoungDiagram.consRow (degreeDiagram G).durfee (degreeDiagram G).durfeeRightArm
          (degreeDiagram G).durfeeRightArm_rowLen_zero_le) := rfl

/-- Logical characterization of `HasThresholdFYDShape`. -/
@[simp, grind =]
theorem hasThresholdFYDShape_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasThresholdFYDShape G ↔ (degreeDiagram G).durfeeBottomLeg =
        YoungDiagram.consRow (degreeDiagram G).durfee (degreeDiagram G).durfeeRightArm
          (degreeDiagram G).durfeeRightArm_rowLen_zero_le := Iff.rfl

/-- Every cell `(i, j)` in the $s \times s$ Durfee square `[0, s)^2` belongs to `μ`. -/
theorem mem_durfeeSquare_of_lt {μ : YoungDiagram} {i j : ℕ}
    (hi : i < μ.durfee) (hj : j < μ.durfee) : (i, j) ∈ μ :=
  YoungDiagram.le_durfee_iff_subset.mp le_rfl i hi j hj

/-- Every row `i < μ.durfee` has length at least `μ.durfee`. -/
theorem durfee_le_rowLen_of_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.durfee ≤ μ.rowLen i := by
  have hpos : 0 < μ.durfee := lt_of_le_of_lt (Nat.zero_le i) hi
  have := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem
    (Nat.lt_succ_iff.mp (Nat.sub_add_cancel hpos ▸ hi)) le_rfl
    (YoungDiagram.lt_durfee_iff.mp (Nat.sub_lt hpos Nat.one_pos)))
  omega

/-- Every column `j < μ.durfee` has length at least `μ.durfee`. -/
theorem durfee_le_colLen_of_lt {μ : YoungDiagram} {j : ℕ} (hj : j < μ.durfee) :
    μ.durfee ≤ μ.colLen j := by
  simpa [YoungDiagram.rowLen_transpose, YoungDiagram.durfee_transpose] using
    durfee_le_rowLen_of_lt (μ := μ.transpose) (by simpa [YoungDiagram.durfee_transpose] using hj)

/-- The `k`-th row length of `μ.durfeeBottomLeg` equals `μ.rowLen (μ.durfee + k)`. -/
theorem rowLen_durfeeBottomLeg (μ : YoungDiagram) (k : ℕ) :
    μ.durfeeBottomLeg.rowLen k = μ.rowLen (μ.durfee + k) := by
  apply le_antisymm
  · by_contra! hlt; have h := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    rw [YoungDiagram.mem_durfeeBottomLeg, YoungDiagram.mem_iff_lt_rowLen] at h; exact lt_irrefl _ h
  · by_contra! hlt; have h := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    rw [← YoungDiagram.mem_durfeeBottomLeg (c := (k, μ.durfeeBottomLeg.rowLen k)),
      YoungDiagram.mem_iff_lt_rowLen] at h; exact lt_irrefl _ h

/-- The `k`-th row length of `μ.durfeeRightArm` equals `μ.colLen (μ.durfee + k)`. -/
theorem rowLen_durfeeRightArm (μ : YoungDiagram) (k : ℕ) :
    μ.durfeeRightArm.rowLen k = μ.colLen (μ.durfee + k) := by
  simpa [YoungDiagram.durfeeRightArm_transpose, YoungDiagram.rowLen_transpose,
    YoungDiagram.durfee_transpose] using rowLen_durfeeBottomLeg μ.transpose k

/-- Under `HasThresholdFYDShape G`, row `s` (where `s = (degreeDiagram G).durfee`) has length `s`.
-/
theorem rowLen_degreeDiagram_durfee_of_hasThresholdFYDShape
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : HasThresholdFYDShape G) :
    (degreeDiagram G).rowLen (degreeDiagram G).durfee = (degreeDiagram G).durfee := by
  have h := congrArg (fun ν : YoungDiagram ↦ ν.rowLen 0) ((hasThresholdFYDShape_iff G).mp hG)
  rwa [rowLen_durfeeBottomLeg, add_zero, YoungDiagram.rowLen_consRow_zero] at h

/-- Under `HasThresholdFYDShape G`, rows below row `s` match the rows of `durfeeRightArm` ($R^t$).
-/
theorem rowLen_degreeDiagram_durfee_add_succ_of_hasThresholdFYDShape
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : HasThresholdFYDShape G) (k : ℕ) :
    (degreeDiagram G).rowLen ((degreeDiagram G).durfee + k + 1) =
      (degreeDiagram G).durfeeRightArm.rowLen k := by
  have h := congrArg (fun ν : YoungDiagram ↦ ν.rowLen (k + 1)) ((hasThresholdFYDShape_iff G).mp hG)
  rwa [rowLen_durfeeBottomLeg, YoungDiagram.rowLen_consRow_succ, ← add_assoc] at h

/-- Explicit four-region cell decomposition $P \sqcup R \sqcup Q \sqcup R^t$ of `degreeDiagram G`
under `HasThresholdFYDShape G`. -/
theorem mem_degreeDiagram_iff_of_hasThresholdFYDShape
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : HasThresholdFYDShape G) (c : ℕ × ℕ) :
    c ∈ degreeDiagram G ↔ (c.1 < (degreeDiagram G).durfee ∧ c.2 < (degreeDiagram G).durfee) ∨
        ((degreeDiagram G).durfee ≤ c.2 ∧
          (c.2 - (degreeDiagram G).durfee, c.1) ∈ (degreeDiagram G).durfeeRightArm) ∨
        (c.1 = (degreeDiagram G).durfee ∧ c.2 < (degreeDiagram G).durfee) ∨
        ((degreeDiagram G).durfee < c.1 ∧
          (c.1 - (degreeDiagram G).durfee - 1, c.2) ∈ (degreeDiagram G).durfeeRightArm) := by
  let μ := degreeDiagram G; let s := μ.durfee
  change c ∈ μ ↔ (c.1 < s ∧ c.2 < s) ∨ (s ≤ c.2 ∧ (c.2 - s, c.1) ∈ μ.durfeeRightArm) ∨
    (c.1 = s ∧ c.2 < s) ∨ (s < c.1 ∧ (c.1 - s - 1, c.2) ∈ μ.durfeeRightArm)
  conv_lhs => rw [(YoungDiagram.ofDurfeeDecomp_durfee μ).symm, YoungDiagram.mem_ofDurfeeDecomp]
  have hleg : c.1 ≥ s → ((c.1 - s, c.2) ∈ μ.durfeeBottomLeg ↔
      (c.1 = s ∧ c.2 < s) ∨ (s < c.1 ∧ (c.1 - s - 1, c.2) ∈ μ.durfeeRightArm)) := fun hc1 ↦ by
    rw [((hasThresholdFYDShape_iff G).mp hG), YoungDiagram.mem_iff_lt_rowLen]
    rcases eq_or_lt_of_le hc1 with hc1_eq | hlt
    · rw [← hc1_eq, Nat.sub_self, YoungDiagram.rowLen_consRow_zero]
      exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega⟩
    · obtain ⟨k, hk⟩ : ∃ k, c.1 - s = k + 1 := ⟨c.1 - s - 1, by omega⟩
      rw [hk, YoungDiagram.rowLen_consRow_succ, Nat.add_sub_cancel, YoungDiagram.mem_iff_lt_rowLen]
      exact ⟨fun h ↦ Or.inr ⟨hlt, h⟩, fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega⟩
  refine ⟨?_, ?_⟩
  · rintro (hP | hR | ⟨hc1, hB⟩)
    exacts [Or.inl hP, Or.inr (Or.inl hR), Or.inr (Or.inr ((hleg hc1).mp hB))]
  · rintro (hP | hR | ⟨hc1_eq, hc2⟩ | ⟨hc1, hRt⟩)
    exacts [Or.inl hP, Or.inr (Or.inl hR),
      Or.inr (Or.inr ⟨hc1_eq.ge, (hleg hc1_eq.ge).mpr (Or.inl ⟨hc1_eq, hc2⟩)⟩),
      Or.inr (Or.inr ⟨hc1.le, (hleg hc1.le).mpr (Or.inr ⟨hc1, hRt⟩)⟩)]

/-- Pure Young diagram equivalence between condition (i) (`μ.colLen i = μ.rowLen i + 1` for all
`i < μ.durfee`) and condition (ii) (`μ.durfeeBottomLeg = consRow μ.durfee μ.durfeeRightArm _`). -/
theorem colLen_lt_durfee_iff_durfeeBottomLeg_eq_consRow (μ : YoungDiagram) :
    (∀ i : ℕ, i < μ.durfee → μ.colLen i = μ.rowLen i + 1) ↔ μ.durfeeBottomLeg =
        YoungDiagram.consRow μ.durfee μ.durfeeRightArm μ.durfeeRightArm_rowLen_zero_le := by
  let s := μ.durfee; have hrow_iff : μ.durfeeBottomLeg =
        YoungDiagram.consRow s μ.durfeeRightArm μ.durfeeRightArm_rowLen_zero_le ↔
      μ.rowLen s = s ∧ ∀ m : ℕ, μ.rowLen (s + m + 1) = μ.colLen (s + m) := by
    rw [← YoungDiagram.rowLen_injective.eq_iff, funext_iff]
    refine ⟨fun h ↦ ⟨?_, fun m ↦ ?_⟩, fun ⟨h0, hm⟩ k ↦ ?_⟩
    · have h0 := h 0; rwa [rowLen_durfeeBottomLeg, add_zero, YoungDiagram.rowLen_consRow_zero] at h0
    · have hm := h (m + 1)
      rwa [rowLen_durfeeBottomLeg, YoungDiagram.rowLen_consRow_succ, rowLen_durfeeRightArm,
        ← add_assoc] at hm
    · rcases k with _ | m
      · rwa [rowLen_durfeeBottomLeg, add_zero, YoungDiagram.rowLen_consRow_zero]
      · rw [rowLen_durfeeBottomLeg, YoungDiagram.rowLen_consRow_succ, rowLen_durfeeRightArm,
          ← add_assoc, hm m]
  rw [hrow_iff]; have hrow_s_le : μ.rowLen s ≤ s := by
    by_contra! hgt
    exact lt_irrefl s (YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hgt))
  constructor
  · intro hcond
    have hs_row : μ.rowLen s = s := by
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · simp [s, hs0, YoungDiagram.durfee_eq_zero_iff.mp hs0]
      · have hi : s - 1 < s := Nat.sub_lt hspos Nat.one_pos; have := durfee_le_rowLen_of_lt hi
        have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
          (by rw [hcond (s - 1) hi]; omega : s + 1 ≤ μ.colLen (s - 1)))
        exact le_antisymm hrow_s_le (by omega)
    refine ⟨hs_row, fun m ↦ le_antisymm ?_ ?_⟩
    · by_contra! hlt; have hmem := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      have hj_lt : μ.colLen (s + m) < s := by
        by_contra! hj_ge
        exact lt_irrefl s (YoungDiagram.lt_durfee_iff.mpr (μ.up_left_mem (by omega) hj_ge hmem))
      have := hcond (μ.colLen (s + m)) hj_lt
      have : ¬ (s + m < μ.rowLen (μ.colLen (s + m))) := fun h' ↦
        lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h'))
      exact (by omega : μ.colLen (μ.colLen (s + m)) ≤ s + m + 1).not_gt
        (YoungDiagram.mem_iff_lt_colLen.mp hmem)
    · by_contra! hlt; have hmem := YoungDiagram.mem_iff_lt_colLen.mpr hlt
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; have hj_lt : μ.rowLen (s + m + 1) < s := by
        by_contra! hj_ge
        exact lt_irrefl s (YoungDiagram.lt_durfee_iff.mpr (μ.up_left_mem hj_ge (by omega) hmem))
      have := hcond (μ.rowLen (s + m + 1)) hj_lt
      exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
        (by omega : s + m + 1 < μ.colLen (μ.rowLen (s + m + 1)))))
  · rintro ⟨hs_row, hm⟩ i hi
    have := durfee_le_rowLen_of_lt hi
    obtain ⟨m, hm_eq⟩ : ∃ m, μ.rowLen i = s + m := ⟨μ.rowLen i - s, by omega⟩
    have hle : μ.colLen i ≤ μ.rowLen i + 1 := by
      by_contra! hgt
      have hi_lt := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : s + m + 1 < μ.colLen i))
      rw [hm m] at hi_lt
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi_lt); omega
    have hge : μ.rowLen i + 1 ≤ μ.colLen i := by
      rw [hm_eq, ← Nat.lt_iff_add_one_le, ← YoungDiagram.mem_iff_lt_colLen]; rcases m with _ | m'
      · rw [add_zero, YoungDiagram.mem_iff_lt_rowLen, hs_row]; exact hi
      · rw [← add_assoc, YoungDiagram.mem_iff_lt_rowLen, hm m',
          ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hm_eq]; omega
    exact le_antisymm hle hge

/-- Equivalence between characterization (i) (`HasThresholdDurfeeCond G`) and characterization (ii)
(`HasThresholdFYDShape G`). -/
theorem hasThresholdDurfeeCond_iff_hasThresholdFYDShape (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasThresholdDurfeeCond G ↔ HasThresholdFYDShape G := by
  rw [hasThresholdDurfeeCond_iff, hasThresholdFYDShape_iff]
  simp_rw [conjDegSeq_eq_colLen_degreeDiagram]
  exact colLen_lt_durfee_iff_durfeeBottomLeg_eq_consRow (degreeDiagram G)

end DurfeeAndShape

/-! ### 3. From Durfee Condition (i) to Threshold / Forbidden-Subgraph Characterization (iii) -/

section DurfeeToThreshold

variable {V : Type*} [Fintype V]

private lemma adj_of_degree_eq_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V}
    (hdeg : G.degree v₀ = Fintype.card V - 1) {u : V} (huv : u ≠ v₀) : G.Adj v₀ u := by
  classical
  have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v₀ w).mp hw).ne', Finset.mem_univ w⟩
  have hcard : (Finset.univ.erase v₀).card ≤ (G.neighborFinset v₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
      G.card_neighborFinset_eq_degree, hdeg]
  exact (G.mem_neighborFinset v₀ u).mp
    (Finset.eq_of_subset_of_card_le hsub hcard ▸ Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)

private lemma degree_induce_compl_universal [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V} (huniv : ∀ u : V, u ≠ v₀ → G.Adj v₀ u)
    (u : ({v₀}ᶜ : Set V)) [DecidableRel (G.induce ({v₀}ᶜ : Set V)).Adj] :
    (G.induce ({v₀}ᶜ : Set V)).degree u = G.degree u.1 - 1 := by
  have hv₀ : v₀ ∈ G.neighborFinset u.1 := (G.mem_neighborFinset u.1 v₀).mpr (huniv u.1 u.2).symm
  have himg : ((G.induce ({v₀}ᶜ : Set V)).neighborFinset u).map
      ⟨Subtype.val, Subtype.val_injective⟩ = (G.neighborFinset u.1).erase v₀ := by
    ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset,
      SimpleGraph.induce_adj, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff,
      Finset.mem_erase]
    exact ⟨fun ⟨_, hw', hadj, h⟩ ↦ ⟨h ▸ hw', h ▸ hadj⟩, fun ⟨hw', hadj⟩ ↦ ⟨w, hw', hadj, rfl⟩⟩
  rw [← (G.induce ({v₀}ᶜ : Set V)).card_neighborFinset_eq_degree,
    ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg, Finset.card_erase_of_mem hv₀,
    G.card_neighborFinset_eq_degree]

private lemma degree_induce_compl_isolated [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V} (hdeg0 : G.degree v₀ = 0)
    (u : ({v₀}ᶜ : Set V)) [DecidableRel (G.induce ({v₀}ᶜ : Set V)).Adj] :
    (G.induce ({v₀}ᶜ : Set V)).degree u = G.degree u.1 := by
  have hnadj : ¬ G.Adj u.1 v₀ := fun hadj ↦ by
    have : 0 < G.degree v₀ := G.card_neighborFinset_eq_degree v₀ ▸
      Finset.card_pos.mpr ⟨u.1, (G.mem_neighborFinset v₀ u.1).mpr hadj.symm⟩
    omega
  have himg : ((G.induce ({v₀}ᶜ : Set V)).neighborFinset u).map
      ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset u.1 := by
    ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset,
      SimpleGraph.induce_adj, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hadj, h⟩ ↦ h ▸ hadj, fun hadj ↦ ⟨w, fun h ↦ hnadj (h ▸ hadj), hadj, rfl⟩⟩
  rw [← (G.induce ({v₀}ᶜ : Set V)).card_neighborFinset_eq_degree,
    ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg, G.card_neighborFinset_eq_degree]

private def complSingletonEquivFinOne {W : Type*} (v₀ : W) : ↥({v₀}ᶜ : Set W)ᶜ ≃ Fin 1 where
  toFun := fun _ ↦ 0
  invFun := fun _ ↦ ⟨v₀, by simp⟩
  left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (by simpa using (not_not.mp hx).symm)
  right_inv := fun i ↦ by fin_cases i; rfl

omit [Fintype V] in
private lemma iso_join_top_of_universal (G : SimpleGraph V) {v₀ : V}
    (huniv : ∀ u : V, u ≠ v₀ → G.Adj v₀ u) :
    Nonempty (G ≃g (G.induce ({v₀}ᶜ : Set V)).join (⊤ : SimpleGraph (Fin 1))) := by
  classical
  have hall : ∀ ⦃a b : V⦄, a ∈ ({v₀}ᶜ : Set V) → b ∉ ({v₀}ᶜ : Set V) → G.Adj a b :=
    fun a b ha hb ↦ by rw [not_not.mp hb]; exact (huniv a ha).symm
  have _ : Subsingleton ↥({v₀}ᶜ : Set V)ᶜ := (complSingletonEquivFinOne v₀).subsingleton
  exact ⟨(SimpleGraph.induceComplJoinIso G ({v₀}ᶜ : Set V) hall).symm.trans
    (SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl
      (RelIso.mk (complSingletonEquivFinOne v₀) fun {a b} ↦ by
        obtain rfl : a = b := Subsingleton.elim a b; simp))⟩

private lemma iso_sum_bot_of_isolated (G : SimpleGraph V)
    [DecidableRel G.Adj] {v₀ : V} (hdeg0 : G.degree v₀ = 0) :
    Nonempty (G ≃g (G.induce ({v₀}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  classical
  have hno : ∀ ⦃a b : V⦄, a ∈ ({v₀}ᶜ : Set V) → b ∉ ({v₀}ᶜ : Set V) → ¬ G.Adj a b :=
    fun a b _ hb hadj ↦ by
      rw [not_not.mp hb] at hadj; have : 0 < G.degree v₀ := G.card_neighborFinset_eq_degree v₀ ▸
        Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset v₀ a).mpr hadj.symm⟩
      omega
  have _ : Subsingleton ↥({v₀}ᶜ : Set V)ᶜ := (complSingletonEquivFinOne v₀).subsingleton
  exact ⟨(SimpleGraph.induceComplSumIso G ({v₀}ᶜ : Set V) hno).symm.trans
    (SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl
      (RelIso.mk (complSingletonEquivFinOne v₀) fun {a b} ↦ by
        obtain rfl : a = b := Subsingleton.elim a b; simp))⟩

private lemma hasThresholdDurfeeCond_induce_compl_universal [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V}
    (hdeg_v₀ : G.degree v₀ = Fintype.card V - 1) (hG : HasThresholdDurfeeCond G) :
    HasThresholdDurfeeCond (G.induce ({v₀}ᶜ : Set V)) := by
  classical
  have huniv : ∀ u : V, u ≠ v₀ → G.Adj v₀ u :=
    fun u huv ↦ adj_of_degree_eq_card_sub_one G hdeg_v₀ huv
  have hcol : ∀ k : ℕ, (degreeDiagram (G.induce ({v₀}ᶜ : Set V))).colLen k =
      (degreeDiagram G).colLen (k + 1) - 1 := fun k ↦ by
    rw [← conjDegSeq_eq_colLen_degreeDiagram, ← conjDegSeq_eq_colLen_degreeDiagram,
      conjDegSeq_def, conjDegSeq_def]
    let S := Finset.univ.filter fun v : V ↦ k + 2 ≤ G.degree v; by_cases hv₀ : v₀ ∈ S
    · rw [← Finset.card_erase_of_mem hv₀]; symm
      refine Finset.card_bij (fun v hv ↦ (⟨v, (Finset.mem_erase.mp hv).1⟩ : ({v₀}ᶜ : Set V)))
        (fun v hv ↦ by
          simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [degree_induce_compl_universal G huniv]; dsimp only; omega)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun u hu ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rw [degree_induce_compl_universal G huniv u] at hu; exact ⟨u.1, Finset.mem_erase.mpr
            ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, by omega⟩⟩, Subtype.ext rfl⟩)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv₀
      have hS0 : S = ∅ := Finset.filter_eq_empty_iff.mpr fun v _ ↦ by
        have := G.degree_lt_card_verts v; omega
      have hH0 : (Finset.univ.filter fun u : ({v₀}ᶜ : Set V) ↦
          k + 1 ≤ (G.induce ({v₀}ᶜ : Set V)).degree u) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun u _ ↦ by
          rw [degree_induce_compl_universal G huniv u]; have := G.degree_lt_card_verts u.1; omega
      change (Finset.univ.filter fun u : ({v₀}ᶜ : Set V) ↦
        k + 1 ≤ (G.induce ({v₀}ᶜ : Set V)).degree u).card = S.card - 1; rw [hH0, hS0]; simp
  have hrow : ∀ r : ℕ, (degreeDiagram (G.induce ({v₀}ᶜ : Set V))).rowLen r =
      (degreeDiagram G).rowLen (r + 1) - 1 := fun r ↦ by
    apply le_antisymm
    · by_contra! hlt
      have hcol' := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
      rw [hcol] at hcol'
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
        (by omega : r + 1 < (degreeDiagram G).colLen (((degreeDiagram G).rowLen (r + 1) - 1) + 1)))
      omega
    · by_contra! hlt
      have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr
        (by omega : (degreeDiagram (G.induce ({v₀}ᶜ : Set V))).rowLen r + 1 <
          (degreeDiagram G).rowLen (r + 1)))
      exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
        (by rw [hcol]; omega : r < (degreeDiagram (G.induce ({v₀}ᶜ : Set V))).colLen
          ((degreeDiagram (G.induce ({v₀}ᶜ : Set V))).rowLen r))))
  have hdur : (degreeDiagram (G.induce ({v₀}ᶜ : Set V))).durfee = (degreeDiagram G).durfee - 1 := by
    rcases Nat.eq_zero_or_pos (degreeDiagram G).durfee with h0 | hpos
    · have hbot := YoungDiagram.durfee_eq_zero_iff.mp h0
      have : (degreeDiagram (G.induce ({v₀}ᶜ : Set V))).rowLen 0 = 0 := by
        rw [hrow]; have := (degreeDiagram G).rowLen_anti 0 1 (by omega); simp_all
      have := durfee_le_rowLen_zero (degreeDiagram (G.induce ({v₀}ᶜ : Set V))); omega
    · obtain ⟨d, hd⟩ : ∃ d, (degreeDiagram G).durfee = d + 1 :=
        ⟨(degreeDiagram G).durfee - 1, by omega⟩
      rw [hd, Nat.add_sub_cancel]; apply le_antisymm
      · rw [← not_lt, YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen, hrow]
        have : ¬ (d + 1 < (degreeDiagram G).rowLen (d + 1)) := fun h ↦ by
          have hmem : (d + 1, d + 1) ∈ degreeDiagram G := YoungDiagram.mem_iff_lt_rowLen.mpr h
          rw [← YoungDiagram.lt_durfee_iff, hd] at hmem; exact lt_irrefl _ hmem
        omega
      · rcases d with _ | k
        · exact Nat.zero_le _
        · rw [← Nat.lt_iff_add_one_le, YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen,
            hrow]
          have := YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.lt_durfee_iff.mp (by omega : k + 1 < (degreeDiagram G).durfee)); omega
  rw [hasThresholdDurfeeCond_iff]; intro i hi; rw [conjDegSeq_eq_colLen_degreeDiagram, hcol, hrow]
  have hi1 : i + 1 < (degreeDiagram G).durfee := by omega
  have hG_i1 := (hasThresholdDurfeeCond_iff G).mp hG (i + 1) hi1
  rw [conjDegSeq_eq_colLen_degreeDiagram] at hG_i1
  have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp hi1); omega

private lemma hasThresholdDurfeeCond_induce_compl_isolated [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V} (hdeg0 : G.degree v₀ = 0)
    (hG : HasThresholdDurfeeCond G) : HasThresholdDurfeeCond (G.induce ({v₀}ᶜ : Set V)) := by
  classical
  have hcol : ∀ k : ℕ,
      (degreeDiagram (G.induce ({v₀}ᶜ : Set V))).colLen k = (degreeDiagram G).colLen k := fun k ↦ by
    rw [← conjDegSeq_eq_colLen_degreeDiagram, ← conjDegSeq_eq_colLen_degreeDiagram,
      conjDegSeq_def, conjDegSeq_def]
    refine Finset.card_bij (fun (u : ({v₀}ᶜ : Set V)) _ ↦ u.1)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rwa [← degree_induce_compl_isolated G hdeg0 u])
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hvU : v ∈ ({v₀}ᶜ : Set V) := fun h ↦ by subst h; omega
        exact ⟨⟨v, hvU⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rwa [degree_induce_compl_isolated G hdeg0 ⟨v, hvU⟩]⟩, rfl⟩)
  have hdiag : degreeDiagram (G.induce ({v₀}ᶜ : Set V)) = degreeDiagram G := by
    rw [← (degreeDiagram (G.induce ({v₀}ᶜ : Set V))).transpose_transpose,
      ← (degreeDiagram G).transpose_transpose]
    congr 1; exact YoungDiagram.rowLen_injective (funext fun k ↦ by
      rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose, hcol k])
  rw [hasThresholdDurfeeCond_iff]; intro i hi
  rw [conjDegSeq_eq_colLen_degreeDiagram, hdiag]; rw [hdiag] at hi
  have hGi := (hasThresholdDurfeeCond_iff G).mp hG i hi
  rwa [conjDegSeq_eq_colLen_degreeDiagram] at hGi

private lemma isThresholdGraph_of_hasThresholdDurfeeCond_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → HasThresholdDurfeeCond G → G.IsThresholdGraph := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G _ hcard hG; classical
    rcases Nat.eq_zero_or_pos (degreeDiagram G).durfee with hdur0 | hdur_pos
    · have hbot_diag : degreeDiagram G = ⊥ := YoungDiagram.durfee_eq_zero_iff.mp hdur0
      have hbotG : G = ⊥ := by
        ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
        have hpos : 0 < G.degree u := G.card_neighborFinset_eq_degree u ▸
          Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
        have hrow : (degreeDiagram G).rowLen ((degOrderEquiv G).symm u) = G.degree u := by
          rw [rowLen_degreeDiagram, degSeq_apply, Equiv.apply_symm_apply]
        rw [hbot_diag, YoungDiagram.rowLen_bot] at hrow; omega
      rw [hbotG]; exact SimpleGraph.isThresholdGraph_bot
    · have hn_pos : 0 < Fintype.card W := hdur_pos.trans_le (durfee_degreeDiagram_le G)
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card W = m + 1 := ⟨Fintype.card W - 1, by omega⟩
      have hle_m : degSeq G ⟨0, hm ▸ Nat.zero_lt_succ m⟩ ≤ m := by
        have hrow := rowLen_degreeDiagram G ⟨0, hm ▸ Nat.zero_lt_succ m⟩
        rw [Fin.val_mk] at hrow; have := rowLen_degreeDiagram_le_card_sub_one G 0; omega
      have hcard_compl : ∀ v₀ : W, Fintype.card ({v₀}ᶜ : Set W) < n := fun v₀ ↦ by
        rw [← hcard, hm]; have := Fintype.card_sum.symm.trans
          (Fintype.card_congr (Equiv.Set.sumCompl ({v₀} : Set W)))
        have : Fintype.card ({v₀} : Set W) = 1 := Fintype.card_unique; omega
      rcases eq_or_lt_of_le hle_m with hmax | hlt_m
      · let v₀ := degOrderEquiv G ⟨0, hm ▸ Nat.zero_lt_succ m⟩
        have hdeg_v₀ : G.degree v₀ = Fintype.card W - 1 := by
          rw [hm, Nat.add_sub_cancel]; exact hmax
        have hH := ih _ (hcard_compl v₀) (G.induce ({v₀}ᶜ : Set W)) rfl
          (hasThresholdDurfeeCond_induce_compl_universal G hdeg_v₀ hG)
        obtain ⟨e⟩ := iso_join_top_of_universal G
          (fun u huv ↦ adj_of_degree_eq_card_sub_one G hdeg_v₀ huv)
        exact e.isThresholdGraph_iff.mpr (hH.join_top (Fin 1))
      · have hconj0 := (hasThresholdDurfeeCond_iff G).mp hG 0 hdur_pos
        have hrow0 : (degreeDiagram G).rowLen 0 = degSeq G ⟨0, hm ▸ Nat.zero_lt_succ m⟩ := by
          simpa using rowLen_degreeDiagram G ⟨0, hm ▸ Nat.zero_lt_succ m⟩
        have hdeg_last : degSeq G ⟨m, hm ▸ Nat.lt_succ_self m⟩ = 0 := by
          by_contra! hne0
          have hall_pos : ∀ i : Fin (Fintype.card W), 1 ≤ degSeq G i := fun i ↦ by
            have := antitone_degSeq G (show i ≤ ⟨m, hm ▸ Nat.lt_succ_self m⟩ by
              rw [Fin.le_def]; have hilt : i.val < m + 1 := hm ▸ i.isLt; dsimp; omega); omega
          have hfilt : (Finset.univ.filter fun v : W ↦ 1 ≤ G.degree v) = Finset.univ :=
            Finset.filter_eq_self.mpr fun v _ ↦ by
              have := hall_pos ((degOrderEquiv G).symm v)
              rwa [degSeq_apply, Equiv.apply_symm_apply] at this
          have : conjDegSeq G 0 = m + 1 := by rw [conjDegSeq_def, hfilt, Finset.card_univ, hm]
          omega
        let v₀ := degOrderEquiv G ⟨m, hm ▸ Nat.lt_succ_self m⟩
        have hH := ih _ (hcard_compl v₀) (G.induce ({v₀}ᶜ : Set W)) rfl
          (hasThresholdDurfeeCond_induce_compl_isolated G hdeg_last hG)
        obtain ⟨e⟩ := iso_sum_bot_of_isolated G hdeg_last
        exact e.isThresholdGraph_iff.mpr (hH.sum_bot (Fin 1))

/-- Characterization (i) (`HasThresholdDurfeeCond G`) implies `G.IsThresholdGraph`. -/
theorem isThresholdGraph_of_hasThresholdDurfeeCond (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : HasThresholdDurfeeCond G) : G.IsThresholdGraph :=
  isThresholdGraph_of_hasThresholdDurfeeCond_aux (Fintype.card V) G rfl hG

/-- Characterization (i) (`HasThresholdDurfeeCond G`) implies exclusion of induced
`{P₄, C₄, 2K₂}`. -/
theorem forbidden_of_hasThresholdDurfeeCond (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : HasThresholdDurfeeCond G) :
    IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧
      IsEmpty (SimpleGraph.twoK2Graph ↪g G) :=
  SimpleGraph.isThresholdGraph_iff_forbidden.mp (isThresholdGraph_of_hasThresholdDurfeeCond G hG)

end DurfeeToThreshold

end Papers.arxiv_2605_03645
