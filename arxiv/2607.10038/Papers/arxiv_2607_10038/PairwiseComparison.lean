module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kułakowski, Kamil Pustelnik, Jacek
   Szybowski, "Geometric mean-based pairwise comparison method with the reference values --
   statistical approach", arXiv:2607.10038 (v3), https://arxiv.org/abs/2607.10038v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pairwise Comparisons, Geometric Mean Method, and Comparison Graphs

Formalizes Section 2.1 (`sec:Preliminaries`) of Kułakowski, Pustelnik, and Szybowski
(`arXiv:2607.10038v3`): incomplete pairwise comparison matrices (`PCMatrix`), reciprocity,
positive priority weight vectors and induced preference relations, consistency/inconsistency,
the Geometric Mean Method (GMM) and its equivalence to logarithmic least squares (LLSM),
the directed preference graph $T_C = (V, E, L)$, and the undirected comparison graph $G(C)$
together with its Laplacian matrix $L(C)$.

## Main declarations

- `Papers.arxiv_2607_10038.PCMatrix`: incomplete $n \times n$ pairwise comparison matrix with
  entries in $\mathbb{R}_+ \cup \{?\}$.
- `Papers.arxiv_2607_10038.PCMatrix.IsReciprocal`: reciprocity $c_{ij} = c_{ji}^{-1}$ on
  defined entries.
- `Papers.arxiv_2607_10038.PCMatrix.IsConsistent`,
  `Papers.arxiv_2607_10038.PCMatrix.IsInconsistent`: multiplicative transitivity and its
  negation.
- `Papers.arxiv_2607_10038.gmmWeights`, `Papers.arxiv_2607_10038.gmmUnnorm_minimizes_llsm`:
  Geometric Mean Method weight vector and its global optimality for the logarithmic least-squares
  criterion on complete reciprocal pairwise comparison matrices.
- `Papers.arxiv_2607_10038.PCMatrix.prefEdgeSet`,
  `Papers.arxiv_2607_10038.PCMatrix.comparisonGraph`: directed preference graph $T_C$ and
  undirected comparison graph $G(C)$ whose Laplacian `SimpleGraph.lapMatrix ℝ` represents $L(C)$.

## Source correspondence

- Definitions 1–4 (`sec:Preliminaries`, lines 220–309) and equations at lines 276–322.

## Formalization Notes

- At line 321 (`sec:Preliminaries`), the diagonal entry $l_{ii}$ of $L(C)$ is described in prose
  as "the number of defined comparisons plus $1$ in the $i$-th row of matrix $C$"; when the
  diagonal comparison $c_{ii} = 1$ is included among defined entries, the Laplacian diagonal is
  the number of defined off-diagonal comparisons $d_i = (\text{total defined in row } i) - 1 =
  n - t_i - 1$ (matching `SimpleGraph.lapMatrix` and eq. (3) at line 403).
-/

@[expose] public section

namespace Papers.arxiv_2607_10038

open Finset BigOperators

/-- An incomplete $n \times n$ pairwise comparison matrix $C = [c_{ij}]$ whose defined entries
are strictly positive real numbers (`none` encodes missing comparison `$?$`). -/
@[ext]
structure PCMatrix (n : ℕ) where
  /-- Matrix entry `C.entry i j`, where `none` represents an unavailable comparison `?`. -/
  entry : Fin n → Fin n → Option ℝ
  /-- Every available comparison entry is strictly positive. -/
  pos : ∀ i j x, entry i j = some x → 0 < x

namespace PCMatrix

variable {n : ℕ}

/-- Whether the comparison between `i` and `j` is available (`c_{ij} ≠ ?`). -/
def isDefined (C : PCMatrix n) (i j : Fin n) : Prop :=
  (C.entry i j).isSome

instance (C : PCMatrix n) (i j : Fin n) : Decidable (C.isDefined i j) :=
  inferInstanceAs (Decidable (C.entry i j).isSome)

@[simp]
theorem isDefined_iff (C : PCMatrix n) (i j : Fin n) :
    C.isDefined i j ↔ (C.entry i j).isSome :=
  Iff.rfl

/-- Real value of `C.entry i j`, defaulting to `0` when unavailable (`?`). -/
def val (C : PCMatrix n) (i j : Fin n) : ℝ :=
  (C.entry i j).getD 0

theorem val_def (C : PCMatrix n) : C.val = fun i j ↦ (C.entry i j).getD 0 := rfl

@[simp]
theorem val_some (C : PCMatrix n) {i j : Fin n} {x : ℝ} (h : C.entry i j = some x) :
    C.val i j = x := by
  simp [val, h]

@[simp]
theorem val_none (C : PCMatrix n) {i j : Fin n} (h : C.entry i j = none) :
    C.val i j = 0 := by
  simp [val, h]

theorem val_pos_of_entry (C : PCMatrix n) {i j : Fin n} {x : ℝ} (h : C.entry i j = some x) :
    0 < C.val i j := by
  rw [C.val_some h]
  exact C.pos i j x h

theorem val_pos_of_isDefined (C : PCMatrix n) {i j : Fin n} (h : C.isDefined i j) :
    0 < C.val i j := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  exact C.val_pos_of_entry hx

/-- Definition 1 (`sec:Preliminaries`, line 220): `C` is reciprocal if `c_{ij} = 1 / c_{ji}` for
all `i, j` whenever `c_{ij} ≠ ?` (with `c_{ij} = ? ↔ c_{ji} = ?`). -/
def IsReciprocal (C : PCMatrix n) : Prop :=
  ∀ i j : Fin n, C.entry i j = (C.entry j i).map Inv.inv

theorem isReciprocal_iff (C : PCMatrix n) :
    C.IsReciprocal ↔ ∀ i j : Fin n, C.entry i j = (C.entry j i).map Inv.inv :=
  Iff.rfl

theorem IsReciprocal.isDefined_symm {C : PCMatrix n} (hC : C.IsReciprocal) (i j : Fin n) :
    C.isDefined i j ↔ C.isDefined j i := by
  simp [isDefined, hC i j]

theorem IsReciprocal.val_inv {C : PCMatrix n} (hC : C.IsReciprocal) {i j : Fin n}
    (hij : C.isDefined i j) : C.val i j = (C.val j i)⁻¹ := by
  rw [isDefined_iff, Option.isSome_iff_exists] at hij
  obtain ⟨x, hx⟩ := hij
  have hji : C.entry j i = some x⁻¹ := by
    rw [hC j i, hx]
    rfl
  rw [C.val_some hx, C.val_some hji, inv_inv]

theorem IsReciprocal.diag_eq_one {C : PCMatrix n} (hC : C.IsReciprocal) {i : Fin n}
    (hii : C.isDefined i i) : C.val i i = 1 := by
  rw [isDefined_iff, Option.isSome_iff_exists] at hii
  obtain ⟨x, hx⟩ := hii
  have hpos : 0 < x := C.pos i i x hx
  have hinv : x = x⁻¹ := by
    have h1 := hC i i
    rw [hx] at h1
    exact Option.some.inj h1
  have hsq : x ^ 2 = 1 := by
    calc
      x ^ 2 = x * x := sq x
      _ = x * x⁻¹ := by conv_rhs => rw [← hinv]
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hx1 : x = 1 := by nlinarith
  rw [C.val_some hx, hx1]

/-- A pairwise comparison matrix is complete if every pair `(i, j)` has a defined entry. -/
def IsComplete (C : PCMatrix n) : Prop :=
  ∀ i j : Fin n, C.isDefined i j

/-- Definition 3 (`sec:Preliminaries`, line 254): `C` is consistent if `c_{ij} = c_{ik} * c_{kj}`
for all triples `(i, k, j)` whose three comparisons are defined. -/
def IsConsistent (C : PCMatrix n) : Prop :=
  ∀ i k j : Fin n, C.isDefined i j → C.isDefined i k → C.isDefined k j →
    C.val i j = C.val i k * C.val k j

/-- Definition 3 (`sec:Preliminaries`, line 254): `C` is inconsistent if there exist indices
`i, k, j` with defined comparisons such that `c_{ij} ≠ c_{ik} * c_{kj}`. -/
def IsInconsistent (C : PCMatrix n) : Prop :=
  ∃ i k j : Fin n, C.isDefined i j ∧ C.isDefined i k ∧ C.isDefined k j ∧
    C.val i j ≠ C.val i k * C.val k j

theorem isInconsistent_iff_not_isConsistent (C : PCMatrix n) :
    C.IsInconsistent ↔ ¬ C.IsConsistent := by
  unfold IsInconsistent IsConsistent
  push Not
  rfl

/-- Construct a consistent complete pairwise comparison matrix from positive weights `w`. -/
noncomputable def ofWeights (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) : PCMatrix n where
  entry i j := some (w i / w j)
  pos i j x hx := by
    cases hx
    exact div_pos (hw i) (hw j)

theorem ofWeights_isComplete (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (ofWeights w hw).IsComplete := by
  intro i j
  simp [isDefined, ofWeights]

theorem ofWeights_isReciprocal (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (ofWeights w hw).IsReciprocal := by
  intro i j
  simp [ofWeights, inv_div]

theorem ofWeights_isConsistent (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (ofWeights w hw).IsConsistent := by
  intro i k j _ _ _
  simp only [ofWeights, val, Option.getD_some]
  have hk : w k ≠ 0 := (hw k).ne'
  field_simp [hk]

/-- Definition 4 (`sec:Preliminaries`, line 303): directed edge set of the preference graph
$T_C = (V, E, L)$, consisting of pairs `(i, j)` with `c_{ij} ≠ ?` and `c_{ij} < 1` (indicating
`a_j` is preferred over `a_i`), labeled by `C.val i j`. -/
def prefEdgeSet (C : PCMatrix n) : Set (Fin n × Fin n) :=
  {p | ∃ x, C.entry p.1 p.2 = some x ∧ x < 1}

/-- Undirected comparison graph $G(C)$ on `Fin n`: `i` and `j` are adjacent iff `i ≠ j` and at
least one of `c_{ij}` or `c_{ji}` is available. -/
def comparisonGraph (C : PCMatrix n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (C.isDefined i j ∨ C.isDefined j i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance (C : PCMatrix n) : DecidableRel (C.comparisonGraph).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (C.isDefined i j ∨ C.isDefined j i)))

theorem comparisonGraph_adj_iff (C : PCMatrix n) (i j : Fin n) :
    (C.comparisonGraph).Adj i j ↔ i ≠ j ∧ (C.isDefined i j ∨ C.isDefined j i) :=
  Iff.rfl

theorem comparisonGraph_adj_iff_of_isReciprocal {C : PCMatrix n} (hC : C.IsReciprocal)
    (i j : Fin n) :
    (C.comparisonGraph).Adj i j ↔ i ≠ j ∧ C.isDefined i j := by
  simp only [comparisonGraph_adj_iff]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, (hC.isDefined_symm i j).mpr h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

/-- The Laplacian matrix $L(C)$ of the undirected comparison graph $G(C)$ over `ℝ`. -/
noncomputable def lapMatrix (C : PCMatrix n) : Matrix (Fin n) (Fin n) ℝ :=
  (C.comparisonGraph).lapMatrix ℝ

theorem lapMatrix_def (C : PCMatrix n) :
    C.lapMatrix = (C.comparisonGraph).lapMatrix ℝ := rfl

theorem lapMatrix_diag (C : PCMatrix n) (i : Fin n) :
    C.lapMatrix i i = ((C.comparisonGraph).degree i : ℝ) := by
  simp [lapMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

theorem lapMatrix_offDiag (C : PCMatrix n) {i j : Fin n} (hij : i ≠ j) :
    C.lapMatrix i j = if (C.comparisonGraph).Adj i j then -1 else 0 := by
  simp only [lapMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply_ne _ hij, SimpleGraph.adjMatrix_apply, zero_sub]
  split_ifs <;> ring

end PCMatrix

/-! ### Weight Vectors, Preference Relations, and Geometric Mean Method -/

section WeightVectors

variable {n : ℕ}

/-- Definition 2 (`sec:Preliminaries`, line 231): strict preference `a_i ≻ a_j` induced by a
weight vector `w`, meaning `w j < w i`. -/
def prefers (w : Fin n → ℝ) (i j : Fin n) : Prop :=
  w j < w i

/-- Definition 2 (`sec:Preliminaries`, line 242): indifference `a_i ~ a_j` induced by `w`. -/
def indiff (w : Fin n → ℝ) (i j : Fin n) : Prop :=
  w i = w j

/-- Weak preference `a_i ⪯ a_j` induced by `w`, meaning `w i ≤ w j`. -/
def weakPrefers (w : Fin n → ℝ) (i j : Fin n) : Prop :=
  w i ≤ w j

/-- $\ell_1$-norm $\|w\|_1 = \sum_{i=1}^n |w_i|$ (footnote 1, line 267). -/
def l1Norm (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |w i|

theorem l1Norm_eq_sum_of_nonneg {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    l1Norm w = ∑ i : Fin n, w i := by
  simp [l1Norm, abs_of_nonneg (hw _)]

theorem l1Norm_pos_of_pos [NeZero n] {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    0 < l1Norm w := by
  rw [l1Norm_eq_sum_of_nonneg (fun i ↦ (hw i).le)]
  exact Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty

/-- $\ell_1$-normalized weight vector $w / \|w\|_1$ (line 268, 284, 456). -/
noncomputable def normalizeL1 (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  w i / l1Norm w

theorem normalizeL1_pos [NeZero n] {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (i : Fin n) :
    0 < normalizeL1 w i :=
  div_pos (hw i) (l1Norm_pos_of_pos hw)

theorem sum_normalizeL1_eq_one [NeZero n] {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    ∑ i : Fin n, normalizeL1 w i = 1 := by
  simp only [normalizeL1, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← l1Norm_eq_sum_of_nonneg (fun i ↦ (hw i).le)]
  exact mul_inv_cancel₀ (l1Norm_pos_of_pos hw).ne'

theorem normalizeL1_lt_iff [NeZero n] {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (i j : Fin n) :
    normalizeL1 w i < normalizeL1 w j ↔ w i < w j :=
  div_lt_div_iff_of_pos_right (l1Norm_pos_of_pos hw)

theorem normalizeL1_le_iff [NeZero n] {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (i j : Fin n) :
    normalizeL1 w i ≤ normalizeL1 w j ↔ w i ≤ w j :=
  div_le_div_iff_of_pos_right (l1Norm_pos_of_pos hw)

/-- Unnormalized Geometric Mean Method (GMM) weight vector $\tilde{w}_i = (\prod_j c_{ij})^{1/n}$
for a complete pairwise comparison matrix `C` (lines 275–283). -/
noncomputable def gmmUnnorm (C : PCMatrix n) (i : Fin n) : ℝ :=
  (∏ j : Fin n, C.val i j) ^ ((1 : ℝ) / n)

/-- Normalized Geometric Mean Method (GMM) weight vector $w = \tilde{w} / \|\tilde{w}\|_1$
(line 284). -/
noncomputable def gmmWeights (C : PCMatrix n) : Fin n → ℝ :=
  normalizeL1 (gmmUnnorm C)

theorem gmmUnnorm_pos {C : PCMatrix n} (hcomp : C.IsComplete) (i : Fin n) :
    0 < gmmUnnorm C i := by
  unfold gmmUnnorm
  apply Real.rpow_pos_of_pos
  exact Finset.prod_pos fun j _ ↦ C.val_pos_of_isDefined (hcomp i j)

theorem log_gmmUnnorm_eq {C : PCMatrix n} (hcomp : C.IsComplete) (i : Fin n) :
    Real.log (gmmUnnorm C i) = (∑ j : Fin n, Real.log (C.val i j)) / n := by
  have hpos : ∀ j : Fin n, 0 < C.val i j := fun j ↦ C.val_pos_of_isDefined (hcomp i j)
  have hprod_pos : 0 < ∏ j : Fin n, C.val i j := Finset.prod_pos fun j _ ↦ hpos j
  unfold gmmUnnorm
  rw [Real.log_rpow hprod_pos, Real.log_prod (fun j _ ↦ (hpos j).ne'), one_div, inv_mul_eq_div]

/-- Complete-matrix Logarithmic Least-Squares Method (LLSM) objective
$\sum_{i,j} (\ln c_{ij} - \ln(w_i / w_j))^2$ (line 286). -/
noncomputable def completeLLSM (C : PCMatrix n) (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (Real.log (C.val i j) - Real.log (w i / w j)) ^ 2

/-- Optimality of GMM under the LLSM criterion (Crawford & Williams 1985, cited at line 286):
for any complete reciprocal PC matrix `C` and any positive weight vector `w`,
`completeLLSM C (gmmUnnorm C) ≤ completeLLSM C w`. -/
theorem gmmUnnorm_minimizes_llsm [NeZero n] {C : PCMatrix n} (hcomp : C.IsComplete)
    (hrec : C.IsReciprocal) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    completeLLSM C (gmmUnnorm C) ≤ completeLLSM C w := by
  have hgmm : ∀ i, 0 < gmmUnnorm C i := gmmUnnorm_pos hcomp
  let θ : Fin n → ℝ := fun i ↦ Real.log (w i)
  let θ₀ : Fin n → ℝ := fun i ↦ Real.log (gmmUnnorm C i)
  have hlog_c : ∀ i j : Fin n, Real.log (C.val i j) = -Real.log (C.val j i) := by
    intro i j
    rw [hrec.val_inv (hcomp i j), Real.log_inv]
  have hskew : ∑ i : Fin n, ∑ j : Fin n, Real.log (C.val i j) = 0 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, Real.log (C.val i j) =
        - ∑ i : Fin n, ∑ j : Fin n, Real.log (C.val i j) := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, Real.log (C.val i j)
          = ∑ i : Fin n, ∑ j : Fin n, -Real.log (C.val j i) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hlog_c i j
        _ = - ∑ j : Fin n, ∑ i : Fin n, Real.log (C.val j i) := by
              rw [Finset.sum_comm]
              simp only [Finset.sum_neg_distrib]
        _ = - ∑ i : Fin n, ∑ j : Fin n, Real.log (C.val i j) := rfl
    linarith
  have hmean : ∑ j : Fin n, θ₀ j = 0 := by
    simp only [θ₀, log_gmmUnnorm_eq hcomp, div_eq_mul_inv, ← Finset.sum_mul, hskew, zero_mul]
  have hsum_row : ∀ i : Fin n, ∑ j : Fin n, (Real.log (C.val i j) - (θ₀ i - θ₀ j)) = 0 := by
    intro i
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have h1 : ∑ j : Fin n, (Real.log (C.val i j) - (θ₀ i - θ₀ j)) =
        (∑ j : Fin n, Real.log (C.val i j)) - (n : ℝ) * θ₀ i + ∑ j : Fin n, θ₀ j := by
      simp only [sub_sub_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h1, hmean]
    simp only [θ₀, log_gmmUnnorm_eq hcomp]
    field_simp [hn]
    ring
  have hcross : ∑ i : Fin n, ∑ j : Fin n,
      (Real.log (C.val i j) - (θ₀ i - θ₀ j)) * ((θ i - θ₀ i) - (θ j - θ₀ j)) = 0 := by
    have hsplit : ∀ i j : Fin n,
        (Real.log (C.val i j) - (θ₀ i - θ₀ j)) * ((θ i - θ₀ i) - (θ j - θ₀ j)) =
        (Real.log (C.val i j) - (θ₀ i - θ₀ j)) * (θ i - θ₀ i) +
        (Real.log (C.val j i) - (θ₀ j - θ₀ i)) * (θ j - θ₀ j) := by
      intro i j
      rw [hlog_c j i]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n,
        (Real.log (C.val i j) - (θ₀ i - θ₀ j)) * (θ i - θ₀ i) = 0 := by
      simp_rw [← Finset.sum_mul, hsum_row, zero_mul, Finset.sum_const_zero]
    have h2 : ∑ i : Fin n, ∑ j : Fin n,
        (Real.log (C.val j i) - (θ₀ j - θ₀ i)) * (θ j - θ₀ j) = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hsum_row, zero_mul, Finset.sum_const_zero]
    rw [h1, h2, add_zero]
  have hexpand : completeLLSM C w = completeLLSM C (gmmUnnorm C) +
      ∑ i : Fin n, ∑ j : Fin n, ((θ i - θ₀ i) - (θ j - θ₀ j)) ^ 2 := by
    have hlogw : ∀ i j : Fin n, Real.log (w i / w j) = θ i - θ j :=
      fun i j ↦ Real.log_div (hw i).ne' (hw j).ne'
    have hlogg : ∀ i j : Fin n, Real.log (gmmUnnorm C i / gmmUnnorm C j) = θ₀ i - θ₀ j :=
      fun i j ↦ Real.log_div (hgmm i).ne' (hgmm j).ne'
    simp only [completeLLSM, hlogw, hlogg]
    have hsq : ∀ i j : Fin n,
        (Real.log (C.val i j) - (θ i - θ j)) ^ 2 =
        (Real.log (C.val i j) - (θ₀ i - θ₀ j)) ^ 2 +
        ((θ i - θ₀ i) - (θ j - θ₀ j)) ^ 2 -
        2 * ((Real.log (C.val i j) - (θ₀ i - θ₀ j)) * ((θ i - θ₀ i) - (θ j - θ₀ j))) := by
      intro i j
      ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcross]
    ring
  rw [hexpand]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((θ i - θ₀ i) - (θ j - θ₀ j)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

end WeightVectors

end Papers.arxiv_2607_10038
