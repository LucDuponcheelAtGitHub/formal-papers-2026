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

public import Papers.arxiv_2607_10038.PairwiseComparison
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Incomplete Geometric Heuristic Rating Estimation as Linear Regression

Formalizes Section 2.2 (`sec:Preliminaries`) and Section 3 (`sec:Incomplete-geometric-HRE`) of
Kułakowski, Pustelnik, and Szybowski (`arXiv:2607.10038v3`): the partition of alternatives into
reference ($I_K$) and non-reference ($I_U$) sets, the arithmetic and geometric HRE linear
systems, the observation sets $O(C)$ and $O_<(C)$, the design matrices $X, X_U, X_K$, the
normal equations $\hat{\theta}_U = L_U^{-1} X_U^\top (y - X_K \theta_K)$, global optimality
for the logarithmic quadratic error criterion $\mathcal{E}$, and the graph-theoretic
characterization of positive definiteness and invertibility of $L_U = X_U^\top X_U$.

## Main declarations

- `Papers.arxiv_2607_10038.HREInstance`: pairwise comparison matrix equipped with reference
  alternatives $I_K$ and positive reference weights.
- `Papers.arxiv_2607_10038.HREInstance.obsPairs`,
  `Papers.arxiv_2607_10038.HREInstance.upperObsPairs`: expert-evaluated comparison sets
  $O(C)$ and $O_<(C)$.
- `Papers.arxiv_2607_10038.HREInstance.unknownDesign`,
  `Papers.arxiv_2607_10038.HREInstance.refDesign`,
  `Papers.arxiv_2607_10038.HREInstance.reducedLaplacian`: design matrices $X_U$, $X_K$, and
  normal matrix $L_U = X_U^\top X_U$.
- `Papers.arxiv_2607_10038.HREInstance.ghreEstimator`: least-squares logarithmic weight
  estimator $\hat{\theta}_U = L_U^{-1} X_U^\top (y - X_K \theta_K)$.
- `Papers.arxiv_2607_10038.HREInstance.reducedLaplacian_eq_submatrix_lapMatrix`:
  exact identity $X_U^\top X_U = L(C)|_{I_U \times I_U}$.
- `Papers.arxiv_2607_10038.HREInstance.logQuadError_exp_sub_opt`: global optimality and
  uniqueness of $\hat{\theta}_U$ for $\mathcal{E}$.
- `Papers.arxiv_2607_10038.HREInstance.reducedLaplacian_posDef_iff_reachable`:
  $L_U$ is positive definite (and invertible) iff every non-reference alternative is reachable
  in $G(C)$ from at least one reference alternative.

## Source correspondence

- Equations (1)–(10) (`sec:Preliminaries` lines 354–456 and `sec:Incomplete-geometric-HRE`
  lines 499–581).
-/

@[expose] public section

namespace Papers.arxiv_2607_10038

open Finset BigOperators Matrix

/-- An incomplete Heuristic Rating Estimation (HRE) problem on `n` alternatives (`Fin n`):
a pairwise comparison matrix `pc`, a subset `isRef` of reference alternatives ($I_K$), and
known strictly positive weights `refWeight` on $I_K$ (Section 2.2, lines 326–341). -/
structure HREInstance (n : ℕ) where
  /-- Pairwise comparison matrix $C$. -/
  pc : PCMatrix n
  /-- Index set $I_K$ of reference alternatives with a priori known weights. -/
  isRef : Finset (Fin n)
  /-- Known weights $w_j \in \mathbb{R}_+$ for reference alternatives $j \in I_K$. -/
  refWeight : {i : Fin n // i ∈ isRef} → ℝ
  /-- All reference weights are strictly positive. -/
  refWeight_pos : ∀ i, 0 < refWeight i

namespace HREInstance

variable {n : ℕ} (H : HREInstance n)

/-- Index subtype of non-reference alternatives $I_U = \{i \mid i \notin I_K\}$. -/
abbrev NonRef := {i : Fin n // i ∉ H.isRef}

/-- Index subtype of reference alternatives $I_K$. -/
abbrev Ref := {i : Fin n // i ∈ H.isRef}

/-- Set of expert-evaluated comparison pairs $O(C)$: pairs `(i, j)` where `c_{ij} ≠ ?` and at
least one of `i` or `j` is a non-reference alternative (eq. at line 432). -/
def obsPairs : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ H.pc.isDefined p.1 p.2 ∧ (p.1 ∉ H.isRef ∨ p.2 ∉ H.isRef)

/-- Upper-triangular observation set $O_<(C) = \{(i, j) \in O(C) \mid i < j\}$ (eq. at line 439).
-/
def upperObsPairs : Finset (Fin n × Fin n) :=
  H.obsPairs.filter fun p ↦ p.1 < p.2

/-- Index subtype of observations $O_<(C)$. -/
abbrev Obs := {p : Fin n × Fin n // p ∈ H.upperObsPairs}

theorem mem_upperObsPairs_iff (p : Fin n × Fin n) :
    p ∈ H.upperObsPairs ↔
      p.1 < p.2 ∧ H.pc.isDefined p.1 p.2 ∧ (p.1 ∉ H.isRef ∨ p.2 ∉ H.isRef) := by
  simp only [upperObsPairs, obsPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Number of missing off-diagonal entries $t_i$ in row `i` of `C` (line 375). -/
def missingOffDiagCount (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ ¬ H.pc.isDefined i j).card

/-- Auxiliary matrix $\widehat{C}$ for geometric HRE (eq. (3), lines 402–415): diagonal entry
`n - t_i - 1` and off-diagonal entry `-1` if `c_{ij} ≠ ?` else `0`. -/
def geomCoeffMatrix : Matrix (NonRef H) (NonRef H) ℝ :=
  fun i j ↦
    if i = j then ((n - H.missingOffDiagCount i.1 - 1 : ℕ) : ℝ)
    else if H.pc.isDefined i.1 j.1 then -1 else 0

/-- Right-hand side vector $b$ for geometric HRE (line 418):
$b_i = \sum_{j \neq i, c_{ij} \neq ?} \ln c_{ij} + \sum_{j \in I_K, c_{ij} \neq ?} \ln w(a_j)$.
-/
noncomputable def geomRhs (i : NonRef H) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ i.1 ∧ H.pc.isDefined i.1 j),
      Real.log (H.pc.val i.1 j)) +
    ∑ j : Ref H, if H.pc.isDefined i.1 j.1 then Real.log (H.refWeight j) else 0

/-- Arithmetic HRE coefficient matrix $\overline{C}$ (eq. (1), lines 360–374). -/
noncomputable def arithCoeffMatrix : Matrix (NonRef H) (NonRef H) ℝ :=
  fun i j ↦
    if i = j then 1
    else if H.pc.isDefined i.1 j.1 then
      -(1 / ((n - H.missingOffDiagCount i.1 - 1 : ℕ) : ℝ)) * H.pc.val i.1 j.1
    else 0

/-- Arithmetic HRE right-hand side vector $b$ (lines 378–384). -/
noncomputable def arithRhs (i : NonRef H) : ℝ :=
  ∑ j : Ref H, if H.pc.isDefined i.1 j.1 then
    (1 / ((n - H.missingOffDiagCount i.1 - 1 : ℕ) : ℝ)) * H.pc.val i.1 j.1 * H.refWeight j
  else 0

/-- Full unnormalized weight vector $\check{w}$ combining estimated weights $\exp(\theta_U)$ on
$I_U$ and known reference weights on $I_K$ (eq. (5), line 454). -/
noncomputable def fullUnnormWeights (θU : NonRef H → ℝ) (i : Fin n) : ℝ :=
  if hi : i ∈ H.isRef then H.refWeight ⟨i, hi⟩ else Real.exp (θU ⟨i, hi⟩)

theorem fullUnnormWeights_pos (θU : NonRef H → ℝ) (i : Fin n) :
    0 < H.fullUnnormWeights θU i := by
  unfold fullUnnormWeights
  split_ifs with hi
  · exact H.refWeight_pos ⟨i, hi⟩
  · exact Real.exp_pos _

/-- Full $\ell_1$-normalized weight vector $w = \check{w} / \|\check{w}\|_1$ (line 456). -/
noncomputable def fullNormWeights (θU : NonRef H → ℝ) : Fin n → ℝ :=
  normalizeL1 (H.fullUnnormWeights θU)

/-- Quadratic logarithmic error function $\mathcal{E}(w_U)$ (eq. (4), line 445):
$\sum_{(i, j) \in O_<(C)} (\ln c_{ij} - \ln(w_i / w_j))^2$. -/
noncomputable def logQuadError (wU : NonRef H → ℝ) : ℝ :=
  ∑ e : Obs H,
    let wAll : Fin n → ℝ := fun i ↦ if hi : i ∈ H.isRef then H.refWeight ⟨i, hi⟩ else wU ⟨i, hi⟩
    (Real.log (H.pc.val e.1.1 e.1.2) - Real.log (wAll e.1.1 / wAll e.1.2)) ^ 2

/-! ### Linear Regression Design Matrices and Normal Equations -/

/-- Full design matrix $X$ of size $|O_<(C)| \times n$, whose row for $(i, j) \in O_<(C)$ is
$x_{ij}^\top = e_i^\top - e_j^\top$ (eq. at lines 501–534). -/
def designMatrix : Matrix (Obs H) (Fin n) ℝ :=
  fun e k ↦ (if k = e.1.1 then 1 else 0) - (if k = e.1.2 then 1 else 0)

/-- Non-reference design matrix $X_U = X[:, I_U]$ (line 539). -/
def unknownDesign : Matrix (Obs H) (NonRef H) ℝ :=
  H.designMatrix.submatrix id Subtype.val

/-- Reference design matrix $X_K = X[:, I_K]$ (line 542). -/
def refDesign : Matrix (Obs H) (Ref H) ℝ :=
  H.designMatrix.submatrix id Subtype.val

/-- Response vector $y$ of log-comparisons $y_{ij} = \ln c_{ij}$ for $(i, j) \in O_<(C)$
(line 524). -/
noncomputable def obsLogVec (e : Obs H) : ℝ :=
  Real.log (H.pc.val e.1.1 e.1.2)

/-- Log-weight vector $\theta_K$ of reference alternatives (line 547). -/
noncomputable def refLogVec (k : Ref H) : ℝ :=
  Real.log (H.refWeight k)

/-- Adjusted response vector $\tilde{y} = y - X_K \theta_K$ (line 546). -/
noncomputable def adjustedResponse : Obs H → ℝ :=
  H.obsLogVec - H.refDesign *ᵥ H.refLogVec

/-- Normal matrix $L_U = X_U^\top X_U$ (line 567). -/
def reducedLaplacian : Matrix (NonRef H) (NonRef H) ℝ :=
  H.unknownDesignᵀ * H.unknownDesign

/-- Geometric HRE least-squares estimator $\hat{\theta}_U = L_U^{-1} X_U^\top (y - X_K \theta_K)$
(eq. (10), line 570). -/
noncomputable def ghreEstimator : NonRef H → ℝ :=
  H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ H.adjustedResponse)

private lemma sum_nonRef_add_sum_ref (f : Fin n → ℝ) :
    (∑ k : NonRef H, f k.1) + (∑ k : Ref H, f k.1) = ∑ k : Fin n, f k := by
  have h1 : (∑ k ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ H.isRef), f k) =
      ∑ k : NonRef H, f k.1 :=
    Finset.sum_subtype (Finset.univ.filter fun i : Fin n ↦ i ∉ H.isRef)
      (p := fun i : Fin n ↦ i ∉ H.isRef) (fun _ ↦ by simp) f
  have h2 : (∑ k ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ H.isRef), f k) =
      ∑ k : Ref H, f k.1 :=
    Finset.sum_subtype (Finset.univ.filter fun i : Fin n ↦ i ∈ H.isRef)
      (p := fun i : Fin n ↦ i ∈ H.isRef) (fun _ ↦ by simp) f
  rw [← h1, ← h2]
  exact Finset.sum_filter_not_add_sum_filter Finset.univ (fun i : Fin n ↦ i ∈ H.isRef) f

private lemma incidence_prod_offDiag {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    (((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
     ((if j = a then 1 else 0) - (if j = b then 1 else 0))) =
    if (a, b) = (i, j) ∨ (a, b) = (j, i) then -1 else 0 := by
  by_cases hia : i = a
  · subst hia
    by_cases hjb : j = b
    · subst hjb; simp [hij, Ne.symm hij]
    · simp [hab, Ne.symm hab, Ne.symm hij, hjb, Ne.symm hjb]
  · by_cases hib : i = b
    · subst hib
      by_cases hja : j = a
      · subst hja; simp [hij, Ne.symm hij]
      · simp [hab, Ne.symm hab, Ne.symm hij, hja, Ne.symm hja]
    · simp [hia, hib, Ne.symm hia, Ne.symm hib]

private lemma upperObsPairs_edge_iff {hC : H.pc.IsReciprocal} {a b : Fin n}
    (ha : a ∉ H.isRef) (hab : a ≠ b) :
    ((a < b ∧ (a, b) ∈ H.upperObsPairs) ∨ (b < a ∧ (b, a) ∈ H.upperObsPairs)) ↔
      (H.pc.comparisonGraph).Adj a b := by
  rw [H.pc.comparisonGraph_adj_iff_of_isReciprocal hC]
  simp only [mem_upperObsPairs_iff]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp only [hlt, true_and, not_lt.mpr hlt.le, false_and, or_false, hab, ne_eq, not_false_eq_true]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl ha⟩⟩
  · exact (hab rfl).elim
  · simp only [not_lt.mpr hgt.le, false_and, hgt, true_and, false_or, hab, ne_eq,
      not_false_eq_true]
    rw [hC.isDefined_symm b a]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr ha⟩⟩

/-- Key structural identity (Section 3, line 576): for any reciprocal PC matrix `C`,
$L_U = X_U^\top X_U$ equals the Laplacian matrix $L(C)$ of the comparison graph $G(C)$
restricted to the non-reference rows and columns $I_U \times I_U$. -/
theorem reducedLaplacian_eq_submatrix_lapMatrix (hC : H.pc.IsReciprocal) :
    H.reducedLaplacian =
      (H.pc.lapMatrix).submatrix (Subtype.val : NonRef H → Fin n) Subtype.val := by
  ext i j
  rw [submatrix_apply]
  change ∑ e : Obs H, H.unknownDesign e i * H.unknownDesign e j = H.pc.lapMatrix i.1 j.1
  by_cases hij : i = j
  · subst hij
    rw [H.pc.lapMatrix_diag i.1]
    have hterm : ∀ e : Obs H,
        H.unknownDesign e i * H.unknownDesign e i =
        if e.1.1 = i.1 ∨ e.1.2 = i.1 then 1 else 0 := by
      intro e
      have hne : e.1.1 ≠ e.1.2 := ((H.mem_upperObsPairs_iff e.1).mp e.2).1.ne
      simp only [unknownDesign, designMatrix, submatrix_apply, id_eq]
      by_cases h1 : i.1 = e.1.1
      · simp [h1, hne]
      · by_cases h2 : i.1 = e.1.2
        · simp [h2, hne.symm]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    simp_rw [hterm]
    rw [Finset.sum_coe_sort H.upperObsPairs
      (fun p ↦ if p.1 = i.1 ∨ p.2 = i.1 then (1 : ℝ) else 0)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    refine Finset.card_bij (fun p hp ↦ if p.1 = i.1 then p.2 else p.1) ?_ ?_ ?_
    · rintro ⟨p1, p2⟩ hp
      rw [Finset.mem_filter] at hp
      rw [SimpleGraph.mem_neighborFinset]
      rcases hp.2 with h1 | h2
      · subst h1
        have hlt : i.1 < p2 := ((H.mem_upperObsPairs_iff (i.1, p2)).mp hp.1).1
        simp only [↓reduceIte]
        exact (H.upperObsPairs_edge_iff (hC := hC) i.2 hlt.ne).mp (Or.inl ⟨hlt, hp.1⟩)
      · subst h2
        have hlt : p1 < i.1 := ((H.mem_upperObsPairs_iff (p1, i.1)).mp hp.1).1
        simp only [hlt.ne, ↓reduceIte]
        exact (H.upperObsPairs_edge_iff (hC := hC) i.2 hlt.ne').mp (Or.inr ⟨hlt, hp.1⟩)
    · rintro ⟨a1, b1⟩ hp₁ ⟨a2, b2⟩ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have hlt₁ := ((H.mem_upperObsPairs_iff (a1, b1)).mp hp₁.1).1
      have hlt₂ := ((H.mem_upperObsPairs_iff (a2, b2)).mp hp₂.1).1
      dsimp only at hlt₁ hlt₂
      rcases hp₁.2 with h1 | h1 <;> rcases hp₂.2 with h2 | h2
      · subst h1; subst h2; simp only [↓reduceIte] at heq; subst heq; rfl
      · subst h1; subst h2; simp only [hlt₂.ne, ↓reduceIte] at heq; omega
      · subst h1; subst h2; simp only [hlt₁.ne, ↓reduceIte] at heq; omega
      · subst h1; subst h2; simp only [hlt₁.ne, hlt₂.ne, ↓reduceIte] at heq; subst heq; rfl
    · intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      have hne : i.1 ≠ b := H.pc.comparisonGraph.ne_of_adj hb
      rcases (H.upperObsPairs_edge_iff (hC := hC) i.2 hne).mpr hb with ⟨hlt, hp⟩ | ⟨hlt, hp⟩
      · refine ⟨(i.1, b), Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩, by simp⟩
      · refine ⟨(b, i.1), Finset.mem_filter.mpr ⟨hp, Or.inr rfl⟩, by simp [hlt.ne]⟩
  · have hne_val : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    rw [H.pc.lapMatrix_offDiag hne_val]
    have hterm : ∀ e : Obs H,
        H.unknownDesign e i * H.unknownDesign e j =
        if (e.1 = (i.1, j.1) ∨ e.1 = (j.1, i.1)) then -1 else 0 := by
      intro e
      have he : e.1.1 ≠ e.1.2 := ((H.mem_upperObsPairs_iff e.1).mp e.2).1.ne
      exact incidence_prod_offDiag hne_val he
    simp_rw [hterm]
    rw [Finset.sum_coe_sort H.upperObsPairs
      (fun p ↦ if p = (i.1, j.1) ∨ p = (j.1, i.1) then (-1 : ℝ) else 0)]
    split_ifs with hadj
    · rcases (H.upperObsPairs_edge_iff (hC := hC) i.2 hne_val).mpr hadj with
        ⟨hlt, hp⟩ | ⟨hlt, hp⟩
      · rw [Finset.sum_eq_single (i.1, j.1)]
        · simp
        · intro p hp hpne
          have hpne' : p ≠ (j.1, i.1) := by
            intro h; subst h; exact not_lt.mpr hlt.le ((H.mem_upperObsPairs_iff _).mp hp).1
          simp [hpne, hpne']
        · intro hnot; exact (hnot hp).elim
      · rw [Finset.sum_eq_single (j.1, i.1)]
        · simp
        · intro p hp hpne
          have hpne' : p ≠ (i.1, j.1) := by
            intro h; subst h; exact not_lt.mpr hlt.le ((H.mem_upperObsPairs_iff _).mp hp).1
          simp [hpne, hpne']
        · intro hnot; exact (hnot hp).elim
    · apply Finset.sum_eq_zero
      intro p hp
      have hnot : ¬ (p = (i.1, j.1) ∨ p = (j.1, i.1)) := by
        rintro (rfl | rfl)
        · exact hadj ((H.upperObsPairs_edge_iff (hC := hC) i.2 hne_val).mp
            (Or.inl ⟨((H.mem_upperObsPairs_iff _).mp hp).1, hp⟩))
        · exact hadj ((H.upperObsPairs_edge_iff (hC := hC) i.2 hne_val).mp
            (Or.inr ⟨((H.mem_upperObsPairs_iff _).mp hp).1, hp⟩))
      simp [hnot]

/-- Equivalence of $L_U$ and $\widehat{C}$ (eq. (3) and line 668): when `C` is reciprocal,
`H.reducedLaplacian = H.geomCoeffMatrix`. -/
theorem reducedLaplacian_eq_geomCoeffMatrix (hC : H.pc.IsReciprocal) :
    H.reducedLaplacian = H.geomCoeffMatrix := by
  rw [H.reducedLaplacian_eq_submatrix_lapMatrix hC]
  ext i j
  simp only [submatrix_apply, geomCoeffMatrix]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, H.pc.lapMatrix_diag i.1]
    congr 1
    have hcompl : (Finset.univ.filter fun k : Fin n ↦ k ≠ i.1 ∧ H.pc.isDefined i.1 k).card +
        H.missingOffDiagCount i.1 + 1 = n := by
      unfold missingOffDiagCount
      have h1 : (Finset.univ.filter fun k : Fin n ↦ k ≠ i.1 ∧ H.pc.isDefined i.1 k).card +
          (Finset.univ.filter fun k : Fin n ↦ k ≠ i.1 ∧ ¬ H.pc.isDefined i.1 k).card =
          (Finset.univ.filter fun k : Fin n ↦ k ≠ i.1).card := by
        have hpart := Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun k : Fin n ↦ k ≠ i.1)
          (fun k : Fin n ↦ H.pc.isDefined i.1 k) (fun _ ↦ (1 : ℕ))
        simpa [Finset.filter_filter] using hpart
      have h2 : (Finset.univ.filter fun k : Fin n ↦ k ≠ i.1).card = n - 1 := by
        rw [Finset.filter_ne']
        simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hn1 : 1 ≤ n := Fin.pos i.1
      omega
    have hdeg : (H.pc.comparisonGraph).degree i.1 =
        (Finset.univ.filter fun k : Fin n ↦ k ≠ i.1 ∧ H.pc.isDefined i.1 k).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext k
      simp only [SimpleGraph.mem_neighborFinset, H.pc.comparisonGraph_adj_iff_of_isReciprocal hC,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
    rw [hdeg]
    omega
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    simp only [hij, ↓reduceIte, H.pc.lapMatrix_offDiag hne,
      H.pc.comparisonGraph_adj_iff_of_isReciprocal hC, hne, ne_eq, not_false_eq_true, true_and]

/-- Exact equivalence of the regression right-hand side $X_U^\top (y - X_K \theta_K)$ and the
geometric HRE vector $b_{\mathrm{geom}}$ (eqs. (2) and (9)) for any reciprocal PC matrix `C`.
-/
theorem unknownDesign_transpose_mul_adjusted_eq_geomRhs (hC : H.pc.IsReciprocal) :
    H.unknownDesignᵀ *ᵥ H.adjustedResponse = H.geomRhs := by
  ext i
  have hlog_inv : ∀ a b : Fin n, H.pc.isDefined a b →
      Real.log (H.pc.val a b) = -Real.log (H.pc.val b a) := by
    intro a b hab
    rw [hC.val_inv hab, Real.log_inv]
  simp only [adjustedResponse, mulVec_sub, Pi.sub_apply]
  have hy : (H.unknownDesignᵀ *ᵥ H.obsLogVec) i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ i.1 ∧ H.pc.isDefined i.1 j),
        Real.log (H.pc.val i.1 j) := by
    change ∑ e : Obs H,
      ((if i.1 = e.1.1 then (1 : ℝ) else 0) - (if i.1 = e.1.2 then 1 else 0)) *
        Real.log (H.pc.val e.1.1 e.1.2) = _
    rw [Finset.sum_coe_sort H.upperObsPairs
      (fun p ↦ ((if i.1 = p.1 then (1 : ℝ) else 0) - (if i.1 = p.2 then 1 else 0)) *
        Real.log (H.pc.val p.1 p.2))]
    rw [← Finset.sum_subset (Finset.filter_subset (fun p : Fin n × Fin n ↦ p.1 = i.1 ∨ p.2 = i.1)
      H.upperObsPairs)]
    · refine Finset.sum_bij (fun p hp ↦ if p.1 = i.1 then p.2 else p.1) ?_ ?_ ?_ ?_
      · rintro ⟨p1, p2⟩ hp
        rw [Finset.mem_filter] at hp
        have hmem := (H.mem_upperObsPairs_iff (p1, p2)).mp hp.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hp.2 with h1 | h2
        · subst h1
          simp only [↓reduceIte]
          exact ⟨hmem.1.ne', hmem.2.1⟩
        · subst h2
          simp only [hmem.1.ne, ↓reduceIte]
          exact ⟨hmem.1.ne, (hC.isDefined_symm p1 i.1).mp hmem.2.1⟩
      · rintro ⟨a1, b1⟩ hp₁ ⟨a2, b2⟩ hp₂ heq
        rw [Finset.mem_filter] at hp₁ hp₂
        have hlt₁ := ((H.mem_upperObsPairs_iff (a1, b1)).mp hp₁.1).1
        have hlt₂ := ((H.mem_upperObsPairs_iff (a2, b2)).mp hp₂.1).1
        dsimp only at hlt₁ hlt₂
        rcases hp₁.2 with h1 | h1 <;> rcases hp₂.2 with h2 | h2
        · subst h1; subst h2; simp only [↓reduceIte] at heq; subst heq; rfl
        · subst h1; subst h2; simp only [hlt₂.ne, ↓reduceIte] at heq; omega
        · subst h1; subst h2; simp only [hlt₁.ne, ↓reduceIte] at heq; omega
        · subst h1; subst h2; simp only [hlt₁.ne, hlt₂.ne, ↓reduceIte] at heq; subst heq; rfl
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rcases (H.upperObsPairs_edge_iff (hC := hC) i.2 hb.1.symm).mpr
          ((H.pc.comparisonGraph_adj_iff_of_isReciprocal hC i.1 b).mpr ⟨hb.1.symm, hb.2⟩) with
          ⟨hlt, hp⟩ | ⟨hlt, hp⟩
        · exact ⟨(i.1, b), Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩, by simp⟩
        · exact ⟨(b, i.1), Finset.mem_filter.mpr ⟨hp, Or.inr rfl⟩, by simp [hlt.ne]⟩
      · rintro ⟨p1, p2⟩ hp
        rw [Finset.mem_filter] at hp
        have hmem := (H.mem_upperObsPairs_iff (p1, p2)).mp hp.1
        rcases hp.2 with h1 | h2
        · subst h1
          simp [hmem.1.ne]
        · subst h2
          simp only [hmem.1.ne, Ne.symm hmem.1.ne, ↓reduceIte, zero_sub, neg_one_mul]
          exact (hlog_inv i.1 p1 ((hC.isDefined_symm p1 i.1).mp hmem.2.1)).symm
    · intro p hp hnot
      rw [Finset.mem_filter] at hnot
      have h1 : i.1 ≠ p.1 := fun h ↦ hnot ⟨hp, Or.inl h.symm⟩
      have h2 : i.1 ≠ p.2 := fun h ↦ hnot ⟨hp, Or.inr h.symm⟩
      simp [h1, h2]
  have hK : (H.unknownDesignᵀ *ᵥ (H.refDesign *ᵥ H.refLogVec)) i =
      - ∑ j : Ref H, if H.pc.isDefined i.1 j.1 then Real.log (H.refWeight j) else 0 := by
    change ∑ e : Obs H, H.unknownDesign e i * ∑ j : Ref H, H.refDesign e j * H.refLogVec j = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : i.1 ≠ j.1 := fun h ↦ i.2 (h ▸ j.2)
    have hterm : ∀ e : Obs H,
        H.unknownDesign e i * (H.refDesign e j * H.refLogVec j) =
        (if e.1 = (i.1, j.1) ∨ e.1 = (j.1, i.1) then -1 else 0) * H.refLogVec j := by
      intro e
      rw [← mul_assoc]
      congr 1
      have he : e.1.1 ≠ e.1.2 := ((H.mem_upperObsPairs_iff e.1).mp e.2).1.ne
      exact incidence_prod_offDiag hij he
    simp_rw [hterm, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort H.upperObsPairs
      (fun p ↦ if p = (i.1, j.1) ∨ p = (j.1, i.1) then (-1 : ℝ) else 0)]
    split_ifs with hdef
    · rcases (H.upperObsPairs_edge_iff (hC := hC) i.2 hij).mpr
        ((H.pc.comparisonGraph_adj_iff_of_isReciprocal hC i.1 j.1).mpr ⟨hij, hdef⟩) with
        ⟨hlt, hp⟩ | ⟨hlt, hp⟩
      · rw [Finset.sum_eq_single (i.1, j.1)]
        · simp [refLogVec]
        · intro p hp hpne
          have hpne' : p ≠ (j.1, i.1) := by
            intro h; subst h; exact not_lt.mpr hlt.le ((H.mem_upperObsPairs_iff _).mp hp).1
          simp [hpne, hpne']
        · intro hnot; exact (hnot hp).elim
      · rw [Finset.sum_eq_single (j.1, i.1)]
        · simp [refLogVec]
        · intro p hp hpne
          have hpne' : p ≠ (i.1, j.1) := by
            intro h; subst h; exact not_lt.mpr hlt.le ((H.mem_upperObsPairs_iff _).mp hp).1
          simp [hpne, hpne']
        · intro hnot; exact (hnot hp).elim
    · have hzero : ∑ p ∈ H.upperObsPairs,
          (if p = (i.1, j.1) ∨ p = (j.1, i.1) then (-1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hnot : ¬ (p = (i.1, j.1) ∨ p = (j.1, i.1)) := by
          rintro (rfl | rfl)
          · exact hdef ((H.mem_upperObsPairs_iff _).mp hp).2.1
          · exact hdef ((hC.isDefined_symm i.1 j.1).mpr ((H.mem_upperObsPairs_iff _).mp hp).2.1)
        simp [hnot]
      rw [hzero, zero_mul, neg_zero]
  rw [hy, hK, geomRhs]
  ring

/-- Exact equivalence between the logarithmic quadratic error $\mathcal{E}(\exp \theta_U)$
(eq. (4)) and the linear regression residual sum of squares $\|\tilde{y} - X_U \theta_U\|_2^2$
(eq. (6), line 511). -/
theorem logQuadError_exp_eq_residual_sq (θU : NonRef H → ℝ) :
    H.logQuadError (fun i ↦ Real.exp (θU i)) =
      ∑ e : Obs H, (H.adjustedResponse e - (H.unknownDesign *ᵥ θU) e) ^ 2 := by
  unfold logQuadError
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only
  have hlogw : ∀ k : Fin n,
      Real.log (if hk : k ∈ H.isRef then H.refWeight ⟨k, hk⟩ else Real.exp (θU ⟨k, hk⟩)) =
      if hk : k ∈ H.isRef then H.refLogVec ⟨k, hk⟩ else θU ⟨k, hk⟩ := by
    intro k
    split_ifs with hk
    · rfl
    · exact Real.log_exp _
  have hw_pos : ∀ k : Fin n,
      0 < (if hk : k ∈ H.isRef then H.refWeight ⟨k, hk⟩ else Real.exp (θU ⟨k, hk⟩)) := by
    intro k
    split_ifs with hk
    · exact H.refWeight_pos ⟨k, hk⟩
    · exact Real.exp_pos _
  rw [Real.log_div (hw_pos e.1.1).ne' (hw_pos e.1.2).ne', hlogw e.1.1, hlogw e.1.2]
  congr 1
  simp only [adjustedResponse, Pi.sub_apply, obsLogVec, mulVec, dotProduct,
    unknownDesign, refDesign, designMatrix, submatrix_apply, id_eq]
  let f : Fin n → ℝ := fun k ↦ if hk : k ∈ H.isRef then H.refLogVec ⟨k, hk⟩ else θU ⟨k, hk⟩
  have hf_nonref : ∀ k : NonRef H, θU k = f k.1 := fun k ↦ by simp [f, k.2]
  have hf_ref : ∀ k : Ref H, H.refLogVec k = f k.1 := fun k ↦ by simp [f, k.2]
  simp_rw [hf_nonref, hf_ref]
  have hsplit := H.sum_nonRef_add_sum_ref
    (fun k ↦ ((if k = e.1.1 then (1 : ℝ) else 0) - (if k = e.1.2 then 1 else 0)) * f k)
  have huniv : ∑ k : Fin n,
      ((if k = e.1.1 then (1 : ℝ) else 0) - (if k = e.1.2 then 1 else 0)) * f k =
      f e.1.1 - f e.1.2 := by
    simp [sub_mul]
  simp only [dite_eq_ite, ite_self]
  linarith

/-- Global least-squares optimality theorem (Section 3, eqs. (4), (8)–(10)): if $\hat{\theta}_U$
satisfies the normal equations $L_U \hat{\theta}_U = X_U^\top \tilde{y}$, then for every
$\theta_U \in \mathbb{R}^{I_U}$,
$\mathcal{E}(\exp \theta_U) - \mathcal{E}(\exp \hat{\theta}_U) =
\|X_U(\theta_U - \hat{\theta}_U)\|_2^2 \ge 0$. -/
theorem logQuadError_exp_sub_opt {θHat : NonRef H → ℝ}
    (hopt : H.reducedLaplacian *ᵥ θHat = H.unknownDesignᵀ *ᵥ H.adjustedResponse)
    (θU : NonRef H → ℝ) :
    H.logQuadError (fun i ↦ Real.exp (θU i)) -
      H.logQuadError (fun i ↦ Real.exp (θHat i)) =
    ∑ e : Obs H, (H.unknownDesign *ᵥ (θU - θHat)) e ^ 2 := by
  rw [H.logQuadError_exp_eq_residual_sq θU, H.logQuadError_exp_eq_residual_sq θHat,
    ← Finset.sum_sub_distrib]
  have horth : ∑ e : Obs H,
      (H.adjustedResponse e - (H.unknownDesign *ᵥ θHat) e) *
        (H.unknownDesign *ᵥ (θU - θHat)) e = 0 := by
    have h1 : ∑ e : Obs H,
        (H.adjustedResponse e - (H.unknownDesign *ᵥ θHat) e) *
          (H.unknownDesign *ᵥ (θU - θHat)) e =
        dotProduct (H.unknownDesignᵀ *ᵥ (H.adjustedResponse - H.unknownDesign *ᵥ θHat))
          (θU - θHat) := by
      simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Pi.sub_apply, mulVec, dotProduct]
      ring
    have h2 : H.unknownDesignᵀ *ᵥ (H.adjustedResponse - H.unknownDesign *ᵥ θHat) = 0 := by
      rw [mulVec_sub, mulVec_mulVec]
      change H.unknownDesignᵀ *ᵥ H.adjustedResponse - H.reducedLaplacian *ᵥ θHat = 0
      rw [hopt, sub_self]
    rw [h1, h2, zero_dotProduct]
  have hexpand : ∀ e : Obs H,
      (H.adjustedResponse e - (H.unknownDesign *ᵥ θU) e) ^ 2 -
      (H.adjustedResponse e - (H.unknownDesign *ᵥ θHat) e) ^ 2 =
      (H.unknownDesign *ᵥ (θU - θHat)) e ^ 2 -
      2 * ((H.adjustedResponse e - (H.unknownDesign *ᵥ θHat) e) *
        (H.unknownDesign *ᵥ (θU - θHat)) e) := by
    intro e
    have hdiff : (H.unknownDesign *ᵥ θU) e - (H.unknownDesign *ᵥ θHat) e =
        (H.unknownDesign *ᵥ (θU - θHat)) e := by
      rw [mulVec_sub, Pi.sub_apply]
    set a := H.adjustedResponse e - (H.unknownDesign *ᵥ θHat) e
    set b := (H.unknownDesign *ᵥ (θU - θHat)) e
    have hab : H.adjustedResponse e - (H.unknownDesign *ᵥ θU) e = a - b := by
      dsimp only [a, b]
      linarith
    rw [hab]
    ring
  simp_rw [hexpand, Finset.sum_sub_distrib, ← Finset.mul_sum, horth, mul_zero, sub_zero]

theorem logQuadError_exp_ge_opt {θHat : NonRef H → ℝ}
    (hopt : H.reducedLaplacian *ᵥ θHat = H.unknownDesignᵀ *ᵥ H.adjustedResponse)
    (θU : NonRef H → ℝ) :
    H.logQuadError (fun i ↦ Real.exp (θHat i)) ≤
      H.logQuadError (fun i ↦ Real.exp (θU i)) := by
  have h := H.logQuadError_exp_sub_opt hopt θU
  have hnonneg : 0 ≤ ∑ e : Obs H, (H.unknownDesign *ᵥ (θU - θHat)) e ^ 2 :=
    Finset.sum_nonneg fun e _ ↦ sq_nonneg _
  linarith

/-- When $L_U$ is positive definite (hence invertible), $\hat{\theta}_U = \text{ghreEstimator } H$
satisfies the normal equations and is the unique global minimizer of $\mathcal{E}(\exp \cdot)$. -/
theorem reducedLaplacian_mulVec_ghreEstimator (hpos : H.reducedLaplacian.PosDef) :
    H.reducedLaplacian *ᵥ H.ghreEstimator = H.unknownDesignᵀ *ᵥ H.adjustedResponse := by
  unfold ghreEstimator
  rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit),
    one_mulVec]

theorem ghreEstimator_unique_minimizer (hpos : H.reducedLaplacian.PosDef) {θU : NonRef H → ℝ}
    (hle : H.logQuadError (fun i ↦ Real.exp (θU i)) ≤
      H.logQuadError (fun i ↦ Real.exp (H.ghreEstimator i))) :
    θU = H.ghreEstimator := by
  have hdiff := H.logQuadError_exp_sub_opt (H.reducedLaplacian_mulVec_ghreEstimator hpos) θU
  have hsum_zero : ∑ e : Obs H, (H.unknownDesign *ᵥ (θU - H.ghreEstimator)) e ^ 2 = 0 := by
    have hnonneg : 0 ≤ ∑ e : Obs H, (H.unknownDesign *ᵥ (θU - H.ghreEstimator)) e ^ 2 :=
      Finset.sum_nonneg fun e _ ↦ sq_nonneg _
    linarith
  have hdot : dotProduct (θU - H.ghreEstimator)
      (H.reducedLaplacian *ᵥ (θU - H.ghreEstimator)) = 0 := by
    rw [reducedLaplacian, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simpa [dotProduct, sq] using hsum_zero
  have hzero : θU - H.ghreEstimator = 0 := by
    by_contra hne
    have hgt := hpos.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hgt
    exact hgt.ne' hdot
  exact sub_eq_zero.mp hzero

/-- Graph-theoretic characterization of invertibility and positive definiteness (lines 427–429,
578–581, 1464–1482): for any reciprocal PC matrix `C`, the reduced Laplacian $L_U = X_U^\top X_U$
is positive definite (and hence invertible) **if and only if** every non-reference alternative
$i \in I_U$ has a path in the comparison graph $G(C)$ to at least one reference alternative
$j \in I_K$. -/
theorem reducedLaplacian_posDef_iff_reachable (hC : H.pc.IsReciprocal) :
    H.reducedLaplacian.PosDef ↔
      ∀ i : Fin n, i ∉ H.isRef → ∃ j ∈ H.isRef, (H.pc.comparisonGraph).Reachable i j := by
  rw [H.reducedLaplacian_eq_submatrix_lapMatrix hC]
  have hpsd :
      ((H.pc.lapMatrix).submatrix (Subtype.val : NonRef H → Fin n) Subtype.val).PosSemidef :=
    (SimpleGraph.posSemidef_lapMatrix ℝ H.pc.comparisonGraph).submatrix Subtype.val
  constructor
  · intro hpos i hi
    by_contra hno
    push Not at hno
    let u : NonRef H → ℝ := fun a ↦ if (H.pc.comparisonGraph).Reachable i a.1 then 1 else 0
    let x : Fin n → ℝ := fun a ↦ if (H.pc.comparisonGraph).Reachable i a then 1 else 0
    have hu_ne : u ≠ 0 := by
      intro h0
      have h1 := congr_fun h0 ⟨i, hi⟩
      simp [u] at h1
    have hx_ker : H.pc.lapMatrix *ᵥ x = 0 := by
      rw [PCMatrix.lapMatrix_def, SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
      intro a b hab
      simp only [x]
      split_ifs with ha hb hb
      · rfl
      · exact (hb (ha.trans hab)).elim
      · exact (ha (hb.trans hab.symm)).elim
      · rfl
    have hu_ker :
        ((H.pc.lapMatrix).submatrix (Subtype.val : NonRef H → Fin n) Subtype.val) *ᵥ u = 0 := by
      ext a
      simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
      have hsplit := H.sum_nonRef_add_sum_ref (fun k ↦ H.pc.lapMatrix a.1 k * x k)
      have href0 : ∑ k : Ref H, H.pc.lapMatrix a.1 k.1 * x k.1 = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hnr : ¬ (H.pc.comparisonGraph).Reachable i k.1 := hno k.1 k.2
        simp [x, hnr]
      have hnonref : ∑ k : NonRef H, H.pc.lapMatrix a.1 k.1 * x k.1 =
          ∑ k : NonRef H, H.pc.lapMatrix a.1 k.1 * u k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [u, x]
      have ha0 := congr_fun hx_ker a.1
      simp only [mulVec, dotProduct, Pi.zero_apply] at ha0
      linarith
    exact hu_ne (hpos.mulVec_injective (hu_ker.trans (mulVec_zero _).symm))
  · intro hreach
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun u hu ↦ ?_
    have hnonneg : 0 ≤ dotProduct u (((H.pc.lapMatrix).submatrix
        (Subtype.val : NonRef H → Fin n) Subtype.val) *ᵥ u) := by
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg u
    refine lt_of_le_of_ne hnonneg (Ne.symm fun hzero ↦ hu ?_)
    let x : Fin n → ℝ := fun a ↦ if ha : a ∈ H.isRef then 0 else u ⟨a, ha⟩
    have hdot : (H.pc.lapMatrix).toLinearMap₂' ℝ x x = 0 := by
      rw [Matrix.toLinearMap₂'_apply']
      have heq : dotProduct x (H.pc.lapMatrix *ᵥ x) =
          dotProduct u (((H.pc.lapMatrix).submatrix
            (Subtype.val : NonRef H → Fin n) Subtype.val) *ᵥ u) := by
        simp only [dotProduct, mulVec, submatrix_apply]
        rw [← H.sum_nonRef_add_sum_ref (fun a ↦ x a * ∑ b : Fin n, H.pc.lapMatrix a b * x b)]
        have href_out : ∑ a : Ref H, x a.1 * ∑ b : Fin n, H.pc.lapMatrix a.1 b * x b = 0 := by
          apply Finset.sum_eq_zero
          intro a _
          simp [x, a.2]
        rw [href_out, add_zero]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← H.sum_nonRef_add_sum_ref (fun b ↦ H.pc.lapMatrix a.1 b * x b)]
        have href_in : ∑ b : Ref H, H.pc.lapMatrix a.1 b.1 * x b.1 = 0 := by
          apply Finset.sum_eq_zero
          intro b _
          simp [x, b.2]
        rw [href_in, add_zero]
        congr 1
        · simp [x, a.2]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [x, b.2]
      simp only [star_trivial] at hzero
      rw [heq, hzero]
    rw [PCMatrix.lapMatrix_def,
      SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable] at hdot
    ext a
    obtain ⟨j, hj, hr⟩ := hreach a.1 a.2
    have h1 := hdot a.1 j hr
    simp only [x, a.2, hj, ↓reduceDIte] at h1
    exact h1

end HREInstance

end Papers.arxiv_2607_10038
