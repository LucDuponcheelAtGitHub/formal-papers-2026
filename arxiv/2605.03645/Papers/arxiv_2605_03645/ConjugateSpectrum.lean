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

public import Papers.arxiv_2605_03645.FerrersDiagrams
public import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Laplacian Spectrum vs. Conjugate Degree Spectrum of Threshold Graphs

Formalization of the Laplacian spectrum multiset, conjugate degree spectrum multiset, graph
complementation spectral duality, and the forward implication from `IsThresholdGraph` (and
`{P₄, C₄, 2K₂}`-freeness) to `HasConjugateLaplacianSpectrum` from Borg, Sciriha, and Sherman
(`arXiv:2605.03645v2`).

## Main declarations

* `Papers.arxiv_2605_03645.laplacianSpectrumMultiset`,
  `Papers.arxiv_2605_03645.conjDegSpectrumMultiset`,
  `Papers.arxiv_2605_03645.HasConjugateLaplacianSpectrum`
* `Papers.arxiv_2605_03645.laplacianSpectrumMultiset_compl`,
  `Papers.arxiv_2605_03645.hasConjugateLaplacianSpectrum_compl`,
  `Papers.arxiv_2605_03645.hasConjugateLaplacianSpectrum_thresholdSeqGraph`,
  `Papers.arxiv_2605_03645.hasConjugateLaplacianSpectrum_of_isThresholdGraph`,
  `Papers.arxiv_2605_03645.hasConjugateLaplacianSpectrum_of_forbidden`,
  `Papers.arxiv_2605_03645.conjDegSpectrumMultiset_of_connected`

## Source correspondence

* Section 2.1, Theorem 2.6 part (iv) (`SpectralTechnqsNSGVertxLab.tex`, lines 301–311):
  `laplacianSpectrumMultiset`, `conjDegSpectrumMultiset`, `HasConjugateLaplacianSpectrum`,
  `hasConjugateLaplacianSpectrum_of_isThresholdGraph`, `hasConjugateLaplacianSpectrum_of_forbidden`,
  `conjDegSpectrumMultiset_of_connected`
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2605_03645

/-! ### 4. Laplacian Spectrum vs. Conjugate Degree Spectrum (iv) and `(iii) → (iv)` -/

section LaplacianAndConjugateSpectrum

variable {V : Type*} [Fintype V]

/-- The multiset of real eigenvalues (counted with multiplicity) of `G.lapMatrix ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def laplacianSpectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] :
    Multiset ℝ :=
  let _ := Classical.decEq V
  Finset.univ.val.map (G.isHermitian_lapMatrix ℝ).eigenvalues

/-- Definitional expansion of `laplacianSpectrumMultiset`. -/
theorem laplacianSpectrumMultiset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianSpectrumMultiset G =
      let _ := Classical.decEq V
      Finset.univ.val.map (G.isHermitian_lapMatrix ℝ).eigenvalues := rfl

/-- Evaluation of `laplacianSpectrumMultiset` using any `[DecidableEq V]` instance. -/
theorem laplacianSpectrumMultiset_eq [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : laplacianSpectrumMultiset G =
      Finset.univ.val.map (G.isHermitian_lapMatrix ℝ).eigenvalues := by
  rw [laplacianSpectrumMultiset_def]; congr!

/-- `laplacianSpectrumMultiset G` equals the multiset of roots of `(G.lapMatrix ℝ).charpoly`. -/
theorem laplacianSpectrumMultiset_eq_roots_charpoly [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianSpectrumMultiset G = (G.lapMatrix ℝ).charpoly.roots := by
  rw [laplacianSpectrumMultiset_eq]
  simpa using (G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues.symm

/-- The conjugate degree spectrum multiset of `G`, consisting of `0` with multiplicity
`Fintype.card V - (degreeDiagram G).rowLen 0` together with the conjugate degree sequence
`(degreeDiagram G).transpose.rowLens`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def conjDegSpectrumMultiset
    (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℝ :=
  Multiset.replicate (Fintype.card V - (degreeDiagram G).rowLen 0) (0 : ℝ) +
    ((degreeDiagram G).transpose.rowLens : Multiset ℕ).map Nat.cast

/-- Definitional expansion of `conjDegSpectrumMultiset`. -/
theorem conjDegSpectrumMultiset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    conjDegSpectrumMultiset G =
      Multiset.replicate (Fintype.card V - (degreeDiagram G).rowLen 0) (0 : ℝ) +
        ((degreeDiagram G).transpose.rowLens : Multiset ℕ).map Nat.cast := rfl

/-- Characterization (iv) of threshold graphs: the Laplacian spectrum multiset coincides with
`conjDegSpectrumMultiset G`. -/
@[expose, nolint defsWithUnderscore]
def HasConjugateLaplacianSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  laplacianSpectrumMultiset G = conjDegSpectrumMultiset G

/-- Definitional expansion of `HasConjugateLaplacianSpectrum`. -/
theorem hasConjugateLaplacianSpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasConjugateLaplacianSpectrum G =
      (laplacianSpectrumMultiset G = conjDegSpectrumMultiset G) := rfl

/-- Logical characterization of `HasConjugateLaplacianSpectrum`. -/
@[simp, grind =]
theorem hasConjugateLaplacianSpectrum_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasConjugateLaplacianSpectrum G ↔
      laplacianSpectrumMultiset G = conjDegSpectrumMultiset G := Iff.rfl

/-- Graph isomorphisms preserve `laplacianSpectrumMultiset`. -/
theorem iso_laplacianSpectrumMultiset_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : laplacianSpectrumMultiset G = laplacianSpectrumMultiset H := by
  classical
  rw [laplacianSpectrumMultiset_eq_roots_charpoly, laplacianSpectrumMultiset_eq_roots_charpoly,
    e.charpoly_lapMatrix_eq]

/-- Graph isomorphisms preserve `conjDegSpectrumMultiset`. -/
theorem iso_conjDegSpectrumMultiset_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : conjDegSpectrumMultiset G = conjDegSpectrumMultiset H := by
  rw [conjDegSpectrumMultiset_def, conjDegSpectrumMultiset_def,
    Fintype.card_congr e.toEquiv, iso_degreeDiagram_eq e]

/-- Graph isomorphisms preserve `HasConjugateLaplacianSpectrum`. -/
theorem iso_hasConjugateLaplacianSpectrum_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : HasConjugateLaplacianSpectrum G ↔ HasConjugateLaplacianSpectrum H := by
  rw [hasConjugateLaplacianSpectrum_iff, hasConjugateLaplacianSpectrum_iff,
    iso_laplacianSpectrumMultiset_eq e, iso_conjDegSpectrumMultiset_eq e]

private lemma conjDegSpectrumMultiset_eq_zero_of_card_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] (h0 : Fintype.card V = 0) :
    conjDegSpectrumMultiset G = 0 := by
  rw [conjDegSpectrumMultiset_def, h0, Nat.zero_sub, Multiset.replicate_zero, zero_add]
  have hcol0 : (degreeDiagram G).transpose.colLen 0 = 0 := by
    rw [YoungDiagram.colLen_transpose]; exact rowLen_degreeDiagram_eq_zero_of_le G (by omega)
  rw [show ((degreeDiagram G).transpose.rowLens : Multiset ℕ) = 0 by
    rw [YoungDiagram.coe_rowLens, hcol0, Finset.range_zero, Finset.empty_val, Multiset.map_zero],
    Multiset.map_zero]

private lemma degree_sum_bot_fin_one_inl (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G ⊕g (⊥ : SimpleGraph (Fin 1))).Adj] (u : V) :
    (G ⊕g (⊥ : SimpleGraph (Fin 1))).degree (.inl u) = G.degree u := by
  rw [← (G ⊕g (⊥ : SimpleGraph (Fin 1))).card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (x : V ⊕ Fin 1) hx ↦ match x with
      | .inl w => w | .inr _ => False.elim (by simp at hx))
    (fun x hx ↦ by
      simp only [SimpleGraph.mem_neighborFinset] at hx ⊢; rcases x with w | _ <;> simp_all)
    (fun x₁ h₁ x₂ h₂ h ↦ by
      simp only [SimpleGraph.mem_neighborFinset] at h₁ h₂
      rcases x₁ with w₁ | _ <;> rcases x₂ with w₂ | _ <;> simp_all)
    (fun w hw ↦ ⟨.inl w, by simpa using hw, rfl⟩)

private lemma degree_sum_bot_fin_one_inr (G : SimpleGraph V)
    [DecidableRel (G ⊕g (⊥ : SimpleGraph (Fin 1))).Adj] (a : Fin 1) :
    (G ⊕g (⊥ : SimpleGraph (Fin 1))).degree (.inr a) = 0 := by
  rw [← (G ⊕g (⊥ : SimpleGraph (Fin 1))).card_neighborFinset_eq_degree,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro (w | b) hw <;> simp at hw

private lemma lapMatrix_sum_bot_fin_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G ⊕g (⊥ : SimpleGraph (Fin 1))).Adj] :
    (G ⊕g (⊥ : SimpleGraph (Fin 1))).lapMatrix ℝ =
      Matrix.fromBlocks (G.lapMatrix ℝ) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext (u | a) (v | b)
  · by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
        sub_zero, Matrix.fromBlocks_apply₁₁, degree_sum_bot_fin_one_inl G u]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, huv]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  · obtain rfl : a = b := Subsingleton.elim a b
    have h0 := degree_sum_bot_fin_one_inr G a
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
      sub_zero, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    rw [h0, Nat.cast_zero]

/-- Adjoining an isolated vertex `⊥ : SimpleGraph (Fin 1)` inserts `0` into
`laplacianSpectrumMultiset`. -/
theorem laplacianSpectrumMultiset_sum_bot_fin_one (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G ⊕g (⊥ : SimpleGraph (Fin 1))).Adj] :
    laplacianSpectrumMultiset (G ⊕g (⊥ : SimpleGraph (Fin 1))) =
      0 ::ₘ laplacianSpectrumMultiset G := by
  classical
  rw [laplacianSpectrumMultiset_eq_roots_charpoly, laplacianSpectrumMultiset_eq_roots_charpoly,
    lapMatrix_sum_bot_fin_one]
  have hcharm : Matrix.charmatrix (Matrix.fromBlocks (G.lapMatrix ℝ) 0 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ)) = Matrix.fromBlocks (Matrix.charmatrix (G.lapMatrix ℝ)) 0 0
        (Matrix.diagonal fun _ : Fin 1 ↦ Polynomial.X) := by
    refine Matrix.ext fun u v ↦ ?_; rcases u with u | a <;> rcases v with v | b
    · by_cases huv : u = v
      · subst huv; simp [Matrix.charmatrix]
      · simp [Matrix.charmatrix, huv]
    · simp [Matrix.charmatrix]
    · simp [Matrix.charmatrix]
    · obtain rfl : a = b := Subsingleton.elim a b; simp [Matrix.charmatrix]
  have hchar : (Matrix.fromBlocks (G.lapMatrix ℝ) 0 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly = (G.lapMatrix ℝ).charpoly * Polynomial.X := by
    rw [Matrix.charpoly, hcharm, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal,
      Fintype.prod_unique]; simp [Matrix.charpoly]
  rw [hchar, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
    Polynomial.X_ne_zero), Polynomial.roots_X, add_comm, Multiset.singleton_add]

/-- Adjoining an isolated vertex `⊥ : SimpleGraph (Fin 1)` leaves `degreeDiagram` unchanged. -/
theorem degreeDiagram_sum_bot_fin_one (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G ⊕g (⊥ : SimpleGraph (Fin 1))).Adj] :
    degreeDiagram (G ⊕g (⊥ : SimpleGraph (Fin 1))) = degreeDiagram G := by
  classical
  have hcol : ∀ k : ℕ,
      (degreeDiagram (G ⊕g (⊥ : SimpleGraph (Fin 1)))).colLen k = (degreeDiagram G).colLen k :=
    fun k ↦ by
      rw [← conjDegSeq_eq_colLen_degreeDiagram, ← conjDegSeq_eq_colLen_degreeDiagram,
        conjDegSeq_def, conjDegSeq_def]; symm
      refine Finset.card_bij (fun (u : V) _ ↦ (Sum.inl u : V ⊕ Fin 1))
        (fun u hu ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rwa [degree_sum_bot_fin_one_inl G u])
        (fun _ _ _ _ h ↦ Sum.inl.inj h)
        (by
          rintro (u | a) hu
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            rw [degree_sum_bot_fin_one_inl G u] at hu
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            have := degree_sum_bot_fin_one_inr G a; omega)
  rw [← (degreeDiagram (G ⊕g (⊥ : SimpleGraph (Fin 1)))).transpose_transpose,
    ← (degreeDiagram G).transpose_transpose]
  congr 1; exact YoungDiagram.rowLen_injective (funext fun k ↦ by
    rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose, hcol k])

/-- Adjoining an isolated vertex `⊥ : SimpleGraph (Fin 1)` inserts `0` into
`conjDegSpectrumMultiset`. -/
theorem conjDegSpectrumMultiset_sum_bot_fin_one (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G ⊕g (⊥ : SimpleGraph (Fin 1))).Adj] :
    conjDegSpectrumMultiset (G ⊕g (⊥ : SimpleGraph (Fin 1))) =
      0 ::ₘ conjDegSpectrumMultiset G := by
  rw [conjDegSpectrumMultiset_def, conjDegSpectrumMultiset_def, degreeDiagram_sum_bot_fin_one]
  have := (rowLen_degreeDiagram_le_card_sub_one G 0).trans (Nat.sub_le _ 1)
  rw [show Fintype.card (V ⊕ Fin 1) - (degreeDiagram G).rowLen 0 =
      (Fintype.card V - (degreeDiagram G).rowLen 0) + 1 by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega,
    Multiset.replicate_succ, Multiset.cons_add]

/-- Adjoining `⊥ : SimpleGraph (Fin 1)` preserves `HasConjugateLaplacianSpectrum`. -/
theorem hasConjugateLaplacianSpectrum_sum_bot_fin_one (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G ⊕g (⊥ : SimpleGraph (Fin 1))).Adj]
    (hG : HasConjugateLaplacianSpectrum G) :
    HasConjugateLaplacianSpectrum (G ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  rw [hasConjugateLaplacianSpectrum_iff, laplacianSpectrumMultiset_sum_bot_fin_one,
    conjDegSpectrumMultiset_sum_bot_fin_one, (hasConjugateLaplacianSpectrum_iff G).mp hG]

private lemma degree_add_degree_compl_nat
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
  classical
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) :=
    Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      rw [SimpleGraph.mem_neighborFinset] at h1 h2; exact h2.2 h1
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w; simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact h.ne'
      · exact hne.symm
    · intro hne
      by_cases hadj : G.Adj v w
      · exact Or.inl hadj
      · exact Or.inr ⟨hne.symm, hadj⟩
  rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

private lemma degree_add_degree_compl_real
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    (G.degree v : ℝ) + (Gᶜ.degree v : ℝ) = (Fintype.card V : ℝ) - 1 := by
  have hcast : ((G.degree v + Gᶜ.degree v : ℕ) : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) :=
    congrArg Nat.cast (degree_add_degree_compl_nat G v)
  rwa [Nat.cast_add, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩), Nat.cast_one] at hcast

/-- On a nonempty finite vertex type, taking the graph complement `Gᶜ` keeps one `0` in
`laplacianSpectrumMultiset` and maps every other eigenvalue `λ` to `Fintype.card V - λ`. -/
theorem laplacianSpectrumMultiset_compl [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] : ∃ i₀ : V,
      laplacianSpectrumMultiset G =
        0 ::ₘ (Finset.univ.erase i₀).val.map (G.isHermitian_lapMatrix ℝ).eigenvalues ∧
      laplacianSpectrumMultiset Gᶜ = 0 ::ₘ (Finset.univ.erase i₀).val.map
          fun i ↦ (Fintype.card V : ℝ) - (G.isHermitian_lapMatrix ℝ).eigenvalues i := by
  open Polynomial in
  let nR : ℝ := Fintype.card V; let L := G.lapMatrix ℝ; let Lc := Gᶜ.lapMatrix ℝ
  let M : Matrix V V ℝ[X] := Matrix.diagonal (fun _ : V ↦ X - C nR) + L.map C
  have hcharm : Matrix.charmatrix Lc = M + Matrix.vecMulVec (1 : V → ℝ[X]) 1 := by
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.one_apply,
      mul_one, M, Matrix.diagonal_apply, Matrix.map_apply]
    by_cases huv : u = v
    · subst huv; have hdeg := degree_add_degree_compl_real G u
      simp only [↓reduceIte, Lc, L, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, sub_zero]
      rw [show (Gᶜ.degree u : ℝ) = nR - 1 - (G.degree u : ℝ) by linarith]
      simp only [map_sub, map_one]; ring
    · simp only [huv, ↓reduceIte, zero_sub, zero_add, Lc, L, SimpleGraph.lapMatrix,
        Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv,
        SimpleGraph.adjMatrix_apply]
      by_cases hadj : G.Adj u v <;> simp [huv, hadj]
  have hM1 : M *ᵥ (1 : V → ℝ[X]) = (X - C nR) • (1 : V → ℝ[X]) := by
    ext u; have hL1 : (L.map C *ᵥ (1 : V → ℝ[X])) u = 0 := by
      rw [Matrix.mulVec, dotProduct]; simp_rw [Matrix.map_apply, Pi.one_apply, mul_one, ← map_sum]
      rw [show ∑ v : V, L u v = 0 by
        simpa [L, Matrix.mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) u,
        map_zero]
    simp [M, Matrix.add_mulVec, hL1]
  have hadj_dot : C nR * M.det = (X - C nR) * ((1 : V → ℝ[X]) ⬝ᵥ (M.adjugate *ᵥ 1)) := by
    have hadj_mul : M.adjugate *ᵥ (M *ᵥ (1 : V → ℝ[X])) = M.det • (1 : V → ℝ[X]) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hM1, Matrix.mulVec_smul] at hadj_mul
    have hdot := congrArg (dotProduct (1 : V → ℝ[X])) hadj_mul
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show (1 : V → ℝ[X]) ⬝ᵥ (1 : V → ℝ[X]) = C nR by simp [dotProduct, nR]] at hdot
    exact (mul_comm _ _).trans hdot.symm
  have hchar_mul : (X - C nR) * Lc.charpoly = X * M.det := by
    rw [Matrix.charpoly, hcharm, Matrix.det_add_vecMulVec_adjugate]; linear_combination -hadj_dot
  let hL := G.isHermitian_lapMatrix ℝ; let U : Matrix V V ℝ := hL.eigenvectorUnitary
  let lam := hL.eigenvalues; let D : Matrix V V ℝ[X] := Matrix.diagonal fun i ↦ X - C (nR - lam i)
  have hD_eq : D = Matrix.diagonal (fun _ : V ↦ X - C nR) + (Matrix.diagonal lam).map C := by
    ext i j; by_cases hij : i = j <;> simp [D, hij]; ring
  have hmap_one : (1 : Matrix V V ℝ).map C = (1 : Matrix V V ℝ[X]) := by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hUstarU : (star U).map C * U.map C = 1 := by
    rw [← Matrix.map_mul, Unitary.coe_star_mul_self, hmap_one]
  have hUUstar : U.map C * (star U).map C = 1 := by
    have h1 : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
    rw [← Matrix.map_mul, h1, hmap_one]
  have hscal : U.map C * Matrix.diagonal (fun _ : V ↦ X - C nR) * (star U).map C =
      Matrix.diagonal (fun _ : V ↦ X - C nR) := by
    refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, mul_assoc, mul_comm (X - C nR), ← mul_assoc, ← Finset.sum_mul]
    have h := congrFun (congrFun hUUstar i) j; rw [Matrix.mul_apply] at h
    simp only [Matrix.map_apply, Matrix.star_apply, star_trivial] at h ⊢; by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq] at h; simp [h]
    · simp only [Matrix.one_apply_ne hij] at h; simp [hij, h]
  have hM_det : M.det = ∏ i : V, (X - C (nR - lam i)) := by
    rw [show M = U.map C * D * (star U).map C by
      rw [hD_eq, Matrix.mul_add, Matrix.add_mul, hscal, ← Matrix.map_mul, ← Matrix.map_mul,
        show U * Matrix.diagonal lam * star U = L by
          simpa [U, lam, Unitary.conjStarAlgAut_apply] using hL.spectral_theorem.symm],
      Matrix.mul_assoc, Matrix.det_mul_comm, Matrix.mul_assoc D ((star U).map C) (U.map C),
      hUstarU, Matrix.mul_one, Matrix.det_diagonal]
  obtain ⟨i₀, hi₀⟩ : (0 : ℝ) ∈ Set.range lam := by
    rw [← hL.spectrum_real_eq_range_eigenvalues]; exact G.zero_mem_spectrum_lapMatrix ℝ
  rw [hM_det, ← Finset.mul_prod_erase Finset.univ (fun i ↦ X - C (nR - lam i))
    (Finset.mem_univ i₀), hi₀, sub_zero] at hchar_mul
  have hchar_Lc : Lc.charpoly = X * ∏ i ∈ Finset.univ.erase i₀, (X - C (nR - lam i)) :=
    mul_left_cancel₀ (X_sub_C_ne_zero nR) (by linear_combination hchar_mul)
  refine ⟨i₀, ?_, ?_⟩
  · rw [laplacianSpectrumMultiset_eq]
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i₀),
      Finset.insert_val_of_notMem (Finset.notMem_erase i₀ _), Multiset.map_cons]
    have : (G.isHermitian_lapMatrix ℝ).eigenvalues i₀ = 0 := hi₀; rw [this]
  · rw [laplacianSpectrumMultiset_eq_roots_charpoly]; change Lc.charpoly.roots = _
    rw [hchar_Lc, roots_mul (mul_ne_zero X_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _)), roots_X,
      roots_prod (fun i ↦ X - C (nR - lam i)) (Finset.univ.erase i₀)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _)]
    simp only [roots_X_sub_C, Multiset.bind_singleton, nR, lam]; rfl

/-- On a nonempty finite vertex type (`1 ≤ Fintype.card V`), `conjDegSpectrumMultiset G` equals
`0 ::ₘ (Finset.range (Fintype.card V - 1)).val.map (fun j ↦ ((degreeDiagram G).colLen j : ℝ))`.
-/
theorem conjDegSpectrumMultiset_eq_cons_range_colLen [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : conjDegSpectrumMultiset G =
      0 ::ₘ (Finset.range (Fintype.card V - 1)).val.map
        (fun j ↦ ((degreeDiagram G).colLen j : ℝ)) := by
  let μ := degreeDiagram G; let N := Fintype.card V; have hN_pos : 1 ≤ N := Fintype.card_pos
  have hΔ_le : μ.rowLen 0 ≤ N - 1 := rowLen_degreeDiagram_le_card_sub_one G 0
  have htr : ((μ.transpose.rowLens : Multiset ℕ).map Nat.cast : Multiset ℝ) =
      (Finset.range (μ.rowLen 0)).val.map (fun j ↦ (μ.colLen j : ℝ)) := by
    rw [YoungDiagram.coe_rowLens μ.transpose, Multiset.map_map, YoungDiagram.colLen_transpose]
    exact Multiset.map_congr rfl fun j _ ↦ by simp [YoungDiagram.rowLen_transpose]
  have hdisj : Disjoint (Finset.range (μ.rowLen 0)) (Finset.Ico (μ.rowLen 0) (N - 1)) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 (μ.rowLen 0) (N - 1)
  have hval : (Finset.range (N - 1)).val =
      (Finset.range (μ.rowLen 0)).val + (Finset.Ico (μ.rowLen 0) (N - 1)).val := by
    rw [← Finset.disjUnion_val _ _ hdisj, Finset.disjUnion_eq_union,
      Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hΔ_le]
  have hconst : ∀ j ∈ (Finset.Ico (μ.rowLen 0) (N - 1)).val, (μ.colLen j : ℝ) = 0 := fun j hj ↦ by
    rw [Finset.mem_val, Finset.mem_Ico] at hj; have hcol0 : μ.colLen j = 0 := by
      by_contra hne
      have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)); omega
    simp [hcol0]
  have hIco : ((Finset.Ico (μ.rowLen 0) (N - 1)).val.map (fun j ↦ (μ.colLen j : ℝ))) =
      Multiset.replicate ((N - 1) - μ.rowLen 0) (0 : ℝ) := by
    rw [Multiset.map_congr rfl hconst, Multiset.map_const', Finset.card_val, Nat.card_Ico]
  rw [conjDegSpectrumMultiset_def]; change Multiset.replicate (N - μ.rowLen 0) (0 : ℝ) +
    ((μ.transpose.rowLens : Multiset ℕ).map Nat.cast) =
    0 ::ₘ (Finset.range (N - 1)).val.map (fun j ↦ (μ.colLen j : ℝ))
  rw [htr, hval, Multiset.map_add, hIco,
    show N - μ.rowLen 0 = ((N - 1) - μ.rowLen 0) + 1 by omega,
    Multiset.replicate_succ, Multiset.cons_add]
  exact congrArg (0 ::ₘ ·) (add_comm _ _)

/-- Complementation `Gᶜ` preserves `HasConjugateLaplacianSpectrum`. -/
theorem hasConjugateLaplacianSpectrum_compl
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (hG : HasConjugateLaplacianSpectrum G) : HasConjugateLaplacianSpectrum Gᶜ := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨i₀, hspecG, hspecGc⟩ := laplacianSpectrumMultiset_compl G
    have hEq := (hasConjugateLaplacianSpectrum_iff G).mp hG
    rw [hspecG, conjDegSpectrumMultiset_eq_cons_range_colLen G] at hEq
    have htail := Multiset.cons_inj_right _ |>.mp hEq; let N := Fintype.card V
    have hmap_sub := congrArg (Multiset.map fun x : ℝ ↦ (N : ℝ) - x) htail
    rw [Multiset.map_map, Multiset.map_map] at hmap_sub
    have hcol_compl : (Finset.range (N - 1)).val.map
        (fun k ↦ ((degreeDiagram Gᶜ).colLen k : ℝ)) =
        (Finset.range (N - 1)).val.map (fun j ↦ (N : ℝ) - ((degreeDiagram G).colLen j : ℝ)) := by
      have hrange_fin : (Finset.range (N - 1)).val =
          (Finset.univ : Finset (Fin (N - 1))).val.map Fin.val := by
        rw [show Finset.range (N - 1) =
            (Finset.univ : Finset (Fin (N - 1))).map ⟨Fin.val, Fin.val_injective⟩ by
          ext x; simp only [Finset.mem_range, Finset.mem_map, Finset.mem_univ,
            Function.Embedding.coeFn_mk, true_and]
          exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩, Finset.map_val]; rfl
      rw [hrange_fin, Multiset.map_map, Multiset.map_map]
      have hrev : (Finset.univ : Finset (Fin (N - 1))).val =
          (Finset.univ : Finset (Fin (N - 1))).val.map
            (Fin.revPerm : Fin (N - 1) ≃ Fin (N - 1)).toEmbedding := by
        rw [← Finset.map_val, Finset.map_univ_equiv]
      conv_lhs => rw [hrev, Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ ↦ ?_
      change ((degreeDiagram Gᶜ).colLen (Fin.rev j).val : ℝ) =
        (N : ℝ) - ((degreeDiagram G).colLen j.val : ℝ)
      rw [Fin.val_rev, ← conjDegSeq_eq_colLen_degreeDiagram, ← conjDegSeq_eq_colLen_degreeDiagram,
        conjDegSeq_def, conjDegSeq_def]
      have hj_le : j.val + 1 ≤ N - 1 := j.isLt
      have hfilt : (Finset.univ.filter fun v : V ↦ (N - 1 - (j.val + 1)) + 1 ≤ Gᶜ.degree v) =
          Finset.univ \ (Finset.univ.filter fun v : V ↦ j.val + 1 ≤ G.degree v) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_le]
        have := degree_add_degree_compl_nat G v; omega
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Nat.cast_sub ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)]
    rw [hasConjugateLaplacianSpectrum_iff, hspecGc, conjDegSpectrumMultiset_eq_cons_range_colLen Gᶜ]
    change 0 ::ₘ (Finset.univ.erase i₀).val.map
        (fun i ↦ (N : ℝ) - (G.isHermitian_lapMatrix ℝ).eigenvalues i) =
      0 ::ₘ (Finset.range (N - 1)).val.map (fun k ↦ ((degreeDiagram Gᶜ).colLen k : ℝ))
    rw [hcol_compl]; exact congrArg (0 ::ₘ ·) hmap_sub
  · have hemp : IsEmpty V := not_nonempty_iff.mp hV
    rw [hasConjugateLaplacianSpectrum_iff, laplacianSpectrumMultiset_def,
      conjDegSpectrumMultiset_eq_zero_of_card_zero Gᶜ Fintype.card_eq_zero]; simp

omit [Fintype V] in
private lemma join_top_fin_one_eq_compl_compl_sum_bot (G : SimpleGraph V) :
    G.join (⊤ : SimpleGraph (Fin 1)) = (Gᶜ ⊕g (⊥ : SimpleGraph (Fin 1)))ᶜ := by
  ext (u | a) (v | b) <;> simp

/-- Joining a complete vertex `⊤ : SimpleGraph (Fin 1)` preserves
`HasConjugateLaplacianSpectrum`. -/
theorem hasConjugateLaplacianSpectrum_join_top_fin_one (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G.join (⊤ : SimpleGraph (Fin 1))).Adj]
    (hG : HasConjugateLaplacianSpectrum G) :
    HasConjugateLaplacianSpectrum (G.join (⊤ : SimpleGraph (Fin 1))) := by
  classical
  have hsc := hasConjugateLaplacianSpectrum_compl (Gᶜ ⊕g (⊥ : SimpleGraph (Fin 1)))
    (hasConjugateLaplacianSpectrum_sum_bot_fin_one Gᶜ (hasConjugateLaplacianSpectrum_compl G hG))
  exact (iso_hasConjugateLaplacianSpectrum_iff
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {u v} ↦ by rw [join_top_fin_one_eq_compl_compl_sum_bot]; rfl }).mpr hsc

private def snocEquivSumFinOne (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Fin 1 where
  toFun := Fin.lastCases (.inr 0) (fun j ↦ .inl j)
  invFun := Sum.elim (fun j ↦ j.castSucc) (fun _ ↦ Fin.last n)
  left_inv := Fin.lastCases (by simp) (fun j ↦ by simp)
  right_inv := by
    rintro (j | a)
    · simp
    · obtain rfl : a = 0 := Subsingleton.elim a 0; simp

private lemma snoc_thresholdSeqGraph_map_rel {n : ℕ} (b' : Fin n → Bool) (last : Bool)
    (u v : Fin (n + 1)) : (SimpleGraph.thresholdSeqGraph (Fin.snoc b' last)).Adj u v ↔
      (if last then (SimpleGraph.thresholdSeqGraph b').join (⊤ : SimpleGraph (Fin 1))
        else SimpleGraph.thresholdSeqGraph b' ⊕g (⊥ : SimpleGraph (Fin 1))).Adj
        (snocEquivSumFinOne n u) (snocEquivSumFinOne n v) := by
  have hmax : ∀ i j : Fin n, max i.castSucc j.castSucc = (max i j).castSucc := fun i j ↦ by
    rcases le_total i j with h | h
    · rw [max_eq_right h, max_eq_right (Fin.castSucc_le_castSucc_iff.mpr h)]
    · rw [max_eq_left h, max_eq_left (Fin.castSucc_le_castSucc_iff.mpr h)]
  cases last <;> refine Fin.lastCases ?_ (fun i ↦ ?_) u <;>
    refine Fin.lastCases ?_ (fun j ↦ ?_) v
  · simp [snocEquivSumFinOne]
  · simp [snocEquivSumFinOne, max_eq_left (Fin.le_last _)]
  · simp [snocEquivSumFinOne, max_eq_right (Fin.le_last _)]
  · simp [snocEquivSumFinOne, hmax, (Fin.castSucc_injective n).ne_iff]
  · simp [snocEquivSumFinOne]
  · simp [snocEquivSumFinOne, max_eq_left (Fin.le_last _), (Fin.castSucc_lt_last j).ne']
  · simp [snocEquivSumFinOne, max_eq_right (Fin.le_last _), (Fin.castSucc_lt_last i).ne]
  · simp [snocEquivSumFinOne, hmax, (Fin.castSucc_injective n).ne_iff]

/-- Every creation-sequence graph `SimpleGraph.thresholdSeqGraph b` satisfies
`HasConjugateLaplacianSpectrum`. -/
theorem hasConjugateLaplacianSpectrum_thresholdSeqGraph : ∀ (n : ℕ) (b : Fin n → Bool),
      HasConjugateLaplacianSpectrum (SimpleGraph.thresholdSeqGraph b)
  | 0, b => by
    rw [hasConjugateLaplacianSpectrum_iff, laplacianSpectrumMultiset_def,
      conjDegSpectrumMultiset_eq_zero_of_card_zero _ (Fintype.card_fin 0)]; simp
  | n + 1, b => by
    classical
    let b' : Fin n → Bool := b ∘ Fin.castSucc; have hb_eq : b = Fin.snoc b' (b (Fin.last n)) := by
      ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [b']) i
    have ih := hasConjugateLaplacianSpectrum_thresholdSeqGraph n b'; rw [hb_eq]
    cases hlast : b (Fin.last n)
    · exact (iso_hasConjugateLaplacianSpectrum_iff
        { toEquiv := snocEquivSumFinOne n
          map_rel_iff' := fun {u v} ↦ by simpa [hlast] using
            (snoc_thresholdSeqGraph_map_rel b' false u v).symm }).mpr
        (hasConjugateLaplacianSpectrum_sum_bot_fin_one _ ih)
    · exact (iso_hasConjugateLaplacianSpectrum_iff
        { toEquiv := snocEquivSumFinOne n
          map_rel_iff' := fun {u v} ↦ by simpa [hlast] using
            (snoc_thresholdSeqGraph_map_rel b' true u v).symm }).mpr
        (hasConjugateLaplacianSpectrum_join_top_fin_one _ ih)

/-- Every finite threshold graph satisfies characterization (iv)
(`HasConjugateLaplacianSpectrum G`). -/
theorem hasConjugateLaplacianSpectrum_of_isThresholdGraph
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsThresholdGraph) :
    HasConjugateLaplacianSpectrum G := by
  obtain ⟨b, _, ⟨e⟩⟩ := hG.exists_iso_thresholdSeqGraph
  exact (iso_hasConjugateLaplacianSpectrum_iff e).mpr
    (hasConjugateLaplacianSpectrum_thresholdSeqGraph (Fintype.card V) b)

/-- Characterization (iii) (`{P₄, C₄, 2K₂}`-freeness) implies characterization (iv)
(`HasConjugateLaplacianSpectrum G`). -/
theorem hasConjugateLaplacianSpectrum_of_forbidden (G : SimpleGraph V) [DecidableRel G.Adj]
    (hforb : IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.twoK2Graph ↪g G)) :
    HasConjugateLaplacianSpectrum G :=
  hasConjugateLaplacianSpectrum_of_isThresholdGraph G
    (SimpleGraph.isThresholdGraph_iff_forbidden.mpr hforb)

/-- In a connected finite threshold graph `G` on at least `2` vertices, the maximum degree
`(degreeDiagram G).rowLen 0` equals `Fintype.card V - 1`. -/
theorem rowLen_zero_degreeDiagram_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsThresholdGraph) (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (degreeDiagram G).rowLen 0 = Fintype.card V - 1 := by
  classical
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨hP4, hC4, h2K2⟩ := SimpleGraph.isThresholdGraph_iff_forbidden.mp hG
  rcases SimpleGraph.exists_isolated_or_universal_of_free hP4 hC4 h2K2 with
    ⟨v₀, hiso⟩ | ⟨v₀, huniv⟩
  · exfalso; obtain ⟨w, hw⟩ := exists_ne v₀; obtain ⟨p⟩ := hconn v₀ w
    cases p with | nil => exact hw rfl | cons hadj _ => exact hiso _ hadj
  · have hdeg : G.degree v₀ = Fintype.card V - 1 := by
      have hsub : G.neighborFinset v₀ = Finset.univ.erase v₀ := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.ne', fun h ↦ huniv u h⟩
      rw [← G.card_neighborFinset_eq_degree, hsub, Finset.card_erase_of_mem (Finset.mem_univ v₀),
        Finset.card_univ]
    have hle := rowLen_degreeDiagram_le_card_sub_one G 0
    have hge : Fintype.card V - 1 ≤ (degreeDiagram G).rowLen 0 := by
      let idx := (degOrderEquiv G).symm v₀
      have h0le : (⟨0, by omega⟩ : Fin (Fintype.card V)) ≤ idx := Fin.zero_le idx
      have := antitone_degSeq G h0le
      have : (degreeDiagram G).rowLen 0 = degSeq G ⟨0, by omega⟩ := by
        simpa using rowLen_degreeDiagram G ⟨0, by omega⟩
      have : degSeq G idx = G.degree v₀ := by rw [degSeq_apply, Equiv.apply_symm_apply]
      omega
    exact le_antisymm hle hge

/-- In a connected finite threshold graph `G` on at least `2` vertices, the multiplicity
`Fintype.card V - (degreeDiagram G).rowLen 0` of `0` in `conjDegSpectrumMultiset G` is `1`. -/
theorem card_sub_rowLen_zero_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsThresholdGraph) (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Fintype.card V - (degreeDiagram G).rowLen 0 = 1 := by
  rw [rowLen_zero_degreeDiagram_of_connected G hG hconn hn]; omega

/-- Connected specialization of `conjDegSpectrumMultiset`: when `G` is a connected finite
threshold graph on at least `2` vertices, `0` appears with multiplicity `1` alongside the
`Fintype.card V - 1` positive conjugate degrees `(degreeDiagram G).transpose.rowLens`. -/
theorem conjDegSpectrumMultiset_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsThresholdGraph) (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    conjDegSpectrumMultiset G =
      0 ::ₘ ((degreeDiagram G).transpose.rowLens : Multiset ℕ).map Nat.cast := by
  rw [conjDegSpectrumMultiset_def, card_sub_rowLen_zero_of_connected G hG hconn hn,
    Multiset.replicate_one, Multiset.singleton_add]

end LaplacianAndConjugateSpectrum

end Papers.arxiv_2605_03645
