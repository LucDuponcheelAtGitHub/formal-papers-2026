module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Gupta, "Height functions on the $m
   \times n$ Miura-ori flip graph: degree sequence and diameter", arXiv:2606.22614,
   https://arxiv.org/abs/2606.22614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22614.ConePairRidge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General $k$-Maxima Cone-Pair Counts, Grid Symmetries, and Ridge Helpers

Shared cone-pair enumeration and grid-symmetry infrastructure used by both the degree-$4$
(Theorem 3.9) and degree-$5$ (Theorem 3.12) counts:

- Klein-four (`gridRowRevEquiv`, `gridColRevEquiv`) and transpose (`gridSwapEquiv`) symmetries
  of the rectangular grid and invariance of `admissibleConePairKCount`.
- General cone-pair bijection `card_twoMinKMax_eq_sum` counting `RectGridHeightFn` $m$ $n$ with
  $2$ strict local minima and $k$ strict local maxima as $\sum_{p_1 < p_2} N_k(p_1, p_2)$.
- Open-edge boundary decompositions, top-bottom ridge characterization, and the $M_{3,3}$
  degree-$4$ witness of Figure 1.

## Main declarations

- `Papers.«arxiv-2606.22614».gridRowRevEquiv`, `Papers.«arxiv-2606.22614».gridColRevEquiv`,
  `Papers.«arxiv-2606.22614».gridSwapEquiv`.
- `Papers.«arxiv-2606.22614».admissibleConePairKCount`,
  `Papers.«arxiv-2606.22614».admissibleConePairKCount_comm`,
  `Papers.«arxiv-2606.22614».admissibleConePairKCount_iso`.
- `Papers.«arxiv-2606.22614».twoMinKMaxSet`,
  `Papers.«arxiv-2606.22614».card_twoMinKMax_eq_sum`.
- `Papers.«arxiv-2606.22614».strictLocalMinSet_figConePair`,
  `Papers.«arxiv-2606.22614».strictLocalMaxSet_figConePair`,
  `Papers.«arxiv-2606.22614».isAdmissibleConePair_figConePair`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 3):
  - Figure 1: `strictLocalMinSet_figConePair`, `strictLocalMaxSet_figConePair`,
    `isAdmissibleConePair_figConePair`.
  - Proposition 3.7 ($k$-maxima generalization for Theorem 3.9 and
    Theorem 3.12): `admissibleConePairKCount`, `card_twoMinKMax_eq_sum`.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid

private local instance instDecidableEvenInt : DecidablePred (Even : ℤ → Prop) :=
  fun k ↦ decidable_of_iff (2 ∣ k) even_iff_two_dvd.symm

section GridSymmetriesAndKCount

/-- Row-reversal equivalence $(i, j) \mapsto (i.\mathrm{rev}, j)$. -/
def gridRowRevEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin m × Fin n :=
  ⟨fun v ↦ (v.1.rev, v.2), fun v ↦ (v.1.rev, v.2), fun _ ↦ by simp, fun _ ↦ by simp⟩

lemma gridRowRevEquiv_def (m n : ℕ) :
    (gridRowRevEquiv m n : Fin m × Fin n → Fin m × Fin n) = fun v ↦ (v.1.rev, v.2) := by rfl

@[simp] lemma gridRowRevEquiv_apply {m n : ℕ} (v : Fin m × Fin n) :
    gridRowRevEquiv m n v = (v.1.rev, v.2) := by rfl

@[simp] lemma gridRowRevEquiv_symm (m n : ℕ) :
    (gridRowRevEquiv m n).symm = gridRowRevEquiv m n := by rfl

/-- Column-reversal equivalence $(i, j) \mapsto (i, j.\mathrm{rev})$. -/
def gridColRevEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin m × Fin n :=
  ⟨fun v ↦ (v.1, v.2.rev), fun v ↦ (v.1, v.2.rev), fun _ ↦ by simp, fun _ ↦ by simp⟩

lemma gridColRevEquiv_def (m n : ℕ) :
    (gridColRevEquiv m n : Fin m × Fin n → Fin m × Fin n) = fun v ↦ (v.1, v.2.rev) := by rfl

@[simp] lemma gridColRevEquiv_apply {m n : ℕ} (v : Fin m × Fin n) :
    gridColRevEquiv m n v = (v.1, v.2.rev) := by rfl

@[simp] lemma gridColRevEquiv_symm (m n : ℕ) :
    (gridColRevEquiv m n).symm = gridColRevEquiv m n := by rfl

/-- Transpose equivalence $(i, j) \mapsto (j, i)$. -/
def gridSwapEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin n × Fin m := Equiv.prodComm (Fin m) (Fin n)

lemma gridSwapEquiv_def (m n : ℕ) :
    gridSwapEquiv m n = Equiv.prodComm (Fin m) (Fin n) := by rfl

@[simp] lemma gridSwapEquiv_apply {m n : ℕ} (v : Fin m × Fin n) :
    gridSwapEquiv m n v = v.swap := by rfl

@[simp] lemma gridSwapEquiv_symm (m n : ℕ) :
    (gridSwapEquiv m n).symm = gridSwapEquiv n m := by rfl

lemma rectGridDist_gridRowRevEquiv {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist (gridRowRevEquiv m n u) (gridRowRevEquiv m n v) = rectGridDist u v := by
  simp only [gridRowRevEquiv_apply, rectGridDist_def, Fin.val_rev]
  have := u.1.isLt; have := v.1.isLt; omega

lemma rectGridDist_gridColRevEquiv {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist (gridColRevEquiv m n u) (gridColRevEquiv m n v) = rectGridDist u v := by
  simp only [gridColRevEquiv_apply, rectGridDist_def, Fin.val_rev]
  have := u.2.isLt; have := v.2.isLt; omega

lemma rectGridDist_gridSwapEquiv {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist (gridSwapEquiv m n u) (gridSwapEquiv m n v) = rectGridDist u v := by
  simpa only [gridSwapEquiv_apply] using rectGridDist_swap u v

lemma isCornerCell_gridRowRevEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsCornerCell (gridRowRevEquiv m n v) ↔ IsCornerCell v := by
  simp only [gridRowRevEquiv_apply, isCornerCell_iff, Fin.val_rev]; have := v.1.isLt; omega

lemma isCornerCell_gridColRevEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsCornerCell (gridColRevEquiv m n v) ↔ IsCornerCell v := by
  simp only [gridColRevEquiv_apply, isCornerCell_iff, Fin.val_rev]; have := v.2.isLt; omega

lemma isCornerCell_gridSwapEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsCornerCell (gridSwapEquiv m n v) ↔ IsCornerCell v := by
  simp only [gridSwapEquiv_apply, isCornerCell_iff, Prod.fst_swap, Prod.snd_swap]; tauto

lemma isBoundaryCell_gridRowRevEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsBoundaryCell (gridRowRevEquiv m n v) ↔ IsBoundaryCell v := by
  simp only [gridRowRevEquiv_apply, isBoundaryCell_iff, Fin.val_rev]; have := v.1.isLt; omega

lemma isBoundaryCell_gridColRevEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsBoundaryCell (gridColRevEquiv m n v) ↔ IsBoundaryCell v := by
  simp only [gridColRevEquiv_apply, isBoundaryCell_iff, Fin.val_rev]; have := v.2.isLt; omega

lemma isBoundaryCell_gridSwapEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsBoundaryCell (gridSwapEquiv m n v) ↔ IsBoundaryCell v := by
  simp only [gridSwapEquiv_apply, isBoundaryCell_iff, Prod.fst_swap, Prod.snd_swap]; tauto

lemma isNonCornerEdgeCell_gridRowRevEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsNonCornerEdgeCell (gridRowRevEquiv m n v) ↔ IsNonCornerEdgeCell v := by
  simp only [isNonCornerEdgeCell_iff, isBoundaryCell_gridRowRevEquiv, isCornerCell_gridRowRevEquiv]

lemma isNonCornerEdgeCell_gridColRevEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsNonCornerEdgeCell (gridColRevEquiv m n v) ↔ IsNonCornerEdgeCell v := by
  simp only [isNonCornerEdgeCell_iff, isBoundaryCell_gridColRevEquiv, isCornerCell_gridColRevEquiv]

lemma isNonCornerEdgeCell_gridSwapEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsNonCornerEdgeCell (gridSwapEquiv m n v) ↔ IsNonCornerEdgeCell v := by
  simp only [isNonCornerEdgeCell_iff, isBoundaryCell_gridSwapEquiv, isCornerCell_gridSwapEquiv]

lemma isInteriorCell_gridRowRevEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsInteriorCell (gridRowRevEquiv m n v) ↔ IsInteriorCell v := by
  simp only [isInteriorCell_iff_not_isBoundaryCell, isBoundaryCell_gridRowRevEquiv]

lemma isInteriorCell_gridColRevEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsInteriorCell (gridColRevEquiv m n v) ↔ IsInteriorCell v := by
  simp only [isInteriorCell_iff_not_isBoundaryCell, isBoundaryCell_gridColRevEquiv]

lemma isInteriorCell_gridSwapEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsInteriorCell (gridSwapEquiv m n v) ↔ IsInteriorCell v := by
  simp only [isInteriorCell_iff_not_isBoundaryCell, isBoundaryCell_gridSwapEquiv]

/-- Distance-preserving bijections preserve strict local maxima of `conePairRaw`. -/
lemma isStrictLocalMax_conePairRaw_iso {m n m' n' : ℕ} (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hdist : ∀ u v, rectGridDist (σ u) (σ v) = rectGridDist u v)
    (p₁ p₂ : Fin m × Fin n) (δ : ℤ) (v : Fin m × Fin n) :
    IsStrictLocalMax (conePairRaw (σ p₁) (σ p₂) δ) (σ v) ↔
      IsStrictLocalMax (conePairRaw p₁ p₂ δ) v := by
  rw [isStrictLocalMax_iff, isStrictLocalMax_iff]; refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · simpa only [conePairRaw_apply, hdist] using
      h (σ u) (by rw [rectGridGraph_adj, hdist]; exact rectGridGraph_adj.mp hu)
  · simpa only [conePairRaw_apply, ← hdist p₁ (σ.symm u), ← hdist p₂ (σ.symm u),
      σ.apply_symm_apply, hdist p₁ v, hdist p₂ v] using h (σ.symm u) (by
        rw [rectGridGraph_adj, ← hdist v (σ.symm u), σ.apply_symm_apply]
        exact rectGridGraph_adj.mp hu)

/-- Image of `strictLocalMaxSet` (`conePairRaw`) under a distance-preserving bijection. -/
lemma strictLocalMaxSet_conePairRaw_iso {m n m' n' : ℕ} (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hdist : ∀ u v, rectGridDist (σ u) (σ v) = rectGridDist u v)
    (p₁ p₂ : Fin m × Fin n) (δ : ℤ) :
    strictLocalMaxSet (conePairRaw (σ p₁) (σ p₂) δ) =
      (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).map σ.toEmbedding := by
  ext w; simp only [mem_strictLocalMaxSet_iff, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun hw ↦ ⟨σ.symm w, (isStrictLocalMax_conePairRaw_iso σ hdist p₁ p₂ δ (σ.symm w)).mp
    (by simpa [σ.apply_symm_apply] using hw), σ.apply_symm_apply w⟩,
    fun ⟨v, hv, e⟩ ↦ e ▸ (isStrictLocalMax_conePairRaw_iso σ hdist p₁ p₂ δ v).mpr hv⟩

lemma card_strictLocalMaxSet_conePairRaw_iso {m n m' n' : ℕ} (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hdist : ∀ u v, rectGridDist (σ u) (σ v) = rectGridDist u v)
    (p₁ p₂ : Fin m × Fin n) (δ : ℤ) :
    (strictLocalMaxSet (conePairRaw (σ p₁) (σ p₂) δ)).card =
      (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card := by
  rw [strictLocalMaxSet_conePairRaw_iso σ hdist, Finset.card_map]

/-- Number $N_k(p_1, p_2)$ of admissible offsets $\delta$ producing $k$ strict local maxima. -/
def admissibleConePairKCount {m n : ℕ} (k : ℕ) (p₁ p₂ : Fin m × Fin n) : ℕ :=
  ((Finset.Ioo (-(rectGridDist p₁ p₂ : ℤ)) (rectGridDist p₁ p₂ : ℤ)).filter
    fun δ ↦ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
      (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card = k).card

lemma admissibleConePairKCount_def {m n : ℕ} (k : ℕ) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKCount k p₁ p₂ =
      ((Finset.Ioo (-(rectGridDist p₁ p₂ : ℤ)) (rectGridDist p₁ p₂ : ℤ)).filter
        fun δ ↦ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
          (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card = k).card := by rfl

@[simp] lemma admissibleConePairKCount_two_eq {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKCount 2 p₁ p₂ = admissibleConePairCount p₁ p₂ := by
  rw [admissibleConePairKCount_def, admissibleConePairCount_def]

@[simp] lemma admissibleConePairKCount_self {m n : ℕ} (k : ℕ) (p : Fin m × Fin n) :
    admissibleConePairKCount k p p = 0 := by
  rw [admissibleConePairKCount_def, rectGridDist_self]; simp

lemma strictLocalMaxSet_conePairRaw_swap {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) :
    strictLocalMaxSet (conePairRaw p₂ p₁ (-δ)) = strictLocalMaxSet (conePairRaw p₁ p₂ δ) := by
  rw [show conePairRaw p₂ p₁ (-δ) = fun v ↦ conePairRaw p₁ p₂ δ v - δ from by
    ext v; simp only [conePairRaw_apply]; omega, strictLocalMaxSet_sub_const]

lemma card_Ioo_even_filter_comm (D : ℕ) (P₁ P₂ : ℤ → Prop)
    [DecidablePred P₁] [DecidablePred P₂] (hP : ∀ δ, P₁ δ ↔ P₂ (-δ)) :
    ((Finset.Ioo (-(D : ℤ)) (D : ℤ)).filter fun δ ↦ Even (δ - (D : ℤ)) ∧ P₁ δ).card =
      ((Finset.Ioo (-(D : ℤ)) (D : ℤ)).filter fun δ ↦ Even (δ - (D : ℤ)) ∧ P₂ δ).card := by
  refine Finset.card_bij (fun δ _ ↦ -δ) (fun δ h ↦ ?_) (fun _ _ _ _ h ↦ by omega) (fun δ h ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at h ⊢; obtain ⟨r, _⟩ := h.2.1
    exact ⟨⟨by omega, by omega⟩, ⟨-r - D, by omega⟩, (hP δ).mp h.2.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at h; obtain ⟨r, _⟩ := h.2.1
    exact ⟨-δ, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩,
      ⟨-r - D, by omega⟩, (hP (-δ)).mpr (by simpa using h.2.2)⟩, neg_neg δ⟩

/-- Symmetry $N_k(p_1, p_2) = N_k(p_2, p_1)$. -/
lemma admissibleConePairKCount_comm {m n : ℕ} (k : ℕ) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKCount k p₁ p₂ = admissibleConePairKCount k p₂ p₁ := by
  rw [admissibleConePairKCount_def, admissibleConePairKCount_def, rectGridDist_comm p₂ p₁]
  exact card_Ioo_even_filter_comm _ _ _ fun δ ↦ by rw [strictLocalMaxSet_conePairRaw_swap]

/-- Invariance of `admissibleConePairKCount` under any distance-preserving grid bijection. -/
theorem admissibleConePairKCount_iso {m n m' n' : ℕ} (k : ℕ) (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hdist : ∀ u v, rectGridDist (σ u) (σ v) = rectGridDist u v) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKCount k (σ p₁) (σ p₂) = admissibleConePairKCount k p₁ p₂ := by
  rw [admissibleConePairKCount_def, admissibleConePairKCount_def, hdist p₁ p₂]
  congr 1; ext δ; simp only [Finset.mem_filter, card_strictLocalMaxSet_conePairRaw_iso σ hdist]

lemma admissibleConePairKCount_gridRowRevEquiv {m n : ℕ} (k : ℕ) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKCount k (gridRowRevEquiv m n p₁) (gridRowRevEquiv m n p₂) =
      admissibleConePairKCount k p₁ p₂ :=
  admissibleConePairKCount_iso k _ rectGridDist_gridRowRevEquiv p₁ p₂

lemma admissibleConePairKCount_gridColRevEquiv {m n : ℕ} (k : ℕ) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKCount k (gridColRevEquiv m n p₁) (gridColRevEquiv m n p₂) =
      admissibleConePairKCount k p₁ p₂ :=
  admissibleConePairKCount_iso k _ rectGridDist_gridColRevEquiv p₁ p₂

lemma admissibleConePairKCount_gridSwapEquiv {m n : ℕ} (k : ℕ) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKCount k (gridSwapEquiv m n p₁) (gridSwapEquiv m n p₂) =
      admissibleConePairKCount k p₁ p₂ :=
  admissibleConePairKCount_iso k _ rectGridDist_gridSwapEquiv p₁ p₂

lemma admissibleConePairCount_gridRowRevEquiv {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairCount (gridRowRevEquiv m n p₁) (gridRowRevEquiv m n p₂) =
      admissibleConePairCount p₁ p₂ := by
  simp only [← admissibleConePairKCount_two_eq, admissibleConePairKCount_gridRowRevEquiv]

lemma admissibleConePairCount_gridColRevEquiv {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairCount (gridColRevEquiv m n p₁) (gridColRevEquiv m n p₂) =
      admissibleConePairCount p₁ p₂ := by
  simp only [← admissibleConePairKCount_two_eq, admissibleConePairKCount_gridColRevEquiv]

lemma admissibleConePairCount_gridSwapEquiv {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairCount (gridSwapEquiv m n p₁) (gridSwapEquiv m n p₂) =
      admissibleConePairCount p₁ p₂ := by
  simp only [← admissibleConePairKCount_two_eq, admissibleConePairKCount_gridSwapEquiv]

end GridSymmetriesAndKCount

section ConePairKBijection

/-- Grid height functions with `2` strict local minima and `k` strict local maxima. -/
noncomputable def twoMinKMaxSet (m n k : ℕ) : Finset (RectGridHeightFn m n) :=
  Finset.univ.filter fun h : RectGridHeightFn m n ↦
    (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = k

lemma twoMinKMaxSet_def (m n k : ℕ) :
    twoMinKMaxSet m n k = Finset.univ.filter fun h : RectGridHeightFn m n ↦
      (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = k := by rfl

@[simp] lemma mem_twoMinKMaxSet_iff {m n k : ℕ} {h : RectGridHeightFn m n} :
    h ∈ twoMinKMaxSet m n k ↔
      (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = k := by
  simp [twoMinKMaxSet_def]

lemma existsUnique_lexPair_eq {m n : ℕ} {s : Finset (Fin m × Fin n)} (hs : s.card = 2) :
    ∃! p : {p : (Fin m × Fin n) × (Fin m × Fin n) // IsGridLexLT p.1 p.2},
      s = {p.1.1, p.1.2} := by
  obtain ⟨x, y, hxy, hsxy⟩ := Finset.card_eq_two.mp hs
  obtain ⟨p, hp⟩ : ∃ p : {p : (Fin m × Fin n) × (Fin m × Fin n) // IsGridLexLT p.1 p.2},
      s = {p.1.1, p.1.2} := by
    rcases isGridLexLT_trichotomous x y with hlt | rfl | hgt
    · exact ⟨⟨(x, y), hlt⟩, hsxy⟩
    · exact absurd rfl hxy
    · exact ⟨⟨(y, x), hgt⟩, hsxy.trans (Finset.pair_comm x y)⟩
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have hpair : ({q.1.1, q.1.2} : Finset (Fin m × Fin n)) = {p.1.1, p.1.2} := hq.symm.trans hp
  have hq1 : q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 := by
    have : q.1.1 ∈ ({p.1.1, p.1.2} : Finset _) := hpair ▸ Finset.mem_insert_self _ _
    simpa using this
  have hq2 : q.1.2 = p.1.1 ∨ q.1.2 = p.1.2 := by
    have : q.1.2 ∈ ({p.1.1, p.1.2} : Finset _) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa using this
  rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
  · exact absurd (h1.trans h2.symm) q.2.ne
  · exact Subtype.ext (Prod.ext h1 h2)
  · exact absurd (h1 ▸ h2 ▸ q.2) (isGridLexLT_asymm p.2)
  · exact absurd (h1.trans h2.symm) q.2.ne

lemma rectGridHeightFn_even_sub_dist' {m n : ℕ} (h : RectGridHeightFn m n)
    (p₁ p₂ : Fin m × Fin n) : Even ((h p₂ - h p₁) - (rectGridDist p₁ p₂ : ℤ)) := by
  obtain ⟨w, hw⟩ := (reachable_rectGridGraph p₁ p₂).exists_walk_length_eq_dist
  have hpar := (h.isHeight.walk_lipschitz_and_parity w).2; rwa [hw, rectGridGraph_dist] at hpar

lemma eq_conePairHeightFn_of_pair {m n : ℕ} {h : RectGridHeightFn m n}
    {p₁ p₂ : Fin m × Fin n} (hmin : strictLocalMinSet h = {p₁, p₂})
    (hpar : Even ((h p₂ - h p₁) - (rectGridDist p₁ p₂ : ℤ))) :
    conePairHeightFn p₁ p₂ (h p₂ - h p₁) hpar = h := by
  have hsub : ∀ v : Fin m × Fin n, h v - h p₁ = conePairRaw p₁ p₂ (h p₂ - h p₁) v := fun v ↦ by
    rw [eq_min_of_strictLocalMinSet_eq_pair hmin v, conePairRaw_apply]; omega
  ext v; rw [conePairHeightFn_apply_eq_sub_raw]
  have ho : ((⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) : Fin m × Fin n) = (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) := rfl
  rw [← hsub v, ← hsub (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩), ho, h.origin_zero v.1.pos v.2.pos]; ring

lemma conePairHeightFn_diff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {δ : ℤ}
    (hlo : -(rectGridDist p₁ p₂ : ℤ) < δ) (hhi : δ < (rectGridDist p₁ p₂ : ℤ))
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) :
    conePairHeightFn p₁ p₂ δ hpar p₂ - conePairHeightFn p₁ p₂ δ hpar p₁ = δ := by
  rw [conePairHeightFn_apply_eq_sub_raw, conePairHeightFn_apply_eq_sub_raw,
    show ((⟨0, p₂.1.pos⟩, ⟨0, p₂.2.pos⟩) : Fin m × Fin n) =
      (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) from rfl]
  simp only [conePairRaw_apply, rectGridDist_self, Nat.cast_zero, sub_sub_sub_cancel_right]
  rw [rectGridDist_comm p₂ p₁]; omega

/-- General $k$-maxima cone-pair bijection count: for every $k \in \mathbb{N}$, the number of
grid height functions with $2$ strict local minima and $k$ strict local maxima equals
$\sum_{p_1 <_{\mathrm{lex}} p_2} N_k(p_1, p_2)$. -/
theorem card_twoMinKMax_eq_sum (m n k : ℕ) :
    (twoMinKMaxSet m n k).card =
      ∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦ IsGridLexLT p.1 p.2),
        admissibleConePairKCount k p.1 p.2 := by
  let Q := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦ IsGridLexLT p.1 p.2
  let S := Q.sigma fun p ↦
    (Finset.Ioo (-(rectGridDist p.1 p.2 : ℤ)) (rectGridDist p.1 p.2 : ℤ)).filter fun δ ↦
      Even (δ - (rectGridDist p.1 p.2 : ℤ)) ∧
        (strictLocalMaxSet (conePairRaw p.1 p.2 δ)).card = k
  have hmemS : ∀ {p δ}, (⟨p, δ⟩ : Σ _ : ((Fin m × Fin n) × (Fin m × Fin n)), ℤ) ∈ S →
      IsGridLexLT p.1 p.2 ∧
        (-(rectGridDist p.1 p.2 : ℤ) < δ ∧ δ < (rectGridDist p.1 p.2 : ℤ)) ∧
        Even (δ - (rectGridDist p.1 p.2 : ℤ)) ∧
        (strictLocalMaxSet (conePairRaw p.1 p.2 δ)).card = k := fun h ↦ by
    simp only [S, Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ioo] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  rw [show (∑ p ∈ Q, admissibleConePairKCount k p.1 p.2) = S.card from by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [admissibleConePairKCount_def]]
  symm; refine Finset.card_bij (fun x hx ↦ conePairHeightFn x.1.1 x.1.2 x.2 (hmemS hx).2.2.1)
    (fun x hx ↦ ?_) (fun x hx y hy heq ↦ ?_) (fun h hh ↦ ?_)
  · obtain ⟨hlt, hact, hpar, hcard⟩ := hmemS hx
    have hmin := (strictLocalMinSet_conePairHeightFn_eq_pair_iff hlt.ne hpar).mpr hact
    have hmax := strictLocalMaxSet_conePairHeightFn x.1.1 x.1.2 x.2 hpar
    exact mem_twoMinKMaxSet_iff.mpr ⟨by rw [hmin, Finset.card_pair hlt.ne], by rw [hmax, hcard]⟩
  · obtain ⟨hlt1, hact1, hpar1, _⟩ := hmemS hx
    obtain ⟨hlt2, hact2, hpar2, _⟩ := hmemS hy
    have hmin1 := (strictLocalMinSet_conePairHeightFn_eq_pair_iff hlt1.ne hpar1).mpr hact1
    have hmin2 := (strictLocalMinSet_conePairHeightFn_eq_pair_iff hlt2.ne hpar2).mpr hact2
    obtain ⟨_, _, huniq⟩ := existsUnique_lexPair_eq
      (show (strictLocalMinSet (conePairHeightFn x.1.1 x.1.2 x.2 hpar1)).card = 2 by
        rw [hmin1, Finset.card_pair hlt1.ne])
    have hp : x.1 = y.1 := congrArg Subtype.val ((huniq ⟨x.1, hlt1⟩ hmin1).trans
      (huniq ⟨y.1, hlt2⟩ (by rw [← heq] at hmin2; exact hmin2)).symm)
    exact Sigma.ext hp (heq_of_eq (by
      rw [← conePairHeightFn_diff hact1.1 hact1.2 hpar1,
        ← conePairHeightFn_diff hact2.1 hact2.2 hpar2, heq, hp]))
  · obtain ⟨hmc, hkc⟩ := mem_twoMinKMaxSet_iff.mp hh
    obtain ⟨⟨p, hlt⟩, hmin, _⟩ := existsUnique_lexPair_eq hmc
    have hpar := rectGridHeightFn_even_sub_dist' h p.1 p.2
    have heq := eq_conePairHeightFn_of_pair hmin hpar
    have hact := (strictLocalMinSet_conePairHeightFn_eq_pair_iff hlt.ne hpar).mp (by rw [heq, hmin])
    refine ⟨⟨p, h p.2 - h p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hact, hpar,
        by rw [← strictLocalMaxSet_conePairHeightFn p.1 p.2 _ hpar, heq]; exact hkc⟩⟩, heq⟩

end ConePairKBijection

section GridEdgeAndCountingHelpers

lemma card_Ioo_even_filter_eq (D : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    ((Finset.Ioo (-(D : ℤ)) (D : ℤ)).filter fun δ ↦ Even (δ - (D : ℤ)) ∧ P δ).card =
      ((Finset.Ico 1 D).filter fun s : ℕ ↦ P (2 * (s : ℤ) - D)).card := by
  refine Finset.card_bij (fun δ _ ↦ ((δ + D) / 2).toNat) (fun δ h ↦ ?_) (fun _ h1 _ h2 _ ↦ ?_)
    (fun s hs ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico] at h ⊢; obtain ⟨_, _⟩ := h.2.1
    have hmod : 2 * (((δ + D) / 2).toNat : ℤ) - D = δ := by omega
    exact ⟨⟨by omega, by omega⟩, by rw [hmod]; exact h.2.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at h1 h2
    obtain ⟨_, _⟩ := h1.2.1; obtain ⟨_, _⟩ := h2.2.1; omega
  · simp only [Finset.mem_filter, Finset.mem_Ico] at hs
    exact ⟨2 * (s : ℤ) - D, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩,
      ⟨(s : ℤ) - D, by omega⟩, hs.2⟩, by omega⟩

lemma admissibleConePairKCount_eq_Ico {m n : ℕ} (k : ℕ) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKCount k p₁ p₂ =
      ((Finset.Ico 1 (rectGridDist p₁ p₂)).filter fun s : ℕ ↦
        (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - rectGridDist p₁ p₂))).card =
          k).card := by
  rw [admissibleConePairKCount_def]; exact card_Ioo_even_filter_eq _ _

lemma admissibleConePairKCount_eq_zero_of_forall {m n : ℕ} (k : ℕ)
    {p₁ p₂ : Fin m × Fin n} {D : ℕ} (hd : rectGridDist p₁ p₂ = D)
    (h : ∀ s : ℕ, 1 ≤ s → s < D →
      (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - D))).card ≠ k) :
    admissibleConePairKCount k p₁ p₂ = 0 := by
  rw [admissibleConePairKCount_eq_Ico, hd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs; rw [Finset.mem_Ico] at hs; exact h s hs.1 hs.2

lemma admissibleConePairKCount_eq_card_of_iff {m n : ℕ} (k : ℕ)
    {p₁ p₂ : Fin m × Fin n} {D : ℕ} (hd : rectGridDist p₁ p₂ = D) (T : Finset ℕ)
    (hsub : ∀ s ∈ T, 1 ≤ s ∧ s < D) (hiff : ∀ s : ℕ, 1 ≤ s → s < D →
      ((strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - D))).card = k ↔ s ∈ T)) :
    admissibleConePairKCount k p₁ p₂ = T.card := by
  rw [admissibleConePairKCount_eq_Ico, hd, show (Finset.Ico 1 D).filter (fun s : ℕ ↦
      (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - D))).card = k) = T from by
    ext s; simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨hs, hk⟩ ↦ (hiff s hs.1 hs.2).mp hk,
      fun hs ↦ ⟨hsub s hs, (hiff s (hsub s hs).1 (hsub s hs).2).mpr hs⟩⟩]

lemma isNonCornerEdgeCell_mk {m n r c : ℕ} (hr : r < m) (hc : c < n)
    (hb : r = 0 ∨ r = m - 1 ∨ c = 0 ∨ c = n - 1)
    (hnc : ¬ ((r = 0 ∨ r = m - 1) ∧ (c = 0 ∨ c = n - 1))) :
    IsNonCornerEdgeCell ((⟨r, hr⟩, ⟨c, hc⟩) : Fin m × Fin n) := by
  rw [isNonCornerEdgeCell_iff, isBoundaryCell_iff, isCornerCell_iff]; exact ⟨hb, hnc⟩

lemma three_le_card_of_col_lt {m n : ℕ} {s : Finset (Fin m × Fin n)}
    {a b c : Fin m × Fin n} (hab : a.2.1 < b.2.1) (hbc : b.2.1 < c.2.1)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : 3 ≤ s.card := by
  have h3 : ({a, b, c} : Finset (Fin m × Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [show a ≠ b from fun h ↦ by rw [h] at hab; omega,
      show a ≠ c from fun h ↦ by rw [h] at hab; omega]),
      Finset.card_pair (fun h ↦ by rw [h] at hbc; omega)]
  exact h3 ▸ Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

lemma sum_lexBetween {m n : ℕ} {A B : Finset (Fin m × Fin n)} (hdisj : Disjoint A B)
    (f : Fin m × Fin n → Fin m × Fin n → ℕ) (hf : ∀ u v, f u v = f v u) :
    ∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A))), f p.1 p.2 =
      ∑ a ∈ A, ∑ b ∈ B, f a b := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun x _ ↦ if IsGridLexLT x.1 x.2 then x else x.swap)
    ?_ ?_ ?_ fun ⟨a, b⟩ _ ↦ by split_ifs <;> [rfl; exact hf a b]).symm
  · rintro ⟨a, b⟩ hab; rw [Finset.mem_product] at hab; dsimp only at hab
    have hne : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj hab.1 (heq ▸ hab.2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases isGridLexLT_trichotomous a b with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]; exact ⟨hlt, Or.inl hab⟩
    · exact absurd heq hne
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (isGridLexLT_asymm hgt)]
      exact ⟨hgt, Or.inr ⟨hab.2, hab.1⟩⟩
  · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq; rw [Finset.mem_product] at h1 h2; dsimp only at h1 h2
    split_ifs at heq with hlt1 hlt2 hlt2
    · exact heq
    · rw [Prod.ext_iff, Prod.fst_swap] at heq; dsimp only at heq
      exact absurd h2.2 (Finset.disjoint_left.mp hdisj (heq.1 ▸ h1.1))
    · rw [Prod.ext_iff, Prod.fst_swap] at heq; dsimp only at heq
      exact absurd (heq.1 ▸ h1.2) (Finset.disjoint_left.mp hdisj h2.1)
    · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · rintro ⟨p₁, p₂⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(p₁, p₂), Finset.mem_product.mpr ⟨h1, h2⟩,
        ite_eq_left_iff.mpr fun hn ↦ absurd hp.1 hn⟩
    · exact ⟨(p₂, p₁), Finset.mem_product.mpr ⟨h2, h1⟩,
        by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (isGridLexLT_asymm hp.1)]; rfl⟩

lemma isStrictLocalMax_add_sep {m n : ℕ} {h : Fin m × Fin n → ℤ} (f g : ℕ → ℤ)
    (hh : ∀ v : Fin m × Fin n, h v = f v.1.1 + g v.2.1) (v : Fin m × Fin n) :
    IsStrictLocalMax h v ↔
      ((0 < v.1.1 → f (v.1.1 - 1) < f v.1.1) ∧ (v.1.1 + 1 < m → f (v.1.1 + 1) < f v.1.1)) ∧
      ((0 < v.2.1 → g (v.2.1 - 1) < g v.2.1) ∧ (v.2.1 + 1 < n → g (v.2.1 + 1) < g v.2.1)) := by
  rw [isStrictLocalMax_iff]; constructor
  · intro hv; refine ⟨⟨fun h0 ↦ ?_, fun hm ↦ ?_⟩, ⟨fun h0 ↦ ?_, fun hn ↦ ?_⟩⟩ <;>
      [have := hv (⟨v.1.1 - 1, by omega⟩, v.2) (rectGridGraph_adj_iff.mpr
        (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩));
       have := hv (⟨v.1.1 + 1, hm⟩, v.2) (rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩));
       have := hv (v.1, ⟨v.2.1 - 1, by omega⟩) (rectGridGraph_adj_iff.mpr
        (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩));
       have := hv (v.1, ⟨v.2.1 + 1, hn⟩) (rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))] <;>
      (rw [hh, hh] at this; dsimp only at this; omega)
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ u hadj; rw [hh, hh]
    rcases rectGridGraph_adj_iff.mp hadj with ⟨e, hu | hu⟩ | ⟨e, hu | hu⟩ <;>
      have := u.1.isLt <;> have := u.2.isLt
    · rw [← congrArg Fin.val e, ← hu]; have := h4 (by omega); omega
    · rw [← congrArg Fin.val e, show u.2.1 = v.2.1 - 1 by omega]; have := h3 (by omega); omega
    · rw [← congrArg Fin.val e, ← hu]; have := h2 (by omega); omega
    · rw [← congrArg Fin.val e, show u.1.1 = v.1.1 - 1 by omega]; have := h1 (by omega); omega

lemma isCornerCell_four_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (v : Fin m × Fin n) :
    IsCornerCell v ↔ v = (⟨0, by omega⟩, ⟨0, by omega⟩) ∨
      v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∨ v = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ∨
        v = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
  simp only [isCornerCell_iff, Prod.ext_iff, Fin.ext_iff]; omega

/-- Top open boundary edge (non-corner cells in row `0`). -/
def topOpenEdge (m n : ℕ) : Finset (Fin m × Fin n) :=
  (nonCornerEdgeCells m n).filter fun v ↦ v.1.1 = 0

/-- Bottom open boundary edge (non-corner cells in row `m - 1`). -/
def bottomOpenEdge (m n : ℕ) : Finset (Fin m × Fin n) :=
  (nonCornerEdgeCells m n).filter fun v ↦ v.1.1 = m - 1

/-- Left open boundary edge (non-corner cells in column `0`). -/
def leftOpenEdge (m n : ℕ) : Finset (Fin m × Fin n) :=
  (nonCornerEdgeCells m n).filter fun v ↦ v.2.1 = 0

/-- Right open boundary edge (non-corner cells in column `n - 1`). -/
def rightOpenEdge (m n : ℕ) : Finset (Fin m × Fin n) :=
  (nonCornerEdgeCells m n).filter fun v ↦ v.2.1 = n - 1

lemma topOpenEdge_def (m n : ℕ) :
    topOpenEdge m n = (nonCornerEdgeCells m n).filter fun v ↦ v.1.1 = 0 := by rfl

lemma bottomOpenEdge_def (m n : ℕ) :
    bottomOpenEdge m n = (nonCornerEdgeCells m n).filter fun v ↦ v.1.1 = m - 1 := by rfl

lemma leftOpenEdge_def (m n : ℕ) :
    leftOpenEdge m n = (nonCornerEdgeCells m n).filter fun v ↦ v.2.1 = 0 := by rfl

lemma rightOpenEdge_def (m n : ℕ) :
    rightOpenEdge m n = (nonCornerEdgeCells m n).filter fun v ↦ v.2.1 = n - 1 := by rfl

@[simp] lemma mem_topOpenEdge_iff {m n : ℕ} {v : Fin m × Fin n} :
    v ∈ topOpenEdge m n ↔ v.1.1 = 0 ∧ 1 ≤ v.2.1 ∧ v.2.1 + 1 < n := by
  simp only [topOpenEdge_def, Finset.mem_filter, mem_nonCornerEdgeCells_iff,
    isNonCornerEdgeCell_iff, isBoundaryCell_iff, isCornerCell_iff]; have := v.2.isLt; omega

@[simp] lemma mem_bottomOpenEdge_iff {m n : ℕ} {v : Fin m × Fin n} :
    v ∈ bottomOpenEdge m n ↔ v.1.1 = m - 1 ∧ 1 ≤ v.2.1 ∧ v.2.1 + 1 < n := by
  simp only [bottomOpenEdge_def, Finset.mem_filter, mem_nonCornerEdgeCells_iff,
    isNonCornerEdgeCell_iff, isBoundaryCell_iff, isCornerCell_iff]; have := v.2.isLt; omega

@[simp] lemma mem_leftOpenEdge_iff {m n : ℕ} {v : Fin m × Fin n} :
    v ∈ leftOpenEdge m n ↔ v.2.1 = 0 ∧ 1 ≤ v.1.1 ∧ v.1.1 + 1 < m := by
  simp only [leftOpenEdge_def, Finset.mem_filter, mem_nonCornerEdgeCells_iff,
    isNonCornerEdgeCell_iff, isBoundaryCell_iff, isCornerCell_iff]; have := v.1.isLt; omega

@[simp] lemma mem_rightOpenEdge_iff {m n : ℕ} {v : Fin m × Fin n} :
    v ∈ rightOpenEdge m n ↔ v.2.1 = n - 1 ∧ 1 ≤ v.1.1 ∧ v.1.1 + 1 < m := by
  simp only [rightOpenEdge_def, Finset.mem_filter, mem_nonCornerEdgeCells_iff,
    isNonCornerEdgeCell_iff, isBoundaryCell_iff, isCornerCell_iff]; have := v.1.isLt; omega

lemma sum_nonCornerEdgeCells {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (f : Fin m × Fin n → ℕ) :
    ∑ v ∈ nonCornerEdgeCells m n, f v =
      (∑ v ∈ topOpenEdge m n, f v) + (∑ v ∈ bottomOpenEdge m n, f v) +
        (∑ v ∈ leftOpenEdge m n, f v) + (∑ v ∈ rightOpenEdge m n, f v) := by
  rw [show nonCornerEdgeCells m n =
      topOpenEdge m n ∪ bottomOpenEdge m n ∪ leftOpenEdge m n ∪ rightOpenEdge m n from by
    ext v; simp only [Finset.mem_union, mem_topOpenEdge_iff, mem_bottomOpenEdge_iff,
      mem_leftOpenEdge_iff, mem_rightOpenEdge_iff, mem_nonCornerEdgeCells_iff,
      isNonCornerEdgeCell_iff, isBoundaryCell_iff, isCornerCell_iff]
    have := v.1.isLt; have := v.2.isLt; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      simp only [Finset.mem_union, mem_topOpenEdge_iff, mem_bottomOpenEdge_iff,
        mem_leftOpenEdge_iff] at h1; rw [mem_rightOpenEdge_iff] at h2; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      simp only [Finset.mem_union, mem_topOpenEdge_iff, mem_bottomOpenEdge_iff] at h1
      rw [mem_leftOpenEdge_iff] at h2; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      rw [mem_topOpenEdge_iff] at h1; rw [mem_bottomOpenEdge_iff] at h2; omega)]

lemma sum_rowOpenEdge {m n : ℕ} (r : ℕ) (hr : r < m) (S : Finset (Fin m × Fin n))
    (hS : ∀ v : Fin m × Fin n, v ∈ S ↔ v.1.1 = r ∧ 1 ≤ v.2.1 ∧ v.2.1 + 1 < n)
    (f : Fin m × Fin n → ℕ) (g : ℕ → ℕ)
    (hfg : ∀ (c : ℕ) (_hc1 : 1 ≤ c) (hc2 : c + 1 < n), f (⟨r, hr⟩, ⟨c, by omega⟩) = g c) :
    ∑ v ∈ S, f v = ∑ c ∈ Finset.Ico 1 (n - 1), g c :=
  Finset.sum_bij (fun v _ ↦ v.2.1) (fun v hv ↦ by rw [hS] at hv; rw [Finset.mem_Ico]; omega)
    (fun u hu v hv heq ↦ by rw [hS] at hu hv; exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq))
    (fun c hc ↦ by rw [Finset.mem_Ico] at hc; exact ⟨(⟨r, hr⟩, ⟨c, by omega⟩),
      (hS _).mpr ⟨rfl, by dsimp; omega⟩, rfl⟩)
    (fun v hv ↦ by rw [hS] at hv; rw [show v = (⟨r, hr⟩, ⟨v.2.1, by omega⟩) from
      Prod.ext (Fin.ext hv.1) (Fin.ext rfl)]; exact hfg v.2.1 hv.2.1 hv.2.2)

lemma isQualifyingOffRidgeCorner_top_bot_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₁ c₂ s : ℕ} (hc12 : c₁ < c₂) (hc2n : c₂ + 1 < n) (hs1 : 1 ≤ s)
    (hsD : s < m - 1 + (c₂ - c₁)) (v : Fin m × Fin n) :
    IsQualifyingOffRidgeCorner ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩)
        (2 * (s : ℤ) - ((m - 1 + (c₂ - c₁) : ℕ) : ℤ)) v ↔
      (v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧ s < c₂ - c₁) ∨
        (v = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ∧ 0 < c₁ ∧ m - 1 < s) := by
  rw [isQualifyingOffRidgeCorner_iff, isCornerCell_four_iff hm hn, onConePairRidge_iff]
  constructor
  · rintro ⟨hv, hnoff, hite⟩
    rcases hv with rfl | rfl | rfl | rfl <;> split_ifs at hite with hlt <;> dsimp only at hite <;>
      rw [rectGridDist_def, rectGridDist_def] at hnoff hlt <;> dsimp only at hnoff hlt
    · exact absurd rfl hite.1
    · omega
    · exact absurd rfl hite.1
    · exact Or.inl ⟨rfl, by omega⟩
    · have hne : c₁ ≠ 0 := Fin.val_ne_of_ne hite.2
      exact Or.inr ⟨rfl, by omega, by omega⟩
    · exact absurd rfl hite.1
    · omega
    · exact absurd rfl hite.1
  · rintro (⟨rfl, h⟩ | ⟨rfl, h1', h2'⟩)
    · refine ⟨Or.inr (Or.inl rfl), by rw [rectGridDist_def, rectGridDist_def]; dsimp; omega, ?_⟩
      split_ifs with hlt <;> [rw [rectGridDist_def, rectGridDist_def] at hlt;
        exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩]
      dsimp at hlt; omega
    · refine ⟨Or.inr (Or.inr (Or.inl rfl)),
        by rw [rectGridDist_def, rectGridDist_def]; dsimp; omega, ?_⟩
      split_ifs with hlt <;>
        [exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩;
         rw [rectGridDist_def, rectGridDist_def] at hlt]
      dsimp at hlt; omega

lemma mem_strictLocalMaxSet_top_bot_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₁ c₂ s : ℕ} (hc12 : c₁ < c₂) (hc2n : c₂ + 1 < n) (hs1 : 1 ≤ s)
    (hsD : s < m - 1 + (c₂ - c₁)) (v : Fin m × Fin n) :
    v ∈ strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩)
      (2 * (s : ℤ) - ((m - 1 + (c₂ - c₁) : ℕ) : ℤ))) ↔
      (((v.2.1 ≤ c₁ ∧ v.1.1 = s) ∨ (c₁ < v.2.1 ∧ v.2.1 < c₂ ∧ v.1.1 + v.2.1 = s + c₁) ∨
        (c₂ ≤ v.2.1 ∧ v.1.1 + (c₂ - c₁) = s)) ∧
        (v.2.1 = 0 ∨ v.2.1 = n - 1 ∨ (c₁ < v.2.1 ∧ v.2.1 < c₂))) ∨
      ((v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧ s < c₂ - c₁) ∨
        (v = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ∧ 0 < c₁ ∧ m - 1 < s)) := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c₁, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩)
  let δ : ℤ := 2 * (s : ℤ) - ((m - 1 + (c₂ - c₁) : ℕ) : ℤ)
  have h1 : OnConePairRidge p₁ p₂ δ v ↔ (v.2.1 ≤ c₁ ∧ v.1.1 = s) ∨
      (c₁ < v.2.1 ∧ v.2.1 < c₂ ∧ v.1.1 + v.2.1 = s + c₁) ∨
      (c₂ ≤ v.2.1 ∧ v.1.1 + (c₂ - c₁) = s) := by
    rw [onConePairRidge_iff, rectGridDist_def, rectGridDist_def]; dsimp only [p₁, p₂, δ]; omega
  have h2 : IsDoublyAdmissible p₁ p₂ v ↔
      v.2.1 = 0 ∨ v.2.1 = n - 1 ∨ (c₁ < v.2.1 ∧ v.2.1 < c₂) := by
    rw [isDoublyAdmissible_iff, isAdmissibleRow_iff, isAdmissibleCol_iff]
    dsimp only [p₁, p₂]; have := v.1.isLt; omega
  have h3 := isQualifyingOffRidgeCorner_top_bot_iff hm hn hc12 hc2n hs1 hsD v
  change v ∈ strictLocalMaxSet (conePairRaw p₁ p₂ δ) ↔ _
  rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_conePairRaw_iff
    (by dsimp [p₁, p₂]; simp [Fin.ext_iff]; omega)
    (by dsimp [p₁, p₂]; simp [Fin.ext_iff]; omega), h1, h2, h3]

lemma mem_strictLocalMaxSet_topLeft_bottomRight {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < m + n - 2) (v : Fin m × Fin n) :
    v ∈ strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) (2 * (s : ℤ) - (m + n - 2 : ℕ))) ↔
      v.1.1 + v.2.1 = s := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hval : ∀ w : Fin m × Fin n, conePairRaw p₁ p₂ (2 * (s : ℤ) - (m + n - 2 : ℕ)) w =
      min ((w.1 : ℤ) + w.2) (2 * s - ((w.1 : ℤ) + w.2)) := fun w ↦ by
    simp only [conePairRaw_apply, rectGridDist_def, p₁, p₂]
    have := w.1.isLt; have := w.2.isLt; omega
  rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_iff]; constructor
  · intro hv; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases (by have := v.1.isLt; have := v.2.isLt; omega :
          v.1.1 + 1 < m ∨ v.2.1 + 1 < n) with h1 | h2 <;>
        [have hu := hv (⟨v.1.1 + 1, h1⟩, v.2)
            (rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩));
         have hu := hv (v.1, ⟨v.2.1 + 1, h2⟩)
            (rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))] <;>
        (rw [hval, hval] at hu; dsimp only at hu; omega)
    · rcases (by omega : 0 < v.1.1 ∨ 0 < v.2.1) with h1 | h2 <;>
        [have hu := hv (⟨v.1.1 - 1, by omega⟩, v.2)
            (rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩));
         have hu := hv (v.1, ⟨v.2.1 - 1, by omega⟩)
            (rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩))] <;>
        (rw [hval, hval] at hu; dsimp only at hu; omega)
  · intro heq u hadj; rw [hval, hval]
    have hstep := rectGridDist_adj_natAbs_eq_one (⟨0, by omega⟩, ⟨0, by omega⟩) hadj
    rw [rectGridDist_def, rectGridDist_def] at hstep; dsimp only at hstep; omega

lemma card_strictLocalMaxSet_topLeft_topRight_le_one {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < n - 1) :
    (strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨0, by omega⟩, ⟨n - 1, by omega⟩) (2 * (s : ℤ) - (n - 1 : ℕ)))).card ≤ 1 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  have hsub : strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - (n - 1 : ℕ))) ⊆
      {(⟨m - 1, by omega⟩, ⟨s, by omega⟩)} := fun v hv ↦ by
    rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_add_sep (fun i ↦ (i : ℤ))
      (fun j ↦ min (j : ℤ) (2 * s - j)) (fun w ↦ by
        simp only [conePairRaw_apply, rectGridDist_def, p₁, p₂]; have := w.2.isLt; omega)] at hv
    have := v.1.isLt; have := v.2.isLt
    simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]; omega
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma strictLocalMaxSet_top_bot_gap_one {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₁ s : ℕ} (hc2n : c₁ + 2 < n) (hs1 : 1 ≤ s) (hsm : s < m) :
    strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨c₁ + 1, by omega⟩) (2 * (s : ℤ) - m)) =
      {(⟨s, by omega⟩, ⟨0, by omega⟩), (⟨s - 1, by omega⟩, ⟨n - 1, by omega⟩)} := by
  ext w
  have hm' := mem_strictLocalMaxSet_top_bot_iff hm hn (by omega : c₁ < c₁ + 1) hc2n hs1
    (by omega) w
  rw [show ((m - 1 + (c₁ + 1 - c₁) : ℕ) : ℤ) = m by omega] at hm'
  rw [hm']
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  have := w.1.isLt; have := w.2.isLt; omega

end GridEdgeAndCountingHelpers

section FigureConePairWitness

/-- Strict local minima for the $M_{3,3}$ cone-pair witness (Figure 1). -/
theorem strictLocalMinSet_figConePair
    (hpar : Even (1 - (rectGridDist ((0 : Fin 3), (0 : Fin 3)) (2, 1) : ℤ)) :=
      ⟨-1, by rw [rectGridDist_def]; decide⟩) :
    strictLocalMinSet (conePairHeightFn ((0 : Fin 3), (0 : Fin 3)) (2, 1) 1 hpar) =
      {(0, 0), (2, 1)} := by
  rw [strictLocalMinSet_conePairHeightFn]; ext v
  simp only [mem_strictLocalMinSet_iff, isStrictLocalMin_iff, rectGridGraph_adj,
    conePairRaw_apply, rectGridDist_def, Finset.mem_insert, Finset.mem_singleton]
  rcases v with ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> decide

/-- Strict local maxima for the $M_{3,3}$ cone-pair witness (Figure 1). -/
theorem strictLocalMaxSet_figConePair
    (hpar : Even (1 - (rectGridDist ((0 : Fin 3), (0 : Fin 3)) (2, 1) : ℤ)) :=
      ⟨-1, by rw [rectGridDist_def]; decide⟩) :
    strictLocalMaxSet (conePairHeightFn ((0 : Fin 3), (0 : Fin 3)) (2, 1) 1 hpar) =
      {(1, 2), (2, 0)} := by
  rw [strictLocalMaxSet_conePairHeightFn]; ext v
  simp only [mem_strictLocalMaxSet_iff, isStrictLocalMax_iff, rectGridGraph_adj,
    conePairRaw_apply, rectGridDist_def, Finset.mem_insert, Finset.mem_singleton]
  rcases v with ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> decide

/-- The $M_{3,3}$ cone-pair witness of Figure 1 is an admissible cone pair. -/
theorem isAdmissibleConePair_figConePair :
    IsAdmissibleConePair ((0 : Fin 3), (0 : Fin 3)) (2, 1) 1 := by
  have hpar : Even (1 - (rectGridDist ((0 : Fin 3), (0 : Fin 3)) (2, 1) : ℤ)) :=
    ⟨-1, by rw [rectGridDist_def]; decide⟩
  rw [isAdmissibleConePair_iff]
  exact ⟨by decide, hpar, by rw [rectGridDist_def]; decide, by rw [rectGridDist_def]; decide, by
    rw [← strictLocalMaxSet_conePairHeightFn _ _ _ hpar, strictLocalMaxSet_figConePair hpar,
      Finset.card_pair (by decide)]⟩

end FigureConePairWitness

end Papers.arxiv_2606_22614
