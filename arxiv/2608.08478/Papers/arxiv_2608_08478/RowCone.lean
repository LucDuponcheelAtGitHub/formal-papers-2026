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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Row-Cone Propagation and the Infinite Family `\mathcal{E}_t`

This module formalizes Section 7 of `arXiv:2608.08478v2`:

* The row-cone operator `rowCone` placing one full row above an `m × n` Ferrers diagram `D` and
  appending `b` one-dot columns.
* Proposition 9 (`prop:row-cone`): over any field `F`, if `d ≥ 1` and `b = \nu_{\min}(D, d) > 0`,
  then `\nu_{\min}(\mathsf{R}(D), d + 1) = b` and
  `\kappa_F(\mathsf{R}(D), d + 1) = \kappa_F(D, d)`.
* The recursive family `\mathcal{E}_t` (`diagramEt t`) starting at `\mathcal{E}_0 = \mathcal{E}`,
  with exact column heights, `\nu_{\min}(\mathcal{E}_t, t + 3) = 12`,
  `\kappa_F(\mathcal{E}_t, t + 3) = \kappa_F(\mathcal{E}, 3)`, and the recursively constructed
  11-dimensional binary code `genEt t` having exact rank distribution
  `0^1 (t + 3)^{605} (t + 4)^{1098} (t + 5)^{344}`.

## Main declarations

* `Papers.arxiv_2608_08478.rowCone`: the row-cone Ferrers diagram operator `\mathsf{R}(D)`.
* `Papers.arxiv_2608_08478.nuMin_rowCone`, `Papers.arxiv_2608_08478.kappa_rowCone`:
  Proposition 9 over an arbitrary field `F`.
* `Papers.arxiv_2608_08478.diagramEt`, `Papers.arxiv_2608_08478.colHeight_diagramEt`,
  `Papers.arxiv_2608_08478.nuMin_diagramEt`,
  `Papers.arxiv_2608_08478.kappa_diagramEt_eq_kappa_diagramE`: the infinite family
  `\mathcal{E}_t` of Corollary 10.
* `Papers.arxiv_2608_08478.genEt`, `Papers.arxiv_2608_08478.isRectFerrersCode_codeEt`,
  `Papers.arxiv_2608_08478.card_rank_codeEt_eq`: explicit recursive 11-dimensional codes on
  `\mathcal{E}_t` and their exact rank distributions.

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`):
  Section 7 (lines 432--536), Proposition 9 and Corollary 10 setup.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08478

/-! ### 1. The Row-Cone Operator `\mathsf{R}(D)` -/

/-- The row cone `\mathsf{R}(D)` of an `m × n` Ferrers diagram `D` with `b` appended one-dot
columns: column heights are `(c_0 + 1, ..., c_{n-1} + 1, 1, ..., 1)`. -/
def rowCone {m n : ℕ} (D : RectFerrersDiagram m n) (b : ℕ) :
    RectFerrersDiagram (m + 1) (n + b) :=
  RectFerrersDiagram.ofColHeight
    (fun j : Fin (n + b) ↦ if h : j.val < n then D.colHeight ⟨j.val, h⟩ + 1 else 1)
    (fun j₁ j₂ hj ↦ by
      by_cases h₁ : j₁.val < n
      · by_cases h₂ : j₂.val < n
        · simp only [h₁, h₂, ↓reduceDIte]
          exact Nat.add_le_add_right (D.colHeight_antitone hj) 1
        · simp only [h₁, h₂, ↓reduceDIte]
          exact Nat.succ_le_succ (Nat.zero_le _)
      · have h₂ : ¬ j₂.val < n := fun h ↦ h₁ (lt_of_le_of_lt hj h)
        simp only [h₁, h₂, ↓reduceDIte, le_refl])

/-- Column heights of `rowCone D b`. -/
@[simp] lemma colHeight_rowCone {m n : ℕ} (D : RectFerrersDiagram m n) (b : ℕ)
    (j : Fin (n + b)) :
    (rowCone D b).colHeight j =
      if h : j.val < n then D.colHeight ⟨j.val, h⟩ + 1 else 1 := by
  refine RectFerrersDiagram.colHeight_ofColHeight _ _ (fun k ↦ ?_) j
  split_ifs with hk
  · exact Nat.add_le_add_right (D.colHeight_le _) 1
  · exact Nat.succ_le_succ (Nat.zero_le m)

/-- Cell membership characterization of `rowCone D b`. -/
lemma mem_rowCone_iff {m n : ℕ} (D : RectFerrersDiagram m n) (b : ℕ)
    (i : Fin (m + 1)) (j : Fin (n + b)) :
    (i, j) ∈ (rowCone D b).cells ↔
      i.val = 0 ∨ ∃ (hi : 0 < i.val) (hj : j.val < n),
        (⟨i.val - 1, by omega⟩, ⟨j.val, hj⟩) ∈ D.cells := by
  rw [RectFerrersDiagram.mem_cells_iff_lt_colHeight, colHeight_rowCone]
  by_cases hi0 : i.val = 0
  · simp only [hi0, true_or, iff_true]
    split_ifs <;> omega
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
    simp only [hi0, false_or]
    split_ifs with hj
    · constructor
      · intro hlt
        refine ⟨hipos, hj, (D.mem_cells_iff_lt_colHeight _ _).mpr ?_⟩
        dsimp; omega
      · rintro ⟨_, _, hmem⟩
        have hlt := (D.mem_cells_iff_lt_colHeight _ _).mp hmem
        dsimp at hlt; omega
    · constructor
      · intro hlt; omega
      · rintro ⟨_, hj', _⟩; exact (hj hj').elim

/-- Every cell in the new top row `0` belongs to `rowCone D b`. -/
@[simp] lemma mem_rowCone_zero {m n : ℕ} (D : RectFerrersDiagram m n) (b : ℕ)
    (j : Fin (n + b)) :
    (0, j) ∈ (rowCone D b).cells :=
  (mem_rowCone_iff D b 0 j).mpr (Or.inl rfl)

/-- A cell `(i.succ, j)` below the top row belongs to `rowCone D b` iff `j < n` and
`(i, j) ∈ D.cells`. -/
lemma mem_rowCone_succ_iff {m n : ℕ} (D : RectFerrersDiagram m n) (b : ℕ)
    (i : Fin m) (j : Fin (n + b)) :
    (i.succ, j) ∈ (rowCone D b).cells ↔
      ∃ hj : j.val < n, (i, ⟨j.val, hj⟩) ∈ D.cells := by
  rw [mem_rowCone_iff]
  constructor
  · rintro (h0 | ⟨_, hj, hmem⟩)
    · simp at h0
    · exact ⟨hj, by simpa using hmem⟩
  · rintro ⟨hj, hmem⟩
    exact Or.inr ⟨Nat.succ_pos i.val, hj, by simpa using hmem⟩

/-! ### 2. Proposition 9: Row-Cone Propagation of `\nu_{\min}` and `\kappa_F` -/

/-- For `j < d`, the `j`-th Singleton cut of `(rowCone D b, d + 1)` equals the `j`-th cut of
`(D, d)`. -/
theorem nuAt_rowCone_of_lt {m n d b j : ℕ} (D : RectFerrersDiagram m n) (hj : j < d) :
    (rowCone D b).nuAt (d + 1) j = D.nuAt d j := by
  rw [RectFerrersDiagram.nuAt_def, RectFerrersDiagram.nuAt_def]
  have hsub :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + b) ↦ j ≤ i.val),
          ((rowCone D b).colHeight i + j + 1 - (d + 1)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + b) ↦ j ≤ i.val ∧ i.val < n),
          ((rowCone D b).colHeight i + j + 1 - (d + 1)) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    · intro i hi hnot
      have hj_le : j ≤ i.val := (Finset.mem_filter.mp hi).2
      have hge : ¬ i.val < n := fun hlt ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_le, hlt⟩)
      rw [colHeight_rowCone]
      simp only [hge, ↓reduceDIte]
      omega
  rw [hsub]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2.2⟩) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) heq)
  · intro r hr
    have hrj : j ≤ r.val := (Finset.mem_filter.mp hr).2
    exact ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n b)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj, r.isLt⟩, rfl⟩
  · intro i hi
    have hlt : i.val < n := (Finset.mem_filter.mp hi).2.2
    rw [colHeight_rowCone]
    simp only [hlt, ↓reduceDIte]
    omega

private lemma d_le_n_of_nuMin_pos {m n d : ℕ} (D : RectFerrersDiagram m n)
    (hd : 1 ≤ d) (hb : 0 < D.nuMin d) : d ≤ n := by
  by_contra hlt
  push Not at hlt
  have hle : D.nuMin d ≤ D.nuAt d (d - 1) :=
    RectFerrersDiagram.nuMin_le_nuAt D (by omega)
  have hzero : D.nuAt d (d - 1) = 0 := by
    rw [RectFerrersDiagram.nuAt_def]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_ge : d - 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    have hi_lt : i.val < n := i.isLt
    omega
  omega

private lemma le_nuAt_rowCone_self {m n d b : ℕ} (D : RectFerrersDiagram m n) (hdn : d ≤ n) :
    b ≤ (rowCone D b).nuAt (d + 1) d := by
  rw [RectFerrersDiagram.nuAt_def]
  let S := Finset.univ.filter (fun i : Fin (n + b) ↦ n ≤ i.val)
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin (n + b) ↦ d ≤ i.val) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hdn (Finset.mem_filter.mp hi).2⟩
  have hcard : S.card = b := by
    refine (Finset.card_bij (fun i _ ↦ i.val - n) ?_ ?_ ?_).trans (Finset.card_range b)
    · intro i hi
      have hge : n ≤ i.val := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : n ≤ i₁.val := (Finset.mem_filter.mp hi₁).2
      have h2 : n ≤ i₂.val := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro r hr
      have hrb : r < b := Finset.mem_range.mp hr
      exact ⟨⟨n + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
  have hsumS : ∑ i ∈ S, ((rowCone D b).colHeight i + d + 1 - (d + 1)) = b := by
    calc ∑ i ∈ S, ((rowCone D b).colHeight i + d + 1 - (d + 1))
        = ∑ _i ∈ S, 1 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hge : ¬ i.val < n := not_lt.mpr (Finset.mem_filter.mp hi).2
            rw [colHeight_rowCone]
            simp only [hge, ↓reduceDIte]
            omega
      _ = S.card := by simp
      _ = b := hcard
  calc b = ∑ i ∈ S, ((rowCone D b).colHeight i + d + 1 - (d + 1)) := hsumS.symm
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + b) ↦ d ≤ i.val),
          ((rowCone D b).colHeight i + d + 1 - (d + 1)) :=
        Finset.sum_le_sum_of_subset hsub

/-- Row-cone preservation of the Etzion--Silberstein bound: for `d ≥ 1` and `b = D.nuMin d > 0`,
`(rowCone D b).nuMin (d + 1) = b`. -/
theorem nuMin_rowCone {m n d : ℕ} (D : RectFerrersDiagram m n)
    (hd : 1 ≤ d) (hb : 0 < D.nuMin d) :
    (rowCone D (D.nuMin d)).nuMin (d + 1) = D.nuMin d := by
  apply le_antisymm
  · obtain ⟨j, hjd, hjeq⟩ := RectFerrersDiagram.exists_nuAt_eq_nuMin D (d := d) (by omega)
    calc (rowCone D (D.nuMin d)).nuMin (d + 1)
        ≤ (rowCone D (D.nuMin d)).nuAt (d + 1) j :=
          RectFerrersDiagram.nuMin_le_nuAt _ (Nat.lt_succ_of_lt hjd)
      _ = D.nuAt d j := nuAt_rowCone_of_lt D hjd
      _ = D.nuMin d := hjeq
  · rw [RectFerrersDiagram.le_nuMin_iff _ (by omega)]
    intro j hj
    by_cases hjd : j < d
    · rw [nuAt_rowCone_of_lt D hjd]
      exact RectFerrersDiagram.nuMin_le_nuAt D hjd
    · have hjeq : j = d := by omega
      subst hjeq
      exact le_nuAt_rowCone_self D (d_le_n_of_nuMin_pos D hd hb)

/-- Linear map deleting row `0` and the last `b` columns from an `(m + 1) × (n + b)` matrix. -/
def dropRowZero (F : Type*) [Semiring F] (m n b : ℕ) :
    Matrix (Fin (m + 1)) (Fin (n + b)) F →ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun M i j := M i.succ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n b)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Entry evaluation of `dropRowZero`. -/
@[simp] lemma dropRowZero_apply {F : Type*} [Semiring F] (m n b : ℕ)
    (M : Matrix (Fin (m + 1)) (Fin (n + b)) F) (i : Fin m) (j : Fin n) :
    dropRowZero F m n b M i j =
      M i.succ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n b)⟩ := by rfl

/-- `dropRowZero` maps matrices supported on `rowCone D b` into `D.matrixSpace F`. -/
lemma dropRowZero_mem_matrixSpace {F : Type*} [Semiring F] {m n b : ℕ}
    (D : RectFerrersDiagram m n) {M : Matrix (Fin (m + 1)) (Fin (n + b)) F}
    (hM : M ∈ (rowCone D b).matrixSpace F) :
    dropRowZero F m n b M ∈ D.matrixSpace F := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff] at hM ⊢
  intro i j hij
  apply hM i.succ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n b)⟩
  intro hmem
  rcases (mem_rowCone_succ_iff D b i _).mp hmem with ⟨_, hcell⟩
  exact hij hcell

private def embedRowSucc (F : Type*) [Semiring F] (m : ℕ) :
    (Fin m → F) →ₗ[F] (Fin (m + 1) → F) where
  toFun v := Fin.cons 0 v
  map_add' u v := by ext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i
  map_smul' c v := by ext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i

private lemma embedRowSucc_injective (F : Type*) [Semiring F] (m : ℕ) :
    Function.Injective (embedRowSucc F m) := by
  intro u v huv
  ext i
  exact congr_fun huv i.succ

/-- Deleting row `0` from a matrix supported on `rowCone D b` drops its rank by at most `1`. -/
theorem rank_le_rank_dropRowZero_add_one {F : Type*} [Field F] {m n b : ℕ}
    (D : RectFerrersDiagram m n) {M : Matrix (Fin (m + 1)) (Fin (n + b)) F}
    (hM : M ∈ (rowCone D b).matrixSpace F) :
    M.rank ≤ (dropRowZero F m n b M).rank + 1 := by
  let Mtop : Matrix (Fin (m + 1)) (Fin (n + b)) F :=
    Matrix.of fun i j ↦ Fin.cases (M 0 j) (fun _ ↦ 0) i
  let Mbot : Matrix (Fin (m + 1)) (Fin (n + b)) F :=
    Matrix.of fun i j ↦ Fin.cases 0 (fun i' ↦ M i'.succ j) i
  have hsplit : M = Mtop + Mbot := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [Mtop, Mbot]
  have htop_le : Mtop.rank ≤ 1 := by
    let e0 : Fin (m + 1) → F := Pi.single (0 : Fin (m + 1)) (1 : F)
    have hsub : LinearMap.range Mtop.mulVecLin ≤ Submodule.span F {e0} := by
      rintro _ ⟨x, rfl⟩
      have hmul : Mtop.mulVec x = (Mtop.mulVec x 0) • e0 := by
        ext i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp [e0]
        · simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, e0,
            Pi.single_eq_of_ne (Fin.succ_ne_zero i'), smul_eq_mul, mul_zero]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [Mtop]
      change Mtop.mulVec x ∈ Submodule.span F {e0}
      rw [hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have he0 : e0 ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      simp [e0] at this
    calc Mtop.rank = Module.finrank F (LinearMap.range Mtop.mulVecLin) := rfl
      _ ≤ Module.finrank F (Submodule.span F {e0}) := Submodule.finrank_mono hsub
      _ = 1 := finrank_span_singleton he0
      _ ≤ 1 := le_rfl
  have hbot_eq : Mbot.rank = (dropRowZero F m n b M).rank := by
    have hzero_right : ∀ (i' : Fin m) (j : Fin (n + b)), ¬ j.val < n → M i'.succ j = 0 := by
      intro i' j hj
      rw [RectFerrersDiagram.mem_matrixSpace_iff] at hM
      exact hM i'.succ j (fun hmem ↦ hj ((mem_rowCone_succ_iff D b i' j).mp hmem).1)
    have hrange : LinearMap.range Mbot.mulVecLin =
        (LinearMap.range (dropRowZero F m n b M).mulVecLin).map (embedRowSucc F m) := by
      ext w
      simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨x, rfl⟩
        let xL : Fin n → F :=
          fun j ↦ x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n b)⟩
        refine ⟨(dropRowZero F m n b M).mulVec xL, ⟨xL, rfl⟩, ?_⟩
        ext i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp only [embedRowSucc, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
            Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          symm
          exact Finset.sum_eq_zero fun j _ ↦ by simp [Mbot]
        · simp only [embedRowSucc, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ,
            Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, dropRowZero_apply]
          have htrunc : ∑ j : Fin (n + b), Mbot i'.succ j * x j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (n + b) ↦ j.val < n),
                Mbot i'.succ j * x j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
            have hge : ¬ j.val < n := fun hlt ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            simp [Mbot, hzero_right i' j hge]
          rw [htrunc]
          symm
          refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) heq)
          · intro r _
            exact ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n b)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩
          · intro j _
            simp [Mbot, xL]
      · rintro ⟨_, ⟨xL, rfl⟩, rfl⟩
        let x : Fin (n + b) → F := fun j ↦ if h : j.val < n then xL ⟨j.val, h⟩ else 0
        refine ⟨x, ?_⟩
        ext i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp only [embedRowSucc, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
            Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [Mbot]
        · simp only [embedRowSucc, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ,
            Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, dropRowZero_apply]
          have htrunc : ∑ j : Fin (n + b), Mbot i'.succ j * x j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (n + b) ↦ j.val < n),
                Mbot i'.succ j * x j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
            have hge : ¬ j.val < n := fun hlt ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            simp [x, hge]
          rw [htrunc]
          refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) heq)
          · intro r _
            exact ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n b)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩
          · intro j hj
            have hlt : j.val < n := (Finset.mem_filter.mp hj).2
            simp [Mbot, x, hlt]
    rw [Matrix.rank, Matrix.rank, hrange]
    exact (Submodule.equivMapOfInjective (embedRowSucc F m)
      (embedRowSucc_injective F m) _).symm.finrank_eq
  have hadd_le : (Mtop + Mbot).rank ≤ Mtop.rank + Mbot.rank := by
    have hrange_le : LinearMap.range (Mtop + Mbot).mulVecLin ≤
        LinearMap.range Mtop.mulVecLin ⊔ LinearMap.range Mbot.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      have hmul : (Mtop + Mbot).mulVecLin x = Mtop.mulVecLin x + Mbot.mulVecLin x := by
        simp
      rw [hmul]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range Mtop.mulVecLin) (LinearMap.range Mbot.mulVecLin)
    have hmono := Submodule.finrank_mono hrange_le
    change Module.finrank F (LinearMap.range (Mtop + Mbot).mulVecLin) ≤
      Module.finrank F (LinearMap.range Mtop.mulVecLin) +
        Module.finrank F (LinearMap.range Mbot.mulVecLin)
    omega
  calc M.rank = (Mtop + Mbot).rank := by rw [hsplit]
    _ ≤ Mtop.rank + Mbot.rank := hadd_le
    _ ≤ 1 + (dropRowZero F m n b M).rank := by rw [hbot_eq]; exact Nat.add_le_add_right htop_le _
    _ = (dropRowZero F m n b M).rank + 1 := Nat.add_comm _ _

/-- Row-cone block lift `[[0, v], [M, 0]]` placing `v` in row `0`, columns `n..n+b-1` and `M` in
rows `1..m`, columns `0..n-1`. -/
def liftMatrix {F : Type*} [Zero F] {m n b : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (v : Fin b → F) :
    Matrix (Fin (m + 1)) (Fin (n + b)) F :=
  Matrix.of fun i j ↦
    Fin.cases
      (if h : j.val < n then 0 else v ⟨j.val - n, by omega⟩)
      (fun i' ↦ if h : j.val < n then M i' ⟨j.val, h⟩ else 0)
      i

/-- Top-row evaluation of `liftMatrix`. -/
@[simp] lemma liftMatrix_apply_zero {F : Type*} [Zero F] {m n b : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (v : Fin b → F) (j : Fin (n + b)) :
    liftMatrix M v 0 j = if h : j.val < n then 0 else v ⟨j.val - n, by omega⟩ := by rfl

/-- Lower-row evaluation of `liftMatrix`. -/
@[simp] lemma liftMatrix_apply_succ {F : Type*} [Zero F] {m n b : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (v : Fin b → F) (i : Fin m) (j : Fin (n + b)) :
    liftMatrix M v i.succ j = if h : j.val < n then M i ⟨j.val, h⟩ else 0 := by rfl

/-- `liftMatrix` preserves addition. -/
lemma liftMatrix_add {F : Type*} [AddZeroClass F] {m n b : ℕ}
    (M₁ M₂ : Matrix (Fin m) (Fin n) F) (v₁ v₂ : Fin b → F) :
    liftMatrix (M₁ + M₂) (v₁ + v₂) = liftMatrix M₁ v₁ + liftMatrix M₂ v₂ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
    (simp only [liftMatrix_apply_zero, liftMatrix_apply_succ, Matrix.add_apply, Pi.add_apply];
      split_ifs <;> simp)

/-- `liftMatrix` preserves scalar multiplication. -/
lemma liftMatrix_smul {F : Type*} [Semiring F] {m n b : ℕ}
    (c : F) (M : Matrix (Fin m) (Fin n) F) (v : Fin b → F) :
    liftMatrix (c • M) (c • v) = c • liftMatrix M v := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
    (simp only [liftMatrix_apply_zero, liftMatrix_apply_succ, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]; split_ifs <;> simp)

/-- `liftMatrix 0 0 = 0`. -/
@[simp] lemma liftMatrix_zero {F : Type*} [Zero F] {m n b : ℕ} :
    liftMatrix (0 : Matrix (Fin m) (Fin n) F) (0 : Fin b → F) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp

/-- `liftMatrix` distributes over finite sums. -/
lemma sum_liftMatrix {F ι : Type*} [Semiring F] {m n b : ℕ} (s : Finset ι)
    (M : ι → Matrix (Fin m) (Fin n) F) (v : ι → Fin b → F) :
    ∑ k ∈ s, liftMatrix (M k) (v k) = liftMatrix (∑ k ∈ s, M k) (∑ k ∈ s, v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, liftMatrix_add]

/-- `dropRowZero` recovers `M` from `liftMatrix M v`. -/
@[simp] lemma dropRowZero_liftMatrix {F : Type*} [Semiring F] {m n b : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (v : Fin b → F) :
    dropRowZero F m n b (liftMatrix M v) = M := by
  ext i j
  simp [dropRowZero_apply, j.isLt]

/-- `liftMatrix M v` is supported on `rowCone D b` whenever `M` is supported on `D`. -/
lemma liftMatrix_mem_matrixSpace {F : Type*} [Semiring F] {m n b : ℕ}
    (D : RectFerrersDiagram m n) {M : Matrix (Fin m) (Fin n) F}
    (hM : M ∈ D.matrixSpace F) (v : Fin b → F) :
    liftMatrix M v ∈ (rowCone D b).matrixSpace F := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff] at hM ⊢
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · intro hij
    exact (hij (mem_rowCone_zero D b j)).elim
  · intro hij
    rw [liftMatrix_apply_succ]
    split_ifs with hj
    · exact hM i' ⟨j.val, hj⟩ fun hcell ↦ hij ((mem_rowCone_succ_iff D b i' j).mpr ⟨hj, hcell⟩)
    · rfl

/-- Exact rank formula for the block lift: if `v ≠ 0`, then
`(liftMatrix M v).rank = M.rank + 1`. -/
theorem rank_liftMatrix {F : Type*} [Field F] {m n b : ℕ}
    (M : Matrix (Fin m) (Fin n) F) {v : Fin b → F} (hv : v ≠ 0) :
    (liftMatrix M v).rank = M.rank + 1 := by
  have hv_ex : ∃ j₀ : Fin b, v j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  rcases hv_ex with ⟨j₀, hj₀⟩
  let e0 : Fin (m + 1) → F := Pi.single (0 : Fin (m + 1)) (1 : F)
  let L0 : Submodule F (Fin (m + 1) → F) := Submodule.span F {e0}
  let L1 : Submodule F (Fin (m + 1) → F) :=
    (LinearMap.range M.mulVecLin).map (embedRowSucc F m)
  have hrange : LinearMap.range (liftMatrix M v).mulVecLin = L0 ⊔ L1 := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      let xL : Fin n → F :=
        fun j ↦ x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n b)⟩
      let c0 : F := (liftMatrix M v).mulVec x 0
      have hdecomp : (liftMatrix M v).mulVec x = c0 • e0 + embedRowSucc F m (M.mulVec xL) := by
        ext i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp [c0, e0, embedRowSucc]
        · simp only [Pi.add_apply, Pi.smul_apply, e0, Pi.single_eq_of_ne (Fin.succ_ne_zero i'),
            smul_eq_mul, mul_zero, zero_add, embedRowSucc, LinearMap.coe_mk, AddHom.coe_mk,
            Fin.cons_succ, Matrix.mulVec, dotProduct]
          have htrunc : ∑ j : Fin (n + b), liftMatrix M v i'.succ j * x j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (n + b) ↦ j.val < n),
                liftMatrix M v i'.succ j * x j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
            have hge : ¬ j.val < n := fun hlt ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            simp [hge]
          rw [htrunc]
          refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) heq)
          · intro r _
            exact ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n b)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩
          · intro j hj
            have hlt : j.val < n := (Finset.mem_filter.mp hj).2
            simp [hlt, xL]
      rw [Matrix.mulVecLin_apply, hdecomp]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        ⟨M.mulVec xL, ⟨xL, rfl⟩, rfl⟩
    · intro hw
      rcases Submodule.mem_sup.mp hw with ⟨u, hu, z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rcases hz with ⟨_, ⟨xL, rfl⟩, rfl⟩
      let x : Fin (n + b) → F := fun j ↦
        if h : j.val < n then xL ⟨j.val, h⟩
        else if j.val = n + j₀.val then c * (v j₀)⁻¹ else 0
      refine ⟨x, ?_⟩
      ext i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
          e0, Pi.single_eq_same, smul_eq_mul, mul_one, embedRowSucc, LinearMap.coe_mk,
          AddHom.coe_mk, Fin.cons_zero, add_zero]
        have honly : ∀ j : Fin (n + b), j ≠ ⟨n + j₀.val, by omega⟩ →
            liftMatrix M v 0 j * x j = 0 := by
          intro j hne
          by_cases hlt : j.val < n
          · simp [hlt]
          · have hneq : j.val ≠ n + j₀.val := fun heq ↦ hne (Fin.ext heq)
            simp [x, hlt, hneq]
        rw [Finset.sum_eq_single ⟨n + j₀.val, by omega⟩ (fun j _ hne ↦ honly j hne)
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        have hnotlt : ¬ (n + j₀.val < n) := by omega
        have hsub : (⟨n + j₀.val - n, by omega⟩ : Fin b) = j₀ := Fin.ext (by dsimp; omega)
        simp only [liftMatrix_apply_zero, hnotlt, ↓reduceDIte, hsub, x, ↓reduceIte]
        rw [mul_left_comm, mul_inv_cancel₀ hj₀, mul_one]
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
          e0, Pi.single_eq_of_ne (Fin.succ_ne_zero i'), smul_eq_mul, mul_zero, zero_add,
          embedRowSucc, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
        have htrunc : ∑ j : Fin (n + b), liftMatrix M v i'.succ j * x j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + b) ↦ j.val < n),
              liftMatrix M v i'.succ j * x j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
          have hge : ¬ j.val < n := fun hlt ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          simp [hge]
        rw [htrunc]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) heq)
        · intro r _
          exact ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n b)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩
        · intro j hj
          have hlt : j.val < n := (Finset.mem_filter.mp hj).2
          simp [x, hlt]
  have hdisj : Disjoint L0 L1 := by
    rw [Submodule.disjoint_def]
    intro w hw0 hw1
    rcases Submodule.mem_span_singleton.mp hw0 with ⟨c, rfl⟩
    rcases hw1 with ⟨u, _, hu⟩
    have hc : c = 0 := by
      have h0 := congr_fun hu 0
      simpa [embedRowSucc, e0] using h0.symm
    simp [hc]
  have hfin0 : Module.finrank F L0 = 1 :=
    finrank_span_singleton (by intro h; have := congr_fun h 0; simp [e0] at this)
  have hfin1 : Module.finrank F L1 = M.rank :=
    (Submodule.equivMapOfInjective (embedRowSucc F m)
      (embedRowSucc_injective F m) _).symm.finrank_eq
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq L0 L1
  rw [hdisj.eq_bot, finrank_bot, add_zero, hfin0, hfin1] at hsup
  rw [Matrix.rank, hrange, hsup, Nat.add_comm]

/-- Row-cone preservation of optimal code dimension: over any field `F` and for `d ≥ 1`,
`\kappa_F(\mathsf{R}(D), d + 1) = \kappa_F(D, d)` where `\mathsf{R}(D)` appends `D.nuMin d`
one-dot columns. -/
theorem kappa_rowCone (F : Type*) [Field F] {m n d : ℕ} (D : RectFerrersDiagram m n)
    (hd : 1 ≤ d) :
    kappa F (rowCone D (D.nuMin d)) (d + 1) = kappa F D d := by
  let b := D.nuMin d
  apply le_antisymm
  · refine kappa_le_of_forall fun C hC hrank ↦ ?_
    let f : C →ₗ[F] Matrix (Fin m) (Fin n) F := (dropRowZero F m n b).domRestrict C
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro ⟨M, hMC⟩ hM0
      apply Subtype.ext
      by_contra hne
      have h1 : d + 1 ≤ M.rank := hrank M hMC hne
      have h2 : M.rank ≤ (dropRowZero F m n b M).rank + 1 :=
        rank_le_rank_dropRowZero_add_one D (hC hMC)
      have h3 : (dropRowZero F m n b M).rank = 0 := by
        change (f ⟨M, hMC⟩).rank = 0
        rw [hM0, Matrix.rank_zero]
      omega
    have hC' : IsRectFerrersCode F D (Module.finrank F C) d (C.map (dropRowZero F m n b)) := by
      rw [isRectFerrersCode_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨M, hMC, rfl⟩
        exact dropRowZero_mem_matrixSpace D (hC hMC)
      · have hrange : LinearMap.range f = C.map (dropRowZero F m n b) := by
          ext N; simp [f, Submodule.mem_map]
        rw [← hrange]
        exact (LinearEquiv.ofInjective f hf_inj).symm.finrank_eq
      · rintro _ ⟨M, hMC, rfl⟩ hne
        have hMne : M ≠ 0 := fun h0 ↦ hne (by simp [h0])
        have h1 : d + 1 ≤ M.rank := hrank M hMC hMne
        have h2 : M.rank ≤ (dropRowZero F m n b M).rank + 1 :=
          rank_le_rank_dropRowZero_add_one D (hC hMC)
        omega
    exact le_kappa_of_isRectFerrersCode hC'
  · obtain ⟨A, hA⟩ := exists_isRectFerrersCode_kappa F D d
    rcases isRectFerrersCode_iff.mp hA with ⟨hAsub, hAdim, hArank⟩
    have hab : kappa F D d ≤ b := kappa_le_nuMin F D hd
    let bas : Module.Basis (Fin (kappa F D d)) F A :=
      Module.finBasisOfFinrankEq F A hAdim
    let ℓ : A →ₗ[F] (Fin b → F) :=
      { toFun := fun M j ↦ if h : j.val < kappa F D d then bas.repr M ⟨j.val, h⟩ else 0
        map_add' := fun M₁ M₂ ↦ by
          ext j; by_cases hj : j.val < kappa F D d <;> simp [hj]
        map_smul' := fun c M ↦ by
          ext j; by_cases hj : j.val < kappa F D d <;> simp [hj] }
    have hℓ_inj : Function.Injective ℓ := by
      rw [injective_iff_map_eq_zero]
      intro M hM
      apply bas.repr.injective
      ext i
      have h := congr_fun hM ⟨i.val, lt_of_lt_of_le i.isLt hab⟩
      simpa [ℓ, i.isLt] using h
    let liftMap : A →ₗ[F] Matrix (Fin (m + 1)) (Fin (n + b)) F :=
      { toFun := fun M ↦ liftMatrix M.1 (ℓ M)
        map_add' := fun M₁ M₂ ↦ by simp [liftMatrix_add]
        map_smul' := fun c M ↦ by simp [liftMatrix_smul] }
    have hlift_inj : Function.Injective liftMap := by
      intro M₁ M₂ heq
      apply Subtype.ext
      have h := congrArg (dropRowZero F m n b) heq
      simpa [liftMap] using h
    have hcode : IsRectFerrersCode F (rowCone D b) (kappa F D d) (d + 1)
        (LinearMap.range liftMap) := by
      rw [isRectFerrersCode_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨M, rfl⟩
        exact liftMatrix_mem_matrixSpace D (hAsub M.2) (ℓ M)
      · rw [(LinearEquiv.ofInjective liftMap hlift_inj).symm.finrank_eq, hAdim]
      · rintro _ ⟨M, rfl⟩ hne
        have hMne : M ≠ 0 := fun h0 ↦ hne (by simp [liftMap, h0])
        have hℓne : ℓ M ≠ 0 := fun h0 ↦ hMne (hℓ_inj (by simpa using h0))
        have hM1ne : M.1 ≠ 0 := fun h0 ↦ hMne (Subtype.ext h0)
        change d + 1 ≤ (liftMatrix M.1 (ℓ M)).rank
        rw [rank_liftMatrix M.1 hℓne]
        exact Nat.add_le_add_right (hArank M.1 M.2 hM1ne) 1
    exact le_kappa_of_isRectFerrersCode hcode

/-- **Proposition 9 (`prop:row-cone`)**: For any field `F`, `d ≥ 1`, and Ferrers diagram `D` with
`0 < D.nuMin d`, the row cone `rowCone D (D.nuMin d)` preserves both the Etzion--Silberstein bound
and the optimal rank-metric code dimension at distance `d + 1`. -/
theorem proposition_rowCone (F : Type*) [Field F] {m n d : ℕ} (D : RectFerrersDiagram m n)
    (hd : 1 ≤ d) (hb : 0 < D.nuMin d) :
    (rowCone D (D.nuMin d)).nuMin (d + 1) = D.nuMin d ∧
    kappa F (rowCone D (D.nuMin d)) (d + 1) = kappa F D d :=
  ⟨nuMin_rowCone D hd hb, kappa_rowCone F D hd⟩

/-! ### 3. The Recursive Family `\mathcal{E}_t` and Explicit Rank Distributions -/

/-- The recursive Ferrers-diagram family `\mathcal{E}_t`:
`\mathcal{E}_0 = \mathcal{E}` and `\mathcal{E}_{t+1} = \mathsf{R}(\mathcal{E}_t)` with `b = 12`. -/
def diagramEt : (t : ℕ) → RectFerrersDiagram (5 + t) (6 + 12 * t)
  | 0 => diagramE
  | t + 1 => rowCone (diagramEt t) 12

/-- Stage `0` of `\mathcal{E}_t` is `\mathcal{E}`. -/
@[simp]
theorem diagramEt_zero : diagramEt 0 = diagramE := by rfl

/-- Stage `t + 1` of `\mathcal{E}_t` is the row-cone of stage `t` with `12` columns. -/
@[simp]
theorem diagramEt_succ (t : ℕ) : diagramEt (t + 1) = rowCone (diagramEt t) 12 := by rfl

/-- Column heights of `\mathcal{E}_t`:
four columns of height `t + 5`, two of height `t + 1`, and for each `s = t, t - 1, ..., 1`,
twelve columns of height `s`. -/
theorem colHeight_diagramEt :
    ∀ (t : ℕ) (j : Fin (6 + 12 * t)),
      (diagramEt t).colHeight j =
        if j.val < 4 then t + 5
        else if j.val < 6 then t + 1
        else t - (j.val - 6) / 12
  | 0, j => by
    change diagramE.colHeight j = _
    rw [colHeight_diagramE]
    fin_cases j <;> decide
  | t + 1, j => by
    change (rowCone (diagramEt t) 12).colHeight j = _
    rw [colHeight_rowCone]
    by_cases hlt : j.val < 6 + 12 * t
    · simp only [hlt, ↓reduceDIte]
      rw [colHeight_diagramEt t ⟨j.val, hlt⟩]
      by_cases h4 : j.val < 4
      · simp only [h4, ↓reduceIte]
      · by_cases h6 : j.val < 6
        · simp only [h4, h6, ↓reduceIte]
        · simp only [h4, h6, ↓reduceIte]
          have hq : (j.val - 6) / 12 < t := by omega
          omega
    · simp only [hlt, ↓reduceDIte]
      have h4 : ¬ j.val < 4 := by omega
      have h6 : ¬ j.val < 6 := by omega
      simp only [h4, h6, ↓reduceIte]
      have hq : (j.val - 6) / 12 = t := by omega
      omega

/-- The Etzion--Silberstein bound for `(\mathcal{E}_t, t + 3)` is `12` for every `t ≥ 0`. -/
theorem nuMin_diagramEt : ∀ t : ℕ, (diagramEt t).nuMin (t + 3) = 12
  | 0 => nuMin_diagramE
  | t + 1 => by
    have ih := nuMin_diagramEt t
    have hrc := nuMin_rowCone (diagramEt t) (d := t + 3) (by omega) (by omega)
    rw [ih] at hrc
    simpa [diagramEt_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrc

/-- The Etzion--Silberstein bound for `(\mathcal{E}_t^\top, t + 3)` is `12` for every `t ≥ 0`. -/
theorem nuMin_diagramEt_transpose (t : ℕ) :
    (diagramEt t).transpose.nuMin (t + 3) = 12 := by
  rw [RectFerrersDiagram.nuMin_transpose, nuMin_diagramEt]

/-- Over any field `F`, `\kappa_F(\mathcal{E}_t, t + 3) = \kappa_F(\mathcal{E}, 3)`. -/
theorem kappa_diagramEt_eq_kappa_diagramE_over (F : Type*) [Field F] :
    ∀ t : ℕ, kappa F (diagramEt t) (t + 3) = kappa F diagramE 3
  | 0 => rfl
  | t + 1 => by
    have hnu := nuMin_diagramEt t
    have hrc := kappa_rowCone F (diagramEt t) (d := t + 3) (by omega)
    rw [hnu] at hrc
    have hstep : kappa F (diagramEt (t + 1)) (t + 1 + 3) = kappa F (diagramEt t) (t + 3) := by
      simpa [diagramEt_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrc
    exact hstep.trans (kappa_diagramEt_eq_kappa_diagramE_over F t)

/-- Over `\mathbb{F}_2`, `\kappa_{\mathbb{F}_2}(\mathcal{E}_t, t + 3) =
\kappa_{\mathbb{F}_2}(\mathcal{E}, 3)`. -/
theorem kappa_diagramEt_eq_kappa_diagramE (t : ℕ) :
    kappa (ZMod 2) (diagramEt t) (t + 3) = kappa (ZMod 2) diagramE 3 :=
  kappa_diagramEt_eq_kappa_diagramE_over (ZMod 2) t

/-- Over any field `F`, `\kappa_F(\mathcal{E}_t^\top, t + 3) = \kappa_F(\mathcal{E}, 3)`. -/
theorem kappa_diagramEt_transpose_eq (F : Type*) [Field F] (t : ℕ) :
    kappa F (diagramEt t).transpose (t + 3) = kappa F diagramE 3 := by
  rw [kappa_transpose, kappa_diagramEt_eq_kappa_diagramE_over]

/-- The recursive 11-generator binary code basis on `\mathcal{E}_t`. -/
def genEt : (t : ℕ) → Fin 11 → Matrix (Fin (5 + t)) (Fin (6 + 12 * t)) (ZMod 2)
  | 0 => genE11
  | t + 1 => fun i ↦
      liftMatrix (n := 6 + 12 * t) (b := 12)
        (genEt t i) (Pi.single ⟨i.val, by omega⟩ (1 : ZMod 2))

/-- Stage `0` of `genEt` is `genE11`. -/
@[simp]
theorem genEt_zero : genEt 0 = genE11 := by rfl

/-- Recursive step for `genEt`. -/
@[simp]
theorem genEt_succ (t : ℕ) (i : Fin 11) :
    genEt (t + 1) i =
      liftMatrix (n := 6 + 12 * t) (b := 12)
        (genEt t i) (Pi.single ⟨i.val, by omega⟩ (1 : ZMod 2)) := by rfl

/-- The explicit 11-dimensional binary code on `\mathcal{E}_t` spanned by `genEt t`. -/
def codeEt (t : ℕ) : Submodule (ZMod 2) (Matrix (Fin (5 + t)) (Fin (6 + 12 * t)) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range (genEt t))

/-- Definitional unfolding of `codeEt`. -/
theorem codeEt_def (t : ℕ) :
    codeEt t = Submodule.span (ZMod 2) (Set.range (genEt t)) := by rfl

/-- Every nonzero linear combination of `genEt t` has rank equal to the corresponding stage-`0`
rank plus `t`. -/
theorem rank_sum_genEt :
    ∀ (t : ℕ) {c : Fin 11 → ZMod 2}, c ≠ 0 →
      (∑ i : Fin 11, c i • genEt t i).rank = (∑ i : Fin 11, c i • genE11 i).rank + t
  | 0, c, _ => by simp [genEt_zero]
  | t + 1, c, hc => by
    have hsum :
        ∑ i : Fin 11, c i • genEt (t + 1) i =
          liftMatrix (n := 6 + 12 * t) (b := 12) (∑ i : Fin 11, c i • genEt t i)
            (∑ i : Fin 11, c i • Pi.single (⟨i.val, by omega⟩ : Fin 12) (1 : ZMod 2)) := by
      calc ∑ i : Fin 11, c i • genEt (t + 1) i
          = ∑ i : Fin 11,
              liftMatrix (n := 6 + 12 * t) (b := 12) (c i • genEt t i)
                (c i • Pi.single (⟨i.val, by omega⟩ : Fin 12) (1 : ZMod 2)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [genEt_succ, liftMatrix_smul]
        _ = _ := sum_liftMatrix (n := 6 + 12 * t) (b := 12) Finset.univ _ _
    have hvne : (∑ i : Fin 11, c i • Pi.single (⟨i.val, by omega⟩ : Fin 12) (1 : ZMod 2)) ≠ 0 := by
      have hex : ∃ i₀ : Fin 11, c i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hc (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      intro hzero
      have heval := congr_fun hzero ⟨i₀.val, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heval
      rw [Finset.sum_eq_single i₀] at heval
      · simp only [Pi.single_eq_same, mul_one] at heval
        exact hi₀ heval
      · intro i _ hne
        have hneq : (⟨i₀.val, by omega⟩ : Fin 12) ≠ ⟨i.val, by omega⟩ := by
          intro heq; exact hne (Fin.ext (congrArg Fin.val heq).symm)
        simp [Pi.single_eq_of_ne hneq]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hsum, rank_liftMatrix _ hvne, rank_sum_genEt t hc, Nat.add_assoc]

/-- Each generator `genEt t i` is supported on `diagramEt t`. -/
lemma genEt_mem_matrixSpace :
    ∀ (t : ℕ) (i : Fin 11), genEt t i ∈ (diagramEt t).matrixSpace (ZMod 2)
  | 0, i => genE11_mem_matrixSpace i
  | t + 1, i =>
    liftMatrix_mem_matrixSpace (diagramEt t) (genEt_mem_matrixSpace t i) _

/-- For every `t : ℕ`, the eleven generators `genEt t` are `\mathbb{F}_2`-linearly independent. -/
theorem linearIndependent_genEt (t : ℕ) : LinearIndependent (ZMod 2) (genEt t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_cases hc0 : c = 0
  · intro i; simp [hc0]
  · exfalso
    have hr := rank_sum_genEt t hc0
    rw [hc, Matrix.rank_zero] at hr
    have h3 : 3 ≤ (∑ i : Fin 11, c i • genE11 i).rank := by
      have hmem : ∑ i : Fin 11, c i • genE11 i ∈ codeE11 :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (genE11_mem_codeE11 i)
      have hne : ∑ i : Fin 11, c i • genE11 i ≠ 0 := by
        intro h0
        have := Fintype.linearIndependent_iff.mp linearIndependent_genE11 c h0
        exact hc0 (funext this)
      exact (isRectFerrersCode_iff.mp isRectFerrersCode_codeE11).2.2 _ hmem hne
    omega

/-- The recursive code spanned by `genEt t` is a binary `[\mathcal{E}_t, 11, t + 3]` code. -/
theorem isRectFerrersCode_codeEt (t : ℕ) :
    IsRectFerrersCode (ZMod 2) (diagramEt t) 11 (t + 3)
      (Submodule.span (ZMod 2) (Set.range (genEt t))) := by
  rw [isRectFerrersCode_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact genEt_mem_matrixSpace t i
  · rw [finrank_span_eq_card (linearIndependent_genEt t), Fintype.card_fin]
  · intro A hA hAne
    rw [Submodule.mem_span_range_iff_exists_fun] at hA
    rcases hA with ⟨c, rfl⟩
    have hcne : c ≠ 0 := fun h ↦ hAne (by simp [h])
    rw [rank_sum_genEt t hcne]
    have hmem : ∑ i : Fin 11, c i • genE11 i ∈ codeE11 :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (genE11_mem_codeE11 i)
    have hne : ∑ i : Fin 11, c i • genE11 i ≠ 0 := by
      intro h0
      exact hcne (funext (Fintype.linearIndependent_iff.mp linearIndependent_genE11 c h0))
    have h3 := (isRectFerrersCode_iff.mp isRectFerrersCode_codeE11).2.2 _ hmem hne
    omega

/-- Exact rank distribution of `codeEt t`:
`0^1 (t + 3)^{605} (t + 4)^{1098} (t + 5)^{344}`. -/
theorem card_rank_codeEt_eq (t r : ℕ) :
    (Finset.univ.filter (fun c : Fin 11 → ZMod 2 ↦ (∑ i, c i • genEt t i).rank = r)).card =
      if r = 0 then 1 else if r = t + 3 then 605 else if r = t + 4 then 1098
      else if r = t + 5 then 344 else 0 := by
  have hge3 : ∀ c : Fin 11 → ZMod 2, c ≠ 0 → 3 ≤ (∑ i, c i • genE11 i).rank := by
    intro c hc
    have hmem : ∑ i : Fin 11, c i • genE11 i ∈ codeE11 :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (genE11_mem_codeE11 i)
    have hne : ∑ i : Fin 11, c i • genE11 i ≠ 0 := by
      intro h0
      exact hc (funext (Fintype.linearIndependent_iff.mp linearIndependent_genE11 c h0))
    exact (isRectFerrersCode_iff.mp isRectFerrersCode_codeE11).2.2 _ hmem hne
  by_cases hr0 : r = 0
  · subst hr0
    have hset : Finset.univ.filter (fun c : Fin 11 → ZMod 2 ↦ (∑ i, c i • genEt t i).rank = 0) =
        {0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hrank
        by_contra hc
        have h1 := rank_sum_genEt t hc
        have h2 := hge3 c hc
        omega
      · rintro rfl; simp
    rw [hset, Finset.card_singleton]
    simp
  · by_cases hlt : r < t + 3
    · have hset : Finset.univ.filter (fun c : Fin 11 → ZMod 2 ↦ (∑ i, c i • genEt t i).rank = r) =
          ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        by_cases hc : c = 0
        · subst hc; simp [Ne.symm hr0]
        · have h1 := rank_sum_genEt t hc
          have h2 := hge3 c hc
          omega
      rw [hset, Finset.card_empty]
      have h3 : r ≠ t + 3 := by omega
      have h4 : r ≠ t + 4 := by omega
      have h5 : r ≠ t + 5 := by omega
      simp [hr0, h3, h4, h5]
    · have hset :
          Finset.univ.filter (fun c : Fin 11 → ZMod 2 ↦ (∑ i, c i • genEt t i).rank = r) =
            Finset.univ.filter (fun c : Fin 11 → ZMod 2 ↦ (∑ i, c i • genE11 i).rank = r - t) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hc : c = 0
        · subst hc
          have hsub : r - t ≠ 0 := by omega
          simp [Ne.symm hr0, Ne.symm hsub]
        · rw [rank_sum_genEt t hc]
          omega
      rw [hset, card_rank_codeE11_eq (r - t)]
      have hsub0 : r - t ≠ 0 := by omega
      simp only [hr0, hsub0, ↓reduceIte]
      have he3 : (r - t = 3) ↔ (r = t + 3) := by omega
      have he4 : (r - t = 4) ↔ (r = t + 4) := by omega
      have he5 : (r - t = 5) ↔ (r = t + 5) := by omega
      simp only [he3, he4, he5]

end Papers.arxiv_2608_08478
