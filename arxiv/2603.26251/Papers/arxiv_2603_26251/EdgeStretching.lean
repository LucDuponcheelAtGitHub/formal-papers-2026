module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yizhe Ji, Xiaopan Lian, Kun
   Yang, "Effect of edge-stretching on Steklov eigenvalues and sharp Steklov eigenvalue bounds
   on leaf--boundary trees", arXiv:2603.26251v1, https://arxiv.org/abs/2603.26251. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2603_26251.DirichletToNeumann
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import Mathlib.Combinatorics.SimpleGraph.Acyclic
/-!
# Edge Stretching, Steklov Monotonicity, Strict Decrease, and Degree-2 Contraction

Formalizes Section 2.2 (`final2.tex:423-480`) of `arXiv:2603.26251v1`: path quadratic minimization
(Lemma 2.4), `L`-stretching (Definition 1.1), Steklov monotonicity (Theorem 1.2), strict decrease
for simple eigenvalues (Proposition 2.6), and interior degree-two contraction on trees
(Corollary 1.3).
## Main declarations
- `Papers.arxiv_2603_26251.pathLinearInterp`, `pathDirichletEnergy`,
  `pathDirichletEnergy_linearInterp`, `div_sq_le_pathDirichletEnergy`, `pathDirichletEnergy_eq_iff`
- `Papers.arxiv_2603_26251.stretchEdge`, `stretchEdgeTwoIsoSubdivideEdge`,
  `stretchEdge_connected`, `stretchBoundary`, `stretchBoundaryEquiv`, `degree_stretchEdge_inl`,
  `degree_stretchEdge_inr`, `leafFinset_stretchEdge`, `isTree_stretchEdge`, `stretchLinearExt`,
  `edgeDirichletEnergy_stretchLinearExt`, `edgeDirichletEnergy_stretchLinearExt_le`,
  `dtnMatrix_stretchEdge_dotProduct_le`, `steklovEigenvalue_stretchEdge_le`,
  `steklovEigenvalue_stretchEdge_lt`
- `Papers.arxiv_2603_26251.contractDegTwo`, `exists_neighborFinset_eq_pair_of_degree_eq_two`,
  `not_adj_of_isTree_neighborFinset_eq_pair`, `degree_contractDegTwo`,
  `isoStretchEdgeContractDegTwo`, `isTree_contractDegTwo`, `leafFinset_contractDegTwo`,
  `contractDegTwo_card_leafFinset`, `contractDegTwo_card_lt`, `contractDegTwo_maxDegree_le`,
  `steklovEigenvalue_le_contractDegTwo`, `exists_no_deg_two_le_steklovEigenvalue`
## Source correspondence
- Lemma 2.4 (`final2.tex:425-437`), Definition 1.1 (`final2.tex:163-168, 208-210`),
  Theorem 1.2 and Eq. (5) (`final2.tex:216-222, 439-450`), Proposition 2.6 (`final2.tex:460-476`),
  and Corollary 1.3 (`final2.tex:224-229, 478-480`).
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2603_26251
open Finset Matrix SimpleGraph
open scoped RealInnerProductSpace

section PathMinimization
/-- Linear interpolation `i ↦ a + (i / L) * (b - a)` on `Fin (L + 1)` from `a` to `b`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pathLinearInterp (a b : ℝ) (L : ℕ) (i : Fin (L + 1)) : ℝ :=
  a + ((i.1 : ℝ) / (L : ℝ)) * (b - a)
@[simp] theorem pathLinearInterp_zero (a b : ℝ) (L : ℕ) : pathLinearInterp a b L 0 = a := by
  simp [pathLinearInterp]
@[simp] theorem pathLinearInterp_last (a b : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    pathLinearInterp a b L (Fin.last L) = b := by
  simp [pathLinearInterp, div_self (show (L : ℝ) ≠ 0 by positivity)]
theorem pathLinearInterp_succ_sub (a b : ℝ) (L : ℕ) (i : Fin L) :
    pathLinearInterp a b L i.succ - pathLinearInterp a b L i.castSucc = (b - a) / (L : ℝ) := by
  simp only [pathLinearInterp, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
/-- Discrete Dirichlet energy `∑ i : Fin L, (t (i + 1) - t i) ^ 2` along a path of length `L`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pathDirichletEnergy (L : ℕ) (t : Fin (L + 1) → ℝ) : ℝ :=
  ∑ i : Fin L, (t i.succ - t i.castSucc) ^ 2
/-- Path Dirichlet energy of `pathLinearInterp a b L` equals `(a - b) ^ 2 / L` (`lem:path`). -/
theorem pathDirichletEnergy_linearInterp (a b : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    pathDirichletEnergy L (pathLinearInterp a b L) = (a - b) ^ 2 / (L : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  simp_rw [pathDirichletEnergy, pathLinearInterp_succ_sub, sum_const, card_fin, nsmul_eq_mul]
  field_simp [hL0]; ring
private lemma sum_fin_succ_sub (L : ℕ) (t : Fin (L + 1) → ℝ) :
    ∑ i : Fin L, (t i.succ - t i.castSucc) = t (Fin.last L) - t 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc, show (∑ i : Fin L, (t i.castSucc.succ - t i.castSucc.castSucc)) =
      ∑ i : Fin L, ((fun j : Fin (L + 1) ↦ t j.castSucc) i.succ -
        (fun j : Fin (L + 1) ↦ t j.castSucc) i.castSucc) from
      sum_congr rfl fun i _ ↦ congrArg (fun x ↦ t x - t i.castSucc.castSucc) (Fin.ext rfl),
      ih (fun j ↦ t j.castSucc), Fin.succ_last,
      show ((0 : Fin (L + 1)).castSucc : Fin (L + 2)) = 0 from rfl]; ring
private lemma pathDirichletEnergy_sub_div_sq {a b : ℝ} {L : ℕ} (hL : 1 ≤ L)
    {t : Fin (L + 1) → ℝ} (ht0 : t 0 = a) (htL : t (Fin.last L) = b) :
    ∑ i : Fin L, (t i.succ - t i.castSucc - (b - a) / (L : ℝ)) ^ 2 =
      pathDirichletEnergy L t - (a - b) ^ 2 / (L : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hsum : ∑ i : Fin L, (t i.succ - t i.castSucc) = b - a := by rw [sum_fin_succ_sub, ht0, htL]
  dsimp only [pathDirichletEnergy]
  simp_rw [show ∀ i : Fin L, (t i.succ - t i.castSucc - (b - a) / (L : ℝ)) ^ 2 =
    (t i.succ - t i.castSucc) ^ 2 - 2 * ((b - a) / (L : ℝ)) * (t i.succ - t i.castSucc) +
      ((b - a) / (L : ℝ)) ^ 2 from fun _ ↦ by ring, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_fin, nsmul_eq_mul, hsum]; field_simp [hL0]; ring
/-- **Path quadratic minimization (`lem:path`)**: `(a - b) ^ 2 / L ≤ pathDirichletEnergy L t`. -/
theorem div_sq_le_pathDirichletEnergy {a b : ℝ} {L : ℕ} (hL : 1 ≤ L) {t : Fin (L + 1) → ℝ}
    (ht0 : t 0 = a) (htL : t (Fin.last L) = b) :
    (a - b) ^ 2 / (L : ℝ) ≤ pathDirichletEnergy L t := by
  linarith [pathDirichletEnergy_sub_div_sq hL ht0 htL, sum_nonneg (s := univ)
    (f := fun i : Fin L ↦ (t i.succ - t i.castSucc - (b - a) / (L : ℝ)) ^ 2) fun _ _ ↦ sq_nonneg _]
/-- **Path minimization equality (`lem:path`)**: equality holds iff `t = pathLinearInterp a b L`. -/
theorem pathDirichletEnergy_eq_iff {a b : ℝ} {L : ℕ} (hL : 1 ≤ L) {t : Fin (L + 1) → ℝ}
    (ht0 : t 0 = a) (htL : t (Fin.last L) = b) :
    pathDirichletEnergy L t = (a - b) ^ 2 / (L : ℝ) ↔ t = pathLinearInterp a b L := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ pathDirichletEnergy_linearInterp a b hL⟩
  have h := pathDirichletEnergy_sub_div_sq hL ht0 htL; rw [heq, sub_self] at h
  have hdiff : ∀ i : Fin L, t i.succ - t i.castSucc = (b - a) / (L : ℝ) := fun i ↦ sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h i (mem_univ i)))
  have hval : ∀ (k : ℕ) (hk : k < L + 1), t ⟨k, hk⟩ = pathLinearInterp a b L ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact ht0.trans (pathLinearInterp_zero a b L).symm
    | succ k ih =>
      intro hk; have hs := pathLinearInterp_succ_sub a b L ⟨k, by omega⟩
      have hd : t ⟨k + 1, hk⟩ - t ⟨k, by omega⟩ = (b - a) / (L : ℝ) := hdiff ⟨k, by omega⟩
      change pathLinearInterp a b L ⟨k + 1, hk⟩ - pathLinearInterp a b L ⟨k, by omega⟩ = _ at hs
      linarith [ih (by omega)]
  ext ⟨k, hk⟩; exact hval k hk
end PathMinimization

section EdgeStretch
variable {V : Type*}
/-- **`L`-stretch (`def:stretch`)**: replaces `{u, v}` by a length-`L` path (`≃g G` if `L ≤ 1`). -/
@[expose, nolint defsWithUnderscore]
def stretchEdge (G : SimpleGraph V) (u v : V) (L : ℕ) :
    SimpleGraph (V ⊕ Fin (L - 1)) where
  Adj
    | .inl x, .inl y => if L ≤ 1 then G.Adj x y else G.Adj x y ∧ s(x, y) ≠ s(u, v)
    | .inl x, .inr i => (x = u ∧ i.1 = 0) ∨ (x = v ∧ i.1 + 1 = L - 1)
    | .inr i, .inl y => (y = u ∧ i.1 = 0) ∨ (y = v ∧ i.1 + 1 = L - 1)
    | .inr i, .inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm.symm a b h := by
    cases a <;> cases b <;> dsimp only at h ⊢
    · by_cases hL : L ≤ 1 <;> simp only [hL, ↓reduceIte] at h ⊢ <;>
        [exact h.symm; exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩]
    · exact h
    · exact h
    · exact h.symm
  loopless.irrefl a h := by
    cases a <;> dsimp only at h
    · by_cases hL : L ≤ 1 <;> simp only [hL, ↓reduceIte] at h <;>
        [exact G.loopless.irrefl _ h; exact G.loopless.irrefl _ h.1]
    · omega
theorem stretchEdge_adj_inl_inl (G : SimpleGraph V) (u v : V) (L : ℕ) (x y : V) :
    (stretchEdge G u v L).Adj (.inl x) (.inl y) ↔
      if L ≤ 1 then G.Adj x y else G.Adj x y ∧ s(x, y) ≠ s(u, v) := Iff.rfl
@[simp] theorem stretchEdge_adj_inl_inl_of_le (G : SimpleGraph V) (u v : V) {L : ℕ}
    (hL : L ≤ 1) (x y : V) : (stretchEdge G u v L).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  simp [stretchEdge_adj_inl_inl, hL]
@[simp] theorem stretchEdge_adj_inl_inl_of_two_le (G : SimpleGraph V) (u v : V) {L : ℕ}
    (hL : 2 ≤ L) (x y : V) :
    (stretchEdge G u v L).Adj (.inl x) (.inl y) ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := by
  simp [stretchEdge_adj_inl_inl, show ¬ L ≤ 1 by omega]
@[simp] theorem stretchEdge_adj_inl_inr (G : SimpleGraph V) (u v : V) (L : ℕ) (x : V)
    (i : Fin (L - 1)) : (stretchEdge G u v L).Adj (.inl x) (.inr i) ↔
      (x = u ∧ i.1 = 0) ∨ (x = v ∧ i.1 + 1 = L - 1) := Iff.rfl
@[simp] theorem stretchEdge_adj_inr_inl (G : SimpleGraph V) (u v : V) (L : ℕ) (i : Fin (L - 1))
    (y : V) : (stretchEdge G u v L).Adj (.inr i) (.inl y) ↔
      (y = u ∧ i.1 = 0) ∨ (y = v ∧ i.1 + 1 = L - 1) := Iff.rfl
@[simp] theorem stretchEdge_adj_inr_inr (G : SimpleGraph V) (u v : V) (L : ℕ) (i j : Fin (L - 1)) :
    (stretchEdge G u v L).Adj (.inr i) (.inr j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl
@[nolint defsWithUnderscore]
instance instDecidableRelStretchEdgeAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (L : ℕ) : DecidableRel (stretchEdge G u v L).Adj
  | .inl x, .inl y => if hL : L ≤ 1 then
      decidable_of_iff _ (stretchEdge_adj_inl_inl_of_le G u v hL x y).symm
    else decidable_of_iff _ (stretchEdge_adj_inl_inl_of_two_le G u v (by omega) x y).symm
  | .inl x, .inr i => decidable_of_iff _ (stretchEdge_adj_inl_inr G u v L x i).symm
  | .inr i, .inl y => decidable_of_iff _ (stretchEdge_adj_inr_inl G u v L i y).symm
  | .inr i, .inr j => decidable_of_iff _ (stretchEdge_adj_inr_inr G u v L i j).symm
/-- For `L = 2`, `stretchEdge G u v 2` is canonically isomorphic to `G.subdivideEdge s(u, v)`. -/
@[expose, nolint defsWithUnderscore]
def stretchEdgeTwoIsoSubdivideEdge (G : SimpleGraph V) (u v : V) :
    stretchEdge G u v 2 ≃g G.subdivideEdge s(u, v) where
  toFun := Sum.elim .inl (fun _ ↦ .inr ())
  invFun := Sum.elim .inl (fun _ ↦ .inr 0)
  left_inv | .inl _ => rfl | .inr i => by simp [Fin.eq_zero i]
  right_inv | .inl _ => rfl | .inr () => rfl
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> dsimp
    · rw [stretchEdge_adj_inl_inl_of_two_le G u v (by omega), subdivideEdge_adj_inl_inl]
    · rename_i x i; have hi : i.1 = 0 := by omega
      rw [subdivideEdge_adj_inl_inr, stretchEdge_adj_inl_inr, Sym2.mem_iff]
      exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inl ⟨hx, hi⟩) (fun hx ↦ Or.inr ⟨hx, by omega⟩),
        fun h ↦ h.elim (Or.inl ·.1) (Or.inr ·.1)⟩
    · rename_i i y; have hi : i.1 = 0 := by omega
      rw [subdivideEdge_adj_inr_inl, stretchEdge_adj_inr_inl, Sym2.mem_iff]
      exact ⟨fun h ↦ h.elim (fun hy ↦ Or.inl ⟨hy, hi⟩) (fun hy ↦ Or.inr ⟨hy, by omega⟩),
        fun h ↦ h.elim (Or.inl ·.1) (Or.inr ·.1)⟩
    · rename_i i j; have := i.2; have := j.2; rw [stretchEdge_adj_inr_inr]
      exact ⟨fun h ↦ absurd h (subdivideEdge_adj_inr_inr _ _ _ _), fun _ ↦ by omega⟩
/-- Stretching any vertex pair in a connected graph preserves connectedness. -/
theorem stretchEdge_connected {G : SimpleGraph V} (hconn : G.Connected) (u v : V) (L : ℕ) :
    (stretchEdge G u v L).Connected := by
  by_cases hL : L ≤ 1
  · refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨.inl hconn.nonempty.some⟩
    cases a with | inr i => exact absurd i.2 (by omega) | inl x =>
    cases b with | inr j => exact absurd j.2 (by omega) | inl y =>
    exact ⟨(hconn.preconnected x y).some.map
      ⟨Sum.inl, fun h ↦ (stretchEdge_adj_inl_inl_of_le G u v hL _ _).mpr h⟩⟩
  · have hL2 : 2 ≤ L := by omega
    have hr_inr : ∀ (k : ℕ) (hk : k < L - 1),
        (stretchEdge G u v L).Reachable (.inl u) (.inr ⟨k, hk⟩) := by
      intro k; induction k with
      | zero => intro _; exact Adj.reachable (by simp)
      | succ k ih => intro hk; exact (ih (by omega)).trans (Adj.reachable
          ((stretchEdge_adj_inr_inr G u v L ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr (Or.inl rfl)))
    have hr_uv : (stretchEdge G u v L).Reachable (.inl u) (.inl v) := (hr_inr (L - 2) (by omega))
      |>.trans (Adj.reachable ((stretchEdge_adj_inr_inl G u v L ⟨L - 2, by omega⟩ v).mpr
        (Or.inr ⟨rfl, by dsimp; omega⟩)))
    have hr_inl : ∀ x y : V, (stretchEdge G u v L).Reachable (.inl x) (.inl y) := by
      intro x y; obtain ⟨w⟩ := hconn.preconnected x y; induction w with
      | nil => exact Reachable.refl _
      | @cons a b _ hab _ ih =>
        refine (?_ : (stretchEdge G u v L).Reachable (.inl a) (.inl b)).trans ih
        by_cases he : s(a, b) = s(u, v)
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hr_uv; exact hr_uv.symm]
        · exact Adj.reachable ((stretchEdge_adj_inl_inl_of_two_le G u v hL2 a b).mpr ⟨hab, he⟩)
    refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨.inl u⟩
    cases a <;> cases b <;>
      [exact hr_inl _ _; exact (hr_inl _ u).trans (hr_inr _ _);
       exact (hr_inr _ _).symm.trans (hr_inl u _); exact (hr_inr _ _).symm.trans (hr_inr _ _)]
/-- Boundary subset of `stretchEdge G u v L` corresponding to `δΩ` (`def:stretch`). -/
@[expose, nolint defsWithUnderscore]
def stretchBoundary (δΩ : Finset V) (L : ℕ) : Finset (V ⊕ Fin (L - 1)) :=
  δΩ.map Function.Embedding.inl
@[simp] theorem mem_stretchBoundary_inl (δΩ : Finset V) (L : ℕ) (x : V) :
    (.inl x : V ⊕ Fin (L - 1)) ∈ stretchBoundary δΩ L ↔ x ∈ δΩ := by simp [stretchBoundary]
@[simp] theorem notMem_stretchBoundary_inr (δΩ : Finset V) (L : ℕ) (i : Fin (L - 1)) :
    (.inr i : V ⊕ Fin (L - 1)) ∉ stretchBoundary δΩ L := by simp [stretchBoundary]
@[simp] theorem card_stretchBoundary (δΩ : Finset V) (L : ℕ) :
    #(stretchBoundary δΩ L) = #δΩ := by simp [stretchBoundary]
theorem stretchBoundary_nonempty_iff (δΩ : Finset V) (L : ℕ) :
    (stretchBoundary δΩ L).Nonempty ↔ δΩ.Nonempty := by simp [stretchBoundary]
/-- Equivalence between boundary vertices of `stretchEdge G u v L` and `δΩ`. -/
@[expose, nolint defsWithUnderscore]
def stretchBoundaryEquiv (δΩ : Finset V) (L : ℕ) :
    {z : V ⊕ Fin (L - 1) // z ∈ stretchBoundary δΩ L} ≃ {x : V // x ∈ δΩ} where
  toFun z := match hz : z.1 with
    | .inl x => ⟨x, (mem_stretchBoundary_inl δΩ L x).mp (hz ▸ z.2)⟩
    | .inr _ => False.elim (notMem_stretchBoundary_inr _ _ _ (hz ▸ z.2))
  invFun x := ⟨.inl x.1, (mem_stretchBoundary_inl δΩ L x.1).mpr x.2⟩
  left_inv := fun ⟨z, hz⟩ ↦ by
    cases z with | inl _ => rfl | inr _ => exact False.elim (notMem_stretchBoundary_inr _ _ _ hz)
  right_inv _ := rfl
/-- Stretching an edge preserves degrees at all original vertices. -/
theorem degree_stretchEdge_inl [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) (L : ℕ) (x : V) :
    (stretchEdge G u v L).degree (.inl x) = G.degree x := by
  have huv : u ≠ v := hadj.ne
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hL : L ≤ 1
  · refine (card_bij (fun y _ ↦ (Sum.inl y : V ⊕ Fin (L - 1)))
      (fun y hy ↦ (mem_neighborFinset _ _ _).mpr
        ((stretchEdge_adj_inl_inl_of_le G u v hL x y).mpr ((G.mem_neighborFinset x y).mp hy)))
      (fun _ _ _ _ h ↦ Sum.inl.inj h) fun a ha ↦ ?_).symm
    cases a with
    | inl y => rw [mem_neighborFinset, stretchEdge_adj_inl_inl_of_le G u v hL] at ha
               exact ⟨y, (G.mem_neighborFinset x y).mpr ha, rfl⟩
    | inr i => exact absurd i.2 (by omega)
  · have hL2 : 2 ≤ L := by omega
    let φ : V → V ⊕ Fin (L - 1) := fun y ↦ if x = u ∧ y = v then .inr ⟨0, by omega⟩
      else if x = v ∧ y = u then .inr ⟨L - 2, by omega⟩ else .inl y
    have hite : ∀ {p : V} {i : Fin (L - 1)} {a b : V},
        (if a = p then Sum.inr i else .inl a) = (if b = p then .inr i else .inl b) → a = b := by
      intro p _ a b heq; by_cases ha : a = p <;> by_cases hb : b = p <;>
        [exact ha.trans hb.symm; (rw [ite_eq_left ha, ite_eq_right hb] at heq; cases heq);
         (rw [ite_eq_right ha, ite_eq_left hb] at heq; cases heq);
         (rw [ite_eq_right ha, ite_eq_right hb] at heq; exact Sum.inl.inj heq)]
    refine (card_bij (fun y _ ↦ φ y) ?_ (fun y₁ _ y₂ _ h ↦ ?_) ?_).symm
    · intro y hy; rw [mem_neighborFinset] at hy ⊢; dsimp only [φ]; split_ifs with h1 h2
      · simp [h1.1]
      · simp [h2.1, show L - 2 + 1 = L - 1 by omega]
      · exact (stretchEdge_adj_inl_inl_of_two_le G u v hL2 x y).mpr ⟨hy, fun he ↦
          (Sym2.eq_iff.mp he).elim h1 h2⟩
    · by_cases hxu : x = u
      · exact hite (by simpa only [φ, hxu, huv, false_and, ↓reduceIte, true_and] using h)
      · by_cases hxv : x = v
        · exact hite (by simpa only [φ, hxv, huv.symm, false_and, ↓reduceIte, true_and] using h)
        · exact Sum.inl.inj (by simpa only [φ, hxu, hxv, false_and, ↓reduceIte] using h)
    · intro a ha; rw [mem_neighborFinset] at ha; cases a with
      | inl y =>
        rw [stretchEdge_adj_inl_inl_of_two_le G u v hL2] at ha
        exact ⟨y, (G.mem_neighborFinset x y).mpr ha.1, by simp [φ,
          show ¬ (x = u ∧ y = v) from fun h ↦ ha.2 (by rw [h.1, h.2]),
          show ¬ (x = v ∧ y = u) from fun h ↦ ha.2 (by rw [h.1, h.2, Sym2.eq_swap])]⟩
      | inr i =>
        rcases (stretchEdge_adj_inl_inr _ _ _ _ _ _).mp ha with ⟨hx, hi0⟩ | ⟨hx, hiL⟩
        · exact ⟨v, (G.mem_neighborFinset x v).mpr (hx ▸ hadj), by simp [φ, hx, Fin.ext_iff, hi0]⟩
        · exact ⟨u, (G.mem_neighborFinset x u).mpr (hx ▸ hadj.symm),
            by simp [φ, hx, huv.symm, Fin.ext_iff]; omega⟩
/-- Every new subdivision vertex `Sum.inr i` in `stretchEdge G u v L` has degree `2`. -/
theorem degree_stretchEdge_inr [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) {L : ℕ} (i : Fin (L - 1)) :
    (stretchEdge G u v L).degree (.inr i) = 2 := by
  have huv : u ≠ v := hadj.ne
  have hL2 : 2 ≤ L := by have := i.2; omega
  rw [← card_neighborFinset_eq_degree]
  by_cases h1 : i.1 = 0 <;> by_cases h2 : i.1 + 1 = L - 1
  · have hLeq : L = 2 := by omega
    subst hLeq; rw [show (stretchEdge G u v 2).neighborFinset (.inr i) = {.inl u, .inl v} by
      ext b; rw [mem_neighborFinset, mem_insert, mem_singleton]; cases b with
      | inl _ => rw [stretchEdge_adj_inr_inl]; simp
      | inr j => have := j.2; rw [stretchEdge_adj_inr_inr]
                 simp only [reduceCtorEq, or_self, iff_false]; rintro (h | h) <;> omega,
      card_pair (fun h ↦ huv (Sum.inl.inj h))]
  · rw [show (stretchEdge G u v L).neighborFinset (.inr i) = {.inl u, .inr ⟨i.1 + 1, by omega⟩} by
      ext b; rw [mem_neighborFinset, mem_insert, mem_singleton]; cases b with
      | inl _ => rw [stretchEdge_adj_inr_inl]; simp [h1, show 1 ≠ L - 1 by omega]
      | inr _ => simp only [stretchEdge_adj_inr_inr, reduceCtorEq, Sum.inr.injEq, Fin.ext_iff,
          false_or]; omega, card_pair (by simp)]
  · rw [show (stretchEdge G u v L).neighborFinset (.inr i) = {.inr ⟨i.1 - 1, by omega⟩, .inl v} by
      ext b; rw [mem_neighborFinset, mem_insert, mem_singleton]; cases b with
      | inl _ => simp [h1, h2]
      | inr _ => simp only [stretchEdge_adj_inr_inr, reduceCtorEq, Sum.inr.injEq, Fin.ext_iff,
          or_false]; omega, card_pair (by simp)]
  · rw [show (stretchEdge G u v L).neighborFinset (.inr i) =
        {.inr ⟨i.1 - 1, by omega⟩, .inr ⟨i.1 + 1, by omega⟩} by
      ext b; rw [mem_neighborFinset, mem_insert, mem_singleton]; cases b with
      | inl _ => simp [h1, h2]
      | inr _ => simp only [stretchEdge_adj_inr_inr, Sum.inr.injEq, Fin.ext_iff]; omega,
      card_pair (fun h ↦ by have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; omega)]
/-- The leaf set of `stretchEdge G u v L` coincides with `stretchBoundary G.leafFinset L`. -/
theorem leafFinset_stretchEdge [Fintype V] {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (L : ℕ) : (stretchEdge G u v L).leafFinset = stretchBoundary G.leafFinset L := by
  classical
  ext z; cases z with
  | inl x => simp only [mem_leafFinset, isLeaf_iff_degree_eq_one,
      degree_stretchEdge_inl hadj L x, mem_stretchBoundary_inl]
  | inr i =>
    have := degree_stretchEdge_inr hadj i
    simp only [mem_leafFinset, isLeaf_iff_degree_eq_one, notMem_stretchBoundary_inr, iff_false]
    omega
private lemma card_edgeSet_eq {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card G.edgeSet = #G.edgeFinset := by
  rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset]
/-- Stretching an edge of a finite tree yields a tree. -/
theorem isTree_stretchEdge {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) (L : ℕ) : (stretchEdge T u v L).IsTree := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isTree_iff_connected_and_card]; refine ⟨stretchEdge_connected hT.connected u v L, ?_⟩
  have hcardT : Nat.card T.edgeSet + 1 = Nat.card V := (isTree_iff_connected_and_card.mp hT).2
  have hsum : 2 * #(stretchEdge T u v L).edgeFinset = 2 * (#T.edgeFinset + (L - 1)) := by
    rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type,
      sum_congr rfl (fun x _ ↦ degree_stretchEdge_inl hadj L x),
      sum_congr rfl (fun i _ ↦ degree_stretchEdge_inr hadj i), sum_degrees_eq_twice_card_edges]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  rw [card_edgeSet_eq T, Nat.card_eq_fintype_card] at hcardT
  rw [card_edgeSet_eq (stretchEdge T u v L), Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin]; omega
end EdgeStretch

section EnergyAndMonotonicity
variable {V : Type*}
/-- Linearly interpolated extension of `f : V → ℝ` to `V ⊕ Fin (L - 1)` along `(u, v)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stretchLinearExt (f : V → ℝ) (u v : V) (L : ℕ) :
    V ⊕ Fin (L - 1) → ℝ
  | .inl x => f x | .inr i => pathLinearInterp (f u) (f v) L ⟨i.1 + 1, by omega⟩
@[simp] theorem stretchLinearExt_inl (f : V → ℝ) (u v : V) (L : ℕ) (x : V) :
    stretchLinearExt f u v L (.inl x) = f x := rfl
@[simp] theorem stretchLinearExt_inr (f : V → ℝ) (u v : V) (L : ℕ) (i : Fin (L - 1)) :
    stretchLinearExt f u v L (.inr i) = pathLinearInterp (f u) (f v) L ⟨i.1 + 1, by omega⟩ := rfl
private lemma sum_pair_ite {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (k : α → β → ℝ) :
    (∑ x : α, ∑ y : β, if x = a ∧ y = b then k x y else 0) = k a b := by
  rw [sum_eq_single a (fun x _ hx ↦ sum_eq_zero fun _ _ ↦ by simp [hx]) (by simp),
    sum_eq_single b (fun _ _ hy ↦ by simp [hy]) (by simp)]; simp
/-- Dirichlet energy of `stretchLinearExt f u v L` on `stretchEdge G u v L` (`thm:stretch`). -/
theorem edgeDirichletEnergy_stretchLinearExt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) {L : ℕ} (hL : 1 ≤ L) (f : V → ℝ) :
    (stretchEdge G u v L).edgeDirichletEnergy (stretchLinearExt f u v L) =
      G.edgeDirichletEnergy f - (1 - 1 / (L : ℝ)) * (f u - f v) ^ 2 := by
  have huv : u ≠ v := hadj.ne
  let F := stretchLinearExt f u v L
  by_cases hL1 : L ≤ 1
  · have hLeq : L = 1 := by omega
    have hu0 : (univ : Finset (Fin (L - 1))) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i _ ↦ absurd i.2 (by omega)
    rw [edgeDirichletEnergy_def, show (∑ a : V ⊕ Fin (L - 1), ∑ b : V ⊕ Fin (L - 1),
        if (stretchEdge G u v L).Adj a b then (F a - F b) ^ 2 else 0) =
        ∑ x : V, ∑ y : V, if G.Adj x y then (f x - f y) ^ 2 else 0 by
      rw [Fintype.sum_sum_type, hu0, sum_empty, add_zero]; refine sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_sum_type, hu0, sum_empty, add_zero]
      exact sum_congr rfl fun y _ ↦ by simp [F, hL1], ← edgeDirichletEnergy_def, hLeq]; norm_num
  · have hL2 : 2 ≤ L := by omega
    have hL0 : (L : ℝ) ≠ 0 := by positivity
    let c : ℝ := (f u - f v) ^ 2 / (L : ℝ) ^ 2
    let i0 : Fin (L - 1) := ⟨0, by omega⟩; let iL : Fin (L - 1) := ⟨L - 2, by omega⟩
    have hd0 : (f u - F (.inr i0)) ^ 2 = c := by
      simp only [F, stretchLinearExt_inr, pathLinearInterp, i0, c]; field_simp [hL0]; ring
    have hdL : (f v - F (.inr iL)) ^ 2 = c := by
      have hc : ((L - 2 + 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [show L - 2 + 1 = L - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      simp only [F, stretchLinearExt_inr, pathLinearInterp, iL, hc, c]; field_simp [hL0]; ring
    have hds : ∀ i j : Fin (L - 1), i.1 + 1 = j.1 → (F (.inr i) - F (.inr j)) ^ 2 = c := by
      intro i j hij; have hc : (j.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast hij.symm
      simp only [F, stretchLinearExt_inr, pathLinearInterp, Nat.cast_add, Nat.cast_one, hc, c]
      field_simp [hL0]; ring
    have h1 : ∑ x : V, ∑ y : V,
        (if (stretchEdge G u v L).Adj (.inl x) (.inl y) then (f x - f y) ^ 2 else 0) =
        2 * G.edgeDirichletEnergy f - 2 * (f u - f v) ^ 2 := by
      have hsp : ∀ x y : V, (if G.Adj x y ∧ s(x, y) ≠ s(u, v) then (f x - f y) ^ 2 else 0) +
          ((if x = u ∧ y = v then (f x - f y) ^ 2 else 0) +
            (if x = v ∧ y = u then (f x - f y) ^ 2 else 0)) =
          if G.Adj x y then (f x - f y) ^ 2 else 0 := fun x y ↦ by
        by_cases h1' : x = u ∧ y = v
        · simp [h1', huv, huv.symm, hadj]
        · by_cases h2' : x = v ∧ y = u
          · simp [h2', huv, huv.symm, hadj.symm, Sym2.eq_swap]
          · simp [h1', h2', show s(x, y) ≠ s(u, v) from fun hs ↦ (Sym2.eq_iff.mp hs).elim h1' h2']
      have heq : (∑ x : V, ∑ y : V,
          (if (stretchEdge G u v L).Adj (.inl x) (.inl y) then (f x - f y) ^ 2 else 0)) +
          ((f u - f v) ^ 2 + (f v - f u) ^ 2) = 2 * G.edgeDirichletEnergy f := by
        rw [← sum_pair_ite u v (fun x y : V ↦ (f x - f y) ^ 2),
          ← sum_pair_ite v u (fun x y : V ↦ (f x - f y) ^ 2)]
        simp_rw [← sum_add_distrib, stretchEdge_adj_inl_inl_of_two_le G u v hL2, hsp,
          edgeDirichletEnergy_def]; ring
      linarith [show (f v - f u) ^ 2 = (f u - f v) ^ 2 by ring]
    have h2 : ∑ x : V, ∑ i : Fin (L - 1),
        (if (stretchEdge G u v L).Adj (.inl x) (.inr i) then (f x - F (.inr i)) ^ 2 else 0) =
        2 * c := by
      have hsp : ∀ (x : V) (i : Fin (L - 1)),
          (if (x = u ∧ i.1 = 0) ∨ (x = v ∧ i.1 + 1 = L - 1) then (f x - F (.inr i)) ^ 2 else 0) =
          (if x = u ∧ i = i0 then c else 0) + (if x = v ∧ i = iL then c else 0) := fun x i ↦ by
        have hc0 : i.1 = 0 ↔ i = i0 := ⟨fun hi ↦ Fin.ext hi, fun h ↦ by rw [h]⟩
        have hcL : i.1 + 1 = L - 1 ↔ i = iL :=
          ⟨fun _ ↦ Fin.ext (by have := i.2; dsimp [iL]; omega),
           fun h ↦ by rw [h]; dsimp [iL]; omega⟩
        simp only [hc0, hcL]; by_cases hu' : x = u ∧ i = i0
        · simp [hu', huv, hd0]
        · by_cases hv' : x = v ∧ i = iL <;> [simp [hv', huv.symm, hdL]; simp [hu', hv']]
      simp_rw [stretchEdge_adj_inl_inr, hsp, sum_add_distrib]
      rw [sum_pair_ite u i0 (fun _ _ ↦ c), sum_pair_ite v iL (fun _ _ ↦ c)]; ring
    have h3 : ∑ i : Fin (L - 1), ∑ y : V,
        (if (stretchEdge G u v L).Adj (.inr i) (.inl y) then (F (.inr i) - f y) ^ 2 else 0) =
        2 * c := by
      rw [sum_comm]; simp_rw [show ∀ (y : V) (i : Fin (L - 1)),
          (if (stretchEdge G u v L).Adj (.inr i) (.inl y) then (F (.inr i) - f y) ^ 2 else 0) =
          if (stretchEdge G u v L).Adj (.inl y) (.inr i) then (f y - F (.inr i)) ^ 2 else 0 from
        fun _ _ ↦ by simp only [stretchEdge_adj_inr_inl, stretchEdge_adj_inl_inr]; split_ifs <;>
          ring]; exact h2
    have h4 : ∑ i : Fin (L - 1), ∑ j : Fin (L - 1),
        (if (stretchEdge G u v L).Adj (.inr i) (.inr j) then (F (.inr i) - F (.inr j)) ^ 2 else 0) =
        2 * ((L - 2 : ℕ) : ℝ) * c := by
      have hsp : ∀ i j : Fin (L - 1),
          (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (F (.inr i) - F (.inr j)) ^ 2 else 0) =
          (if i.1 + 1 = j.1 then c else 0) + (if j.1 + 1 = i.1 then c else 0) := fun i j ↦ by
        by_cases h1' : i.1 + 1 = j.1
        · simp [h1', show j.1 + 1 ≠ i.1 by omega, hds i j h1']
        · by_cases h2' : j.1 + 1 = i.1
          · simp [h1', h2', show (F (.inr i) - F (.inr j)) ^ 2 = c by rw [← hds j i h2']; ring]
          · simp [h1', h2']
      simp_rw [stretchEdge_adj_inr_inr, hsp, sum_add_distrib]
      rw [sum_comm (s := univ) (t := univ)
        (f := fun (i j : Fin (L - 1)) ↦ if j.1 + 1 = i.1 then c else 0), ← two_mul,
        ← Fintype.sum_prod_type', ← sum_filter, sum_const, nsmul_eq_mul,
        show #(univ.filter fun p : Fin (L - 1) × Fin (L - 1) ↦ p.1.1 + 1 = p.2.1) = L - 2 by
          rw [← Fintype.card_fin (L - 2), ← card_univ]; symm
          refine card_bij (fun (i : Fin (L - 2)) _ ↦ ((⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) :
              Fin (L - 1) × Fin (L - 1))) (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, rfl⟩)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun (p : Fin (L - 1) × Fin (L - 1)) ↦ p.1.1) h))
            fun ⟨i, j⟩ hp ↦ ?_
          have hij : i.1 + 1 = j.1 := (mem_filter.mp hp).2
          have := j.2
          exact ⟨⟨i.1, by omega⟩, mem_univ _, by ext <;> [rfl; exact hij]⟩]; ring
    have htot : ∑ a : V ⊕ Fin (L - 1), ∑ b : V ⊕ Fin (L - 1),
        (if (stretchEdge G u v L).Adj a b then (F a - F b) ^ 2 else 0) =
        2 * G.edgeDirichletEnergy f - 2 * (f u - f v) ^ 2 + 4 * c + 2 * ((L - 2 : ℕ) : ℝ) * c := by
      rw [Fintype.sum_sum_type]; simp_rw [Fintype.sum_sum_type]
      simp only [F, stretchLinearExt_inl] at h1 ⊢; rw [sum_add_distrib, sum_add_distrib, h1]
      dsimp only [F] at h2 h3 h4; rw [h2, h3, h4]; ring
    rw [edgeDirichletEnergy_def, htot, show ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 by
      rw [Nat.cast_sub hL2]; norm_num]
    dsimp only [F, c]; field_simp [hL0]; ring
/-- `stretchLinearExt` never increases Dirichlet energy (`thm:stretch`). -/
theorem edgeDirichletEnergy_stretchLinearExt_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) {L : ℕ} (hL : 1 ≤ L) (f : V → ℝ) :
    (stretchEdge G u v L).edgeDirichletEnergy (stretchLinearExt f u v L) ≤
      G.edgeDirichletEnergy f := by
  rw [edgeDirichletEnergy_stretchLinearExt hadj hL]
  have h1L : (1 : ℝ) / (L : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hL) (by positivity)
  linarith [mul_nonneg (sub_nonneg.mpr h1L) (sq_nonneg (f u - f v))]
/-- Quantitative Dirichlet-to-Neumann Loewner comparison under `L`-stretching (`thm:stretch`). -/
theorem dtnMatrix_stretchEdge_dotProduct_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δΩ : Finset V} (hconn : G.Connected) (hne : δΩ.Nonempty)
    {u v : V} (hadj : G.Adj u v) {L : ℕ} (hL : 1 ≤ L) (g : {x : V // x ∈ δΩ} → ℝ) :
    (g ∘ stretchBoundaryEquiv δΩ L) ⬝ᵥ
      (dtnMatrix (stretchEdge G u v L) (stretchBoundary δΩ L) *ᵥ
        (g ∘ stretchBoundaryEquiv δΩ L)) ≤
      g ⬝ᵥ (dtnMatrix G δΩ *ᵥ g) -
        (1 - 1 / (L : ℝ)) * (harmonicExt G δΩ g u - harmonicExt G δΩ g v) ^ 2 := by
  have hconn' := stretchEdge_connected hconn u v L
  have hne' : (stretchBoundary δΩ L).Nonempty := (stretchBoundary_nonempty_iff δΩ L).mpr hne
  let g' := g ∘ stretchBoundaryEquiv δΩ L; let f := harmonicExt G δΩ g
  have hbnd : ∀ z (hz : z ∈ stretchBoundary δΩ L), stretchLinearExt f u v L z = g' ⟨z, hz⟩ := by
    intro z hz; cases z with
    | inl x => simp [g', f, stretchBoundaryEquiv, (mem_stretchBoundary_inl δΩ L x).mp hz]
    | inr _ => exact False.elim (notMem_stretchBoundary_inr _ _ _ hz)
  calc g' ⬝ᵥ (dtnMatrix (stretchEdge G u v L) (stretchBoundary δΩ L) *ᵥ g')
      = (stretchEdge G u v L).edgeDirichletEnergy
          (harmonicExt (stretchEdge G u v L) (stretchBoundary δΩ L) g') :=
        dotProduct_dtnMatrix_mulVec hconn' hne' g'
    _ ≤ (stretchEdge G u v L).edgeDirichletEnergy (stretchLinearExt f u v L) :=
        edgeDirichletEnergy_harmonicExt_le hconn' hne' g' (stretchLinearExt f u v L) hbnd
    _ = g ⬝ᵥ (dtnMatrix G δΩ *ᵥ g) - (1 - 1 / (L : ℝ)) * (f u - f v) ^ 2 := by
        rw [edgeDirichletEnergy_stretchLinearExt hadj hL f, dotProduct_dtnMatrix_mulVec hconn hne g]
/-- **Theorem `thm:stretch` (`final2.tex:216-222, 439-450`)**: `L`-stretching a single edge never
increases any Steklov eigenvalue (`1 ≤ k ≤ #δΩ`). -/
theorem steklovEigenvalue_stretchEdge_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δΩ : Finset V) {u v : V} (hadj : G.Adj u v) {L : ℕ} (hL : 1 ≤ L)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ #δΩ) :
    (stretchEdge G u v L).steklovEigenvalue (stretchBoundary δΩ L) k ≤
      G.steklovEigenvalue δΩ k := by
  let G' := stretchEdge G u v L; let δΩ' := stretchBoundary δΩ L
  let T : (V → ℝ) →ₗ[ℝ] (V ⊕ Fin (L - 1) → ℝ) :=
    { toFun f := stretchLinearExt f u v L
      map_add' _ _ := by ext z; cases z <;> simp [pathLinearInterp]; ring
      map_smul' _ _ := by ext z; cases z <;> simp [pathLinearInterp]; ring }
  have hTinj : Function.Injective T := fun _ _ h ↦ funext fun x ↦ congrFun h (.inl x)
  rw [steklovEigenvalue_def, steklovEigenvalue_def]
  refine csInf_le_csInf (G'.bddBelow_steklovUpperBounds δΩ' hk1)
    (G.steklovUpperBounds_nonempty hk2) fun r hr ↦ ?_
  rw [mem_steklovUpperBounds_iff] at hr ⊢; rcases hr with ⟨W, hWdim, hWinj, hWbd⟩
  refine ⟨W.map T, by rw [← (Submodule.equivMapOfInjective T hTinj W).finrank_eq, hWdim],
    fun g hg h0 ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hg
    have hf0 : f = 0 := hWinj f hfW fun x hx ↦ by
      simpa [T] using h0 (.inl x) ((mem_stretchBoundary_inl δΩ L x).mpr hx)
    simp [hf0]
  · obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hg
    rw [show boundaryNormSq δΩ' (T f) = boundaryNormSq δΩ f by
      simp only [boundaryNormSq_def, δΩ', stretchBoundary, sum_map,
        Function.Embedding.inl_apply, T, LinearMap.coe_mk, AddHom.coe_mk, stretchLinearExt_inl]]
    exact (edgeDirichletEnergy_stretchLinearExt_le hadj hL f).trans (hWbd f hfW)
end EnergyAndMonotonicity

section StrictDecrease
private lemma loewner_strict_decrease {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A - B).PosSemidef)
    {k : ℕ} (hk2 : 2 ≤ k) (hk_lt : k - 1 < Fintype.card ι)
    (hgap : hA.eigenvaluesInc ⟨k - 2, by omega⟩ < hA.eigenvaluesInc ⟨k - 1, hk_lt⟩)
    {g : ι → ℝ} (hg_ne : g ≠ 0) (hg_eig : A *ᵥ g = hA.eigenvaluesInc ⟨k - 1, hk_lt⟩ • g)
    (hDg : 0 < g ⬝ᵥ ((A - B) *ᵥ g)) :
    hB.eigenvaluesInc ⟨k - 1, hk_lt⟩ < hA.eigenvaluesInc ⟨k - 1, hk_lt⟩ := by
  let hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let hTA := isSymmetric_toEuclideanLin_iff.mpr hA
  let hTBneg := isSymmetric_toEuclideanLin_iff.mpr hB.neg
  let idxM1 : Fin (Fintype.card ι) := ⟨k - 1, hk_lt⟩
  let idxM2 : Fin (Fintype.card ι) := ⟨k - 2, by omega⟩
  let lam_prev := hA.eigenvaluesInc idxM2; let lam_k := hA.eigenvaluesInc idxM1
  let s : Set (Fin (Fintype.card ι)) := ↑(Ici idxM2.rev)
  let V₀ : Submodule ℝ (EuclideanSpace ℝ ι) := (hTA.eigenvectorBasis hn).spanIndices s
  let ge : EuclideanSpace ℝ ι := WithLp.toLp 2 g
  have hge_ne : ge ≠ 0 := fun h ↦ hg_ne (by simpa [ge] using congrArg (WithLp.ofLp) h)
  have hTA_ge : A.toEuclideanLin ge = lam_k • ge :=
    WithLp.ofLp_injective 2 (by simpa [ge, Matrix.toLpLin_apply] using hg_eig)
  have hge_pos : 0 < ‖ge‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hge_ne)
  have hV₀_bd : ∀ y ∈ V₀, RCLike.re ⟪A.toEuclideanLin y, y⟫ ≤ lam_prev * ‖y‖ ^ 2 := fun _ hy ↦
    hTA.re_inner_apply_self_le_of_mem_spanIndices hn (fun i hi ↦ by
      have hle : idxM2.rev ≤ i := mem_Ici.mp hi
      exact hTA.eigenvalues_antitone hn hle) hy
  have hge_orth : ∀ y ∈ V₀, ⟪ge, y⟫ = 0 := by
    have hge_b : ∀ i ∈ s, ⟪ge, hTA.eigenvectorBasis hn i⟫ = 0 := fun i hi ↦ by
      have h1 : ⟪A.toEuclideanLin ge, hTA.eigenvectorBasis hn i⟫ =
          lam_k * ⟪ge, hTA.eigenvectorBasis hn i⟫ := by
        rw [hTA_ge, real_inner_smul_left]
      have h2 : ⟪A.toEuclideanLin ge, hTA.eigenvectorBasis hn i⟫ =
          hTA.eigenvalues hn i * ⟪ge, hTA.eigenvectorBasis hn i⟫ := by
        rw [hTA ge _, hTA.apply_eigenvectorBasis hn i]; simpa using real_inner_smul_right _ _ _
      have hsub : (lam_k - hTA.eigenvalues hn i) * ⟪ge, hTA.eigenvectorBasis hn i⟫ = 0 := by
        linarith
      have hle : hTA.eigenvalues hn i ≤ lam_prev :=
        hTA.eigenvalues_antitone hn (mem_Ici.mp hi)
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hle.trans_lt hgap).ne')
    intro y hy; dsimp only [V₀] at hy; rw [(hTA.eigenvectorBasis hn).spanIndices_eq_span s] at hy
    refine Submodule.span_induction (fun z ⟨i, hi, hzi⟩ ↦ hzi ▸ hge_b i hi) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hy
  let V : Submodule ℝ (EuclideanSpace ℝ ι) := V₀ ⊔ Submodule.span ℝ {ge}
  have hV_dim : Module.finrank ℝ V = k := by
    have hdisj : Disjoint V₀ (Submodule.span ℝ {ge}) :=
      Submodule.disjoint_def.mpr fun y hyV hyS ↦ by
        rcases Submodule.mem_span_singleton.mp hyS with ⟨c, rfl⟩; by_cases hc : c = 0
        · simp [hc]
        · have h0 := hge_orth ge (by simpa [inv_smul_smul₀ hc] using V₀.smul_mem c⁻¹ hyV)
          rw [real_inner_self_eq_norm_sq] at h0; linarith
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V₀ (Submodule.span ℝ {ge})
    rw [hdisj.eq_bot, finrank_bot, add_zero, (hTA.eigenvectorBasis hn).finrank_spanIndices,
      Fin.card_Ici, finrank_span_singleton hge_ne] at hdim
    simp only [Fin.val_rev, idxM2] at hdim
    change Module.finrank ℝ V = _ at hdim; omega
  obtain ⟨u, huV, hu1, hule⟩ := hTBneg.exists_unit_vector_re_inner_le_eigenvalue hn idxM1 V
    (by rw [hV_dim]; dsimp [idxM1]; omega)
  have hBu : hB.eigenvaluesInc idxM1 ≤ ⟪B.toEuclideanLin u, u⟫ := by
    have hneg_ev := hB.eigenvaluesInc_neg idxM1.rev
    rw [Fin.rev_rev, IsHermitian.eigenvaluesInc_def, Fin.rev_rev] at hneg_ev
    have hlin : (-B).toEuclideanLin u = -(B.toEuclideanLin u) := by
      ext i; simp [Matrix.toLpLin_apply]
    rw [hlin, inner_neg_left, RCLike.re_to_real] at hule
    linarith [show hB.neg.eigenvalues₀ idxM1 = hTBneg.eigenvalues hn idxM1 from rfl]
  have hquad : ∀ y : EuclideanSpace ℝ ι, ⟪A.toEuclideanLin y, y⟫ - ⟪B.toEuclideanLin y, y⟫ =
      y.ofLp ⬝ᵥ ((A - B) *ᵥ y.ofLp) := fun y ↦ by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
      dotProduct, sub_mulVec, Pi.sub_apply, ← sum_sub_distrib]; congr 1; ext i; ring
  have hAB_u : 0 ≤ ⟪A.toEuclideanLin u, u⟫ - ⟪B.toEuclideanLin u, u⟫ := by
    rw [hquad]; simpa [star_trivial] using hAB.dotProduct_mulVec_nonneg u.ofLp
  rcases Submodule.mem_sup.mp huV with ⟨y₀, hy₀V, _, hc_mem, rfl⟩
  rcases Submodule.mem_span_singleton.mp hc_mem with ⟨c, rfl⟩
  have ho : ⟪ge, y₀⟫ = 0 := hge_orth y₀ hy₀V
  have ho' : ⟪y₀, ge⟫ = 0 := by rwa [real_inner_comm]
  have hnorm : 1 = ‖y₀‖ ^ 2 + c ^ 2 * ‖ge‖ ^ 2 := by
    have h1 : ‖y₀ + c • ge‖ ^ 2 = 1 := by rw [hu1, one_pow]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      ho, ho', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    linarith
  have hAu : ⟪A.toEuclideanLin (y₀ + c • ge), y₀ + c • ge⟫ =
      ⟪A.toEuclideanLin y₀, y₀⟫ + c ^ 2 * lam_k * ‖ge‖ ^ 2 := by
    have hs1 : ⟪A.toEuclideanLin (c • ge), y₀⟫ = 0 := by
      rw [map_smul, hTA_ge, smul_smul, real_inner_smul_left, ho, mul_zero]
    have hs2 : ⟪A.toEuclideanLin y₀, c • ge⟫ = 0 := by
      rw [show ⟪A.toEuclideanLin y₀, c • ge⟫ = ⟪y₀, A.toEuclideanLin (c • ge)⟫ from
        hTA y₀ (c • ge), real_inner_comm, hs1]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hs1, hs2, map_smul, hTA_ge,
      smul_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  by_cases hy₀ : y₀ = 0
  · subst hy₀; simp only [zero_add, map_zero, inner_zero_left, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hBu hAB_u hnorm hAu hquad
    have hc2 : c ^ 2 ≠ 0 := fun h ↦ by rw [h, zero_mul] at hnorm; norm_num at hnorm
    have hpos : 0 < ⟪A.toEuclideanLin (c • ge), c • ge⟫ - ⟪B.toEuclideanLin (c • ge), c • ge⟫ := by
      rw [hquad (c • ge), show (c • ge).ofLp = c • g from rfl, mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
      exact mul_pos ((sq_nonneg c).lt_of_ne' hc2) hDg
    have hlk : c ^ 2 * lam_k * ‖ge‖ ^ 2 = lam_k := by
      calc c ^ 2 * lam_k * ‖ge‖ ^ 2 = lam_k * (c ^ 2 * ‖ge‖ ^ 2) := by ring
        _ = lam_k := by rw [← hnorm, mul_one]
    linarith
  · have hy₀_pos : 0 < ‖y₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy₀)
    have hlt₀ : ⟪A.toEuclideanLin y₀, y₀⟫ < lam_k * ‖y₀‖ ^ 2 := by
      have hbd := hV₀_bd y₀ hy₀V; rw [RCLike.re_to_real] at hbd
      exact hbd.trans_lt (mul_lt_mul_of_pos_right hgap hy₀_pos)
    have hlk : lam_k * ‖y₀‖ ^ 2 + c ^ 2 * lam_k * ‖ge‖ ^ 2 = lam_k := by
      calc lam_k * ‖y₀‖ ^ 2 + c ^ 2 * lam_k * ‖ge‖ ^ 2 =
          lam_k * (‖y₀‖ ^ 2 + c ^ 2 * ‖ge‖ ^ 2) := by ring
        _ = lam_k := by rw [← hnorm, mul_one]
    linarith
/-- **Proposition `prop:strict` (`final2.tex:460-476`)**: for a finite connected graph `G`, if
`λ_k(G, δΩ) > λ_{k-1}(G, δΩ)` (`2 ≤ k ≤ #δΩ`) and a Steklov eigenfunction `φ_k` for `λ_k` satisfies
`φ_k u ≠ φ_k v`, then `L`-stretching `{u, v}` with `L ≥ 2` strictly decreases the `k`-th Steklov
eigenvalue. -/
theorem steklovEigenvalue_stretchEdge_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δΩ : Finset V}
    (hconn : G.Connected) {u v : V} (hadj : G.Adj u v)
    {L : ℕ} (hL : 2 ≤ L) {k : ℕ} (hk2 : 2 ≤ k) (hkB : k ≤ #δΩ)
    (hgap : G.steklovEigenvalue δΩ (k - 1) < G.steklovEigenvalue δΩ k)
    {φ_k : V → ℝ} (hφ : G.IsSteklovEigenfunction δΩ (G.steklovEigenvalue δΩ k) φ_k)
    (hφ_ne : φ_k u ≠ φ_k v) :
    (stretchEdge G u v L).steklovEigenvalue (stretchBoundary δΩ L) k <
      G.steklovEigenvalue δΩ k := by
  have hne : δΩ.Nonempty := card_pos.mp (by omega)
  let B := {x : V // x ∈ δΩ}; let B' := {z : V ⊕ Fin (L - 1) // z ∈ stretchBoundary δΩ L}
  let eB : B' ≃ B := stretchBoundaryEquiv δΩ L
  let Λ := dtnMatrix G δΩ; let ΛL := dtnMatrix (stretchEdge G u v L) (stretchBoundary δΩ L)
  let ΛL_re : Matrix B B ℝ := ΛL.reindex eB eB
  have hΛ : Λ.IsHermitian := isHermitian_dtnMatrix G δΩ
  have hconn' := stretchEdge_connected hconn u v L
  have hne' : (stretchBoundary δΩ L).Nonempty := (stretchBoundary_nonempty_iff δΩ L).mpr hne
  have hΛL := isHermitian_dtnMatrix (stretchEdge G u v L) (stretchBoundary δΩ L)
  have hΛL_re : ΛL_re.IsHermitian := hΛL.reindex eB
  have hcardB : Fintype.card B = #δΩ := Fintype.card_coe δΩ
  have hcardB' : Fintype.card B' = #δΩ := by rw [Fintype.card_congr eB, hcardB]
  have hk_lt : k - 1 < Fintype.card B := by omega
  have hk_lt' : k - 1 < Fintype.card B' := by omega
  have hre_quad : ∀ x : B → ℝ, x ⬝ᵥ (ΛL_re *ᵥ x) = (x ∘ eB) ⬝ᵥ (ΛL *ᵥ (x ∘ eB)) := fun x ↦ by
    simp only [dotProduct, mulVec, ΛL_re, reindex_apply, Function.comp_apply]
    refine (Fintype.sum_equiv eB.symm _ (fun a ↦ x (eB a) * ∑ b : B', ΛL a b * x (eB b))
      fun _ ↦ ?_).trans rfl
    simp only [eB.apply_symm_apply]; congr 1; exact Fintype.sum_equiv eB.symm _ _ fun _ ↦ by simp
  have h1L_pos : 0 < 1 - 1 / (L : ℝ) := by
    have h2L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : 1 / (L : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    linarith
  have hAB_psd : (Λ - ΛL_re).PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (hΛ.sub hΛL_re) fun x ↦ by
      rw [star_trivial, sub_mulVec, dotProduct_sub, hre_quad]
      linarith [dtnMatrix_stretchEdge_dotProduct_le hconn hne hadj (by omega : 1 ≤ L) x,
        mul_nonneg h1L_pos.le (sq_nonneg (harmonicExt G δΩ x u - harmonicExt G δΩ x v))]
  let g : B → ℝ := fun x ↦ φ_k x.1
  have hφ_prop := (isSteklovEigenfunction_iff_dtnMatrix hconn hne _ φ_k).mp hφ
  have hev_k : hΛ.eigenvaluesInc ⟨k - 1, hk_lt⟩ = G.steklovEigenvalue δΩ k := by
    rw [eigenvaluesInc_dtnMatrix_eq_steklovEigenvalue hconn hne]; congr 1; dsimp; omega
  have hev_prev : hΛ.eigenvaluesInc ⟨k - 2, lt_trans (by omega) hk_lt⟩ =
      G.steklovEigenvalue δΩ (k - 1) := by
    rw [eigenvaluesInc_dtnMatrix_eq_steklovEigenvalue hconn hne]; congr 1; dsimp; omega
  have hev_L : hΛL_re.eigenvaluesInc ⟨k - 1, hk_lt⟩ =
      (stretchEdge G u v L).steklovEigenvalue (stretchBoundary δΩ L) k := by
    have h1 := eigenvaluesInc_dtnMatrix_eq_steklovEigenvalue hconn' hne' ⟨k - 1, hk_lt'⟩
    rw [show (⟨k - 1, hk_lt'⟩ : Fin (Fintype.card B')).1 + 1 = k by dsimp; omega] at h1
    rw [← h1, hΛL.eigenvaluesInc_reindex eB ⟨k - 1, hk_lt⟩]; rfl
  rw [← hev_L, ← hev_k]
  refine loewner_strict_decrease hΛ hΛL_re hAB_psd hk2 hk_lt (by linarith) hφ_prop.1
    (hev_k.symm ▸ hφ_prop.2.2) ?_
  rw [sub_mulVec, dotProduct_sub, hre_quad]
  have hloew := dtnMatrix_stretchEdge_dotProduct_le hconn hne hadj (by omega : 1 ≤ L) g
  rw [← hφ_prop.2.1] at hloew
  linarith [mul_pos h1L_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hφ_ne))]
end StrictDecrease

section ContractDegTwo
variable {V : Type*}
/-- Contraction of degree-two vertex `x` with neighbors `u, v`: restricts `T` to `{w // w ≠ x}`
and adds edge `{u, v}`. -/
@[expose, nolint defsWithUnderscore]
def contractDegTwo (T : SimpleGraph V) (x u v : V) : SimpleGraph {w : V // w ≠ x} where
  Adj a b := T.Adj a.1 b.1 ∨ (a ≠ b ∧ ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)))
  symm.symm _ _ h := by
    rcases h with h | ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      [exact Or.inl h.symm; exact Or.inr ⟨hne.symm, Or.inr ⟨h2, h1⟩⟩;
       exact Or.inr ⟨hne.symm, Or.inl ⟨h2, h1⟩⟩]
  loopless.irrefl a h := h.elim (T.loopless.irrefl a.1) fun ⟨hne, _⟩ ↦ hne rfl
@[simp] theorem contractDegTwo_adj (T : SimpleGraph V) (x u v : V) (a b : {w : V // w ≠ x}) :
    (contractDegTwo T x u v).Adj a b ↔
      T.Adj a.1 b.1 ∨ (a ≠ b ∧ ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u))) := Iff.rfl
@[nolint defsWithUnderscore]
instance instDecidableRelContractDegTwoAdj [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (x u v : V) : DecidableRel (contractDegTwo T x u v).Adj := fun a b ↦
  decidable_of_iff _ (contractDegTwo_adj T x u v a b).symm
/-- Extract the two distinct neighbor pairs from a vertex of degree `2`. -/
theorem exists_neighborFinset_eq_pair_of_degree_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} (hdeg : G.degree x = 2) :
    ∃ u v : V, u ≠ v ∧ G.neighborFinset x = {u, v} := by
  rwa [← card_neighborFinset_eq_degree, card_eq_two] at hdeg
private lemma adj_of_pair [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x u v : V} (hN : G.neighborFinset x = {u, v}) : G.Adj x u ∧ G.Adj x v :=
  ⟨(G.mem_neighborFinset x u).mp (by rw [hN]; simp),
   (G.mem_neighborFinset x v).mp (by rw [hN]; simp)⟩
/-- In a tree `T`, any two neighbors `u, v` of a vertex `x` are nonadjacent. -/
theorem not_adj_of_isTree_neighborFinset_eq_pair [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {x u v : V}
    (hN : T.neighborFinset x = {u, v}) : ¬ T.Adj u v := fun hadj ↦ by
  obtain ⟨hxu, hxv⟩ := adj_of_pair hN
  let p₂ : T.Walk x u := Walk.cons hxv (Walk.cons hadj.symm Walk.nil)
  have hp₂ : p₂.IsPath := (Walk.IsPath.of_adj hadj.symm).cons (by simp [hxv.ne, hxu.ne])
  have hlen := congrArg Walk.length ((hT.existsUnique_path x u).unique (Walk.IsPath.of_adj hxu) hp₂)
  simp [p₂, Adj.toWalk] at hlen
/-- `T` is canonically isomorphic to the `2`-stretch of `contractDegTwo T x u v` (`cor:deg2`). -/
@[expose, nolint defsWithUnderscore]
def isoStretchEdgeContractDegTwo [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {x u v : V}
    (hN : T.neighborFinset x = {u, v}) (hux : u ≠ x) (hvx : v ≠ x) :
    T ≃g stretchEdge (contractDegTwo T x u v) ⟨u, hux⟩ ⟨v, hvx⟩ 2 where
  toFun w := if hw : w = x then .inr 0 else .inl ⟨w, hw⟩
  invFun := Sum.elim Subtype.val (fun _ ↦ x)
  left_inv w := by by_cases hw : w = x <;> simp [hw]
  right_inv | .inl a => by simp [a.2] | .inr i => by simp [Fin.eq_zero i]
  map_rel_iff' {w₁ w₂} := by
    have hnadj := not_adj_of_isTree_neighborFinset_eq_pair hT hN
    change (stretchEdge (contractDegTwo T x u v) ⟨u, hux⟩ ⟨v, hvx⟩ 2).Adj
      (if hw : w₁ = x then .inr 0 else .inl ⟨w₁, hw⟩)
      (if hw : w₂ = x then .inr 0 else .inl ⟨w₂, hw⟩) ↔ T.Adj w₁ w₂
    split_ifs with h1 h2 h3
    · simp [h1, h2]
    · rw [h1, ← T.mem_neighborFinset, hN, mem_insert, mem_singleton, stretchEdge_adj_inr_inl]
      simp [Subtype.ext_iff]
    · rw [h3, T.adj_comm w₁ x, ← T.mem_neighborFinset, hN, mem_insert, mem_singleton,
        stretchEdge_adj_inl_inr]; simp [Subtype.ext_iff]
    · rw [stretchEdge_adj_inl_inl_of_two_le _ _ _ (by omega), contractDegTwo_adj]
      refine ⟨?_, fun hadj ↦ ⟨Or.inl hadj, fun hs ↦ ?_⟩⟩
      · rintro ⟨hadj | ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩, hne⟩
        · exact hadj
        · exact False.elim (hne (by
            rw [show (⟨w₁, h1⟩ : {w // w ≠ x}) = ⟨u, hux⟩ from Subtype.ext ha,
              show (⟨w₂, h3⟩ : {w // w ≠ x}) = ⟨v, hvx⟩ from Subtype.ext hb]))
        · exact False.elim (hne (by
            rw [show (⟨w₁, h1⟩ : {w // w ≠ x}) = ⟨v, hvx⟩ from Subtype.ext ha,
              show (⟨w₂, h3⟩ : {w // w ≠ x}) = ⟨u, hux⟩ from Subtype.ext hb, Sym2.eq_swap]))
      · rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : w₁ = u := Subtype.ext_iff.mp ha
          have hb' : w₂ = v := Subtype.ext_iff.mp hb
          exact hnadj (ha' ▸ hb' ▸ hadj)
        · have ha' : w₁ = v := Subtype.ext_iff.mp ha
          have hb' : w₂ = u := Subtype.ext_iff.mp hb
          exact hnadj (ha' ▸ hb' ▸ hadj).symm
private lemma adj_contractDegTwo_uv {T : SimpleGraph V} {x u v : V}
    (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x) :
    (contractDegTwo T x u v).Adj ⟨u, hux⟩ ⟨v, hvx⟩ :=
  (contractDegTwo_adj T x u v ⟨u, hux⟩ ⟨v, hvx⟩).mpr
    (Or.inr ⟨fun h ↦ huv (congrArg Subtype.val h), Or.inl ⟨rfl, rfl⟩⟩)
/-- Contracting a degree-two vertex `x` in a tree `T` preserves every remaining vertex degree. -/
theorem degree_contractDegTwo [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {x u v : V}
    (hN : T.neighborFinset x = {u, v}) (huv : u ≠ v) (a : {w : V // w ≠ x}) :
    (contractDegTwo T x u v).degree a = T.degree a.1 := by
  have hux : u ≠ x := (adj_of_pair hN).1.ne.symm; have hvx : v ≠ x := (adj_of_pair hN).2.ne.symm
  let e := isoStretchEdgeContractDegTwo hT hN hux hvx
  have he : e a.1 = .inl a := by simp [e, isoStretchEdgeContractDegTwo, a.2]
  rw [← e.degree_eq a.1, he, degree_stretchEdge_inl (adj_contractDegTwo_uv huv hux hvx) 2 a]
/-- Contracting an interior degree-two vertex of a tree yields a tree (`cor:deg2`). -/
theorem isTree_contractDegTwo [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {x u v : V}
    (hN : T.neighborFinset x = {u, v}) (huv : u ≠ v) : (contractDegTwo T x u v).IsTree := by
  have hux : u ≠ x := (adj_of_pair hN).1.ne.symm; have hvx : v ≠ x := (adj_of_pair hN).2.ne.symm
  let T' := contractDegTwo T x u v
  let u' : {w : V // w ≠ x} := ⟨u, hux⟩; let v' : {w : V // w ≠ x} := ⟨v, hvx⟩
  have hconnS := (isoStretchEdgeContractDegTwo hT hN hux hvx).connected_iff.mp hT.connected
  let π : {w : V // w ≠ x} ⊕ Fin 1 → {w : V // w ≠ x} := Sum.elim id (fun _ ↦ u')
  have hconn' : T'.Connected := @Connected.mk _ _ (fun a b ↦ by
    obtain ⟨w⟩ := hconnS.preconnected (.inl a) (.inl b)
    suffices ∀ {z₁ z₂}, (stretchEdge T' u' v' 2).Walk z₁ z₂ → T'.Reachable (π z₁) (π z₂) from this w
    intro _ _ q; induction q with
    | nil => exact Reachable.refl _
    | @cons p q _ hpq _ ih =>
      have hpq' : π p = π q ∨ T'.Adj (π p) (π q) := by
        cases p with
        | inl _ => cases q with
          | inl _ =>
            exact Or.inr ((stretchEdge_adj_inl_inl_of_two_le _ _ _ (by omega) _ _).mp hpq).1
          | inr _ =>
            rcases (stretchEdge_adj_inl_inr _ _ _ _ _ _).mp hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              [exact Or.inl rfl; exact Or.inr (adj_contractDegTwo_uv huv hux hvx).symm]
        | inr i => cases q with
          | inl _ =>
            rcases (stretchEdge_adj_inr_inl _ _ _ _ _ _).mp hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              [exact Or.inl rfl; exact Or.inr (adj_contractDegTwo_uv huv hux hvx)]
          | inr j => rw [Fin.eq_zero i, Fin.eq_zero j] at hpq; simp at hpq
      rcases hpq' with heq | hadj' <;> [exact heq ▸ ih; exact hadj'.reachable.trans ih]) ⟨u'⟩
  rw [isTree_iff_connected_and_card]; refine ⟨hconn', ?_⟩
  have hcardT : Nat.card T.edgeSet + 1 = Nat.card V := (isTree_iff_connected_and_card.mp hT).2
  have hdegx : T.degree x = 2 := by rw [← card_neighborFinset_eq_degree, hN, card_pair huv]
  have hsum' : 2 * #T'.edgeFinset + 2 = 2 * #T.edgeFinset := by
    rw [← sum_degrees_eq_twice_card_edges, ← sum_degrees_eq_twice_card_edges,
      sum_congr rfl (fun a _ ↦ degree_contractDegTwo hT hN huv a), ← hdegx,
      ← sum_erase_add univ (fun w ↦ T.degree w) (mem_univ x)]
    congr 1; exact sum_bij (fun a _ ↦ a.1) (fun a _ ↦ mem_erase.mpr ⟨a.2, mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (mem_erase.mp hw).1⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [card_edgeSet_eq T, Nat.card_eq_fintype_card] at hcardT
  rw [card_edgeSet_eq T', Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun w : V ↦ w = x), Fintype.card_subtype_eq x]; omega
/-- The leaf set of `contractDegTwo T x u v` embeds identically onto `T.leafFinset` (`cor:deg2`). -/
theorem leafFinset_contractDegTwo [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {x u v : V}
    (hN : T.neighborFinset x = {u, v}) (huv : u ≠ v) :
    (contractDegTwo T x u v).leafFinset.map ⟨Subtype.val, Subtype.val_injective⟩ =
      T.leafFinset := by
  have hdegx : T.degree x = 2 := by rw [← card_neighborFinset_eq_degree, hN, card_pair huv]
  ext w; simp only [mem_map, mem_leafFinset, isLeaf_iff_degree_eq_one, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨a, ha, hwa⟩ ↦ hwa ▸ degree_contractDegTwo hT hN huv a ▸ ha, fun hw ↦ ?_⟩
  have hwx : w ≠ x := fun h ↦ by rw [h] at hw; omega
  exact ⟨⟨w, hwx⟩, by rwa [degree_contractDegTwo hT hN huv ⟨w, hwx⟩], rfl⟩
/-- Contracting a degree-two interior vertex of a tree preserves the number of leaves. -/
theorem contractDegTwo_card_leafFinset [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {x u v : V}
    (hN : T.neighborFinset x = {u, v}) (huv : u ≠ v) :
    #(contractDegTwo T x u v).leafFinset = #T.leafFinset := by
  rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, leafFinset_contractDegTwo hT hN huv]
/-- Contracting a vertex strictly decreases the vertex count. -/
theorem contractDegTwo_card_lt [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card {w : V // w ≠ x} < Fintype.card V := by
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [Fintype.card_subtype_compl (fun w : V ↦ w = x), Fintype.card_subtype_eq x]; omega
/-- Contracting a degree-two vertex in a tree never increases the maximum degree (`cor:deg2`). -/
theorem contractDegTwo_maxDegree_le [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {x u v : V}
    (hN : T.neighborFinset x = {u, v}) (huv : u ≠ v) {D : ℕ} (hmax : T.maxDegree ≤ D) :
    (contractDegTwo T x u v).maxDegree ≤ D :=
  (contractDegTwo T x u v).maxDegree_le_of_forall_degree_le D fun a ↦
    (degree_contractDegTwo hT hN huv a).symm ▸ (T.degree_le_maxDegree a.1).trans hmax
private lemma steklovUpperBounds_subset_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) {B₁ : Finset V₁} {B₂ : Finset V₂}
    (hB : B₁.map e.toEquiv.toEmbedding = B₂) (k : ℕ) :
    G₁.steklovUpperBounds B₁ k ⊆ G₂.steklovUpperBounds B₂ k := by
  let L : (V₁ → ℝ) ≃ₗ[ℝ] (V₂ → ℝ) :=
    { toFun f y := f (e.symm y), invFun g x := g (e x)
      left_inv f := by ext x; simp, right_inv g := by ext y; simp
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  intro r hr; rw [mem_steklovUpperBounds_iff] at hr ⊢; rcases hr with ⟨W, hWdim, hWinj, hWbd⟩
  refine ⟨W.map L.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hWdim],
    fun g hg h0 ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hg
    have hf0 : f = 0 := hWinj f hfW fun x hx ↦ by
      simpa [L] using h0 (e x) (hB ▸ mem_map.mpr ⟨x, hx, rfl⟩)
    simp [hf0]
  · obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hg
    change G₂.edgeDirichletEnergy (L f) ≤ r * boundaryNormSq B₂ (L f)
    rw [show G₂.edgeDirichletEnergy (L f) = G₁.edgeDirichletEnergy f by
      rw [edgeDirichletEnergy_def, edgeDirichletEnergy_def]; congr 1
      exact Fintype.sum_equiv e.symm _ (fun x ↦ ∑ y : V₁,
        if G₁.Adj x y then (f x - f y) ^ 2 else 0) fun _ ↦
        Fintype.sum_equiv e.symm _ _ fun _ ↦ by simp [L, e.symm.map_adj_iff],
      show boundaryNormSq B₂ (L f) = boundaryNormSq B₁ f by
      rw [← hB, boundaryNormSq_def, boundaryNormSq_def, sum_map]
      exact sum_congr rfl fun _ _ ↦ by simp [L]]; exact hWbd f hfW
private lemma steklovEigenvalue_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) {B₁ : Finset V₁} {B₂ : Finset V₂}
    (hB : B₁.map e.toEquiv.toEmbedding = B₂) (k : ℕ) :
    G₁.steklovEigenvalue B₁ k = G₂.steklovEigenvalue B₂ k := by
  have hB' : B₂.map e.symm.toEquiv.toEmbedding = B₁ := by rw [← hB, Finset.map_map]; ext x; simp
  rw [steklovEigenvalue_def, steklovEigenvalue_def]; congr 1
  exact Set.Subset.antisymm (steklovUpperBounds_subset_of_iso e hB k)
    (steklovUpperBounds_subset_of_iso e.symm hB' k)
/-- **Corollary `cor:deg2` (`final2.tex:224-229, 478-480`)**: contracting an interior degree-two
vertex `x` of a tree `T` does not decrease any Steklov eigenvalue (`1 ≤ k ≤ #T.leafFinset`). -/
theorem steklovEigenvalue_le_contractDegTwo [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {x u v : V}
    (hN : T.neighborFinset x = {u, v}) (huv : u ≠ v) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ #T.leafFinset) :
    T.steklovEigenvalue T.leafFinset k ≤
      (contractDegTwo T x u v).steklovEigenvalue (contractDegTwo T x u v).leafFinset k := by
  have hux : u ≠ x := (adj_of_pair hN).1.ne.symm; have hvx : v ≠ x := (adj_of_pair hN).2.ne.symm
  let T' := contractDegTwo T x u v
  let e := isoStretchEdgeContractDegTwo hT hN hux hvx
  have hadj' := adj_contractDegTwo_uv (T := T) huv hux hvx
  have hB_map : T.leafFinset.map e.toEquiv.toEmbedding =
      (stretchEdge T' ⟨u, hux⟩ ⟨v, hvx⟩ 2).leafFinset := by
    ext z; simp only [mem_map, mem_leafFinset, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ (e.isLeaf_iff w).mp hw,
      fun hz ↦ ⟨e.symm z, (e.symm.isLeaf_iff z).mp hz, e.apply_symm_apply z⟩⟩
  have hk2' : k ≤ #T'.leafFinset := by rwa [contractDegTwo_card_leafFinset hT hN huv]
  calc T.steklovEigenvalue T.leafFinset k
      = (stretchEdge T' ⟨u, hux⟩ ⟨v, hvx⟩ 2).steklovEigenvalue
          (stretchBoundary T'.leafFinset 2) k := by
        rw [steklovEigenvalue_congr_iso e hB_map k, leafFinset_stretchEdge hadj' 2]
    _ ≤ T'.steklovEigenvalue T'.leafFinset k :=
        steklovEigenvalue_stretchEdge_le T' T'.leafFinset hadj' (by omega : 1 ≤ 2) hk1 hk2'

private lemma exists_no_deg_two_aux :
    ∀ (m : ℕ) {W : Type*} [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj],
      Fintype.card W = m → T.IsTree →
      ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj),
        n ≤ m ∧ T'.IsTree ∧ #T'.leafFinset = #T.leafFinset ∧
        T'.maxDegree ≤ T.maxDegree ∧ (∀ w : Fin n, T'.degree w ≠ 2) ∧
        ∀ k, 1 ≤ k → k ≤ #T.leafFinset →
          T.steklovEigenvalue T.leafFinset k ≤ T'.steklovEigenvalue T'.leafFinset k := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ T _ hm hT
    classical
    by_cases hex : ∃ x : W, T.degree x = 2
    · obtain ⟨x, hdeg⟩ := hex
      obtain ⟨u, v, huv, hN⟩ := exists_neighborFinset_eq_pair_of_degree_eq_two hdeg
      have hlt : Fintype.card {w : W // w ≠ x} < m := hm ▸ contractDegTwo_card_lt x
      obtain ⟨n, T', inst, hn, hT', hleaf', hmax', hdeg2', hle'⟩ :=
        ih (Fintype.card {w : W // w ≠ x}) hlt rfl (isTree_contractDegTwo hT hN huv)
      refine ⟨n, T', inst, hn.trans hlt.le, hT',
        hleaf'.trans (contractDegTwo_card_leafFinset hT hN huv),
        hmax'.trans (contractDegTwo_maxDegree_le hT hN huv le_rfl), hdeg2', fun k hk1 hk2 ↦ ?_⟩
      exact (steklovEigenvalue_le_contractDegTwo hT hN huv hk1 hk2).trans
        (hle' k hk1 (by rwa [contractDegTwo_card_leafFinset hT hN huv]))
    · push Not at hex
      let eV : W ≃ Fin m := Fintype.equivFinOfCardEq hm
      let T' : SimpleGraph (Fin m) :=
        { Adj a b := T.Adj (eV.symm a) (eV.symm b)
          symm.symm _ _ h := h.symm
          loopless.irrefl a h := T.loopless.irrefl _ h }
      let inst : DecidableRel T'.Adj := fun a b ↦
        inferInstanceAs (Decidable (T.Adj (eV.symm a) (eV.symm b)))
      let eIso : T ≃g T' :=
        { toEquiv := eV
          map_rel_iff' {a b} := by change T.Adj (eV.symm (eV a)) (eV.symm (eV b)) ↔ _; simp }
      have hdeg_eq : ∀ w : Fin m, T'.degree w = T.degree (eV.symm w) := fun w ↦ by
        have h := eIso.degree_eq (eV.symm w)
        have hew : eIso (eV.symm w) = w := eV.apply_symm_apply w
        rw [hew] at h
        convert h
      have hB : T.leafFinset.map eIso.toEquiv.toEmbedding = T'.leafFinset := by
        ext w; simp only [mem_map, mem_leafFinset, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ (eIso.isLeaf_iff z).mp hz,
          fun hw ↦ ⟨eIso.symm w, (eIso.symm.isLeaf_iff w).mp hw, eIso.apply_symm_apply w⟩⟩
      refine ⟨m, T', inst, le_rfl, eIso.isTree_iff.mp hT, by rw [← hB, card_map],
        T'.maxDegree_le_of_forall_degree_le T.maxDegree fun w ↦
          (hdeg_eq w).trans_le (T.degree_le_maxDegree _),
        fun w ↦ (hdeg_eq w).trans_ne (hex (eV.symm w)), fun k _ _ ↦ ?_⟩
      exact (steklovEigenvalue_congr_iso (G₁ := T) (G₂ := T') eIso hB k).le

/-- **Iterated degree-two reduction (`cor:deg2`, `final2.tex:228-229`)**: for any finite tree `T`,
there exists a finite tree `T'` on `Fin n` (`n ≤ Fintype.card V`) with the same leaf count
`#T'.leafFinset = #T.leafFinset`, `T'.maxDegree ≤ T.maxDegree`, no vertex of degree `2` (in
particular no interior degree-two vertex), and
`T.steklovEigenvalue T.leafFinset k ≤ T'.steklovEigenvalue T'.leafFinset k` for every
`1 ≤ k ≤ #T.leafFinset`. -/
theorem exists_no_deg_two_le_steklovEigenvalue [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj),
      n ≤ Fintype.card V ∧ T'.IsTree ∧ #T'.leafFinset = #T.leafFinset ∧
      T'.maxDegree ≤ T.maxDegree ∧ (∀ w : Fin n, T'.degree w ≠ 2) ∧
      ∀ k, 1 ≤ k → k ≤ #T.leafFinset →
        T.steklovEigenvalue T.leafFinset k ≤ T'.steklovEigenvalue T'.leafFinset k :=
  exists_no_deg_two_aux (Fintype.card V) rfl hT
end ContractDegTwo
end Papers.arxiv_2603_26251
