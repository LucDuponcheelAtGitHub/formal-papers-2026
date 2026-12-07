module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2610_12211.FixedSources
public import Papers.arxiv_2610_12211.Frontier

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2610_12211.Calls
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Linear Task Banks: Transfer Rank Law, Theorem 9, and Call Excess

Formalizes Section 3 (`sec:planner`) rank law eq. (9), exact accuracy (`thm:rank`, Theorem 9,
eqs. (10)–(11)), Appendix H affine fiber uniformity (`app:rank`), and the hard-cap /
source-first expected-call / interleaved-separation parts of Corollary 11 (`cor:waste`,
`app:calls`) for binary linear task banks over `ZMod 2` (`arXiv:2610.12211v1`) under standard
Lean axioms.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix
open Finset InformationTheory
namespace Papers.arxiv_2610_12211

section LinearBankAndRank

/-- Target verification acceptance predicate $f_w(y) = \mathbf{1}\{Tw = y\}$ for a target matrix
`T : Matrix (Fin k) (Fin d) (ZMod 2)`. -/
def targetAcc {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (w : Fin d → ZMod 2) (y : Fin k → ZMod 2) : Bool := uniqAcc (T *ᵥ w) y
lemma targetAcc_def {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (w : Fin d → ZMod 2) (y : Fin k → ZMod 2) : targetAcc T w y = uniqAcc (T *ᵥ w) y := by rfl
@[simp] lemma targetAcc_eq_true {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (w : Fin d → ZMod 2) (y : Fin k → ZMod 2) : targetAcc T w y = true ↔ T *ᵥ w = y := by
  rw [targetAcc_def, uniqAcc_eq_true]
lemma targetAcc_exists {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (w : Fin d → ZMod 2) : ∃ y : Fin k → ZMod 2, targetAcc T w y = true :=
  ⟨T *ᵥ w, (targetAcc_eq_true T w (T *ᵥ w)).mpr rfl⟩

/-- Fixed deterministic binary source bank where calling source `j` reveals `v j ⬝ᵥ w : ZMod 2`.
As noted in Section 3 (`sec:planner`), one binary verification of `0` reveals `v j ⬝ᵥ w`. -/
def linearSourceBank {d J : ℕ} (v : Fin J → Fin d → ZMod 2) :
    FixedBank (Fin d → ZMod 2) (Fin J) (ZMod 2) :=
  ⟨fun _ _ ↦ True, fun _ j w ↦ PMF.pure (v j ⬝ᵥ w)⟩
lemma linearSourceBank_def {d J : ℕ} (v : Fin J → Fin d → ZMod 2) :
    linearSourceBank v = ⟨fun _ _ ↦ True, fun _ j w ↦ PMF.pure (v j ⬝ᵥ w)⟩ := by rfl
@[simp] lemma linearSourceBank_avail {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (tr : List (Fin J × ZMod 2)) (j : Fin J) : (linearSourceBank v).avail tr j := trivial
@[simp] lemma linearSourceBank_kernel {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (tr : List (Fin J × ZMod 2)) (j : Fin J) (w : Fin d → ZMod 2) :
    (linearSourceBank v).kernel tr j w = PMF.pure (v j ⬝ᵥ w) := by rfl

/-- Stacked row matrix $B_S$ whose rows are `{v j | j ∈ S}`. -/
def bankSubmatrix {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    Matrix S (Fin d) (ZMod 2) := Matrix.of fun (j : S) (i : Fin d) ↦ v j.1 i
lemma bankSubmatrix_def {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    bankSubmatrix v S = Matrix.of fun (j : S) (i : Fin d) ↦ v j.1 i := by rfl
@[simp] lemma bankSubmatrix_apply {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) (j : S) (i : Fin d) : bankSubmatrix v S j i = v j.1 i := by rfl
@[simp] lemma bankSubmatrix_row {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) (j : S) : (bankSubmatrix v S).row j = v j.1 := by rfl
@[simp] lemma bankSubmatrix_mulVec {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) (w : Fin d → ZMod 2) (j : S) :
    (bankSubmatrix v S *ᵥ w) j = v j.1 ⬝ᵥ w := by rfl

/-- Number of target dimensions resolved by source subset `S`,
$\rho(S) = \mathrm{rank}(T) + \mathrm{rank}(B_S) - \mathrm{rank}([T; B_S])$. -/
def rho {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) : ℕ :=
  T.rank + (bankSubmatrix v S).rank - (Matrix.fromRows T (bankSubmatrix v S)).rank
lemma rho_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) : rho T v S =
      T.rank + (bankSubmatrix v S).rank - (Matrix.fromRows T (bankSubmatrix v S)).rank := by
  rfl

/-- Maximum number of target dimensions resolved by any subset of at most `b` sources,
$\rho_b = \max_{|S| \le b} \rho(S)$. -/
def rhoB {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (b : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin J) ↦ S.card ≤ b).sup' ⟨∅, by simp⟩ (rho T v)
lemma rhoB_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (b : ℕ) : rhoB T v b =
      (Finset.univ.filter fun S : Finset (Fin J) ↦ S.card ≤ b).sup' ⟨∅, by simp⟩ (rho T v) := by
  rfl

private def rowSpan {m : Type*} {d : ℕ} (M : Matrix m (Fin d) (ZMod 2)) :
    Submodule (ZMod 2) (Fin d → ZMod 2) := Submodule.span (ZMod 2) (Set.range M.row)
private lemma rank_eq_finrank_rowSpan {m : Type*} [Finite m] {d : ℕ}
    (M : Matrix m (Fin d) (ZMod 2)) : M.rank = Module.finrank (ZMod 2) (rowSpan M) :=
  Matrix.rank_eq_finrank_span_row M
private lemma rowSpan_fromRows {m₁ m₂ : Type*} {d : ℕ}
    (A : Matrix m₁ (Fin d) (ZMod 2)) (B : Matrix m₂ (Fin d) (ZMod 2)) :
    rowSpan (Matrix.fromRows A B) = rowSpan A ⊔ rowSpan B := by
  simp only [rowSpan, ← Submodule.span_union]; congr 1; ext x
  simp only [Set.mem_range, Sum.exists, Set.mem_union]; rfl
private lemma rowSpan_bankSubmatrix_mono {d J : ℕ} {v : Fin J → Fin d → ZMod 2}
    {S₁ S₂ : Finset (Fin J)} (hS : S₁ ⊆ S₂) :
    rowSpan (bankSubmatrix v S₁) ≤ rowSpan (bankSubmatrix v S₂) :=
  Submodule.span_mono fun _ ⟨⟨j, hj⟩, hx⟩ ↦ ⟨⟨j, hS hj⟩, hx⟩
private lemma rowSpan_bankSubmatrix_insert {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (j : Fin J) (S : Finset (Fin J)) :
    rowSpan (bankSubmatrix v (insert j S)) =
      Submodule.span (ZMod 2) {v j} ⊔ rowSpan (bankSubmatrix v S) := by
  simp only [rowSpan, ← Submodule.span_union]; congr 1; ext x
  simp [Set.mem_range, Subtype.exists]; tauto
private lemma rank_add_finrank_ker {m : Type*} {d : ℕ} (M : Matrix m (Fin d) (ZMod 2)) :
    M.rank + Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = d := by
  rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin,
    LinearMap.finrank_range_add_finrank_ker M.mulVecLin, Module.finrank_fin_fun]
private lemma ker_fromRows_eq_inf {m₁ m₂ : Type*} {d : ℕ}
    (A : Matrix m₁ (Fin d) (ZMod 2)) (B : Matrix m₂ (Fin d) (ZMod 2)) :
    LinearMap.ker (Matrix.fromRows A B).mulVecLin =
      LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin := by
  ext w; simp [LinearMap.mem_ker, funext_iff, Sum.forall]
private lemma rho_eq_finrank_rowSpan_inf {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    rho T v S = Module.finrank (ZMod 2) ↥(rowSpan T ⊓ rowSpan (bankSubmatrix v S)) := by
  rw [rho_def, rank_eq_finrank_rowSpan T, rank_eq_finrank_rowSpan (bankSubmatrix v S),
    rank_eq_finrank_rowSpan (Matrix.fromRows T (bankSubmatrix v S)), rowSpan_fromRows]
  have := Submodule.finrank_sup_add_finrank_inf_eq
    (rowSpan T) (rowSpan (bankSubmatrix v S)); omega

lemma rank_fromRows_ge_left {m₁ m₂ : Type*} [Finite m₁] [Finite m₂] {d : ℕ}
    (A : Matrix m₁ (Fin d) (ZMod 2)) (B : Matrix m₂ (Fin d) (ZMod 2)) :
    A.rank ≤ (Matrix.fromRows A B).rank :=
  (rank_eq_finrank_rowSpan A).symm ▸ (rank_eq_finrank_rowSpan (Matrix.fromRows A B)).symm ▸
    (rowSpan_fromRows A B).symm ▸ Submodule.finrank_mono (le_sup_left : rowSpan A ≤ _ ⊔ _)
lemma rank_fromRows_ge_right {m₁ m₂ : Type*} [Finite m₁] [Finite m₂] {d : ℕ}
    (A : Matrix m₁ (Fin d) (ZMod 2)) (B : Matrix m₂ (Fin d) (ZMod 2)) :
    B.rank ≤ (Matrix.fromRows A B).rank :=
  (rank_eq_finrank_rowSpan B).symm ▸ (rank_eq_finrank_rowSpan (Matrix.fromRows A B)).symm ▸
    (rowSpan_fromRows A B).symm ▸ Submodule.finrank_mono (le_sup_right : rowSpan B ≤ _ ⊔ _)
lemma rank_fromRows_le_add {m₁ m₂ : Type*} [Finite m₁] [Finite m₂] {d : ℕ}
    (A : Matrix m₁ (Fin d) (ZMod 2)) (B : Matrix m₂ (Fin d) (ZMod 2)) :
    (Matrix.fromRows A B).rank ≤ A.rank + B.rank := by
  rw [rank_eq_finrank_rowSpan, rank_eq_finrank_rowSpan, rank_eq_finrank_rowSpan, rowSpan_fromRows]
  have := Submodule.finrank_sup_add_finrank_inf_eq (rowSpan A) (rowSpan B); omega

private lemma sub_rank_eq_add {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    d - (bankSubmatrix v S).rank =
      (T.rank - rho T v S) + (d - (Matrix.fromRows T (bankSubmatrix v S)).rank) := by
  rw [rho_def]; set B := bankSubmatrix v S
  have := rank_add_finrank_ker B; have := rank_add_finrank_ker (Matrix.fromRows T B)
  have := rank_fromRows_ge_right T B; have := rank_fromRows_le_add T B; omega

/-- Dimension of the target image of `ker B_S` equals `T.rank - rho T v S` (Appendix H). -/
theorem finrank_map_target_ker {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    Module.finrank (ZMod 2)
        (Submodule.map T.mulVecLin (LinearMap.ker (bankSubmatrix v S).mulVecLin)) =
      T.rank - rho T v S := by
  rw [rho_def]; set B := bankSubmatrix v S
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (T.mulVecLin.domRestrict (LinearMap.ker B.mulVecLin))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, inf_comm, ← ker_fromRows_eq_inf] at hrn
  have := rank_add_finrank_ker B; have := rank_add_finrank_ker (Matrix.fromRows T B)
  have := rank_fromRows_ge_right T B; have := rank_fromRows_le_add T B; omega

lemma rho_le_rank {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) : rho T v S ≤ T.rank := by
  rw [rho_eq_finrank_rowSpan_inf, rank_eq_finrank_rowSpan]
  exact Submodule.finrank_mono (inf_le_left : rowSpan T ⊓ _ ≤ rowSpan T)

/-- Appendix H rank-nullity identity: when `T.rank = k`, $\rho(S) = k - \dim T(\ker B_S)$. -/
theorem rho_eq_finrank_target_ker {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    rho T v S = k - Module.finrank (ZMod 2)
      (Submodule.map T.mulVecLin (LinearMap.ker (bankSubmatrix v S).mulVecLin)) := by
  have := finrank_map_target_ker T v S; have := rho_le_rank T v S; omega

lemma rho_le_rank_submatrix {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    rho T v S ≤ (bankSubmatrix v S).rank := by
  rw [rho_eq_finrank_rowSpan_inf, rank_eq_finrank_rowSpan]
  exact Submodule.finrank_mono (inf_le_right : _ ⊓ rowSpan (bankSubmatrix v S) ≤ _)
lemma rho_le_card {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) : rho T v S ≤ S.card :=
  (rho_le_rank_submatrix T v S).trans
    (by simpa using Matrix.rank_le_card_height (bankSubmatrix v S))
@[simp] lemma rho_empty {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : rho T v ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using rho_le_card T v ∅)
lemma rho_mono {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {S₁ S₂ : Finset (Fin J)} (hS : S₁ ⊆ S₂) :
    rho T v S₁ ≤ rho T v S₂ := by
  rw [rho_eq_finrank_rowSpan_inf, rho_eq_finrank_rowSpan_inf]
  exact Submodule.finrank_mono (inf_le_inf_left (rowSpan T) (rowSpan_bankSubmatrix_mono hS))
lemma rho_insert_le {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (j : Fin J) (S : Finset (Fin J)) :
    rho T v (insert j S) ≤ rho T v S + 1 := by
  have h1 : (bankSubmatrix v (insert j S)).rank ≤ (bankSubmatrix v S).rank + 1 := by
    rw [rank_eq_finrank_rowSpan, rank_eq_finrank_rowSpan, rowSpan_bankSubmatrix_insert]
    have := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod 2) {v j}) (rowSpan (bankSubmatrix v S))
    have hsp := finrank_span_le_card (R := ZMod 2) ({v j} : Set (Fin d → ZMod 2))
    simp at hsp; omega
  have h2 : (Matrix.fromRows T (bankSubmatrix v S)).rank ≤
      (Matrix.fromRows T (bankSubmatrix v (insert j S))).rank := by
    rw [rank_eq_finrank_rowSpan, rank_eq_finrank_rowSpan, rowSpan_fromRows, rowSpan_fromRows]
    exact Submodule.finrank_mono (sup_le_sup_left (rowSpan_bankSubmatrix_mono (by simp)) _)
  have := rank_fromRows_le_add T (bankSubmatrix v S); rw [rho_def, rho_def]; omega
lemma rho_le_rhoB {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {S : Finset (Fin J)} {b : ℕ} (hS : S.card ≤ b) :
    rho T v S ≤ rhoB T v b := by
  rw [rhoB_def]; exact Finset.le_sup' (rho T v) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
lemma exists_subset_rho_eq_rhoB {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (b : ℕ) :
    ∃ S : Finset (Fin J), S.card ≤ b ∧ rho T v S = rhoB T v b := by
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ.filter fun S : Finset (Fin J) ↦ S.card ≤ b) ⟨∅, by simp⟩ (rho T v)
  exact ⟨S, (Finset.mem_filter.mp hS).2, hEq.symm⟩
@[simp] lemma rhoB_zero {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : rhoB T v 0 = 0 := by
  obtain ⟨S, hS, hEq⟩ := exists_subset_rho_eq_rhoB T v 0
  rw [← hEq, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS), rho_empty]
lemma rhoB_mono {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) : rhoB T v b₁ ≤ rhoB T v b₂ :=
  let ⟨_, hS, hEq⟩ := exists_subset_rho_eq_rhoB T v b₁; hEq ▸ rho_le_rhoB T v (hS.trans hb)
lemma rhoB_le_rank {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (b : ℕ) : rhoB T v b ≤ T.rank :=
  let ⟨S, _, hEq⟩ := exists_subset_rho_eq_rhoB T v b; hEq ▸ rho_le_rank T v S
lemma rhoB_le_budget {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (b : ℕ) : rhoB T v b ≤ b :=
  let ⟨S, hS, hEq⟩ := exists_subset_rho_eq_rhoB T v b; hEq ▸ (rho_le_card T v S).trans hS
lemma rhoB_eq_rhoB_min {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (b : ℕ) : rhoB T v b = rhoB T v (min b J) := by
  refine le_antisymm ?_ (rhoB_mono T v (min_le_left b J))
  obtain ⟨S, hS, hEq⟩ := exists_subset_rho_eq_rhoB T v b
  exact hEq ▸ rho_le_rhoB T v (le_min hS (by simpa using Finset.card_le_univ S))

/-- Stepwise Lipschitz bound $\rho_{b+1} \le \rho_b + 1$, used in Corollary 11 (`app:calls`). -/
lemma rhoB_succ_le {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (b : ℕ) : rhoB T v (b + 1) ≤ rhoB T v b + 1 := by
  obtain ⟨S, hS, hEq⟩ := exists_subset_rho_eq_rhoB T v (b + 1); rw [← hEq]
  rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩; · simp
  · have := Finset.card_erase_of_mem hj; rw [← Finset.insert_erase hj]
    exact (rho_insert_le T v j _).trans (Nat.add_le_add_right (rho_le_rhoB T v (by omega)) 1)

lemma exists_rhoB_eq_of_le {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {r b : ℕ} (hr : r ≤ rhoB T v b) :
    ∃ b' ≤ b, rhoB T v b' = r := by
  induction b generalizing r with
  | zero => rw [rhoB_zero] at hr; exact ⟨0, le_rfl, by simp [Nat.eq_zero_of_le_zero hr]⟩
  | succ b ih =>
      rcases le_or_gt r (rhoB T v b) with hle | _
      · obtain ⟨b', hb', hEq⟩ := ih hle; exact ⟨b', hb'.trans (Nat.le_succ b), hEq⟩
      · have := rhoB_succ_le T v b; exact ⟨b + 1, le_rfl, by omega⟩

end LinearBankAndRank

section AffineFibersAndEq9

private lemma pmf_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    (p.map f) b = ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), p a := by
  rw [PMF.map_apply, tsum_fintype, Finset.sum_congr rfl (g := fun a ↦ if f a = b then p a else 0)
    fun a _ ↦ by by_cases ha : f a = b <;> simp [ha, eq_comm (a := b)], ← Finset.sum_filter]
private lemma uniform_fin_zmod2_apply (d : ℕ) (w : Fin d → ZMod 2) :
    PMF.uniformFintype (Fin d → ZMod 2) w = ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [PMF.uniformFintype_apply, ZMod.card 2]
private lemma uniform_fin_zmod2_toReal (d : ℕ) (w : Fin d → ZMod 2) :
    (PMF.uniformFintype (Fin d → ZMod 2) w).toReal = ((2 ^ d : ℕ) : ℝ)⁻¹ := by
  rw [uniform_fin_zmod2_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
private def fiberFinset {m : Type*} [Fintype m] {d : ℕ}
    (M : Matrix m (Fin d) (ZMod 2)) (z : m → ZMod 2) : Finset (Fin d → ZMod 2) :=
  Finset.univ.filter fun w ↦ M *ᵥ w = z
private lemma mem_fiberFinset {m : Type*} [Fintype m] {d : ℕ}
    (M : Matrix m (Fin d) (ZMod 2)) (z : m → ZMod 2) (w : Fin d → ZMod 2) :
    w ∈ fiberFinset M z ↔ M *ᵥ w = z := by simp [fiberFinset]
private lemma card_fiberFinset_eq {m : Type*} [Fintype m] {d : ℕ}
    (M : Matrix m (Fin d) (ZMod 2)) (z : m → ZMod 2) {w₀ : Fin d → ZMod 2}
    (hw₀ : w₀ ∈ fiberFinset M z) : (fiberFinset M z).card = 2 ^ (d - M.rank) := by
  classical
  have hw₀z : M *ᵥ w₀ = z := (mem_fiberFinset M z w₀).mp hw₀
  let _ := Fintype.ofFinite (LinearMap.ker M.mulVecLin)
  rw [show (fiberFinset M z).card = Fintype.card (LinearMap.ker M.mulVecLin) from
      Finset.card_bij (fun w hw ↦ ⟨w - w₀, by
        simp [LinearMap.mem_ker, Matrix.mulVec_sub, (mem_fiberFinset M z w).mp hw, hw₀z]⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ sub_left_inj.mp (congrArg Subtype.val h))
        fun ⟨u, hu⟩ _ ↦ ⟨w₀ + u, (mem_fiberFinset M z _).mpr
          (by simp [Matrix.mulVec_add, hw₀z, show M *ᵥ u = 0 from hu]), by simp⟩,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M.mulVecLin), ZMod.card 2]
  have := rank_add_finrank_ker M; congr 1; omega
private lemma card_image_mulVec {m : Type*} [Fintype m] {d : ℕ} (M : Matrix m (Fin d) (ZMod 2)) :
    ((Finset.univ : Finset (Fin d → ZMod 2)).image M.mulVec).card = 2 ^ M.rank := by
  classical
  rw [show 2 ^ M.rank = Fintype.card (LinearMap.range M.mulVecLin) by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range M.mulVecLin),
        ZMod.card 2, Matrix.rank_eq_finrank_span_cols, Matrix.range_mulVecLin],
    ← Finset.card_univ]
  exact Finset.card_bij (fun y hy ↦ ⟨y, let ⟨w, _, hw⟩ := Finset.mem_image.mp hy
      LinearMap.mem_range.mpr ⟨w, hw⟩⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    fun ⟨_, w, rfl⟩ _ ↦ ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ w), rfl⟩

/-- Affine source fiber $\{w \in \mathbb{F}_2^d : B_S w = z\}$. -/
def sourceFiber {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (z : S → ZMod 2) : Finset (Fin d → ZMod 2) := fiberFinset (bankSubmatrix v S) z
lemma sourceFiber_def {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (z : S → ZMod 2) :
    sourceFiber v S z = Finset.univ.filter fun w ↦ bankSubmatrix v S *ᵥ w = z := by rfl
@[simp] lemma mem_sourceFiber {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (z : S → ZMod 2) (w : Fin d → ZMod 2) :
    w ∈ sourceFiber v S z ↔ bankSubmatrix v S *ᵥ w = z := by simp [sourceFiber, fiberFinset]

/-- Target image $\{Tw : B_S w = z\}$ of a source fiber. -/
def targetFiberImage {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2) :
    Finset (Fin k → ZMod 2) := (sourceFiber v S z).image T.mulVec
lemma targetFiberImage_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2) :
    targetFiberImage T v S z = (sourceFiber v S z).image T.mulVec := by rfl
@[simp] lemma mem_targetFiberImage {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2) (a : Fin k → ZMod 2) :
    a ∈ targetFiberImage T v S z ↔
      ∃ w : Fin d → ZMod 2, bankSubmatrix v S *ᵥ w = z ∧ T *ᵥ w = a := by simp [targetFiberImage]

lemma card_sourceFiber {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (z : S → ZMod 2) (hne : (sourceFiber v S z).Nonempty) :
    (sourceFiber v S z).card = 2 ^ (d - (bankSubmatrix v S).rank) :=
  let ⟨_, hw⟩ := hne; card_fiberFinset_eq (bankSubmatrix v S) z hw
lemma card_sourceFiber_filter_target {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2)
    {a : Fin k → ZMod 2} (ha : a ∈ targetFiberImage T v S z) :
    ((sourceFiber v S z).filter fun w ↦ T *ᵥ w = a).card =
      2 ^ (d - (Matrix.fromRows T (bankSubmatrix v S)).rank) := by
  obtain ⟨w₀, hw₀z, hw₀a⟩ := (mem_targetFiberImage T v S z a).mp ha
  rw [show (sourceFiber v S z).filter (fun w ↦ T *ᵥ w = a) =
      fiberFinset (Matrix.fromRows T (bankSubmatrix v S)) (Sum.elim a z) by
    ext w; simp [mem_sourceFiber, mem_fiberFinset, funext_iff, Sum.forall, and_comm]]
  exact card_fiberFinset_eq (Matrix.fromRows T (bankSubmatrix v S)) (Sum.elim a z)
    ((mem_fiberFinset _ _ w₀).mpr (by rw [Matrix.fromRows_mulVec, hw₀a, hw₀z]))
lemma card_targetFiberImage {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2)
    (hne : (sourceFiber v S z).Nonempty) :
    (targetFiberImage T v S z).card = 2 ^ (T.rank - rho T v S) := by
  have hmul : (targetFiberImage T v S z).card *
      2 ^ (d - (Matrix.fromRows T (bankSubmatrix v S)).rank) =
      2 ^ (d - (bankSubmatrix v S).rank) := by
    rw [← card_sourceFiber v S z hne, Finset.card_eq_sum_card_fiberwise (s := sourceFiber v S z)
      (t := targetFiberImage T v S z) (f := T.mulVec) fun _ hw ↦ Finset.mem_image_of_mem _ hw,
      Finset.sum_congr rfl fun a ha ↦ card_sourceFiber_filter_target T v S z ha,
      Finset.sum_const, smul_eq_mul]
  rw [sub_rank_eq_add T v S, pow_add] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
lemma card_targetFiberImage_of_rank {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2)
    (hne : (sourceFiber v S z).Nonempty) :
    (targetFiberImage T v S z).card = 2 ^ (k - rho T v S) := by
  rw [card_targetFiberImage T v S z hne, hT]

/-- Uniform distribution on a nonempty source fiber `sourceFiber v S z`. -/
def sourceFiberPMF {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (z : S → ZMod 2) (hne : (sourceFiber v S z).Nonempty) : PMF (Fin d → ZMod 2) :=
  PMF.ofFintype (fun w ↦ if w ∈ sourceFiber v S z then
    ((sourceFiber v S z).card : ℝ≥0∞)⁻¹ else 0) (by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne.card_pos.ne')
      (ENNReal.natCast_ne_top _)])
lemma sourceFiberPMF_def {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (z : S → ZMod 2) (hne : (sourceFiber v S z).Nonempty) (w : Fin d → ZMod 2) :
    sourceFiberPMF v S z hne w =
      if w ∈ sourceFiber v S z then ((sourceFiber v S z).card : ℝ≥0∞)⁻¹
      else 0 := by rw [sourceFiberPMF, PMF.ofFintype_apply]
@[simp] lemma sourceFiberPMF_apply {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (z : S → ZMod 2) (hne : (sourceFiber v S z).Nonempty) (w : Fin d → ZMod 2) :
    sourceFiberPMF v S z hne w =
      if w ∈ sourceFiber v S z then ((2 ^ (d - (bankSubmatrix v S).rank) : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by rw [sourceFiberPMF_def, card_sourceFiber v S z hne]

lemma map_mulVec_sourceFiberPMF {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2)
    (hne : (sourceFiber v S z).Nonempty) (a : Fin k → ZMod 2) :
    ((sourceFiberPMF v S z hne).map T.mulVec a).toReal =
      if a ∈ targetFiberImage T v S z then ((2 ^ (T.rank - rho T v S) : ℕ) : ℝ)⁻¹ else 0 := by
  rw [pmf_map_apply_fintype, show ∑ w ∈ Finset.univ.filter (fun w ↦ T *ᵥ w = a),
      sourceFiberPMF v S z hne w = ∑ _w ∈ (sourceFiber v S z).filter (fun w ↦ T *ᵥ w = a),
      ((2 ^ (d - (bankSubmatrix v S).rank) : ℕ) : ℝ≥0∞)⁻¹ by
    simp only [sourceFiberPMF_apply, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext w; simp [and_comm]) fun _ _ ↦ rfl]
  split_ifs with ha
  · rw [Finset.sum_const, nsmul_eq_mul, card_sourceFiber_filter_target T v S z ha,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      sub_rank_eq_add T v S, pow_add]; push_cast
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
  · simp [Finset.filter_eq_empty_iff.mpr fun w hw heq ↦ ha (Finset.mem_image.mpr ⟨w, hw, heq⟩)]

/-- Target distribution $A = TW$ induced by uniform $W$ on $\mathbb{F}_2^d$. -/
def targetMarginal {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) : PMF (Fin k → ZMod 2) :=
  (PMF.uniformFintype (Fin d → ZMod 2)).map T.mulVec
lemma targetMarginal_def {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) :
    targetMarginal T = (PMF.uniformFintype (Fin d → ZMod 2)).map T.mulVec := by rfl

/-- Conditional channel $K_{A \to Z_S}$ from target answer `A = T *ᵥ w` to source replies
`Z_S = B_S *ᵥ w` under uniform $W$ on $\mathbb{F}_2^d$. -/
def targetToSourceChannel {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    DiscreteChannel (Fin k → ZMod 2) (S → ZMod 2) := fun a ↦
  if h : (PMF.uniformFintype (Fin d → ZMod 2)).map T.mulVec a ≠ 0 then
    ((PMF.uniformFintype (Fin d → ZMod 2)).fiberCond T.mulVec a h).map (bankSubmatrix v S).mulVec
  else PMF.pure 0
lemma targetToSourceChannel_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (a : Fin k → ZMod 2) :
    targetToSourceChannel T v S a = if h : targetMarginal T a ≠ 0 then
      ((PMF.uniformFintype (Fin d → ZMod 2)).fiberCond T.mulVec a
        (by simpa [targetMarginal_def] using h)).map (bankSubmatrix v S).mulVec
    else PMF.pure 0 := by rfl

private lemma pmfShannonEntropyReal_uniform_map_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {d : ℕ} (M : Matrix m (Fin d) (ZMod 2)) :
    pmfShannonEntropyReal ((PMF.uniformFintype (Fin d → ZMod 2)).map M.mulVec) =
      (M.rank : ℝ) * Real.log 2 := by
  classical
  have hval (y : m → ZMod 2) :
      (((PMF.uniformFintype (Fin d → ZMod 2)).map M.mulVec) y).toReal =
        if y ∈ LinearMap.range M.mulVecLin then ((2 ^ M.rank : ℕ) : ℝ)⁻¹ else 0 := by
    rw [pmf_map_apply_fintype]
    change (∑ _w ∈ fiberFinset M y, PMF.uniformFintype (Fin d → ZMod 2) _).toReal = _
    simp_rw [uniform_fin_zmod2_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    split_ifs with hy
    · obtain ⟨w₀, hw₀⟩ := LinearMap.mem_range.mp hy
      rw [card_fiberFinset_eq M y ((mem_fiberFinset M y w₀).mpr hw₀)]; push_cast
      rw [show (2 : ℝ) ^ d = (2 : ℝ) ^ M.rank * (2 : ℝ) ^ (d - M.rank) by
          have := rank_add_finrank_ker M; rw [← pow_add]; congr 1; omega,
        mul_inv, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
    · rw [fiberFinset, Finset.filter_eq_empty_iff.mpr fun w _ (hmw : M *ᵥ w = y) ↦
        hy (LinearMap.mem_range.mpr ⟨w, hmw⟩)]; simp
  rw [pmfShannonEntropyReal_def]; simp_rw [hval, apply_ite Real.negMulLog, Real.negMulLog_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, show (Finset.univ.filter
      fun y : m → ZMod 2 ↦ y ∈ LinearMap.range M.mulVecLin).card = 2 ^ M.rank by
      rw [← card_image_mulVec M]; congr 1; ext y; simp [LinearMap.mem_range],
    Real.negMulLog_def, Real.log_inv]; push_cast
  rw [Real.log_pow, mul_neg, neg_mul, neg_neg, ← mul_assoc, mul_inv_cancel₀ (by positivity),
    one_mul]

lemma targetMarginal_eq_uniform_of_rank {d k : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) : targetMarginal T = PMF.uniformFintype (Fin k → ZMod 2) := by
  ext a; obtain ⟨w₀, hw₀⟩ :=
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [Fintype.card_fin, hT])) a
  rw [targetMarginal_def, pmf_map_apply_fintype, uniform_fin_zmod2_apply]
  change ∑ _w ∈ fiberFinset T a, PMF.uniformFintype (Fin d → ZMod 2) _ = _
  simp_rw [uniform_fin_zmod2_apply, Finset.sum_const, nsmul_eq_mul,
    card_fiberFinset_eq T a ((mem_fiberFinset T a w₀).mpr hw₀), hT]
  have := rank_add_finrank_ker T
  rw [show 2 ^ d = 2 ^ k * 2 ^ (d - k) by rw [← pow_add]; congr 1; omega, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), mul_one]

/-- **Equation (9) (`eq:rank`)**: for uniform $W$ on $\mathbb{F}_2^d$, the mutual information
between $A = TW$ and source replies $Z_S = B_S W$ equals $\rho(S) = \mathrm{rank}(T) +
\mathrm{rank}(B_S) - \mathrm{rank}([T; B_S])$. -/
theorem eq9_channelMutualInfo {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    channelMutualInfo (targetMarginal T) (targetToSourceChannel T v S) = (rho T v S : ℝ) := by
  set qW := PMF.uniformFintype (Fin d → ZMod 2)
  have hjoint : channelJointPMF (targetMarginal T) (targetToSourceChannel T v S) =
      qW.map (fun w ↦ (T *ᵥ w, bankSubmatrix v S *ᵥ w)) := by
    ext ⟨a, z⟩; rw [channelJointPMF_apply, pmf_map_apply_fintype]
    by_cases ha : targetMarginal T a = 0
    · rw [ha, zero_mul]; symm; refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [targetMarginal_def, pmf_map_apply_fintype] at ha
      simpa [PMF.uniformFintype_apply] using (Finset.sum_eq_zero_iff.mp ha) w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst (Finset.mem_filter.mp hw).2⟩)
    · have ha' : qW.map T.mulVec a ≠ 0 := by rw [← targetMarginal_def]; exact ha
      rw [targetToSourceChannel_def, dite_eq_left ha, pmf_map_apply_fintype, Finset.mul_sum]
      have hterm (w : Fin d → ZMod 2) : targetMarginal T a * qW.fiberCond T.mulVec a ha' w =
          if T *ᵥ w = a then qW w else 0 := by
        rw [PMF.fiberCond_apply]; by_cases hwa : T *ᵥ w = a
        · rw [Set.indicator_of_mem hwa, ite_eq_left_iff.mpr fun h ↦ absurd hwa h]
          change targetMarginal T a * (qW w * (targetMarginal T a)⁻¹) = qW w
          rw [mul_left_comm, ENNReal.mul_inv_cancel ha (PMF.apply_ne_top _ a), mul_one]
        · simp [hwa]
      simp_rw [show PMF.uniformFintype (Fin d → ZMod 2) = qW from rfl, hterm, ← Finset.sum_filter]
      symm; exact Finset.sum_congr (by ext w; simp [Prod.ext_iff, and_comm]) fun _ _ ↦ rfl
  have hout : channelOutputPMF (targetMarginal T) (targetToSourceChannel T v S) =
      qW.map (bankSubmatrix v S).mulVec := by
    rw [← map_snd_channelJointPMF, hjoint, PMF.map_comp]; rfl
  have hHjoint : pmfShannonEntropyReal
      (channelJointPMF (targetMarginal T) (targetToSourceChannel T v S)) =
      ((Matrix.fromRows T (bankSubmatrix v S)).rank : ℝ) * Real.log 2 := by
    let _ : MeasurableSpace (Fin k ⊕ S → ZMod 2) := ⊤
    let _ : MeasurableSpace ((Fin k → ZMod 2) × (S → ZMod 2)) := ⊤
    have _ : MeasurableSingletonClass (Fin k ⊕ S → ZMod 2) := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass ((Fin k → ZMod 2) × (S → ZMod 2)) := ⟨fun _ ↦ trivial⟩
    let em : (Fin k ⊕ S → ZMod 2) ≃ᵐ ((Fin k → ZMod 2) × (S → ZMod 2)) :=
      ⟨Equiv.sumArrowEquivProdArrow (Fin k) S (ZMod 2), measurable_from_top, measurable_from_top⟩
    rw [hjoint, show qW.map (fun w ↦ (T *ᵥ w, bankSubmatrix v S *ᵥ w)) =
        (qW.map (Matrix.fromRows T (bankSubmatrix v S)).mulVec).map em by rw [PMF.map_comp]; rfl,
      ← shannonEntropyReal_toMeasure, ← PMF.toMeasure_map em _ measurable_from_top,
      shannonEntropyReal_map_equiv em, shannonEntropyReal_toMeasure]
    exact pmfShannonEntropyReal_uniform_map_mulVec (Matrix.fromRows T (bankSubmatrix v S))
  have hHT := (targetMarginal_def T) ▸ pmfShannonEntropyReal_uniform_map_mulVec T
  have hHB := hout ▸ pmfShannonEntropyReal_uniform_map_mulVec (bankSubmatrix v S)
  have hmi := pmfShannonEntropyReal_channelJointPMF
    (targetMarginal T) (targetToSourceChannel T v S)
  rw [channelMutualInfo_def, show pmfShannonEntropyReal (channelOutputPMF (targetMarginal T)
        (targetToSourceChannel T v S)) - ∑ a : Fin k → ZMod 2, (targetMarginal T a).toReal *
        pmfShannonEntropyReal (targetToSourceChannel T v S a) = ((rho T v S : ℕ) : ℝ) * Real.log 2
      by rw [rho_def, Nat.cast_sub (rank_fromRows_le_add T (bankSubmatrix v S))]
         push_cast; linarith,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

end AffineFibersAndEq9

section LeafEquivalenceAndThm9

private lemma sum_toReal_mul_comp {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    (∑ a, (p a).toReal * g (f a)) = ∑ b, ((p.map f) b).toReal * g b := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f fun a ↦ (p a).toReal * g (f a)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pmf_map_apply_fintype, ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

lemma coverageVal_targetAcc_eq_uniqAcc {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (n : ℕ) (p : PMF (Fin d → ZMod 2)) :
    coverageVal (targetAcc T) n (fun w ↦ (p w).toReal) =
      coverageVal uniqAcc n (fun a ↦ ((p.map T.mulVec) a).toReal) := by
  simp only [coverageVal_def]; congr 1; funext L
  simp_rw [show ∀ w, cov (targetAcc T) w L.val = cov uniqAcc (T *ᵥ w) L.val from
    fun w ↦ by simp [cov_def, covers_def, targetAcc_def]]
  exact sum_toReal_mul_comp p T.mulVec fun a ↦ cov uniqAcc a L.val

private lemma rpow_neg_rank_add_rho {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    (2 : ℝ) ^ (-(T.rank : ℤ) + (rho T v S : ℤ)) = ((2 ^ (T.rank - rho T v S) : ℕ) : ℝ)⁻¹ := by
  have := rho_le_rank T v S
  rw [show -(T.rank : ℤ) + (rho T v S : ℤ) = -((T.rank - rho T v S : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast]; push_cast; rfl

lemma coverageVal_sourceFiberPMF {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2)
    (hne : (sourceFiber v S z).Nonempty) (n : ℕ) :
    coverageVal (targetAcc T) n (fun w ↦ (sourceFiberPMF v S z hne w).toReal) =
      min 1 ((n + 1 : ℝ) * (2 : ℝ) ^ (-(T.rank : ℤ) + (rho T v S : ℤ))) := by
  rw [coverageVal_targetAcc_eq_uniqAcc, rpow_neg_rank_add_rho]
  let I := targetFiberImage T v S z; let M : ℕ := 2 ^ (T.rank - rho T v S)
  have hI_card : I.card = M := card_targetFiberImage T v S z hne
  have hM_pos : (0 : ℝ) < M := by positivity
  have hsum (L : Finset (Fin k → ZMod 2)) :
      ∑ a : Fin k → ZMod 2, ((sourceFiberPMF v S z hne).map T.mulVec a).toReal *
        cov uniqAcc a L = ((L ∩ I).card : ℝ) * (M : ℝ)⁻¹ := by
    have hterm (a : Fin k → ZMod 2) : ((sourceFiberPMF v S z hne).map T.mulVec a).toReal *
        cov uniqAcc a L = if a ∈ L ∩ I then (M : ℝ)⁻¹ else 0 := by
      rw [map_mulVec_sourceFiberPMF T v S z hne a, cov_uniqAcc]
      change (if a ∈ I then (M : ℝ)⁻¹ else 0) * (if a ∈ L then 1 else 0) = _
      split_ifs <;> simp_all
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [coverageVal_def]
  refine le_antisymm (Finset.sup'_le _ _ fun L _ ↦ ?_) ?_
  · rw [hsum L.val, le_min_iff]; refine ⟨?_, mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans L.card_le)
      (by positivity)⟩
    rw [← mul_inv_cancel₀ hM_pos.ne']; exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq hI_card)
      (by positivity)
  · obtain ⟨L₀, hL₀_sub, hL₀_card⟩ :=
      Finset.exists_subset_card_eq (s := I) (n := min (n + 1) I.card) (min_le_right _ _)
    have hcov := hsum L₀
    rw [Finset.inter_eq_left.mpr hL₀_sub, hL₀_card, hI_card, Nat.cast_min, Nat.cast_add,
      Nat.cast_one, min_mul_of_nonneg _ _ (by positivity), mul_inv_cancel₀ hM_pos.ne',
      min_comm] at hcov
    rw [← coverageVal_def]
    exact hcov ▸ sum_cov_le_coverageVal uniqAcc n _ ⟨L₀, hL₀_card ▸ min_le_left _ _⟩

lemma coverageVal_sourceFiberPMF_of_rank {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2)
    (hne : (sourceFiber v S z).Nonempty) (n : ℕ) :
    coverageVal (targetAcc T) n (fun w ↦ (sourceFiberPMF v S z hne w).toReal) =
      min 1 ((n + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ) + (rho T v S : ℤ))) := by
  rw [coverageVal_sourceFiberPMF, hT]

/-- Set of source indices queried along a source-only transcript leaf `ℓ`. -/
def leafCalls {Θ Y J Z : Type*} [DecidableEq J] :
    ∀ {σ : FixedProto Θ Y J Z}, SourceLeaf σ → Finset J
  | .stop _, _ => ∅ | .verify _ _, ℓ => ℓ.elim
  | .call req _ _, ⟨_, ℓ⟩ => insert req (leafCalls ℓ) | .rand _ _, ⟨_, ℓ⟩ => leafCalls ℓ
@[simp] lemma leafCalls_stop {Θ Y J Z : Type*} [DecidableEq J] (out : Y)
    (ℓ : SourceLeaf (.stop out : FixedProto Θ Y J Z)) : leafCalls ℓ = ∅ := by rfl
@[simp] lemma leafCalls_call {Θ Y J Z : Type*} [DecidableEq J] (req : J)
    (K : DiscreteChannel Θ Z) (g : Z → FixedProto Θ Y J Z) (z : Z) (ℓ : SourceLeaf (g z)) :
    leafCalls (σ := .call req K g) ⟨z, ℓ⟩ = insert req (leafCalls ℓ) := by rfl
@[simp] lemma leafCalls_rand {Θ Y J Z : Type*} [DecidableEq J] (μ : PMF Z)
    (g : Z → FixedProto Θ Y J Z) (z : Z) (ℓ : SourceLeaf (g z)) :
    leafCalls (σ := .rand μ g) ⟨z, ℓ⟩ = leafCalls ℓ := by rfl
lemma card_leafCalls_le_callDepth {Θ Y J Z : Type*} [DecidableEq J] :
    ∀ {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ), (leafCalls ℓ).card ≤ ℓ.callDepth
  | .stop _, _ => le_rfl | .verify _ _, ℓ => ℓ.elim
  | .call req _ _, ⟨_, ℓ⟩ => (Finset.card_insert_le req (leafCalls ℓ)).trans
      (by have := card_leafCalls_le_callDepth ℓ; rw [SourceLeaf.callDepth]; omega)
  | .rand _ _, ⟨_, ℓ⟩ => card_leafCalls_le_callDepth ℓ
lemma callDepth_le_qdepth {Θ Y J Z : Type*} [Fintype Z] :
    ∀ {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ), ℓ.callDepth ≤ σ.toProto.qdepth
  | .stop _, _ => Nat.zero_le _ | .verify _ _, ℓ => ℓ.elim
  | .call _ _ g, ⟨z, ℓ⟩ => Nat.add_le_add_left ((callDepth_le_qdepth ℓ).trans
      (Finset.le_sup (f := fun z' ↦ (g z').toProto.qdepth) (Finset.mem_univ z))) 1
  | .rand _ g, ⟨z, ℓ⟩ => (callDepth_le_qdepth ℓ).trans
      (Finset.le_sup (f := fun z' ↦ (g z').toProto.qdepth) (Finset.mem_univ z))
lemma callDepth_le_tdepth {Θ Y J Z : Type*} [Fintype Z] :
    ∀ {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ), ℓ.callDepth ≤ σ.toProto.tdepth
  | .stop _, _ => Nat.zero_le _ | .verify _ _, ℓ => ℓ.elim
  | .call _ _ g, ⟨z, ℓ⟩ => Nat.add_le_add_left ((callDepth_le_tdepth ℓ).trans
      (Finset.le_sup (f := fun z' ↦ (g z').toProto.tdepth) (Finset.mem_univ z))) 1
  | .rand _ g, ⟨z, ℓ⟩ => (callDepth_le_tdepth ℓ).trans
      (Finset.le_sup (f := fun z' ↦ (g z').toProto.tdepth) (Finset.mem_univ z))

private def leafConstraints {Θ Y J Z : Type*} :
    ∀ {σ : FixedProto Θ Y J Z}, SourceLeaf σ → List (J × Z)
  | .stop _, _ => [] | .verify _ _, ℓ => ℓ.elim
  | .call req _ _, ⟨z, ℓ⟩ => (req, z) :: leafConstraints ℓ
  | .rand _ _, ⟨_, ℓ⟩ => leafConstraints ℓ
private def leafRandWeight {Θ Y J Z : Type*} :
    ∀ {σ : FixedProto Θ Y J Z}, SourceLeaf σ → ℝ
  | .stop _, _ => 1 | .verify _ _, ℓ => ℓ.elim
  | .call _ _ _, ⟨_, ℓ⟩ => leafRandWeight ℓ | .rand μ _, ⟨z, ℓ⟩ => (μ z).toReal * leafRandWeight ℓ
private lemma leafRandWeight_nonneg {Θ Y J Z : Type*} :
    ∀ {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ), 0 ≤ leafRandWeight ℓ
  | .stop _, _ => zero_le_one | .verify _ _, ℓ => ℓ.elim
  | .call _ _ _, ⟨_, ℓ⟩ => leafRandWeight_nonneg ℓ
  | .rand _ _, ⟨_, ℓ⟩ => mul_nonneg ENNReal.toReal_nonneg (leafRandWeight_nonneg ℓ)
private lemma mem_leafCalls_iff {Θ Y J Z : Type*} [DecidableEq J] :
    ∀ {σ : FixedProto Θ Y J Z} (ℓ : SourceLeaf σ) (r : J),
      r ∈ leafCalls ℓ ↔ ∃ z, (r, z) ∈ leafConstraints ℓ
  | .stop _, _, _ => by simp [leafCalls, leafConstraints]
  | .verify _ _, ℓ, _ => ℓ.elim
  | .call _ _ _, ⟨z, ℓ⟩, r => by
      simp only [leafCalls_call, leafConstraints, List.mem_cons, Prod.mk.injEq, Finset.mem_insert,
        mem_leafCalls_iff ℓ r]
      exact ⟨fun h ↦ h.elim (fun h ↦ ⟨z, Or.inl ⟨h, rfl⟩⟩) fun ⟨z', h⟩ ↦ ⟨z', Or.inr h⟩,
        fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inl h.1) fun h ↦ Or.inr ⟨_, h⟩⟩
  | .rand _ _, ⟨_, ℓ⟩, r => mem_leafCalls_iff ℓ r
private lemma sourceLeaf_likelihood_eq {d J : ℕ} {Y : Type*} (v : Fin J → Fin d → ZMod 2) :
    ∀ {σ : FixedProto (Fin d → ZMod 2) Y (Fin J) (ZMod 2)} {tr : List (Fin J × ZMod 2)},
      σ.RespectsBank (linearSourceBank v) tr → σ.IsSourceOnly →
      ∀ (ℓ : SourceLeaf σ) (w : Fin d → ZMod 2), ℓ.likelihood w =
        if ∀ p ∈ leafConstraints ℓ, v p.1 ⬝ᵥ w = p.2 then leafRandWeight ℓ else 0
  | .stop _, _, _, _, _, _ => by simp [SourceLeaf.likelihood, leafConstraints, leafRandWeight]
  | .verify _ _, _, _, hso, _, _ => hso.elim
  | .call req K _, tr, hB, hso, ⟨z, ℓ⟩, w => by
      classical
      rw [SourceLeaf.likelihood, hB.2.1, linearSourceBank_kernel, PMF.pure_apply,
        sourceLeaf_likelihood_eq v (hB.2.2 z) (hso z) ℓ w]
      by_cases h1 : v req ⬝ᵥ w = z <;> simp [h1, Ne.symm, leafConstraints, leafRandWeight]
  | .rand _ _, tr, hB, hso, ⟨z, ℓ⟩, w => by
      rw [SourceLeaf.likelihood, sourceLeaf_likelihood_eq v (hB z) (hso z) ℓ w, mul_ite, mul_zero]
      rfl
private lemma sum_sourceLeaf_likelihood_eq_one {Θ Y J Z : Type*} [Fintype Z] :
    ∀ (σ : FixedProto Θ Y J Z), σ.IsSourceOnly → ∀ θ : Θ, ∑ ℓ : SourceLeaf σ, ℓ.likelihood θ = 1
  | .stop _, _, _ => by change ∑ _ : PUnit, (1 : ℝ) = 1; simp
  | .verify _ _, hso, _ => hso.elim
  | .call _ K g, hso, θ => by
      simp only [SourceLeaf, Fintype.sum_sigma, SourceLeaf.likelihood]
      simp_rw [← Finset.mul_sum, fun z ↦ sum_sourceLeaf_likelihood_eq_one (g z) (hso z) θ,
        mul_one, (K θ).sum_toReal_eq_one]
  | .rand μ g, hso, θ => by
      simp only [SourceLeaf, Fintype.sum_sigma, SourceLeaf.likelihood]
      simp_rw [← Finset.mul_sum, fun z ↦ sum_sourceLeaf_likelihood_eq_one (g z) (hso z) θ,
        mul_one, μ.sum_toReal_eq_one]
private lemma sum_leafProb_eq_one {Θ Y J Z : Type*} [Fintype Θ] [Fintype Z] (q : PMF Θ)
    {σ : FixedProto Θ Y J Z} (hso : σ.IsSourceOnly) : ∑ ℓ : SourceLeaf σ, leafProb q ℓ = 1 := by
  change ∑ ℓ : SourceLeaf σ, ∑ θ : Θ, (q θ).toReal * ℓ.likelihood θ = 1; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_sourceLeaf_likelihood_eq_one σ hso, mul_one, q.sum_toReal_eq_one]
private lemma sum_leafProb_mul_le {Θ Y J Z : Type*} [Fintype Θ] [Fintype Z] (q : PMF Θ)
    {σ : FixedProto Θ Y J Z} (hso : σ.IsSourceOnly) (f : SourceLeaf σ → ℝ) (c : ℝ)
    (hf : ∀ ℓ, 0 < leafProb q ℓ → f ℓ ≤ c) : ∑ ℓ : SourceLeaf σ, leafProb q ℓ * f ℓ ≤ c :=
  (Finset.sum_le_sum fun ℓ _ ↦ (leafProb_nonneg q ℓ).eq_or_lt.elim (fun h0 ↦ by simp [← h0])
    fun hpos ↦ mul_le_mul_of_nonneg_left (hf ℓ hpos) hpos.le).trans_eq
    (by rw [← Finset.sum_mul, sum_leafProb_eq_one q hso, one_mul])

theorem exists_fiber_condPrior_sourceLeaf {d J : ℕ} {Y : Type*}
    (v : Fin J → Fin d → ZMod 2) {σ : FixedProto (Fin d → ZMod 2) Y (Fin J) (ZMod 2)}
    {tr : List (Fin J × ZMod 2)} (hσB : σ.RespectsBank (linearSourceBank v) tr)
    (hσso : σ.IsSourceOnly) (ℓ : SourceLeaf σ)
    (hpos : 0 < leafProb (PMF.uniformFintype (Fin d → ZMod 2)) ℓ) :
    ∃ (z : leafCalls ℓ → ZMod 2) (hne : (sourceFiber v (leafCalls ℓ) z).Nonempty),
      condPrior (PMF.uniformFintype (Fin d → ZMod 2)) ℓ =
        sourceFiberPMF v (leafCalls ℓ) z hne := by
  obtain ⟨w₀, hw₀_pos⟩ : ∃ w₀ : Fin d → ZMod 2,
      0 < (PMF.uniformFintype (Fin d → ZMod 2) w₀).toReal * ℓ.likelihood w₀ := by
    by_contra h; push Not at h
    exact hpos.not_ge (Finset.sum_nonpos fun w _ ↦ h w)
  have hl_ne : ℓ.likelihood w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀_pos
  have hl_eq := sourceLeaf_likelihood_eq v hσB hσso ℓ
  have hw₀_sat : ∀ p ∈ leafConstraints ℓ, v p.1 ⬝ᵥ w₀ = p.2 := by
    by_contra h; exact hl_ne ((hl_eq w₀).trans (ite_eq_right_iff.mpr fun h' ↦ absurd h' h))
  have hwt_pos : 0 < leafRandWeight ℓ :=
    lt_of_le_of_ne (leafRandWeight_nonneg ℓ) fun h0 ↦ hl_ne (by simpa [← h0] using hl_eq w₀)
  let z₀ : leafCalls ℓ → ZMod 2 := fun j ↦ v j.1 ⬝ᵥ w₀
  have hne : (sourceFiber v (leafCalls ℓ) z₀).Nonempty := ⟨w₀, (mem_sourceFiber _ _ _ _).mpr rfl⟩
  have hl_fib (w : Fin d → ZMod 2) :
      ℓ.likelihood w = if w ∈ sourceFiber v (leafCalls ℓ) z₀ then leafRandWeight ℓ else 0 := by
    refine (hl_eq w).trans (if_congr ?_ rfl rfl); rw [mem_sourceFiber]
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ⟨r, b⟩ hrb ↦ ?_⟩
    · obtain ⟨b, hb⟩ := (mem_leafCalls_iff ℓ j.1).mp j.2
      simp only [bankSubmatrix_mulVec, z₀]; rw [h (j.1, b) hb, hw₀_sat (j.1, b) hb]
    · have h1 := congr_fun h ⟨r, (mem_leafCalls_iff ℓ r).mpr ⟨b, hrb⟩⟩
      simp only [bankSubmatrix_mulVec, z₀] at h1; rw [h1, hw₀_sat (r, b) hrb]
  have hprob : (∑ w : Fin d → ZMod 2,
      (PMF.uniformFintype (Fin d → ZMod 2) w).toReal * ℓ.likelihood w) =
      ((sourceFiber v (leafCalls ℓ) z₀).card : ℝ) * (((2 ^ d : ℕ) : ℝ)⁻¹ * leafRandWeight ℓ) := by
    simp only [uniform_fin_zmod2_toReal, hl_fib, mul_ite, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  refine ⟨z₀, hne, ?_⟩; ext w
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ w) (PMF.apply_ne_top _ w)).mp ?_
  rw [show condPrior (PMF.uniformFintype (Fin d → ZMod 2)) ℓ =
      weightPMF (fun w' ↦ (PMF.uniformFintype (Fin d → ZMod 2) w').toReal * ℓ.likelihood w')
        (fun w' ↦ mul_nonneg ENNReal.toReal_nonneg (ℓ.likelihood_nonneg w')) hpos from
    dite_eq_left hpos, weightPMF_toReal _ _ hpos w, hprob, sourceFiberPMF_def]
  by_cases hw : w ∈ sourceFiber v (leafCalls ℓ) z₀
  · simp only [hw, ↓reduceIte, uniform_fin_zmod2_toReal, hl_fib, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    field_simp [hwt_pos.ne', (by positivity : ((2 ^ d : ℕ) : ℝ) ≠ 0),
      Nat.cast_ne_zero.mpr hne.card_pos.ne']
  · simp [hw, hl_fib]

theorem coverageVal_condPrior_sourceLeaf {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    {σ : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2)}
    {tr : List (Fin J × ZMod 2)} (hσB : σ.RespectsBank (linearSourceBank v) tr)
    (hσso : σ.IsSourceOnly) (ℓ : SourceLeaf σ)
    (hpos : 0 < leafProb (PMF.uniformFintype (Fin d → ZMod 2)) ℓ) (n : ℕ) :
    coverageVal (targetAcc T) n
        (fun w ↦ (condPrior (PMF.uniformFintype (Fin d → ZMod 2)) ℓ w).toReal) =
      min 1 ((n + 1 : ℝ) * (2 : ℝ) ^ (-(T.rank : ℤ) + (rho T v (leafCalls ℓ) : ℤ))) := by
  obtain ⟨z, hne, hEq⟩ := exists_fiber_condPrior_sourceLeaf v hσB hσso ℓ hpos
  rw [hEq, coverageVal_sourceFiberPMF]

private def targetListProto {Θ Y J Z : Type*} (d : Y) : List Y → FixedProto Θ Y J Z
  | [] => .stop d | [y] => .stop y
  | y :: y' :: rest => .verify y fun b ↦ if b then .stop y else targetListProto d (y' :: rest)
private lemma targetListProto_toProto {Θ Y J Z : Type*} (d : Y) :
    ∀ L : List Y, (targetListProto (Θ := Θ) (J := J) (Z := Z) d L).toProto = listProto d L
  | [] | [_] => rfl
  | _ :: y' :: rest => by simp only [targetListProto, listProto, FixedProto.toProto_verify]
                          congr 1; funext b; cases b <;> [exact targetListProto_toProto d _; rfl]
private lemma targetListProto_respectsBank {Θ Y J Z : Type*} (B : FixedBank Θ J Z) (d : Y) :
    ∀ (L : List Y) (tr : List (J × Z)), (targetListProto d L).RespectsBank B tr
  | [], _ | [_], _ => trivial
  | _ :: y' :: rest, tr => ⟨trivial, targetListProto_respectsBank B d (y' :: rest) tr⟩
private lemma targetListProto_callsSubset {Θ Y J Z : Type*} (S : Finset J) (d : Y) :
    ∀ L : List Y, (targetListProto (Θ := Θ) (J := J) (Z := Z) d L).CallsSubset S
  | [] | [_] => trivial
  | _ :: y' :: rest => ⟨trivial, targetListProto_callsSubset S d (y' :: rest)⟩
private def callListRec {d k J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (cont : (Fin J → ZMod 2) → FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2)) :
    List (Fin J) → (Fin J → ZMod 2) →
    FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2)
  | [], vals => cont vals
  | j :: rest, vals => .call j (fun w ↦ PMF.pure (v j ⬝ᵥ w)) fun z ↦
      callListRec v cont rest (Function.update vals j z)
private lemma callListRec_spec {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) {n : ℕ}
    (cont : (Fin J → ZMod 2) → FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2))
    (hB : ∀ vals tr, (cont vals).RespectsBank (linearSourceBank v) tr)
    (hsf : ∀ vals, (cont vals).toProto.IsSourceFirst) (hcs : ∀ vals, (cont vals).CallsSubset S)
    (hq : ∀ vals, (cont vals).toProto.qdepth = 0) (hv : ∀ vals, (cont vals).toProto.vdepth ≤ n)
    (ht : ∀ vals, (cont vals).toProto.tdepth ≤ n)
    (hec : ∀ vals w, (cont vals).toProto.ecalls (targetAcc T) exactVerifier w = 0) :
    ∀ (L : List (Fin J)) (vals : Fin J → ZMod 2) (tr : List (Fin J × ZMod 2)),
      (∀ j ∈ L, j ∈ S) → (callListRec v cont L vals).RespectsBank (linearSourceBank v) tr ∧
      (callListRec v cont L vals).toProto.IsSourceFirst ∧
      (callListRec v cont L vals).CallsSubset S ∧
      (callListRec v cont L vals).toProto.qdepth ≤ L.length ∧
      (callListRec v cont L vals).toProto.vdepth ≤ n ∧
      (callListRec v cont L vals).toProto.tdepth ≤ L.length + n ∧
      (∀ w, (callListRec v cont L vals).toProto.ecalls (targetAcc T) exactVerifier w = L.length)
  | [], vals, tr, _ => ⟨hB vals tr, hsf vals, hcs vals, by simp [callListRec, hq],
      by simp [callListRec, hv], by simp [callListRec, ht], fun w ↦ by simp [callListRec, hec]⟩
  | j :: rest, vals, tr, hL => by
      have ih := fun z tr' ↦ callListRec_spec T v S cont hB hsf hcs hq hv ht hec rest
        (Function.update vals j z) tr' fun i hi ↦ hL i (by simp [hi])
      simp only [callListRec, FixedProto.respectsBank_call, linearSourceBank_avail,
        FixedProto.toProto_call, Proto.isSourceFirst_call, Proto.qdepth_call, Proto.vdepth_call,
        Proto.tdepth_call, Proto.ecalls_call, List.length_cons]
      refine ⟨⟨trivial, rfl, fun z ↦ (ih z _).1⟩, fun z ↦ (ih z tr).2.1,
        ⟨hL j (by simp), fun z ↦ (ih z tr).2.2.1⟩,
        by have := Finset.sup_le fun z (_ : z ∈ Finset.univ) ↦ (ih z tr).2.2.2.1; omega,
        Finset.sup_le fun z _ ↦ (ih z tr).2.2.2.2.1,
        by have := Finset.sup_le fun z (_ : z ∈ Finset.univ) ↦ (ih z tr).2.2.2.2.2.1; omega,
        fun w ↦ by simp_rw [fun z ↦ (ih z tr).2.2.2.2.2.2 w, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one, one_mul, Nat.cast_add, Nat.cast_one]; ring⟩
private lemma sum_pure_toReal_mul {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ x, (PMF.pure a x).toReal * f x = f a := by
  classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]
private lemma callListRec_acc {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    (cont : (Fin J → ZMod 2) → FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2)) :
    ∀ (L : List (Fin J)) (vals : Fin J → ZMod 2) (w : Fin d → ZMod 2), L.Nodup →
      (callListRec v cont L vals).toProto.acc (targetAcc T) exactVerifier w =
        (cont fun i ↦ if i ∈ L then v i ⬝ᵥ w else vals i).toProto.acc
          (targetAcc T) exactVerifier w
  | [], _, _, _ => rfl
  | j :: rest, vals, w, hnd => by
      simp only [callListRec, FixedProto.toProto_call, Proto.acc_call, sum_pure_toReal_mul,
        callListRec_acc T v cont rest _ w (List.nodup_cons.mp hnd).2]
      exact congrArg (fun fn ↦ (cont fn).toProto.acc (targetAcc T) exactVerifier w)
        (funext fun i ↦ by by_cases hi : i ∈ rest <;> by_cases hij : i = j <;> simp [hi, hij])
private noncomputable def targetListFinset {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (n : ℕ) (z : S → ZMod 2) :
    Finset (Fin k → ZMod 2) :=
  if _hne : (sourceFiber v S z).Nonempty then
    Classical.choose (Finset.exists_subset_card_eq (s := targetFiberImage T v S z)
      (n := min (n + 1) (targetFiberImage T v S z).card) (min_le_right _ _))
  else ∅
private lemma targetListFinset_spec {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (n : ℕ) {z : S → ZMod 2}
    (hne : (sourceFiber v S z).Nonempty) :
    targetListFinset T v S n z ⊆ targetFiberImage T v S z ∧
      (targetListFinset T v S n z).card = min (n + 1) (2 ^ (T.rank - rho T v S)) := by
  have hs := Classical.choose_spec (Finset.exists_subset_card_eq (s := targetFiberImage T v S z)
    (n := min (n + 1) (targetFiberImage T v S z).card) (min_le_right _ _))
  simp only [targetListFinset, hne, ↓reduceDIte]
  exact ⟨hs.1, hs.2.trans (by rw [card_targetFiberImage T v S z hne])⟩
private lemma isTargetOnly_tdepth_eq_vdepth {Θ Y Z : Type*} [Fintype Z] :
    ∀ {u : Proto Θ Y Z}, u.IsTargetOnly → u.tdepth = u.vdepth
  | .stop _, _ => rfl | .call _ _, h => h.elim
  | .verify _ _, h => by
      simp [isTargetOnly_tdepth_eq_vdepth h.1, isTargetOnly_tdepth_eq_vdepth h.2]
  | .rand _ _, h => Finset.sup_congr rfl fun z _ ↦ isTargetOnly_tdepth_eq_vdepth (h z)

private lemma fixedSetTargetProto_spec {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (n : ℕ) :
    let cont : (Fin J → ZMod 2) → FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2) :=
      fun vals ↦ targetListProto 0 (targetListFinset T v S n fun j ↦ vals j.1).toList
    let t := callListRec v cont S.toList 0
    t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.IsSourceFirst ∧ t.CallsSubset S ∧
      t.toProto.qdepth ≤ S.card ∧ t.toProto.vdepth ≤ n ∧ t.toProto.tdepth ≤ S.card + n ∧
      (∀ w : Fin d → ZMod 2, t.toProto.ecalls (targetAcc T) exactVerifier w = S.card) ∧
      t.toProto.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) =
        min 1 ((n + 1 : ℝ) * (2 : ℝ) ^ (-(T.rank : ℤ) + (rho T v S : ℤ))) := by
  intro cont t
  have hv : ∀ vals, (cont vals).toProto.vdepth ≤ n := fun vals ↦ by
    dsimp [cont]; rw [targetListProto_toProto]
    refine (listProto_vdepth_le _ _).trans ?_; rw [Finset.length_toList]
    by_cases hne : (sourceFiber v S fun j ↦ vals j.1).Nonempty
    · have := (targetListFinset_spec T v S n hne).2
      have := min_le_left (n + 1) (2 ^ (T.rank - rho T v S)); omega
    · simp [targetListFinset, hne]
  have hsp := callListRec_spec T v S cont (fun _ ↦ targetListProto_respectsBank _ _ _)
    (fun _ ↦ by
      dsimp [cont]; rw [targetListProto_toProto]
      exact isTargetOnly_isSourceFirst (listProto_isTargetOnly _ _))
    (fun _ ↦ targetListProto_callsSubset S 0 _)
    (fun _ ↦ by dsimp [cont]; rw [targetListProto_toProto]; exact listProto_qdepth _ _) hv
    (fun vals ↦ by
      dsimp [cont]
      rw [targetListProto_toProto, isTargetOnly_tdepth_eq_vdepth (listProto_isTargetOnly _ _),
        ← targetListProto_toProto]
      exact hv vals)
    (fun _ _ ↦ by dsimp [cont]; rw [targetListProto_toProto]; exact listProto_ecalls _ _ _ _ _)
    S.toList 0 [] fun _ hj ↦ Finset.mem_toList.mp hj
  rw [Finset.length_toList] at hsp
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
    hsp.2.2.2.2.2.2, ?_⟩
  have hacc_w (w : Fin d → ZMod 2) : t.toProto.acc (targetAcc T) exactVerifier w =
      if T *ᵥ w ∈ targetListFinset T v S n (bankSubmatrix v S *ᵥ w) then 1 else 0 := by
    rw [callListRec_acc T v cont S.toList 0 w S.nodup_toList]; dsimp [cont]
    rw [show (fun j : S ↦ if j.1 ∈ S.toList then v j.1 ⬝ᵥ w else 0) = bankSubmatrix v S *ᵥ w by
      ext j; simp [Finset.mem_toList], targetListProto_toProto]
    set z := bankSubmatrix v S *ᵥ w
    have hL_card := (targetListFinset_spec T v S n ⟨w, (mem_sourceFiber v S z w).mpr rfl⟩).2
    have hv_le : (listProto (Θ := Fin d → ZMod 2) (Z := ZMod 2) 0
        (targetListFinset T v S n z).toList).vdepth ≤ n :=
      (listProto_vdepth_le _ _).trans (by
        rw [Finset.length_toList, hL_card]
        have := min_le_left (n + 1) (2 ^ (T.rank - rho T v S)); omega)
    rw [← Proto.succ_eq_acc_of_vdepth_le (targetAcc T) exactVerifier hv_le w,
      listProto_succ_eq_cov _ (targetAcc T) _ (Finset.card_pos.mp (by rw [hL_card]; positivity)) n
        (hL_card ▸ min_le_left _ _), cov_def]; simp [covers_def]
  rw [Proto.pAcc_def]; simp_rw [hacc_w, uniform_fin_zmod2_toReal, ← Finset.mul_sum]
  set Zimg := (Finset.univ : Finset (Fin d → ZMod 2)).image (bankSubmatrix v S).mulVec
  have hsum_z : (∑ w : Fin d → ZMod 2,
        if T *ᵥ w ∈ targetListFinset T v S n (bankSubmatrix v S *ᵥ w) then (1 : ℝ) else 0) =
      ∑ z ∈ Zimg, ∑ w ∈ sourceFiber v S z,
        if T *ᵥ w ∈ targetListFinset T v S n z then (1 : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Zimg)
      (g := (bankSubmatrix v S).mulVec) fun _ hw ↦ Finset.mem_image_of_mem _ hw]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr (by ext w; simp) fun _ hw ↦ by rw [(Finset.mem_filter.mp hw).2]
  have hinner (z : S → ZMod 2) (hz : z ∈ Zimg) :
      (∑ w ∈ sourceFiber v S z, if T *ᵥ w ∈ targetListFinset T v S n z then (1 : ℝ) else 0) =
        ((min (n + 1) (2 ^ (T.rank - rho T v S)) : ℕ) : ℝ) *
          ((2 ^ (d - (Matrix.fromRows T (bankSubmatrix v S)).rank) : ℕ) : ℝ) := by
    obtain ⟨w₀, _, rfl⟩ := Finset.mem_image.mp hz; set z₀ := bankSubmatrix v S *ᵥ w₀
    obtain ⟨hL_sub, hL_card⟩ := targetListFinset_spec T v S n (z := z₀) ⟨w₀, by simp [z₀]⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := sourceFiber v S z₀)
      (t := targetFiberImage T v S z₀) (g := T.mulVec) fun _ hw ↦ Finset.mem_image_of_mem _ hw,
      Finset.sum_congr rfl (g := fun a ↦ if a ∈ targetListFinset T v S n z₀ then
        ((2 ^ (d - (Matrix.fromRows T (bankSubmatrix v S)).rank) : ℕ) : ℝ) else 0)
        fun a ha ↦ by
          rw [Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]]
          by_cases hm : a ∈ targetListFinset T v S n z₀ <;>
            simp [hm, card_sourceFiber_filter_target T v S z₀ ha],
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hL_sub, Finset.sum_const, nsmul_eq_mul,
      hL_card]
  rw [hsum_z, Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
    card_image_mulVec (bankSubmatrix v S), rpow_neg_rank_add_rho]; push_cast
  rw [show ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ (bankSubmatrix v S).rank *
      (min ((n : ℝ) + 1) ((2 : ℝ) ^ (T.rank - rho T v S)) *
        (2 : ℝ) ^ (d - (Matrix.fromRows T (bankSubmatrix v S)).rank))) =
      min ((n : ℝ) + 1) ((2 : ℝ) ^ (T.rank - rho T v S)) *
        ((2 : ℝ) ^ (T.rank - rho T v S))⁻¹ by
      have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ (bankSubmatrix v S).rank *
          (2 : ℝ) ^ (T.rank - rho T v S) *
          (2 : ℝ) ^ (d - (Matrix.fromRows T (bankSubmatrix v S)).rank) := by
        rw [← pow_add, ← pow_add]; congr 1
        have := sub_rank_eq_add T v S; have := rank_add_finrank_ker (bankSubmatrix v S); omega
      rw [hpow]; field_simp,
    min_mul_of_nonneg _ _ (by positivity), mul_inv_cancel₀ (by positivity), min_comm]

private lemma acc_targetAcc_le_one {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (u : Proto (Fin d → ZMod 2) (Fin k → ZMod 2) (ZMod 2)) (w : Fin d → ZMod 2) :
    u.acc (targetAcc T) exactVerifier w ≤ 1 := by
  rw [← Proto.succ_eq_acc_of_vdepth_le _ _ le_rfl]; exact Proto.succ_le_one _ _ _ _ _
private lemma pAcc_targetAcc_le_one {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2)) :
    t.toProto.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) ≤ 1 := by
  rw [Proto.pAcc_def]; exact (PMF.uniformFintype (Fin d → ZMod 2)).sum_toReal_mul_le Finset.univ
    zero_le_one fun w _ ↦ acc_targetAcc_le_one T t.toProto w

/-- Attainment half of Theorem 9 (rectangular cap, eq. (10)): a fixed subset `S` attaining `rhoB`
followed by target-only list enumeration attains `min 1 ((n + 1) * 2 ^ (-k + rhoB T v b))`. -/
theorem thm9_rect_attain {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (b n : ℕ) :
    ∃ (S : Finset (Fin J))
      (t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2)),
      S.card ≤ b ∧ rho T v S = rhoB T v b ∧
      t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.IsSourceFirst ∧ t.CallsSubset S ∧
      t.toProto.qdepth ≤ b ∧ t.toProto.vdepth ≤ n ∧
      t.toProto.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) =
        min 1 ((n + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ) + (rhoB T v b : ℤ))) := by
  obtain ⟨S, hS, hEq⟩ := exists_subset_rho_eq_rhoB T v b
  have hs := fixedSetTargetProto_spec T v S n
  exact ⟨S, _, hS, hEq, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1.trans hS, hs.2.2.2.2.1,
    by rw [hs.2.2.2.2.2.2.2, hT, hEq]⟩

/-- **Theorem 9 (`thm:rank`, rectangular cap, eq. (10))**: optimal interleaved accuracy under caps
`Q ≤ b`, `N ≤ n` equals $\min\{1, (n + 1) 2^{-k + \rho_b}\}$. -/
theorem thm9_rect {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (b n : ℕ) :
    sSup {x : ℝ | ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
        t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.qdepth ≤ b ∧ t.toProto.vdepth ≤ n ∧
        x = t.toProto.pAcc (targetAcc T) exactVerifier
          (PMF.uniformFintype (Fin d → ZMod 2))} =
      min 1 ((n + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ) + (rhoB T v b : ℤ))) := by
  set qW := PMF.uniformFintype (Fin d → ZMod 2)
  obtain ⟨_, t₀, _, _, hB0, _, _, hq0, hv0, hp0⟩ := thm9_rect_attain hT v b n
  refine le_antisymm ?_ (le_csSup ⟨1, by
    rintro _ ⟨t, _, _, _, rfl⟩; exact pAcc_targetAcc_le_one T t⟩ ⟨t₀, hB0, hq0, hv0, hp0.symm⟩)
  rw [fixed_value_eq (targetAcc T) (linearSourceBank v) qW b n]
  refine csSup_le ⟨_, .stop 0, trivial, trivial, Nat.zero_le _, rfl⟩ ?_
  rintro _ ⟨σ, hσB, hσso, hσq, rfl⟩
  refine sum_leafProb_mul_le qW hσso _ _ fun ℓ hpos ↦ ?_
  rw [coverageVal_condPrior_sourceLeaf T v hσB hσso ℓ hpos n, hT]
  have := rho_le_rhoB T v
    ((card_leafCalls_le_callDepth ℓ).trans ((callDepth_le_qdepth ℓ).trans hσq))
  exact min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity))

/-- Attainment half of Theorem 9 (total cap, eq. (11)): some budget `b ≤ min C J` and fixed
subset `S` of size at most `b` attain the total-cap optimum. -/
theorem thm9_total_attain {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (C : ℕ) :
    ∃ (b : ℕ) (S : Finset (Fin J))
      (t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2)),
      b ≤ min C J ∧ S.card ≤ b ∧ rho T v S = rhoB T v b ∧
      t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.IsSourceFirst ∧ t.CallsSubset S ∧
      t.toProto.tdepth ≤ C ∧ t.toProto.qdepth ≤ b ∧ t.toProto.vdepth ≤ C - b ∧
      t.toProto.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) =
        (Finset.range (min C J + 1)).sup' (by simp) fun b' ↦
          min 1 (((C : ℝ) - b' + 1) * (2 : ℝ) ^ (-(k : ℤ) + (rhoB T v b' : ℤ))) := by
  obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (min C J + 1))
    (by simp) fun b' ↦ min 1 (((C : ℝ) - b' + 1) * (2 : ℝ) ^ (-(k : ℤ) + (rhoB T v b' : ℤ)))
  have hb_le : b ≤ min C J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb_mem)
  obtain ⟨S, hS, hrho⟩ := exists_subset_rho_eq_rhoB T v b
  have hs := fixedSetTargetProto_spec T v S (C - b)
  refine ⟨b, S, _, hb_le, hS, hrho, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2.1.trans (by omega),
    hs.2.2.2.1.trans hS, hs.2.2.2.2.1, ?_⟩
  rw [hs.2.2.2.2.2.2.2, hT, hrho, hb_eq]; congr 3
  rw [Nat.cast_sub (hb_le.trans (min_le_left C J))]

/-- **Theorem 9 (`thm:rank`, total cap, eq. (11))**: optimal interleaved accuracy under total cap
`Q + N ≤ C` equals $\max_{0 \le b \le \min(C, J)} \min\{1, (C - b + 1) 2^{-k + \rho_b}\}$. -/
theorem thm9_total {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (C : ℕ) :
    sSup {x : ℝ | ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
        t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.tdepth ≤ C ∧
        x = t.toProto.pAcc (targetAcc T) exactVerifier
          (PMF.uniformFintype (Fin d → ZMod 2))} =
      (Finset.range (min C J + 1)).sup' (by simp) fun b ↦
        min 1 (((C : ℝ) - b + 1) * (2 : ℝ) ^ (-(k : ℤ) + (rhoB T v b : ℤ))) := by
  set qW := PMF.uniformFintype (Fin d → ZMod 2)
  obtain ⟨_, _, t₀, _, _, _, hB0, _, _, ht0, _, _, hp0⟩ := thm9_total_attain hT v C
  refine le_antisymm ?_ (le_csSup ⟨1, by rintro _ ⟨t, _, _, rfl⟩; exact pAcc_targetAcc_le_one T t⟩
    ⟨t₀, hB0, ht0, hp0.symm⟩)
  rw [fixed_total_value_eq (targetAcc T) (linearSourceBank v) qW C]
  refine csSup_le ⟨_, .stop 0, trivial, trivial, Nat.zero_le _, rfl⟩ ?_
  rintro _ ⟨σ, hσB, hσso, hσt, rfl⟩
  refine sum_leafProb_mul_le qW hσso _ _ fun ℓ hpos ↦ ?_
  rw [coverageVal_condPrior_sourceLeaf T v hσB hσso ℓ hpos, hT]
  let b := (leafCalls ℓ).card; have hb_cd := card_leafCalls_le_callDepth ℓ
  have hbC : b ≤ C := hb_cd.trans ((callDepth_le_tdepth ℓ).trans hσt)
  exact le_trans (min_le_min le_rfl (mul_le_mul (by
      rw [← show (((C - b : ℕ) : ℝ) + 1) = (C : ℝ) - b + 1 by rw [Nat.cast_sub hbC]]
      exact_mod_cast Nat.add_le_add_right (Nat.sub_le_sub_left hb_cd C) 1)
    (zpow_le_zpow_right₀ (by norm_num) (by
      have := Int.ofNat_le.mpr (rho_le_rhoB T v (le_rfl : (leafCalls ℓ).card ≤ b)); linarith))
    (by positivity) (by have : (b : ℝ) ≤ C := Nat.cast_le.mpr hbC; linarith)))
    (Finset.le_sup' (fun b' ↦
        min 1 (((C : ℝ) - b' + 1) * (2 : ℝ) ^ (-(k : ℤ) + (rhoB T v b' : ℤ))))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hbC
        (by simpa [b] using Finset.card_le_univ (leafCalls ℓ))))))

/-- Section 3 remark: target-only (`b = 0`) needs `n ≥ 2^k - 1` verifications for accuracy `1`. -/
lemma thm9_targetOnly_zero_error {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) (n : ℕ) :
    sSup {x : ℝ | ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
        t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.qdepth ≤ 0 ∧ t.toProto.vdepth ≤ n ∧
        x = t.toProto.pAcc (targetAcc T) exactVerifier
          (PMF.uniformFintype (Fin d → ZMod 2))} = 1 ↔ 2 ^ k ≤ n + 1 := by
  rw [thm9_rect hT v 0 n, rhoB_zero, Nat.cast_zero, add_zero, zpow_neg, zpow_natCast,
    min_eq_left_iff, le_mul_inv_iff₀ (by positivity), one_mul]; norm_cast

/-- Section 3 remark: a bank with `rhoB T v k = k` attains accuracy `1` with `k` source calls and
zero target verifications. -/
lemma thm9_fullRank_zero_verif {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) (hrho : rhoB T v k = k) :
    ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
      t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.IsSourceFirst ∧
      t.toProto.qdepth ≤ k ∧ t.toProto.vdepth ≤ 0 ∧
      t.toProto.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) = 1 := by
  obtain ⟨_, t, _, _, hB, hsf, _, hq, hv, hp⟩ := thm9_rect_attain hT v k 0
  rw [hrho, neg_add_cancel, zpow_zero, mul_one] at hp; norm_num at hp
  exact ⟨t, hB, hsf, hq, hv, hp⟩

end LeafEquivalenceAndThm9

section Corollary11AndInterleavedExample

/-- Rounded-up zero-error information price $\kappa = \lceil k - \log_2(n + 1) \rceil$. -/
def kappa (k n : ℕ) : ℕ := Nat.ceil ((k : ℝ) - Real.logb 2 (n + 1))
lemma kappa_def (k n : ℕ) : kappa k n = Nat.ceil ((k : ℝ) - Real.logb 2 (n + 1)) := by rfl
lemma kappa_le_iff (k n r : ℕ) : kappa k n ≤ r ↔ 2 ^ k ≤ (n + 1) * 2 ^ r := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [kappa_def, Nat.ceil_le, sub_le_iff_le_add, ← show Real.logb 2 ((2 : ℝ) ^ k) = k by
      rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ hl2.ne'], ← show Real.logb 2
      (((n : ℝ) + 1) * (2 : ℝ) ^ r) = r + Real.logb 2 (n + 1) by
      rw [Real.logb, Real.log_mul (by positivity) (by positivity), add_div, Real.log_pow,
        mul_div_cancel_right₀ _ hl2.ne', add_comm]; rfl,
    Real.logb_le_logb (by norm_num) (by positivity) (by positivity)]; norm_cast
lemma kappa_pos {k n : ℕ} (hn : n + 1 < 2 ^ k) : 0 < kappa k n := by
  by_contra h0; have h := (kappa_le_iff k n 0).mp (Nat.eq_zero_of_not_pos h0).le
  rw [pow_zero, mul_one] at h; omega

private lemma one_le_mul_rpow_iff_kappa_le {k n r : ℕ} (hr : r ≤ k) :
    (1 : ℝ) ≤ (n + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ) + (r : ℤ)) ↔ kappa k n ≤ r := by
  rw [show -(k : ℤ) + (r : ℤ) = -((k - r : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
    le_mul_inv_iff₀ (by positivity), one_mul, kappa_le_iff,
    show ((2 : ℝ) ^ (k - r) ≤ (n : ℝ) + 1 ↔ 2 ^ (k - r) ≤ n + 1) by norm_cast]
  exact ⟨fun h ↦ (Nat.sub_add_cancel hr ▸ pow_add 2 (k - r) r) ▸ Nat.mul_le_mul_right _ h,
    fun h ↦ Nat.le_of_mul_le_mul_right
      (by rwa [← pow_add, Nat.sub_add_cancel hr]) (by positivity)⟩

private lemma coverageVal_uniform_pow2 (k n : ℕ) (hn : n + 1 ≤ 2 ^ k) :
    coverageVal uniqAcc n (fun a : Fin k → ZMod 2 ↦
        (PMF.uniformFintype (Fin k → ZMod 2) a).toReal) = (n + 1 : ℝ) / (2 ^ k : ℕ) := by
  let f : (Fin k → ZMod 2) → ℝ := fun a ↦ (PMF.uniformFintype (Fin k → ZMod 2) a).toReal
  refine le_antisymm ?_ ?_
  · obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal uniqAcc n f
    rw [← hL]; simp_rw [f, uniform_fin_zmod2_toReal, ← Finset.mul_sum, inv_mul_eq_div,
      show ∑ a : Fin k → ZMod 2, cov uniqAcc a L.val = L.val.card by simp [cov_uniqAcc]]
    exact div_le_div_of_nonneg_right (by exact_mod_cast L.card_le) (by positivity)
  · obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (n := n + 1)
      (s := (Finset.univ : Finset (Fin k → ZMod 2))) (by simpa [ZMod.card 2] using hn)
    exact (le_of_eq (by simp_rw [f, uniform_fin_zmod2_toReal, ← Finset.mul_sum, show
      ∑ a : Fin k → ZMod 2, cov uniqAcc a S = n + 1 by simp [cov_uniqAcc, hS]]; ring)).trans
      (sum_cov_le_coverageVal uniqAcc n f ⟨S, hS.le⟩)

/-- Zero-error list rate–distortion value $\mathcal{R}_n(q, 1) = k - \log_2(n + 1)$ for uniform
$W \in \mathbb{F}_2^d$ and rank-$k$ target $A = TW$ when $n + 1 < 2^k$. -/
theorem Rn_targetAcc_zero_error {d k : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    {n : ℕ} (hn : n + 1 < 2 ^ k) :
    Rn (targetAcc T) n (PMF.uniformFintype (Fin d → ZMod 2)) 1 =
      (k : ℝ) - Real.logb 2 (n + 1) := by
  set qW := PMF.uniformFintype (Fin d → ZMod 2); set qA := PMF.uniformFintype (Fin k → ZMod 2)
  have hval : (k : ℝ) - Real.logb 2 (n + 1) = Real.logb 2 ((2 ^ k : ℝ) / (n + 1)) := by
    symm; rw [Real.logb, Real.log_div (by positivity) (by positivity), Real.log_pow, sub_div,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']; rfl
  have hcov : coverageVal (targetAcc T) n (fun w ↦ (qW w).toReal) =
      (n + 1 : ℝ) / (2 ^ k : ℕ) := by
    rw [coverageVal_targetAcc_eq_uniqAcc, ← targetMarginal_def,
      targetMarginal_eq_uniform_of_rank hT]; exact coverageVal_uniform_pow2 k n hn.le
  have hlt1 : (n + 1 : ℝ) / (2 ^ k : ℕ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast hn)
  have hlow : (k : ℝ) - Real.logb 2 (n + 1) ≤ Rn (targetAcc T) n qW 1 := by
    have hd := thm2_dual_weak (targetAcc T) n qW (targetAcc_exists T) ⟨zero_le_one, le_rfl⟩
      (r := qW) Set.Subset.rfl
    rw [klPMF_self, sub_zero, hcov, klp_of_lt hlt1, klb_eq_logb, sub_self, zero_mul, add_zero,
      one_mul, one_div_div] at hd; exact hval ▸ by simpa using hd
  have hex_A : ∀ a : Fin k → ZMod 2, ∃ y, uniqAcc a y = true := fun a ↦ ⟨a, by simp⟩
  have hRnA : Rn uniqAcc n qA 1 = (k : ℝ) - Real.logb 2 (n + 1) := by
    rw [transitive_attains (Γ := Equiv.Perm (Fin k → ZMod 2)) uniqAcc
        (fun g a y ↦ by simp [uniqAcc_def, Equiv.Perm.smul_def]) hex_A n ⟨zero_le_one, le_rfl⟩,
      coverageVal_uniform_pow2 k n hn.le, klp_of_lt hlt1, klb_eq_logb]; simp [← hval]
  obtain ⟨WA, hWA_cov, hWA_I⟩ := Rn_attained uniqAcc n qA hex_A le_rfl
  let W : DiscreteChannel (Fin d → ZMod 2) (ListCand (Fin k → ZMod 2) n) := fun w ↦ WA (T *ᵥ w)
  have hm_eq : qW.map T.mulVec = qA := targetMarginal_eq_uniform_of_rank hT
  have havg (g : (Fin k → ZMod 2) → ℝ) :
      (∑ w : Fin d → ZMod 2, (qW w).toReal * g (T *ᵥ w)) = ∑ a, (qA a).toReal * g a :=
    (sum_toReal_mul_comp qW T.mulVec g).trans (by rw [hm_eq])
  have hW_cov : 1 ≤ listCov (targetAcc T) qW W := by
    refine hWA_cov.trans_eq ?_; rw [listCov_def, listCov_def, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun L _ ↦ by simpa [W, mul_assoc, cov_def, covers_def,
      targetAcc_def] using (havg fun a ↦ (WA a L).toReal * cov uniqAcc a L.val).symm
  have hW_I : channelMutualInfo qW W = channelMutualInfo qA WA := by
    rw [channelMutualInfo_def, channelMutualInfo_def,
      show channelOutputPMF qW W = channelOutputPMF qA WA by
        rw [channelOutputPMF_def, channelOutputPMF_def, ← hm_eq, PMF.bind_map]; rfl]
    congr 2; exact havg fun a ↦ pmfShannonEntropyReal (WA a)
  exact le_antisymm ((Rn_le_of_le_listCov (targetAcc T) n qW hW_cov).trans_eq
    (hW_I.trans (hWA_I.trans hRnA))) hlow

lemma kappa_eq_ceil_Rn {d k : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    {n : ℕ} (hn : n + 1 < 2 ^ k) :
    kappa k n = Nat.ceil (Rn (targetAcc T) n (PMF.uniformFintype (Fin d → ZMod 2)) 1) := by
  rw [Rn_targetAcc_zero_error hT hn, kappa_def]

/-- Minimum hard source-call cap $b_n = \min \{b : \rho_b \ge \kappa\}$ for zero error under at
most $n$ verifications when feasible ($\rho_J \ge \kappa$). -/
def minHardCap {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) (hfeas : kappa k n ≤ rhoB T v J) : ℕ :=
  @Nat.find (fun b ↦ kappa k n ≤ rhoB T v b) _ ⟨J, hfeas⟩
lemma minHardCap_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) (hfeas : kappa k n ≤ rhoB T v J) :
    minHardCap T v n hfeas = @Nat.find (fun b ↦ kappa k n ≤ rhoB T v b) _ ⟨J, hfeas⟩ := by rfl
private lemma minHardCap_spec {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) (hfeas : kappa k n ≤ rhoB T v J) :
    kappa k n ≤ rhoB T v (minHardCap T v n hfeas) :=
  @Nat.find_spec (fun b ↦ kappa k n ≤ rhoB T v b) _ ⟨J, hfeas⟩
private lemma minHardCap_le {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) (hfeas : kappa k n ≤ rhoB T v J) {b : ℕ}
    (hb : kappa k n ≤ rhoB T v b) : minHardCap T v n hfeas ≤ b :=
  @Nat.find_min' (fun b ↦ kappa k n ≤ rhoB T v b) _ ⟨J, hfeas⟩ b hb

/-- **Corollary 11 (hard-cap characterization)**: zero-error rectangular-cap accuracy equals `1`
if and only if $\rho_b \ge \kappa$. -/
theorem cor11_hardcap_iff {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (b n : ℕ) :
    sSup {x : ℝ | ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
        t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.qdepth ≤ b ∧ t.toProto.vdepth ≤ n ∧
        x = t.toProto.pAcc (targetAcc T) exactVerifier
          (PMF.uniformFintype (Fin d → ZMod 2))} = 1 ↔ kappa k n ≤ rhoB T v b := by
  rw [thm9_rect hT v b n, min_eq_left_iff]
  exact one_le_mul_rpow_iff_kappa_le (le_trans (rhoB_le_rank T v b) hT.le)

/-- **Corollary 11 (infeasibility when $\rho_J < \kappa$)**: no finite hard cap attains
zero error. -/
theorem cor11_infeasible {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) {n : ℕ} (hinfeas : rhoB T v J < kappa k n) (b : ℕ) :
    sSup {x : ℝ | ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
        t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.qdepth ≤ b ∧ t.toProto.vdepth ≤ n ∧
        x = t.toProto.pAcc (targetAcc T) exactVerifier
          (PMF.uniformFintype (Fin d → ZMod 2))} < 1 := by
  refine lt_of_le_of_ne (by rw [thm9_rect hT v b n]; exact min_le_left _ _) fun heq ↦ ?_
  have hk := (cor11_hardcap_iff hT v b n).mp heq
  have := (rhoB_eq_rhoB_min T v b).symm ▸ rhoB_mono T v (min_le_right b J); omega

/-- **Corollary 11 (minimum hard cap $b_n$)**: when feasible, cap `b` suffices iff
`minHardCap ≤ b`. -/
theorem cor11_hardcap_min_iff {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (b n : ℕ) (hfeas : kappa k n ≤ rhoB T v J) :
    sSup {x : ℝ | ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
        t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.qdepth ≤ b ∧ t.toProto.vdepth ≤ n ∧
        x = t.toProto.pAcc (targetAcc T) exactVerifier
          (PMF.uniformFintype (Fin d → ZMod 2))} = 1 ↔ minHardCap T v n hfeas ≤ b := by
  rw [cor11_hardcap_iff hT v b n]
  exact ⟨minHardCap_le T v n hfeas, fun h ↦ (minHardCap_spec T v n hfeas).trans (rhoB_mono T v h)⟩

/-- At the minimal hard cap $b_n$, the profile hits $\kappa$ with equality:
$\rho_{b_n} = \kappa$. -/
theorem cor11_rhoB_minHardCap_eq_kappa {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) (hfeas : kappa k n ≤ rhoB T v J) :
    rhoB T v (minHardCap T v n hfeas) = kappa k n := by
  have hspec := minHardCap_spec T v n hfeas
  cases hbn : minHardCap T v n hfeas with
  | zero => rw [hbn, rhoB_zero] at hspec; rw [rhoB_zero]; omega
  | succ b' =>
      have hlt : rhoB T v b' < kappa k n :=
        Nat.lt_of_not_le fun h ↦ by have := minHardCap_le T v n hfeas h; omega
      have := rhoB_succ_le T v b'; rw [hbn] at hspec; omega

/-- **Corollary 11 (nuisance excess)**: $b_n - \kappa = b_n - \rho_{b_n} = |S| - \rho(S)$ for any
optimal subset `S` attaining `rhoB T v b_n`. -/
theorem cor11_excess_eq_nuisance {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) (hfeas : kappa k n ≤ rhoB T v J) :
    kappa k n ≤ minHardCap T v n hfeas ∧
      minHardCap T v n hfeas - kappa k n =
        minHardCap T v n hfeas - rhoB T v (minHardCap T v n hfeas) ∧
      ∀ S : Finset (Fin J), S.card ≤ minHardCap T v n hfeas →
        rho T v S = rhoB T v (minHardCap T v n hfeas) →
        S.card = minHardCap T v n hfeas ∧
          minHardCap T v n hfeas - kappa k n = S.card - rho T v S := by
  have hrho := cor11_rhoB_minHardCap_eq_kappa T v n hfeas
  refine ⟨hrho ▸ rhoB_le_budget T v _, by rw [hrho], fun S hS hrhoS ↦ ?_⟩
  have hc : S.card = minHardCap T v n hfeas :=
    le_antisymm hS (minHardCap_le T v n hfeas (hrho ▸ hrhoS ▸ rho_le_rhoB T v le_rfl))
  exact ⟨hc, by rw [hc, hrhoS, hrho]⟩

private lemma pmf_sum_mul_eq_one_pointwise {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a, f a ≤ 1) (hsum : ∑ a, (μ a).toReal * f a = 1) {a : α} (ha : μ a ≠ 0) :
    f a = 1 :=
  (sub_eq_zero.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hf x))).mp (by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, μ.sum_toReal_eq_one, hsum, sub_self])
    a (Finset.mem_univ a))).resolve_left (ENNReal.toReal_pos ha (μ.apply_ne_top a)).ne')).symm
private lemma targetOnly_fiber_rho_ge {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) (n : ℕ)
    (t : Proto (Fin d → ZMod 2) (Fin k → ZMod 2) (ZMod 2)) (tr : List (Fin J × ZMod 2))
    (hto : t.IsTargetOnly) (hv : t.vdepth ≤ n) (w : Fin d → ZMod 2)
    (hw : ∀ p ∈ tr, v p.1 ⬝ᵥ w = p.2) (hacc : ∀ w' : Fin d → ZMod 2,
      (∀ p ∈ tr, v p.1 ⬝ᵥ w' = p.2) → t.acc (targetAcc T) exactVerifier w' = 1) :
    kappa k n ≤ rho T v (tr.map Prod.fst).toFinset := by
  let S := (tr.map Prod.fst).toFinset; let z : S → ZMod 2 := fun j ↦ v j.1 ⬝ᵥ w
  have hne : (sourceFiber v S z).Nonempty := ⟨w, (mem_sourceFiber v S z w).mpr rfl⟩
  have hle := (show t.pSucc (targetAcc T) exactVerifier (sourceFiberPMF v S z hne) n = 1 by
    rw [Proto.pSucc_def]
    refine (Finset.sum_congr rfl fun w' _ ↦ ?_).trans (sourceFiberPMF v S z hne).sum_toReal_eq_one
    by_cases hw' : w' ∈ sourceFiber v S z
    · rw [Proto.succ_eq_acc_of_vdepth_le _ _ hv w', hacc w' fun p hp ↦ by
        simpa [bankSubmatrix_mulVec, z, hw p hp] using
          congr_fun ((mem_sourceFiber v S z w').mp hw')
            ⟨p.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩, mul_one]
    · simp [hw']) ▸ prop1_upper (targetAcc T) (sourceFiberPMF v S z hne) hto.isBlind n
  rw [coverageVal_sourceFiberPMF_of_rank hT] at hle
  exact (one_le_mul_rpow_iff_kappa_le ((rho_le_rank _ _ _).trans hT.le)).mp (le_min_iff.mp hle).2
private lemma proto_ecalls_nonneg_targetAcc {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) :
    ∀ (u : Proto (Fin d → ZMod 2) (Fin k → ZMod 2) (ZMod 2)) (w : Fin d → ZMod 2),
      0 ≤ u.ecalls (targetAcc T) exactVerifier w
  | .stop _, _ => le_rfl
  | .verify _ _, _ | .rand _ _, _ => Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg_targetAcc T _ _)
  | .call _ _, _ => add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg_targetAcc T _ _))

private lemma sourceFirst_leaf_feasible_and_ecalls {d k J : ℕ}
    {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) :
    ∀ (t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2))
      (tr : List (Fin J × ZMod 2)),
      t.RespectsBank (linearSourceBank v) tr → t.toProto.IsSourceFirst → t.toProto.vdepth ≤ n →
      ∀ w : Fin d → ZMod 2, (∀ p ∈ tr, v p.1 ⬝ᵥ w = p.2) →
      (∀ w' : Fin d → ZMod 2, (∀ p ∈ tr, v p.1 ⬝ᵥ w' = p.2) →
        t.toProto.acc (targetAcc T) exactVerifier w' = 1) →
      kappa k n ≤ rhoB T v J ∧
        ∀ b_req : ℕ, (∀ S' : Finset (Fin J), kappa k n ≤ rho T v S' → b_req ≤ S'.card) →
          (b_req : ℝ) ≤ ((tr.map Prod.fst).toFinset.card : ℝ) +
            t.toProto.ecalls (targetAcc T) exactVerifier w
  | .stop _, tr, _, _, hv, w, hw, hacc =>
      have hkS := targetOnly_fiber_rho_ge hT v n _ tr (by simp) hv w hw hacc
      ⟨hkS.trans (rho_le_rhoB T v ((Finset.card_le_univ _).trans_eq (Fintype.card_fin J))),
        fun _ hb ↦ by
          simpa [FixedProto.toProto_stop, Proto.ecalls_stop] using
            (Nat.cast_le (α := ℝ)).mpr (hb _ hkS)⟩
  | .verify y next, tr, _, hsf, hv, w, hw, hacc =>
      have hkS := targetOnly_fiber_rho_ge hT v n _ tr
        (by simpa [FixedProto.toProto_verify] using hsf) hv w hw hacc
      ⟨hkS.trans (rho_le_rhoB T v ((Finset.card_le_univ _).trans_eq (Fintype.card_fin J))),
        fun b_req hb ↦ by
          have : (b_req : ℝ) ≤ (tr.map Prod.fst).toFinset.card := by exact_mod_cast hb _ hkS
          linarith [proto_ecalls_nonneg_targetAcc T (FixedProto.verify y next).toProto w]⟩
  | .call req K g, tr, hB, hsf, hv, w, hw, hacc => by
      let z₀ := v req ⬝ᵥ w
      obtain ⟨hfeas, hih⟩ := sourceFirst_leaf_feasible_and_ecalls hT v n (g z₀)
        (tr ++ [(req, z₀)]) (hB.2.2 z₀) (hsf z₀)
        ((Finset.le_sup (f := fun z ↦ (g z).toProto.vdepth) (Finset.mem_univ z₀)).trans
          (by simpa [FixedProto.toProto_call, Proto.vdepth_call] using hv)) w
        (fun p hp ↦ (List.mem_append.mp hp).elim (hw p) fun h ↦ (List.mem_singleton.mp h) ▸ rfl)
        fun w' hw'' ↦ by
          have h1 := hacc w' fun p hp ↦ hw'' p (List.mem_append_left _ hp)
          rwa [FixedProto.toProto_call, Proto.acc_call, hB.2.1, linearSourceBank_kernel,
            sum_pure_toReal_mul, hw'' (req, z₀) (by simp)] at h1
      have hcard : (((tr ++ [(req, z₀)]).map Prod.fst).toFinset.card : ℝ) ≤
          (tr.map Prod.fst).toFinset.card + 1 := by
        simpa [Finset.union_singleton] using
          (Nat.cast_le (α := ℝ)).mpr (Finset.card_insert_le req (tr.map Prod.fst).toFinset)
      refine ⟨hfeas, fun b_req hb ↦ ?_⟩
      rw [FixedProto.toProto_call, Proto.ecalls_call, hB.2.1, linearSourceBank_kernel,
        sum_pure_toReal_mul]; linarith [hih b_req hb]
  | .rand μ g, tr, hB, hsf, hv, w, hw, hacc => by
      have hacc_z (z : ZMod 2) (hz : μ z ≠ 0) (w' : Fin d → ZMod 2)
          (hw' : ∀ p ∈ tr, v p.1 ⬝ᵥ w' = p.2) :
          (g z).toProto.acc (targetAcc T) exactVerifier w' = 1 :=
        pmf_sum_mul_eq_one_pointwise μ _ (fun z' ↦ acc_targetAcc_le_one T (g z').toProto w')
          (by simpa [FixedProto.toProto_rand, Proto.acc_rand] using hacc w' hw') hz
      have hv_z (z : ZMod 2) : (g z).toProto.vdepth ≤ n :=
        (Finset.le_sup (f := fun z' ↦ (g z').toProto.vdepth) (Finset.mem_univ z)).trans
          (by simpa [FixedProto.toProto_rand, Proto.vdepth_rand] using hv)
      obtain ⟨z₀, hz₀⟩ := μ.support_nonempty
      refine ⟨(sourceFirst_leaf_feasible_and_ecalls hT v n (g z₀) tr (hB z₀) (hsf z₀)
        (hv_z z₀) w hw (hacc_z z₀ ((μ.mem_support_iff z₀).mp hz₀))).1, fun b_req hb ↦ ?_⟩
      rw [FixedProto.toProto_rand, Proto.ecalls_rand]
      have hle := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ by
        change (μ z).toReal * (b_req : ℝ) ≤ (μ z).toReal * ((tr.map Prod.fst).toFinset.card +
          (g z).toProto.ecalls (targetAcc T) exactVerifier w)
        by_cases hz : μ z = 0; · simp [hz]
        · exact mul_le_mul_of_nonneg_left ((sourceFirst_leaf_feasible_and_ecalls hT v n (g z)
            tr (hB z) (hsf z) (hv_z z) w hw (hacc_z z hz)).2 b_req hb) ENNReal.toReal_nonneg
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_toReal_eq_one,
        one_mul] at hle; exact hle

private lemma fullSupport_pAcc_eq_one_iff {d k : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {t : Proto (Fin d → ZMod 2) (Fin k → ZMod 2) (ZMod 2)}
    (hp : 1 ≤ t.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)))
    (w : Fin d → ZMod 2) : t.acc (targetAcc T) exactVerifier w = 1 :=
  pmf_sum_mul_eq_one_pointwise (PMF.uniformFintype _) _ (acc_targetAcc_le_one T t)
    (le_antisymm ((PMF.uniformFintype _).sum_toReal_mul_le Finset.univ zero_le_one
        fun w' _ ↦ acc_targetAcc_le_one T t w')
      (by simpa [Proto.pAcc_def] using hp)) (by simp [PMF.uniformFintype_apply])

/-- **Corollary 11 (infeasibility of source-first zero error)**: if $\rho_J < \kappa$, no
source-first protocol achieves zero error within $n$ verifications. -/
theorem cor11_sourceFirst_infeasible {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) {n : ℕ} (hinfeas : rhoB T v J < kappa k n)
    (t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2))
    (hB : t.RespectsBank (linearSourceBank v) []) (hsf : t.toProto.IsSourceFirst)
    (hv : t.toProto.vdepth ≤ n) :
    t.toProto.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) < 1 := by
  by_contra h
  have := (sourceFirst_leaf_feasible_and_ecalls hT v n t [] hB hsf hv 0 (fun _ hp ↦ by simp at hp)
    fun w' _ ↦ fullSupport_pAcc_eq_one_iff (not_lt.mp h) w').1; omega

/-- **Corollary 11 (source-first expected calls lower bound)**: every zero-error source-first
protocol with `vdepth ≤ n` makes at least `minHardCap` calls in every world (and expectation). -/
theorem cor11_sourceFirst_ecalls_ge {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) {n : ℕ} (hfeas : kappa k n ≤ rhoB T v J)
    (t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2))
    (hB : t.RespectsBank (linearSourceBank v) []) (hsf : t.toProto.IsSourceFirst)
    (hv : t.toProto.vdepth ≤ n) (hacc : 1 ≤ t.toProto.pAcc (targetAcc T) exactVerifier
      (PMF.uniformFintype (Fin d → ZMod 2))) :
    (∀ w : Fin d → ZMod 2,
        (minHardCap T v n hfeas : ℝ) ≤ t.toProto.ecalls (targetAcc T) exactVerifier w) ∧
      (minHardCap T v n hfeas : ℝ) ≤
        t.toProto.pEcalls (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) := by
  have hpt (w : Fin d → ZMod 2) :
      (minHardCap T v n hfeas : ℝ) ≤ t.toProto.ecalls (targetAcc T) exactVerifier w := by
    simpa using (sourceFirst_leaf_feasible_and_ecalls hT v n t [] hB hsf hv w
      (fun _ hp ↦ by simp at hp) fun w' _ ↦ fullSupport_pAcc_eq_one_iff hacc w').2
      (minHardCap T v n hfeas) fun S' hS' ↦
        minHardCap_le T v n hfeas (hS'.trans (rho_le_rhoB T v le_rfl))
  refine ⟨hpt, ?_⟩; rw [Proto.pEcalls_def]
  have h1 : (minHardCap T v n hfeas : ℝ) = ∑ w : Fin d → ZMod 2,
      (PMF.uniformFintype (Fin d → ZMod 2) w).toReal * (minHardCap T v n hfeas : ℝ) := by
    rw [← Finset.sum_mul, (PMF.uniformFintype _).sum_toReal_eq_one, one_mul]
  exact h1 ▸ Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hpt w) ENNReal.toReal_nonneg

/-- **Corollary 11 (source-first attainment)**: a fixed optimal subset of size `minHardCap`
attains zero error, `vdepth ≤ n`, and `pEcalls = minHardCap`. -/
theorem cor11_sourceFirst_ecalls_attain {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) {n : ℕ} (hfeas : kappa k n ≤ rhoB T v J) :
    ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
      t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.IsSourceFirst ∧
      t.toProto.qdepth ≤ minHardCap T v n hfeas ∧ t.toProto.vdepth ≤ n ∧
      t.toProto.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) = 1 ∧
      (∀ w : Fin d → ZMod 2,
        t.toProto.ecalls (targetAcc T) exactVerifier w = minHardCap T v n hfeas) ∧
      t.toProto.pEcalls (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) =
        minHardCap T v n hfeas := by
  obtain ⟨S, hS, hrhoS⟩ := exists_subset_rho_eq_rhoB T v (minHardCap T v n hfeas)
  have hs := fixedSetTargetProto_spec T v S n
  have hcard := ((cor11_excess_eq_nuisance T v n hfeas).2.2 S hS hrhoS).1
  refine ⟨_, hs.1, hs.2.1, hs.2.2.2.1.trans hS, hs.2.2.2.2.1, ?_,
    fun w ↦ by rw [hs.2.2.2.2.2.2.1 w, hcard], ?_⟩
  · rw [hs.2.2.2.2.2.2.2, hT, hrhoS, cor11_rhoB_minHardCap_eq_kappa T v n hfeas, min_eq_left_iff]
    exact (one_le_mul_rpow_iff_kappa_le (le_trans ((cor11_rhoB_minHardCap_eq_kappa T v n hfeas) ▸
      rhoB_le_rank T v (minHardCap T v n hfeas)) hT.le)).mpr le_rfl
  · rw [Proto.pEcalls_def]; simp_rw [hs.2.2.2.2.2.2.1, hcard, ← Finset.sum_mul,
      (PMF.uniformFintype (Fin d → ZMod 2)).sum_toReal_eq_one, one_mul]

/-- Interleaved linear protocol of Section 3 / Appendix I (`k = 2`, `h = 0`, `n = 2`): verify
`00`, then `01`, and only if both are rejected call source `1` to distinguish `10` and `11`. -/
def interleaveExProto : FixedProto (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) (Fin 2) (ZMod 2) :=
  .verify ![0, 0] fun b₀ ↦ if b₀ then .stop ![0, 0] else
    .verify ![0, 1] fun b₁ ↦ if b₁ then .stop ![0, 1] else
      .call 1 (fun w ↦ PMF.pure (w 1)) fun z ↦ .stop ![1, z]
lemma interleaveExProto_def :
    interleaveExProto = .verify ![0, 0] (fun b₀ ↦ if b₀ then .stop ![0, 0] else
      .verify ![0, 1] fun b₁ ↦ if b₁ then .stop ![0, 1] else
        .call 1 (fun w ↦ PMF.pure (w 1)) fun z ↦ .stop ![1, z]) := by rfl

/-- **Corollary 11 (interleaved separation in a linear bank)**: at `k = 2, J = 2, n = 2` with
`T = 1`, `v = 1`, we have `kappa = 1`, `minHardCap = 1`, whereas `interleaveExProto` attains zero
error with `vdepth ≤ 2`, `qdepth ≤ 1`, and `Rn ≤ pEcalls = 1 / 2 < 1 = minHardCap`. -/
theorem cor11_interleave_example :
    let T : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let v : Fin 2 → Fin 2 → ZMod 2 := (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
    let qW := PMF.uniformFintype (Fin 2 → ZMod 2)
    T.rank = 2 ∧ kappa 2 2 = 1 ∧ ∃ hfeas : kappa 2 2 ≤ rhoB T v 2,
      minHardCap T v 2 hfeas = 1 ∧
      interleaveExProto.RespectsBank (linearSourceBank v) [] ∧
      interleaveExProto.toProto.vdepth ≤ 2 ∧
      interleaveExProto.toProto.qdepth ≤ 1 ∧
      interleaveExProto.toProto.pAcc (targetAcc T) exactVerifier qW = 1 ∧
      interleaveExProto.toProto.pEcalls (targetAcc T) exactVerifier qW = 1 / 2 ∧
      Rn (targetAcc T) 2 qW 1 = 2 - Real.logb 2 3 ∧
      Rn (targetAcc T) 2 qW 1 ≤ interleaveExProto.toProto.pEcalls (targetAcc T) exactVerifier qW ∧
      interleaveExProto.toProto.pEcalls (targetAcc T) exactVerifier qW <
        (minHardCap T v 2 hfeas : ℝ) := by
  intro T v qW
  have hT : T.rank = 2 := by simp [T]
  have hk : kappa 2 2 = 1 := le_antisymm ((kappa_le_iff 2 2 1).mpr (by decide))
    (Nat.pos_of_ne_zero fun h ↦ by have h4 := (kappa_le_iff 2 2 0).mp h.le; norm_num at h4)
  have hrho1 : rho T v {1} = 1 := by
    have hB_le : (bankSubmatrix v {1}).rank ≤ 1 := by
      simpa using Matrix.rank_le_card_height (bankSubmatrix v {1})
    have hTB : (Matrix.fromRows T (bankSubmatrix v {1})).rank = 2 := le_antisymm
      ((Matrix.rank_le_card_width _).trans_eq (by simp))
      (hT.symm.trans_le (rank_fromRows_ge_left T _))
    have hB1 : 1 ≤ (bankSubmatrix v {1}).rank := by
      by_contra h0; have hbot : rowSpan (bankSubmatrix v {1}) = ⊥ :=
        Submodule.finrank_eq_zero.mp (by rw [← rank_eq_finrank_rowSpan]; omega)
      have hv1 : v 1 ∈ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :=
        hbot ▸ Submodule.subset_span ⟨⟨1, Finset.mem_singleton_self 1⟩, rfl⟩
      rw [Submodule.mem_bot] at hv1; simpa [v] using congr_fun hv1 1
    rw [rho_def, hT, hTB]; omega
  have hfeas : kappa 2 2 ≤ rhoB T v 2 :=
    le_trans (by rw [hk, ← hrho1]) (rho_le_rhoB T v (by decide : ({1} : Finset _).card ≤ 2))
  have hmin : minHardCap T v 2 hfeas = 1 := le_antisymm
    (minHardCap_le T v 2 hfeas (le_trans (by rw [hk, ← hrho1])
      (rho_le_rhoB T v (by decide : ({1} : Finset _).card ≤ 1))))
    (Nat.pos_of_ne_zero fun h ↦ by
      have hs := minHardCap_spec T v 2 hfeas; rw [h, rhoB_zero, hk] at hs; omega)
  have hTw (w : Fin 2 → ZMod 2) : T *ᵥ w = w := by ext i; fin_cases i <;> simp [T]
  have hrun (w : Fin 2 → ZMod 2) :
      interleaveExProto.toProto.acc (targetAcc T) exactVerifier w = 1 ∧
      interleaveExProto.toProto.ecalls (targetAcc T) exactVerifier w =
        if w 0 = 1 then 1 else 0 := by
    rcases (by revert w; decide : w = ![0, 0] ∨ w = ![0, 1] ∨ w = ![1, 0] ∨ w = ![1, 1])
      with rfl | rfl | rfl | rfl <;>
      simp [interleaveExProto_def, targetAcc_def, uniqAcc_def, exactVerifier_apply, hTw,
        PMF.pure_apply]
  have hpE : interleaveExProto.toProto.pEcalls (targetAcc T) exactVerifier qW = 1 / 2 := by
    rw [Proto.pEcalls_def]; dsimp only [qW]
    simp_rw [fun w ↦ (hrun w).2, uniform_fin_zmod2_toReal]
    rw [show (Finset.univ : Finset (Fin 2 → ZMod 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by
      decide]; simp; norm_num
  have hRn : Rn (targetAcc T) 2 qW 1 = 2 - Real.logb 2 3 := by
    have h := Rn_targetAcc_zero_error hT (n := 2) (by norm_num); norm_num at h; exact h
  have hlog_le : 2 - Real.logb 2 3 ≤ 1 / 2 := by
    have h89 := Real.log_le_log (by positivity) (by norm_num : (2 : ℝ) ^ 3 ≤ 3 ^ 2)
    rw [Real.log_pow, Real.log_pow] at h89; norm_num at h89
    rw [Real.logb]; have : (3 : ℝ) / 2 ≤ Real.log 3 / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith); linarith
  exact ⟨hT, hk, hfeas, hmin, by
      simp only [interleaveExProto_def, FixedProto.respectsBank_verify]
      exact ⟨trivial, trivial, trivial, funext fun w ↦ congrArg PMF.pure
        (by simp [v, dotProduct, Fin.sum_univ_two]), fun _ ↦ trivial⟩,
    by rw [interleaveExProto_def]; decide, by rw [interleaveExProto_def]; decide,
    by rw [Proto.pAcc_def]; simp_rw [fun w ↦ (hrun w).1, mul_one]; exact qW.sum_toReal_eq_one,
    hpE, hRn, by rw [hRn, hpE]; exact hlog_le, by rw [hpE, hmin]; norm_num⟩

end Corollary11AndInterleavedExample

end Papers.arxiv_2610_12211

end
