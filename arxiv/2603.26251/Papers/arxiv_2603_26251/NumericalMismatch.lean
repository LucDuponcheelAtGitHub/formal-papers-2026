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

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
public import PaperLib.Combinatorics.SpectralGraph.Steklov
public import Papers.arxiv_2603_26251.SharpLambda2

import Papers.arxiv_2603_26251.DirichletToNeumann
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Papers.arxiv_2603_26251.EdgeStretching

/-!
# Extremal Mismatch Witnesses in `TS(8, 3)` and `TS(6, 4)` and Boundary-Case Counterexamples

This module formalizes the tree family `TS(ℓ, D)` of finite trees with `ℓ` leaves and maximum
degree at most `D`, proves the exact Steklov eigenvalues underlying the mismatch observation in
Section 3.2 (Observation 3.1, Figure 4) and Section 4 (Problem 4.1) of `arXiv:2603.26251v1`, and
establishes the finite boundary-case counterexamples documented in `README.md#formalization-notes`.

Specifically:
- Every tree in `TS(ℓ, D)` can be contracted to a homeomorphically irreducible tree in `TS(ℓ, D)`
  without decreasing any Steklov eigenvalue (`exists_no_deg_two_in_tsFamily`, Corollary 1.3).
- In `TS(8, 3)`, the unbalanced `(4, 2, 2)` tree `treeTS83Opt` has `λ₂ = 1 / 5`, strictly exceeding
  the balanced minimum-height `(3, 3, 2)` candidate `treeTS83Balanced` with
  `λ₂ = (7 - √17) / 16`.
- In `TS(6, 4)`, the unbalanced `(3, 1, 1, 1)` tree `treeTS64Opt` has `λ₂ = 2 / 5`, strictly
  exceeding both the `(2, 2, 1, 1)` four-branch balanced minimum-height candidate
  `treeTS64BalancedFour` and the `(2, 2, 2)` balanced candidate `treeTS64Balanced`, each having
  `λ₂ = 1 / 3`.
- On `K₂` (`⊤ : SimpleGraph (Fin 2)`), both vertices are adjacent leaves and `λ₂ = 2 > 1`,
  demonstrating that `3 ≤ Fintype.card V` is required in Corollary 2.3 and Theorem 1.8.
- On `SimpleGraph.balancedTree 1 ![1]` (`h = 1`, `m₀ = 1`), the depth-`0` root has degree `1` and
  belongs to `leafFinset`, demonstrating that `2 ≤ m 0` is required in Definition 1.5 for the
  leaf set to coincide with the depth-`h` level.
- On `P₃` (`SimpleGraph.starGraph (0 : Fin 3)`, `D = 2`, `ℓ = 2`), leaf `1` is a leaf centroid of
  degree `1`, showing why `exists_interior_leafCentroid` is needed in the proof of
  Theorem 1.4 before applying Lemma 2.11.

## Main declarations

- `Papers.arxiv_2603_26251.IsInTSFamily`, `isInTSFamily_def`, `isInTSFamily_iff`,
  `exists_no_deg_two_in_tsFamily`:
  membership in the tree family `TS(ℓ, D)` and reduction to trees without degree-two vertices.
- `Papers.arxiv_2603_26251.treeTS83Opt`, `isInTSFamily_treeTS83Opt`,
  `steklovEigenvalue_two_treeTS83Opt`:
  the `(4, 2, 2)` tree `T₁ ∈ TS(8, 3)` with `λ₂(T₁) = 1 / 5`.
- `Papers.arxiv_2603_26251.treeTS83Balanced`, `isInTSFamily_treeTS83Balanced`,
  `steklovEigenvalue_two_treeTS83Balanced`, `ts83_mismatch`:
  the balanced `(3, 3, 2)` tree `T_b^*(8, 3) ∈ TS(8, 3)` with `λ₂ = (7 - √17) / 16 < 1 / 5`.
- `Papers.arxiv_2603_26251.treeTS64Opt`, `isInTSFamily_treeTS64Opt`,
  `steklovEigenvalue_two_treeTS64Opt`, `treeTS64BalancedFour`,
  `isInTSFamily_treeTS64BalancedFour`, `steklovEigenvalue_two_treeTS64BalancedFour`,
  `treeTS64Balanced`, `isInTSFamily_treeTS64Balanced`, `steklovEigenvalue_two_treeTS64Balanced`,
  `ts64_mismatch`:
  the `(3, 1, 1, 1)`, `(2, 2, 1, 1)`, and `(2, 2, 2)` trees in `TS(6, 4)` with
  `λ₂ = 1 / 3 < 2 / 5`.
- `Papers.arxiv_2603_26251.k2_steklovEigenvalue_two_eq_two`,
  `Papers.arxiv_2603_26251.balancedTree_one_root_mem_leafFinset`,
  `Papers.arxiv_2603_26251.balancedTree_one_leafFinset_ne_last_level`,
  `Papers.arxiv_2603_26251.p3_leaf_is_leafCentroid_deg_one`:
  counterexamples for the `|V| = 2`, `m₀ = 1`, and `ℓ = 2` leaf-centroid boundary cases.

## Source correspondence

- Corollary 1.3, Problem 4.1 (`final2.tex:228-229, 756, 924-927`): `IsInTSFamily`,
  `isInTSFamily_def`, `isInTSFamily_iff`, `exists_no_deg_two_in_tsFamily`.
- Observation 3.1, Figure 4 (`final2.tex:800-878`): `treeTS83Opt`,
  `isInTSFamily_treeTS83Opt`, `steklovEigenvalue_two_treeTS83Opt`, `treeTS83Balanced`,
  `isInTSFamily_treeTS83Balanced`, `steklovEigenvalue_two_treeTS83Balanced`, `ts83_mismatch`,
  `treeTS64Opt`, `isInTSFamily_treeTS64Opt`, `steklovEigenvalue_two_treeTS64Opt`,
  `treeTS64BalancedFour`, `isInTSFamily_treeTS64BalancedFour`,
  `steklovEigenvalue_two_treeTS64BalancedFour`, `treeTS64Balanced`,
  `isInTSFamily_treeTS64Balanced`, `steklovEigenvalue_two_treeTS64Balanced`, `ts64_mismatch`.

## Formalization Notes

- On `K₂` (`Fintype.card V = 2`, `ℓ = 2`, `D = 1`), `k2_steklovEigenvalue_two_eq_two` shows
  `λ₂(K₂, δΩ) = 2 > 1 = min(1, 16 · 1 · 2 / 2)`, confirming that `3 ≤ Fintype.card V` is needed in
  Corollary 2.3 and Theorem 1.8.
- On `SimpleGraph.balancedTree 1 ![1]` (`h = 1`, `m₀ = 1`),
  `balancedTree_one_root_mem_leafFinset` shows that the root at depth `0` is also a leaf,
  confirming that `2 ≤ m 0` is needed in Definition 1.5 for the leaf set to equal the
  depth-`h` level.
- On `P₃` (`SimpleGraph.starGraph (0 : Fin 3)`, `D = 2`, `ℓ = 2`),
  `p3_leaf_is_leafCentroid_deg_one` shows that a leaf satisfies Lemma 2.10 while having
  degree `1 < 2`, confirming that `exists_interior_leafCentroid` is needed at `final2.tex:616-623`.
-/

public section

namespace Papers.arxiv_2603_26251

open Finset Matrix SimpleGraph

/-! ### 1. The `TS(ℓ, D)` Tree Family -/

/-- Membership in the family `TS(ℓ, D)` of finite trees `T` having `ℓ` leaves and maximum degree
at most `D` (`final2.tex:756`, `prob:TS`). -/
@[nolint defsWithUnderscore]
def IsInTSFamily {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (ℓ D : ℕ) : Prop :=
  T.IsTree ∧ T.leafFinset.card = ℓ ∧ T.maxDegree ≤ D

/-- Definitional expansion of `IsInTSFamily`. -/
theorem isInTSFamily_def {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (ℓ D : ℕ) :
    IsInTSFamily T ℓ D = (T.IsTree ∧ T.leafFinset.card = ℓ ∧ T.maxDegree ≤ D) :=
  propext Iff.rfl

/-- Logical equivalence characterizing `IsInTSFamily`. -/
@[simp, grind =]
theorem isInTSFamily_iff {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (ℓ D : ℕ) :
    IsInTSFamily T ℓ D ↔ T.IsTree ∧ T.leafFinset.card = ℓ ∧ T.maxDegree ≤ D := Iff.rfl

/-- **Degree-two elimination in `TS(ℓ, D)` (`cor:deg2`, `final2.tex:228-229`)**: for every tree
`T ∈ TS(ℓ, D)`, there exists a tree `T' ∈ TS(ℓ, D)` on `Fin n` (`n ≤ Fintype.card V`) having no
vertex of degree `2` and satisfying `λ_k(T, δΩ) ≤ λ_k(T', δΩ')` for all `1 ≤ k ≤ ℓ`. -/
theorem exists_no_deg_two_in_tsFamily {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {ℓ D : ℕ} (hTS : IsInTSFamily T ℓ D) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj),
      n ≤ Fintype.card V ∧ IsInTSFamily T' ℓ D ∧ (∀ w : Fin n, T'.degree w ≠ 2) ∧
      ∀ k, 1 ≤ k → k ≤ ℓ →
        T.steklovEigenvalue T.leafFinset k ≤ T'.steklovEigenvalue T'.leafFinset k := by
  obtain ⟨hT, hℓ, hD⟩ := hTS
  obtain ⟨n, T', inst, hn, hT', hleaf', hmax', hdeg2, hle⟩ :=
    exists_no_deg_two_le_steklovEigenvalue hT
  exact ⟨n, T', inst, hn, ⟨hT', hleaf'.trans hℓ, hmax'.trans hD⟩, hdeg2,
    fun k hk1 hk2 ↦ hle k hk1 (hℓ.symm ▸ hk2)⟩

/-! ### 2. Private Finite-Tree and Spectral Verification Machinery -/

private lemma leafFinset_eq_filter_degree_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.leafFinset = Finset.univ.filter fun v ↦ G.degree v = 1 := by
  ext v
  rw [Finset.mem_filter, G.mem_leafFinset, G.isLeaf_iff_degree_eq_one]
  simp

private lemma isTree_of_lt_parent {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (parent : Fin (n + 1) → Fin (n + 1))
    (hparent : ∀ u : Fin (n + 1), u ≠ 0 → parent u < u)
    (hadj : ∀ u v : Fin (n + 1),
      G.Adj u v ↔ (u ≠ 0 ∧ parent u = v) ∨ (v ≠ 0 ∧ parent v = u)) :
    G.IsTree := by
  classical
  rw [G.isTree_iff_connected_and_card]
  have hreach : ∀ k (u : Fin (n + 1)), u.1 = k → G.Reachable 0 u := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hk
      by_cases hu : u = 0
      · subst hu; exact SimpleGraph.Reachable.refl 0
      · have hlt : (parent u).1 < k := hk ▸ hparent u hu
        have hadj_pu : G.Adj (parent u) u :=
          (hadj (parent u) u).mpr (Or.inr ⟨hu, rfl⟩)
        exact (ih (parent u).1 hlt (parent u) rfl).trans hadj_pu.reachable
  have hconn : G.Connected :=
    ⟨fun u v ↦ (hreach u.1 u rfl).symm.trans (hreach v.1 v rfl)⟩
  let φ : {u : Fin (n + 1) // u ≠ 0} → Sym2 (Fin (n + 1)) := fun u ↦ s(u.1, parent u.1)
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    rcases Sym2.eq_iff.mp huv with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have hu_lt : (parent u.1).1 < u.1.1 := hparent u.1 u.2
      have hv_lt : (parent v.1).1 < v.1.1 := hparent v.1 v.2
      have h1' : u.1.1 = (parent v.1).1 := congrArg Fin.val h1
      have h2' : (parent u.1).1 = v.1.1 := congrArg Fin.val h2
      omega
  have hφ_img : Finset.univ.image φ = G.edgeFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
      exact G.mem_edgeFinset.mpr ((hadj u.1 (parent u.1)).mpr (Or.inl ⟨u.2, rfl⟩))
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        rcases (hadj a b).mp (G.mem_edgeFinset.mp he) with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, Sym2.eq_swap⟩
  have hedge_card : G.edgeFinset.card = n := by
    rw [← hφ_img, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  refine ⟨hconn, ?_⟩
  rw [← G.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hedge_card, Nat.card_fin]

private lemma steklovEigenvalue_eq_of_eigenfunctions {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {δΩ : Finset V} {m : ℕ}
    (hm : δΩ.card = m) (hm_pos : 1 ≤ m) {μ : Fin m → ℝ} (hμ : Monotone μ)
    {f : Fin m → V → ℝ}
    (hf : ∀ i : Fin m, G.IsSteklovEigenfunction δΩ (μ i) (f i))
    (horth : ∀ i j : Fin m, i < j → μ i = μ j → ∑ x ∈ δΩ, f i x * f j x = 0)
    (k : Fin m) :
    G.steklovEigenvalue δΩ (k.1 + 1) = μ k := by
  let B := {x : V // x ∈ δΩ}
  have hne : δΩ.Nonempty := Finset.card_pos.mp (by omega)
  let Λ : Matrix B B ℝ := dtnMatrix G δΩ
  have hΛ : Λ.IsHermitian := isHermitian_dtnMatrix G δΩ
  have hΛ_tr : Λᵀ = Λ := by simpa using hΛ.eq
  let g : Fin m → B → ℝ := fun i b ↦ f i b.1
  have hg_spec : ∀ i : Fin m, g i ≠ 0 ∧ Λ *ᵥ g i = μ i • g i := fun i ↦ by
    obtain ⟨hne_i, _, heig_i⟩ := (isSteklovEigenfunction_iff_dtnMatrix hconn hne (μ i) (f i)).mp
      (hf i)
    exact ⟨hne_i, heig_i⟩
  have hg_orth : Pairwise fun i j ↦ g i ⬝ᵥ g j = 0 := by
    intro i j hij
    by_cases hμeq : μ i = μ j
    · have hsum : ∀ a b : Fin m, g a ⬝ᵥ g b = ∑ x ∈ δΩ, f a x * f b x := fun a b ↦ by
        simp only [dotProduct, g]
        exact Finset.sum_coe_sort δΩ fun x ↦ f a x * f b x
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [hsum]; exact horth i j hlt hμeq
      · rw [dotProduct_comm, hsum]; exact horth j i hgt hμeq.symm
    · have h1 : g i ⬝ᵥ (Λ *ᵥ g j) = μ j * (g i ⬝ᵥ g j) := by
        rw [(hg_spec j).2, dotProduct_smul, smul_eq_mul]
      have h2 : g i ⬝ᵥ (Λ *ᵥ g j) = μ i * (g i ⬝ᵥ g j) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΛ_tr,
          (hg_spec i).2, smul_dotProduct, smul_eq_mul]
      have hsub : (μ i - μ j) * (g i ⬝ᵥ g j) = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμeq)
  have hg_pos : ∀ i : Fin m, 0 < g i ⬝ᵥ g i := fun i ↦ by
    obtain ⟨b, hb⟩ := Function.ne_iff.mp (hg_spec i).1
    exact Finset.sum_pos' (fun x _ ↦ mul_self_nonneg (g i x))
      ⟨b, Finset.mem_univ b, mul_self_pos.mpr hb⟩
  let u : Fin m → B → ℝ := fun i ↦ (Real.sqrt (g i ⬝ᵥ g i))⁻¹ • g i
  have hu_eig : ∀ i : Fin m, Λ *ᵥ u i = μ i • u i := fun i ↦ by
    dsimp only [u]
    rw [Matrix.mulVec_smul, (hg_spec i).2, smul_comm]
  have hu_dot : ∀ i j : Fin m, u i ⬝ᵥ u j = if i = j then 1 else 0 := fun i j ↦ by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hpos := hg_pos i
      calc (Real.sqrt (g i ⬝ᵥ g i))⁻¹ * ((Real.sqrt (g i ⬝ᵥ g i))⁻¹ * (g i ⬝ᵥ g i))
          = (Real.sqrt (g i ⬝ᵥ g i) ^ 2)⁻¹ * (g i ⬝ᵥ g i) := by ring
        _ = 1 := by rw [Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · simp [hij, hg_orth hij]
  have hcardB : Fintype.card B = Fintype.card (Fin m) := by
    rw [Fintype.card_coe, hm, Fintype.card_fin]
  let e : B ≃ Fin m := Fintype.equivOfCardEq hcardB
  let A : Matrix (Fin m) (Fin m) ℝ := Λ.reindex e e
  have hA : A.IsHermitian := hΛ.reindex e
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun x i ↦ u i (e.symm x)
  have hU : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, U, Matrix.of_apply,
      Matrix.one_apply]
    rw [Equiv.sum_comp e.symm fun b ↦ u i b * u j b]
    exact hu_dot i j
  have hAU : ∀ x j : Fin m, (A * U) x j = μ j * u j (e.symm x) := fun x j ↦ by
    simp only [Matrix.mul_apply, A, Matrix.reindex_apply, Matrix.submatrix_apply, U,
      Matrix.of_apply]
    rw [Equiv.sum_comp e.symm fun b ↦ Λ (e.symm x) b * u j b]
    exact congrFun (hu_eig j) (e.symm x)
  have hUAU : Uᴴ * A * U = Matrix.diagonal μ := by
    ext i j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, hAU, U,
      Matrix.of_apply, Matrix.diagonal_apply]
    have hpull : (∑ x : Fin m, u i (e.symm x) * (μ j * u j (e.symm x))) =
        μ j * ∑ x : Fin m, u i (e.symm x) * u j (e.symm x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, Equiv.sum_comp e.symm fun b ↦ u i b * u j b]
    change μ j * (u i ⬝ᵥ u j) = if i = j then μ i else 0
    rw [hu_dot i j]
    split_ifs with hij
    · subst hij; ring
    · ring
  let kB : Fin (Fintype.card B) := ⟨k.1, by rw [Fintype.card_coe, hm]; exact k.2⟩
  let kF : Fin (Fintype.card (Fin m)) := ⟨k.1, by rw [Fintype.card_fin]; exact k.2⟩
  have hk_cast : Fin.cast (Fintype.card_congr e).symm kF = kB := Fin.ext rfl
  have hD : (Matrix.diagonal μ).IsHermitian := hUAU ▸ Matrix.isHermitian_conjTranspose_mul_mul U hA
  rw [← eigenvaluesInc_dtnMatrix_eq_steklovEigenvalue hconn hne kB, ← hk_cast,
    ← hΛ.eigenvaluesInc_reindex e kF,
    ← hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU kF,
    Matrix.IsHermitian.eigenvaluesInc_congr hUAU
      (Matrix.isHermitian_conjTranspose_mul_mul U hA) hD,
    Matrix.IsHermitian.eigenvaluesInc_diagonal hμ hD kF]
  rfl

private def intDiscreteLaplacian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → ℤ) (x : Fin n) : ℤ :=
  ∑ y : Fin n, if G.Adj x y then f x - f y else 0

private lemma discreteLaplacian_intCast {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → ℤ) (x : Fin n) :
    G.discreteLaplacian (fun y ↦ (f y : ℝ)) x = (intDiscreteLaplacian G f x : ℝ) := by
  rw [G.discreteLaplacian_apply_eq_sum, intDiscreteLaplacian]
  push_cast
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp

private def IsIntSteklovEigenfunction {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (num den : ℤ) (f : Fin n → ℤ) : Prop :=
  0 < den ∧ (∃ x ∈ B, f x ≠ 0) ∧
    ∀ x : Fin n, den * intDiscreteLaplacian G f x = if x ∈ B then num * f x else 0

private instance instDecidableIsIntSteklovEigenfunction {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (B : Finset (Fin n)) (num den : ℤ) (f : Fin n → ℤ) :
    Decidable (IsIntSteklovEigenfunction G B num den f) :=
  inferInstanceAs (Decidable (0 < den ∧ (∃ x ∈ B, f x ≠ 0) ∧
    ∀ x : Fin n, den * intDiscreteLaplacian G f x = if x ∈ B then num * f x else 0))

private lemma isSteklovEigenfunction_of_int {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {B : Finset (Fin n)} (hB : G.leafFinset = B) {num den : ℤ} {f : Fin n → ℤ}
    (h : IsIntSteklovEigenfunction G B num den f) :
    G.IsSteklovEigenfunction G.leafFinset ((num : ℝ) / (den : ℝ)) (fun y ↦ (f y : ℝ)) := by
  obtain ⟨hden, ⟨x₀, hx₀, hfx₀⟩, hlap⟩ := h
  have hdenR : (den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  rw [hB, G.isSteklovEigenfunction_iff]
  refine ⟨⟨x₀, hx₀, Int.cast_ne_zero.mpr hfx₀⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxR : (den : ℝ) * G.discreteLaplacian (fun y ↦ (f y : ℝ)) x = 0 := by
      rw [discreteLaplacian_intCast]
      have h0 : den * intDiscreteLaplacian G f x = 0 := by simpa [hx] using hlap x
      exact_mod_cast h0
    exact (mul_eq_zero.mp hxR).resolve_left hdenR
  · have hxR : (den : ℝ) * G.discreteLaplacian (fun y ↦ (f y : ℝ)) x =
        (num : ℝ) * (f x : ℝ) := by
      rw [discreteLaplacian_intCast]
      have h1 : den * intDiscreteLaplacian G f x = num * f x := by simpa [hx] using hlap x
      exact_mod_cast h1
    have hdiv : (num : ℝ) * (f x : ℝ) = (den : ℝ) * ((num : ℝ) / (den : ℝ) * (f x : ℝ)) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hdenR]
    exact mul_left_cancel₀ hdenR (hxR.trans hdiv)

private def IsQuadIntSteklovData {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (p q r : ℤ) (a b : Fin n → ℤ) : Prop :=
  0 < p ∧
    (∀ x : Fin n, p * intDiscreteLaplacian G a x = if x ∈ B then b x * r else 0) ∧
    (∀ x : Fin n, p * intDiscreteLaplacian G b x = if x ∈ B then p * a x + b x * q else 0)

private instance instDecidableIsQuadIntSteklovData {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (B : Finset (Fin n)) (p q r : ℤ) (a b : Fin n → ℤ) :
    Decidable (IsQuadIntSteklovData G B p q r a b) :=
  inferInstanceAs (Decidable (0 < p ∧
    (∀ x : Fin n, p * intDiscreteLaplacian G a x = if x ∈ B then b x * r else 0) ∧
    (∀ x : Fin n, p * intDiscreteLaplacian G b x = if x ∈ B then p * a x + b x * q else 0)))

private lemma isSteklovEigenfunction_of_quad_int {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {B : Finset (Fin n)} (hB : G.leafFinset = B) {p q r : ℤ} {σ : ℝ}
    (hquad : (p : ℝ) * σ ^ 2 = (q : ℝ) * σ + (r : ℝ)) {a b : Fin n → ℤ}
    (hne : ∃ x ∈ B, (a x : ℝ) + (b x : ℝ) * σ ≠ 0)
    (hdata : IsQuadIntSteklovData G B p q r a b) :
    G.IsSteklovEigenfunction G.leafFinset σ (fun y ↦ (a y : ℝ) + (b y : ℝ) * σ) := by
  obtain ⟨hp, hlapA, hlapB⟩ := hdata
  have hpR : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hlin : ∀ x : Fin n,
      G.discreteLaplacian (fun y ↦ (a y : ℝ) + (b y : ℝ) * σ) x =
        (intDiscreteLaplacian G a x : ℝ) + (intDiscreteLaplacian G b x : ℝ) * σ := fun x ↦ by
    rw [G.discreteLaplacian_apply_eq_sum, intDiscreteLaplacian, intDiscreteLaplacian]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hxy
    · ring
    · ring
  rw [hB, G.isSteklovEigenfunction_iff]
  refine ⟨hne, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have ha0 : p * intDiscreteLaplacian G a x = 0 := by simpa [hx] using hlapA x
    have hb0 : p * intDiscreteLaplacian G b x = 0 := by simpa [hx] using hlapB x
    have haR : (p : ℝ) * (intDiscreteLaplacian G a x : ℝ) = 0 := by exact_mod_cast ha0
    have hbR : (p : ℝ) * (intDiscreteLaplacian G b x : ℝ) = 0 := by exact_mod_cast hb0
    rw [hlin x, (mul_eq_zero.mp haR).resolve_left hpR, (mul_eq_zero.mp hbR).resolve_left hpR]
    ring
  · have ha1 : p * intDiscreteLaplacian G a x = b x * r := by simpa [hx] using hlapA x
    have hb1 : p * intDiscreteLaplacian G b x = p * a x + b x * q := by simpa [hx] using hlapB x
    have haR : (p : ℝ) * (intDiscreteLaplacian G a x : ℝ) = (b x : ℝ) * (r : ℝ) := by
      exact_mod_cast ha1
    have hbR : (p : ℝ) * (intDiscreteLaplacian G b x : ℝ) =
        (p : ℝ) * (a x : ℝ) + (b x : ℝ) * (q : ℝ) := by
      exact_mod_cast hb1
    have hmul : (p : ℝ) * G.discreteLaplacian (fun y ↦ (a y : ℝ) + (b y : ℝ) * σ) x =
        (p : ℝ) * (σ * ((a x : ℝ) + (b x : ℝ) * σ)) := by
      rw [hlin x]
      calc (p : ℝ) * ((intDiscreteLaplacian G a x : ℝ) + (intDiscreteLaplacian G b x : ℝ) * σ)
          = (p : ℝ) * (intDiscreteLaplacian G a x : ℝ) +
              ((p : ℝ) * (intDiscreteLaplacian G b x : ℝ)) * σ := by ring
        _ = (b x : ℝ) * (r : ℝ) + ((p : ℝ) * (a x : ℝ) + (b x : ℝ) * (q : ℝ)) * σ := by
            rw [haR, hbR]
        _ = (p : ℝ) * (a x : ℝ) * σ + (b x : ℝ) * ((q : ℝ) * σ + (r : ℝ)) := by ring
        _ = (p : ℝ) * (a x : ℝ) * σ + (b x : ℝ) * ((p : ℝ) * σ ^ 2) := by rw [← hquad]
        _ = (p : ℝ) * (σ * ((a x : ℝ) + (b x : ℝ) * σ)) := by ring
    exact mul_left_cancel₀ hpR hmul

private lemma steklovEigenvalue_eq_of_int_eigenfunctions {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) {B : Finset (Fin n)} (hB : G.leafFinset = B)
    (hm : B.card = m) (hm_pos : 1 ≤ m) {num den : Fin m → ℤ} {f : Fin m → Fin n → ℤ}
    (hden : ∀ i : Fin m, 0 < den i)
    (hmono_int : ∀ i j : Fin m, i ≤ j → num i * den j ≤ num j * den i)
    (heig : ∀ i : Fin m, G.IsSteklovEigenfunction G.leafFinset
      ((num i : ℝ) / (den i : ℝ)) (fun x ↦ (f i x : ℝ)))
    (horth_int : ∀ i j : Fin m, i < j → num i * den j = num j * den i →
      ∑ x ∈ B, f i x * f j x = 0)
    (k : Fin m) :
    G.steklovEigenvalue G.leafFinset (k.1 + 1) = (num k : ℝ) / (den k : ℝ) := by
  have hdenR_pos : ∀ i : Fin m, 0 < (den i : ℝ) := fun i ↦ Int.cast_pos.mpr (hden i)
  have hmono : Monotone (fun i : Fin m ↦ (num i : ℝ) / (den i : ℝ)) := fun i j hij ↦ by
    rw [div_le_div_iff₀ (hdenR_pos i) (hdenR_pos j)]
    exact_mod_cast hmono_int i j hij
  have horth : ∀ i j : Fin m, i < j →
      (num i : ℝ) / (den i : ℝ) = (num j : ℝ) / (den j : ℝ) →
      ∑ x ∈ G.leafFinset, (f i x : ℝ) * (f j x : ℝ) = 0 := fun i j hij hμ ↦ by
    have hcrossR : (num i : ℝ) * (den j : ℝ) = (num j : ℝ) * (den i : ℝ) :=
      (div_eq_div_iff (hdenR_pos i).ne' (hdenR_pos j).ne').mp hμ
    have hcross : num i * den j = num j * den i := by exact_mod_cast hcrossR
    rw [hB]
    exact_mod_cast horth_int i j hij hcross
  exact steklovEigenvalue_eq_of_eigenfunctions hconn (hB ▸ hm) hm_pos hmono heig horth k

/-! ### 3. Extremal Mismatch in `TS(8, 3)` (`obs:mismatch`, `fig:TS83`) -/

/-- Unbalanced tree `T₁ ∈ TS(8, 3)` (`fig:TS83` left) on `14` vertices with leaf split `(4, 2, 2)`
at its leaf-centroid root `0` and leaves `6..13`. -/
@[expose, nolint defsWithUnderscore]
def treeTS83Opt : SimpleGraph (Fin 14) where
  Adj u v :=
    (u, v) ∈ ([(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (2, 7),
      (3, 8), (3, 9), (4, 10), (4, 11), (5, 12), (5, 13)] : List (Fin 14 × Fin 14)) ∨
    (v, u) ∈ ([(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (2, 7),
      (3, 8), (3, 9), (4, 10), (4, 11), (5, 12), (5, 13)] : List (Fin 14 × Fin 14))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency on `treeTS83Opt`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTreeTS83OptAdj : DecidableRel treeTS83Opt.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u, v) ∈ ([(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (2, 7),
      (3, 8), (3, 9), (4, 10), (4, 11), (5, 12), (5, 13)] : List (Fin 14 × Fin 14)) ∨
    (v, u) ∈ ([(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (2, 7),
      (3, 8), (3, 9), (4, 10), (4, 11), (5, 12), (5, 13)] : List (Fin 14 × Fin 14))))

private def parentTS83Opt : Fin 14 → Fin 14 :=
  ![0, 0, 1, 1, 0, 0, 2, 2, 3, 3, 4, 4, 5, 5]

private def leavesTS83 : Finset (Fin 14) :=
  {6, 7, 8, 9, 10, 11, 12, 13}

private lemma leafFinset_treeTS83Opt : treeTS83Opt.leafFinset = leavesTS83 := by
  rw [leafFinset_eq_filter_degree_eq_one]
  decide

private lemma isTree_treeTS83Opt : treeTS83Opt.IsTree :=
  isTree_of_lt_parent parentTS83Opt (by decide) (by intro u v; revert u v; decide)

/-- The `(4, 2, 2)` tree `treeTS83Opt` belongs to `TS(8, 3)`. -/
theorem isInTSFamily_treeTS83Opt : IsInTSFamily treeTS83Opt 8 3 := by
  refine ⟨isTree_treeTS83Opt, ?_, treeTS83Opt.maxDegree_le_of_forall_degree_le 3 (by decide)⟩
  rw [leafFinset_treeTS83Opt]
  decide

private def eigNumTS83Opt : Fin 8 → ℤ :=
  ![0, 1, 1, 1, 1, 1, 1, 1]

private def eigDenTS83Opt : Fin 8 → ℤ :=
  ![1, 5, 3, 3, 1, 1, 1, 1]

private def eigvecsTS83Opt : Fin 8 → Fin 14 → ℤ
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => ![-2, 2, 4, 4, -4, -4, 5, 5, 5, 5, -5, -5, -5, -5]
  | 2 => ![0, 0, 2, -2, 0, 0, 3, 3, -3, -3, 0, 0, 0, 0]
  | 3 => ![0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 3, 3, -3, -3]
  | 4 => ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]
  | 7 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

/-- For the `(4, 2, 2)` tree `T₁ = treeTS83Opt ∈ TS(8, 3)`, `λ₂(T₁) = 1 / 5` (`obs:mismatch`). -/
theorem steklovEigenvalue_two_treeTS83Opt :
    treeTS83Opt.steklovEigenvalue treeTS83Opt.leafFinset 2 = 1 / 5 := by
  have heig : ∀ i : Fin 8, treeTS83Opt.IsSteklovEigenfunction treeTS83Opt.leafFinset
      ((eigNumTS83Opt i : ℝ) / (eigDenTS83Opt i : ℝ)) (fun x ↦ (eigvecsTS83Opt i x : ℝ)) := by
    intro i
    fin_cases i <;> exact isSteklovEigenfunction_of_int leafFinset_treeTS83Opt (by decide)
  have h := steklovEigenvalue_eq_of_int_eigenfunctions isTree_treeTS83Opt.connected
    leafFinset_treeTS83Opt (by decide) (by omega) (by decide) (by decide) heig (by decide)
    ⟨1, by omega⟩
  simpa [eigNumTS83Opt, eigDenTS83Opt] using h

/-- Balanced minimum-height candidate tree `T_b^*(8, 3) ∈ TS(8, 3)` (`fig:TS83` right) on `14`
vertices with leaf split `(3, 3, 2)` at root `0` and leaves `6..13`. -/
@[expose, nolint defsWithUnderscore]
def treeTS83Balanced : SimpleGraph (Fin 14) where
  Adj u v :=
    (u, v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 8), (4, 6), (4, 7),
      (2, 5), (2, 11), (5, 9), (5, 10), (3, 12), (3, 13)] : List (Fin 14 × Fin 14)) ∨
    (v, u) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 8), (4, 6), (4, 7),
      (2, 5), (2, 11), (5, 9), (5, 10), (3, 12), (3, 13)] : List (Fin 14 × Fin 14))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency on `treeTS83Balanced`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTreeTS83BalancedAdj : DecidableRel treeTS83Balanced.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u, v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 8), (4, 6), (4, 7),
      (2, 5), (2, 11), (5, 9), (5, 10), (3, 12), (3, 13)] : List (Fin 14 × Fin 14)) ∨
    (v, u) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 8), (4, 6), (4, 7),
      (2, 5), (2, 11), (5, 9), (5, 10), (3, 12), (3, 13)] : List (Fin 14 × Fin 14))))

private def parentTS83Balanced : Fin 14 → Fin 14 :=
  ![0, 0, 0, 0, 1, 2, 4, 4, 1, 5, 5, 2, 3, 3]

private lemma leafFinset_treeTS83Balanced : treeTS83Balanced.leafFinset = leavesTS83 := by
  rw [leafFinset_eq_filter_degree_eq_one]
  decide

private lemma isTree_treeTS83Balanced : treeTS83Balanced.IsTree :=
  isTree_of_lt_parent parentTS83Balanced (by decide) (by intro u v; revert u v; decide)

/-- The `(3, 3, 2)` balanced candidate `treeTS83Balanced` belongs to `TS(8, 3)`. -/
theorem isInTSFamily_treeTS83Balanced : IsInTSFamily treeTS83Balanced 8 3 := by
  refine ⟨isTree_treeTS83Balanced, ?_,
    treeTS83Balanced.maxDegree_le_of_forall_degree_le 3 (by decide)⟩
  rw [leafFinset_treeTS83Balanced]
  decide

private noncomputable def eigvalsTS83Balanced : Fin 8 → ℝ
  | 0 => 0
  | 1 => (7 - Real.sqrt 17) / 16
  | 2 => (21 - Real.sqrt 73) / 46
  | 3 => (21 + Real.sqrt 73) / 46
  | 4 => (7 + Real.sqrt 17) / 16
  | 5 => 1
  | 6 => 1
  | 7 => 1

private def antisymVecA : Fin 14 → ℤ :=
  ![0, 5, -5, 0, 7, -7, 8, 8, 8, -8, -8, -8, 0, 0]

private def antisymVecB : Fin 14 → ℤ :=
  ![0, -11, 11, 0, -9, 9, -8, -8, -24, 8, 8, 24, 0, 0]

private def symVecA : Fin 14 → ℤ :=
  ![-9, 11, 11, -49, 19, 19, 23, 23, 23, 23, 23, 23, -69, -69]

private def symVecB : Fin 14 → ℤ :=
  ![7, -29, -29, 79, -25, -25, -23, -23, -69, -23, -23, -69, 115, 115]

private def unitModeTS83Balanced : Fin 3 → Fin 14 → ℤ
  | 0 => ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]
  | 2 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

private noncomputable def eigvecsTS83Balanced : Fin 8 → Fin 14 → ℝ
  | 0 => fun _ ↦ (1 : ℤ)
  | 1 => fun x ↦ (antisymVecA x : ℝ) + (antisymVecB x : ℝ) * ((7 - Real.sqrt 17) / 16)
  | 2 => fun x ↦ (symVecA x : ℝ) + (symVecB x : ℝ) * ((21 - Real.sqrt 73) / 46)
  | 3 => fun x ↦ (symVecA x : ℝ) + (symVecB x : ℝ) * ((21 + Real.sqrt 73) / 46)
  | 4 => fun x ↦ (antisymVecA x : ℝ) + (antisymVecB x : ℝ) * ((7 + Real.sqrt 17) / 16)
  | 5 => fun x ↦ (unitModeTS83Balanced 0 x : ℝ)
  | 6 => fun x ↦ (unitModeTS83Balanced 1 x : ℝ)
  | 7 => fun x ↦ (unitModeTS83Balanced 2 x : ℝ)

private lemma sqrt17_bounds : (4 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 33 / 8 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma sqrt73_bounds : (17 / 2 : ℝ) < Real.sqrt 73 ∧ Real.sqrt 73 < 43 / 5 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma eigvalsTS83Balanced_strict_chain :
    eigvalsTS83Balanced 0 < eigvalsTS83Balanced 1 ∧
      eigvalsTS83Balanced 1 < eigvalsTS83Balanced 2 ∧
      eigvalsTS83Balanced 2 < eigvalsTS83Balanced 3 ∧
      eigvalsTS83Balanced 3 < eigvalsTS83Balanced 4 ∧
      eigvalsTS83Balanced 4 < eigvalsTS83Balanced 5 := by
  obtain ⟨h17_lo, h17_hi⟩ := sqrt17_bounds
  obtain ⟨h73_lo, h73_hi⟩ := sqrt73_bounds
  simp only [eigvalsTS83Balanced]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma monotone_eigvalsTS83Balanced : Monotone eigvalsTS83Balanced := by
  obtain ⟨h01, h12, h23, h34, h45⟩ := eigvalsTS83Balanced_strict_chain
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i <;> dsimp only [Fin.castSucc_mk, Fin.succ_mk, eigvalsTS83Balanced] at * <;> linarith

/-- For the balanced minimum-height tree `T_b^*(8, 3) = treeTS83Balanced ∈ TS(8, 3)`,
`λ₂(T_b^*(8, 3)) = (7 - √17) / 16` (`obs:mismatch`, `fig:TS83`). -/
theorem steklovEigenvalue_two_treeTS83Balanced :
    treeTS83Balanced.steklovEigenvalue treeTS83Balanced.leafFinset 2 =
      (7 - Real.sqrt 17) / 16 := by
  have hcard : treeTS83Balanced.leafFinset.card = 8 := isInTSFamily_treeTS83Balanced.2.1
  obtain ⟨h01, h12, h23, h34, h45⟩ := eigvalsTS83Balanced_strict_chain
  have hsq17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hsq73 : (Real.sqrt 73) ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hquad_anti : IsQuadIntSteklovData treeTS83Balanced leavesTS83
      8 7 (-1) antisymVecA antisymVecB := by decide
  have hquad_sym : IsQuadIntSteklovData treeTS83Balanced leavesTS83
      23 21 (-4) symVecA symVecB := by decide
  have hmem6 : (6 : Fin 14) ∈ leavesTS83 := by decide
  have heig : ∀ i : Fin 8, treeTS83Balanced.IsSteklovEigenfunction treeTS83Balanced.leafFinset
      (eigvalsTS83Balanced i) (eigvecsTS83Balanced i) := by
    intro i
    fin_cases i <;> dsimp only [eigvalsTS83Balanced, eigvecsTS83Balanced]
    · simpa using isSteklovEigenfunction_of_int (num := 0) (den := 1) (f := fun _ ↦ 1)
        leafFinset_treeTS83Balanced (by decide)
    · refine isSteklovEigenfunction_of_quad_int leafFinset_treeTS83Balanced ?_ ⟨6, hmem6, ?_⟩
        hquad_anti
      · push_cast; linear_combination (1 / 32 : ℝ) * hsq17
      · simp only [antisymVecA, antisymVecB, Matrix.cons_val]
        have hlt1 : (7 - Real.sqrt 17) / 16 < 1 := by
          simp only [eigvalsTS83Balanced] at h12 h23 h34 h45; linarith
        push_cast; linarith
    · refine isSteklovEigenfunction_of_quad_int leafFinset_treeTS83Balanced ?_ ⟨6, hmem6, ?_⟩
        hquad_sym
      · push_cast; linear_combination (1 / 92 : ℝ) * hsq73
      · simp only [symVecA, symVecB, Matrix.cons_val]
        have hlt1 : (21 - Real.sqrt 73) / 46 < 1 := by
          simp only [eigvalsTS83Balanced] at h23 h34 h45; linarith
        push_cast; linarith
    · refine isSteklovEigenfunction_of_quad_int leafFinset_treeTS83Balanced ?_ ⟨6, hmem6, ?_⟩
        hquad_sym
      · push_cast; linear_combination (1 / 92 : ℝ) * hsq73
      · simp only [symVecA, symVecB, Matrix.cons_val]
        have hlt1 : (21 + Real.sqrt 73) / 46 < 1 := by
          simp only [eigvalsTS83Balanced] at h34 h45; linarith
        push_cast; linarith
    · refine isSteklovEigenfunction_of_quad_int leafFinset_treeTS83Balanced ?_ ⟨6, hmem6, ?_⟩
        hquad_anti
      · push_cast; linear_combination (1 / 32 : ℝ) * hsq17
      · simp only [antisymVecA, antisymVecB, Matrix.cons_val]
        have hlt1 : (7 + Real.sqrt 17) / 16 < 1 := by
          simp only [eigvalsTS83Balanced] at h45; linarith
        push_cast; linarith
    · simpa using isSteklovEigenfunction_of_int (num := 1) (den := 1)
        (f := unitModeTS83Balanced 0) leafFinset_treeTS83Balanced (by decide)
    · simpa using isSteklovEigenfunction_of_int (num := 1) (den := 1)
        (f := unitModeTS83Balanced 1) leafFinset_treeTS83Balanced (by decide)
    · simpa using isSteklovEigenfunction_of_int (num := 1) (den := 1)
        (f := unitModeTS83Balanced 2) leafFinset_treeTS83Balanced (by decide)
  have horth_unit : ∀ a b : Fin 3, a < b →
      ∑ x ∈ leavesTS83, unitModeTS83Balanced a x * unitModeTS83Balanced b x = 0 := by decide
  have horth : ∀ i j : Fin 8, i < j → eigvalsTS83Balanced i = eigvalsTS83Balanced j →
      ∑ x ∈ treeTS83Balanced.leafFinset,
        eigvecsTS83Balanced i x * eigvecsTS83Balanced j x = 0 := by
    intro i j hij hμ
    rw [leafFinset_treeTS83Balanced]
    fin_cases i <;> fin_cases j <;> dsimp only at hij hμ ⊢
    all_goals try (exfalso; revert hij; decide)
    all_goals try (exfalso; simp only [eigvalsTS83Balanced] at hμ h01 h12 h23 h34 h45; linarith)
    · dsimp only [eigvecsTS83Balanced]
      exact_mod_cast horth_unit 0 1 (by decide)
    · dsimp only [eigvecsTS83Balanced]
      exact_mod_cast horth_unit 0 2 (by decide)
    · dsimp only [eigvecsTS83Balanced]
      exact_mod_cast horth_unit 1 2 (by decide)
  have h := steklovEigenvalue_eq_of_eigenfunctions isTree_treeTS83Balanced.connected hcard
    (by omega) monotone_eigvalsTS83Balanced heig horth ⟨1, by omega⟩
  simpa [eigvalsTS83Balanced] using h

/-- Mismatch in `TS(8, 3)` (`obs:mismatch`, `fig:TS83`): both `treeTS83Opt` and
`treeTS83Balanced` lie in `TS(8, 3)`, and `λ₂(T_b^*(8, 3)) < λ₂(T₁)`. -/
theorem ts83_mismatch :
    IsInTSFamily treeTS83Opt 8 3 ∧
      IsInTSFamily treeTS83Balanced 8 3 ∧
      treeTS83Balanced.steklovEigenvalue treeTS83Balanced.leafFinset 2 <
        treeTS83Opt.steklovEigenvalue treeTS83Opt.leafFinset 2 := by
  refine ⟨isInTSFamily_treeTS83Opt, isInTSFamily_treeTS83Balanced, ?_⟩
  rw [steklovEigenvalue_two_treeTS83Balanced, steklovEigenvalue_two_treeTS83Opt]
  obtain ⟨h17_lo, _⟩ := sqrt17_bounds
  linarith

/-! ### 4. Extremal Mismatch in `TS(6, 4)` (`obs:mismatch`) -/

/-- Unbalanced tree in `TS(6, 4)` on `8` vertices with leaf split `(3, 1, 1, 1)` at root `0` and
leaves `2..7` (`final2.tex:801, 808`). -/
@[expose, nolint defsWithUnderscore]
def treeTS64Opt : SimpleGraph (Fin 8) where
  Adj u v :=
    (u, v) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7)] : List (Fin 8 × Fin 8)) ∨
    (v, u) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7)] : List (Fin 8 × Fin 8))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency on `treeTS64Opt`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTreeTS64OptAdj : DecidableRel treeTS64Opt.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u, v) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7)] : List (Fin 8 × Fin 8)) ∨
    (v, u) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7)] : List (Fin 8 × Fin 8))))

private def parentTS64Opt : Fin 8 → Fin 8 :=
  ![0, 0, 0, 0, 0, 1, 1, 1]

private def leavesTS64Opt : Finset (Fin 8) :=
  {2, 3, 4, 5, 6, 7}

private lemma leafFinset_treeTS64Opt : treeTS64Opt.leafFinset = leavesTS64Opt := by
  rw [leafFinset_eq_filter_degree_eq_one]
  decide

private lemma isTree_treeTS64Opt : treeTS64Opt.IsTree :=
  isTree_of_lt_parent parentTS64Opt (by decide) (by intro u v; revert u v; decide)

/-- The `(3, 1, 1, 1)` tree `treeTS64Opt` belongs to `TS(6, 4)`. -/
theorem isInTSFamily_treeTS64Opt : IsInTSFamily treeTS64Opt 6 4 := by
  refine ⟨isTree_treeTS64Opt, ?_, treeTS64Opt.maxDegree_le_of_forall_degree_le 4 (by decide)⟩
  rw [leafFinset_treeTS64Opt]
  decide

private def eigNumTS64Opt : Fin 6 → ℤ :=
  ![0, 2, 1, 1, 1, 1]

private def eigDenTS64Opt : Fin 6 → ℤ :=
  ![1, 5, 1, 1, 1, 1]

private def eigvecsTS64Opt : Fin 6 → Fin 8 → ℤ
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => ![3, -3, 5, 5, 5, -5, -5, -5]
  | 2 => ![0, 0, 1, -1, 0, 0, 0, 0]
  | 3 => ![0, 0, 1, 1, -2, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 0, 1, -1, 0]
  | 5 => ![0, 0, 0, 0, 0, 1, 1, -2]

/-- For the `(3, 1, 1, 1)` tree `treeTS64Opt ∈ TS(6, 4)`, `λ₂ = 2 / 5` (`final2.tex:801, 808`). -/
theorem steklovEigenvalue_two_treeTS64Opt :
    treeTS64Opt.steklovEigenvalue treeTS64Opt.leafFinset 2 = 2 / 5 := by
  have heig : ∀ i : Fin 6, treeTS64Opt.IsSteklovEigenfunction treeTS64Opt.leafFinset
      ((eigNumTS64Opt i : ℝ) / (eigDenTS64Opt i : ℝ)) (fun x ↦ (eigvecsTS64Opt i x : ℝ)) := by
    intro i
    fin_cases i <;> exact isSteklovEigenfunction_of_int leafFinset_treeTS64Opt (by decide)
  have h := steklovEigenvalue_eq_of_int_eigenfunctions isTree_treeTS64Opt.connected
    leafFinset_treeTS64Opt (by decide) (by omega) (by decide) (by decide) heig (by decide)
    ⟨1, by omega⟩
  simpa [eigNumTS64Opt, eigDenTS64Opt] using h

/-- Balanced minimum-height candidate tree `T_b^*(6, 4) ∈ TS(6, 4)` on `10` vertices with leaf
split `(2, 2, 2)` at root `0` and leaves `4..9` (`final2.tex:801, 808`). -/
@[expose, nolint defsWithUnderscore]
def treeTS64Balanced : SimpleGraph (Fin 10) where
  Adj u v :=
    (u, v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7),
      (3, 8), (3, 9)] : List (Fin 10 × Fin 10)) ∨
    (v, u) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7),
      (3, 8), (3, 9)] : List (Fin 10 × Fin 10))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency on `treeTS64Balanced`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTreeTS64BalancedAdj : DecidableRel treeTS64Balanced.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u, v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7),
      (3, 8), (3, 9)] : List (Fin 10 × Fin 10)) ∨
    (v, u) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7),
      (3, 8), (3, 9)] : List (Fin 10 × Fin 10))))

private def parentTS64Balanced : Fin 10 → Fin 10 :=
  ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3]

private def leavesTS64Balanced : Finset (Fin 10) :=
  {4, 5, 6, 7, 8, 9}

private lemma leafFinset_treeTS64Balanced : treeTS64Balanced.leafFinset = leavesTS64Balanced := by
  rw [leafFinset_eq_filter_degree_eq_one]
  decide

private lemma isTree_treeTS64Balanced : treeTS64Balanced.IsTree :=
  isTree_of_lt_parent parentTS64Balanced (by decide) (by intro u v; revert u v; decide)

/-- The `(2, 2, 2)` balanced candidate `treeTS64Balanced` belongs to `TS(6, 4)`. -/
theorem isInTSFamily_treeTS64Balanced : IsInTSFamily treeTS64Balanced 6 4 := by
  refine ⟨isTree_treeTS64Balanced, ?_,
    treeTS64Balanced.maxDegree_le_of_forall_degree_le 4 (by decide)⟩
  rw [leafFinset_treeTS64Balanced]
  decide

private def eigNumTS64Balanced : Fin 6 → ℤ :=
  ![0, 1, 1, 1, 1, 1]

private def eigDenTS64Balanced : Fin 6 → ℤ :=
  ![1, 3, 3, 1, 1, 1]

private def eigvecsTS64Balanced : Fin 6 → Fin 10 → ℤ
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => ![0, 2, -2, 0, 3, 3, -3, -3, 0, 0]
  | 2 => ![0, 2, 2, -4, 3, 3, 3, 3, -6, -6]
  | 3 => ![0, 0, 0, 0, 1, -1, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0]
  | 5 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1]

/-- For the balanced candidate `T_b^*(6, 4) = treeTS64Balanced ∈ TS(6, 4)`, `λ₂ = 1 / 3`
(`final2.tex:801, 808`). -/
theorem steklovEigenvalue_two_treeTS64Balanced :
    treeTS64Balanced.steklovEigenvalue treeTS64Balanced.leafFinset 2 = 1 / 3 := by
  have heig : ∀ i : Fin 6, treeTS64Balanced.IsSteklovEigenfunction treeTS64Balanced.leafFinset
      ((eigNumTS64Balanced i : ℝ) / (eigDenTS64Balanced i : ℝ))
      (fun x ↦ (eigvecsTS64Balanced i x : ℝ)) := by
    intro i
    fin_cases i <;> exact isSteklovEigenfunction_of_int leafFinset_treeTS64Balanced (by decide)
  have h := steklovEigenvalue_eq_of_int_eigenfunctions isTree_treeTS64Balanced.connected
    leafFinset_treeTS64Balanced (by decide) (by omega) (by decide) (by decide) heig (by decide)
    ⟨1, by omega⟩
  simpa [eigNumTS64Balanced, eigDenTS64Balanced] using h

/-- Four-branch balanced minimum-height candidate tree `T_b^*(6, 4) ∈ TS(6, 4)` on `9` vertices
with leaf split `(2, 2, 1, 1)` at root `0` and leaves `3..8` (`final2.tex:801, 808`). -/
@[expose, nolint defsWithUnderscore]
def treeTS64BalancedFour : SimpleGraph (Fin 9) where
  Adj u v :=
    (u, v) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7),
      (2, 8)] : List (Fin 9 × Fin 9)) ∨
    (v, u) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7),
      (2, 8)] : List (Fin 9 × Fin 9))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency on `treeTS64BalancedFour`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTreeTS64BalancedFourAdj : DecidableRel treeTS64BalancedFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u, v) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7),
      (2, 8)] : List (Fin 9 × Fin 9)) ∨
    (v, u) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7),
      (2, 8)] : List (Fin 9 × Fin 9))))

private def parentTS64BalancedFour : Fin 9 → Fin 9 :=
  ![0, 0, 0, 0, 0, 1, 1, 2, 2]

private def leavesTS64BalancedFour : Finset (Fin 9) :=
  {3, 4, 5, 6, 7, 8}

private lemma leafFinset_treeTS64BalancedFour :
    treeTS64BalancedFour.leafFinset = leavesTS64BalancedFour := by
  rw [leafFinset_eq_filter_degree_eq_one]
  decide

private lemma isTree_treeTS64BalancedFour : treeTS64BalancedFour.IsTree :=
  isTree_of_lt_parent parentTS64BalancedFour (by decide) (by intro u v; revert u v; decide)

/-- The `(2, 2, 1, 1)` four-branch balanced candidate `treeTS64BalancedFour` belongs to
`TS(6, 4)`. -/
theorem isInTSFamily_treeTS64BalancedFour : IsInTSFamily treeTS64BalancedFour 6 4 := by
  refine ⟨isTree_treeTS64BalancedFour, ?_,
    treeTS64BalancedFour.maxDegree_le_of_forall_degree_le 4 (by decide)⟩
  rw [leafFinset_treeTS64BalancedFour]
  decide

private def eigNumTS64BalancedFour : Fin 6 → ℤ :=
  ![0, 1, 3, 1, 1, 1]

private def eigDenTS64BalancedFour : Fin 6 → ℤ :=
  ![1, 3, 5, 1, 1, 1]

private def eigvecsTS64BalancedFour : Fin 6 → Fin 9 → ℤ
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => ![0, 2, -2, 0, 0, 3, 3, -3, -3]
  | 2 => ![-4, 2, 2, -10, -10, 5, 5, 5, 5]
  | 3 => ![0, 0, 0, 1, -1, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 0, 1, -1, 0, 0]
  | 5 => ![0, 0, 0, 0, 0, 0, 0, 1, -1]

/-- For the four-branch balanced candidate `treeTS64BalancedFour ∈ TS(6, 4)`, `λ₂ = 1 / 3`
(`final2.tex:801, 808`). -/
theorem steklovEigenvalue_two_treeTS64BalancedFour :
    treeTS64BalancedFour.steklovEigenvalue treeTS64BalancedFour.leafFinset 2 = 1 / 3 := by
  have heig : ∀ i : Fin 6, treeTS64BalancedFour.IsSteklovEigenfunction
      treeTS64BalancedFour.leafFinset ((eigNumTS64BalancedFour i : ℝ) /
        (eigDenTS64BalancedFour i : ℝ)) (fun x ↦ (eigvecsTS64BalancedFour i x : ℝ)) := by
    intro i
    fin_cases i <;> exact isSteklovEigenfunction_of_int leafFinset_treeTS64BalancedFour (by decide)
  have h := steklovEigenvalue_eq_of_int_eigenfunctions isTree_treeTS64BalancedFour.connected
    leafFinset_treeTS64BalancedFour (by decide) (by omega) (by decide) (by decide) heig (by decide)
    ⟨1, by omega⟩
  simpa [eigNumTS64BalancedFour, eigDenTS64BalancedFour] using h

/-- Mismatch in `TS(6, 4)` (`obs:mismatch`): `treeTS64Opt`, `treeTS64BalancedFour`, and
`treeTS64Balanced` all lie in `TS(6, 4)`, and both balanced candidates achieve `λ₂ = 1 / 3`,
strictly below `λ₂(treeTS64Opt) = 2 / 5`. -/
theorem ts64_mismatch :
    IsInTSFamily treeTS64Opt 6 4 ∧
      IsInTSFamily treeTS64BalancedFour 6 4 ∧
      IsInTSFamily treeTS64Balanced 6 4 ∧
      treeTS64BalancedFour.steklovEigenvalue treeTS64BalancedFour.leafFinset 2 <
        treeTS64Opt.steklovEigenvalue treeTS64Opt.leafFinset 2 ∧
      treeTS64Balanced.steklovEigenvalue treeTS64Balanced.leafFinset 2 <
        treeTS64Opt.steklovEigenvalue treeTS64Opt.leafFinset 2 := by
  refine ⟨isInTSFamily_treeTS64Opt, isInTSFamily_treeTS64BalancedFour,
    isInTSFamily_treeTS64Balanced, ?_, ?_⟩
  · rw [steklovEigenvalue_two_treeTS64BalancedFour, steklovEigenvalue_two_treeTS64Opt]; norm_num
  · rw [steklovEigenvalue_two_treeTS64Balanced, steklovEigenvalue_two_treeTS64Opt]; norm_num

/-! ### 5. Boundary-Case Counterexamples (`README.md#formalization-notes`) -/

/-- On the two-vertex tree `K₂ = (⊤ : SimpleGraph (Fin 2))`, both vertices are leaves (`ℓ = 2`),
`Δ(K₂) = 1`, and `λ₂(K₂, δΩ) = 2 > 1`, showing that `3 ≤ Fintype.card V` is required in
`cor:leq1` and `thm:lambdak`. -/
theorem k2_steklovEigenvalue_two_eq_two :
    let T : SimpleGraph (Fin 2) := ⊤
    T.IsTree ∧ T.leafFinset = Finset.univ ∧ T.leafFinset.card = 2 ∧ T.maxDegree = 1 ∧
      T.steklovEigenvalue T.leafFinset 2 = 2 ∧
      1 < T.steklovEigenvalue T.leafFinset 2 := by
  intro T
  have htree : T.IsTree := isTree_of_lt_parent ![0, 0] (by decide)
    (by intro u v; revert u v; decide)
  have hleaf : T.leafFinset = Finset.univ := by
    rw [leafFinset_eq_filter_degree_eq_one]
    decide
  have hcard : T.leafFinset.card = 2 := by
    rw [hleaf, Finset.card_univ, Fintype.card_fin]
  have hmax : T.maxDegree = 1 := by
    apply le_antisymm (T.maxDegree_le_of_forall_degree_le 1 (by decide))
    have hdeg0 : T.degree 0 = 1 := by decide
    exact hdeg0 ▸ T.degree_le_maxDegree 0
  have heig : T.steklovEigenvalue T.leafFinset 2 = 2 := by
    rw [hleaf]
    simpa [T] using SimpleGraph.steklovEigenvalue_two_top_univ (n := 2) (by omega)
  exact ⟨htree, hleaf, hcard, hmax, heig, by linarith⟩

private lemma levelCard_one_one_eq_one : SimpleGraph.levelCard 1 ![1] 1 = 1 := by
  rw [SimpleGraph.levelCard_succ_of_lt (by omega)]
  simp

/-- On the height-`1` balanced tree `SimpleGraph.balancedTree 1 ![1]` with root branching factor
`m₀ = 1`, the depth-`0` root `SimpleGraph.balancedTreeRoot 1 ![1]` is itself a leaf, showing that
`2 ≤ m 0` is required in `def:levelregular` for the leaf set to coincide with depth-`h` vertices. -/
theorem balancedTree_one_root_mem_leafFinset :
    SimpleGraph.balancedTreeRoot 1 ![1] ∈ (SimpleGraph.balancedTree 1 ![1]).leafFinset := by
  let T := SimpleGraph.balancedTree 1 ![1]
  let u : SimpleGraph.BalancedTreeVertex 1 ![1] :=
    ⟨1, ⟨0, SimpleGraph.levelCard_pos (by simp)⟩⟩
  rw [T.mem_leafFinset, T.isLeaf_iff]
  refine ⟨u, ?_, fun w hw ↦ ?_⟩
  · dsimp only
    exact (SimpleGraph.balancedTree_adj_of_succ (by simp [u])).mpr (by simp [u])
  · rcases SimpleGraph.balancedTree_adj_iff.mp hw with ⟨hl, _⟩ | ⟨hl, _⟩
    · simp only [SimpleGraph.balancedTreeRoot_level, Fin.val_zero, zero_add] at hl
      have hw_idx : w.idx.val = 0 := by
        have hlt := w.idx.isLt.trans_eq (congrArg (SimpleGraph.levelCard 1 ![1]) hl)
        rw [levelCard_one_one_eq_one] at hlt
        omega
      exact SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hl, hw_idx⟩
    · simp at hl

/-- On `SimpleGraph.balancedTree 1 ![1]`, the root lies at depth `0` in `leafFinset`, so
`leafFinset` has cardinality `2` whereas the depth-`1` level has cardinality `1`. -/
theorem balancedTree_one_leafFinset_ne_last_level :
    (SimpleGraph.balancedTreeRoot 1 ![1]).level.val = 0 ∧
      SimpleGraph.balancedTreeRoot 1 ![1] ∈ (SimpleGraph.balancedTree 1 ![1]).leafFinset ∧
      (SimpleGraph.balancedTree 1 ![1]).leafFinset.card = 2 ∧
      SimpleGraph.levelCard 1 ![1] 1 = 1 := by
  let T := SimpleGraph.balancedTree 1 ![1]
  let r := SimpleGraph.balancedTreeRoot 1 ![1]
  let u : SimpleGraph.BalancedTreeVertex 1 ![1] :=
    ⟨1, ⟨0, SimpleGraph.levelCard_pos (by simp)⟩⟩
  have hu_leaf : u ∈ T.leafFinset := by
    rw [T.mem_leafFinset, T.isLeaf_iff]
    refine ⟨r, ?_, fun w hw ↦ ?_⟩
    · dsimp only
      exact ((SimpleGraph.balancedTree_adj_of_succ (by simp [r, u])).mpr (by simp [r, u])).symm
    · rcases SimpleGraph.balancedTree_adj_iff.mp hw with ⟨hl, _⟩ | ⟨hl, _⟩
      · have hlt := w.level.isLt
        simp only [u, Fin.val_one] at hl
        omega
      · simp only [u, Fin.val_one] at hl
        have hw0 : w.level.val = 0 := by omega
        have hw_idx : w.idx.val = 0 := by
          have hlt := w.idx.isLt.trans_eq (congrArg (SimpleGraph.levelCard 1 ![1]) hw0)
          rw [SimpleGraph.levelCard_zero] at hlt
          omega
        exact SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hw0, hw_idx⟩
  have huniv : T.leafFinset = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    rcases Nat.eq_zero_or_pos v.level.val with hv0 | hvpos
    · have hv_idx : v.idx.val = 0 := by
        have hlt := v.idx.isLt.trans_eq (congrArg (SimpleGraph.levelCard 1 ![1]) hv0)
        rw [SimpleGraph.levelCard_zero] at hlt
        omega
      have hvr : v = r := SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hv0, hv_idx⟩
      exact hvr ▸ balancedTree_one_root_mem_leafFinset
    · have hv1 : v.level.val = 1 := by have := v.level.isLt; omega
      have hv_idx : v.idx.val = 0 := by
        have hlt := v.idx.isLt.trans_eq (congrArg (SimpleGraph.levelCard 1 ![1]) hv1)
        rw [levelCard_one_one_eq_one] at hlt
        omega
      have hvu : v = u := SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hv1, hv_idx⟩
      exact hvu ▸ hu_leaf
  have hcard : T.leafFinset.card = 2 := by
    rw [huniv, Finset.card_univ, SimpleGraph.card_balancedTreeVertex_eq_sum_range]
    simp [Finset.sum_range_succ, levelCard_one_one_eq_one]
  exact ⟨rfl, balancedTree_one_root_mem_leafFinset, hcard, levelCard_one_one_eq_one⟩

/-- On the three-vertex path `P₃ = SimpleGraph.starGraph (0 : Fin 3)` (`D = 2 ≥ 2`, `ℓ = 2`), leaf
`1` satisfies the leaf-centroid condition of `lem:centroid` while having degree `1 < 2`, showing
why `exists_interior_leafCentroid` is needed before applying `lem:vertex2value` in the proof of
`thm:lambda2sharp` (`final2.tex:616-623`). -/
theorem p3_leaf_is_leafCentroid_deg_one :
    (SimpleGraph.starGraph (0 : Fin 3)).IsTree ∧
      (SimpleGraph.starGraph (0 : Fin 3)).maxDegree = 2 ∧
      (SimpleGraph.starGraph (0 : Fin 3)).leafFinset.card = 2 ∧
      (SimpleGraph.starGraph (0 : Fin 3)).degree 1 = 1 ∧
      (∀ y : Fin 3, (SimpleGraph.starGraph (0 : Fin 3)).Adj 1 y →
        bridgeBranchBoundaryCard (SimpleGraph.starGraph (0 : Fin 3))
          (SimpleGraph.starGraph (0 : Fin 3)).leafFinset y 1 ≤
          (SimpleGraph.starGraph (0 : Fin 3)).leafFinset.card / 2) := by
  let T : SimpleGraph (Fin 3) := SimpleGraph.starGraph 0
  have hT : T.IsTree := SimpleGraph.isTree_starGraph 0
  have hleaf : T.leafFinset = {1, 2} := by
    rw [leafFinset_eq_filter_degree_eq_one]
    decide
  have hmax : T.maxDegree = 2 := by
    apply le_antisymm (T.maxDegree_le_of_forall_degree_le 2 (by decide))
    have hdeg0 : T.degree 0 = 2 := by decide
    exact hdeg0.symm.trans_le (T.degree_le_maxDegree 0)
  refine ⟨hT, hmax, by rw [hleaf]; decide, by decide, fun y hy ↦ ?_⟩
  have hy0 : y = 0 := by revert y hy; decide
  subst hy0
  have hnot1 : (1 : Fin 3) ∉ T.bridgeReachSet 0 1 :=
    (hT.isBridge_of_adj (by decide : T.Adj 1 0)).notMem_bridgeReachSet_swap
  have hsub : T.bridgeReachSet 0 1 ∩ (T.leafFinset : Set (Fin 3)) ⊆ ({2} : Set (Fin 3)) := by
    intro z ⟨hz1, hz2⟩
    rw [hleaf] at hz2
    rcases Finset.mem_insert.mp hz2 with rfl | hz2'
    · exact (hnot1 hz1).elim
    · exact Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp hz2')
  calc bridgeBranchBoundaryCard T T.leafFinset 0 1
      ≤ ({2} : Set (Fin 3)).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton 2)
    _ = 1 := Set.ncard_singleton 2
    _ = T.leafFinset.card / 2 := by rw [hleaf]; decide

end Papers.arxiv_2603_26251
